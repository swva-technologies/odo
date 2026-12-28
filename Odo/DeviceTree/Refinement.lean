-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Board.Spec
import Odo.DeviceTree.Impl

/-!
# The device tree core meets its specification
-/

namespace Odo.Spec.DeviceTree

/-! ## Bytes in words -/

theorem pad_length (bs : List UInt8) : (pad bs).length = wordsFor bs.length := by
  unfold wordsFor
  fun_induction pad bs <;> simp_all <;> omega

/-! ## The strings block -/

theorem place_lt {names : List (List UInt8)} {name : List UInt8} (h : name ∈ names) :
    place names name < (strings names).length := by
  induction names with
  | nil => cases h
  | cons m rest ih =>
    have hp : 0 < (padName m).length := by
      simp only [padName, pad_length, wordsFor, List.length_append, List.length_singleton]; omega
    unfold place strings
    rw [List.flatMap_cons, List.length_append]
    split
    · omega
    · rename_i hne
      have := ih ((List.mem_cons.mp h).resolve_left fun e => hne e.symm)
      unfold strings at this
      omega

/-! ## The tree -/

/-- `ts` reads as the end of a node's inside, whose children so far unread are
`cs`, with any fuel that can suffice. -/
private def Ends (ts : List Token) (cs : List Node) (after : List Token) : Prop :=
  ∀ fuel, ts.length ≤ fuel → readInside fuel ts = some ([], cs, after)

theorem ends_properties (ps : List Property) {ts after : List Token} {cs : List Node}
    (h : Ends ts cs after) (fuel : Nat) (hf : (ps.map Token.property ++ ts).length ≤ fuel) :
    readInside fuel (ps.map .property ++ ts) = some (ps, cs, after) := by
  induction ps generalizing fuel with
  | nil => exact h fuel (by simpa using hf)
  | cons p rest ih =>
    cases fuel with
    | zero => simp at hf
    | succ f =>
      rw [List.map_cons, List.cons_append, readInside, ih f (by simpa using hf)]
      rfl

mutual
theorem ends_node (n : Node) {ts after : List Token} {cs : List Node}
    (h : Ends ts cs after) : Ends (n.tokens ++ ts) (n :: cs) after := by
  match n with
  | .mk name ps children =>
    intro fuel hf
    have hinside := ends_properties ps (ends_children children ts)
    simp only [Node.tokens, List.cons_append, List.append_assoc, List.nil_append] at hf ⊢
    cases fuel with
    | zero => simp at hf
    | succ f =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hf
      rw [readInside, hinside f hf]
      simp only
      rw [h f (by simp only [List.length_append, List.length_cons] at hf; omega)]
theorem ends_children (cs : List Node) (rest : List Token) :
    Ends (tokensOf cs ++ .endNode :: rest) cs rest := by
  match cs with
  | [] =>
    intro fuel hf
    cases fuel with
    | zero => simp at hf
    | succ f => rfl
  | n :: more =>
    rw [tokensOf, List.append_assoc]
    exact ends_node n (ends_children more rest)
end

end Odo.Spec.DeviceTree

namespace Odo.Refinement.DeviceTree

open Odo.Spec.DeviceTree Odo.Spec.Board

/-! ## The specification's words -/

/-- The names of a guest's properties, with a virtio device or without one. -/
noncomputable def names (devices : Bool) : List (List UInt8) :=
  ["#address-cells", "#size-cells", "compatible", "model", "interrupt-parent", "linux,initrd-start",
    "linux,initrd-end", "bootargs", "device_type", "reg", "enable-method", "method",
    "#interrupt-cells", "interrupt-controller", "phandle", "interrupts", "always-on"].map text ++
    if devices then ["ranges", "dma-coherent", "memory-region"].map text else []

/-- A small guest that has the same nodes as another. -/
noncomputable def sample (processors : Nat) (console disk network shown hears : Bool) : Guest :=
  ⟨processors, 0, 0, 0, [], console, disk, network, if shown then 1 else 0, hears⟩

/-- A token without what a property holds. -/
noncomputable def bare : Token → Token
  | .property p => .property ⟨p.name, []⟩
  | t => t

private theorem tokensOf_append (a b : List Node) :
    tokensOf (a ++ b) = tokensOf a ++ tokensOf b := by
  induction a with
  | nil => rfl
  | cons n rest ih => rw [List.cons_append, tokensOf, tokensOf, ih, List.append_assoc]

/-- What a guest's tree calls its nodes and properties depends on no address or size. -/
theorem sample_bare (g : Guest) : (tree g).tokens.map bare =
    (tree (sample g.processors g.console g.disk g.network g.shown g.hears)).tokens.map bare := by
  have hs : (sample g.processors g.console g.disk g.network g.shown g.hears).shown = g.shown := by
    cases h : g.shown <;> simp [sample, Guest.shown]
  unfold tree reserved Guest.pooled
  rw [hs]
  generalize g.shown = shown
  simp only [sample, Node.tokens, tokensOf_append, tokensOf, List.map_cons, List.map_append]
  cases g.console <;> cases g.disk <;> cases g.network <;> cases shown <;> cases g.hears <;> rfl

private theorem bare_name (ts : List Token) :
    (ts.map bare).filterMap Token.propertyName = ts.filterMap Token.propertyName := by
  rw [List.filterMap_map]
  congr 1
  funext t
  cases t <;> rfl

theorem names_eq {g : Guest} (h : 1 ≤ g.processors ∧ g.processors ≤ 8) (hh : g.hears → g.shown) :
    (tree g).names = names g.pooled := by
  have key : ∀ (n : Fin 8) (c d l s i : Bool), (i → s) → distinct
      ((tree (sample (n + 1) c d l s i)).tokens.filterMap Token.propertyName) =
        names (d || l || s) := by
    decide +kernel
  have := key ⟨g.processors - 1, by omega⟩ g.console g.disk g.network g.shown g.hears hh
  rw [show g.processors - 1 + 1 = g.processors by omega,
    ← bare_name, ← sample_bare, bare_name] at this
  exact this

private theorem pad_bytes (w : UInt32) (rest : List UInt8) :
    pad (bytes w ++ rest) = w :: pad rest := by
  show word _ _ _ _ :: pad rest = _
  congr 1
  unfold word
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
    UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : i = i % 8 + 8 * (i / 8) := by omega
  have h8 : i % 8 < 8 := by omega
  have h4 : i / 8 < 4 := by omega
  generalize i % 8 = a at *
  generalize i / 8 = b at *
  have hb : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  subst this
  have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases this with h | h | h | h <;> subst h <;>
    rcases hb with h | h | h | h | h | h | h | h <;> subst h <;> simp

private theorem pad_flatMap (ws : List UInt32) : pad (ws.flatMap bytes) = ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih => rw [List.flatMap_cons, pad_bytes, ih]

private theorem cells_words (d : Bool) (name : String) (ws : List UInt32) :
    (Token.property (cells name ws)).words (names d) =
      3 :: .ofNat (4 * ws.length) :: .ofNat (4 * place (names d) (text name)) :: ws := by
  have : (ws.flatMap bytes).length = 4 * ws.length := by
    induction ws with
    | nil => rfl
    | cons w rest ih => simp only [List.flatMap_cons, List.length_append, ih, bytes,
        List.length_cons, List.length_nil]; omega
  simp only [Token.words, cells, pad_flatMap, this]

/-- The structure block before the command line. -/
private noncomputable def front (g : Guest) : List UInt32 :=
  [1, 0, 3, 4, 0, 2, 3, 4, 16, 2, 3, 18, 28, 0x6f646f2c, 0x76697274, 0x75616c2d, 0x626f6172,
     0x64000000, 3, 18, 40, 0x4f646f20, 0x76697274, 0x75616c20, 0x626f6172, 0x64000000, 3, 4, 48, 1,
     1, 0x63686f73, 0x656e0000, 3, 8, 68] ++
    halves g.initramfsStart ++ [3, 8, 88] ++
    halves g.initramfsEnd ++ [3, .ofNat (g.commandLine.length + 1), 108]

/-- Between the command line and the processors. -/
private noncomputable def middle (g : Guest) : List UInt32 :=
  [2, 1, 0x6d656d6f, 0x72794034, 0x30303030, 0x30303000, 3, 7, 120, 0x6d656d6f, 0x72790000, 3, 16,
     132, 0, 0x40000000] ++ halves g.ramSize ++
    [2, 1, 0x63707573, 0, 3, 4, 0, 1, 3, 4, 16, 0]

/-- A processor's node. -/
private noncomputable def node (i : Nat) : List UInt32 :=
  [1, 0x63707540, word (.ofNat (48 + i)) 0 0 0, 3, 4, 120, 0x63707500, 3, 15, 28, 0x61726d2c,
    0x636f7274, 0x65782d61, 0x37360000, 3, 4, 132, .ofNat i, 3, 5, 136, 0x70736369, 0, 2]

/-- After the processors, before the console. -/
private noncomputable def back : List UInt32 :=
  [2, 1, 0x70736369, 0, 3, 26, 28, 0x61726d2c, 0x70736369, 0x2d312e30, 0x0061726d, 0x2c707363,
   0x692d302e, 0x32000000, 3, 4, 152, 0x68766300, 2, 1, 0x696e7465, 0x72727570, 0x742d636f,
   0x6e74726f, 0x6c6c6572, 0x40383030, 0x30303030, 0, 3, 12, 28, 0x61726d2c, 0x6769632d,
   0x34303000, 3, 4, 160, 3, 3, 0, 180, 3, 32, 132, 0, 0x08000000, 0, 0x00001000, 0, 0x08010000, 0,
   0x00002000, 3, 4, 204, 1, 2, 1, 0x74696d65, 0x72000000, 3, 16, 28, 0x61726d2c, 0x61726d76,
   0x382d7469, 0x6d657200, 3, 48, 212, 1, 13, 0x0000ff04, 1, 14, 0x0000ff04, 1, 11, 0x0000ff04, 1,
   10, 0x0000ff04, 3, 0, 224, 2]

/-- The console's node, if there is one. -/
private noncomputable def consoleNode (c : Bool) : List UInt32 :=
  if c then
    [1, 0x73657269, 0x616c4039, 0x30303030, 0x30300000, 3, 24, 28, 0x61726d2c, 0x706c3031,
     0x31006172, 0x6d2c7072, 0x696d6563, 0x656c6c00, 3, 16, 132, 0, 0x09000000, 0, 0x00001000, 3,
     12, 212, 0, 0, 4, 2]
  else []

/-- The node around the pools, as far as the first of them. -/
private noncomputable def reservedOpen : List UInt32 :=
    [1, 0x72657365, 0x72766564, 0x2d6d656d, 0x6f727900, 3, 4, 0, 2, 3, 4, 16, 2, 3, 0, 236]

/-- The disk's pool. -/
private noncomputable def diskPoolNode : List UInt32 :=
    [1, 0x72657374, 0x72696374, 0x65642d64, 0x6d612d70, 0x6f6f6c40, 0x34303030, 0x30303030, 0, 3,
     20, 28, 0x72657374, 0x72696374, 0x65642d64, 0x6d612d70, 0x6f6f6c00, 3, 16, 132, 0,
     0x40000000, 0, 0x800000, 3, 4, 204, 2, 2]

/-- The network device's pool. -/
private noncomputable def networkPoolNode : List UInt32 :=
    [1, 0x72657374, 0x72696374, 0x65642d64, 0x6d612d70, 0x6f6f6c40, 0x34303830, 0x30303030, 0, 3,
     20, 28, 0x72657374, 0x72696374, 0x65642d64, 0x6d612d70, 0x6f6f6c00, 3, 16, 132, 0,
     0x40800000, 0, 0x200000, 3, 4, 204, 4, 2]

/-- The window's pool. -/
private noncomputable def windowPoolNode (window : UInt64) : List UInt32 :=
    [1, 0x72657374, 0x72696374, 0x65642d64, 0x6d612d70, 0x6f6f6c40, 0x34306130, 0x30303030, 0, 3,
     20, 28, 0x72657374, 0x72696374, 0x65642d64, 0x6d612d70, 0x6f6f6c00, 3, 16, 132, 0,
     0x40a00000, 0, (window % 0x100000000).toUInt32, 3, 4, 204, 3, 2]

/-- The disk. -/
private noncomputable def diskNode : List UInt32 :=
    [1, 0x76697274, 0x696f5f6d, 0x6d696f40, 0x61303030, 0x30303000, 3, 12, 28, 0x76697274,
     0x696f2c6d, 0x6d696f00, 3, 16, 132, 0, 0xa000000, 0, 0x1000, 3, 12, 212, 0, 1, 4, 3, 0, 244,
     3, 4, 260, 2, 2]

/-- The screen. -/
private noncomputable def screenNode : List UInt32 :=
    [1, 0x76697274, 0x696f5f6d, 0x6d696f40, 0x61303031, 0x30303000, 3, 12, 28, 0x76697274,
     0x696f2c6d, 0x6d696f00, 3, 16, 132, 0, 0xa001000, 0, 0x1000, 3, 12, 212, 0, 2, 4, 3, 0, 244,
     3, 4, 260, 3, 2]

/-- The keyboard and the pointer. -/
private noncomputable def inputNodes : List UInt32 :=
    [1, 0x76697274, 0x696f5f6d, 0x6d696f40, 0x61303032, 0x30303000, 3, 12, 28, 0x76697274,
     0x696f2c6d, 0x6d696f00, 3, 16, 132, 0, 0xa002000, 0, 0x1000, 3, 12, 212, 0, 3, 4, 3, 0, 244,
     3, 4, 260, 3, 2, 1, 0x76697274, 0x696f5f6d, 0x6d696f40, 0x61303033, 0x30303000, 3, 12, 28,
     0x76697274, 0x696f2c6d, 0x6d696f00, 3, 16, 132, 0, 0xa003000, 0, 0x1000, 3, 12, 212, 0, 4, 4,
     3, 0, 244, 3, 4, 260, 3, 2]

/-- The network device. -/
private noncomputable def networkNode : List UInt32 :=
    [1, 0x76697274, 0x696f5f6d, 0x6d696f40, 0x61303034, 0x30303000, 3, 12, 28, 0x76697274,
     0x696f2c6d, 0x6d696f00, 3, 16, 132, 0, 0xa004000, 0, 0x1000, 3, 12, 212, 0, 5, 4, 3, 0, 244,
     3, 4, 260, 4, 2]

/-- The nodes that only some guests have, but for the console. -/
private noncomputable def deviceNodes (d l s i : Bool) (window : UInt64) : List UInt32 :=
  (if d || l || s then reservedOpen else []) ++ (if d then diskPoolNode else []) ++
    (if l then networkPoolNode else []) ++ (if s then windowPoolNode window else []) ++
    (if d || l || s then [2] else []) ++ (if d then diskNode else []) ++
    (if s then screenNode else []) ++ (if i then inputNodes else []) ++
    if l then networkNode else []

private theorem tokensOf_processors (d : Bool) (n : Nat) :
    ((tokensOf ((List.range n).map processor)).flatMap (Token.words (names d))) =
      (List.range n).flatMap node := by
  induction List.range n with
  | nil => rfl
  | cons i rest ih =>
    rw [List.map_cons, tokensOf, List.flatMap_append, ih, List.flatMap_cons]
    congr 1
    simp only [processor, Node.tokens, tokensOf, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.flatMap_cons, List.flatMap_nil, cells_words]
    cases d <;> rfl

private theorem halves_eq (x : UInt64) :
    halves x = [(x >>> 32).toUInt32, (x % 0x100000000).toUInt32] := by
  unfold halves
  rw [List.cons.injEq, List.cons.injEq]
  refine ⟨rfl, ?_, rfl⟩
  apply UInt32.toNat_inj.mp
  rw [UInt64.toNat_toUInt32, UInt64.toNat_toUInt32, UInt64.toNat_mod]
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega

private theorem halves_low {x : UInt64} (h : x.toNat < 2 ^ 32) :
    halves x = [0, (x % 0x100000000).toUInt32] := by
  rw [halves_eq]
  congr 1
  apply UInt32.toNat_inj.mp
  rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, UInt32.toNat_ofNat]
  omega

set_option maxRecDepth 4000 in
private theorem tokensOf_devices (g : Guest) (h : g.window.toNat < 2 ^ 32) :
    ((tokensOf (if g.pooled then [reserved g] else [])).flatMap
        (Token.words (names g.pooled)) ++
      ((tokensOf (if g.disk then [disk] else [])).flatMap
        (Token.words (names g.pooled)) ++
      ((tokensOf (if g.shown then [screen] else [])).flatMap
        (Token.words (names g.pooled)) ++
      ((tokensOf (if g.shown && g.hears then [keyboard, pointer] else [])).flatMap
        (Token.words (names g.pooled)) ++
      (tokensOf (if g.network then [network] else [])).flatMap
        (Token.words (names g.pooled)))))) =
      deviceNodes g.disk g.network g.shown (g.shown && g.hears) g.window := by
  unfold reserved Guest.pooled
  cases g.disk <;> cases g.network <;> cases g.shown <;> cases g.hears <;>
    simp only [Bool.or_false, Bool.or_true, Bool.false_and, Bool.true_and, Bool.false_eq_true,
      ite_true, ite_false, pool, disk, screen, keyboard, pointer, network, virtio, Node.tokens,
      tokensOf, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc,
      List.append_nil, List.flatMap_cons, List.flatMap_nil, cells_words,
      halves_low h] <;> rfl

private theorem tokensOf_console (c d : Bool) :
    (tokensOf (if c then [console] else [])).flatMap (Token.words (names d)) = consoleNode c := by
  cases c
  · rfl
  · simp only [ite_true, console, Node.tokens, tokensOf, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, cells_words]
    cases d <;> rfl

set_option maxRecDepth 2000 in
theorem structureBlock_eq {g : Guest} (h : g.Valid) :
    (tree g).structureBlock = front g ++ pad (g.commandLine ++ [0]) ++ middle g ++
      (List.range g.processors).flatMap node ++ back ++ consoleNode g.console ++
        deviceNodes g.disk g.network g.shown g.hears g.window ++ [2, 9] := by
  unfold Node.structureBlock
  have hh : (g.shown && g.hears) = g.hears := by
    have := h.hears
    cases hs : g.shown <;> cases hi : g.hears <;> simp_all
  have devices := tokensOf_devices g (by have := h.window.2; omega)
  rw [hh] at devices
  rw [names_eq h.processors h.hears, ← devices]
  simp only [tree, chosen, memory, processors, psci, controller, timer, Node.tokens,
    tokensOf_append, tokensOf, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons,
    List.flatMap_append, List.flatMap_nil, cells_words, tokensOf_processors, tokensOf_console,
    List.append_assoc]
  have hl : (Token.property ⟨text "bootargs", g.commandLine ++ [0]⟩).words (names g.pooled) =
      3 :: .ofNat (g.commandLine.length + 1) :: 108 :: pad (g.commandLine ++ [0]) := by
    simp only [Token.words, List.length_append, List.length_singleton]
    cases g.pooled <;> rfl
  rw [hl]
  cases g.pooled <;> rfl

private theorem strings_eq (d : Bool) : strings (names d) =
    ([0x23616464, 0x72657373, 0x2d63656c, 0x6c730000, 0x2373697a, 0x652d6365, 0x6c6c7300,
     0x636f6d70, 0x61746962, 0x6c650000, 0x6d6f6465, 0x6c000000, 0x696e7465, 0x72727570,
     0x742d7061, 0x72656e74, 0, 0x6c696e75, 0x782c696e, 0x69747264, 0x2d737461, 0x72740000,
     0x6c696e75, 0x782c696e, 0x69747264, 0x2d656e64, 0, 0x626f6f74, 0x61726773, 0, 0x64657669,
     0x63655f74, 0x79706500, 0x72656700, 0x656e6162, 0x6c652d6d, 0x6574686f, 0x64000000,
     0x6d657468, 0x6f640000, 0x23696e74, 0x65727275, 0x70742d63, 0x656c6c73, 0, 0x696e7465,
     0x72727570, 0x742d636f, 0x6e74726f, 0x6c6c6572, 0, 0x7068616e, 0x646c6500, 0x696e7465,
     0x72727570, 0x74730000, 0x616c7761, 0x79732d6f, 0x6e000000] ++
      if d then
        [0x72616e67, 0x65730000, 0x646d612d, 0x636f6865, 0x72656e74, 0, 0x6d656d6f, 0x72792d72,
         0x6567696f, 0x6e000000]
      else [] : List UInt32) := by
  cases d <;> decide +kernel

/-! ## The core's words -/

open Odo.Core.DeviceTree (fill template)

/-- What the Rust face writes for an answer of the core's: the word, or a word of
the command line. -/
noncomputable def written (commandLine : List UInt8) (w : UInt64) : UInt32 :=
  if w < 0x100000000 then w.toUInt32
  else (pad (commandLine ++ [0])).getD (w - 0x100000000).toNat 0

/-- How many words the nodes that only some guests have take. -/
private noncomputable def extra (c d l s i : Bool) : Nat :=
  (if c then 28 else 0) + (if d || l || s then 17 else 0) + (if d then 62 else 0) +
    (if l then 62 else 0) + (if s then 62 else 0) + if i then 66 else 0

/-- How many words the names of properties take. -/
private noncomputable def named (devices : Bool) : Nat := if devices then 69 else 59

private theorem extra_le (c d l s i : Bool) : extra c d l s i ≤ 297 := by
  cases c <;> cases d <;> cases l <;> cases s <;> cases i <;> decide

private theorem named_cases (b : Bool) : named b = 59 ∨ named b = 69 := by
  cases b
  · exact .inl rfl
  · exact .inr rfl

set_option maxRecDepth 2000 in
private theorem deviceNodes_length (c d l s i : Bool) (window : UInt64) :
    (consoleNode c).length + (deviceNodes d l s i window).length = extra c d l s i := by
  cases c <;> cases d <;> cases l <;> cases s <;> cases i <;> rfl

/-- `Core.DeviceTree.skip`, on numbers. -/
private noncomputable def skip (has : Bool) (start words k : Nat) : Nat :=
  if has = false ∧ start ≤ k then k + words else k

/-- `Core.DeviceTree.spot`, on numbers. -/
private noncomputable def spot (c d l s i : Bool) (k : Nat) : Nat :=
  skip l 465 33 (skip i 399 66 (skip s 366 33 (skip d 333 33 (skip (d || l || s) 332 1
    (skip s 303 29 (skip l 274 29 (skip d 245 29 (skip (d || l || s) 229 16
      (skip c 201 28 k)))))))))

private theorem skip_le (b : Bool) (start words k : Nat) : skip b start words k ≤ k + words := by
  unfold skip; split <;> omega

private theorem skip_eq {has : UInt64} {b : Bool} (h : (has == 0) = !b) {start words k : Nat}
    (h1 : start < 1000) (h2 : k < 2000) :
    Core.DeviceTree.skip has (.ofNat start) (.ofNat words) (.ofNat k) =
      .ofNat (skip b start words k) := by
  have hle : (UInt64.ofNat start ≤ .ofNat k) ↔ start ≤ k := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega),
      UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)]
  have hcut : (has == 0 && decide (UInt64.ofNat start ≤ .ofNat k)) = true ↔
      b = false ∧ start ≤ k := by
    rw [h, Bool.and_eq_true, decide_eq_true_iff, hle, Bool.not_eq_true']
  unfold Core.DeviceTree.skip skip
  by_cases h : b = false ∧ start ≤ k
  · rw [ite_eq_left h, ite_eq_left (hcut.mpr h), UInt64.ofNat_add]
  · rw [ite_eq_right h, ite_eq_right (mt hcut.mp h)]

private theorem bool_zero (b : Bool) : (b.toUInt64 == 0) = !b := by cases b <;> rfl

private theorem shown_zero (g : Guest) : (g.window == 0) = !g.shown := by
  unfold Guest.shown bne; rw [Bool.not_not]

private theorem pools_zero (g : Guest) :
    (Core.DeviceTree.pools g.disk.toUInt64 g.network.toUInt64 g.window == 0) = !g.pooled := by
  unfold Core.DeviceTree.pools Guest.pooled
  cases g.disk
  · cases g.network
    · exact shown_zero g
    · rfl
  · rfl

private theorem spot_eq (g : Guest) {k : Nat} (h : k < 1000) :
    Core.DeviceTree.spot g.console.toUInt64 g.disk.toUInt64 g.network.toUInt64 g.window
        g.hears.toUInt64 (.ofNat k) =
      .ofNat (spot g.console g.disk g.network g.shown g.hears k) := by
  unfold Core.DeviceTree.spot spot
  dsimp only
  rw [← Guest.pooled]
  have a1 := skip_le g.console 201 28 k
  generalize e1 : skip g.console 201 28 k = k1 at *
  have a2 := skip_le g.pooled 229 16 k1
  generalize e2 : skip g.pooled 229 16 k1 = k2 at *
  have a3 := skip_le g.disk 245 29 k2
  generalize e3 : skip g.disk 245 29 k2 = k3 at *
  have a4 := skip_le g.network 274 29 k3
  generalize e4 : skip g.network 274 29 k3 = k4 at *
  have a5 := skip_le g.shown 303 29 k4
  generalize e5 : skip g.shown 303 29 k4 = k5 at *
  have a6 := skip_le g.pooled 332 1 k5
  generalize e6 : skip g.pooled 332 1 k5 = k6 at *
  have a7 := skip_le g.disk 333 33 k6
  generalize e7 : skip g.disk 333 33 k6 = k7 at *
  have a8 := skip_le g.shown 366 33 k7
  generalize e8 : skip g.shown 366 33 k7 = k8 at *
  have a9 := skip_le g.hears 399 66 k8
  generalize e9 : skip g.hears 399 66 k8 = k9 at *
  rw [show Core.DeviceTree.skip _ 201 28 _ = _ from skip_eq (start := 201) (words := 28)
      (bool_zero _) (by omega) (by omega), e1,
    show Core.DeviceTree.skip _ 229 16 _ = _ from skip_eq (start := 229) (words := 16)
      (pools_zero g) (by omega) (by omega), e2,
    show Core.DeviceTree.skip _ 245 29 _ = _ from skip_eq (start := 245) (words := 29)
      (bool_zero _) (by omega) (by omega), e3,
    show Core.DeviceTree.skip _ 274 29 _ = _ from skip_eq (start := 274) (words := 29)
      (bool_zero _) (by omega) (by omega), e4,
    show Core.DeviceTree.skip _ 303 29 _ = _ from skip_eq (start := 303) (words := 29)
      (shown_zero g) (by omega) (by omega), e5,
    show Core.DeviceTree.skip _ 332 1 _ = _ from skip_eq (start := 332) (words := 1)
      (pools_zero g) (by omega) (by omega), e6,
    show Core.DeviceTree.skip _ 333 33 _ = _ from skip_eq (start := 333) (words := 33)
      (bool_zero _) (by omega) (by omega), e7,
    show Core.DeviceTree.skip _ 366 33 _ = _ from skip_eq (start := 366) (words := 33)
      (shown_zero g) (by omega) (by omega), e8,
    show Core.DeviceTree.skip _ 399 66 _ = _ from skip_eq (start := 399) (words := 66)
      (bool_zero _) (by omega) (by omega), e9]
  exact skip_eq (start := 465) (words := 33) (bool_zero _) (by omega) (by omega)

/-- Words of the template, from one on. -/
private noncomputable def places (start words : Nat) : List Nat :=
  (List.range words).map (start + ·)

/-- The words of the template that a tree has after its processors. -/
private noncomputable def tail (c d l s i : Bool) : List Nat :=
  places 115 86 ++ (if c then places 201 28 else []) ++
    ((if d || l || s then places 229 16 else []) ++ (if d then places 245 29 else []) ++
    (if l then places 274 29 else []) ++ (if s then places 303 29 else []) ++
    (if d || l || s then places 332 1 else []) ++ (if d then places 333 33 else []) ++
    (if s then places 366 33 else []) ++ (if i then places 399 66 else []) ++
    if l then places 465 33 else []) ++
      (places 498 61 ++ if d || l || s then places 559 10 else [])

set_option maxRecDepth 8000 in
private theorem tail_eq : ∀ c d l s i : Bool,
    (List.range (88 + extra c d l s i + named (d || l || s))).map
      (fun k => spot c d l s i (115 + k)) = tail c d l s i := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem tail_mem : ∀ c d l s i : Bool, ∀ k ∈ tail c d l s i, 115 ≤ k ∧ k < 569 := by
  decide +kernel

private theorem part_eq {has : UInt64} {b : Bool} (h : (has == 0) = !b) (words : Nat) :
    Core.DeviceTree.part has (.ofNat words) = .ofNat (if b then words else 0) := by
  unfold Core.DeviceTree.part
  rw [h]
  cases b <;> rfl

private theorem someWords_eq (g : Guest) :
    Core.DeviceTree.someWords g.console.toUInt64 g.disk.toUInt64 g.network.toUInt64 g.window
        g.hears.toUInt64 =
      .ofNat (extra g.console g.disk g.network g.shown g.hears) := by
  unfold Core.DeviceTree.someWords extra
  rw [← Guest.pooled]
  rw [show Core.DeviceTree.part _ 28 = _ from part_eq (bool_zero _) 28,
    show Core.DeviceTree.part _ 17 = _ from part_eq (pools_zero g) 17,
    show Core.DeviceTree.part g.disk.toUInt64 62 = _ from part_eq (bool_zero _) 62,
    show Core.DeviceTree.part g.network.toUInt64 62 = _ from part_eq (bool_zero _) 62,
    show Core.DeviceTree.part g.window 62 = _ from part_eq (shown_zero g) 62,
    show Core.DeviceTree.part _ 66 = _ from part_eq (bool_zero _) 66]
  simp only [UInt64.ofNat_add]

private theorem nameWords_eq (g : Guest) :
    Core.DeviceTree.nameWords g.disk.toUInt64 g.network.toUInt64 g.window =
      .ofNat (named g.pooled) := by
  unfold Core.DeviceTree.nameWords named
  rw [show Core.DeviceTree.part _ 10 = _ from part_eq (pools_zero g) 10]
  cases g.pooled <;> rfl

/-- Word `n` as the face writes it. -/
noncomputable def wordAt (g : Guest) (n : Nat) : UInt32 :=
  written g.commandLine (Core.DeviceTree.word (.ofNat n) (.ofNat g.processors)
    (.ofNat g.commandLine.length) g.ramSize g.initramfsStart g.initramfsEnd
    g.console.toUInt64 g.disk.toUInt64 g.network.toUInt64 g.window g.hears.toUInt64)

/-- The length the core gives a guest's tree, in bytes. -/
noncomputable def lengthOf (g : Guest) : UInt64 :=
  Core.DeviceTree.length (.ofNat g.processors) (.ofNat g.commandLine.length) g.console.toUInt64
    g.disk.toUInt64 g.network.toUInt64 g.window g.hears.toUInt64

/-- The tree as the face writes it. -/
noncomputable def words (g : Guest) : List UInt32 :=
  (List.range ((lengthOf g).toNat / 4)).map (wordAt g)

private theorem word_cases (g : Guest) {p t : Nat} (hp : 1 ≤ p ∧ p ≤ 8) (ht : t < 2048) :
    let size := 178 + ((UInt64.ofNat t) / 4 + 1) + 24 * UInt64.ofNat p +
      .ofNat (extra g.console g.disk g.network g.shown g.hears) + .ofNat (named g.pooled)
    let word := fun n => Core.DeviceTree.word (.ofNat n) (.ofNat p) (.ofNat t) g.ramSize
      g.initramfsStart g.initramfsEnd g.console.toUInt64 g.disk.toUInt64 g.network.toUInt64
      g.window g.hears.toUInt64
    let fill := fun k i => fill k size (.ofNat (named g.pooled)) i (.ofNat t)
      g.ramSize g.initramfsStart g.initramfsEnd g.window
    (∀ n < 60, ∃ i, word n = fill (.ofNat n) i) ∧
    (∀ k < t / 4 + 1, word (60 + k) = .ofNat (2 ^ 32 + k)) ∧
    (∀ k < 30, ∃ i, word (60 + (t / 4 + 1 + k)) = fill (.ofNat (61 + k)) i) ∧
    (∀ c < p, ∀ k < 24,
      word (60 + (t / 4 + 1 + (30 + (24 * c + k)))) = fill (.ofNat (91 + k)) (.ofNat c)) ∧
    (∀ k < 600, ∃ i, word (60 + (t / 4 + 1 + (30 + (24 * p + k)))) =
      fill (.ofNat (spot g.console g.disk g.network g.shown g.hears (115 + k))) i) := by
  have hN : ∀ n, n < 2 ^ 64 → (UInt64.ofNat n).toNat = n := fun n h => UInt64.toNat_ofNat_of_lt' h
  have e1 : (UInt64.ofNat t) / 4 + 1 = .ofNat (t / 4 + 1) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_div, hN _ (by omega), hN _ (by omega)]
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have sub : ∀ a b : Nat, b ≤ a → a < 2 ^ 64 → UInt64.ofNat a - .ofNat b = .ofNat (a - b) := by
    intro a b h1 h2
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub, hN _ h2, hN _ (by omega), hN _ (by omega)]; omega
  have add : ∀ a b : Nat, UInt64.ofNat a + .ofNat b = .ofNat (a + b) := by
    intro a b; exact (UInt64.ofNat_add a b).symm
  have mul : ∀ a b : Nat, UInt64.ofNat a * .ofNat b = .ofNat (a * b) := by
    intro a b; exact (UInt64.ofNat_mul a b).symm
  have lt : ∀ a b : Nat, a < 2 ^ 64 → b < 2 ^ 64 →
      (UInt64.ofNat a < UInt64.ofNat b ↔ a < b) := by
    intro a b h1 h2; rw [UInt64.lt_iff_toNat_lt, hN _ h1, hN _ h2]
  have div : ∀ a : Nat, a < 2 ^ 64 → UInt64.ofNat a / 24 = .ofNat (a / 24) := by
    intro a h
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_div, hN _ h, hN _ (by omega)]; rfl
  have mod : ∀ a : Nat, a < 2 ^ 64 → UInt64.ofNat a % 24 = .ofNat (a % 24) := by
    intro a h
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mod, hN _ h, hN _ (by omega)]; rfl
  -- Before the processors, the processor's number is nonsense, and large.
  have big : ∀ j : Nat, j < 91 → ¬ (UInt64.ofNat j - 91) / 24 < .ofNat p := by
    intro j h
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_div, UInt64.toNat_sub, hN _ (by omega),
      hN _ (by omega)]
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  -- Past the command line, with the place the word would have if that had one.
  have past : ∀ j : Nat, 61 ≤ j → j < 1000 →
      Core.DeviceTree.word (.ofNat (60 + (t / 4 + 1 + (j - 61)))) (.ofNat p) (.ofNat t) g.ramSize
          g.initramfsStart g.initramfsEnd g.console.toUInt64 g.disk.toUInt64 g.network.toUInt64
          g.window g.hears.toUInt64 =
        let i := (UInt64.ofNat j - 91) / 24
        Odo.Core.DeviceTree.fill (if i < .ofNat p then 91 + (.ofNat j - 91) % 24
          else if UInt64.ofNat j < 91 then .ofNat j
          else Core.DeviceTree.spot g.console.toUInt64 g.disk.toUInt64 g.network.toUInt64 g.window
            g.hears.toUInt64 (.ofNat j - 24 * (.ofNat p - 1)))
          (178 + ((UInt64.ofNat t) / 4 + 1) + 24 * UInt64.ofNat p +
            .ofNat (extra g.console g.disk g.network g.shown g.hears) + .ofNat (named g.pooled))
          (.ofNat (named g.pooled)) i (.ofNat t) g.ramSize g.initramfsStart
          g.initramfsEnd g.window := by
    intro j h1 h2
    have h3 : ¬ UInt64.ofNat (60 + (t / 4 + 1 + (j - 61))) - 60 < .ofNat (t / 4 + 1) := by
      rw [show (60 : UInt64) = .ofNat 60 from rfl, sub _ _ (by omega) (by omega),
        lt _ _ (by omega) (by omega)]; omega
    have h4 : ¬ UInt64.ofNat (60 + (t / 4 + 1 + (j - 61))) < 60 := by
      rw [show (60 : UInt64) = .ofNat 60 from rfl, lt _ _ (by omega) (by omega)]; omega
    have h5 : UInt64.ofNat (60 + (t / 4 + 1 + (j - 61))) - .ofNat (t / 4 + 1) + 1 = .ofNat j := by
      rw [sub _ _ (by omega) (by omega), show (1 : UInt64) = .ofNat 1 from rfl, add,
        show 60 + (t / 4 + 1 + (j - 61)) - (t / 4 + 1) + 1 = j by omega]
    unfold Core.DeviceTree.word
    simp only [e1, someWords_eq, nameWords_eq, ite_eq_right h3, ite_eq_right h4, h5]
  intro size word fill
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    refine ⟨(.ofNat n - 91) / 24, ?_⟩
    show Core.DeviceTree.word _ _ _ _ _ _ _ _ _ _ _ = _
    unfold Core.DeviceTree.word
    have h1 : ¬ UInt64.ofNat n - 60 < .ofNat (t / 4 + 1) := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, hN _ (by omega), hN _ (by omega)]
      simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    simp only [e1]
    rw [ite_eq_right h1,
      ite_eq_left (show UInt64.ofNat n < 60 from (lt n 60 (by omega) (by omega)).mpr hn),
      ite_eq_right (big n (by omega)),
      ite_eq_left (show UInt64.ofNat n < 91 from (lt n 91 (by omega) (by omega)).mpr (by omega))]
    simp only [fill, size, e1, someWords_eq, nameWords_eq]
  · intro k hk
    show Core.DeviceTree.word _ _ _ _ _ _ _ _ _ _ _ = _
    unfold Core.DeviceTree.word
    simp only [e1]
    rw [show (60 : UInt64) = .ofNat 60 from rfl, sub _ _ (by omega) (by omega),
      show 60 + k - 60 = k by omega, ite_eq_left ((lt _ _ (by omega) (by omega)).mpr hk),
      show (0x100000000 : UInt64) = .ofNat (2 ^ 32) from rfl, add]
  · intro k hk
    have h := past (61 + k) (by omega) (by omega)
    rw [show 61 + k - 61 = k by omega] at h
    refine ⟨(.ofNat (61 + k) - 91) / 24, h.trans ?_⟩
    dsimp only
    rw [ite_eq_right (big _ (by omega)),
      ite_eq_left (show UInt64.ofNat (61 + k) < 91 from
        (lt _ 91 (by omega) (by omega)).mpr (by omega))]
  · intro c hc k hk
    have h := past (91 + (24 * c + k)) (by omega) (by omega)
    rw [show 91 + (24 * c + k) - 61 = 30 + (24 * c + k) by omega] at h
    refine h.trans ?_
    dsimp only
    rw [show (91 : UInt64) = .ofNat 91 from rfl, sub _ _ (by omega) (by omega),
      show 91 + (24 * c + k) - 91 = 24 * c + k by omega, div _ (by omega), mod _ (by omega),
      show (24 * c + k) / 24 = c by omega, show (24 * c + k) % 24 = k by omega,
      ite_eq_left ((lt _ _ (by omega) (by omega)).mpr hc), add]
  · intro m hm
    have h := past (91 + (24 * p + m)) (by omega) (by omega)
    rw [show 91 + (24 * p + m) - 61 = 30 + (24 * p + m) by omega] at h
    refine ⟨.ofNat (24 * p + m) / 24, h.trans ?_⟩
    dsimp only
    rw [show (91 : UInt64) = .ofNat 91 from rfl, sub _ _ (by omega) (by omega),
      show 91 + (24 * p + m) - 91 = 24 * p + m by omega,
      ite_eq_right (by rw [div _ (by omega), lt _ _ (by omega) (by omega)]; omega),
      ite_eq_right (by rw [lt _ _ (by omega) (by omega)]; omega),
      show (1 : UInt64) = .ofNat 1 from rfl, sub _ _ (by omega) (by omega),
      show (24 : UInt64) = .ofNat 24 from rfl, mul, sub _ _ (by omega) (by omega),
      show 91 + (24 * p + m) - 24 * (p - 1) = 115 + m by omega, spot_eq g (by omega)]
    rfl

/-- Only the words of a processor's node depend on its number. -/
private theorem fill_processor {k : Nat} (hk : k < 2 ^ 32) (h1 : k ≠ 93) (h2 : k ≠ 108)
    (size names i text ram start stop window : UInt64) :
    fill (.ofNat k) size names i text ram start stop window =
      fill (.ofNat k) size names 0 text ram start stop window := by
  have ne : ∀ m : Nat, m < 2 ^ 32 → k ≠ m → (UInt64.ofNat k == .ofNat m) = false := by
    intro m hm h
    rw [beq_eq_false_iff_ne]
    intro e
    have := congrArg UInt64.toNat e
    rw [UInt64.toNat_ofNat_of_lt' (show k < 2 ^ 64 by omega),
      UInt64.toNat_ofNat_of_lt' (show m < 2 ^ 64 by omega)] at this
    exact h this
  unfold fill
  simp only [show (UInt64.ofNat k == 93) = false from ne 93 (by decide) h1,
    show (UInt64.ofNat k == 108) = false from ne 108 (by decide) h2, Bool.false_eq_true, ite_false]

private theorem ite_lt {c : Prop} [Decidable c] {a b m : UInt64} (ha : a < m) (hb : b < m) :
    (if c then a else b) < m := by split <;> assumption

/-- Every word of the filled template is a 32-bit one. -/
private theorem fill_lt {size names i text : UInt64} (hs : size.toNat < 2 ^ 16)
    (low : 14 + names.toNat ≤ size.toNat) (hn : names.toNat ≤ 69)
    (hi : i.toNat < 8) (ht : text.toNat < 2048) (k ram start stop window : UInt64) :
    fill k size names i text ram start stop window < 0x100000000 := by
  have high : ∀ x : UInt64, x >>> 32 < 0x100000000 := by
    intro x
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    have := x.toNat_lt
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this ⊢; omega
  have low : ∀ x : UInt64, x % 0x100000000 < 0x100000000 := by
    intro x
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_mod]
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  unfold fill
  iterate 15 refine ite_lt ?_ ?_; rotate_left
  all_goals first
    | with_reducible exact high _
    | with_reducible exact low _
    | (simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_mul, UInt64.toNat_sub, UInt64.toNat_add,
        UInt64.toNat_shiftLeft, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
        Nat.shiftLeft_eq]; omega)

private theorem map_range_add (f : Nat → UInt32) (a b : Nat) :
    (List.range (a + b)).map f = (List.range a).map f ++ (List.range b).map fun k => f (a + k) := by
  rw [List.range_add, List.map_append, List.map_map]; rfl

private theorem map_range_mul (f : Nat → UInt32) (a n : Nat) :
    (List.range (a * n)).map f =
      (List.range n).flatMap fun c => (List.range a).map fun k => f (a * c + k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, map_range_add, ih, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]

private theorem written_of_lt {w : UInt64} (h : w < 0x100000000) (c : List UInt8) :
    written c w = w.toUInt32 := by unfold written; rw [ite_eq_left h]

/-- The length the core gives. -/
private theorem lengthOf_eq {g : Guest} (h : g.Valid) :
    (lengthOf g).toNat = 4 * (179 + g.commandLine.length / 4 + 24 * g.processors +
      extra g.console g.disk g.network g.shown g.hears + named g.pooled) := by
  obtain ⟨p1, p8⟩ := h.processors
  have ht := h.commandLine
  have hN : ∀ n, n < 2 ^ 64 → (UInt64.ofNat n).toNat = n := fun n h => UInt64.toNat_ofNat_of_lt' h
  have he := extra_le g.console g.disk g.network g.shown g.hears
  have hl := named_cases g.pooled
  unfold lengthOf Core.DeviceTree.length
  rw [ite_eq_left, someWords_eq, nameWords_eq]
  · simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_ofNat',
      UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub]
    rw [hN _ (by omega), hN _ (by omega)]
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega

/-- **The core emits the specification's tree**, word for word. -/
theorem words_eq {g : Guest} (h : g.Valid) : words g = write (tree g) := by
  obtain ⟨p1, p8⟩ := h.processors
  have ht := h.commandLine
  have hN : ∀ n, n < 2 ^ 64 → (UInt64.ofNat n).toNat = n := fun n h => UInt64.toNat_ofNat_of_lt' h
  generalize hT : g.commandLine.length = t at *
  generalize hP : g.processors = p at *
  have hl := lengthOf_eq h
  have hu := named_cases g.pooled
  have he := extra_le g.console g.disk g.network g.shown g.hears
  have htail := tail_eq g.console g.disk g.network g.shown g.hears
  rw [← Guest.pooled] at htail
  generalize hE : extra g.console g.disk g.network g.shown g.hears = e at *
  generalize hM : named g.pooled = m at *
  have hlen : (lengthOf g).toNat / 4 =
      60 + (t / 4 + 1 + (30 + (24 * p + (88 + e + m)))) := by
    rw [hl, hT, hP]; omega
  obtain ⟨c1, c2, c3, c4, c5⟩ := word_cases g ⟨p1, p8⟩ ht
  have hsize : 178 + ((UInt64.ofNat t) / 4 + 1) + 24 * UInt64.ofNat p + .ofNat e + .ofNat m =
      .ofNat (179 + t / 4 + 24 * p + e + m) := by
    apply UInt64.toNat_inj.mp
    rw [hN _ (by omega)]
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_ofNat',
      UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  rw [hE, hM] at c1 c3 c4 c5
  dsimp only at c1 c2 c3 c4 c5
  rw [hsize] at c1 c3 c4 c5
  have hs := hN (179 + t / 4 + 24 * p + e + m) (by omega)
  have lt := fun i hi =>
    @fill_lt (.ofNat (179 + t / 4 + 24 * p + e + m)) (.ofNat m) i (.ofNat t)
    (by omega) (by rw [hN _ (by omega)]; omega) (by rw [hN _ (by omega)]; omega) hi
    (by rw [hN _ (by omega)]; exact ht)
  have at_ : ∀ n k, k < 569 → k ≠ 93 → k ≠ 108 → (∃ i, Core.DeviceTree.word (.ofNat n) (.ofNat p)
      (.ofNat t) g.ramSize g.initramfsStart g.initramfsEnd g.console.toUInt64 g.disk.toUInt64
      g.network.toUInt64 g.window g.hears.toUInt64 =
        fill (.ofNat k) (.ofNat (179 + t / 4 + 24 * p + e + m)) (.ofNat m) i (.ofNat t)
          g.ramSize g.initramfsStart g.initramfsEnd g.window) →
      wordAt g n = (fill (.ofNat k) (.ofNat (179 + t / 4 + 24 * p + e + m)) (.ofNat m) 0
        (.ofNat t) g.ramSize g.initramfsStart g.initramfsEnd g.window).toUInt32 := by
    intro n k hk h1 h2 ⟨i, hi⟩
    unfold wordAt
    rw [hT, hP, hi, fill_processor (by omega) h1 h2, written_of_lt (lt 0 (by decide) _ _ _ _ _)]
  have piece1 : (List.range 60).map (wordAt g) =
      header (164 + t / 4 + 1 + 24 * p + e) m ++ [0, 0, 0, 0] ++ front g := by
    rw [List.map_congr_left fun n hn => at_ n n (by have := List.mem_range.mp hn; omega)
      (by have := List.mem_range.mp hn; omega) (by have := List.mem_range.mp hn; omega)
      (c1 n (List.mem_range.mp hn))]
    have scaled : ∀ x, x ≤ 14 + m →
        (4 * (UInt64.ofNat (179 + t / 4 + 24 * p + e + m) - .ofNat x)).toUInt32 =
        .ofNat (4 * (179 + t / 4 + 24 * p + e + m - x)) := by
      intro x hx
      apply UInt32.toNat_inj.mp
      rw [UInt64.toNat_toUInt32, UInt64.toNat_mul, UInt64.toNat_sub, hN _ (by omega),
        hN _ (by omega), UInt32.toNat_ofNat_of_lt' (by show _ < 2 ^ 32; omega)]
      simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    have h0 := scaled 0 (by omega)
    rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.sub_zero] at h0
    have hbytes : (UInt64.ofNat t + 1).toUInt32 = .ofNat (t + 1) := by
      apply UInt32.toNat_inj.mp
      rw [UInt64.toNat_toUInt32, UInt64.toNat_add, hN _ (by omega),
        UInt32.toNat_ofNat_of_lt' (by show _ < 2 ^ 32; omega)]
      simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    have hnames : (4 * UInt64.ofNat m).toUInt32 = .ofNat (4 * m) := by
      apply UInt32.toNat_inj.mp
      rw [UInt64.toNat_toUInt32, UInt64.toNat_mul, hN _ (by omega),
        UInt32.toNat_ofNat_of_lt' (by show _ < 2 ^ 32; omega)]
      simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    unfold front header structureOffset
    rw [halves_eq, halves_eq, hT, ← hbytes,
      show 56 + 4 * (164 + t / 4 + 1 + 24 * p + e) + 4 * m =
        4 * (179 + t / 4 + 24 * p + e + m - 0) by omega,
      show 56 + 4 * (164 + t / 4 + 1 + 24 * p + e) =
        4 * (179 + t / 4 + 24 * p + e + m - m) by omega,
      show 4 * (164 + t / 4 + 1 + 24 * p + e) =
        4 * (179 + t / 4 + 24 * p + e + m - (14 + m)) by omega,
      ← scaled m (by omega), ← scaled (14 + m) (by omega), ← h0, ← hnames,
      UInt64.ofNat_add 14 m]
    rfl
  have piece2 : ((List.range (t / 4 + 1)).map fun k => wordAt g (60 + k)) =
      pad (g.commandLine ++ [0]) := by
    have hl : (pad (g.commandLine ++ [0])).length = t / 4 + 1 := by
      rw [pad_length, List.length_append, hT, List.length_singleton, wordsFor]; omega
    refine List.ext_getElem (by simp [hl]) fun k h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range]
    unfold wordAt written
    have e : UInt64.ofNat (2 ^ 32 + k) - 0x100000000 = .ofNat k := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub, hN _ (by omega), hN _ (by omega)]
      simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    rw [hT, hP, c2 k (by omega), ite_eq_right, e, hN _ (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h2, Option.getD_some]
    rw [UInt64.lt_iff_toNat_lt, hN _ (by omega)]
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have piece3 : ((List.range 30).map fun k => wordAt g (60 + (t / 4 + 1 + k))) = middle g := by
    rw [List.map_congr_left fun k hk => at_ _ (61 + k) (by have := List.mem_range.mp hk; omega)
      (by have := List.mem_range.mp hk; omega) (by have := List.mem_range.mp hk; omega)
      (c3 k (List.mem_range.mp hk))]
    unfold middle
    rw [halves_eq]
    rfl
  have piece4 : ∀ c < p, ((List.range 24).map fun k =>
      wordAt g (60 + (t / 4 + 1 + (30 + (24 * c + k))))) = node c := by
    intro c hc
    have : ∀ k ∈ List.range 24, wordAt g (60 + (t / 4 + 1 + (30 + (24 * c + k)))) =
        (fill (.ofNat (91 + k)) (.ofNat (179 + t / 4 + 24 * p + e + m)) (.ofNat m) (.ofNat c)
          (.ofNat t) g.ramSize g.initramfsStart g.initramfsEnd g.window).toUInt32 := by
      intro k hk
      unfold wordAt
      rw [hT, hP, c4 c hc k (List.mem_range.mp hk),
        written_of_lt (lt _ (by rw [hN _ (by omega)]; omega) _ _ _ _ _)]
    rw [List.map_congr_left this]
    have digit : ∀ c : Fin 8, word (.ofNat (48 + c)) 0 0 0 =
        ((48 + UInt64.ofNat c) <<< 24).toUInt32 ∧ UInt32.ofNat c = (UInt64.ofNat c).toUInt32 := by
      decide +kernel
    unfold node
    rw [(digit ⟨c, by omega⟩).1, (digit ⟨c, by omega⟩).2]
    rfl
  have piece5 : ((List.range (88 + e + m)).map fun k =>
      wordAt g (60 + (t / 4 + 1 + (30 + (24 * p + k))))) =
      back ++ consoleNode g.console ++ deviceNodes g.disk g.network g.shown g.hears g.window ++
        ([2, 9] ++ strings (names g.pooled)) := by
    have hmem := tail_mem g.console g.disk g.network g.shown g.hears
    rw [List.map_congr_left fun k hk => at_ _
      (spot g.console g.disk g.network g.shown g.hears (115 + k))
      (hmem _ (htail ▸ List.mem_map_of_mem hk)).2
      (by have := (hmem _ (htail ▸ List.mem_map_of_mem hk)).1; omega)
      (by have := (hmem _ (htail ▸ List.mem_map_of_mem hk)).1; omega)
      (c5 k (by have := List.mem_range.mp hk; omega))]
    refine Eq.trans (List.map_map (g := fun k => (fill (.ofNat k) (.ofNat (179 + t / 4 + 24 * p + e + m))
      (.ofNat m) 0 (.ofNat t) g.ramSize g.initramfsStart g.initramfsEnd g.window).toUInt32)
      (f := fun k => spot g.console g.disk g.network g.shown g.hears (115 + k))).symm ?_
    rw [htail, strings_eq]
    unfold tail deviceNodes consoleNode
    simp only [List.map_append, apply_ite (List.map _), List.map_nil]
    rfl
  have hblock : (tree g).structureBlock.length = 164 + t / 4 + 1 + 24 * p + e := by
    have hn : ∀ l : List Nat, (l.flatMap node).length = 24 * l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons i rest ih => rw [List.flatMap_cons, List.length_append, ih]; simp [node]; omega
    rw [structureBlock_eq h]
    simp only [List.length_append, hn, List.length_range, pad_length, hT, hP, wordsFor, front,
      middle, back, halves, List.length_cons, List.length_nil]
    have := deviceNodes_length g.console g.disk g.network g.shown g.hears g.window
    omega
  unfold words write
  rw [hlen, hblock, names_eq h.processors h.hears, show (strings (names g.pooled)).length = m by
      rw [strings_eq, ← hM]; cases g.pooled <;> rfl,
    map_range_add, map_range_add (fun k => wordAt g (60 + k)),
    map_range_add (fun k => wordAt g (60 + (t / 4 + 1 + k))),
    map_range_add (fun k => wordAt g (60 + (t / 4 + 1 + (30 + k)))),
    map_range_mul (fun k => wordAt g (60 + (t / 4 + 1 + (30 + k)))), piece1, piece2, piece3, piece5,
    structureBlock_eq h, hP]
  have hmid : (List.range p).flatMap (fun c => (List.range 24).map fun k =>
      wordAt g (60 + (t / 4 + 1 + (30 + (24 * c + k))))) = (List.range p).flatMap node := by
    rw [List.flatMap_def, List.flatMap_def,
      List.map_congr_left fun c hc => piece4 c (List.mem_range.mp hc)]
  rw [hmid]
  simp only [List.append_assoc]

/-- The core gives the tree's length in bytes, which is never more than 4992. -/
theorem length_eq {g : Guest} (h : g.Valid) :
    (lengthOf g).toNat = 4 * (write (tree g)).length ∧ (lengthOf g).toNat ≤ 4992 := by
  have hl := lengthOf_eq h
  have := h.processors
  have := h.commandLine
  have := extra_le g.console g.disk g.network g.shown g.hears
  have := named_cases g.pooled
  rw [← words_eq h, words, List.length_map, List.length_range]
  omega

/-- The core accepts exactly the guests the board can be, once the command line
has been found to have no zero. -/
theorem valid_iff {g : Guest} (hp : g.processors < 2 ^ 64) (hc : g.commandLine.length < 2 ^ 64) :
    g.Valid ↔ lengthOf g ≠ 0 ∧
      Core.DeviceTree.fits g.ramSize g.initramfsStart g.initramfsEnd g.disk.toUInt64
        g.network.toUInt64 g.window g.hears.toUInt64 = 1 ∧
      (0 : UInt8) ∉ g.commandLine := by
  have hN : ∀ n, n < 2 ^ 64 → (UInt64.ofNat n).toNat = n := fun n h => UInt64.toNat_ofNat_of_lt' h
  have hfits : Core.DeviceTree.fits g.ramSize g.initramfsStart g.initramfsEnd g.disk.toUInt64
        g.network.toUInt64 g.window g.hears.toUInt64 = 1 ↔
      (0 < g.ramSize.toNat ∧ g.ramSize.toNat % 4096 = 0 ∧ ramBase + g.ramSize.toNat ≤ 2 ^ 39) ∧
      (ramBase ≤ g.initramfsStart.toNat ∧ g.initramfsStart.toNat ≤ g.initramfsEnd.toNat ∧
        g.initramfsEnd.toNat ≤ ramBase + g.ramSize.toNat) ∧
      g.poolsEnd ≤ g.initramfsStart.toNat ∧
      (g.window.toNat % 0x200000 = 0 ∧ g.window.toNat ≤ 0x40000000) ∧ (g.hears → g.shown) := by
    unfold Core.DeviceTree.fits Guest.poolsEnd
    simp only [pools_zero, shown_zero, bool_zero, bne]
    unfold ramBase poolSize networkPoolSize
    generalize g.ramSize = ram
    generalize g.initramfsStart = start
    generalize g.initramfsEnd = stop
    generalize g.shown = shown
    generalize g.pooled = pooled
    generalize g.window = window
    cases pooled <;> cases shown <;> cases g.hears <;>
      simp only [Bool.or_false, Bool.or_true, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ite_true, ite_false, Bool.and_true, Bool.and_false, Bool.false_and,
        false_implies, true_implies, and_true, and_false, iff_false] <;>
      (try decide) <;>
      split <;> rename_i hc <;>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
        beq_iff_eq, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.toNat_add,
        UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hc ⊢ <;>
      first
        | exact ⟨fun _ => by omega, fun _ => trivial⟩
        | exact ⟨fun h => absurd h (by decide), fun h => absurd (by omega) hc⟩
  constructor
  · intro h
    refine ⟨fun e => ?_, hfits.mpr ⟨h.ram, h.initramfs, h.pools, h.window, h.hears⟩, h.text⟩
    have := lengthOf_eq h
    rw [e] at this
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this
    omega
  · intro ⟨h1, h2, h3⟩
    obtain ⟨h4, h5, pools, window, hears⟩ := hfits.mp h2
    have h6 : (1 ≤ g.processors ∧ g.processors ≤ 8) ∧ g.commandLine.length < 2048 := by
      unfold lengthOf Core.DeviceTree.length at h1
      split at h1
      · rename_i h
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
          UInt64.toNat_sub] at h
        rw [hN _ hp, hN _ hc] at h
        simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h
        omega
      · exact absurd rfl h1
    exact ⟨h6.1, h4, h5, pools, window, hears, h6.2, h3⟩

end Odo.Refinement.DeviceTree
