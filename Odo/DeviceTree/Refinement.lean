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

/-- The names of a guest's properties, with a disk or without one. -/
noncomputable def names (disk : Bool) : List (List UInt8) :=
  ["#address-cells", "#size-cells", "compatible", "model", "interrupt-parent", "linux,initrd-start",
    "linux,initrd-end", "bootargs", "device_type", "reg", "enable-method", "method",
    "#interrupt-cells", "interrupt-controller", "phandle", "interrupts", "always-on"].map text ++
    if disk then ["ranges", "dma-coherent", "memory-region"].map text else []

theorem names_eq {g : Guest} (h : 1 ≤ g.processors ∧ g.processors ≤ 8) :
    (tree g).names = names g.disk := by
  have key : ∀ (n : Fin 8) (c d : Bool), distinct
      ((tree ⟨n + 1, 0, 0, 0, [], c, d⟩).tokens.filterMap Token.propertyName) = names d := by
    decide +kernel
  have := key ⟨g.processors - 1, by omega⟩ g.console g.disk
  rw [show g.processors - 1 + 1 = g.processors by omega] at this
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

private theorem consoleNode_length (c : Bool) :
    (consoleNode c).length = if c then 28 else 0 := by cases c <;> rfl

/-- The nodes of the disk and its pool, if there is one. -/
private noncomputable def diskNodes (d : Bool) : List UInt32 :=
  if d then
    [1, 0x72657365, 0x72766564, 0x2d6d656d, 0x6f727900, 3, 4, 0, 2, 3, 4, 16, 2, 3, 0, 236, 1,
     0x72657374, 0x72696374, 0x65642d64, 0x6d612d70, 0x6f6f6c40, 0x34303030, 0x30303030, 0, 3, 20,
     28, 0x72657374, 0x72696374, 0x65642d64, 0x6d612d70, 0x6f6f6c00, 3, 16, 132, 0, 0x40000000, 0,
     0x00800000, 3, 4, 204, 2, 2, 2, 1, 0x76697274, 0x696f5f6d, 0x6d696f40, 0x61303030,
     0x30303000, 3, 12, 28, 0x76697274, 0x696f2c6d, 0x6d696f00, 3, 16, 132, 0, 0x0a000000, 0,
     0x00001000, 3, 12, 212, 0, 1, 4, 3, 0, 244, 3, 4, 260, 2, 2]
  else []

private theorem diskNodes_length (d : Bool) :
    (diskNodes d).length = if d then 79 else 0 := by cases d <;> rfl

private theorem tokensOf_append (a b : List Node) :
    tokensOf (a ++ b) = tokensOf a ++ tokensOf b := by
  induction a with
  | nil => rfl
  | cons n rest ih => rw [List.cons_append, tokensOf, tokensOf, ih, List.append_assoc]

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

private theorem tokensOf_disk (d : Bool) :
    (tokensOf (if d then [reserved, disk] else [])).flatMap (Token.words (names d)) =
      diskNodes d := by
  cases d
  · rfl
  · simp only [ite_true, reserved, disk, Node.tokens, tokensOf, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.append_assoc, List.flatMap_cons, List.flatMap_nil,
      cells_words]
    rfl

private theorem tokensOf_console (c d : Bool) :
    (tokensOf (if c then [console] else [])).flatMap (Token.words (names d)) = consoleNode c := by
  cases c
  · rfl
  · simp only [ite_true, console, Node.tokens, tokensOf, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, cells_words]
    cases d <;> rfl

set_option maxRecDepth 2000 in
theorem structureBlock_eq {g : Guest} (h : 1 ≤ g.processors ∧ g.processors ≤ 8) :
    (tree g).structureBlock = front g ++ pad (g.commandLine ++ [0]) ++ middle g ++
      (List.range g.processors).flatMap node ++ back ++ consoleNode g.console ++
        diskNodes g.disk ++ [2, 9] := by
  unfold Node.structureBlock
  rw [names_eq h]
  simp only [tree, chosen, memory, processors, psci, controller, timer, Node.tokens,
    tokensOf_append, tokensOf, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons,
    List.flatMap_append, List.flatMap_nil, cells_words, tokensOf_processors, tokensOf_console,
    tokensOf_disk,
    List.append_assoc]
  have hl : (Token.property ⟨text "bootargs", g.commandLine ++ [0]⟩).words (names g.disk) =
      3 :: .ofNat (g.commandLine.length + 1) :: 108 :: pad (g.commandLine ++ [0]) := by
    simp only [Token.words, List.length_append, List.length_singleton]
    cases g.disk <;> rfl
  rw [hl]
  cases g.disk <;> rfl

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

/-- How many words the console's node takes. -/
private noncomputable def extra (c : Bool) : Nat := if c then 28 else 0

/-- How many words the nodes of the disk and its pool take. -/
private noncomputable def added (d : Bool) : Nat := if d then 79 else 0

/-- How many words the names of properties take. -/
private noncomputable def named (d : Bool) : Nat := if d then 69 else 59

/-- Word `n` as the face writes it. -/
noncomputable def wordAt (g : Guest) (n : Nat) : UInt32 :=
  written g.commandLine (Core.DeviceTree.word (.ofNat n) (.ofNat g.processors)
    (.ofNat g.commandLine.length) g.ramSize g.initramfsStart g.initramfsEnd
    g.console.toUInt64 g.disk.toUInt64)

/-- The length the core gives a guest's tree, in bytes. -/
noncomputable def lengthOf (g : Guest) : UInt64 :=
  Core.DeviceTree.length (.ofNat g.processors) (.ofNat g.commandLine.length) g.console.toUInt64
    g.disk.toUInt64

/-- The tree as the face writes it. -/
noncomputable def words (g : Guest) : List UInt32 :=
  (List.range ((lengthOf g).toNat / 4)).map (wordAt g)

private theorem word_cases {p t : Nat} (c d : Bool) (ram start stop : UInt64) (hp : 1 ≤ p ∧ p ≤ 8)
    (ht : t < 2048) :
    let size := 178 + ((UInt64.ofNat t) / 4 + 1) + 24 * UInt64.ofNat p + .ofNat (extra c) +
      .ofNat (added d) + .ofNat (named d)
    let word := fun n => Core.DeviceTree.word (.ofNat n) (.ofNat p) (.ofNat t) ram start stop
      c.toUInt64 d.toUInt64
    let fill := fun k i => fill (.ofNat k) size (.ofNat (named d)) i (.ofNat t) ram start stop
    (∀ n < 60, ∃ i, word n = fill n i) ∧
    (∀ k < t / 4 + 1, word (60 + k) = .ofNat (2 ^ 32 + k)) ∧
    (∀ k < 30, ∃ i, word (60 + (t / 4 + 1 + k)) = fill (61 + k) i) ∧
    (∀ c < p, ∀ k < 24, word (60 + (t / 4 + 1 + (30 + (24 * c + k)))) = fill (91 + k) (.ofNat c)) ∧
    (∀ k < 86, ∃ i, word (60 + (t / 4 + 1 + (30 + (24 * p + k)))) = fill (115 + k) i) ∧
    (∀ k < extra c, ∃ i,
      word (60 + (t / 4 + 1 + (30 + (24 * p + (86 + k))))) = fill (201 + k) i) ∧
    (∀ k < added d, ∃ i,
      word (60 + (t / 4 + 1 + (30 + (24 * p + (86 + (extra c + k)))))) = fill (229 + k) i) ∧
    (∀ k < 2 + named d, ∃ i,
      word (60 + (t / 4 + 1 + (30 + (24 * p + (86 + (extra c + (added d + k))))))) =
        fill (308 + k) i) := by
  have e2 : Core.DeviceTree.consoleWords c.toUInt64 = .ofNat (extra c) := by cases c <;> rfl
  have e3 : ∀ b : Bool, (b.toUInt64 == 0) = !b := by intro b; cases b <;> rfl
  have e4 : Core.DeviceTree.diskWords d.toUInt64 = .ofNat (added d) := by cases d <;> rfl
  have e5 : Core.DeviceTree.nameWords d.toUInt64 = .ofNat (named d) := by cases d <;> rfl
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
      Core.DeviceTree.word (.ofNat (60 + (t / 4 + 1 + (j - 61)))) (.ofNat p) (.ofNat t) ram start
          stop c.toUInt64 d.toUInt64 =
        let i := (UInt64.ofNat j - 91) / 24
        Odo.Core.DeviceTree.fill (if i < .ofNat p then 91 + (.ofNat j - 91) % 24
          else if UInt64.ofNat j < 91 then .ofNat j
          else
            let k := UInt64.ofNat j - 24 * (.ofNat p - 1)
            let k := if !c && 201 ≤ k then k + 28 else k
            if !d && 229 ≤ k then k + 79 else k)
          (178 + ((UInt64.ofNat t) / 4 + 1) + 24 * UInt64.ofNat p + .ofNat (extra c) +
            .ofNat (added d) + .ofNat (named d)) (.ofNat (named d)) i (.ofNat t) ram start
          stop := by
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
    simp only [e1, e2, e3, e4, e5, ite_eq_right h3, ite_eq_right h4, h5]
  intro size word fill
  -- Past the processors.
  have cut : ∀ (b : Bool) (a from_ by_ : Nat), a < 1000 → from_ < 1000 →
      (if !b && (UInt64.ofNat from_ ≤ .ofNat a) then UInt64.ofNat a + .ofNat by_ else .ofNat a) =
        .ofNat (if b = false ∧ from_ ≤ a then a + by_ else a) := by
    intro b a from_ by_ h1 h2
    have hle : (UInt64.ofNat from_ ≤ .ofNat a) ↔ from_ ≤ a := by
      rw [UInt64.le_iff_toNat_le, hN _ (by omega), hN _ (by omega)]
    have hcut : (!b && decide (UInt64.ofNat from_ ≤ .ofNat a)) = true ↔ b = false ∧ from_ ≤ a := by
      rw [Bool.and_eq_true, decide_eq_true_iff, hle, Bool.not_eq_true']
    by_cases h : b = false ∧ from_ ≤ a
    · rw [ite_eq_left h, ite_eq_left (hcut.mpr h), add]
    · rw [ite_eq_right h, ite_eq_right (mt hcut.mp h)]
  have rest : ∀ m : Nat, m < 300 → ∃ i,
      word (60 + (t / 4 + 1 + (30 + (24 * p + m)))) =
        fill (if d = false ∧ 229 ≤ (if c = false ∧ 201 ≤ 115 + m then 115 + m + 28 else 115 + m)
          then (if c = false ∧ 201 ≤ 115 + m then 115 + m + 28 else 115 + m) + 79
          else if c = false ∧ 201 ≤ 115 + m then 115 + m + 28 else 115 + m) i := by
    intro m hm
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
      show 91 + (24 * p + m) - 24 * (p - 1) = 115 + m by omega,
      show (201 : UInt64) = .ofNat 201 from rfl, show (28 : UInt64) = .ofNat 28 from rfl,
      show (229 : UInt64) = .ofNat 229 from rfl, show (79 : UInt64) = .ofNat 79 from rfl,
      cut c _ _ _ (by omega) (by omega), cut d _ _ _ (by split <;> omega) (by omega)]
    rfl
  have at_ : ∀ m y : Nat, m < 300 →
      (if d = false ∧ 229 ≤ (if c = false ∧ 201 ≤ 115 + m then 115 + m + 28 else 115 + m)
        then (if c = false ∧ 201 ≤ 115 + m then 115 + m + 28 else 115 + m) + 79
        else if c = false ∧ 201 ≤ 115 + m then 115 + m + 28 else 115 + m) = y →
      ∃ i, word (60 + (t / 4 + 1 + (30 + (24 * p + m)))) = fill y i := by
    intro m y hm e
    have h := rest m hm
    rwa [e] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    refine ⟨(.ofNat n - 91) / 24, ?_⟩
    show Core.DeviceTree.word _ _ _ _ _ _ _ _ = _
    unfold Core.DeviceTree.word
    have h1 : ¬ UInt64.ofNat n - 60 < .ofNat (t / 4 + 1) := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, hN _ (by omega), hN _ (by omega)]
      simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    simp only [e1]
    rw [ite_eq_right h1,
      ite_eq_left (show UInt64.ofNat n < 60 from (lt n 60 (by omega) (by omega)).mpr hn),
      ite_eq_right (big n (by omega)),
      ite_eq_left (show UInt64.ofNat n < 91 from (lt n 91 (by omega) (by omega)).mpr (by omega))]
    simp only [fill, size, e1, e2, e4, e5]
  · intro k hk
    show Core.DeviceTree.word _ _ _ _ _ _ _ _ = _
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
  · intro k hk
    refine at_ k _ (by omega) ?_
    cases c <;> cases d <;> simp only [ite_false, true_and, false_and, reduceCtorEq] <;>
      repeat' split
    all_goals omega
  · intro k hk
    cases c
    · exact absurd hk (Nat.not_lt_zero k)
    · have hk : k < 28 := hk
      refine at_ (86 + k) _ (by omega) ?_
      cases d <;> simp only [ite_false, true_and, false_and, reduceCtorEq] <;>
      repeat' split
      all_goals omega
  · intro k hk
    have hc : extra c = if c then 28 else 0 := rfl
    cases d
    · exact absurd hk (Nat.not_lt_zero k)
    · have hk : k < 79 := hk
      refine at_ (86 + (extra c + k)) _ (by rw [hc]; split <;> omega) ?_
      rw [hc]
      cases c <;> simp only [Bool.false_eq_true, ite_true, ite_false, true_and, false_and,
        reduceCtorEq] <;> repeat' split
      all_goals omega
  · intro k hk
    have hc : extra c = if c then 28 else 0 := rfl
    have hd : added d = if d then 79 else 0 := rfl
    have hn : k < 71 := by unfold named at hk; split at hk <;> omega
    refine at_ (86 + (extra c + (added d + k))) _ (by rw [hc, hd]; split <;> split <;> omega) ?_
    rw [hc, hd]
    cases c <;> cases d <;> simp only [Bool.false_eq_true, ite_true, ite_false, true_and,
      false_and, reduceCtorEq] <;> repeat' split
    all_goals omega

/-- Only the words of a processor's node depend on its number. -/
private theorem fill_processor {k : Nat} (hk : k < 2 ^ 32) (h1 : k ≠ 93) (h2 : k ≠ 108)
    (size names i text ram start stop : UInt64) :
    fill (.ofNat k) size names i text ram start stop =
      fill (.ofNat k) size names 0 text ram start stop := by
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
    (hi : i.toNat < 8) (ht : text.toNat < 2048) (k ram start stop : UInt64) :
    fill k size names i text ram start stop < 0x100000000 := by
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
  iterate 14 refine ite_lt ?_ ?_; rotate_left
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

private theorem halves_eq (x : UInt64) :
    halves x = [(x >>> 32).toUInt32, (x % 0x100000000).toUInt32] := by
  unfold halves
  rw [List.cons.injEq, List.cons.injEq]
  refine ⟨rfl, ?_, rfl⟩
  apply UInt32.toNat_inj.mp
  rw [UInt64.toNat_toUInt32, UInt64.toNat_toUInt32, UInt64.toNat_mod]
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega

private theorem written_of_lt {w : UInt64} (h : w < 0x100000000) (c : List UInt8) :
    written c w = w.toUInt32 := by unfold written; rw [ite_eq_left h]

/-- The length the core gives. -/
private theorem lengthOf_eq {g : Guest} (h : g.Valid) :
    (lengthOf g).toNat = 4 * (179 + g.commandLine.length / 4 + 24 * g.processors + extra g.console +
      added g.disk + named g.disk) := by
  obtain ⟨p1, p8⟩ := h.processors
  have ht := h.commandLine
  have hN : ∀ n, n < 2 ^ 64 → (UInt64.ofNat n).toNat = n := fun n h => UInt64.toNat_ofNat_of_lt' h
  have hc : Core.DeviceTree.consoleWords g.console.toUInt64 = .ofNat (extra g.console) := by
    cases g.console <;> rfl
  have hd : Core.DeviceTree.diskWords g.disk.toUInt64 = .ofNat (added g.disk) := by
    cases g.disk <;> rfl
  have hm : Core.DeviceTree.nameWords g.disk.toUInt64 = .ofNat (named g.disk) := by
    cases g.disk <;> rfl
  have he : extra g.console ≤ 28 := by cases g.console <;> decide
  have ha : added g.disk ≤ 79 := by cases g.disk <;> decide
  have hl : named g.disk ≤ 69 := by cases g.disk <;> decide
  unfold lengthOf Core.DeviceTree.length
  rw [ite_eq_left, hc, hd, hm]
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
  have hu : (added g.disk = 0 ∧ named g.disk = 59) ∨ (added g.disk = 79 ∧ named g.disk = 69) := by
    cases g.disk
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
  generalize hE : extra g.console = e at *
  generalize hA : added g.disk = a at *
  generalize hM : named g.disk = m at *
  have he : e ≤ 28 := by subst hE; cases g.console <;> decide
  have hlen : (lengthOf g).toNat / 4 =
      60 + (t / 4 + 1 + (30 + (24 * p + (86 + (e + (a + (2 + m))))))) := by
    rw [hl, hT, hP]; omega
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := word_cases g.console g.disk g.ramSize
    g.initramfsStart g.initramfsEnd ⟨p1, p8⟩ ht
  have hsize : 178 + ((UInt64.ofNat t) / 4 + 1) + 24 * UInt64.ofNat p + .ofNat e + .ofNat a +
      .ofNat m =
      .ofNat (179 + t / 4 + 24 * p + e + a + m) := by
    apply UInt64.toNat_inj.mp
    rw [hN _ (by omega)]
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_ofNat',
      UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  rw [hE, hA, hM] at c1 c3 c4 c5 c6 c7 c8
  dsimp only at c1 c2 c3 c4 c5 c6 c7 c8
  rw [hsize] at c1 c3 c4 c5 c6 c7 c8
  have hs := hN (179 + t / 4 + 24 * p + e + a + m) (by omega)
  have lt := fun i hi =>
    @fill_lt (.ofNat (179 + t / 4 + 24 * p + e + a + m)) (.ofNat m) i (.ofNat t)
    (by omega) (by rw [hN _ (by omega)]; omega) (by rw [hN _ (by omega)]; omega) hi
    (by rw [hN _ (by omega)]; exact ht)
  have at_ : ∀ n k, k < 400 → k ≠ 93 → k ≠ 108 → (∃ i, Core.DeviceTree.word (.ofNat n) (.ofNat p)
      (.ofNat t) g.ramSize g.initramfsStart g.initramfsEnd g.console.toUInt64 g.disk.toUInt64 =
        fill (.ofNat k) (.ofNat (179 + t / 4 + 24 * p + e + a + m)) (.ofNat m) i (.ofNat t)
          g.ramSize g.initramfsStart g.initramfsEnd) →
      wordAt g n = (fill (.ofNat k) (.ofNat (179 + t / 4 + 24 * p + e + a + m)) (.ofNat m) 0
        (.ofNat t) g.ramSize g.initramfsStart g.initramfsEnd).toUInt32 := by
    intro n k hk h1 h2 ⟨i, hi⟩
    unfold wordAt
    rw [hT, hP, hi, fill_processor (by omega) h1 h2, written_of_lt (lt 0 (by decide) _ _ _ _)]
  have piece1 : (List.range 60).map (wordAt g) =
      header (164 + t / 4 + 1 + 24 * p + e + a) m ++ [0, 0, 0, 0] ++ front g := by
    rw [List.map_congr_left fun n hn => at_ n n (by have := List.mem_range.mp hn; omega)
      (by have := List.mem_range.mp hn; omega) (by have := List.mem_range.mp hn; omega)
      (c1 n (List.mem_range.mp hn))]
    have scaled : ∀ x, x ≤ 14 + m →
        (4 * (UInt64.ofNat (179 + t / 4 + 24 * p + e + a + m) - .ofNat x)).toUInt32 =
        .ofNat (4 * (179 + t / 4 + 24 * p + e + a + m - x)) := by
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
      show 56 + 4 * (164 + t / 4 + 1 + 24 * p + e + a) + 4 * m =
        4 * (179 + t / 4 + 24 * p + e + a + m - 0) by omega,
      show 56 + 4 * (164 + t / 4 + 1 + 24 * p + e + a) =
        4 * (179 + t / 4 + 24 * p + e + a + m - m) by omega,
      show 4 * (164 + t / 4 + 1 + 24 * p + e + a) =
        4 * (179 + t / 4 + 24 * p + e + a + m - (14 + m)) by omega,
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
        (fill (.ofNat (91 + k)) (.ofNat (179 + t / 4 + 24 * p + e + a + m)) (.ofNat m) (.ofNat c)
          (.ofNat t) g.ramSize g.initramfsStart g.initramfsEnd).toUInt32 := by
      intro k hk
      unfold wordAt
      rw [hT, hP, c4 c hc k (List.mem_range.mp hk),
        written_of_lt (lt _ (by rw [hN _ (by omega)]; omega) _ _ _ _)]
    rw [List.map_congr_left this]
    have digit : ∀ c : Fin 8, word (.ofNat (48 + c)) 0 0 0 =
        ((48 + UInt64.ofNat c) <<< 24).toUInt32 ∧ UInt32.ofNat c = (UInt64.ofNat c).toUInt32 := by
      decide +kernel
    unfold node
    rw [(digit ⟨c, by omega⟩).1, (digit ⟨c, by omega⟩).2]
    rfl
  have piece5 : ((List.range 86).map fun k => wordAt g (60 + (t / 4 + 1 + (30 + (24 * p + k))))) =
      back := by
    rw [List.map_congr_left fun k hk => at_ _ (115 + k) (by have := List.mem_range.mp hk; omega)
      (by omega) (by omega) (c5 k (List.mem_range.mp hk))]
    rfl
  have piece6 : ((List.range e).map fun k =>
      wordAt g (60 + (t / 4 + 1 + (30 + (24 * p + (86 + k)))))) = consoleNode g.console := by
    rw [List.map_congr_left fun k hk => at_ _ (201 + k) (by have := List.mem_range.mp hk; omega)
      (by omega) (by omega) (c6 k (List.mem_range.mp hk)), ← hE]
    cases g.console <;> rfl
  have piece7 : ((List.range a).map fun k =>
      wordAt g (60 + (t / 4 + 1 + (30 + (24 * p + (86 + (e + k))))))) = diskNodes g.disk := by
    rw [List.map_congr_left fun k hk => at_ _ (229 + k) (by have := List.mem_range.mp hk; omega)
      (by omega) (by omega) (c7 k (List.mem_range.mp hk)), ← hA]
    cases g.disk <;> rfl
  have piece8 : ((List.range (2 + m)).map fun k =>
      wordAt g (60 + (t / 4 + 1 + (30 + (24 * p + (86 + (e + (a + k)))))))) =
      [2, 9] ++ strings (names g.disk) := by
    rw [List.map_congr_left fun k hk => at_ _ (308 + k) (by have := List.mem_range.mp hk; omega)
      (by omega) (by omega) (c8 k (List.mem_range.mp hk)), strings_eq, ← hM]
    cases g.disk <;> rfl
  have hblock : (tree g).structureBlock.length = 164 + t / 4 + 1 + 24 * p + e + a := by
    have hn : ∀ l : List Nat, (l.flatMap node).length = 24 * l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons i rest ih => rw [List.flatMap_cons, List.length_append, ih]; simp [node]; omega
    rw [structureBlock_eq h.processors]
    simp only [List.length_append, hn, consoleNode_length, diskNodes_length,
      List.length_range, pad_length, hT, hP, wordsFor, front,
      middle, back, halves, List.length_cons, List.length_nil]
    rw [← hE, ← hA]; unfold extra added; omega
  unfold words write
  rw [hlen, hblock, names_eq h.processors, show (strings (names g.disk)).length = m by
      rw [strings_eq, ← hM]; cases g.disk <;> rfl,
    map_range_add, map_range_add (fun k => wordAt g (60 + k)),
    map_range_add (fun k => wordAt g (60 + (t / 4 + 1 + k))),
    map_range_add (fun k => wordAt g (60 + (t / 4 + 1 + (30 + k)))),
    map_range_add (fun k => wordAt g (60 + (t / 4 + 1 + (30 + (24 * p + k))))),
    map_range_add (fun k => wordAt g (60 + (t / 4 + 1 + (30 + (24 * p + (86 + k)))))),
    map_range_add (fun k => wordAt g (60 + (t / 4 + 1 + (30 + (24 * p + (86 + (e + k))))))),
    map_range_mul (fun k => wordAt g (60 + (t / 4 + 1 + (30 + k)))), piece1, piece2, piece3, piece5,
    piece6, piece7, piece8, structureBlock_eq h.processors, hP]
  have hmid : (List.range p).flatMap (fun c => (List.range 24).map fun k =>
      wordAt g (60 + (t / 4 + 1 + (30 + (24 * c + k))))) = (List.range p).flatMap node := by
    rw [List.flatMap_def, List.flatMap_def,
      List.map_congr_left fun c hc => piece4 c (List.mem_range.mp hc)]
  rw [hmid]
  simp only [List.append_assoc]

/-- The core gives the tree's length in bytes, which is never more than 4232. -/
theorem length_eq {g : Guest} (h : g.Valid) :
    (lengthOf g).toNat = 4 * (write (tree g)).length ∧ (lengthOf g).toNat ≤ 4232 := by
  have hl := lengthOf_eq h
  have := h.processors
  have := h.commandLine
  have : extra g.console ≤ 28 := by cases g.console <;> decide
  have : added g.disk ≤ 79 := by cases g.disk <;> decide
  have : named g.disk ≤ 69 := by cases g.disk <;> decide
  rw [← words_eq h, words, List.length_map, List.length_range]
  omega

/-- The core accepts exactly the guests the board can be, once the command line
has been found to have no zero. -/
theorem valid_iff {g : Guest} (hp : g.processors < 2 ^ 64) (hc : g.commandLine.length < 2 ^ 64) :
    g.Valid ↔ lengthOf g ≠ 0 ∧
      Core.DeviceTree.fits g.ramSize g.initramfsStart g.initramfsEnd g.disk.toUInt64 = 1 ∧
      (0 : UInt8) ∉ g.commandLine := by
  have hN : ∀ n, n < 2 ^ 64 → (UInt64.ofNat n).toNat = n := fun n h => UInt64.toNat_ofNat_of_lt' h
  have hfits : Core.DeviceTree.fits g.ramSize g.initramfsStart g.initramfsEnd g.disk.toUInt64 = 1 ↔
      (0 < g.ramSize.toNat ∧ g.ramSize.toNat % 4096 = 0 ∧ ramBase + g.ramSize.toNat ≤ 2 ^ 39) ∧
      (ramBase ≤ g.initramfsStart.toNat ∧ g.initramfsStart.toNat ≤ g.initramfsEnd.toNat ∧
        g.initramfsEnd.toNat ≤ ramBase + g.ramSize.toNat) ∧
      (g.disk → ramBase + poolSize ≤ g.initramfsStart.toNat) := by
    unfold Core.DeviceTree.fits ramBase poolSize
    generalize g.ramSize = ram
    generalize g.initramfsStart = start
    generalize g.initramfsEnd = stop
    cases g.disk <;>
      simp only [show ((false.toUInt64 : UInt64) == 0) = true from rfl,
        show ((true.toUInt64 : UInt64) == 0) = false from rfl, Bool.false_eq_true, eq_self,
        ite_true, ite_false] <;>
      split <;> rename_i hc <;>
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq,
        UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.toNat_add,
        UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
        false_implies, true_implies, and_true] at hc ⊢
    · exact ⟨fun _ => by omega, fun _ => trivial⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd (by omega) hc⟩
    · exact ⟨fun _ => by omega, fun _ => trivial⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd (by omega) hc⟩
  constructor
  · intro h
    refine ⟨fun e => ?_, hfits.mpr ⟨h.ram, h.initramfs, h.pool⟩, h.text⟩
    have := lengthOf_eq h
    rw [e] at this
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this
    omega
  · intro ⟨h1, h2, h3⟩
    obtain ⟨h4, h5, h5'⟩ := hfits.mp h2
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
    exact ⟨h6.1, h4, h5, h5', h6.2, h3⟩

end Odo.Refinement.DeviceTree
