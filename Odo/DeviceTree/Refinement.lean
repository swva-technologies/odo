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

theorem tokensOf_append (a b : List Node) :
    tokensOf (a ++ b) = tokensOf a ++ tokensOf b := by
  induction a with
  | nil => rfl
  | cons n rest ih => rw [List.cons_append, tokensOf, tokensOf, ih, List.append_assoc]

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

private theorem cells_words (name : String) (ws : List UInt32) :
    (Token.property (cells name ws)).words names =
      3 :: .ofNat (4 * ws.length) :: .ofNat (4 * place names (text name)) :: ws := by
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

/-- What `chosen` says of the console, if there is one, after the command line. -/
private noncomputable def writeTo (c : Bool) : List UInt32 :=
  if c then
    [3, 16, 276, 0x2f736572, 0x69616c40, 0x39303030, 0x30303000]
  else []

/-- Between that and the processors. -/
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
  [2, 1, 0x70736369, 0, 3, 26, 28, 0x61726d2c, 0x70736369, 0x2d312e30, 0x61726d, 0x2c707363,
   0x692d302e, 0x32000000, 3, 4, 152, 0x68766300, 2, 1, 0x696e7465, 0x72727570, 0x742d636f,
   0x6e74726f, 0x6c6c6572, 0x40383030, 0x30303030, 0, 3, 12, 28, 0x61726d2c, 0x6769632d,
   0x34303000, 3, 4, 160, 3, 3, 0, 180, 3, 32, 132, 0, 0x8000000, 0, 0x1000, 0, 0x8010000, 0,
   0x2000, 3, 4, 204, 1, 2, 1, 0x74696d65, 0x72000000, 3, 16, 28, 0x61726d2c, 0x61726d76,
   0x382d7469, 0x6d657200, 3, 48, 212, 1, 13, 0xff04, 1, 14, 0xff04, 1, 11, 0xff04, 1, 10,
   0xff04, 3, 0, 224, 2, 1, 0x6170622d, 0x636c6f63, 0x6b000000, 3, 12, 28, 0x66697865,
   0x642d636c, 0x6f636b00, 3, 4, 288, 0, 3, 4, 304, 0x16e3600, 3, 4, 204, 5, 2, 1, 0x72746340,
   0x39303130, 0x30303000, 3, 24, 28, 0x61726d2c, 0x706c3033, 0x31006172, 0x6d2c7072, 0x696d6563,
   0x656c6c00, 3, 16, 132, 0, 0x9010000, 0, 0x1000, 3, 4, 320, 5, 3, 9, 328, 0x6170625f,
   0x70636c6b, 0, 2, 1, 0x77617463, 0x68646f67, 0x40393032, 0x30303030, 0, 3, 14, 28, 0x61726d2c,
   0x73627361, 0x2d677764, 0x74000000, 3, 32, 132, 0, 0x9020000, 0, 0x1000, 0, 0x9021000, 0,
   0x1000, 3, 12, 212, 0, 9, 4, 2]

/-- The console's node, if there is one. -/
private noncomputable def consoleNodes (c : Bool) : List UInt32 :=
  if c then
    [1, 0x73657269, 0x616c4039, 0x30303030, 0x30300000, 3, 24, 28, 0x61726d2c, 0x706c3031,
     0x31006172, 0x6d2c7072, 0x696d6563, 0x656c6c00, 3, 16, 132, 0, 0x9000000, 0, 0x1000, 3, 12,
     212, 0, 0, 4, 3, 8, 320, 5, 5, 3, 17, 328, 0x75617274, 0x636c6b00, 0x6170625f, 0x70636c6b,
     0, 2]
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

/-- The pool of the console that is typed to at. -/
private noncomputable def terminalPoolNode : List UInt32 :=
    [1, 0x72657374, 0x72696374, 0x65642d64, 0x6d612d70, 0x6f6f6c40, 0x34306130, 0x30303030, 0, 3,
     20, 28, 0x72657374, 0x72696374, 0x65642d64, 0x6d612d70, 0x6f6f6c00, 3, 16, 132, 0,
     0x40a00000, 0, 0x200000, 3, 4, 204, 7, 2]

/-- The pool for random numbers. -/
private noncomputable def entropyPoolNode : List UInt32 :=
    [1, 0x72657374, 0x72696374, 0x65642d64, 0x6d612d70, 0x6f6f6c40, 0x34306330, 0x30303030, 0, 3,
     20, 28, 0x72657374, 0x72696374, 0x65642d64, 0x6d612d70, 0x6f6f6c00, 3, 16, 132, 0,
     0x40c00000, 0, 0x200000, 3, 4, 204, 8, 2]

/-- The sockets' pool. -/
private noncomputable def socketPoolNode : List UInt32 :=
    [1, 0x72657374, 0x72696374, 0x65642d64, 0x6d612d70, 0x6f6f6c40, 0x34306530, 0x30303030, 0, 3,
     20, 28, 0x72657374, 0x72696374, 0x65642d64, 0x6d612d70, 0x6f6f6c00, 3, 16, 132, 0,
     0x40e00000, 0, 0x200000, 3, 4, 204, 9, 2]

/-- The window's pool. -/
private noncomputable def windowPoolNode (window : UInt64) : List UInt32 :=
    [1, 0x72657374, 0x72696374, 0x65642d64, 0x6d612d70, 0x6f6f6c40, 0x34313230, 0x30303030, 0, 3,
     20, 28, 0x72657374, 0x72696374, 0x65642d64, 0x6d612d70, 0x6f6f6c00, 3, 16, 132, 0,
     0x41200000, 0, (window % 0x100000000).toUInt32, 3, 4, 204, 3, 2]

/-- The RAM that is kept for large buffers. -/
private noncomputable def contiguousNode (ram first common : UInt64) : List UInt32 :=
    [1, 0x6c696e75, 0x782c636d, 0x61000000, 3, 16, 28, 0x73686172, 0x65642d64, 0x6d612d70,
     0x6f6f6c00, 3, 0, 408, 3, 0, 420, 3, 8, 440, 0, 0x2000000, 3, 8, 448, 0, 0x400000, 3, 16, 460,
     0, ((first + common) % 0x100000000).toUInt32,
     ((0x40000000 + ram - (first + common)) >>> 32).toUInt32,
     ((0x40000000 + ram - (first + common)) % 0x100000000).toUInt32, 2]

/-- The pool for variables. -/
private noncomputable def variablesPoolNode (common : UInt64) : List UInt32 :=
    [1, 0x72657374, 0x72696374, 0x65642d64, 0x6d612d70, 0x6f6f6c40,
     (if common == 0 then 0x34313030 else 0x34303030 : UInt64).toUInt32, 0x30303030, 0, 3,
     20, 28, 0x72657374, 0x72696374, 0x65642d64, 0x6d612d70, 0x6f6f6c00, 3, 16, 132, 0,
     (if common == 0 then 0x41000000 else 0x40000000 : UInt64).toUInt32, 0, 0x200000, 3, 4, 204, 10,
     2]

/-- The devices' way to a common pool. -/
private noncomputable def busNode (first common : UInt64) : List UInt32 :=
    [1, 0x646d612d, 0x62757300, 3, 11, 28, 0x73696d70, 0x6c652d62, 0x75730000, 3, 4, 0, 2, 3, 4, 16,
     2, 3, 0, 236, 3, 24, 340, 0, (first % 0x100000000).toUInt32, 0,
     (first % 0x100000000).toUInt32, 0, (common % 0x100000000).toUInt32, 3, 4, 352, 0, 3, 4, 204, 6, 2]

/-- The end of a node, after what names the devices' way to a common pool if there is one. -/
private noncomputable def nodeEnd (w : Bool) : List UInt32 :=
  (if w then [3, 8, 388, 0x646d612d, 0x6d656d00] else []) ++ [2]

/-- The disk, but for its end. -/
private noncomputable def diskNode (common : UInt64) : List UInt32 :=
    [1, 0x76697274, 0x696f5f6d, 0x6d696f40, 0x61303030, 0x30303000, 3, 12, 28, 0x76697274,
     0x696f2c6d, 0x6d696f00, 3, 16, 132, 0, 0xa000000, 0, 0x1000, 3, 12, 212, 0, 1, 4, 3, 0, 244, 3,
     4, (if common == 0 then 260 else 372 : UInt64).toUInt32,
     (if common == 0 then 2 else 6 : UInt64).toUInt32]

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

/-- The network device, but for its end. -/
private noncomputable def networkNode (common : UInt64) : List UInt32 :=
    [1, 0x76697274, 0x696f5f6d, 0x6d696f40, 0x61303034, 0x30303000, 3, 12, 28, 0x76697274,
     0x696f2c6d, 0x6d696f00, 3, 16, 132, 0, 0xa004000, 0, 0x1000, 3, 12, 212, 0, 5, 4, 3, 0, 244, 3,
     4, (if common == 0 then 260 else 372 : UInt64).toUInt32,
     (if common == 0 then 4 else 6 : UInt64).toUInt32]

/-- The console that is typed to at, but for its end. -/
private noncomputable def terminalNode (common : UInt64) : List UInt32 :=
    [1, 0x76697274, 0x696f5f6d, 0x6d696f40, 0x61303035, 0x30303000, 3, 12, 28, 0x76697274,
     0x696f2c6d, 0x6d696f00, 3, 16, 132, 0, 0xa005000, 0, 0x1000, 3, 12, 212, 0, 6, 4, 3, 0, 244,
     3, 4, (if common == 0 then 260 else 372 : UInt64).toUInt32,
     (if common == 0 then 7 else 6 : UInt64).toUInt32]

/-- The source of random numbers, but for its end. -/
private noncomputable def entropyNode (common : UInt64) : List UInt32 :=
    [1, 0x76697274, 0x696f5f6d, 0x6d696f40, 0x61303036, 0x30303000, 3, 12, 28, 0x76697274,
     0x696f2c6d, 0x6d696f00, 3, 16, 132, 0, 0xa006000, 0, 0x1000, 3, 12, 212, 0, 7, 4, 3, 0, 244,
     3, 4, (if common == 0 then 260 else 372 : UInt64).toUInt32,
     (if common == 0 then 8 else 6 : UInt64).toUInt32]

/-- The sockets to other guests, but for their end. -/
private noncomputable def socketNode (common : UInt64) : List UInt32 :=
    [1, 0x76697274, 0x696f5f6d, 0x6d696f40, 0x61303037, 0x30303000, 3, 12, 28, 0x76697274,
     0x696f2c6d, 0x6d696f00, 3, 16, 132, 0, 0xa007000, 0, 0x1000, 3, 12, 212, 0, 8, 4, 3, 0, 244,
     3, 4, (if common == 0 then 260 else 372 : UInt64).toUInt32,
     (if common == 0 then 9 else 6 : UInt64).toUInt32]

/-- The disk for variables. -/
private noncomputable def variablesNode : List UInt32 :=
    [1, 0x76697274, 0x696f5f6d, 0x6d696f40, 0x61303130, 0x30303000, 3, 12, 28, 0x76697274,
     0x696f2c6d, 0x6d696f00, 3, 16, 132, 0, 0xa010000, 0, 0x1000, 3, 12, 212, 0, 10, 4, 3, 0, 244,
     3, 4, 260, 10, 3, 9, 476, 0x72657365, 0x72766564, 0, 2]

/-- The node around the pools, and what is in it. -/
private noncomputable def poolNodes (d l v e o s u w : Bool) (ram first window common : UInt64) :
    List UInt32 :=
  (if d || l || v || e || o || s || u then reservedOpen else []) ++ ((if d && !w then diskPoolNode else
    []) ++
    ((if l && !w then networkPoolNode else []) ++ ((if v && !w then terminalPoolNode else []) ++
    ((if e && !w then entropyPoolNode else []) ++ ((if o && !w then socketPoolNode else []) ++
    ((if s then windowPoolNode window else []) ++
    ((if w then contiguousNode ram first common else []) ++
    ((if u then variablesPoolNode common else []) ++
    if d || l || v || e || o || s || u then [2] else []))))))))

/-- The nodes that only some guests have, but for the console. -/
private noncomputable def deviceNodes (d l v e o s i u w : Bool) (ram first window common : UInt64) :
    List UInt32 :=
  poolNodes d l v e o s u w ram first window common ++ ((if w then busNode first common else []) ++
    ((if d then diskNode common ++ nodeEnd w else []) ++ ((if s then screenNode else []) ++
    ((if i then inputNodes else []) ++ ((if l then networkNode common ++ nodeEnd w else []) ++
    ((if v then terminalNode common ++ nodeEnd w else []) ++
    ((if e then entropyNode common ++ nodeEnd w else []) ++
    ((if o then socketNode common ++ nodeEnd w else []) ++
    if u then variablesNode else []))))))))

private theorem tokensOf_processors (n : Nat) :
    ((tokensOf ((List.range n).map processor)).flatMap (Token.words names)) =
      (List.range n).flatMap node := by
  induction List.range n with
  | nil => rfl
  | cons i rest ih =>
    rw [List.map_cons, tokensOf, List.flatMap_append, ih, List.flatMap_cons]
    congr 1
    simp only [processor, Node.tokens, tokensOf, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.flatMap_cons, List.flatMap_nil, cells_words]
    rfl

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

/-- Whether the guest has a common pool. -/
private noncomputable def shares (g : Guest) : Bool := g.common != 0

private theorem shares_zero (g : Guest) : (g.common == 0) = !shares g := by
  unfold shares bne; rw [Bool.not_not]

private theorem tokens_if {n : Node} {ws : List UInt32} (b : Bool)
    (h : b = true → n.tokens.flatMap (Token.words names) = ws) :
    (tokensOf (if b then [n] else [])).flatMap (Token.words names) = if b then ws else [] := by
  cases b
  · rfl
  · simp only [ite_true, tokensOf, List.append_nil]; exact h rfl

/-- What a node's tokens are made of. -/
local macro "node_words" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [Node.tokens, tokensOf, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.append_assoc, List.append_nil, List.flatMap_cons, List.flatMap_nil,
      cells_words, $l,*]
             try rfl))

private theorem tokensOf_pools {g : Guest} (h : g.Valid) :
    (tokensOf (pools g)).flatMap (Token.words names) =
      (if g.disk then diskPoolNode else []) ++ ((if g.network then networkPoolNode else []) ++
        ((if g.terminal then terminalPoolNode else []) ++
        ((if g.entropy then entropyPoolNode else []) ++
        ((if g.socket then socketPoolNode else []) ++
        if g.shown then windowPoolNode g.window else [])))) := by
  have hw : g.window.toNat < 2 ^ 32 := by have := h.window.2; omega
  unfold pools
  simp only [tokensOf_append, List.flatMap_append, List.append_assoc]
  rw [tokens_if (ws := diskPoolNode) _ fun _ => by node_words [pool],
    tokens_if (ws := networkPoolNode) _ fun _ => by node_words [pool],
    tokens_if (ws := terminalPoolNode) _ fun _ => by node_words [pool],
    tokens_if (ws := entropyPoolNode) _ fun _ => by node_words [pool],
    tokens_if (ws := socketPoolNode) _ fun _ => by node_words [pool],
    tokens_if (ws := windowPoolNode g.window) _ fun _ => by node_words [pool, halves_low hw]]

private theorem commonStart_low (g : Guest) : g.commonStart.toNat ≤ 0x40200000 := by
  unfold Guest.commonStart; cases g.variables <;> decide

private theorem common_low {g : Guest} (h : g.Valid) :
    g.common.toNat < 2 ^ 32 ∧ (g.commonStart + g.common).toNat < 2 ^ 32 := by
  have := h.common.2
  have := commonStart_low g
  unfold mostCommon at *
  rw [UInt64.toNat_add]
  omega

private theorem tokensOf_kept (g : Guest) :
    (tokensOf (if g.variables then [keptPool g] else [])).flatMap (Token.words names) =
      if g.variables then variablesPoolNode g.common else [] := by
  refine tokens_if _ fun _ => ?_
  unfold keptPool variablesPoolNode
  by_cases hz : g.common = 0
  · rw [ite_eq_left hz, hz]
    node_words [pool]
  · rw [ite_eq_right hz, beq_eq_false_iff_ne.mpr hz]
    node_words [pool]

private theorem tokensOf_reserved {g : Guest} (h : g.Valid) :
    (tokensOf (if g.pooled then [reserved g] else [])).flatMap (Token.words names) =
      poolNodes g.disk g.network g.terminal g.entropy g.socket g.shown g.variables
        (shares g) g.ramSize g.commonStart g.window
        g.common := by
  have hp : g.pooled = (g.disk || g.network || g.terminal || g.entropy || g.socket || g.shown ||
    g.variables) := rfl
  unfold poolNodes
  rw [← hp]
  by_cases hz : g.common = 0
  · have hs : shares g = false := by unfold shares; rw [hz]; rfl
    have hi := tokensOf_pools h
    have hk := tokensOf_kept g
    rw [hz] at hk
    rw [hs]
    simp only [Bool.not_false, Bool.and_true, Bool.false_eq_true, ite_false, List.nil_append]
    cases hq : g.pooled
    · rw [hp] at hq
      simp only [Bool.or_eq_false_iff] at hq
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hq
      rw [h1, h2, h3, h4, h5, h6, h7]
      rfl
    · simp only [ite_true, tokensOf, tokensOf_append, reserved, Node.tokens, hz, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons,
        List.flatMap_append, List.flatMap_nil, hi, hk, cells_words,
        List.append_assoc]
      rfl
  · have hs : shares g = true := by unfold shares; exact bne_iff_ne.mpr hz
    have hv : g.shown = false := by unfold Guest.shown; rw [(h.sharers hz).2]; rfl
    have hq : g.pooled = true := by unfold Guest.pooled; rw [(h.sharers hz).1]; rfl
    obtain ⟨hc, hr⟩ := common_low h
    rw [hs, hv, hq]
    unfold contiguousNode
    simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, hz,
      reserved, contiguous, Node.tokens, tokensOf, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil,
      List.flatMap_append, tokensOf_kept, cells_words, halves_low hr,
      halves_eq (.ofNat ramBase + g.ramSize - (g.commonStart + g.common))]
    rfl

private theorem tokensOf_bus {g : Guest} (h : g.Valid) :
    (tokensOf (if g.common = 0 then [] else [bus g])).flatMap (Token.words names) =
      if shares g then busNode g.commonStart g.common else [] := by
  by_cases hz : g.common = 0
  · have hs : shares g = false := by unfold shares; rw [hz]; rfl
    rw [hs, ite_eq_left hz]
    rfl
  · have hs : shares g = true := by unfold shares; exact bne_iff_ne.mpr hz
    rw [hs, ite_eq_right hz]
    unfold busNode
    node_words [bus, halves_low (common_low h).1,
      halves_low (x := g.commonStart) (by have := commonStart_low g; omega), ite_true]

private theorem virtio_words (g : Guest) :
    (disk g).tokens.flatMap (Token.words names) = diskNode g.common ++ nodeEnd (shares g) ∧
    (network g).tokens.flatMap (Token.words names) =
      networkNode g.common ++ nodeEnd (shares g) ∧
    (terminal g).tokens.flatMap (Token.words names) =
      terminalNode g.common ++ nodeEnd (shares g) ∧
    (entropy g).tokens.flatMap (Token.words names) =
      entropyNode g.common ++ nodeEnd (shares g) ∧
    (socket g).tokens.flatMap (Token.words names) =
      socketNode g.common ++ nodeEnd (shares g) := by
  unfold diskNode networkNode terminalNode entropyNode socketNode nodeEnd
  by_cases hz : g.common = 0
  · have hs : shares g = false := by unfold shares; rw [hz]; rfl
    rw [hs]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      node_words [disk, network, terminal, entropy, socket, virtio, reach, hz, beq_self_eq_true,
        ite_true, Bool.false_eq_true, ite_false]
  · have hs : shares g = true := by unfold shares; exact bne_iff_ne.mpr hz
    have hb : (g.common == 0) = false := beq_eq_false_iff_ne.mpr hz
    rw [hs]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      node_words [disk, network, terminal, entropy, socket, virtio, reach, hz, hb, ite_true,
        Bool.false_eq_true, ite_false]

private theorem tokensOf_window {g : Guest} (h : g.Valid) :
    (tokensOf (if g.shown then [screen g] else [])).flatMap (Token.words names) =
        (if g.shown then screenNode else []) ∧
      (tokensOf (if g.hears then [keyboard g, pointer g] else [])).flatMap (Token.words names) =
        if g.hears then inputNodes else [] := by
  have hc : g.shown = true → g.common = 0 := by
    intro hv
    refine Decidable.byContradiction fun hz => ?_
    unfold Guest.shown at hv
    rw [(h.sharers hz).2] at hv
    exact absurd hv (by decide)
  refine ⟨tokens_if _ fun hv => ?_, ?_⟩
  · node_words [screen, virtio, reach, hc hv, ite_true]
  · have hh := h.hears
    cases hi : g.hears
    · rfl
    · rw [ite_eq_left rfl, ite_eq_left rfl]
      node_words [keyboard, pointer, virtio, reach, hc (hh hi), ite_true]

private theorem tokensOf_devices {g : Guest} (h : g.Valid) :
    ((tokensOf (if g.pooled then [reserved g] else [])).flatMap
        (Token.words names) ++
      ((tokensOf (if g.common = 0 then [] else [bus g])).flatMap
        (Token.words names) ++
      ((tokensOf (if g.disk then [disk g] else [])).flatMap
        (Token.words names) ++
      ((tokensOf (if g.shown then [screen g] else [])).flatMap
        (Token.words names) ++
      ((tokensOf (if g.hears then [keyboard g, pointer g] else [])).flatMap
        (Token.words names) ++
      ((tokensOf (if g.network then [network g] else [])).flatMap
        (Token.words names) ++
      ((tokensOf (if g.terminal then [terminal g] else [])).flatMap
        (Token.words names) ++
      ((tokensOf (if g.entropy then [entropy g] else [])).flatMap
        (Token.words names) ++
      ((tokensOf (if g.socket then [socket g] else [])).flatMap
        (Token.words names) ++
      (tokensOf (if g.variables then [variables] else [])).flatMap
        (Token.words names)))))))))) =
      deviceNodes g.disk g.network g.terminal g.entropy g.socket g.shown g.hears g.variables (shares g)
        g.ramSize g.commonStart
        g.window g.common := by
  obtain ⟨v1, v2, v3, v4, v5⟩ := virtio_words g
  rw [tokensOf_reserved h, tokensOf_bus h, tokens_if _ fun _ => v1, (tokensOf_window h).1,
    (tokensOf_window h).2, tokens_if _ fun _ => v2, tokens_if _ fun _ => v3,
    tokens_if _ fun _ => v4, tokens_if _ fun _ => v5,
    tokens_if (ws := variablesNode) _ fun _ => by node_words [variables]]
  rfl

private theorem tokensOf_console (c : Bool) :
    (tokensOf (if c then [console] else [])).flatMap (Token.words names) =
      consoleNodes c := by
  cases c
  · rfl
  · simp only [ite_true, console, Node.tokens, tokensOf, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, cells_words]
    rfl

private theorem writeTo_words (c : Bool) :
    (if c then [Token.property (texts "stdout-path" ["/serial@9000000"])] else []).flatMap
      (Token.words names) = writeTo c := by
  cases c <;> rfl

set_option maxRecDepth 2000 in
theorem structureBlock_eq {g : Guest} (h : g.Valid) :
    (tree g).structureBlock names = front g ++ pad (g.commandLine ++ [0]) ++ writeTo g.console ++
      middle g ++ (List.range g.processors).flatMap node ++ back ++ consoleNodes g.console ++
        deviceNodes g.disk g.network g.terminal g.entropy g.socket g.shown g.hears g.variables (shares g)
          g.ramSize g.commonStart
          g.window g.common ++
          [2, 9] := by
  unfold Node.structureBlock
  rw [← tokensOf_devices h, ← writeTo_words]
  simp only [tree, chosen, memory, processors, psci, controller, timer, clock, rtc, watchdog,
    Node.tokens, tokensOf_append, tokensOf, List.map_cons, apply_ite (List.map _),
    List.map_nil, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons,
    List.flatMap_append, List.flatMap_nil, cells_words, tokensOf_processors, tokensOf_console,
    List.append_assoc]
  have hl : (Token.property ⟨text "bootargs", g.commandLine ++ [0]⟩).words names =
      3 :: .ofNat (g.commandLine.length + 1) :: 108 :: pad (g.commandLine ++ [0]) := by
    simp only [Token.words, List.length_append, List.length_singleton]
    rfl
  rw [hl]
  rfl

private theorem strings_eq : strings names =
    [0x23616464, 0x72657373, 0x2d63656c, 0x6c730000, 0x2373697a, 0x652d6365, 0x6c6c7300, 0x636f6d70,
     0x61746962, 0x6c650000, 0x6d6f6465, 0x6c000000, 0x696e7465, 0x72727570, 0x742d7061, 0x72656e74,
     0, 0x6c696e75, 0x782c696e, 0x69747264, 0x2d737461, 0x72740000, 0x6c696e75, 0x782c696e,
     0x69747264, 0x2d656e64, 0, 0x626f6f74, 0x61726773, 0, 0x64657669, 0x63655f74, 0x79706500,
     0x72656700, 0x656e6162, 0x6c652d6d, 0x6574686f, 0x64000000, 0x6d657468, 0x6f640000, 0x23696e74,
     0x65727275, 0x70742d63, 0x656c6c73, 0, 0x696e7465, 0x72727570, 0x742d636f, 0x6e74726f,
     0x6c6c6572, 0, 0x7068616e, 0x646c6500, 0x696e7465, 0x72727570, 0x74730000, 0x616c7761,
     0x79732d6f, 0x6e000000, 0x72616e67, 0x65730000, 0x646d612d, 0x636f6865, 0x72656e74, 0,
     0x6d656d6f, 0x72792d72, 0x6567696f, 0x6e000000, 0x7374646f, 0x75742d70, 0x61746800, 0x23636c6f,
     0x636b2d63, 0x656c6c73, 0, 0x636c6f63, 0x6b2d6672, 0x65717565, 0x6e637900, 0x636c6f63,
     0x6b730000, 0x636c6f63, 0x6b2d6e61, 0x6d657300, 0x646d612d, 0x72616e67, 0x65730000, 0x23696e74,
     0x6572636f, 0x6e6e6563, 0x742d6365, 0x6c6c7300, 0x696e7465, 0x72636f6e, 0x6e656374, 0x73000000,
     0x696e7465, 0x72636f6e, 0x6e656374, 0x2d6e616d, 0x65730000, 0x72657573, 0x61626c65, 0,
     0x6c696e75, 0x782c636d, 0x612d6465, 0x6661756c, 0x74000000, 0x73697a65, 0, 0x616c6967,
     0x6e6d656e, 0x74000000, 0x616c6c6f, 0x632d7261, 0x6e676573, 0, 0x73746174,
     0x75730000] := by
  decide +kernel

/-! ## The core's words -/

open Odo.Core.DeviceTree (fill template)

/-- What the Rust face writes for an answer of the core's: the word, or a word of
the command line. -/
noncomputable def written (commandLine : List UInt8) (w : UInt64) : UInt32 :=
  if w < 0x100000000 then w.toUInt32
  else (pad (commandLine ++ [0])).getD (w - 0x100000000).toNat 0

/-- How many words `chosen` has on the console. -/
private noncomputable def told (c : Bool) : Nat := if c then 7 else 0

/-- How many words the reservation of a common pool takes. -/
private noncomputable def kept (w : Bool) : Nat := if w then 4 else 0

/-- How many words the nodes that only some guests have take. -/
private noncomputable def extra (c d l v e o s i u w : Bool) : Nat :=
  let device := fun b : Bool => (if b then 33 else 0) + (if b && !w then 29 else 0) +
    if b && w then 5 else 0
  (if c then 41 else 0) + (if d || l || v || e || o || s || u then 17 else 0) + device d + device l +
    device v + device e + device o + (if s then 62 else 0) + (if i then 66 else 0) +
    (if u then 68 else 0) + if w then 73 else 0

private theorem writeTo_told (c : Bool) : (writeTo c).length = told c := by cases c <;> rfl

private theorem told_cases (c : Bool) : c = true ∧ told c = 7 ∨ c = false ∧ told c = 0 := by
  cases c <;> decide

private theorem kept_cases (w : Bool) : w = true ∧ kept w = 4 ∨ w = false ∧ kept w = 0 := by
  cases w <;> decide

/-- A guest with a common pool has no window, so no tree has the nodes of both. -/
private theorem extra_le (c d l v e o s i u w : Bool) :
    extra c d l v e o s i u w ≤ 595 ∧ ((w = true → s = false ∧ i = false) →
      extra c d l v e o s i u w + kept w ≤ 564) := by
  revert c d l v e o s i u w
  decide +kernel

private theorem deviceNodes_length (c d l v e o s i u w : Bool) (ram first window common : UInt64) :
    (consoleNodes c).length + (deviceNodes d l v e o s i u w ram first window common).length =
      extra c d l v e o s i u w := by
  have hc : (consoleNodes c).length = if c then 41 else 0 := by cases c <;> rfl
  have he : (nodeEnd w).length = if w then 6 else 1 := by cases w <;> rfl
  unfold deviceNodes poolNodes
  simp only [List.length_append, apply_ite List.length, hc, he, List.length_nil,
    show reservedOpen.length = 16 from rfl, show diskPoolNode.length = 29 from rfl,
    show networkPoolNode.length = 29 from rfl, show terminalPoolNode.length = 29 from rfl,
    show entropyPoolNode.length = 29 from rfl, show socketPoolNode.length = 29 from rfl,
    show (windowPoolNode window).length = 29 from rfl,
    show (contiguousNode ram first common).length = 35 from rfl,
    show (variablesPoolNode common).length = 29 from rfl, show variablesNode.length = 39 from rfl, show [(2 : UInt32)].length = 1 from rfl,
    show (busNode first common).length = 38 from rfl, show (diskNode common).length = 32 from rfl,
    show screenNode.length = 33 from rfl, show inputNodes.length = 66 from rfl,
    show (networkNode common).length = 32 from rfl, show (terminalNode common).length = 32 from rfl,
    show (entropyNode common).length = 32 from rfl, show (socketNode common).length = 32 from rfl]
  revert c d l v e o s i u w
  decide +kernel

/-- `Core.DeviceTree.skip`, on numbers. -/
private noncomputable def skip (has : Bool) (start words k : Nat) : Nat :=
  if has = false ∧ start ≤ k then k + words else k

/-- `Core.DeviceTree.spot`, on numbers. -/
private noncomputable def spot (c d l v e o s i u w : Bool) (k : Nat) : Nat :=
  let k := skip c 297 41 k
  let k := skip (d || l || v || e || o || s || u) 338 16 k
  let k := skip (d && !w) 354 29 k
  let k := skip (l && !w) 383 29 k
  let k := skip (v && !w) 412 29 k
  let k := skip (e && !w) 441 29 k
  let k := skip (o && !w) 470 29 k
  let k := skip s 499 29 k
  let k := skip w 528 35 k
  let k := skip u 563 29 k
  let k := skip (d || l || v || e || o || s || u) 592 1 k
  let k := skip w 593 38 k
  let k := skip d 631 33 k
  let k := skip (d && w) 663 5 k
  let k := skip s 669 33 k
  let k := skip i 702 66 k
  let k := skip l 768 33 k
  let k := skip (l && w) 800 5 k
  let k := skip v 806 33 k
  let k := skip (v && w) 838 5 k
  let k := skip e 844 33 k
  let k := skip (e && w) 876 5 k
  let k := skip o 882 33 k
  let k := skip (o && w) 914 5 k
  skip u 920 39 k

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

/-- What the Rust face says that a guest has. -/
noncomputable def hasOf (c d l v e o i u : Bool) : UInt64 :=
  c.toUInt64 ||| d.toUInt64 <<< 1 ||| l.toUInt64 <<< 2 ||| i.toUInt64 <<< 3 |||
    v.toUInt64 <<< 4 ||| e.toUInt64 <<< 5 ||| o.toUInt64 <<< 6 ||| u.toUInt64 <<< 7

/-- The same, for a guest. -/
noncomputable def has (g : Guest) : UInt64 :=
  hasOf g.console g.disk g.network g.terminal g.entropy g.socket g.hears g.variables

private theorem hasOf_zero : ∀ c d l v e o i u : Bool,
    (Core.DeviceTree.console (hasOf c d l v e o i u) == 0) = !c ∧
    (Core.DeviceTree.disk (hasOf c d l v e o i u) == 0) = !d ∧
    (Core.DeviceTree.network (hasOf c d l v e o i u) == 0) = !l ∧
    (Core.DeviceTree.terminal (hasOf c d l v e o i u) == 0) = !v ∧
    (Core.DeviceTree.entropy (hasOf c d l v e o i u) == 0) = !e ∧
    (Core.DeviceTree.socket (hasOf c d l v e o i u) == 0) = !o ∧
    (Core.DeviceTree.hears (hasOf c d l v e o i u) == 0) = !i ∧
    (Core.DeviceTree.variables (hasOf c d l v e o i u) == 0) = !u ∧
    (Core.DeviceTree.served (hasOf c d l v e o i u) == 0) = !(d || l || v || e || o) ∧
    (hasOf c d l v e o i u &&& 246 == 0) = !(d || l || v || e || o || u) := by
  decide +kernel

private theorem console_zero (g : Guest) :
    (Core.DeviceTree.console (has g) == 0) = !g.console :=
  (hasOf_zero _ _ _ _ _ _ _ _).1

private theorem disk_zero (g : Guest) :
    (Core.DeviceTree.disk (has g) == 0) = !g.disk :=
  (hasOf_zero _ _ _ _ _ _ _ _).2.1

private theorem network_zero (g : Guest) :
    (Core.DeviceTree.network (has g) == 0) = !g.network :=
  (hasOf_zero _ _ _ _ _ _ _ _).2.2.1

private theorem terminal_zero (g : Guest) :
    (Core.DeviceTree.terminal (has g) == 0) = !g.terminal :=
  (hasOf_zero _ _ _ _ _ _ _ _).2.2.2.1

private theorem entropy_zero (g : Guest) :
    (Core.DeviceTree.entropy (has g) == 0) = !g.entropy :=
  (hasOf_zero _ _ _ _ _ _ _ _).2.2.2.2.1

private theorem socket_zero (g : Guest) :
    (Core.DeviceTree.socket (has g) == 0) = !g.socket :=
  (hasOf_zero _ _ _ _ _ _ _ _).2.2.2.2.2.1

private theorem hears_zero (g : Guest) :
    (Core.DeviceTree.hears (has g) == 0) = !g.hears :=
  (hasOf_zero _ _ _ _ _ _ _ _).2.2.2.2.2.2.1

private theorem variables_zero (g : Guest) :
    (Core.DeviceTree.variables (has g) == 0) = !g.variables :=
  (hasOf_zero _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.1

private theorem served_zero (g : Guest) : (Core.DeviceTree.served (has g) == 0) = !g.served :=
  (hasOf_zero _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.2.1

/-- Where the core lets a common pool begin. -/
private theorem first_eq (g : Guest) : Core.DeviceTree.first (has g) = g.commonStart := by
  unfold Core.DeviceTree.first Guest.commonStart
  rw [variables_zero]
  cases g.variables <;> rfl

private theorem shown_zero (g : Guest) : (g.window == 0) = !g.shown := by
  unfold Guest.shown bne; rw [Bool.not_not]

private theorem pools_zero (g : Guest) :
    (Core.DeviceTree.pools (has g) g.window == 0) = !g.pooled := by
  have hz : (has g &&& 246 == 0) = !(g.served || g.variables) :=
    (hasOf_zero _ _ _ _ _ _ _ _).2.2.2.2.2.2.2.2.2
  unfold Core.DeviceTree.pools Guest.pooled
  rw [hz]
  cases g.served <;> cases g.variables
  · rw [Bool.or_false, Bool.false_or, Bool.or_false]; exact shown_zero g
  all_goals cases g.shown <;> rfl

private theorem own_zero {g : Guest} {x : UInt64} {b : Bool} (h : (x == 0) = !b) :
    (Core.DeviceTree.own x g.common == 0) = !(b && !shares g) := by
  unfold Core.DeviceTree.own
  rw [shares_zero]
  cases shares g
  · rw [Bool.not_false, ite_eq_left rfl, h, Bool.and_true]
  · rw [Bool.not_true, ite_eq_right (by decide), Bool.and_false]; rfl

private theorem both_zero {g : Guest} {x : UInt64} {b : Bool} (h : (x == 0) = !b) :
    (Core.DeviceTree.both x g.common == 0) = !(b && shares g) := by
  unfold Core.DeviceTree.both
  rw [h]
  cases b
  · rfl
  · exact shares_zero g

private theorem spot_eq (g : Guest) {k : Nat} (h : k < 1100) :
    Core.DeviceTree.spot (has g) g.window g.common (.ofNat k) =
      .ofNat (spot g.console g.disk g.network g.terminal g.entropy g.socket g.shown g.hears g.variables
        (shares g) k) := by
  unfold Core.DeviceTree.spot spot
  dsimp only
  rw [show (g.disk || g.network || g.terminal || g.entropy || g.socket || g.shown ||
    g.variables) = g.pooled from rfl]
  have a1 := skip_le g.console 297 41 k
  generalize e1 : skip g.console 297 41 k = k1 at *
  have a2 := skip_le g.pooled 338 16 k1
  generalize e2 : skip g.pooled 338 16 k1 = k2 at *
  have a3 := skip_le (g.disk && !shares g) 354 29 k2
  generalize e3 : skip (g.disk && !shares g) 354 29 k2 = k3 at *
  have a4 := skip_le (g.network && !shares g) 383 29 k3
  generalize e4 : skip (g.network && !shares g) 383 29 k3 = k4 at *
  have a5 := skip_le (g.terminal && !shares g) 412 29 k4
  generalize e5 : skip (g.terminal && !shares g) 412 29 k4 = k5 at *
  have a6 := skip_le (g.entropy && !shares g) 441 29 k5
  generalize e6 : skip (g.entropy && !shares g) 441 29 k5 = k6 at *
  have a7 := skip_le (g.socket && !shares g) 470 29 k6
  generalize e7 : skip (g.socket && !shares g) 470 29 k6 = k7 at *
  have a8 := skip_le g.shown 499 29 k7
  generalize e8 : skip g.shown 499 29 k7 = k8 at *
  have a9 := skip_le (shares g) 528 35 k8
  generalize e9 : skip (shares g) 528 35 k8 = k9 at *
  have a10 := skip_le g.variables 563 29 k9
  generalize e10 : skip g.variables 563 29 k9 = k10 at *
  have a11 := skip_le g.pooled 592 1 k10
  generalize e11 : skip g.pooled 592 1 k10 = k11 at *
  have a12 := skip_le (shares g) 593 38 k11
  generalize e12 : skip (shares g) 593 38 k11 = k12 at *
  have a13 := skip_le g.disk 631 33 k12
  generalize e13 : skip g.disk 631 33 k12 = k13 at *
  have a14 := skip_le (g.disk && shares g) 663 5 k13
  generalize e14 : skip (g.disk && shares g) 663 5 k13 = k14 at *
  have a15 := skip_le g.shown 669 33 k14
  generalize e15 : skip g.shown 669 33 k14 = k15 at *
  have a16 := skip_le g.hears 702 66 k15
  generalize e16 : skip g.hears 702 66 k15 = k16 at *
  have a17 := skip_le g.network 768 33 k16
  generalize e17 : skip g.network 768 33 k16 = k17 at *
  have a18 := skip_le (g.network && shares g) 800 5 k17
  generalize e18 : skip (g.network && shares g) 800 5 k17 = k18 at *
  have a19 := skip_le g.terminal 806 33 k18
  generalize e19 : skip g.terminal 806 33 k18 = k19 at *
  have a20 := skip_le (g.terminal && shares g) 838 5 k19
  generalize e20 : skip (g.terminal && shares g) 838 5 k19 = k20 at *
  have a21 := skip_le g.entropy 844 33 k20
  generalize e21 : skip g.entropy 844 33 k20 = k21 at *
  have a22 := skip_le (g.entropy && shares g) 876 5 k21
  generalize e22 : skip (g.entropy && shares g) 876 5 k21 = k22 at *
  have a23 := skip_le g.socket 882 33 k22
  generalize e23 : skip g.socket 882 33 k22 = k23 at *
  have a24 := skip_le (g.socket && shares g) 914 5 k23
  generalize e24 : skip (g.socket && shares g) 914 5 k23 = k24 at *
  rw [show Core.DeviceTree.skip _ 297 41 _ = _ from skip_eq (start := 297) (words := 41)
      (console_zero g) (by omega) (by omega), e1,
    show Core.DeviceTree.skip _ 338 16 _ = _ from skip_eq (start := 338) (words := 16)
      (pools_zero g) (by omega) (by omega), e2,
    show Core.DeviceTree.skip _ 354 29 _ = _ from skip_eq (start := 354) (words := 29)
      (own_zero (disk_zero g)) (by omega) (by omega), e3,
    show Core.DeviceTree.skip _ 383 29 _ = _ from skip_eq (start := 383) (words := 29)
      (own_zero (network_zero g)) (by omega) (by omega), e4,
    show Core.DeviceTree.skip _ 412 29 _ = _ from skip_eq (start := 412) (words := 29)
      (own_zero (terminal_zero g)) (by omega) (by omega), e5,
    show Core.DeviceTree.skip _ 441 29 _ = _ from skip_eq (start := 441) (words := 29)
      (own_zero (entropy_zero g)) (by omega) (by omega), e6,
    show Core.DeviceTree.skip _ 470 29 _ = _ from skip_eq (start := 470) (words := 29)
      (own_zero (socket_zero g)) (by omega) (by omega), e7,
    show Core.DeviceTree.skip _ 499 29 _ = _ from skip_eq (start := 499) (words := 29)
      (shown_zero g) (by omega) (by omega), e8,
    show Core.DeviceTree.skip _ 528 35 _ = _ from skip_eq (start := 528) (words := 35)
      (shares_zero g) (by omega) (by omega), e9,
    show Core.DeviceTree.skip _ 563 29 _ = _ from skip_eq (start := 563) (words := 29)
      (variables_zero g) (by omega) (by omega), e10,
    show Core.DeviceTree.skip _ 592 1 _ = _ from skip_eq (start := 592) (words := 1)
      (pools_zero g) (by omega) (by omega), e11,
    show Core.DeviceTree.skip _ 593 38 _ = _ from skip_eq (start := 593) (words := 38)
      (shares_zero g) (by omega) (by omega), e12,
    show Core.DeviceTree.skip _ 631 33 _ = _ from skip_eq (start := 631) (words := 33)
      (disk_zero g) (by omega) (by omega), e13,
    show Core.DeviceTree.skip _ 663 5 _ = _ from skip_eq (start := 663) (words := 5)
      (both_zero (disk_zero g)) (by omega) (by omega), e14,
    show Core.DeviceTree.skip _ 669 33 _ = _ from skip_eq (start := 669) (words := 33)
      (shown_zero g) (by omega) (by omega), e15,
    show Core.DeviceTree.skip _ 702 66 _ = _ from skip_eq (start := 702) (words := 66)
      (hears_zero g) (by omega) (by omega), e16,
    show Core.DeviceTree.skip _ 768 33 _ = _ from skip_eq (start := 768) (words := 33)
      (network_zero g) (by omega) (by omega), e17,
    show Core.DeviceTree.skip _ 800 5 _ = _ from skip_eq (start := 800) (words := 5)
      (both_zero (network_zero g)) (by omega) (by omega), e18,
    show Core.DeviceTree.skip _ 806 33 _ = _ from skip_eq (start := 806) (words := 33)
      (terminal_zero g) (by omega) (by omega), e19,
    show Core.DeviceTree.skip _ 838 5 _ = _ from skip_eq (start := 838) (words := 5)
      (both_zero (terminal_zero g)) (by omega) (by omega), e20,
    show Core.DeviceTree.skip _ 844 33 _ = _ from skip_eq (start := 844) (words := 33)
      (entropy_zero g) (by omega) (by omega), e21,
    show Core.DeviceTree.skip _ 876 5 _ = _ from skip_eq (start := 876) (words := 5)
      (both_zero (entropy_zero g)) (by omega) (by omega), e22,
    show Core.DeviceTree.skip _ 882 33 _ = _ from skip_eq (start := 882) (words := 33)
      (socket_zero g) (by omega) (by omega), e23,
    show Core.DeviceTree.skip _ 914 5 _ = _ from skip_eq (start := 914) (words := 5)
      (both_zero (socket_zero g)) (by omega) (by omega), e24]
  exact skip_eq (start := 920) (words := 39) (variables_zero g) (by omega) (by omega)

/-- Words of the template, from one on. -/
private noncomputable def places (start words : Nat) : List Nat :=
  (List.range words).map (start + ·)

/-- The words of a device's node, of which the last but one may be about a common pool. -/
private noncomputable def deviceAt (b w : Bool) (start : Nat) : List Nat :=
  if b then places start 32 ++ ((if w then places (start + 32) 5 else []) ++
    places (start + 37) 1) else []

/-- The words of the template that a tree has after its processors. -/
private noncomputable def tail (c d l v e o s i u w : Bool) : List Nat :=
  places 126 171 ++ (if c then places 297 41 else []) ++
    (((if d || l || v || e || o || s || u then places 338 16 else []) ++
    ((if d && !w then places 354 29 else []) ++
    ((if l && !w then places 383 29 else []) ++ ((if v && !w then places 412 29 else []) ++
    ((if e && !w then places 441 29 else []) ++ ((if o && !w then places 470 29 else []) ++
    ((if s then places 499 29 else []) ++ ((if w then places 528 35 else []) ++
    ((if u then places 563 29 else []) ++
    if d || l || v || e || o || s || u then places 592 1 else []))))))))) ++
    ((if w then places 593 38 else []) ++ (deviceAt d w 631 ++
    ((if s then places 669 33 else []) ++ ((if i then places 702 66 else []) ++
    (deviceAt l w 768 ++ (deviceAt v w 806 ++ (deviceAt e w 844 ++ (deviceAt o w 882 ++
    if u then places 920 39 else []))))))))) ++
  places 959 123

/-- Pieces of the template one after another from word `a` on: whether a guest has each, and how
many words it is.  This leaves out those that the guest does not have. -/
private noncomputable def spots : List (Bool × Nat) → Nat → Nat → Nat
  | [], _, k => k
  | (b, n) :: rest, a, k => spots rest (a + n) (skip b a n k)

/-- The words of the pieces that a guest has. -/
private noncomputable def had : List (Bool × Nat) → Nat → List Nat
  | [], _ => []
  | (b, n) :: rest, a => (if b then places a n else []) ++ had rest (a + n)

/-- How many those are. -/
private noncomputable def count : List (Bool × Nat) → Nat
  | [] => 0
  | (b, n) :: rest => (if b then n else 0) + count rest

/-- How many words all the pieces are. -/
private noncomputable def whole : List (Bool × Nat) → Nat
  | [] => 0
  | (_, n) :: rest => n + whole rest

private theorem spots_before (pieces : List (Bool × Nat)) {a k : Nat} (h : k < a) :
    spots pieces a k = k := by
  induction pieces generalizing a with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨b, n⟩ := p
    have hs : skip b a n k = k := by unfold skip; rw [ite_eq_right (by omega)]
    rw [spots, hs, ih (by omega)]

private theorem places_add (a m n : Nat) :
    places a (m + n) = places a m ++ places (a + m) n := by
  unfold places
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  exact List.map_congr_left fun k _ => (Nat.add_assoc a m k).symm

/-- The words up to the end of the pieces, and `m` after it, are those that the guest has. -/
private theorem spots_eq (pieces : List (Bool × Nat)) (a m : Nat) :
    (places a (count pieces + m)).map (spots pieces a) =
      had pieces a ++ places (a + whole pieces) m := by
  induction pieces generalizing a with
  | nil =>
    rw [count, Nat.zero_add]
    exact List.map_id _
  | cons p rest ih =>
    obtain ⟨b, n⟩ := p
    have next : ∀ x, (places a x).map (fun k => k + n) = places (a + n) x := by
      intro x
      unfold places
      rw [List.map_map]
      exact List.map_congr_left fun k _ => by show a + k + n = a + n + k; omega
    cases b
    · have hs : ∀ k ∈ places a (count rest + m), spots ((false, n) :: rest) a k =
          spots rest (a + n) (k + n) := by
        intro k hk
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hk
        rw [spots, skip, ite_eq_left ⟨rfl, by omega⟩]
      simp only [count, had, whole, Bool.false_eq_true, ite_false, Nat.zero_add, List.nil_append]
      rw [List.map_congr_left hs, ← Nat.add_assoc, ← ih (a + n), ← next, List.map_map]
      rfl
    · have hs : ∀ k, spots ((true, n) :: rest) a k = spots rest (a + n) k := by
        intro k
        rw [spots, skip, ite_eq_right (by simp)]
      simp only [count, had, whole, ite_true]
      rw [List.map_congr_left fun k _ => hs k, Nat.add_assoc, places_add, List.map_append,
        ih (a + n), List.append_assoc, Nat.add_assoc]
      congr 1
      refine (List.map_congr_left fun k hk => ?_).trans (List.map_id _)
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
      exact spots_before rest (by have := List.mem_range.mp hx; omega)

private theorem had_bounds (pieces : List (Bool × Nat)) {a k : Nat} (h : k ∈ had pieces a) :
    a ≤ k ∧ k < a + whole pieces := by
  induction pieces generalizing a with
  | nil => cases h
  | cons p rest ih =>
    obtain ⟨b, n⟩ := p
    rw [had, List.mem_append] at h
    rw [whole]
    rcases h with h | h
    · cases b
      · cases h
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
        have := List.mem_range.mp hx
        omega
    · have := ih h; omega

/-- The pieces of the template after the processors, but for its end. -/
private noncomputable def pieces (c d l v e o s i u w : Bool) : List (Bool × Nat) :=
  let p := d || l || v || e || o || s || u
  [(true, 171), (c, 41), (p, 16), (d && !w, 29), (l && !w, 29), (v && !w, 29), (e && !w, 29),
    (o && !w, 29), (s, 29), (w, 35), (u, 29), (p, 1), (w, 38), (d, 32), (d && w, 5), (d, 1), (s, 33), (i,
      66), (l, 32),
    (l && w, 5),
    (l, 1), (v, 32), (v && w, 5), (v, 1), (e, 32), (e && w, 5), (e, 1),
    (o, 32), (o && w, 5), (o, 1), (u, 39)]

/-- The core leaves out a device's node but for five words, and then those if the guest does
not have them.  That is to leave out three pieces. -/
private theorem skip_device (b w : Bool) (a k : Nat) :
    skip (b && w) (a + 32) 5 (skip b a 33 k) =
      skip b (a + 37) 1 (skip (b && w) (a + 32) 5 (skip b a 32 k)) := by
  unfold skip
  cases b <;> cases w <;>
    simp only [Bool.and_true, Bool.and_false, true_and, false_and, ite_false,
      Bool.true_eq_false] <;>
    (repeat' split) <;> omega

private theorem spot_pieces (c d l v e o s i u w : Bool) (k : Nat) :
    spot c d l v e o s i u w k = spots (pieces c d l v e o s i u w) 126 k := by
  unfold spot
  dsimp only
  rw [skip_device o w 882, skip_device e w 844, skip_device v w 806, skip_device l w 768,
    skip_device d w 631]
  simp only [pieces, spots]
  rw [show skip true 126 171 k = k from ite_eq_right (by simp)]

private theorem tail_had (c d l v e o s i u w : Bool) :
    tail c d l v e o s i u w = had (pieces c d l v e o s i u w) 126 ++ places 959 123 := by
  have device : ∀ (b : Bool) (a : Nat), deviceAt b w a = (if b then places a 32 else []) ++
      ((if b && w then places (a + 32) 5 else []) ++ if b then places (a + 37) 1 else []) := by
    intro b a
    unfold deviceAt
    cases b <;> cases w <;> rfl
  unfold tail
  simp only [pieces, had, device, List.append_assoc, List.append_nil, ite_true]

private theorem pieces_whole (c d l v e o s i u w : Bool) :
    whole (pieces c d l v e o s i u w) = 833 := by
  simp only [pieces, whole]

private theorem pieces_count : ∀ c d l v e o s i u w : Bool,
    count (pieces c d l v e o s i u w) = 171 + extra c d l v e o s i u w := by
  decide +kernel

private theorem tail_eq (c d l v e o s i u w : Bool) :
    (List.range (294 + extra c d l v e o s i u w)).map
      (fun k => spot c d l v e o s i u w (126 + k)) = tail c d l v e o s i u w := by
  have h := spots_eq (pieces c d l v e o s i u w) 126 123
  rw [pieces_count, pieces_whole, ← tail_had] at h
  rw [← h, Nat.add_right_comm 171]
  unfold places
  rw [List.map_map]
  exact List.map_congr_left fun k _ => spot_pieces _ _ _ _ _ _ _ _ _ _ _

private theorem tail_mem (c d l v e o s i u w : Bool) :
    ∀ k ∈ tail c d l v e o s i u w, 126 ≤ k ∧ k < 1082 := by
  intro k hk
  rw [tail_had, List.mem_append] at hk
  rcases hk with hk | hk
  · have := had_bounds _ hk
    rw [pieces_whole] at this
    omega
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
    have := List.mem_range.mp hx
    omega

private theorem part_eq {has : UInt64} {b : Bool} (h : (has == 0) = !b) (words : Nat) :
    Core.DeviceTree.part has (.ofNat words) = .ofNat (if b then words else 0) := by
  unfold Core.DeviceTree.part
  rw [h]
  cases b <;> rfl

private theorem device_eq {g : Guest} {x : UInt64} {b : Bool} (h : (x == 0) = !b) :
    Core.DeviceTree.device x g.common = .ofNat ((if b then 33 else 0) +
      (if b && !shares g then 29 else 0) + if b && shares g then 5 else 0) := by
  unfold Core.DeviceTree.device
  rw [show Core.DeviceTree.part x 33 = _ from part_eq h 33,
    show Core.DeviceTree.part _ 29 = _ from part_eq (own_zero h) 29,
    show Core.DeviceTree.part _ 5 = _ from part_eq (both_zero h) 5,
    UInt64.ofNat_add, UInt64.ofNat_add]

private theorem someWords_eq (g : Guest) :
    Core.DeviceTree.someWords (has g) g.window g.common =
      .ofNat (kept (shares g) + told g.console +
        extra g.console g.disk g.network g.terminal g.entropy g.socket g.shown g.hears g.variables (shares g))
          := by
  unfold Core.DeviceTree.someWords
  rw [show Core.DeviceTree.part _ 48 = _ from part_eq (console_zero g) 48,
    show Core.DeviceTree.part _ 17 = _ from part_eq (pools_zero g) 17,
    device_eq (disk_zero g), device_eq (network_zero g), device_eq (terminal_zero g),
    device_eq (entropy_zero g), device_eq (socket_zero g),
    show Core.DeviceTree.part g.window 62 = _ from part_eq (shown_zero g) 62,
    show Core.DeviceTree.part _ 66 = _ from part_eq (hears_zero g) 66,
    show Core.DeviceTree.part g.common 77 = _ from part_eq (shares_zero g) 77,
    show Core.DeviceTree.part _ 68 = _ from part_eq (variables_zero g) 68]
  simp only [← UInt64.ofNat_add]
  congr 1
  have h1 : (if g.console then 48 else 0) = told g.console + if g.console then 41 else 0 := by
    cases g.console <;> rfl
  have h2 : (if shares g then 77 else 0) = kept (shares g) + if shares g then 73 else 0 := by
    cases shares g <;> rfl
  rw [h1, h2]
  dsimp only [extra]
  rw [show (g.disk || g.network || g.terminal || g.entropy || g.socket || g.shown ||
    g.variables) = g.pooled from rfl]
  omega

/-- Word `n` as the face writes it. -/
noncomputable def wordAt (g : Guest) (n : Nat) : UInt32 :=
  written g.commandLine (Core.DeviceTree.word (.ofNat n) (.ofNat g.processors)
    (.ofNat g.commandLine.length) g.ramSize g.initramfsStart g.initramfsEnd
    (has g) g.window g.common)

/-- The same, if `n` counts the reservation of a common pool also where there is none. -/
private noncomputable def countedAt (g : Guest) (n : Nat) : UInt32 :=
  written g.commandLine (Core.DeviceTree.counted (.ofNat n) (.ofNat g.processors)
    (.ofNat g.commandLine.length) g.ramSize g.initramfsStart g.initramfsEnd
    (has g) g.window g.common)

private theorem wordAt_eq (g : Guest) {n : Nat} (h : n < 2000) :
    wordAt g n = countedAt g (skip (shares g) 10 4 n) := by
  unfold wordAt countedAt Core.DeviceTree.word
  rw [show Core.DeviceTree.skip _ 10 4 _ = _ from
    skip_eq (start := 10) (words := 4) (shares_zero g) (by omega) (by omega)]

/-- The length the core gives a guest's tree, in bytes. -/
noncomputable def lengthOf (g : Guest) : UInt64 :=
  Core.DeviceTree.length (.ofNat g.processors) (.ofNat g.commandLine.length) (has g) g.window
    g.common

/-- The tree as the face writes it. -/
noncomputable def words (g : Guest) : List UInt32 :=
  (List.range ((lengthOf g).toNat / 4)).map (wordAt g)

private theorem word_cases (g : Guest) {p t : Nat} (hp : 1 ≤ p ∧ p ≤ 8) (ht : t < 2048) :
    let size := 384 + ((UInt64.ofNat t) / 4 + 1) + 24 * UInt64.ofNat p +
      .ofNat (kept (shares g) + told g.console + extra g.console g.disk g.network g.terminal
        g.entropy g.socket g.shown g.hears g.variables (shares g))
    let word := fun n => Core.DeviceTree.counted (.ofNat n) (.ofNat p) (.ofNat t) g.ramSize
      g.initramfsStart g.initramfsEnd (has g) g.window g.common
    let fill := fun k i => fill k size i (.ofNat t) (Core.DeviceTree.first (has g)) g.ramSize
      g.initramfsStart g.initramfsEnd g.window g.common
    (∀ n < 64, ∃ i, word n = fill (.ofNat n) i) ∧
    (∀ k < t / 4 + 1, word (64 + k) = .ofNat (2 ^ 32 + k)) ∧
    (∀ k < told g.console, ∃ i, word (64 + (t / 4 + 1 + k)) = fill (.ofNat (65 + k)) i) ∧
    (∀ k < 30, ∃ i,
      word (64 + (t / 4 + 1 + (told g.console + k))) = fill (.ofNat (72 + k)) i) ∧
    (∀ c < p, ∀ k < 24, word (64 + (t / 4 + 1 + (told g.console + (30 + (24 * c + k))))) =
      fill (.ofNat (102 + k)) (.ofNat c)) ∧
    (∀ k < 920, ∃ i, word (64 + (t / 4 + 1 + (told g.console + (30 + (24 * p + k))))) =
      fill (.ofNat (spot g.console g.disk g.network g.terminal g.entropy g.socket g.shown g.hears g.variables
        (shares g) (126 + k))) i) := by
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
  have big : ∀ j : Nat, j < 102 → ¬ (UInt64.ofNat j - 102) / 24 < .ofNat p := by
    intro j h
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_div, UInt64.toNat_sub, hN _ (by omega),
      hN _ (by omega)]
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  -- Past the command line, with the place the word would have if that had one.
  have past : ∀ m : Nat, m < 1200 → ∀ j, skip g.console 65 7 (65 + m) = j →
      Core.DeviceTree.counted (.ofNat (64 + (t / 4 + 1 + m))) (.ofNat p) (.ofNat t) g.ramSize
          g.initramfsStart g.initramfsEnd (has g) g.window g.common =
        let i := (UInt64.ofNat j - 102) / 24
        Odo.Core.DeviceTree.fill (if i < .ofNat p then 102 + (.ofNat j - 102) % 24
          else if UInt64.ofNat j < 102 then .ofNat j
          else Core.DeviceTree.spot (has g) g.window g.common (.ofNat j - 24 * (.ofNat p - 1)))
          (384 + ((UInt64.ofNat t) / 4 + 1) + 24 * UInt64.ofNat p +
            .ofNat (kept (shares g) + told g.console + extra g.console g.disk g.network g.terminal
              g.entropy g.socket g.shown g.hears g.variables (shares g)))
          i (.ofNat t) (Core.DeviceTree.first (has g)) g.ramSize g.initramfsStart g.initramfsEnd
            g.window g.common := by
    intro m hm j hj
    have h3 : ¬ UInt64.ofNat (64 + (t / 4 + 1 + m)) - 64 < .ofNat (t / 4 + 1) := by
      rw [show (64 : UInt64) = .ofNat 64 from rfl, sub _ _ (by omega) (by omega),
        lt _ _ (by omega) (by omega)]; omega
    have h4 : ¬ UInt64.ofNat (64 + (t / 4 + 1 + m)) < 64 := by
      rw [show (64 : UInt64) = .ofNat 64 from rfl, lt _ _ (by omega) (by omega)]; omega
    have h5 : UInt64.ofNat (64 + (t / 4 + 1 + m)) - .ofNat (t / 4 + 1) + 1 = .ofNat (65 + m) := by
      rw [sub _ _ (by omega) (by omega), show (1 : UInt64) = .ofNat 1 from rfl, add,
        show 64 + (t / 4 + 1 + m) - (t / 4 + 1) + 1 = 65 + m by omega]
    have h6 : Core.DeviceTree.skip (Core.DeviceTree.console (has g)) 65 7 (.ofNat (65 + m)) =
        .ofNat j :=
      hj ▸ skip_eq (start := 65) (words := 7) (console_zero g) (by omega) (by omega)
    unfold Core.DeviceTree.counted
    simp only [e1, someWords_eq, ite_eq_right h3, ite_eq_right h4, h5, h6]
  -- Past what `chosen` says of the console.
  have beyond : ∀ x, skip g.console 65 7 (65 + (told g.console + x)) = 72 + x := by
    intro x
    unfold skip
    rcases told_cases g.console with ⟨hc, h⟩ | ⟨hc, h⟩ <;> rw [h, hc]
    · rw [ite_eq_right (by simp)]; omega
    · rw [ite_eq_left ⟨rfl, by omega⟩]; omega
  intro size word fill
  have hc := told_cases g.console
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    refine ⟨(.ofNat n - 102) / 24, ?_⟩
    show Core.DeviceTree.counted _ _ _ _ _ _ _ _ _ = _
    unfold Core.DeviceTree.counted
    have h1 : ¬ UInt64.ofNat n - 64 < .ofNat (t / 4 + 1) := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, hN _ (by omega), hN _ (by omega)]
      simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    have h2 : Core.DeviceTree.skip (Core.DeviceTree.console (has g)) 65 7 (.ofNat n) =
        .ofNat n := by
      refine (skip_eq (start := 65) (words := 7) (console_zero g) (by omega) (by omega)).trans ?_
      unfold skip
      rw [ite_eq_right (by omega)]
    simp only [e1]
    rw [ite_eq_right h1,
      ite_eq_left (show UInt64.ofNat n < 64 from (lt n 64 (by omega) (by omega)).mpr hn), h2,
      ite_eq_right (big n (by omega)),
      ite_eq_left (show UInt64.ofNat n < 102 from (lt n 102 (by omega) (by omega)).mpr (by omega))]
    simp only [fill, size, e1, someWords_eq]
  · intro k hk
    show Core.DeviceTree.counted _ _ _ _ _ _ _ _ _ = _
    unfold Core.DeviceTree.counted
    simp only [e1]
    rw [show (64 : UInt64) = .ofNat 64 from rfl, sub _ _ (by omega) (by omega),
      show 64 + k - 64 = k by omega, ite_eq_left ((lt _ _ (by omega) (by omega)).mpr hk),
      show (0x100000000 : UInt64) = .ofNat (2 ^ 32) from rfl, add]
  · intro k hk
    have h := past k (by omega) (65 + k) (by
      unfold skip
      rw [ite_eq_right]
      intro ⟨h, _⟩
      rcases hc with ⟨c1, _⟩ | ⟨_, c2⟩
      · rw [h] at c1; exact absurd c1 (by decide)
      · omega)
    refine ⟨(.ofNat (65 + k) - 102) / 24, h.trans ?_⟩
    dsimp only
    rw [ite_eq_right (big _ (by omega)),
      ite_eq_left (show UInt64.ofNat (65 + k) < 102 from
        (lt _ 102 (by omega) (by omega)).mpr (by omega))]
  · intro k hk
    have h := past (told g.console + k) (by omega) _ (beyond k)
    refine ⟨(.ofNat (72 + k) - 102) / 24, h.trans ?_⟩
    dsimp only
    rw [ite_eq_right (big _ (by omega)),
      ite_eq_left (show UInt64.ofNat (72 + k) < 102 from
        (lt _ 102 (by omega) (by omega)).mpr (by omega))]
  · intro c hc' k hk
    have h := past (told g.console + (30 + (24 * c + k))) (by omega) _ (beyond _)
    refine h.trans ?_
    dsimp only
    rw [show (102 : UInt64) = .ofNat 102 from rfl, sub _ _ (by omega) (by omega),
      show 72 + (30 + (24 * c + k)) - 102 = 24 * c + k by omega, div _ (by omega),
      mod _ (by omega), show (24 * c + k) / 24 = c by omega,
      show (24 * c + k) % 24 = k by omega,
      ite_eq_left ((lt _ _ (by omega) (by omega)).mpr hc'), add]
  · intro m hm
    have h := past (told g.console + (30 + (24 * p + m))) (by omega) _ (beyond _)
    refine ⟨.ofNat (24 * p + m) / 24, h.trans ?_⟩
    dsimp only
    rw [show (102 : UInt64) = .ofNat 102 from rfl, sub _ _ (by omega) (by omega),
      show 72 + (30 + (24 * p + m)) - 102 = 24 * p + m by omega,
      ite_eq_right (by rw [div _ (by omega), lt _ _ (by omega) (by omega)]; omega),
      ite_eq_right (by rw [lt _ _ (by omega) (by omega)]; omega),
      show (1 : UInt64) = .ofNat 1 from rfl, sub _ _ (by omega) (by omega),
      show (24 : UInt64) = .ofNat 24 from rfl, mul, sub _ _ (by omega) (by omega),
      show 72 + (30 + (24 * p + m)) - 24 * (p - 1) = 126 + m by omega, spot_eq g (by omega)]
    rfl

/-- Only the words of a processor's node depend on its number. -/
private theorem fill_processor {k : Nat} (hk : k < 2 ^ 32) (h1 : k ≠ 104) (h2 : k ≠ 119)
    (size i text first ram start stop window common : UInt64) :
    fill (.ofNat k) size i text first ram start stop window common =
      fill (.ofNat k) size 0 text first ram start stop window common := by
  have ne : ∀ m : Nat, m < 2 ^ 32 → k ≠ m → (UInt64.ofNat k == .ofNat m) = false := by
    intro m hm h
    rw [beq_eq_false_iff_ne]
    intro e
    have := congrArg UInt64.toNat e
    rw [UInt64.toNat_ofNat_of_lt' (show k < 2 ^ 64 by omega),
      UInt64.toNat_ofNat_of_lt' (show m < 2 ^ 64 by omega)] at this
    exact h this
  unfold fill
  simp only [show (UInt64.ofNat k == 104) = false from ne 104 (by decide) h1,
    show (UInt64.ofNat k == 119) = false from ne 119 (by decide) h2, Bool.false_eq_true, ite_false]

private theorem ite_lt {c : Prop} [Decidable c] {a b m : UInt64} (ha : a < m) (hb : b < m) :
    (if c then a else b) < m := by split <;> assumption

/-- Every word of the filled template is a 32-bit one. -/
private theorem fill_lt {size i text : UInt64} (hs : size.toNat < 2 ^ 16)
    (low : 139 ≤ size.toNat) (hi : i.toNat < 8) (ht : text.toNat < 2048)
    (k first ram start stop window common : UInt64) :
    fill k size i text first ram start stop window common < 0x100000000 := by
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
  iterate 35 refine ite_lt ?_ ?_; rotate_left
  all_goals first
    | with_reducible exact high _
    | with_reducible exact low _
    | with_reducible exact ite_lt (by decide) (by decide)
    | (split <;> simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_mul, UInt64.toNat_sub,
        UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] <;> omega)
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
    (lengthOf g).toNat = 4 * (385 + g.commandLine.length / 4 + 24 * g.processors +
      (kept (shares g) + told g.console +
        extra g.console g.disk g.network g.terminal g.entropy g.socket g.shown g.hears g.variables (shares g)))
          := by
  obtain ⟨p1, p8⟩ := h.processors
  have ht := h.commandLine
  have hN : ∀ n, n < 2 ^ 64 → (UInt64.ofNat n).toNat = n := fun n h => UInt64.toNat_ofNat_of_lt' h
  have he := (extra_le g.console g.disk g.network g.terminal g.entropy g.socket g.shown g.hears g.variables
      (shares g)).1
  have hl := told_cases g.console
  have hq := kept_cases (shares g)
  unfold lengthOf Core.DeviceTree.length
  rw [ite_eq_left, someWords_eq]
  · simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_ofNat',
      UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub]
    rw [hN _ (by omega), hN _ (by omega)]
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega

/-- The words up to some number, with those of the reservation counted in every tree. -/
private theorem range_wordAt (g : Guest) {n : Nat} (h : n < 1950) :
    (List.range (10 + (kept (shares g) + n))).map (wordAt g) =
      (List.range 10).map (countedAt g) ++
        ((List.range (kept (shares g))).map (fun k => countedAt g (10 + k)) ++
          (List.range n).map fun k => countedAt g (14 + k)) := by
  have hq := kept_cases (shares g)
  rw [map_range_add, map_range_add (fun k => wordAt g (10 + k))]
  congr 1
  · refine List.map_congr_left fun k hk => ?_
    have := List.mem_range.mp hk
    rw [wordAt_eq g (by omega)]
    unfold skip
    rw [ite_eq_right (by omega)]
  congr 1
  · refine List.map_congr_left fun k hk => ?_
    have := List.mem_range.mp hk
    rw [wordAt_eq g (by omega)]
    unfold skip
    rw [ite_eq_right]
    intro ⟨hw, _⟩
    rw [hw] at hq
    rcases hq with ⟨h, _⟩ | ⟨_, h⟩
    · exact absurd h (by decide)
    · rw [hw] at this; omega
  · refine List.map_congr_left fun k hk => ?_
    have := List.mem_range.mp hk
    rw [wordAt_eq g (by omega)]
    unfold skip
    rcases hq with ⟨hw, h⟩ | ⟨hw, h⟩ <;> rw [h, hw]
    · rw [ite_eq_right (by simp)]; congr 1; omega
    · rw [ite_eq_left ⟨rfl, by omega⟩]; congr 1; omega

set_option maxRecDepth 2000 in
/-- **The core emits the specification's tree**, word for word. -/
theorem words_eq {g : Guest} (h : g.Valid) : words g = write (reservations g) names (tree g) := by
  obtain ⟨p1, p8⟩ := h.processors
  have ht := h.commandLine
  have hN : ∀ n, n < 2 ^ 64 → (UInt64.ofNat n).toNat = n := fun n h => UInt64.toNat_ofNat_of_lt' h
  generalize hT : g.commandLine.length = t at *
  generalize hP : g.processors = p at *
  have hl := lengthOf_eq h
  have hu := told_cases g.console
  have hq := kept_cases (shares g)
  have hz := shares_zero g
  have he := (extra_le g.console g.disk g.network g.terminal g.entropy g.socket g.shown g.hears g.variables
      (shares g)).1
  have htail := tail_eq g.console g.disk g.network g.terminal g.entropy g.socket g.shown g.hears g.variables
      (shares g)
  generalize hE : extra g.console g.disk g.network g.terminal g.entropy g.socket g.shown g.hears g.variables
    (shares g) = e at *
  have hm : told g.console = 0 ∨ told g.console = 7 := by omega
  have hq' : kept (shares g) = 0 ∨ kept (shares g) = 4 := by omega
  have hrange := range_wordAt g
    (n := 50 + (t / 4 + 1 + (told g.console + (30 + (24 * p + (294 + e)))))) (by omega)
  have hlen : (lengthOf g).toNat / 4 = 10 + (kept (shares g) +
      (50 + (t / 4 + 1 + (told g.console + (30 + (24 * p + (294 + e))))))) := by
    rw [hl, hT, hP]; omega
  obtain ⟨c1, c2, c0, c3, c4, c5⟩ := word_cases g ⟨p1, p8⟩ ht
  rw [hE] at c0 c1 c3 c4 c5
  generalize hM : told g.console = m at *
  generalize hQ : kept (shares g) = q at *
  have hsize : 384 + ((UInt64.ofNat t) / 4 + 1) + 24 * UInt64.ofNat p + .ofNat (q + m + e) =
      .ofNat (385 + t / 4 + 24 * p + q + m + e) := by
    apply UInt64.toNat_inj.mp
    rw [hN _ (by omega)]
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_ofNat',
      UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  dsimp only at c0 c1 c2 c3 c4 c5
  rw [hsize, first_eq] at c0 c1 c3 c4 c5
  have hs := hN (385 + t / 4 + 24 * p + q + m + e) (by omega)
  have lt := fun i hi =>
    @fill_lt (.ofNat (385 + t / 4 + 24 * p + q + m + e)) i (.ofNat t)
    (by omega) (by omega) hi
    (by rw [hN _ (by omega)]; exact ht)
  have at_ : ∀ n k, k < 1082 → k ≠ 104 → k ≠ 119 → (∃ i, Core.DeviceTree.counted (.ofNat n)
      (.ofNat p) (.ofNat t) g.ramSize g.initramfsStart g.initramfsEnd (has g) g.window g.common =
        fill (.ofNat k) (.ofNat (385 + t / 4 + 24 * p + q + m + e)) i (.ofNat t)
          g.commonStart g.ramSize g.initramfsStart g.initramfsEnd g.window g.common) →
      countedAt g n = (fill (.ofNat k) (.ofNat (385 + t / 4 + 24 * p + q + m + e)) 0
        (.ofNat t) g.commonStart g.ramSize g.initramfsStart g.initramfsEnd g.window g.common).toUInt32 := by
    intro n k hk h1 h2 ⟨i, hi⟩
    unfold countedAt
    rw [hT, hP, hi, fill_processor (by omega) h1 h2, written_of_lt (lt 0 (by decide) _ _ _ _ _ _ _)]
  have pieceHeader : (List.range 10).map (countedAt g) =
      header (4 + q) (250 + t / 4 + 24 * p + m + e) 121 := by
    rw [List.map_congr_left fun n hn => at_ n n (by have := List.mem_range.mp hn; omega)
      (by have := List.mem_range.mp hn; omega) (by have := List.mem_range.mp hn; omega)
      (c1 n (by have := List.mem_range.mp hn; omega))]
    have scaled : ∀ x, x ≤ 139 →
        (4 * (UInt64.ofNat (385 + t / 4 + 24 * p + q + m + e) - .ofNat x)).toUInt32 =
        .ofNat (4 * (385 + t / 4 + 24 * p + q + m + e - x)) := by
      intro x hx
      apply UInt32.toNat_inj.mp
      rw [UInt64.toNat_toUInt32, UInt64.toNat_mul, UInt64.toNat_sub, hN _ (by omega),
        hN _ (by omega), UInt32.toNat_ofNat_of_lt' (by show _ < 2 ^ 32; omega)]
      simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    have h0 := scaled 0 (by omega)
    rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.sub_zero] at h0
    have first : UInt32.ofNat (4 * (10 + (4 + q))) =
        (if g.common == 0 then 56 else 72 : UInt64).toUInt32 := by
      rcases hq with ⟨hw, rfl⟩ | ⟨hw, rfl⟩ <;> rw [hz, hw] <;> rfl
    have size : UInt32.ofNat (4 * (250 + t / 4 + 24 * p + m + e)) =
        (4 * (UInt64.ofNat (385 + t / 4 + 24 * p + q + m + e) -
          if g.common == 0 then 135 else 139)).toUInt32 := by
      rcases hq with ⟨hw, hq⟩ | ⟨hw, hq⟩ <;> rw [hz, hw]
      · exact (congrArg UInt32.ofNat (by omega)).trans (scaled 139 (by omega)).symm
      · exact (congrArg UInt32.ofNat (by omega)).trans (scaled 135 (by omega)).symm
    unfold header
    rw [first, size,
      show 4 * (10 + (4 + q) + (250 + t / 4 + 24 * p + m + e) + 121) =
        4 * (385 + t / 4 + 24 * p + q + m + e - 0) by omega,
      show 4 * (10 + (4 + q) + (250 + t / 4 + 24 * p + m + e)) =
        4 * (385 + t / 4 + 24 * p + q + m + e - 121) by omega,
      ← scaled 121 (by omega), ← h0]
    rfl
  have pieceReserved : (List.range q).map (fun k => countedAt g (10 + k)) ++ [0, 0, 0, 0] =
      reservationBlock (reservations g) := by
    unfold reservationBlock reservations
    rcases hq with ⟨hw, rfl⟩ | ⟨hw, rfl⟩
    · have hne : g.common ≠ 0 := beq_eq_false_iff_ne.mp (by rw [hz, hw]; rfl)
      rw [ite_eq_right hne, List.map_congr_left fun k hk => at_ _ (10 + k)
        (by have := List.mem_range.mp hk; omega) (by have := List.mem_range.mp hk; omega)
        (by have := List.mem_range.mp hk; omega)
        (c1 (10 + k) (by have := List.mem_range.mp hk; omega))]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [halves_low (x := g.commonStart) (by have := commonStart_low g; omega),
        halves_low (x := g.common) (by
        have := h.common.2; unfold mostCommon at this; omega)]
      rfl
    · have heq : g.common = 0 := beq_iff_eq.mp (by rw [hz, hw]; rfl)
      rw [ite_eq_left heq]
      rfl
  have piece1 : (List.range 50).map (fun k => countedAt g (14 + k)) = [0, 0, 0, 0] ++ front g := by
    rw [List.map_congr_left fun k hk => at_ _ (14 + k) (by have := List.mem_range.mp hk; omega)
      (by have := List.mem_range.mp hk; omega) (by have := List.mem_range.mp hk; omega)
      (c1 (14 + k) (by have := List.mem_range.mp hk; omega))]
    have hbytes : (UInt64.ofNat t + 1).toUInt32 = .ofNat (t + 1) := by
      apply UInt32.toNat_inj.mp
      rw [UInt64.toNat_toUInt32, UInt64.toNat_add, hN _ (by omega),
        UInt32.toNat_ofNat_of_lt' (by show _ < 2 ^ 32; omega)]
      simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    unfold front
    rw [halves_eq, halves_eq, hT, ← hbytes]
    rfl
  have piece2 : ((List.range (t / 4 + 1)).map fun k => countedAt g (64 + k)) =
      pad (g.commandLine ++ [0]) := by
    have hl : (pad (g.commandLine ++ [0])).length = t / 4 + 1 := by
      rw [pad_length, List.length_append, hT, List.length_singleton, wordsFor]; omega
    refine List.ext_getElem (by simp [hl]) fun k h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range]
    unfold countedAt written
    have e : UInt64.ofNat (2 ^ 32 + k) - 0x100000000 = .ofNat k := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub, hN _ (by omega), hN _ (by omega)]
      simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    rw [hT, hP, c2 k (by omega), ite_eq_right, e, hN _ (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h2, Option.getD_some]
    rw [UInt64.lt_iff_toNat_lt, hN _ (by omega)]
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have piece0 : ((List.range m).map fun k => countedAt g (64 + (t / 4 + 1 + k))) =
      writeTo g.console := by
    rw [List.map_congr_left fun k hk => at_ _ (65 + k) (by have := List.mem_range.mp hk; omega)
      (by have := List.mem_range.mp hk; omega) (by have := List.mem_range.mp hk; omega)
      (c0 k (List.mem_range.mp hk))]
    rcases hu with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ <;> rw [hc] <;> rfl
  have piece3 : ((List.range 30).map fun k => countedAt g (64 + (t / 4 + 1 + (m + k)))) =
      middle g := by
    rw [List.map_congr_left fun k hk => at_ _ (72 + k) (by have := List.mem_range.mp hk; omega)
      (by have := List.mem_range.mp hk; omega) (by have := List.mem_range.mp hk; omega)
      (c3 k (List.mem_range.mp hk))]
    unfold middle
    rw [halves_eq]
    rfl
  have piece4 : ∀ c < p, ((List.range 24).map fun k =>
      countedAt g (64 + (t / 4 + 1 + (m + (30 + (24 * c + k)))))) = node c := by
    intro c hc
    have : ∀ k ∈ List.range 24, countedAt g (64 + (t / 4 + 1 + (m + (30 + (24 * c + k))))) =
        (fill (.ofNat (102 + k)) (.ofNat (385 + t / 4 + 24 * p + q + m + e)) (.ofNat c)
          (.ofNat t) g.commonStart g.ramSize g.initramfsStart g.initramfsEnd g.window g.common).toUInt32 := by
      intro k hk
      unfold countedAt
      rw [hT, hP, c4 c hc k (List.mem_range.mp hk),
        written_of_lt (lt _ (by rw [hN _ (by omega)]; omega) _ _ _ _ _ _ _)]
    rw [List.map_congr_left this]
    have digit : ∀ c : Fin 8, word (.ofNat (48 + c)) 0 0 0 =
        ((48 + UInt64.ofNat c) <<< 24).toUInt32 ∧ UInt32.ofNat c = (UInt64.ofNat c).toUInt32 := by
      decide +kernel
    unfold node
    rw [(digit ⟨c, by omega⟩).1, (digit ⟨c, by omega⟩).2]
    rfl
  have piece5 : ((List.range (294 + e)).map fun k =>
      countedAt g (64 + (t / 4 + 1 + (m + (30 + (24 * p + k)))))) =
      back ++ consoleNodes g.console ++ deviceNodes g.disk g.network g.terminal g.entropy g.socket
        g.shown
        g.hears g.variables (shares g) g.ramSize g.commonStart g.window g.common ++
        ([2, 9] ++ strings names) := by
    have hmem := tail_mem g.console g.disk g.network g.terminal g.entropy g.socket g.shown g.hears g.variables
        (shares g)
    rw [List.map_congr_left fun k hk => at_ _
      (spot g.console g.disk g.network g.terminal g.entropy g.socket g.shown g.hears g.variables (shares g)
        (126 + k))
      (hmem _ (htail ▸ List.mem_map_of_mem hk)).2
      (by have := (hmem _ (htail ▸ List.mem_map_of_mem hk)).1; omega)
      (by have := (hmem _ (htail ▸ List.mem_map_of_mem hk)).1; omega)
      (c5 k (by have := List.mem_range.mp hk; omega))]
    refine Eq.trans (List.map_map
      (g := fun k => (fill (.ofNat k) (.ofNat (385 + t / 4 + 24 * p + q + m + e)) 0 (.ofNat t)
        g.commonStart g.ramSize g.initramfsStart g.initramfsEnd g.window g.common).toUInt32)
      (f := fun k => spot g.console g.disk g.network g.terminal g.entropy g.socket g.shown g.hears g.variables
        (shares g) (126 + k))).symm ?_
    rw [htail, strings_eq]
    unfold tail deviceAt deviceNodes poolNodes consoleNodes
    simp only [List.map_append, apply_ite (List.map _), List.map_nil]
    rfl
  have hblock : ((tree g).structureBlock names).length = 250 + t / 4 + 24 * p + m + e := by
    have hn : ∀ l : List Nat, (l.flatMap node).length = 24 * l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons i rest ih => rw [List.flatMap_cons, List.length_append, ih]; simp [node]; omega
    rw [structureBlock_eq h]
    simp only [List.length_append, hn, List.length_range, pad_length, hT, hP, wordsFor, front,
      middle, back, halves, List.length_cons, List.length_nil]
    have hw := writeTo_told g.console
    have := deviceNodes_length g.console g.disk g.network g.terminal g.entropy g.socket g.shown
        g.hears g.variables
      (shares g) g.ramSize g.commonStart g.window g.common
    omega
  have hreserved : (reservationBlock (reservations g)).length = 4 + q := by
    rw [← pieceReserved, List.length_append, List.length_map, List.length_range,
      List.length_cons, List.length_cons, List.length_cons, List.length_cons, List.length_nil]
    omega
  have after : ∀ k, countedAt g (14 + (50 + k)) = countedAt g (64 + k) := by
    intro k; congr 1; omega
  unfold words write
  rw [hlen, hrange, hblock, hreserved, show (strings names).length = 121 by rw [strings_eq]; rfl,
    map_range_add (fun k => countedAt g (14 + k)), ← pieceReserved]
  simp only [after]
  rw [map_range_add (fun k => countedAt g (64 + k)),
    map_range_add (fun k => countedAt g (64 + (t / 4 + 1 + k))),
    map_range_add (fun k => countedAt g (64 + (t / 4 + 1 + (m + k)))),
    map_range_add (fun k => countedAt g (64 + (t / 4 + 1 + (m + (30 + k))))),
    map_range_mul (fun k => countedAt g (64 + (t / 4 + 1 + (m + (30 + k))))), pieceHeader, piece1,
    piece2, piece0, piece3, piece5, structureBlock_eq h, hP]
  have hmid : (List.range p).flatMap (fun c => (List.range 24).map fun k =>
      countedAt g (64 + (t / 4 + 1 + (m + (30 + (24 * c + k)))))) =
        (List.range p).flatMap node := by
    rw [List.flatMap_def, List.flatMap_def,
      List.map_congr_left fun c hc => piece4 c (List.mem_range.mp hc)]
  rw [hmid]
  simp only [List.append_assoc]

/-- The core gives the tree's length in bytes, which is never more than 6636. -/
theorem length_eq {g : Guest} (h : g.Valid) :
    (lengthOf g).toNat = 4 * (write (reservations g) names (tree g)).length ∧
      (lengthOf g).toNat ≤ 6636 := by
  have hl := lengthOf_eq h
  have := h.processors
  have := h.commandLine
  have he := (extra_le g.console g.disk g.network g.terminal g.entropy g.socket g.shown g.hears g.variables
      (shares g)).2 fun hw => by
    have hs : g.shown = false := by
      unfold Guest.shown
      rw [(h.sharers (bne_iff_ne.mp hw)).2]; rfl
    refine ⟨hs, ?_⟩
    have hh := h.hears
    rw [hs] at hh
    cases hi : g.hears
    · rfl
    · exact absurd (hh hi) (by decide)
  have := told_cases g.console
  rw [← words_eq h, words, List.length_map, List.length_range]
  omega

private theorem eq_or_beq (x : UInt64) :
    x = 0 ∧ (x == 0) = true ∨ x ≠ 0 ∧ (x == 0) = false := by
  by_cases h : x = 0
  · exact .inl ⟨h, beq_iff_eq.mpr h⟩
  · exact .inr ⟨h, beq_eq_false_iff_ne.mpr h⟩

/-- The core accepts exactly the guests the board can be, once the command line
has been found to have no zero. -/
theorem valid_iff {g : Guest} (hp : g.processors < 2 ^ 64) (hc : g.commandLine.length < 2 ^ 64) :
    g.Valid ↔ lengthOf g ≠ 0 ∧
      Core.DeviceTree.fits g.ramSize g.initramfsStart g.initramfsEnd (has g) g.window
        g.common = 1 ∧
      (0 : UInt8) ∉ g.commandLine := by
  have hN : ∀ n, n < 2 ^ 64 → (UInt64.ofNat n).toNat = n := fun n h => UInt64.toNat_ofNat_of_lt' h
  have hfits : Core.DeviceTree.fits g.ramSize g.initramfsStart g.initramfsEnd (has g) g.window
        g.common = 1 ↔
      (0 < g.ramSize.toNat ∧ g.ramSize.toNat % 4096 = 0 ∧ ramBase + g.ramSize.toNat ≤ 2 ^ 39) ∧
      (ramBase ≤ g.initramfsStart.toNat ∧ g.initramfsStart.toNat ≤ g.initramfsEnd.toNat ∧
        g.initramfsEnd.toNat ≤ ramBase + g.ramSize.toNat) ∧
      g.poolsEnd ≤ g.initramfsStart.toNat ∧
      (g.window.toNat % 0x200000 = 0 ∧ g.window.toNat ≤ 0x40000000) ∧ (g.hears → g.shown) ∧
      (g.common.toNat % 4096 = 0 ∧ g.common.toNat ≤ mostCommon) ∧
      (g.common ≠ 0 → g.served ∧ g.window = 0) := by
    have pooled : (Core.DeviceTree.pools (has g) g.window == 0) =
        !(g.served || g.window != 0 || g.variables) := pools_zero g
    unfold Core.DeviceTree.fits Guest.poolsEnd Guest.pooled Guest.shown
    rw [first_eq]
    unfold Guest.commonStart
    simp only [pooled, served_zero, hears_zero, bne]
    unfold ramBase windowPlace variablesPlace variablesPoolSize socketPlace entropyPlace terminalPlace poolSize networkPoolSize
      terminalPoolSize entropyPoolSize socketPoolSize mostCommon
    generalize g.ramSize = ram
    generalize g.initramfsStart = start
    generalize g.initramfsEnd = stop
    generalize g.window = window
    generalize g.common = common
    cases g.served <;> cases g.hears <;> cases g.variables <;>
      rcases eq_or_beq window with ⟨hw, hw'⟩ | ⟨hw, hw'⟩ <;>
      rcases eq_or_beq common with ⟨hc, hc'⟩ | ⟨hc, hc'⟩ <;>
      simp only [hw, hc, hw', hc', show ((0 : UInt64) == 0) = true from rfl,
        Bool.or_false, Bool.or_true, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ite_true, ite_false, Bool.and_true, Bool.and_false, Bool.false_and, not_true, not_false_iff,
        ne_eq, false_implies, true_implies, and_true, and_false, false_and, iff_false] <;>
      (try decide) <;>
      split <;> rename_i hc <;>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
        beq_iff_eq, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.toNat_add,
        UInt64.toNat_ofNat, UInt64.toNat_ofNat', Nat.reduceAdd, Nat.reducePow, Nat.reduceMod,
        true_and, and_true] at hc ⊢ <;>
      first
        | exact ⟨fun _ => by omega, fun _ => trivial⟩
        | exact ⟨fun h => absurd h (by decide), fun h => absurd (by omega) hc⟩
  constructor
  · intro h
    refine ⟨fun e => ?_, hfits.mpr ⟨h.ram, h.initramfs, h.pools, h.window, h.hears,
      h.common, h.sharers⟩, h.text⟩
    have := lengthOf_eq h
    rw [e] at this
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this
    omega
  · intro ⟨h1, h2, h3⟩
    obtain ⟨h4, h5, pools, window, hears, common, sharers⟩ := hfits.mp h2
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
    exact ⟨h6.1, h4, h5, pools, window, hears, common, sharers, h6.2, h3⟩

end Odo.Refinement.DeviceTree
