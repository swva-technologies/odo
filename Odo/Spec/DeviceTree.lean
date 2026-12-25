-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Prelude

/-!
# Flattened device trees

The binary form in which a guest is told what its machine has: version 17 of the
flattened format, chapter 5 of the Devicetree Specification v0.4.

Everything in it can be laid out in 32-bit big-endian words, so a tree is written
as a list of them:

| Words | Content |
|---|---|
| 0 to 9 | the header |
| 10 to 13 | the memory reservation block: its end, and nothing reserved |
| from 14 | the structure block: the tree as a sequence of tokens |
| after it | the strings block: the names of the properties, each once |

`write` gives the words and `read` is a reader of the format.  `read_write` states
that the reader finds in what was written the tree that was meant, for every tree
that is `Valid`: that is what it is for the output to be well formed.

Choices the format leaves open: names in the strings block are padded to whole
words, and nothing follows the strings block.
-/

namespace Odo.Spec.DeviceTree

/-- A property: its name, and its value's bytes. -/
structure Property where
  /-- The name. -/
  name : List UInt8
  /-- The value. -/
  value : List UInt8
  deriving DecidableEq, Repr

/-- A step through a tree, in the order of the structure block. -/
inductive Token where
  /-- A node begins; its name follows. -/
  | beginNode (name : List UInt8)
  /-- A property of the node that began last. -/
  | property (p : Property)
  /-- The node ends. -/
  | endNode
  deriving DecidableEq, Repr

/-- A node: its name, its properties and the nodes in it. -/
inductive Node where
  /-- The three. -/
  | mk (name : List UInt8) (properties : List Property) (children : List Node)
  deriving Repr

/-! ## Bytes in words -/

/-- Four bytes as a word, the first the highest. -/
def word (a b c d : UInt8) : UInt32 :=
  a.toUInt32 <<< 24 ||| b.toUInt32 <<< 16 ||| c.toUInt32 <<< 8 ||| d.toUInt32

/-- A word's bytes, the highest first. -/
def bytes (w : UInt32) : List UInt8 :=
  [(w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8, w.toUInt8]

/-- Bytes in words, with zeros after the last. -/
def pad : List UInt8 → List UInt32
  | [] => []
  | [a] => [word a 0 0 0]
  | [a, b] => [word a b 0 0]
  | [a, b, c] => [word a b c 0]
  | a :: b :: c :: d :: rest => word a b c d :: pad rest

/-- How many words hold `n` bytes. -/
def wordsFor (n : Nat) : Nat := (n + 3) / 4

/-- A name as the format has it: ended by a zero. -/
def padName (name : List UInt8) : List UInt32 := pad (name ++ [0])

/-- The bytes before the first zero, and the words after the one that holds it. -/
def readName : List UInt32 → Option (List UInt8 × List UInt32)
  | [] => none
  | w :: rest =>
    let front := (bytes w).takeWhile (· != 0)
    if front.length < 4 then some (front, rest)
    else (readName rest).map fun (more, after) => (front ++ more, after)

theorem bytes_word (a b c d : UInt8) : bytes (word a b c d) = [a, b, c, d] := by
  unfold bytes word
  simp only [List.cons.injEq, and_true, ← UInt8.toBitVec_inj, UInt32.toBitVec_toUInt8,
    UInt32.toBitVec_shiftRight, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt32]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h <;> subst h <;> simp

theorem pad_length (bs : List UInt8) : (pad bs).length = wordsFor bs.length := by
  unfold wordsFor
  fun_induction pad bs <;> simp_all <;> omega

/-- Reading back what was padded gives the bytes. -/
theorem flatMap_pad (bs : List UInt8) :
    ((pad bs).flatMap bytes).take bs.length = bs := by
  fun_induction pad bs <;> simp_all [bytes_word]

theorem readName_padName {name : List UInt8} (h : (0 : UInt8) ∉ name) (rest : List UInt32) :
    readName (padName name ++ rest) = some (name, rest) := by
  unfold padName
  induction name using pad.induct with
  | case1 => simp [pad, readName, bytes_word]
  | case2 a =>
    have ha : a ≠ 0 := fun e => h (by simp [e])
    simp [pad, readName, bytes_word, ha]
  | case3 a b =>
    have ha : a ≠ 0 := fun e => h (by simp [e])
    have hb : b ≠ 0 := fun e => h (by simp [e])
    simp [pad, readName, bytes_word, ha, hb]
  | case4 a b c =>
    have ha : a ≠ 0 := fun e => h (by simp [e])
    have hb : b ≠ 0 := fun e => h (by simp [e])
    have hc : c ≠ 0 := fun e => h (by simp [e])
    simp [pad, readName, bytes_word, ha, hb, hc]
  | case5 a b c d more ih =>
    have ha : a ≠ 0 := fun e => h (by simp [e])
    have hb : b ≠ 0 := fun e => h (by simp [e])
    have hc : c ≠ 0 := fun e => h (by simp [e])
    have hd : d ≠ 0 := fun e => h (by simp [e])
    have hm : (0 : UInt8) ∉ more := fun e => h (by simp [e])
    simp [pad, readName, bytes_word, ha, hb, hc, hd, ih hm]

/-! ## The strings block -/

/-- The strings block that holds these names. -/
def strings (names : List (List UInt8)) : List UInt32 := names.flatMap padName

/-- Where a name begins in the strings block, in words. -/
def place : List (List UInt8) → List UInt8 → Nat
  | [], _ => 0
  | m :: rest, name => if m = name then 0 else (padName m).length + place rest name

/-- The name that begins at a byte offset of a strings block. -/
def nameAt (block : List UInt32) (offset : Nat) : Option (List UInt8) :=
  if offset % 4 = 0 then (readName (block.drop (offset / 4))).map Prod.fst else none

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

theorem nameAt_place {names : List (List UInt8)} (hz : ∀ n ∈ names, (0 : UInt8) ∉ n)
    {name : List UInt8} (h : name ∈ names) :
    nameAt (strings names) (4 * place names name) = some name := by
  have hread : ∃ rest, readName ((strings names).drop (place names name)) = some (name, rest) := by
    induction names with
    | nil => cases h
    | cons m rest ih =>
      unfold place strings
      rw [List.flatMap_cons]
      split
      · rename_i e
        exact ⟨_, by rw [List.drop_zero, readName_padName (hz m (by simp)), e]⟩
      · rename_i hne
        obtain ⟨after, ha⟩ := ih (fun n hn => hz n (by simp [hn]))
          ((List.mem_cons.mp h).resolve_left fun e => hne e.symm)
        exact ⟨after, by rw [List.drop_length_add_append]; exact ha⟩
  obtain ⟨rest, hr⟩ := hread
  unfold nameAt
  rw [ite_eq_left (Nat.mul_mod_right 4 _), Nat.mul_div_cancel_left _ (by decide), hr]
  rfl

/-! ## The structure block -/

/-- A token's words, where the strings block holds `names`. -/
def Token.words (names : List (List UInt8)) : Token → List UInt32
  | .beginNode name => 1 :: padName name
  | .endNode => [2]
  | .property p =>
    3 :: .ofNat p.value.length :: .ofNat (4 * place names p.name) :: pad p.value

/-- Reads one token, and gives the words after it. -/
def readToken (block : List UInt32) : List UInt32 → Option (Token × List UInt32)
  | [] => none
  | kind :: rest =>
    if kind = 1 then (readName rest).map fun (name, after) => (.beginNode name, after)
    else if kind = 2 then some (.endNode, rest)
    else if kind = 3 then
      match rest with
      | length :: offset :: value =>
        let n := wordsFor length.toNat
        if n ≤ value.length then
          (nameAt block offset.toNat).map fun name =>
            (.property ⟨name, ((value.take n).flatMap bytes).take length.toNat⟩, value.drop n)
        else none
      | _ => none
    else none

/-- Reads tokens up to the one that ends the block, which must be last.  Each
takes a word at least, so `fuel` is enough if it is the number of words. -/
def readTokens (block : List UInt32) : Nat → List UInt32 → Option (List Token)
  | 0, _ => none
  | fuel + 1, ws =>
    if ws = [9] then some []
    else
      match readToken block ws with
      | none => none
      | some (t, rest) => (readTokens block fuel rest).map (t :: ·)

/-- What a token must be for the format to hold it. -/
def Token.Fits (names : List (List UInt8)) : Token → Prop
  | .beginNode name => (0 : UInt8) ∉ name
  | .endNode => True
  | .property p => p.name ∈ names ∧ p.value.length < 2 ^ 32

theorem readToken_words {names : List (List UInt8)} (hz : ∀ n ∈ names, (0 : UInt8) ∉ n)
    (hs : 4 * (strings names).length < 2 ^ 32) {t : Token} (ht : t.Fits names)
    (rest : List UInt32) :
    readToken (strings names) (t.words names ++ rest) = some (t, rest) := by
  cases t with
  | beginNode name => simp [Token.words, readToken, readName_padName ht]
  | endNode => simp [Token.words, readToken]
  | property p =>
    obtain ⟨hn, hv⟩ := ht
    have hp := place_lt hn
    have h1 : (UInt32.ofNat p.value.length).toNat = p.value.length :=
      UInt32.toNat_ofNat_of_lt' hv
    have h2 : (UInt32.ofNat (4 * place names p.name)).toNat = 4 * place names p.name :=
      UInt32.toNat_ofNat_of_lt' (by show _ < 2 ^ 32; omega)
    have hl := pad_length p.value
    simp only [Token.words, readToken, List.cons_append]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left trivial]
    simp only [h1, h2, ← hl, List.length_append, Nat.le_add_right, ite_true, nameAt_place hz hn,
      List.take_left', List.drop_left', flatMap_pad, Option.map_some]

theorem Token.words_ne_end (names : List (List UInt8)) (t : Token) (rest : List UInt32) :
    t.words names ++ rest ≠ [9] := by
  cases t <;> simp [Token.words]

theorem readTokens_words {names : List (List UInt8)} (hz : ∀ n ∈ names, (0 : UInt8) ∉ n)
    (hs : 4 * (strings names).length < 2 ^ 32) {ts : List Token}
    (ht : ∀ t ∈ ts, t.Fits names) {fuel : Nat} (hf : ts.length < fuel) :
    readTokens (strings names) fuel (ts.flatMap (Token.words names) ++ [9]) = some ts := by
  induction ts generalizing fuel with
  | nil => cases fuel with
    | zero => omega
    | succ _ => simp [readTokens]
  | cons t rest ih => cases fuel with
    | zero => omega
    | succ f =>
      rw [List.flatMap_cons, List.append_assoc, readTokens, ite_eq_right (t.words_ne_end names _),
        readToken_words hz hs (ht t (by simp))]
      simp only [ih (fun t h => ht t (by simp [h])) (by simpa using hf), Option.map_some]

/-! ## The tree -/

mutual
/-- A node's tokens. -/
def Node.tokens : Node → List Token
  | .mk name properties children =>
    .beginNode name :: properties.map .property ++ (tokensOf children ++ [.endNode])
/-- The tokens of nodes side by side. -/
def tokensOf : List Node → List Token
  | [] => []
  | n :: rest => n.tokens ++ tokensOf rest
end

/-- Reads the inside of a node up to its end: its properties, which come first,
its children, and the tokens after it. -/
def readInside : Nat → List Token → Option (List Property × List Node × List Token)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, .endNode :: rest => some ([], [], rest)
  | fuel + 1, .property p :: rest =>
    (readInside fuel rest).map fun (ps, cs, after) => (p :: ps, cs, after)
  | fuel + 1, .beginNode name :: rest =>
    match readInside fuel rest with
    | none => none
    | some (ps, cs, after) =>
      match readInside fuel after with
      | some ([], more, last) => some ([], .mk name ps cs :: more, last)
      | _ => none

/-- Reads the one node that all the tokens are. -/
def readNode : List Token → Option Node
  | .beginNode name :: rest =>
    match readInside rest.length rest with
    | some (ps, cs, []) => some (.mk name ps cs)
    | _ => none
  | _ => none

/-- `ts` reads as the end of a node's inside, whose children so far unread are
`cs`, with any fuel that can suffice. -/
private def Ends (ts : List Token) (cs : List Node) (after : List Token) : Prop :=
  ∀ fuel, ts.length ≤ fuel → readInside fuel ts = some ([], cs, after)

private theorem ends_properties (ps : List Property) {ts after : List Token} {cs : List Node}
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
private theorem ends_node (n : Node) {ts after : List Token} {cs : List Node}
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
private theorem ends_children (cs : List Node) (rest : List Token) :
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

/-- A node's tokens read as the node. -/
theorem readNode_tokens (n : Node) : readNode n.tokens = some n := by
  match n with
  | .mk name ps children =>
    simp only [Node.tokens, List.cons_append, readNode]
    rw [ends_properties ps (ends_children children []) _ (Nat.le_refl _)]

/-! ## The whole -/

/-- The name a token adds to the strings block. -/
def Token.propertyName : Token → Option (List UInt8)
  | .property p => some p.name
  | _ => none

/-- A list without its repetitions, in the order of first sight. -/
def distinct : List (List UInt8) → List (List UInt8)
  | [] => []
  | a :: rest => a :: (distinct rest).filter (· != a)

theorem mem_distinct {l : List (List UInt8)} {a : List UInt8} : a ∈ distinct l ↔ a ∈ l := by
  induction l with
  | nil => rfl
  | cons b rest ih =>
    simp only [distinct, List.mem_cons, List.mem_filter, ih, bne_iff_ne, ne_eq]
    by_cases h : a = b <;> simp [h]

/-- The names of a tree's properties, each once, in the order they are met. -/
def Node.names (n : Node) : List (List UInt8) := distinct (n.tokens.filterMap Token.propertyName)

/-- The structure block. -/
def Node.structureBlock (n : Node) : List UInt32 := n.tokens.flatMap (Token.words n.names) ++ [9]

/-- Where the structure block begins, in bytes: after the header and the memory
reservation block. -/
def structureOffset : Nat := 56

/-- The header, for blocks of these sizes in words. -/
def header (structureWords stringsWords : Nat) : List UInt32 :=
  [0xd00dfeed, .ofNat (structureOffset + 4 * structureWords + 4 * stringsWords),
    .ofNat structureOffset, .ofNat (structureOffset + 4 * structureWords), 40, 17, 16, 0,
    .ofNat (4 * stringsWords), .ofNat (4 * structureWords)]

/-- A tree in the flattened format. -/
def write (n : Node) : List UInt32 :=
  header n.structureBlock.length (strings n.names).length ++ [0, 0, 0, 0] ++ n.structureBlock ++
    strings n.names

/-- The words of a block, by the byte offset and size the header gives. -/
def block (ws : List UInt32) (offset size : UInt32) : Option (List UInt32) :=
  if offset.toNat % 4 = 0 ∧ size.toNat % 4 = 0 ∧ offset.toNat + size.toNat ≤ 4 * ws.length then
    some ((ws.drop (offset.toNat / 4)).take (size.toNat / 4))
  else none

/-- A reader of the format, for a tree laid out in whole words that reserves no
memory. -/
def read (ws : List UInt32) : Option Node :=
  match ws with
  | magic :: total :: structureAt :: stringsAt :: reservedAt :: version :: compatible :: _ ::
      stringsSize :: structureSize :: _ =>
    if magic = 0xd00dfeed ∧ total.toNat = 4 * ws.length ∧ version = 17 ∧ compatible = 16 ∧
        reservedAt.toNat % 8 = 0 ∧ block ws reservedAt 16 = some [0, 0, 0, 0] then do
      let structure_ ← block ws structureAt structureSize
      let names ← block ws stringsAt stringsSize
      let tokens ← readTokens names (structure_.length + 1) structure_
      readNode tokens
    else none
  | _ => none

/-- What a tree must be for the format to hold it: no name has a zero in it, and
the whole is shorter than 4 GiB. -/
structure Node.Valid (n : Node) : Prop where
  /-- No node's name has a zero. -/
  nodes : ∀ name, Token.beginNode name ∈ n.tokens → (0 : UInt8) ∉ name
  /-- No property's name has a zero. -/
  properties : ∀ p, Token.property p ∈ n.tokens → (0 : UInt8) ∉ p.name
  /-- The length fits its field. -/
  size : 4 * (write n).length < 2 ^ 32

private theorem header_length (a b : Nat) : (header a b).length = 10 := rfl

theorem write_length (n : Node) :
    (write n).length = 14 + n.structureBlock.length + (strings n.names).length := by
  simp only [write, List.length_append, header_length, List.length_cons, List.length_nil]

theorem Node.mem_names {n : Node} {p : Property} (h : Token.property p ∈ n.tokens) :
    p.name ∈ n.names := by
  unfold Node.names
  rw [mem_distinct, List.mem_filterMap]
  exact ⟨_, h, rfl⟩

theorem Node.names_nonzero {n : Node} (h : n.Valid) : ∀ m ∈ n.names, (0 : UInt8) ∉ m := by
  intro m hm
  unfold Node.names at hm
  rw [mem_distinct, List.mem_filterMap] at hm
  obtain ⟨t, ht, he⟩ := hm
  cases t <;> simp only [Token.propertyName, Option.some.injEq, reduceCtorEq] at he
  exact he ▸ h.properties _ ht

private theorem length_le_flatMap {α β : Type} (f : α → List β) {l : List α} {a : α} (h : a ∈ l) :
    (f a).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => cases h
  | cons b rest ih =>
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- **The output is well formed**: the reader finds in it the tree that was meant. -/
theorem read_write {n : Node} (h : n.Valid) : read (write n) = some n := by
  have hsize := h.size
  have hlen := write_length n
  have hz := Node.names_nonzero h
  have hfits : ∀ t ∈ n.tokens, t.Fits n.names := by
    intro t ht
    cases t with
    | beginNode name => exact h.nodes _ ht
    | endNode => trivial
    | property p =>
      refine ⟨Node.mem_names ht, ?_⟩
      have h1 := length_le_flatMap (Token.words n.names) ht
      have h2 := pad_length p.value
      simp only [Token.words, List.length_cons, wordsFor] at h1 h2
      simp only [Node.structureBlock, List.length_append] at hlen
      omega
  have hcount : n.tokens.length < n.structureBlock.length + 1 := by
    have : ∀ ts : List Token, ts.length ≤ (ts.flatMap (Token.words n.names)).length := by
      intro ts
      induction ts with
      | nil => simp
      | cons t rest ih =>
        have : 0 < (t.words n.names).length := by cases t <;> simp [Token.words]
        rw [List.flatMap_cons, List.length_append, List.length_cons]; omega
    have := this n.tokens
    simp only [Node.structureBlock, List.length_append, List.length_singleton]; omega
  have htokens := readTokens_words hz (by omega) hfits hcount
  have hw : write n = header n.structureBlock.length (strings n.names).length ++
      ([0, 0, 0, 0] ++ (n.structureBlock ++ strings n.names)) := by
    simp only [write, List.append_assoc]
  have f : ∀ k, k < 2 ^ 32 → (UInt32.ofNat k).toNat = k := fun k hk =>
    UInt32.toNat_ofNat_of_lt' hk
  generalize hS : n.structureBlock = S at *
  generalize hN : strings n.names = N at *
  have hb1 : block (write n) 40 16 = some [0, 0, 0, 0] := by
    unfold block
    rw [ite_eq_left ⟨rfl, rfl, by show 56 ≤ _; omega⟩, hw]
    rfl
  have hb2 : block (write n) (.ofNat structureOffset) (.ofNat (4 * S.length)) = some S := by
    unfold block structureOffset
    rw [f _ (by omega), f _ (by omega), ite_eq_left (by omega), hw]
    simp [header]
  have hb3 : block (write n) (.ofNat (structureOffset + 4 * S.length)) (.ofNat (4 * N.length)) =
      some N := by
    unfold block structureOffset
    rw [f _ (by omega), f _ (by omega), ite_eq_left (by omega), hw,
      show (56 + 4 * S.length) / 4 = 14 + S.length by omega]
    simp [header, Nat.add_comm 14]
  have htotal : (UInt32.ofNat (structureOffset + 4 * S.length + 4 * N.length)).toNat =
      4 * (write n).length := by
    unfold structureOffset; rw [f _ (by omega)]; omega
  have hr : read (write n) = (do
      let structure_ ← block (write n) (.ofNat structureOffset) (.ofNat (4 * S.length))
      let names ← block (write n) (.ofNat (structureOffset + 4 * S.length)) (.ofNat (4 * N.length))
      let tokens ← readTokens names (structure_.length + 1) structure_
      readNode tokens) := by
    generalize write n = ws at *
    subst hw
    simp only [read, header, List.cons_append]
    rw [ite_eq_left]
    exact ⟨trivial, htotal, trivial, trivial, rfl, hb1⟩
  rw [hr, hb2, hb3]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [← hS, Node.structureBlock] at *
  rw [htokens]
  exact readNode_tokens n

end Odo.Spec.DeviceTree
