-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.DeviceTree.Refinement

/-!
# Flattened device trees: theorems
-/

namespace Odo.Spec.DeviceTree

/-! ## Bytes in words -/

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

/-- A node's tokens read as the node. -/
theorem readNode_tokens (n : Node) : readNode n.tokens = some n := by
  match n with
  | .mk name ps children =>
    simp only [Node.tokens, List.cons_append, readNode]
    rw [ends_properties ps (ends_children children []) _ (Nat.le_refl _)]

/-! ## The whole -/

theorem mem_distinct {l : List (List UInt8)} {a : List UInt8} : a ∈ distinct l ↔ a ∈ l := by
  induction l with
  | nil => rfl
  | cons b rest ih =>
    simp only [distinct, List.mem_cons, List.mem_filter, ih, bne_iff_ne, ne_eq]
    by_cases h : a = b <;> simp [h]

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

namespace Odo.Refinement.DeviceTree

open Odo.Spec.DeviceTree Odo.Spec.Board

/-! ## The core's words -/

open Odo.Core.DeviceTree (fill template)

/-- The name a token begins a node with. -/
private noncomputable def nodeName : Token → Option (List UInt8)
  | .beginNode name => some name
  | _ => none

private theorem bare_node (ts : List Token) :
    (ts.map bare).filterMap nodeName = ts.filterMap nodeName := by
  rw [List.filterMap_map]
  congr 1
  funext t
  cases t <;> rfl

/-- The format can hold every guest's tree. -/
theorem tree_valid {g : Guest} (h : g.Valid) : (tree g).Valid := by
  obtain ⟨p1, p8⟩ := h.processors
  constructor
  · intro name hn
    have key : ∀ (n : Fin 8) (c d l s i : Bool),
        ∀ m ∈ (tree (sample (n + 1) c d l s i)).tokens.filterMap nodeName, (0 : UInt8) ∉ m := by
      decide +kernel
    have := key ⟨g.processors - 1, by omega⟩ g.console g.disk g.network g.shown g.hears
    rw [show g.processors - 1 + 1 = g.processors by omega,
      ← bare_node, ← sample_bare, bare_node] at this
    exact this name (List.mem_filterMap.mpr ⟨.beginNode name, hn, rfl⟩)
  · intro p hp
    have key : ∀ (d : Bool), ∀ m ∈ names d, (0 : UInt8) ∉ m := by decide +kernel
    exact key _ _ (names_eq h.processors h.hears ▸ Node.mem_names hp)
  · have := length_eq h
    omega

/-- **What the core emits is well formed**: a reader of the format finds in it the
tree that the specification gives the guest. -/
theorem read_words {g : Guest} (h : g.Valid) : read (words g) = some (tree g) := by
  rw [words_eq h, read_write (tree_valid h)]

end Odo.Refinement.DeviceTree
