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

/-! ## The memory reservation block -/

theorem joined_halves (x : UInt64) : joined (x >>> 32).toUInt32 x.toUInt32 = x := by
  unfold joined
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64,
    UInt64.toNat_toUInt32, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have := x.toNat_lt
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this ⊢
  rw [show x.toNat / 4294967296 % 4294967296 * 4294967296 % 18446744073709551616 =
      2 ^ 32 * (x.toNat / 4294967296) by omega,
    ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  omega

/-- The reader finds the reservations that were meant. -/
theorem readReservations_block {rs : List Reservation} (h : ⟨0, 0⟩ ∉ rs) (rest : List UInt32) :
    readReservations (reservationBlock rs ++ rest) = some rs := by
  induction rs with
  | nil => rfl
  | cons r more ih =>
    have hr : ¬ ((r.start >>> 32).toUInt32 = 0 ∧ r.start.toUInt32 = 0 ∧
        (r.size >>> 32).toUInt32 = 0 ∧ r.size.toUInt32 = 0) := by
      intro ⟨a, b, c, d⟩
      have h1 := joined_halves r.start
      have h2 := joined_halves r.size
      rw [a, b] at h1
      rw [c, d] at h2
      refine h (List.mem_cons.mpr (.inl ?_))
      rw [show r = ⟨r.start, r.size⟩ from rfl, ← h1, ← h2]
      rfl
    have := ih fun hm => h (List.mem_cons_of_mem _ hm)
    unfold reservationBlock at this ⊢
    simp only [List.flatMap_cons, halves, List.cons_append, List.nil_append, readReservations]
    simp only [halves, List.cons_append, List.nil_append] at this
    rw [ite_eq_right hr, this, joined_halves, joined_halves]
    rfl

/-! ## The whole -/

private theorem header_length (a b c : Nat) : (header a b c).length = 10 := rfl

theorem write_length (rs : List Reservation) (names : List (List UInt8)) (n : Node) :
    (write rs names n).length =
      10 + (reservationBlock rs).length + (n.structureBlock names).length +
        (strings names).length := by
  simp only [write, List.length_append, header_length]

private theorem length_le_flatMap {α β : Type} (f : α → List β) {l : List α} {a : α} (h : a ∈ l) :
    (f a).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => cases h
  | cons b rest ih =>
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- **The output is well formed**: the reader finds in it the reservations and the tree
that were meant. -/
theorem read_write {rs : List Reservation} {names : List (List UInt8)} {n : Node}
    (h : n.Valid rs names) : read (write rs names n) = some (rs, n) := by
  have hsize := h.size
  have hlen := write_length rs names n
  have hz := h.nonzero
  have hfits : ∀ t ∈ n.tokens, t.Fits names := by
    intro t ht
    cases t with
    | beginNode name => exact h.nodes _ ht
    | endNode => trivial
    | property p =>
      refine ⟨h.properties _ ht, ?_⟩
      have h1 := length_le_flatMap (Token.words names) ht
      have h2 := pad_length p.value
      simp only [Token.words, List.length_cons, wordsFor] at h1 h2
      simp only [Node.structureBlock, List.length_append] at hlen
      omega
  have hcount : n.tokens.length < (n.structureBlock names).length + 1 := by
    have : ∀ ts : List Token, ts.length ≤ (ts.flatMap (Token.words names)).length := by
      intro ts
      induction ts with
      | nil => simp
      | cons t rest ih =>
        have : 0 < (t.words names).length := by cases t <;> simp [Token.words]
        rw [List.flatMap_cons, List.length_append, List.length_cons]; omega
    have := this n.tokens
    simp only [Node.structureBlock, List.length_append, List.length_singleton]; omega
  have htokens := readTokens_words hz (by omega) hfits hcount
  have hw : write rs names n =
      header (reservationBlock rs).length (n.structureBlock names).length (strings names).length ++
        (reservationBlock rs ++ (n.structureBlock names ++ strings names)) := by
    simp only [write, List.append_assoc]
  have f : ∀ k, k < 2 ^ 32 → (UInt32.ofNat k).toNat = k := fun k hk =>
    UInt32.toNat_ofNat_of_lt' hk
  generalize hS : n.structureBlock names = S at *
  generalize hN : strings names = N at *
  have hb1 : readReservations ((write rs names n).drop (UInt32.toNat 40 / 4)) = some rs := by
    rw [hw, show UInt32.toNat 40 / 4 = 10 from rfl, List.drop_left' (header_length _ _ _)]
    exact readReservations_block h.unended _
  generalize hR : reservationBlock rs = R at *
  have hb2 : block (write rs names n) (.ofNat (4 * (10 + R.length))) (.ofNat (4 * S.length)) =
      some S := by
    unfold block
    rw [f _ (by omega), f _ (by omega), ite_eq_left (by omega), hw,
      Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide),
      ← header_length R.length S.length N.length, List.drop_length_add_append,
      List.drop_left' rfl, List.take_left' rfl]
  have hb3 : block (write rs names n) (.ofNat (4 * (10 + R.length + S.length)))
      (.ofNat (4 * N.length)) = some N := by
    unfold block
    rw [f _ (by omega), f _ (by omega), ite_eq_left (by omega), hw,
      Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide),
      ← header_length R.length S.length N.length, Nat.add_assoc, List.drop_length_add_append,
      List.drop_length_add_append, List.drop_left' rfl, List.take_length]
  have htotal : (UInt32.ofNat (4 * (10 + R.length + S.length + N.length))).toNat =
      4 * (write rs names n).length := by
    rw [f _ (by omega)]; omega
  have hr : read (write rs names n) = (do
      let reservations ← readReservations ((write rs names n).drop (UInt32.toNat 40 / 4))
      let structure_ ← block (write rs names n) (.ofNat (4 * (10 + R.length)))
        (.ofNat (4 * S.length))
      let names ← block (write rs names n) (.ofNat (4 * (10 + R.length + S.length)))
        (.ofNat (4 * N.length))
      let tokens ← readTokens names (structure_.length + 1) structure_
      return (reservations, ← readNode tokens)) := by
    generalize write rs names n = ws at *
    subst hw
    simp only [read, header, List.cons_append]
    rw [ite_eq_left]
    exact ⟨trivial, htotal, trivial, trivial, rfl⟩
  rw [hr, hb1, hb2, hb3]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [← hS, Node.structureBlock] at *
  rw [htokens]
  simp only [Option.bind_some, readNode_tokens]
  rfl

end Odo.Spec.DeviceTree

namespace Odo.Refinement.DeviceTree

open Odo.Spec.DeviceTree Odo.Spec.Board

/-! ## The core's words -/

open Odo.Core.DeviceTree (fill template)

/-- A small guest that has the same nodes as another. -/
private noncomputable def sample (processors : Nat) (console disk network shown hears shares : Bool) :
    Guest :=
  ⟨processors, 0, 0, 0, [], console, disk, network, if shown then 1 else 0, hears,
    if shares then 1 else 0⟩

/-- A token without what a property holds. -/
private noncomputable def bare : Token → Token
  | .property p => .property ⟨p.name, []⟩
  | t => t

/-- What a guest's tree calls its nodes and properties depends on no address or size, without
a common pool. -/
private theorem sample_own (g : Guest) (hc : g.common = 0) : (tree g).tokens.map bare =
    (tree (sample g.processors g.console g.disk g.network g.shown g.hears false)).tokens.map
      bare := by
  have hs : (sample g.processors g.console g.disk g.network g.shown g.hears false).shown =
      g.shown := by
    cases h : g.shown <;> simp [sample, Guest.shown]
  unfold tree chosen reserved pools disk screen keyboard pointer network virtio reach Guest.pooled
  rw [hs]
  generalize g.shown = shown
  simp only [sample, Node.tokens, tokensOf_append, tokensOf, List.map_cons, List.map_append]
  simp only [hc, ite_true, Bool.false_eq_true, ite_false]
  cases g.console <;> cases g.disk <;> cases g.network <;> cases shown <;> cases g.hears <;> rfl

/-- These nodes name the same things for every guest. -/
private theorem common_bare (g h : Guest) :
    (memory g).tokens.map bare = (memory h).tokens.map bare ∧
      (contiguous g).tokens.map bare = (contiguous h).tokens.map bare ∧
      (bus g).tokens.map bare = (bus h).tokens.map bare :=
  ⟨rfl, rfl, rfl⟩

/-- The same with one. -/
private theorem sample_common (g : Guest) (hc : g.common ≠ 0) : (tree g).tokens.map bare =
    (tree (sample g.processors g.console g.disk g.network g.shown g.hears true)).tokens.map
      bare := by
  have hs : (sample g.processors g.console g.disk g.network g.shown g.hears true).shown =
      g.shown := by
    cases h : g.shown <;> simp [sample, Guest.shown]
  have hd : (sample g.processors g.console g.disk g.network g.shown g.hears true).common ≠ 0 :=
    show ¬ (1 : UInt64) = 0 by decide
  have hp : (sample g.processors g.console g.disk g.network g.shown g.hears true).pooled =
      g.pooled := by
    unfold Guest.pooled; rw [hs]; rfl
  obtain ⟨h1, h2, h3⟩ := common_bare g
    (sample g.processors g.console g.disk g.network g.shown g.hears true)
  unfold tree chosen reserved disk screen keyboard pointer network virtio reach
  rw [hs, hp]
  simp only [hc, hd, ite_false, Node.tokens, tokensOf_append, tokensOf, List.map_cons,
    List.map_append, apply_ite tokensOf, apply_ite (List.map bare), h1, h2, h3]
  rfl

private theorem sample_bare (g : Guest) : (tree g).tokens.map bare =
    (tree (sample g.processors g.console g.disk g.network g.shown g.hears
      (g.common != 0))).tokens.map bare := by
  by_cases hc : g.common = 0
  · rw [show (g.common != 0) = false by rw [hc]; rfl]
    exact sample_own g hc
  · rw [show (g.common != 0) = true from bne_iff_ne.mpr hc]
    exact sample_common g hc

/-- Whether the format can hold a token's name. -/
private noncomputable def namable : Token → Bool
  | .beginNode name => !name.contains 0
  | .property p => names.contains p.name
  | .endNode => true

/-- The format can hold every guest's tree. -/
theorem tree_valid {g : Guest} (h : g.Valid) : (tree g).Valid (reservations g) names := by
  obtain ⟨p1, p8⟩ := h.processors
  have all : ∀ t ∈ (tree g).tokens, namable t = true := by
    have key : ∀ (n : Fin 8) (c d l s i w : Bool),
        (((tree (sample (n + 1) c d l s i w)).tokens.map bare).all namable) = true := by
      decide +kernel
    have := key ⟨g.processors - 1, by omega⟩ g.console g.disk g.network g.shown g.hears
      (g.common != 0)
    rw [show g.processors - 1 + 1 = g.processors by omega, ← sample_bare, List.all_eq_true] at this
    intro t ht
    have := this _ (List.mem_map_of_mem ht)
    cases t <;> exact this
  constructor
  · unfold reservations
    split
    · exact List.not_mem_nil
    · intro hm
      have := List.mem_singleton.mp hm
      exact absurd (congrArg Reservation.start this)
        (show ¬ (0 : UInt64) = .ofNat ramBase by decide)
  · intro name hn
    simpa [namable] using all _ hn
  · decide +kernel
  · intro p hp
    simpa [namable] using all _ hp
  · have := length_eq h
    omega

/-- **What the core emits is well formed**: a reader of the format finds in it the
reservations and the tree that the specification gives the guest. -/
theorem read_words {g : Guest} (h : g.Valid) : read (words g) = some (reservations g, tree g) := by
  rw [words_eq h, read_write (tree_valid h)]

end Odo.Refinement.DeviceTree
