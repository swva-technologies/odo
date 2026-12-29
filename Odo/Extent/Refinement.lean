-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Extent.Impl
import Odo.Extent.Spec

/-!
# A disk that several machines share: the core meets its specification

`search` is the loop that `rust/odo-core-extent` runs.  Every extent and its changes end by 2^62 and
the sectors that are asked for are below 2^63, as the validator of the manifest and the face make
sure.
-/

namespace Odo.Refinement.Extent

open Odo.Spec.Extent

/-- The words of an extent: its first sector, how many it has, and the manifest's `access` and
`changes`. -/
abbrev Row := UInt64 × UInt64 × UInt64 × UInt64

/-- The extent that they stand for. -/
noncomputable def extent (row : Row) : Extent :=
  ⟨row.1.toNat, row.2.1.toNat, if row.2.2.1 = 0 then .written
    else if row.2.2.1 = 2 then .fresh row.2.2.2.toNat else .readOnly⟩

/-- The loop: the first extent that has the sector gives its place. -/
noncomputable def search (write marked : UInt64) : List Row → UInt64 → Option UInt64
  | [], _ => none
  | (first, count, access, changes) :: rest, sector =>
    let word := Core.Extent.place sector first count access changes write marked
    if word < 0x4000000000000000 then some word
    else if word < 0x8000000000000000 then none
    else search write marked rest (word - 0x8000000000000000)

/-- **Refinement**: the loop over the core's answers finds the sector that the specification does,
or none if it does not. -/
theorem search_eq_spec (write marked : UInt64) (rows : List Row) (sector : UInt64)
    (hs : sector.toNat < 2 ^ 63)
    (he : ∀ e ∈ rows, e.1.toNat + e.2.1.toNat ≤ 2 ^ 62 ∧ e.2.2.2.toNat + e.2.1.toNat ≤ 2 ^ 62) :
    (search write marked rows sector).map (·.toNat) =
      locate (write != 0) (marked != 0) (rows.map extent) sector.toNat := by
  induction rows generalizing sector with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨first, count, access, changes⟩ := e
    obtain ⟨⟨h1, h3⟩, h2⟩ := List.forall_mem_cons.mp he
    simp only at h1 h3
    have top : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := rfl
    have low : (0x4000000000000000 : UInt64).toNat = 2 ^ 62 := rfl
    by_cases h : sector < count
    · have hn := UInt64.lt_iff_toNat_lt.mp h
      have sum : ∀ x : UInt64, x.toNat + count.toNat ≤ 2 ^ 62 →
          (x + sector).toNat = x.toNat + sector.toNat ∧ x + sector < 0x4000000000000000 := by
        intro x hx
        have : (x + sector).toNat = x.toNat + sector.toNat := by rw [UInt64.toNat_add]; omega
        exact ⟨this, UInt64.lt_iff_toNat_lt.mpr (by rw [this, low]; omega)⟩
      obtain ⟨s1, l1⟩ := sum first h1
      obtain ⟨s2, l2⟩ := sum changes h3
      simp only [search, Core.Extent.place, h, ite_true, List.map_cons, locate, find, extent, hn,
        Option.bind_some, Extent.place]
      by_cases a0 : access = 0
      · subst a0; simp [l1, s1]
      · by_cases a2 : access = 2
        · subst a2
          by_cases w : write = 0 <;> by_cases c : marked = 0 <;> simp [w, c, l1, l2, s1, s2]
        · by_cases w : write = 0
          · simp [a0, a2, w, l1, s1]
          · simp [a0, a2, w]
    · have hn := mt UInt64.lt_iff_toNat_lt.mpr h
      have rest_eq : (sector - count).toNat = sector.toNat - count.toNat :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
      have sum : (0x8000000000000000 + (sector - count)).toNat =
          2 ^ 63 + (sector.toNat - count.toNat) := by
        rw [UInt64.toNat_add, rest_eq, top]; omega
      have back : (0x8000000000000000 + (sector - count) - 0x8000000000000000).toNat =
          sector.toNat - count.toNat := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [sum, top]; omega)),
          sum, top]; omega
      have next : locate (write != 0) (marked != 0)
          ((first, count, access, changes) :: rest |>.map extent) sector.toNat =
          locate (write != 0) (marked != 0) (rest.map extent) (sector.toNat - count.toNat) := by
        simp [locate, find, extent, hn]
      rw [next]
      simp only [search]
      rw [show Core.Extent.place sector first count access changes write marked =
        0x8000000000000000 + (sector - count) from ite_eq_right h,
        ite_eq_right (by rw [UInt64.lt_iff_toNat_lt, sum, low]; omega),
        ite_eq_right (by rw [UInt64.lt_iff_toNat_lt, sum, top]; omega),
        ih _ (by rw [back]; omega) h2, back]

/-! ## The sectors that a machine changed -/

/-- What words of 64 bits say was changed: sector `s` is bit `s % 64` of word `s / 64`. -/
noncomputable def changed (words : List UInt64) (sector : Nat) : Bool :=
  (words.getD (sector / 64) 0).toNat.testBit (sector % 64)

/-- **Refinement**: the core reads the bit of a sector. -/
theorem marked_eq_spec (words : List UInt64) (sector : UInt64) :
    (Core.Extent.marked (words.getD (sector.toNat / 64) 0) sector != 0) =
      changed words sector.toNat := by
  unfold Core.Extent.marked changed
  generalize words.getD (sector.toNat / 64) 0 = word
  have h63 : (sector &&& 63).toNat = sector.toNat % 64 := by
    rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 6
  rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_and,
    UInt64.toNat_shiftRight, h63, Nat.mod_mod, Nat.testBit, Nat.and_comm]
  simp

/-- **Refinement**: once the core marked a sector, that is changed and all others are as they
were. -/
theorem mark_eq_spec (words : List UInt64) (sector : UInt64)
    (h : sector.toNat / 64 < words.length) :
    changed (words.set (sector.toNat / 64)
      (Core.Extent.mark (words.getD (sector.toNat / 64) 0) sector)) =
      also (changed words) sector.toNat := by
  funext x
  have h63 : (sector &&& 63).toNat = sector.toNat % 64 := by
    rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 6
  have bit : ((1 : UInt64) <<< (sector &&& 63)).toNat = 2 ^ (sector.toNat % 64) := by
    rw [UInt64.toNat_shiftLeft, h63, Nat.mod_mod, Nat.shiftLeft_eq]
    have : 2 ^ (sector.toNat % 64) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    simp only [UInt64.toNat_one, Nat.one_mul]
    exact Nat.mod_eq_of_lt this
  unfold changed also Core.Extent.mark
  by_cases hw : x / 64 = sector.toNat / 64
  · rw [hw]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]
    rw [UInt64.toNat_or, bit, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_comm]
    congr 1
    · rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, beq_iff_eq]
      omega
    · rw [hw]
  · have : (x == sector.toNat) = false := by simp; rintro rfl; exact hw rfl
    simp [List.getElem?_set_ne (Ne.symm hw), this]

/-- Nothing was changed if all words are 0. -/
theorem changed_zero (count : Nat) : changed (.replicate count 0) = fun _ => false := by
  funext x
  unfold changed
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> simp

end Odo.Refinement.Extent
