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

`search` is the loop that `rust/odo-core-extent` runs.  Every extent ends before 2^63 and so do
the sectors that are asked for, as the validator of the manifest and the face make sure.
-/

namespace Odo.Refinement.Extent

open Odo.Spec.Extent

/-- The extent that two words stand for. -/
noncomputable def extent (words : UInt64 × UInt64) : Extent := ⟨words.1.toNat, words.2.toNat⟩

/-- The loop: the first extent that has the sector gives its place. -/
noncomputable def search : List (UInt64 × UInt64) → UInt64 → Option UInt64
  | [], _ => none
  | (first, count) :: rest, sector =>
    let word := Core.Extent.place sector first count
    if word < 0x8000000000000000 then some word else search rest (word - 0x8000000000000000)

/-- **Refinement**: the loop over the core's answers finds the sector that the specification does,
or none if it does not. -/
theorem search_eq_spec (extents : List (UInt64 × UInt64)) (sector : UInt64)
    (hs : sector.toNat < 2 ^ 63) (he : ∀ e ∈ extents, e.1.toNat + e.2.toNat ≤ 2 ^ 63) :
    (search extents sector).map (·.toNat) = locate (extents.map extent) sector.toNat := by
  induction extents generalizing sector with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨first, count⟩ := e
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp he
    simp only at h1
    have top : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := rfl
    simp only [search, List.map_cons, locate, extent]
    by_cases h : sector < count
    · have hn := UInt64.lt_iff_toNat_lt.mp h
      have sum : (first + sector).toNat = first.toNat + sector.toNat := by
        rw [UInt64.toNat_add]; omega
      rw [show Core.Extent.place sector first count = first + sector from ite_eq_left h,
        ite_eq_left hn,
        ite_eq_left (UInt64.lt_iff_toNat_lt.mpr (by rw [sum, top]; omega))]
      simp [sum]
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
      rw [show Core.Extent.place sector first count = 0x8000000000000000 + (sector - count) from
        ite_eq_right h, ite_eq_right hn, ite_eq_right (by
        rw [UInt64.lt_iff_toNat_lt, sum, top]; omega), ih _ (by rw [back]; omega) h2, back]

end Odo.Refinement.Extent
