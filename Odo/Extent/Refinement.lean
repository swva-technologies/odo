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

`search` is the loop that `rust/odo-core-extent` runs.  Every extent ends by 2^62 and the
sectors that are asked for are below 2^63, as the validator of the manifest and the face make sure.
-/

namespace Odo.Refinement.Extent

open Odo.Spec.Extent

/-- The extent that three words stand for. -/
noncomputable def extent (words : UInt64 × UInt64 × UInt64) : Extent :=
  ⟨words.1.toNat, words.2.1.toNat, words.2.2 != 0⟩

/-- The loop: the first extent that has the sector gives its place. -/
noncomputable def search (write : UInt64) : List (UInt64 × UInt64 × UInt64) → UInt64 → Option UInt64
  | [], _ => none
  | (first, count, access) :: rest, sector =>
    let word := Core.Extent.place sector first count access write
    if word < 0x4000000000000000 then some word
    else if word < 0x8000000000000000 then none
    else search write rest (word - 0x8000000000000000)

/-- **Refinement**: the loop over the core's answers finds the sector that the specification does,
or none if it does not. -/
theorem search_eq_spec (write : UInt64) (extents : List (UInt64 × UInt64 × UInt64))
    (sector : UInt64) (hs : sector.toNat < 2 ^ 63)
    (he : ∀ e ∈ extents, e.1.toNat + e.2.1.toNat ≤ 2 ^ 62) :
    (search write extents sector).map (·.toNat) =
      locate (write != 0) (extents.map extent) sector.toNat := by
  induction extents generalizing sector with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨first, count, access⟩ := e
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp he
    simp only at h1
    have top : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := rfl
    have low : (0x4000000000000000 : UInt64).toNat = 2 ^ 62 := rfl
    simp only [search, List.map_cons, locate, extent]
    by_cases h : sector < count
    · have hn := UInt64.lt_iff_toNat_lt.mp h
      have sum : (first + sector).toNat = first.toNat + sector.toNat := by
        rw [UInt64.toNat_add]; omega
      rw [ite_eq_left hn]
      cases r : access != 0 && write != 0 with
      | true =>
        rw [show Core.Extent.place sector first count access write = 0x4000000000000000 by
          unfold Core.Extent.place; rw [ite_eq_left h, r]; rfl]
        rfl
      | false =>
        rw [show Core.Extent.place sector first count access write = first + sector by
          unfold Core.Extent.place; rw [ite_eq_left h, r]; rfl,
          ite_eq_left (UInt64.lt_iff_toNat_lt.mpr (by rw [sum, low]; omega))]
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
      rw [show Core.Extent.place sector first count access write =
        0x8000000000000000 + (sector - count) from ite_eq_right h, ite_eq_right hn,
        ite_eq_right (by rw [UInt64.lt_iff_toNat_lt, sum, low]; omega),
        ite_eq_right (by rw [UInt64.lt_iff_toNat_lt, sum, top]; omega), ih _ (by rw [back]; omega) h2, back]

end Odo.Refinement.Extent
