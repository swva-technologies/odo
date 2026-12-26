-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.GuestMem.Spec

/-!
# Guest-physical memory map: lemmas for refinements
-/

namespace Odo.Spec.GuestMem

/-- In a disjoint map an address lies in at most one region. -/
theorem Disjoint.address_unique {rs : List Region} (hd : Disjoint rs) {i j : Nat}
    {r s : Region} {a : Ipa} (hi : rs[i]? = some r) (hj : rs[j]? = some s)
    (hr : r.base.toNat ≤ a.toNat ∧ a.toNat < r.base.toNat + r.size.toNat)
    (hs : s.base.toNat ≤ a.toNat ∧ a.toNat < s.base.toNat + s.size.toNat) : i = j := by
  rcases List.getElem?_eq_some_iff.mp hi with ⟨hi', rfl⟩
  rcases List.getElem?_eq_some_iff.mp hj with ⟨hj', rfl⟩
  have h := List.pairwise_iff_getElem.mp hd
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · have := h i j hi' hj' hlt
    unfold Region.overlaps Region.endAddr at this
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at this
    omega
  · exact heq
  · have := h j i hj' hi' hgt
    unfold Region.overlaps Region.endAddr at this
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at this
    omega

end Odo.Spec.GuestMem
