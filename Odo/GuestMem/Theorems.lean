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
# Guest-physical memory map: theorems
-/

namespace Odo.Spec.GuestMem

/-- A region that passed validation is non-empty, aligned and in range. -/
theorem Region.mk?_ok {base : Ipa} {size : UInt64} {r : Region} (h : Region.mk? base size = .ok r) :
    r.base = base ∧ r.size = size ∧ 0 < size.toNat ∧
      base.toNat % pageSize = 0 ∧ size.toNat % pageSize = 0 ∧
      base.toNat + size.toNat < wordLimit := by
  unfold Region.mk? at h
  split at h
  · cases h
  · rename_i hne
    have hpos : size.toNat ≠ 0 := fun h0 => hne (UInt64.toNat_inj.mp h0)
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
        refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The only way to grow the map keeps every pair of regions disjoint. -/
theorem insert_preserves_disjoint {rs rs' : List Region} {r : Region}
    (hd : Disjoint rs) (h : insert rs r = .ok rs') : Disjoint rs' := by
  unfold insert at h
  split at h
  · cases h
  · rename_i hany
    cases h
    unfold Disjoint at hd ⊢
    refine List.pairwise_append.mpr ⟨hd, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at hany
    exact hany a ha

end Odo.Spec.GuestMem
