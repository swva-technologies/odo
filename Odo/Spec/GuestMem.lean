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
# Guest-physical memory map: specification

A guest's RAM is a list of non-empty, page-aligned regions of
guest-physical (intermediate physical) address space.  The one invariant
the rest of the VMM relies on is `Disjoint`: no two regions share an
address, so a guest-physical address resolves to at most one region and
hence one backing frame.  `insert_preserves_disjoint` proves that the only
way to grow the map keeps it; `Disjoint.address_unique` is what it buys.
-/

namespace Odo.Spec.GuestMem

/-- A region `[base, base + size)` of guest-physical memory. -/
structure Region where
  /-- First address. -/
  base : Ipa
  /-- Length in bytes. -/
  size : UInt64
  deriving DecidableEq, Repr

/-- Validates a candidate region.  The order of the checks is part of the
specification (an empty, misaligned region is `invalidRange`):
empty, then alignment, then overflow of the 64-bit address space. -/
def Region.mk? (base : Ipa) (size : UInt64) : Except OdoError Region :=
  if size = 0 then .error .invalidRange
  else if base.toNat % pageSize ≠ 0 ∨ size.toNat % pageSize ≠ 0 then .error .misaligned
  else if base.toNat + size.toNat ≥ wordLimit then .error .invalidRange
  else .ok ⟨base, size⟩

/-- One past the region's last address. -/
def Region.endAddr (r : Region) : Nat := r.base.toNat + r.size.toNat

/-- Whether `a` falls inside `r`. -/
def Region.contains (r : Region) (a : Ipa) : Bool :=
  decide (r.base.toNat ≤ a.toNat) && decide (a.toNat < r.endAddr)

/-- Whether two regions share at least one address. -/
def Region.overlaps (r s : Region) : Bool :=
  decide (r.base.toNat < s.endAddr) && decide (s.base.toNat < r.endAddr)

/-- The map invariant: regions are pairwise disjoint. -/
def Disjoint (rs : List Region) : Prop :=
  rs.Pairwise fun a b => a.overlaps b = false

/-- Adds `r` at the end of the map, refusing it if it overlaps a region
already present. -/
def insert (rs : List Region) (r : Region) : Except OdoError (List Region) :=
  if rs.any (·.overlaps r) then .error .overlap else .ok (rs ++ [r])

/-- Index of the region containing `a`, if any. -/
def lookup (rs : List Region) (a : Ipa) : Option Nat :=
  rs.findIdx? (·.contains a)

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
