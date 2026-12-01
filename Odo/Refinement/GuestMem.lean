-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Odo/blob/main/LICENSE
-/

import Odo.Extracted.GuestMem

/-!
# Guest-physical memory map: refinement

The extracted model of `odo-core-guestmem` refines the specification: a
successful extracted insert is a successful specified insert, at the index
the Rust code reports, and lookups agree exactly.  Hence the Rust map's
regions stay pairwise disjoint (`insert_preserves_disjoint`).
-/

namespace Odo.Refinement.GuestMem

open Odo.Spec.GuestMem
open Odo.Extracted.GuestMem (Map)

/-- A successful extracted insert is the specified insert, answers the
index of the new region, and keeps the capacity. -/
theorem insert_refines {m m' : Map} {r : Region} {i : Nat}
    (h : Extracted.GuestMem.insert m r = .ok (i, m')) :
    Spec.GuestMem.insert m.regions r = .ok m'.regions ∧
      i = m.regions.length ∧ m'.cap = m.cap ∧ m'.regions.length ≤ m.cap := by
  unfold Extracted.GuestMem.insert at h
  split at h
  · cases h
  · rename_i hany
    split at h
    · cases h
    · rename_i hcap
      cases h
      refine ⟨?_, rfl, rfl, ?_⟩
      · simp [Spec.GuestMem.insert, hany]
      · simp only [List.length_append, List.length_singleton]
        omega

/-- Extracted and specified lookups agree. -/
theorem lookup_refines (m : Map) (a : Nat) :
    Extracted.GuestMem.lookup m a = Spec.GuestMem.lookup m.regions a := rfl

/-- The Rust map's regions stay pairwise disjoint across inserts. -/
theorem insert_preserves_disjoint {m m' : Map} {r : Region} {i : Nat}
    (hd : Disjoint m.regions) (h : Extracted.GuestMem.insert m r = .ok (i, m')) :
    Disjoint m'.regions :=
  Spec.GuestMem.insert_preserves_disjoint hd (insert_refines h).1

end Odo.Refinement.GuestMem
