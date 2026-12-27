-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Elf.Refinement

/-!
# Program files: theorems
-/

namespace Odo.Spec.Elf

/-- No address is on a page of two segments of an accepted file. -/
theorem scan_pages_disjoint {length : Nat} {hs : List ProgramHeader} {lowest : Nat}
    {ss : List Segment} (h : scan length lowest hs = some ss) :
    ss.Pairwise fun a b => ∀ x, ¬ (a.address ≤ x ∧ x < a.pagesEnd ∧
      b.address ≤ x ∧ x < b.pagesEnd) :=
  (scan_sound h).2.imp fun hab x hx => by omega

/-- The program headers of an accepted file header are in the file. -/
theorem segments?_in_file {h : Header} {length : UInt64} {n : Nat}
    (hn : segments? h length = some n) :
    0 < n ∧ n ≤ maxSegments ∧ 64 + 56 * n ≤ length.toNat := by
  unfold segments? at hn
  simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hn
  obtain ⟨⟨_, _, _, _, _, h1, h2, h3⟩, rfl⟩ := hn
  exact ⟨h1, h2, h3⟩

end Odo.Spec.Elf
