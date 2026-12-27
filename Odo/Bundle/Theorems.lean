-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Bundle.Spec

/-!
# The boot bundle: theorems
-/

namespace Odo.Spec.Bundle

/-- A bundle whose reader has fewer bytes than it says it holds is refused. -/
theorem items?_truncated {h : Header} {length : UInt64} (ht : length.toNat < h.total.toNat) :
    items? h length = none := by
  unfold items?
  rw [ite_eq_right]
  rintro ⟨_, _, _, _, _, h6⟩
  omega

/-- The table of an accepted bundle is inside it. -/
theorem items?_table_inside {h : Header} {length : UInt64} {n : Nat}
    (hn : items? h length = some n) :
    0 < n ∧ n ≤ maxItems ∧ tableEnd n ≤ h.total.toNat ∧ h.total.toNat ≤ length.toNat := by
  unfold items? at hn
  simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hn
  obtain ⟨⟨_, _, h1, h2, h3, h4⟩, rfl⟩ := hn
  exact ⟨h1, h2, h3, h4⟩

end Odo.Spec.Bundle
