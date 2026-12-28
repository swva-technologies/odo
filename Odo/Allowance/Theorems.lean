-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Allowance.Refinement

/-!
# An allowance: theorems
-/

namespace Odo.Spec.Allowance

/-- The counts of these requests do not go down, from `first` on, and none is after `last`. -/
def Ordered (first last : Nat) : List (Nat × Nat) → Prop
  | [] => first ≤ last
  | (now, _) :: rest => first ≤ now ∧ Ordered now last rest

/-- **A guest gets no more than its allowance**, whatever it asks for and however often: what it
is given between two counts costs at most the ticks between them and one burst.  So as long as
the service makes as much as all the allowances together, no guest can take what is another's. -/
theorem run_bounded (r : Rate) {last : Nat} :
    ∀ (requests : List (Nat × Nat)) (first whole : Nat),
    whole ≤ first + r.burst → Ordered first last requests →
    (r.run whole requests).1 * r.cost + max first whole ≤ last + r.burst
  | [], first, whole, hw, ho => by
    have : first ≤ last := ho
    simp only [Rate.run]; omega
  | (now, wanted) :: rest, first, whole, hw, ho => by
    obtain ⟨h1, h2⟩ := ho
    have hg := (grant_le r now whole wanted).2
    have ih := run_bounded r rest now (r.after now whole (r.grant now whole wanted))
      (after_le (by omega) hg) h2
    simp only [Rate.run, Nat.add_mul]
    unfold Rate.after at ih ⊢
    omega

/-- **A guest that waits gets something**: there is a unit after `delay` ticks and not before. -/
theorem delay_correct {r : Rate} (h : r.Valid) (now whole ticks : Nat) :
    0 < r.left (now + ticks) whole ↔ r.delay now whole ≤ ticks := by
  obtain ⟨h1, h2⟩ := h
  unfold Rate.left Rate.delay
  rw [Nat.div_pos_iff]
  omega

end Odo.Spec.Allowance
