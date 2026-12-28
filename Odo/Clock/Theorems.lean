-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Clock.Refinement

/-!
# A real-time clock: theorems
-/

namespace Odo.Spec.Clock

/-- **A clock that was set goes on from there**: so many seconds after the guest wrote a time, it
reads that many more. -/
theorem read_after_set (value now ahead passed : Nat) :
    read time (now + passed) (write load value now ahead) = (value + passed) % 2 ^ 32 := by
  simp only [read, write, guestTime, ite_true]
  omega

/-- Only a write of the time changes how far a guest is ahead. -/
theorem write_other {offset : Nat} (h : offset ≠ load) (value now ahead : Nat) :
    write offset value now ahead = ahead := ite_eq_right h

/-- What a guest reads is a word of 32 bits. -/
theorem read_lt (offset now ahead : Nat) : read offset now ahead < 2 ^ 32 := by
  unfold read
  split
  · exact Nat.mod_lt _ (by decide)
  split
  · decide
  split
  · have : ∀ i : Nat, identity.getD i 0 < 2 ^ 32 := by
      intro i
      by_cases h : i < 8
      · exact (by decide : ∀ i : Fin 8, identity.getD i 0 < 2 ^ 32) ⟨i, h⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]; decide
    exact this _
  · decide

end Odo.Spec.Clock
