-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Decode.Refinement
import Odo.Exit.Spec

/-!
# Guest exits: theorems
-/

namespace Odo.Spec.Exit

open Odo.Spec.Decode (field dataAbortLowerEl)

/-- Over all 64 classes, a class has a named kind exactly when it is in that
kind's list. -/
theorem Kind.ofClass_eq_iff : ∀ (c : Fin 64) (k : Kind), k ≠ .unknown →
    (Kind.ofClass c = k ↔ c.val ∈ k.classes) := by
  intro c k
  cases k <;> revert c <;> decide

/-- A class is `unknown` exactly when no kind lists it. -/
theorem Kind.ofClass_unknown_iff (c : Fin 64) :
    Kind.ofClass c = .unknown ↔ ∀ k : Kind, c.val ∉ k.classes := by
  constructor
  · intro h k hk
    by_cases hu : k = .unknown
    · subst hu; cases hk
    · exact hu (((Kind.ofClass_eq_iff c k hu).mpr hk).symm.trans h)
  · intro h
    refine Decidable.byContradiction fun hu => ?_
    exact h _ ((Kind.ofClass_eq_iff c _ hu).mp rfl)

/-- A debug exit is reported only for a debugged VM, and there for exactly the
debug classes. -/
theorem kindOf_eq_debug_iff (debugged : Bool) (esr : UInt64) :
    kindOf debugged esr = .debug ↔
      debugged = true ∧ field esr 26 6 ∈ Kind.classes .debug := by
  have hc := Kind.ofClass_eq_iff ⟨field esr 26 6, Decode.field_lt esr 26 6⟩ .debug (by decide)
  rw [← hc]
  unfold kindOf
  cases debugged <;> split <;> simp_all

/-- Being debugged changes no other exit. -/
theorem kindOf_eq_iff (debugged : Bool) (esr : UInt64) (k : Kind) (hd : k ≠ .debug)
    (hu : k ≠ .unknown) :
    kindOf debugged esr = k ↔ Kind.ofClass (field esr 26 6) = k := by
  unfold kindOf
  cases debugged <;> split <;> simp_all [eq_comm]

/-- The data-abort decoder answers exactly the exits of kind `dataAbort`. -/
theorem decode_isSome_iff (debugged : Bool) (esr : UInt64) :
    (Decode.decode esr).isSome ↔ kindOf debugged esr = .dataAbort := by
  rw [kindOf_eq_iff debugged esr _ (by decide) (by decide)]
  have hc := Kind.ofClass_eq_iff ⟨field esr 26 6, Decode.field_lt esr 26 6⟩ .dataAbort (by decide)
  simp only [Kind.classes, List.mem_singleton] at hc
  rw [hc]
  unfold Decode.decode dataAbortLowerEl
  split <;> simp_all

end Odo.Spec.Exit
