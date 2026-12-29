-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Watchdog.Spec

/-!
# A watchdog: what is so of it
-/

namespace Odo.Spec.Watchdog

variable {s : State} {now later : Nat}

/-- **It does not matter how often somebody looks.** -/
theorem pass_pass (s : State) (h : now ≤ later) : pass (pass s now) later = pass s later := by
  obtain ⟨on, warns, hung, ticks, last⟩ := s
  cases on <;> cases warns <;> simp only [pass, State.warn, State.hang] <;> (repeat' split) <;>
    simp_all <;> omega

/-- For how long it says nothing new. -/
theorem quiet_correct {rest : Nat} (h : quiet s now = some rest) (ticks : Nat) :
    pass s (now + ticks) = pass s now ↔ ticks ≤ rest := by
  obtain ⟨on, warns, hung, each, last⟩ := s
  revert h
  cases on <;> cases warns <;> cases hung <;>
    simp only [quiet, pass, State.warn, State.hang] <;> (repeat' split) <;>
    simp_all <;> omega

/-- **A guest that pets it in time hears nothing**: not for as many ticks as it asked for. -/
theorem petted_quiet (hl : later ≤ now + s.ticks) (hon : s.on = true) :
    pass (s.petted now) later = s.petted now := by
  obtain ⟨on, warns, hung, each, last⟩ := s
  subst hon
  simp only [pass, State.petted, State.warn, State.hang] <;> (repeat' split) <;>
    simp_all <;> omega

/-- **A guest that does not is reported**: first by the interrupt, then as hung, each after as many
ticks as it asked for, and not before. -/
theorem unpetted (now later : Nat) (hon : s.on = true) :
    (pass (s.petted now) later).warns = decide (now + s.ticks < later) ∧
      (pass (s.petted now) later).hung = decide (now + s.ticks + 1 + s.ticks < later) := by
  obtain ⟨on, warns, hung, each, last⟩ := s
  subst hon
  simp only [pass, State.petted, State.warn, State.hang] <;> (repeat' split) <;>
    simp_all <;> omega

/-- One that is off says nothing, whatever time passes. -/
theorem off_pass (h : s.on = false) : pass s now = s := by
  simp [pass, State.warn, State.hang, h]

end Odo.Spec.Watchdog
