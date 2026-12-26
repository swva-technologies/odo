-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.SystemRegister.Refinement

/-!
# Trapped system registers: theorems
-/

namespace Odo.Spec.SystemRegister

open Odo.Spec.Decode (field flag)
open Odo.Spec.Lanes

/-- Every hidden feature reads as absent, whatever the hardware has. -/
theorem hidden_absent : ∀ f ∈ hidden, ∀ hardware, lane 4 (view f.2.1 hardware) f.2.2 = 0 := by
  have table : ∀ f ∈ hidden, f.2.2 < 16 ∧ shown f.2.1 f.2.2 = .fixed 0 := by decide
  intro f hf hardware
  obtain ⟨hi, hs⟩ := table f hf
  rw [view_field f.2.1 hardware hi, hs]

end Odo.Spec.SystemRegister
