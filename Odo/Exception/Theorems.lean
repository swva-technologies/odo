-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Exception.Spec

/-!
# Exceptions the monitor hands to a guest: theorems
-/

namespace Odo.Spec.Exception

open Odo.Spec.Decode (field flag)

/-- An exception enters the guest's own vector table. -/
theorem vector_in_table (st table : UInt64) :
    table.toNat / 2 ^ 11 * 2 ^ 11 ≤ vector st table ∧
      vector st table < table.toNat / 2 ^ 11 * 2 ^ 11 + 2 ^ 11 := by
  unfold vector
  cases Origin.ofStatus st <;> simp only [Origin.offset] <;> omega

end Odo.Spec.Exception
