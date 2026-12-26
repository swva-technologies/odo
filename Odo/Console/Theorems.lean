-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Console.Spec

/-!
# A development console: theorems
-/

namespace Odo.Spec.Console

/-- The console never says that it is full (`TXFF`, bit 5) or busy (`BUSY`, bit 3), so
a guest that waits for room never waits. -/
theorem never_waits : idle.testBit 5 = false ∧ idle.testBit 3 = false := by decide

end Odo.Spec.Console
