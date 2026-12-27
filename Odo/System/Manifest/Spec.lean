-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import SeLe4n.Kernel.Concurrency.Types
import SeLe4n.Kernel.InformationFlow.Policy
import SeLe4n.Kernel.SchedContext.Operations

/-!
# The manifest's limits are the kernel's: specification
-/

namespace Odo.System

/-- The kernel's label for a domain's: bit 0 is confidentiality, bit 1 is
integrity. -/
def securityLabel (label : UInt64) : SeLe4n.Kernel.SecurityLabel where
  confidentiality := if label &&& 1 = 1 then .high else .low
  integrity := if label &&& 2 = 2 then .trusted else .untrusted

end Odo.System
