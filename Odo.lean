-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Prelude
import Odo.Spec.Bundle
import Odo.Spec.Console
import Odo.Spec.Decode
import Odo.Spec.Delivery
import Odo.Spec.Distributor
import Odo.Spec.Elf
import Odo.Spec.Exception
import Odo.Spec.Exit
import Odo.Spec.Grant
import Odo.Spec.GrantReturn
import Odo.Spec.GrantSafety
import Odo.Spec.GuestMem
import Odo.Spec.Lanes
import Odo.Spec.KernelImage
import Odo.Spec.KernelLoad
import Odo.Spec.DeviceTree
import Odo.Spec.Board
import Odo.Spec.Manifest
import Odo.Spec.MemoryMap
import Odo.Spec.Message
import Odo.Spec.Power
import Odo.Spec.Sha256
import Odo.Spec.SystemRegister
import Odo.Spec.Timer
import Odo.Spec.VirtioDevice
import Odo.Spec.VirtioTransport
import Odo.Spec.Virtqueue
import Odo.Core.Bundle
import Odo.Core.Console
import Odo.Core.Decode
import Odo.Core.Elf
import Odo.Core.Exception
import Odo.Core.KernelImage
import Odo.Core.DeviceTree
import Odo.Core.Distributor
import Odo.Core.Manifest
import Odo.Core.MemoryMap
import Odo.Core.Message
import Odo.Core.Power
import Odo.Core.Sha256
import Odo.Core.SystemRegister
import Odo.Core.Timer
import Odo.Core.VirtioTransport
import Odo.Core.Virtqueue
import Odo.Refinement.Bundle
import Odo.Refinement.Console
import Odo.Refinement.Decode
import Odo.Refinement.Elf
import Odo.Refinement.Exception
import Odo.Refinement.Exit
import Odo.Refinement.Grant
import Odo.Refinement.KernelImage
import Odo.Refinement.KernelLoad
import Odo.Refinement.KernelPeek
import Odo.Refinement.Delivery
import Odo.Refinement.DeviceTree
import Odo.Refinement.Distributor
import Odo.Refinement.Manifest
import Odo.Refinement.MemoryMap
import Odo.Refinement.Message
import Odo.Refinement.Power
import Odo.Refinement.Sha256
import Odo.Refinement.SystemRegister
import Odo.Refinement.Timer
import Odo.Refinement.VirtioTransport
import Odo.Refinement.Virtqueue

/-!
# Odo

Root of the kernel-independent `Odo` library.  The tree is split by role:

* `Odo.Prelude` — typed identifiers and the error type, mirrored by the
  `odo-types` crate.
* `Odo.Spec` — what each VMM component must do, stated abstractly.
* `Odo.Core` — the proved cores: the code that runs, written in Lean and
  linked into the Rust components.
* `Odo.Refinement` — proofs that each core refines its specification.
* `Odo.System` (library `OdoSystem`) — Odo composed with seLe4n.
-/
