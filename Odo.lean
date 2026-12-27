-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Prelude
import Odo.Board.Spec
import Odo.Console.Impl
import Odo.Console.Refinement
import Odo.Console.Spec
import Odo.Console.Theorems
import Odo.Decode.Impl
import Odo.Decode.Refinement
import Odo.Decode.Spec
import Odo.Decode.Theorems
import Odo.DeviceTree.Impl
import Odo.DeviceTree.Refinement
import Odo.DeviceTree.Spec
import Odo.DeviceTree.Theorems
import Odo.Exception.Impl
import Odo.Exception.Refinement
import Odo.Exception.Spec
import Odo.Exception.Theorems
import Odo.Exit.Refinement
import Odo.Exit.Spec
import Odo.Exit.Theorems
import Odo.GuestMem.Refinement
import Odo.GuestMem.Spec
import Odo.GuestMem.Theorems
import Odo.KernelImage.Impl
import Odo.KernelImage.Refinement
import Odo.KernelImage.Spec
import Odo.KernelImage.Theorems
import Odo.KernelLoad.Refinement
import Odo.KernelLoad.Spec
import Odo.KernelLoad.Theorems
import Odo.Lanes.Refinement
import Odo.Lanes.Spec
import Odo.Sha256.Impl
import Odo.Sha256.Refinement
import Odo.Sha256.Spec
import Odo.Sha256.Theorems
import Odo.SystemRegister.Impl
import Odo.SystemRegister.Refinement
import Odo.SystemRegister.Spec
import Odo.SystemRegister.Theorems
import Odo.Timer.Impl
import Odo.Timer.Refinement
import Odo.Timer.Spec
import Odo.Timer.Theorems
import Odo.Spec.Bundle
import Odo.Spec.Delivery
import Odo.Spec.Distributor
import Odo.Spec.Elf
import Odo.Spec.Grant
import Odo.Spec.GrantReturn
import Odo.Spec.GrantSafety
import Odo.Spec.Manifest
import Odo.Spec.MemoryMap
import Odo.Spec.Message
import Odo.Spec.Power
import Odo.Spec.VirtioDevice
import Odo.Spec.VirtioTransport
import Odo.Spec.Virtqueue
import Odo.Core.Bundle
import Odo.Core.Elf
import Odo.Core.Distributor
import Odo.Core.Manifest
import Odo.Core.MemoryMap
import Odo.Core.Message
import Odo.Core.Power
import Odo.Core.VirtioTransport
import Odo.Core.Virtqueue
import Odo.Refinement.Bundle
import Odo.Refinement.Elf
import Odo.Refinement.Grant
import Odo.Refinement.Delivery
import Odo.Refinement.Distributor
import Odo.Refinement.Manifest
import Odo.Refinement.MemoryMap
import Odo.Refinement.Message
import Odo.Refinement.Power
import Odo.Refinement.VirtioTransport
import Odo.Refinement.Virtqueue

/-!
# Odo

Root of the kernel-independent `Odo` library.  Each thing that is
specified has a directory, a unit, with up to four files: `Spec` says what it does,
`Impl` is the proved core that runs, linked into the Rust components, `Refinement` proves
that the core is the specification, and `Theorems` holds what else is proved.
`tests/Layout.lean` describes this, and lists the modules that have not moved into a unit
yet.  The namespaces are split by role:

* `Odo.Prelude` — typed identifiers and the error type, mirrored by the
  `odo-types` crate.
* `Odo.Spec` — what each VMM component must do, stated abstractly.
* `Odo.Core` — the proved cores: the code that runs, written in Lean and
  linked into the Rust components.
* `Odo.Refinement` — proofs that each core refines its specification.
* `Odo.System` (library `OdoSystem`) — Odo composed with seLe4n.
-/
