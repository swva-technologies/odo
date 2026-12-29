-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Focus.Impl
import Odo.Focus.Refinement
import Odo.Focus.Spec
import Odo.Focus.Theorems
import Odo.Prelude
import Odo.Allowance.Impl
import Odo.Allowance.Refinement
import Odo.Allowance.Spec
import Odo.Allowance.Theorems
import Odo.Board.Spec
import Odo.Bundle.Impl
import Odo.Bundle.Refinement
import Odo.Bundle.Spec
import Odo.Bundle.Theorems
import Odo.Clock.Impl
import Odo.Clock.Refinement
import Odo.Clock.Spec
import Odo.Clock.Theorems
import Odo.Console.Impl
import Odo.Console.Refinement
import Odo.Console.Spec
import Odo.Console.Theorems
import Odo.Decode.Impl
import Odo.Decode.Refinement
import Odo.Decode.Spec
import Odo.Decode.Theorems
import Odo.Delivery.Refinement
import Odo.Delivery.Spec
import Odo.Delivery.Theorems
import Odo.DeviceTree.Impl
import Odo.DeviceTree.Refinement
import Odo.DeviceTree.Spec
import Odo.DeviceTree.Theorems
import Odo.Display.Impl
import Odo.Display.Refinement
import Odo.Display.Spec
import Odo.Display.Theorems
import Odo.Distributor.Impl
import Odo.Distributor.Refinement
import Odo.Distributor.Refinement.Banks
import Odo.Distributor.Refinement.Bits
import Odo.Distributor.Refinement.Registers
import Odo.Distributor.Refinement.Run
import Odo.Distributor.Spec
import Odo.Distributor.Theorems
import Odo.Elf.Impl
import Odo.Elf.Refinement
import Odo.Elf.Spec
import Odo.Elf.Theorems
import Odo.Exception.Impl
import Odo.Exception.Refinement
import Odo.Exception.Spec
import Odo.Exception.Theorems
import Odo.Exit.Refinement
import Odo.Exit.Spec
import Odo.Exit.Theorems
import Odo.Grant.Spec
import Odo.Grant.Theorems
import Odo.Extent.Impl
import Odo.Extent.Refinement
import Odo.Extent.Spec
import Odo.Extent.Theorems
import Odo.GuestMem.Refinement
import Odo.GuestMem.Spec
import Odo.GuestMem.Theorems
import Odo.GuestPlan.Spec
import Odo.GuestPlan.Theorems
import Odo.KernelImage.Impl
import Odo.KernelImage.Refinement
import Odo.KernelImage.Spec
import Odo.KernelImage.Theorems
import Odo.KernelLoad.Refinement
import Odo.KernelLoad.Spec
import Odo.KernelLoad.Theorems
import Odo.Lanes.Refinement
import Odo.Lanes.Spec
import Odo.Lifecycle.Impl
import Odo.Lifecycle.Refinement
import Odo.Lifecycle.Spec
import Odo.Lifecycle.Theorems
import Odo.Manifest.Impl
import Odo.Manifest.Refinement
import Odo.Manifest.Spec
import Odo.Manifest.Theorems
import Odo.MemoryMap.Impl
import Odo.MemoryMap.Refinement
import Odo.MemoryMap.Spec
import Odo.MemoryMap.Theorems
import Odo.Message.Impl
import Odo.Message.Refinement
import Odo.Message.Spec
import Odo.Message.Theorems
import Odo.Multiplexer.Impl
import Odo.Multiplexer.Refinement
import Odo.Multiplexer.Spec
import Odo.Multiplexer.Theorems
import Odo.Power.Impl
import Odo.Power.Refinement
import Odo.Power.Spec
import Odo.Power.Theorems
import Odo.Socket.Impl
import Odo.Socket.Refinement
import Odo.Socket.Spec
import Odo.Socket.Theorems
import Odo.Switch.Impl
import Odo.Switch.Refinement
import Odo.Switch.Spec
import Odo.Switch.Theorems
import Odo.SystemRegister.Impl
import Odo.SystemRegister.Refinement
import Odo.SystemRegister.Spec
import Odo.SystemRegister.Theorems
import Odo.Timer.Impl
import Odo.Timer.Refinement
import Odo.Timer.Spec
import Odo.Timer.Theorems
import Odo.VirtioDevice.Impl
import Odo.VirtioDevice.Refinement
import Odo.VirtioDevice.Spec
import Odo.VirtioDevice.Theorems
import Odo.VirtioGpu.Spec
import Odo.VirtioGpu.Theorems
import Odo.VirtioInput.Impl
import Odo.VirtioInput.Refinement
import Odo.VirtioInput.Spec
import Odo.VirtioInput.Theorems
import Odo.VirtioTransport.Impl
import Odo.VirtioTransport.Refinement
import Odo.VirtioTransport.Spec
import Odo.VirtioTransport.Theorems
import Odo.Virtqueue.Impl
import Odo.Virtqueue.Refinement
import Odo.Virtqueue.Spec
import Odo.Virtqueue.Theorems
import Odo.Watchdog.Impl
import Odo.Watchdog.Refinement
import Odo.Watchdog.Spec
import Odo.Watchdog.Theorems
import Odo.Windows.Impl
import Odo.Windows.Refinement
import Odo.Windows.Spec
import Odo.Windows.Theorems

/-!
# Odo

Root of the kernel-independent `Odo` library.  Each thing that is
specified has a directory, a unit, with up to four files: `Spec` says what it does,
`Impl` is the proved core that runs, linked into the Rust components, `Refinement` proves
that the core is the specification, and `Theorems` holds what else is proved.
`tests/Layout.lean` describes this.  The namespaces are split by role:

* `Odo.Prelude` — typed identifiers and the error type, mirrored by the
  `odo-types` crate.
* `Odo.Spec` — what each VMM component must do, stated abstractly.
* `Odo.Core` — the proved cores: the code that runs, written in Lean and
  linked into the Rust components.
* `Odo.Refinement` — proofs that each core refines its specification.
* `Odo.System` (library `OdoSystem`) — Odo composed with seLe4n.
-/
