-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Prelude
import SeLe4n.Prelude

/-!
# The authority of a VM's monitor: specification

The seLe4n threads that run a VM's vCPUs and the address space its guest memory
lives in.
-/

namespace Odo.System

/-- The kernel objects through which the VMM runs one VM. -/
structure VmAuthority where
  /-- The VM this authority belongs to. -/
  vm : VmId
  /-- The seLe4n thread backing each vCPU, indexed by `VcpuId.val`. -/
  vcpuThreads : List SeLe4n.ThreadId
  /-- The address space holding the guest's stage-2 mappings. -/
  guestAsid : SeLe4n.ASID

/-- No seLe4n thread backs two vCPUs. -/
def VmAuthority.WellFormed (a : VmAuthority) : Prop := a.vcpuThreads.Nodup

/-- The thread backing vCPU `v`, if the VM has one. -/
def VmAuthority.vcpuThread? (a : VmAuthority) (v : VcpuId) : Option SeLe4n.ThreadId :=
  a.vcpuThreads[v.val.toNat]?

end Odo.System
