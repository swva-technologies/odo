-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.System.Authority.Spec

/-!
# The authority of a VM's monitor: theorems
-/

namespace Odo.System

/-- In a duplicate-free list, an element sits at one index only. -/
theorem nodup_getElem?_inj {α : Type} {l : List α} (nd : l.Nodup) {i j : Nat} {x : α}
    (hi : l[i]? = some x) (hj : l[j]? = some x) : i = j := by
  rcases List.getElem?_eq_some_iff.mp hi with ⟨hi', hx⟩
  rcases List.getElem?_eq_some_iff.mp hj with ⟨hj', hy⟩
  have h := List.pairwise_iff_getElem.mp nd
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · exact absurd (hx.trans hy.symm) (h i j hi' hj' hlt)
  · exact heq
  · exact absurd (hy.trans hx.symm) (h j i hj' hi' hgt)

/-- In a well-formed authority a thread backs at most one vCPU, so a fault
the kernel reports on a thread names exactly one vCPU. -/
theorem VmAuthority.vcpuThread?_injective {a : VmAuthority} (wf : a.WellFormed)
    {v w : VcpuId} {t : SeLe4n.ThreadId}
    (hv : a.vcpuThread? v = some t) (hw : a.vcpuThread? w = some t) : v = w := by
  unfold vcpuThread? at hv hw
  have hidx : v.val.toNat = w.val.toNat := nodup_getElem?_inj wf hv hw
  cases v; cases w
  simp only [VcpuId.mk.injEq]
  exact UInt32.toNat_inj.mp hidx

end Odo.System
