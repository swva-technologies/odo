-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo
import Odo.System

/-!
# Theorem surface

The statement of every theorem `docs/CLAIM_EVIDENCE_INDEX.md` cites, restated
here and discharged by the theorem itself.  Renaming, deleting or weakening a
cited theorem fails this module's build, so a public claim cannot outlive its
evidence.
-/

open Odo

-- Error codes are distinct.
example {a b : OdoError} (h : a.code = b.code) : a = b := OdoError.code_injective h

-- A seLe4n thread backs at most one vCPU.
example {a : System.VmAuthority} (wf : a.vcpuThreads.Nodup) {v w : VcpuId}
    {t : SeLe4n.ThreadId} (hv : a.vcpuThreads[v.val.toNat]? = some t)
    (hw : a.vcpuThreads[w.val.toNat]? = some t) : v = w :=
  System.VmAuthority.vcpuThread?_injective wf hv hw
