-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Odo/blob/main/LICENSE
-/

import Odo
import Odo.System

/-!
# Theorem surface

The statement of every theorem `docs/CLAIM_EVIDENCE_INDEX.md` cites, restated
here and discharged by the theorem itself.  Renaming, deleting or weakening a
cited theorem fails this module's build, so a public claim cannot outlive its
evidence.  Statements are spelled out in terms of addresses where they can
be, so weakening a definition they rest on fails too.
-/

open Odo Odo.Spec.GuestMem

-- Error codes are distinct.
example {a b : OdoError} (h : a.code = b.code) : a = b := OdoError.code_injective h

-- A validated region is the one asked for: non-empty, aligned, in range.
example {base : Ipa} {size : UInt64} {r : Region} (h : Region.mk? base size = .ok r) :
    r.base = base ∧ r.size = size ∧ 0 < size.toNat ∧ base.toNat % 4096 = 0 ∧
      size.toNat % 4096 = 0 ∧ base.toNat + size.toNat < 2 ^ 64 := Region.mk?_ok h

-- A guest address lies in at most one region of a disjoint map.
example {rs : List Region} (hd : Disjoint rs) {i j : Nat} {r s : Region} {a : Ipa}
    (hi : rs[i]? = some r) (hj : rs[j]? = some s)
    (hr : r.base.toNat ≤ a.toNat ∧ a.toNat < r.base.toNat + r.size.toNat)
    (hs : s.base.toNat ≤ a.toNat ∧ a.toNat < s.base.toNat + s.size.toNat) : i = j :=
  hd.address_unique hi hj hr hs

-- The empty map is disjoint, and inserting keeps it so, in the
-- specification and in the model of the Rust code.
example (cap : Nat) : Disjoint (Extracted.GuestMem.Map.empty cap).regions := List.Pairwise.nil
example {rs rs' : List Region} {r : Region} (hd : Disjoint rs) (h : insert rs r = .ok rs') :
    Disjoint rs' := insert_preserves_disjoint hd h
example {m m' : Extracted.GuestMem.Map} {r : Region} {i : Nat} (hd : Disjoint m.regions)
    (h : Extracted.GuestMem.insert m r = .ok (i, m')) : Disjoint m'.regions :=
  Refinement.GuestMem.insert_preserves_disjoint hd h

-- The model of the Rust code refines the specification.
example {m m' : Extracted.GuestMem.Map} {r : Region} {i : Nat}
    (h : Extracted.GuestMem.insert m r = .ok (i, m')) :
    insert m.regions r = .ok m'.regions ∧
      i = m.regions.length ∧ m'.cap = m.cap ∧ m'.regions.length ≤ m.cap :=
  Refinement.GuestMem.insert_refines h
example (m : Extracted.GuestMem.Map) (a : Ipa) :
    Extracted.GuestMem.lookup m a = lookup m.regions a :=
  Refinement.GuestMem.lookup_refines m a

-- A seLe4n thread backs at most one vCPU.
example {a : System.VmAuthority} (wf : a.vcpuThreads.Nodup) {v w : VcpuId}
    {t : SeLe4n.ThreadId} (hv : a.vcpuThreads[v.val.toNat]? = some t)
    (hw : a.vcpuThreads[w.val.toNat]? = some t) : v = w :=
  System.VmAuthority.vcpuThread?_injective wf hv hw
