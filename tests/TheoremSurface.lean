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

-- The empty map is disjoint, and inserting keeps it so.
example : Disjoint [] := List.Pairwise.nil
example {rs rs' : List Region} {r : Region} (hd : Disjoint rs) (h : insert rs r = .ok rs') :
    Disjoint rs' := insert_preserves_disjoint hd h

-- The decoder that runs answers as the specification does, on every syndrome.
example (esr : UInt64) : Refinement.Decode.unpack (Core.Decode.decode esr) =
    Spec.Decode.decode esr := Refinement.Decode.decode_eq_spec esr

-- It ignores every bit the specification does not name, 63:32 among them.
example (esr : UInt64) : Core.Decode.decode (esr &&& 0xfdffc1ff) = Core.Decode.decode esr :=
  Refinement.Decode.decode_ignores esr

-- A decoded access names one of the 32 registers.
example {esr : UInt64} {d : Spec.Decode.DataAbort} {a : Spec.Decode.Access}
    (h : Spec.Decode.decode esr = some d) (ha : d.access = some a) : a.register < 32 :=
  Spec.Decode.decode_register_lt h ha

-- Every exception class has the kind that lists it, and `unknown` otherwise.
example (c : Fin 64) (k : Spec.Exit.Kind) (h : k ≠ .unknown) :
    Spec.Exit.Kind.ofClass c = k ↔ c.val ∈ k.classes := Spec.Exit.Kind.ofClass_eq_iff c k h
example (c : Fin 64) : Spec.Exit.Kind.ofClass c = .unknown ↔
    ∀ k : Spec.Exit.Kind, c.val ∉ k.classes := Spec.Exit.Kind.ofClass_unknown_iff c

-- The data-abort decoder answers exactly the exits of that kind.
example (esr : UInt64) : (Spec.Decode.decode esr).isSome ↔ Spec.Exit.kindOf esr = .dataAbort :=
  Spec.Exit.decode_isSome_iff esr

-- Adding a region keeps the address map well formed.
example {m m' : Spec.MemoryMap.Map} {use : Spec.MemoryMap.Use} {base : Ipa} {size : UInt64}
    (wf : Spec.MemoryMap.WellFormed m) (h : Spec.MemoryMap.add m use base size = .ok m') :
    Spec.MemoryMap.WellFormed m' := Spec.MemoryMap.add_wellFormed wf h

-- An accepted access lies wholly in one region that allows it; nothing wraps.
example {m : Spec.MemoryMap.Map} (wf : Spec.MemoryMap.WellFormed m) {a : Ipa}
    {width : Spec.Decode.Width} {write : Bool} {p : Spec.MemoryMap.Place}
    (h : Spec.MemoryMap.resolve m a width write = .ok p) :
    ∃ e, m[p.index]? = some e ∧ e.region.base.toNat + p.offset = a.toNat ∧
      p.offset + width.bytes ≤ e.region.size.toNat ∧ a.toNat + width.bytes < 2 ^ 64 ∧
      (write = true → e.use ≠ .rom) := Spec.MemoryMap.resolve_in_bounds wf h

-- An accepted buffer lies wholly in one region of RAM.
example {m : Spec.MemoryMap.Map} (wf : Spec.MemoryMap.WellFormed m) {a : Ipa} {length : Nat}
    {p : Spec.MemoryMap.Place} (h : Spec.MemoryMap.resolveRam m a length = .ok p) :
    ∃ e, m[p.index]? = some e ∧ e.use = .ram ∧ e.region.base.toNat + p.offset = a.toNat ∧
      p.offset + length ≤ e.region.size.toNat ∧ a.toNat + length < 2 ^ 64 :=
  Spec.MemoryMap.resolveRam_in_bounds wf h

-- A timer's line is up at its deadline and at no tick before it.
example {t : Spec.Timer.Timer} {now : UInt64} {d : Nat} (h : t.delay now = some d) :
    t.line (now + UInt64.ofNat d) = true ∧ ∀ k < d, t.line (now + UInt64.ofNat k) = false :=
  Spec.Timer.delay_correct h

-- With no deadline it is never up.
example {t : Spec.Timer.Timer} {now : UInt64} (h : t.delay now = none) (count : UInt64) :
    t.line count = false := Spec.Timer.delay_none h count

-- `CPU_ON` starts exactly a processor that is off, at an allowed entry point.
example {m : Spec.MemoryMap.Map} {s : Spec.Power.State} {target entry context : UInt64} :
    (Spec.Power.cpuOn m s target entry context).2 = .start target.toNat entry context ↔
      s[target.toNat]? = some .off ∧ Spec.Power.entryOk m entry = true :=
  Spec.Power.cpuOn_starts_iff

-- A power call changes no processor but its caller and the one it starts.
example {m : Spec.MemoryMap.Map} {s : Spec.Power.State} {caller : Nat} {c : Spec.Power.Call}
    {i : Nat} (hc : i ≠ caller) (hs : ∀ e x, (Spec.Power.step m s caller c).2 ≠ .start i e x)
    (ho : (Spec.Power.step m s caller c).2 ≠ .shutdown)
    (hr : (Spec.Power.step m s caller c).2 ≠ .reset) :
    (Spec.Power.step m s caller c).1[i]? = s[i]? := Spec.Power.step_frame hc hs ho hr

-- A seLe4n thread backs at most one vCPU.
example {a : System.VmAuthority} (wf : a.vcpuThreads.Nodup) {v w : VcpuId}
    {t : SeLe4n.ThreadId} (hv : a.vcpuThreads[v.val.toNat]? = some t)
    (hw : a.vcpuThreads[w.val.toNat]? = some t) : v = w :=
  System.VmAuthority.vcpuThread?_injective wf hv hw
