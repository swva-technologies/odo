-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.Decode

/-!
# Guest exits: which exceptions reach the monitor, and as what

An exception taken from a guest carries a six-bit class (`ESR_EL2.EC`, Arm
DDI 0487).  This module maps each of the 64 classes to an exit kind, under the
trap configuration the kernel fixes for every guest (seLe4n's
`HYPERVISOR_SUPPORT_PLAN.md`, VZ4.4).  One bit of it is the VM's to choose, when
the VM is created: whether it is debugged from outside (decision D22).

The configuration decides which classes a guest can raise:

| Class | Raised by | Because |
|---|---|---|
| `0x01` | `WFI` | `HCR_EL2.TWI` |
| `0x03`–`0x06`, `0x0c` | an AArch32 program's coprocessor access | `MDCR_EL2`, `CNTHCTL_EL2`,
  `HCR_EL2.TIDCP` |
| `0x07` | FP or SIMD use | `CPTR_EL2`, while the kernel switches it lazily |
| `0x16` | `HVC` | always |
| `0x17` | `SMC` | `HCR_EL2.TSC` |
| `0x18` | a system register or system instruction | `HCR_EL2.TID3`, `TACR`, `TSW`,
  `TIDCP`; `MDCR_EL2`; `CPTR_EL2`; `CNTHCTL_EL2` |
| `0x20`, `0x24` | an instruction or data abort | stage 2 |
| `0x2f` | a system error | `HCR_EL2.AMO` |
| `0x30`, `0x32`, `0x34`, `0x38`, `0x3c` | breakpoint, step, watchpoint, `BKPT`,
  `BRK` | `MDCR_EL2.TDE`, set only for a debugged VM |

A guest kernel's own `BRK`, which Linux uses for warnings and probes, therefore
goes straight to that kernel.  The other debug exceptions are switched on in
registers a guest cannot write (`Odo.Spec.SystemRegister`), so the kernel must
hold `MDSCR_EL1` at zero while a guest that is not debugged runs.

`HCR_EL2.RW` makes the guest's kernel AArch64, and its programs may still be
AArch32.  The classes that remain are `unknown`: they are taken to the guest's
own EL1 (an undefined instruction, an illegal state, a misaligned program
counter or stack pointer), belong to an exception from EL2 itself, need an
AArch32 kernel, or need an extension the Cortex-A76 lacks.  The monitor must
treat `unknown` as possible all the same, and must not resume the guest as if
it had answered it.
-/

namespace Odo.Spec.Exit

open Odo.Spec.Decode (field dataAbortLowerEl)

/-- What a guest did to leave the guest. -/
inductive Kind where
  /-- It waits for an interrupt (`WFI`). -/
  | wait
  /-- It used FP or SIMD while another context's registers were loaded. -/
  | fpAccess
  /-- An AArch32 program reached for a coprocessor register. -/
  | legacyRegister
  /-- `HVC`. -/
  | hypervisorCall
  /-- `SMC`. -/
  | secureMonitorCall
  /-- An AArch64 system register or system instruction. -/
  | systemRegister
  /-- An instruction fetch stage 2 refused. -/
  | instructionAbort
  /-- A data access stage 2 refused; `Odo.Spec.Decode` says which. -/
  | dataAbort
  /-- An asynchronous error from the memory system. -/
  | systemError
  /-- A debug exception in a debugged VM.  It is the debugger's if the debugger
  planted it, and the guest's own kernel's otherwise. -/
  | debug
  /-- Any other class. -/
  | unknown
  deriving DecidableEq, Repr

/-- Who answers an exit. -/
inductive Handler where
  /-- The kernel, which resumes or blocks the guest itself. -/
  | kernel
  /-- The guest's monitor. -/
  | monitor
  deriving DecidableEq, Repr

/-- The kind of an exception class. -/
def Kind.ofClass : Nat → Kind
  | 0x01 => .wait
  | 0x03 | 0x04 | 0x05 | 0x06 | 0x0c => .legacyRegister
  | 0x07 => .fpAccess
  | 0x16 => .hypervisorCall
  | 0x17 => .secureMonitorCall
  | 0x18 => .systemRegister
  | 0x20 => .instructionAbort
  | 0x24 => .dataAbort
  | 0x2f => .systemError
  | 0x30 | 0x32 | 0x34 | 0x38 | 0x3c => .debug
  | _ => .unknown

/-- The classes each named kind stands for; none for `unknown`, which is the
remainder. -/
def Kind.classes : Kind → List Nat
  | .wait => [0x01]
  | .fpAccess => [0x07]
  | .legacyRegister => [0x03, 0x04, 0x05, 0x06, 0x0c]
  | .hypervisorCall => [0x16]
  | .secureMonitorCall => [0x17]
  | .systemRegister => [0x18]
  | .instructionAbort => [0x20]
  | .dataAbort => [0x24]
  | .systemError => [0x2f]
  | .debug => [0x30, 0x32, 0x34, 0x38, 0x3c]
  | .unknown => []

/-- Who answers each kind.  The kernel keeps the waits and the FP switch
(decision D7), and a system error, which may not be the guest's doing. -/
def Kind.handler : Kind → Handler
  | .wait | .fpAccess | .systemError => .kernel
  | _ => .monitor

/-- The kind of the exit a syndrome describes, for a VM that is `debugged` from
outside or not.  A VM that is not debugged cannot raise a debug exit, so one
that arrives all the same is `unknown`. -/
def kindOf (debugged : Bool) (esr : UInt64) : Kind :=
  match Kind.ofClass (field esr 26 6) with
  | .debug => if debugged then .debug else .unknown
  | k => k

/-- Whether answering the exit in the guest's place means stepping over the
instruction.  The guest's program counter still points at a trapped
instruction, a trapped `SMC` among them, but already points past an `HVC`.
The rest are not answered in place: the instruction runs again, or the guest's
own kernel is given the exception. -/
def Kind.stepsOver : Kind → Bool
  | .secureMonitorCall | .systemRegister | .legacyRegister | .dataAbort => true
  | _ => false

/-- The length of the instruction that trapped (`IL`, bit 25): 4 bytes, or 2
for a short AArch32 one. -/
def instructionLength (esr : UInt64) : Nat := if Decode.flag esr 25 then 4 else 2

/-- How far to move the guest's program counter once the exit is answered in
its place. -/
def advance (esr : UInt64) : Nat :=
  if (Kind.ofClass (field esr 26 6)).stepsOver then instructionLength esr else 0

/-- Over all 64 classes, a class has a named kind exactly when it is in that
kind's list. -/
theorem Kind.ofClass_eq_iff : ∀ (c : Fin 64) (k : Kind), k ≠ .unknown →
    (Kind.ofClass c = k ↔ c.val ∈ k.classes) := by
  intro c k
  cases k <;> revert c <;> decide

/-- A class is `unknown` exactly when no kind lists it. -/
theorem Kind.ofClass_unknown_iff (c : Fin 64) :
    Kind.ofClass c = .unknown ↔ ∀ k : Kind, c.val ∉ k.classes := by
  constructor
  · intro h k hk
    by_cases hu : k = .unknown
    · subst hu; cases hk
    · exact hu (((Kind.ofClass_eq_iff c k hu).mpr hk).symm.trans h)
  · intro h
    refine Decidable.byContradiction fun hu => ?_
    exact h _ ((Kind.ofClass_eq_iff c _ hu).mp rfl)

/-- A debug exit is reported only for a debugged VM, and there for exactly the
debug classes. -/
theorem kindOf_eq_debug_iff (debugged : Bool) (esr : UInt64) :
    kindOf debugged esr = .debug ↔
      debugged = true ∧ field esr 26 6 ∈ Kind.classes .debug := by
  have hc := Kind.ofClass_eq_iff ⟨field esr 26 6, Decode.field_lt esr 26 6⟩ .debug (by decide)
  rw [← hc]
  unfold kindOf
  cases debugged <;> split <;> simp_all

/-- Being debugged changes no other exit. -/
theorem kindOf_eq_iff (debugged : Bool) (esr : UInt64) (k : Kind) (hd : k ≠ .debug)
    (hu : k ≠ .unknown) :
    kindOf debugged esr = k ↔ Kind.ofClass (field esr 26 6) = k := by
  unfold kindOf
  cases debugged <;> split <;> simp_all [eq_comm]

/-- The data-abort decoder answers exactly the exits of kind `dataAbort`. -/
theorem decode_isSome_iff (debugged : Bool) (esr : UInt64) :
    (Decode.decode esr).isSome ↔ kindOf debugged esr = .dataAbort := by
  rw [kindOf_eq_iff debugged esr _ (by decide) (by decide)]
  have hc := Kind.ofClass_eq_iff ⟨field esr 26 6, Decode.field_lt esr 26 6⟩ .dataAbort (by decide)
  simp only [Kind.classes, List.mem_singleton] at hc
  rw [hc]
  unfold Decode.decode dataAbortLowerEl
  split <;> simp_all

end Odo.Spec.Exit
