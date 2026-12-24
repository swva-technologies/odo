-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.Decode
import Odo.Spec.Lanes

/-!
# Exceptions the monitor hands to a guest: specification

When the monitor cannot answer an exit, the guest's own kernel must see an
exception as if the processor had raised it.  This module says what the
processor does when it takes a synchronous exception to an AArch64 EL1 (Arm DDI
0487, `AArch64.TakeException`): the kernel's program counter and status, the
syndrome, and which registers keep a record.  `ELR_EL1` becomes the interrupted
program counter and `SPSR_EL1` the interrupted status, both unchanged.

The status register's bits, in a guest of the features
`Odo.Spec.SystemRegister` shows:

| Bits | Field | After the exception |
|---|---|---|
| 31:28 | `N`, `Z`, `C`, `V` | kept |
| 24 | `DIT` | kept |
| 22 | `PAN` | kept, or set if `SCTLR_EL1.SPAN` (bit 23) is 0 |
| 12 | `SSBS` | `SCTLR_EL1.DSSBS` (bit 44) |
| 9:6 | `D`, `A`, `I`, `F` | set: everything is masked |
| 4:0 | `M` | `0b00101`: EL1 with its own stack pointer |
| the rest | `UAO`, `SS`, `IL`, `BTYPE` and unused | 0 |

Choices:

* An access or a fetch the monitor refuses is a synchronous external abort,
  which is what a real board's bus answers for an address nothing claims.  An
  abort on the guest's own table walk is reported as one on the access, because
  the stage-2 fault does not say which level of the walk it was.
* The syndrome does not describe the access (`ISV` is 0), as for every abort
  taken to EL1.
-/

namespace Odo.Spec.Exception

open Odo.Spec.Decode (field flag)

/-- What the guest was running, from its status register. -/
inductive Origin where
  /-- Its kernel, on the stack pointer it shares with EL0. -/
  | kernelSharedStack
  /-- Its kernel, on its own stack pointer. -/
  | kernel
  /-- An AArch64 program. -/
  | program
  /-- An AArch32 program. -/
  | legacyProgram
  deriving DecidableEq, Repr

/-- The origin a status register's mode, bits 4:0, stands for. -/
def Origin.ofMode (mode : Nat) : Origin :=
  if 16 ≤ mode then .legacyProgram
  else if mode = 5 then .kernel
  else if mode = 4 then .kernelSharedStack
  else .program

/-- The origin of an exception taken with this status. -/
def Origin.ofStatus (status : UInt64) : Origin := .ofMode (field status 0 5)

/-- Where its synchronous exceptions enter the vector table. -/
def Origin.offset : Origin → Nat
  | .kernelSharedStack => 0
  | .kernel => 0x200
  | .program => 0x400
  | .legacyProgram => 0x600

/-- 1 if the exception is taken from EL1 itself.  A class that says which level
an exception came from is one more when it came from the same one. -/
def Origin.sameLevel : Origin → Nat
  | .kernelSharedStack | .kernel => 1
  | .program | .legacyProgram => 0

/-- The guest's program counter after the exception.  The table is aligned to
2 KiB: the low 11 bits of `VBAR_EL1` are not part of its address. -/
def vector (status table : UInt64) : Nat :=
  table.toNat / 2 ^ 11 * 2 ^ 11 + (Origin.ofStatus status).offset

/-- Bit `i` of the status after the exception, given that bit before it,
`SCTLR_EL1.SPAN` and `SCTLR_EL1.DSSBS`. -/
def statusBit (i : Nat) (old span dssbs : Bool) : Bool :=
  if i = 22 then old || !span
  else if i = 12 then dssbs
  else if i = 24 ∨ (28 ≤ i ∧ i < 32) then old
  else decide ((6 ≤ i ∧ i < 10) ∨ i = 0 ∨ i = 2)

/-- The guest's status after the exception. -/
def status (old control : UInt64) : Nat :=
  Lanes.pack 1 32 fun i => (statusBit i (flag old i) (flag control 23) (flag control 44)).toNat

/-- Why the guest is given an exception. -/
inductive Reason where
  /-- What it executed is undefined to it. -/
  | undefined
  /-- The instruction or data abort that exited is refused. -/
  | abort
  /-- The debug exception that exited is the guest's own (decision D22). -/
  | debug
  deriving DecidableEq, Repr

/-- A syndrome register's three fields. -/
structure Syndrome where
  /-- The exception class, bits 31:26. -/
  exceptionClass : Nat
  /-- Whether the instruction was four bytes long, bit 25; also set wherever the
  architecture gives the bit no meaning. -/
  long : Bool
  /-- The class's own detail, bits 24:0. -/
  detail : Nat
  deriving DecidableEq, Repr

/-- The register's value. -/
def Syndrome.value (s : Syndrome) : Nat :=
  s.exceptionClass * 2 ^ 26 + s.long.toNat * 2 ^ 25 + s.detail

/-- The status code of a synchronous external abort. -/
def externalAbort : Nat := 0x10

/-- Whether a debug exception's class says which level it came from: breakpoint,
step and watchpoint do, `BKPT` and `BRK` do not. -/
def saysLevel (exceptionClass : Nat) : Bool :=
  exceptionClass == 0x30 || exceptionClass == 0x32 || exceptionClass == 0x34

/-- What `ESR_EL1` holds, given the syndrome the exit had. -/
def syndrome (reason : Reason) (esr : UInt64) (origin : Origin) : Syndrome :=
  let exited := field esr 26 6
  match reason with
  | .undefined => ⟨0, true, 0⟩
  | .abort =>
    if exited = 0x20 then ⟨0x20 + origin.sameLevel, true, externalAbort⟩
    else
      -- `WnR` and `CM` still say what the access was.
      ⟨0x24 + origin.sameLevel, true,
        externalAbort + field esr 6 1 * 2 ^ 6 + field esr 8 1 * 2 ^ 8⟩
  | .debug =>
    ⟨exited + if saysLevel exited then origin.sameLevel else 0, flag esr 25, field esr 0 25⟩

/-- Whether `FAR_EL1` takes the address the exit reported.  It keeps its value
otherwise, so that nothing the guest did not cause appears in it. -/
def reportsAddress (reason : Reason) (esr : UInt64) : Bool :=
  match reason with
  | .undefined => false
  | .abort => true
  | .debug => field esr 26 6 == 0x34

/-- The handler runs at EL1 on its own stack pointer with every interrupt and
debug exception masked, whatever the guest was doing: bits 9:0 are `0x3c5`. -/
theorem status_masked (old control : UInt64) {i : Nat} (hi : i < 10) :
    Lanes.lane 1 (status old control) i = Lanes.lane 1 0x3c5 i := by
  rw [status, Lanes.lane_pack 1 32 i _ (by omega)]
  have table : ∀ (i : Fin 10) (a b c : Bool),
      (statusBit i a b c).toNat % 2 ^ 1 = Lanes.lane 1 0x3c5 i := by decide
  exact table ⟨i, hi⟩ _ _ _

/-- An exception enters the guest's own vector table. -/
theorem vector_in_table (st table : UInt64) :
    table.toNat / 2 ^ 11 * 2 ^ 11 ≤ vector st table ∧
      vector st table < table.toNat / 2 ^ 11 * 2 ^ 11 + 2 ^ 11 := by
  unfold vector
  cases Origin.ofStatus st <;> simp only [Origin.offset] <;> omega

end Odo.Spec.Exception
