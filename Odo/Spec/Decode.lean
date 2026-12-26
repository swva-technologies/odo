-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# Data-abort syndrome: specification

What the exception syndrome register says about a guest's data abort, as the
Arm Architecture Reference Manual (DDI 0487, `ESR_EL2`, "ISS encoding for an
exception from a Data Abort") defines it.  Each field is stated as a bit range
of the register, so this file can be read against the manual line by line.

| Bits | Field | Meaning here |
|---|---|---|
| 31:26 | `EC` | exception class; `0x24` is a data abort from a lower level |
| 24 | `ISV` | bits 23:14 describe the access |
| 23:22 | `SAS` | access size |
| 21 | `SSE` | the loaded value is sign-extended |
| 20:16 | `SRT` | the register transferred; 31 is the zero register |
| 15 | `SF` | the register is 64 bits wide |
| 14 | `AR` | acquire or release semantics |
| 8 | `CM` | the fault came from cache maintenance or address translation |
| 7 | `S1PTW` | the fault came from the guest's own table walk |
| 6 | `WnR` | write, not read |
| 5:0 | `DFSC` | why the access faulted |

Bits 63:32 and the fields not listed (`IL`, `VNCR`, `SET`, `FnV`, `EA`) do not
affect the answer; `Odo.Refinement.Decode.decode_ignores` proves it of the
code that runs.
-/

namespace Odo.Spec.Decode

/-- The `width`-bit field of `w` whose lowest bit is `lo`. -/
def field (w : UInt64) (lo width : Nat) : Nat := w.toNat / 2 ^ lo % 2 ^ width

/-- Whether bit `i` of `w` is set. -/
def flag (w : UInt64) (i : Nat) : Bool := field w i 1 == 1

/-- The exception class of a data abort taken from a lower exception level. -/
def dataAbortLowerEl : Nat := 0x24

/-- How many bytes an access moves. -/
inductive Width where
  /-- One byte. -/
  | byte
  /-- Two bytes. -/
  | half
  /-- Four bytes. -/
  | word
  /-- Eight bytes. -/
  | double
  deriving DecidableEq, Repr

/-- `SAS`, two bits: the size is `2 ^ SAS` bytes. -/
def Width.ofSas : Nat → Width
  | 0 => .byte
  | 1 => .half
  | 2 => .word
  | _ => .double

/-- The width in bytes. -/
def Width.bytes : Width → Nat
  | .byte => 1
  | .half => 2
  | .word => 4
  | .double => 8

/-- Why the access faulted (`DFSC`).  `level` is the table level, 0 to 3. -/
inductive Status where
  /-- An address was out of range for its translation table. -/
  | addressSize (level : Nat)
  /-- No translation exists. -/
  | translation (level : Nat)
  /-- The access flag was clear. -/
  | accessFlag (level : Nat)
  /-- The translation forbids the access. -/
  | permission (level : Nat)
  /-- A synchronous external abort on the access itself. -/
  | externalAbort
  /-- A synchronous external abort on a table walk. -/
  | externalAbortOnWalk (level : Nat)
  /-- An alignment fault. -/
  | alignment
  /-- Any other code: the monitor has no way to continue the access. -/
  | other
  deriving DecidableEq, Repr

/-- `DFSC`, six bits. -/
def Status.ofDfsc (code : Nat) : Status :=
  if code < 0x04 then .addressSize code
  else if code < 0x08 then .translation (code - 0x04)
  else if code < 0x0c then .accessFlag (code - 0x08)
  else if code < 0x10 then .permission (code - 0x0c)
  else if code = 0x10 then .externalAbort
  else if 0x14 ≤ code ∧ code < 0x18 then .externalAbortOnWalk (code - 0x14)
  else if code = 0x21 then .alignment
  else .other

/-- The access the instruction made, present when the syndrome describes it. -/
structure Access where
  /-- How many bytes it moves. -/
  width : Width
  /-- Whether a loaded value is sign-extended. -/
  signExtend : Bool
  /-- The general-purpose register transferred, 0 to 31; 31 is the zero
  register. -/
  register : Nat
  /-- Whether that register is used at 64 bits, not 32. -/
  wide : Bool
  /-- Whether the access has acquire or release semantics. -/
  ordered : Bool
  deriving DecidableEq, Repr

/-- A data abort a guest took to the kernel. -/
structure DataAbort where
  /-- The access, or `none` when the syndrome does not describe it. -/
  access : Option Access
  /-- Whether it wrote (what `cacheMaintenance` covers counts as a write). -/
  write : Bool
  /-- Whether the guest's own table walk faulted, not its access. -/
  onGuestWalk : Bool
  /-- Whether a cache maintenance or address translation instruction faulted
  (zeroing by `DC ZVA` is an ordinary write, not this). -/
  cacheMaintenance : Bool
  /-- Why it faulted. -/
  status : Status
  deriving DecidableEq, Repr

/-- The access described by bits 24:14, if bit 24 says they describe one. -/
def access? (esr : UInt64) : Option Access :=
  if flag esr 24 then
    some {
      width := .ofSas (field esr 22 2)
      signExtend := flag esr 21
      register := field esr 16 5
      wide := flag esr 15
      ordered := flag esr 14
    }
  else none

/-- Decodes a syndrome: `none` unless it is a data abort from a lower
exception level. -/
def decode (esr : UInt64) : Option DataAbort :=
  if field esr 26 6 = dataAbortLowerEl then
    some {
      access := access? esr
      write := flag esr 6
      onGuestWalk := flag esr 7
      cacheMaintenance := flag esr 8
      status := .ofDfsc (field esr 0 6)
    }
  else none

/-- What a load leaves in its register when the device answers `value`: as many
low bits as the access moves, extended by their sign or by zeros to the 32 or 64
bits the register is used at.  A 32-bit register's upper half reads as zero. -/
def Access.loaded (a : Access) (value : UInt64) : UInt64 :=
  let moved := value.toBitVec.setWidth (8 * a.width.bytes)
  let used := if a.wide then 64 else 32
  let filled : BitVec used :=
    if a.signExtend then moved.signExtend used else moved.setWidth used
  ⟨filled.setWidth 64⟩

/-- A field is below its width's limit. -/
theorem field_lt (w : UInt64) (lo width : Nat) : field w lo width < 2 ^ width :=
  Nat.mod_lt _ (Nat.two_pow_pos width)

/-- A decoded register number names one of the 32 registers. -/
theorem decode_register_lt {esr : UInt64} {d : DataAbort} {a : Access}
    (h : decode esr = some d) (ha : d.access = some a) : a.register < 32 := by
  unfold decode at h
  split at h
  · cases h
    simp only [access?] at ha
    split at ha
    · cases ha; exact field_lt esr 16 5
    · cases ha
  · cases h

end Odo.Spec.Decode
