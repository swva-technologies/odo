-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# Guest exits: the core

The code that runs.  It takes the syndrome register and answers in one machine
word, so its compiled form calls nothing, not even Lean's runtime: it has
nowhere to allocate from.  `exit` says what the guest did, and `decode` what a
data abort was.  `Odo.Refinement.Exit.exit_eq_spec` and
`Odo.Refinement.Decode.decode_eq_spec` prove that the answers are the
specification's.

`exit` answers with:

| Bits | Content |
|---|---|
| 3:0 | the kind: 0 wait, 1 FP access, 2 system error, 3 debug, 4 instruction abort, 5 `HVC`,
  6 unknown, 8 `SMC`, 9 system register, 10 legacy register, 11 data abort |
| 4 | the monitor answers it, not the kernel |
| 10:8 | how many bytes to move the program counter once it is answered |

The kinds are numbered so that the kernel answers those below 3, and those with
bit 3 set step over their instruction.

`decode`'s answer is 0 for anything but a data abort from a lower exception level.
Otherwise bit 25 is set and the rest is:

| Bits | Content |
|---|---|
| 24:14 | the syndrome's `ISV`, `SAS`, `SSE`, `SRT`, `SF`, `AR`; all 0 when `ISV` is 0 |
| 8:6 | the syndrome's `CM`, `S1PTW`, `WnR` |
| 5:2 | the fault's class: 0 address size, 1 translation, 2 access flag, 3 permission,
  4 external abort, 5 external abort on a walk, 6 alignment, 7 other |
| 1:0 | the table level, 0 for a class that has none |

`rust/odo-core-decode` reads the word; the replay of the specification's
vectors checks that it reads these positions.

`loaded` gives what a load that a device answered leaves in the guest's register.
-/

namespace Odo.Core.Decode

/-- `DFSC` to the answer's bits 5:0. -/
@[inline] def status (dfsc : UInt64) : UInt64 :=
  if dfsc < 0x11 then dfsc
  else if dfsc &&& 0x3c == 0x14 then dfsc
  else if dfsc == 0x21 then 0x18
  else 0x1c

/-- Decodes a syndrome register into the answer word described above. -/
@[export odo_core_decode]
def decode (esr : UInt64) : UInt64 :=
  if (esr >>> 26) &&& 0x3f == 0x24 then
    let kept := if esr &&& 0x1000000 == 0 then 0x1c0 else 0x1ffc1c0
    0x2000000 ||| (esr &&& kept) ||| status (esr &&& 0x3f)
  else 0

/-- An exception class's kind, from a table of four bits for each class. -/
@[inline] def kind (c : UInt64) : UInt64 :=
  let row : UInt64 :=
    if c < 0x10 then 0x666a66661aaaa606
    else if c < 0x20 then 0x6666666985666666
    else if c < 0x30 then 0x26666666666b6664
    else 0x6663666366636363
  (row >>> ((c &&& 0xf) <<< 2)) &&& 0xf

/-- The answer for an exception class, in a VM that is `debugged` or not and
for an instruction of four bytes if it is `long`. -/
@[inline] def answer (c : UInt64) (debugged long : Bool) : UInt64 :=
  let k := kind c
  let k := if k == 3 && !debugged then 6 else k
  k ||| (if k < 3 then 0 else 0x10) |||
    (if k &&& 8 == 0 then 0 else if long then 0x400 else 0x200)

/-- Says what an exit was, in the word described above.  `debugged` is not 0 if
the VM is debugged from outside. -/
@[export odo_core_exit]
def exit (esr debugged : UInt64) : UInt64 :=
  answer ((esr >>> 26) &&& 0x3f) (debugged != 0) (esr &&& 0x2000000 != 0)

/-- The low `8 <<< size` bits. -/
@[inline] def moved (size : UInt64) : UInt64 :=
  if size == 0 then 0xff else if size == 1 then 0xffff
  else if size == 2 then 0xffffffff else 0xffffffffffffffff

/-- What a load leaves in its register when the device answers `value`.  The access
moves `8 <<< size` bits, is sign-extended if `signed` is not 0, and uses the register
at 64 bits if `wide` is not 0. -/
@[export odo_core_loaded]
def loaded (size signed wide value : UInt64) : UInt64 :=
  let moved := moved size
  let sign := moved ^^^ (moved >>> 1)
  let filled :=
    if signed != 0 && value &&& sign != 0 then (value &&& moved) ||| ~~~moved else value &&& moved
  if wide != 0 then filled else filled &&& 0xffffffff

end Odo.Core.Decode
