-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# Exceptions the monitor hands to a guest: the core

The code that runs.  Three functions give the values an exception to the guest's
EL1 leaves in its program counter, its status and `ESR_EL1`.
`Odo.Refinement.Exception` proves that they are the specification's.
-/

namespace Odo.Core.Exception

/-- The program counter: the entry of the vector table at `table` for an
exception taken with this status. -/
@[export odo_core_exception_vector]
def vector (status table : UInt64) : UInt64 :=
  let mode := status % 32
  let offset : UInt64 :=
    if 16 ≤ mode then 0x600 else if mode == 5 then 0x200 else if mode == 4 then 0 else 0x400
  table / 0x800 * 0x800 + offset

/-- The status, given the old one and `SCTLR_EL1`. -/
@[export odo_core_exception_status]
def status (old control : UInt64) : UInt64 :=
  (old &&& 0xf1400000) ||| (if control &&& 0x800000 == 0 then 0x400000 else 0) |||
    (if control &&& 0x100000000000 == 0 then 0 else 0x1000) ||| 0x3c5

/-- `ESR_EL1`, with bit 32 set if `FAR_EL1` takes the address the exit reported.
`reason` is 0 for undefined, 1 for a refused abort and 2 for the guest's own debug
exception; `esr` is the exit's syndrome. -/
@[export odo_core_exception_syndrome]
def syndrome (reason esr status : UInt64) : UInt64 :=
  let mode := status % 32
  let same : UInt64 := if mode == 4 || mode == 5 then 0x4000000 else 0
  let exited := esr / 0x4000000 % 0x40
  if reason == 0 then 0x2000000
  else if reason == 1 then
    if exited == 0x20 then 0x182000010 + same
    else 0x192000010 + same + esr / 0x40 % 2 * 0x40 + esr / 0x100 % 2 * 0x100
  else
    esr % 0x100000000 + (if exited == 0x30 || exited == 0x32 || exited == 0x34 then same else 0) +
      if exited == 0x34 then 0x100000000 else 0

end Odo.Core.Exception
