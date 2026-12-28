-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# A real-time clock: the core

The code that runs.  `Odo.Refinement.Clock` proves that it answers as `Odo.Spec.Clock`
does.
-/

namespace Odo.Core.Clock

/-- What a guest reads at an offset, when it is `now` for the host.  The eight identification
registers are bytes of one word, the first lowest. -/
@[export odo_core_clock_read]
def read (offset now ahead : UInt64) : UInt64 :=
  if offset == 0 then (now + ahead) &&& 0xffffffff
  else if offset == 0xc then 1
  else if 0xfe0 ≤ offset && offset < 0x1000 && offset &&& 3 == 0 then
    (0xb105f00d00041031 >>> ((offset - 0xfe0) * 2)) &&& 0xff
  else 0

/-- How far a guest is ahead of the host once it wrote `value` at an offset. -/
@[export odo_core_clock_write]
def write (offset value now ahead : UInt64) : UInt64 :=
  if offset == 8 then (value - now) &&& 0xffffffff else ahead

end Odo.Core.Clock
