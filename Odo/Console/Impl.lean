-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# A development console: the core

The code that runs.  `Odo.Refinement.Console` proves that it answers as
`Odo.Spec.Console` does.
-/

namespace Odo.Core.Console

/-- What a guest reads at an offset.  The eight identification registers are bytes of one
word, the first lowest. -/
@[export odo_core_console_read]
def read (offset : UInt64) : UInt64 :=
  if offset == 0x18 then 0x90
  else if 0xfe0 ≤ offset && offset < 0x1000 && offset &&& 3 == 0 then
    (0xb105f00d00141011 >>> ((offset - 0xfe0) * 2)) &&& 0xff
  else 0

/-- What a guest's write at an offset sends: 256 and the byte, or 0 for nothing. -/
@[export odo_core_console_write]
def write (offset value : UInt64) : UInt64 :=
  if offset == 0 then 0x100 ||| (value &&& 0xff) else 0

end Odo.Core.Console
