-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# Data-abort syndrome: the core

The code that runs.  It takes the syndrome register and answers in one machine
word, so its compiled form calls nothing, not even Lean's runtime: it has
nowhere to allocate from.  `Odo.Refinement.Decode.decode_eq_spec` proves that
the answer, read by `unpack` there, is the specification's.

The answer is 0 for anything but a data abort from a lower exception level.
Otherwise bit 25 is set and the rest is:

| Bits | Content |
|---|---|
| 24:14 | the syndrome's `ISV`, `SAS`, `SSE`, `SRT`, `SF`, `AR`; all 0 when `ISV` is 0 |
| 8:6 | the syndrome's `CM`, `S1PTW`, `WnR` |
| 5:2 | the fault's class: 0 address size, 1 translation, 2 access flag, 3 permission, 4 external abort, 5 external abort on a walk, 6 alignment, 7 other |
| 1:0 | the table level, 0 for a class that has none |

`rust/odo-core-decode` reads the word; the replay of the specification's
vectors checks that it reads these positions.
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

end Odo.Core.Decode
