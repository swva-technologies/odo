-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# The life of a guest: the core

The code that runs.  `Odo.Refinement.Lifecycle` proves that these functions together are the
specification's `step`.  Its allowance is `Odo.Core.Allowance`'s to keep.

| Number | Phase | Event | Action |
|---|---|---|---|
| 0 | running | begun | none |
| 1 | paused | pause | hold |
| 2 | waiting | resume | go |
| 3 | starting | start | halt |
| 4 | stopped | stop | start |
| 5 | | due | |
| 6 to 9 | | ended: shutdown, reset, hung, broken | |
-/

namespace Odo.Core.Lifecycle

/-- 1 if this start takes a unit of the guest's allowance.  `restarted` is 1 if its manifest wants
it started again when it ends by itself. -/
@[export odo_core_lifecycle_asks]
def asks (phase event restarted : UInt64) : UInt64 :=
  if (phase == 2 && event == 5) ||
    (phase == 0 && restarted == 1 && 7 ≤ event && event ≤ 9) then 1 else 0

/-- The next phase, and 8 times the action.  `granted` is 0 if the guest's allowance had no unit
for a start that `asks` for one. -/
@[export odo_core_lifecycle_next]
def next (phase event restarted granted : UInt64) : UInt64 :=
  if asks phase event restarted == 1 then if granted == 0 then 2 + 8 * 3 else 3 + 8 * 4
  else if event == 0 then if phase == 3 then 0 + 8 * 2 else phase
  else if event == 1 then if phase == 0 then 1 + 8 * 1 else phase
  else if event == 2 then if phase == 1 then 0 + 8 * 2 else phase
  else if event == 3 then if phase == 3 then phase else 3 + 8 * 4
  else if event == 4 then if phase == 4 then phase else 4 + 8 * 3
  else if 6 ≤ event && event ≤ 9 && phase == 0 then 4 + 8 * 3
  else phase

/-- The system's count when the guest's was 0, after `next` answered `answer` in this phase. -/
@[export odo_core_lifecycle_origin]
def origin (phase answer from_ since now : UInt64) : UInt64 :=
  if answer == 0 + 8 * 2 then if phase == 1 then from_ + (now - since) else now else from_

/-- When it was paused last, after that. -/
@[export odo_core_lifecycle_since]
def since (answer before now : UInt64) : UInt64 := if answer == 1 + 8 * 1 then now else before

/-- How often it was started, after that. -/
@[export odo_core_lifecycle_starts]
def starts (answer before : UInt64) : UInt64 := if answer == 3 + 8 * 4 then before + 1 else before

end Odo.Core.Lifecycle
