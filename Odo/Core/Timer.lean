-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# The generic timer: the core

The code that runs.  A timer is two words, its control register's `ENABLE` in bit 0
and `IMASK` in bit 1, and its compare value.  `Odo.Refinement.Timer` proves that
these functions answer as `Odo.Spec.Timer` does.
-/

namespace Odo.Core.Timer

/-- The count the guest reads. -/
@[export odo_core_timer_count]
def count (system offset : UInt64) : UInt64 := system - offset

/-- What the guest reads at a count from the timer's count (`register` 0), its
remaining ticks (1), its control register (2) or its compare value (3). -/
@[export odo_core_timer_read]
def read (register control compare count : UInt64) : UInt64 :=
  if register == 0 then count
  else if register == 1 then (compare - count) &&& 0xffffffff
  else if register == 2 then
    if control &&& 1 != 0 && compare ≤ count then control ||| 4 else control
  else compare

/-- The control word after the guest writes `value` to its register. -/
@[export odo_core_timer_control]
def control (value : UInt64) : UInt64 := value &&& 3

/-- The compare value after the guest writes `value` to the remaining ticks. -/
@[export odo_core_timer_remaining]
def remaining (count value : UInt64) : UInt64 :=
  count + value.toUInt32.toInt32.toInt64.toUInt64

/-- Whether the interrupt line is up at a count, 1 or 0. -/
@[export odo_core_timer_line]
def line (control compare count : UInt64) : UInt64 :=
  if control == 1 && compare ≤ count then 1 else 0

/-- Whether the interrupt line will ever be up if nothing is written, 1 or 0. -/
@[export odo_core_timer_armed]
def armed (control : UInt64) : UInt64 := if control == 1 then 1 else 0

/-- How many ticks from a count until the line is up, if the timer is armed. -/
@[export odo_core_timer_delay]
def delay (compare count : UInt64) : UInt64 := if compare ≤ count then 0 else compare - count

end Odo.Core.Timer
