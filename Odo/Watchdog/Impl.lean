-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# A watchdog: the core

The code that runs.  `Odo.Refinement.Watchdog` proves that it does as `Odo.Spec.Watchdog` says.

A watchdog is three words: its status, whose bits are those of `WCS` (1 if it is on, 2 if the time
was over once, 4 if again), how many ticks the guest has each time, and the last count of that
time.
-/

namespace Odo.Core.Watchdog

/-- Whether the first time is over: 0 if not. -/
@[inline] def warns (status last now : UInt64) : Bool := status &&& 3 == 1 && last < now

/-- Its last count when the guest counts `now`. -/
@[export odo_core_watchdog_pass_last]
def passLast (status ticks last now : UInt64) : UInt64 :=
  if warns status last now then last + 1 + ticks else last

/-- Its status then. -/
@[export odo_core_watchdog_pass_status]
def passStatus (status ticks last now : UInt64) : UInt64 :=
  let warned := if warns status last now then status ||| 2 else status
  if warned &&& 3 == 3 && passLast status ticks last now < now then warned ||| 4 else warned

/-- Its status after the guest wrote a value to a register.  This and the next two take what `pass`
made of it. -/
@[export odo_core_watchdog_write_status]
def writeStatus (register value status : UInt64) : UInt64 :=
  if register == 0 then value &&& 1
  else if register == 8 || register == 0x1000 then status &&& 1 else status

/-- How many ticks the guest has each time after that. -/
@[export odo_core_watchdog_write_ticks]
def writeTicks (register value ticks : UInt64) : UInt64 :=
  if register == 8 then value &&& 0xffffffff else ticks

/-- Its last count after that. -/
@[export odo_core_watchdog_write_last]
def writeLast (register value status ticks last now : UInt64) : UInt64 :=
  if register == 0 || register == 8 || register == 0x1000 then
    if writeStatus register value status &&& 1 == 1 then now + writeTicks register value ticks
    else last
  else if register == 0x10 then (last >>> 32) <<< 32 ||| value &&& 0xffffffff
  else if register == 0x14 then value <<< 32 ||| last &&& 0xffffffff
  else last

/-- What the guest reads from a register. -/
@[export odo_core_watchdog_read]
def read (register status ticks last : UInt64) : UInt64 :=
  if register == 0 then status
  else if register == 8 then ticks
  else if register == 0x10 then last &&& 0xffffffff
  else if register == 0x14 then last >>> 32
  else if register == 0xfcc || register == 0x1fcc then 0x43b
  else 0

/-- For how many ticks it says nothing new, after `pass`: the largest word if it never will. -/
@[export odo_core_watchdog_quiet]
def quiet (status last now : UInt64) : UInt64 :=
  if status &&& 5 == 1 then last - now else 0xffffffffffffffff

end Odo.Core.Watchdog
