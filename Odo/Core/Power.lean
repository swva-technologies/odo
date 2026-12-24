-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# Power calls: the core

The code that runs.  The power states of a guest's processors, at most 32 of
them, are one word: two bits each from the lowest, 0 off, 1 on, 2 suspended and
3 starting.  `Odo.Refinement.Power` proves that `outcome` and `next` together are
the specification's `step`.
-/

namespace Odo.Core.Power

/-- An argument as the call `x0` passes it: a 32-bit call's is the low half. -/
@[export odo_core_power_argument]
def argument (x0 x : UInt64) : UInt64 :=
  if x0 / 0x40000000 % 2 == 1 then x else x % 0x100000000

/-- 1 if the call is `CPU_ON`, the only one with an entry point. -/
@[export odo_core_power_starts]
def starts (x0 : UInt64) : UInt64 :=
  let id := x0 % 0x100000000
  if id == 0x84000003 || id == 0xc4000003 then 1 else 0

/-- The state of processor `i`. -/
@[inline] def stateOf (states i : UInt64) : UInt64 := states >>> (2 * i) % 4

/-- What the monitor does about a call.  Below `2 ^ 32`, or from `2 ^ 63`, the
word is what `X0` takes.  Otherwise it is one of:

| Word | Meaning |
|---|---|
| `2 ^ 32` | start the processor named, and answer 0 |
| `2 ^ 32 + 1` | hold the caller until an interrupt, then answer 0 |
| `2 ^ 32 + 2` | stop the caller |
| `2 ^ 32 + 3` | stop the guest |
| `2 ^ 32 + 4` | stop the guest and start it again |

`x1` and `x2` are the registers as they arrived.  `in_ram` is 1 if the four bytes
at the entry point lie in the guest's RAM; only `CPU_ON` reads it. -/
@[export odo_core_power_outcome]
def outcome (x0 x1 x2 states count in_ram : UInt64) : UInt64 :=
  let id := x0 % 0x100000000
  let target := argument x0 x1
  let second := argument x0 x2
  if id == 0x84000001 || id == 0xc4000001 then 0x100000001
  else if id == 0x84000002 then 0x100000002
  else if id == 0x84000003 || id == 0xc4000003 then
    if target < count then
      if second % 4 == 0 && in_ram == 1 then
        let state := stateOf states target
        if state == 0 then 0x100000000
        else if state == 3 then 0xfffffffffffffffb
        else 0xfffffffffffffffc
      else 0xfffffffffffffff7
    else 0xfffffffffffffffe
  else if id == 0x84000004 || id == 0xc4000004 then
    if target < count && second == 0 then
      let state := stateOf states target
      if state == 0 then 1 else if state == 3 then 2 else 0
    else 0xfffffffffffffffe
  else if id == 0x84000008 then 0x100000003
  else if id == 0x84000009 then 0x100000004
  else if id == 0x84000000 || id == 0x80000000 then 0x10001
  else if id == 0x84000006 then 2
  else if id == 0x8400000a then
    -- Every function above, and this one, except the convention's second.
    if target == 0x80000000 || target == 0xc4000001 || target == 0xc4000003 ||
      target == 0xc4000004 || (0x84000000 ≤ target && target ≤ 0x8400000a &&
        !(target == 0x84000005 || target == 0x84000007)) then 0
    else 0xffffffffffffffff
  else if id == 0x80000001 then
    if target == 0x80000000 || target == 0x80000001 then 0 else 0xffffffffffffffff
  else 0xffffffffffffffff

/-- The states with processor `i`'s replaced by `state`. -/
@[inline] def set (states count i state : UInt64) : UInt64 :=
  if i < count then states ^^^ ((stateOf states i ^^^ state) <<< (2 * i)) else states

/-- The states after `outcome` answered `answer` to a call of processor `caller`'s
that names `target` (`argument` of its `x1`). -/
@[export odo_core_power_next]
def next (answer states count caller target : UInt64) : UInt64 :=
  if answer == 0x100000000 then set states count target 3
  else if answer == 0x100000001 then set states count caller 2
  else if answer == 0x100000002 then set states count caller 0
  else if answer == 0x100000003 || answer == 0x100000004 then 0
  else states

/-- The states once processor `i`, which was in state `from_`, is on: 3 when it
first runs, 2 when an interrupt ends its wait.  In any other state it keeps it. -/
@[export odo_core_power_resumed]
def resumed (states count i from_ : UInt64) : UInt64 :=
  if i < count && stateOf states i == from_ then set states count i 1 else states

end Odo.Core.Power
