-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# The generic timer: specification

One of a virtual CPU's two timers, as the Arm Architecture Reference Manual
(DDI 0487, "The Generic Timer") defines it.  The virtual timer and the
emulated physical timer behave alike, so one description serves both.

The guest sees `count = system count - offset`, a 64-bit counter.  The timer's
condition is `count - compare ≥ 0` with both read as unsigned numbers, so it
is a comparison.  The interrupt line is up while the timer is enabled, its
condition holds and it is not masked.

Counter arithmetic wraps, as the hardware's does.  `delay` is therefore a
number of ticks from now, not an absolute count, and `delay_correct` holds
with no assumption that the counter is far from wrapping.
-/

namespace Odo.Spec.Timer

/-- One timer's registers. -/
structure Timer where
  /-- `CTL.ENABLE`. -/
  enable : Bool
  /-- `CTL.IMASK`: the line is held down. -/
  mask : Bool
  /-- `CVAL`, the compare value. -/
  compare : UInt64
  deriving DecidableEq, Repr

/-- Off, as after reset (the architecture leaves the other fields unknown). -/
def Timer.reset : Timer := ⟨false, false, 0⟩

/-- The count the guest reads. -/
def count (system offset : UInt64) : UInt64 := system - offset

/-- The timer's condition at a count. -/
def Timer.met (t : Timer) (count : UInt64) : Bool := decide (t.compare ≤ count)

/-- The interrupt line at a count. -/
def Timer.line (t : Timer) (count : UInt64) : Bool := t.enable && !t.mask && t.met count

/-- Reads `CTL`: `ENABLE` in bit 0, `IMASK` in bit 1, `ISTATUS` in bit 2.  The
architecture leaves `ISTATUS` unknown while the timer is off; it reads 0
here. -/
def Timer.readControl (t : Timer) (count : UInt64) : UInt64 :=
  (if t.enable then 1 else 0) ||| (if t.mask then 2 else 0) |||
    (if t.enable && t.met count then 4 else 0)

/-- Writes `CTL`: bits 0 and 1; `ISTATUS` and the reserved bits are ignored. -/
def Timer.writeControl (t : Timer) (value : UInt64) : Timer :=
  { t with enable := value &&& 1 != 0, mask := value &&& 2 != 0 }

/-- Reads `TVAL`: the low 32 bits of `compare - count`. -/
def Timer.readRemaining (t : Timer) (count : UInt64) : UInt64 :=
  (t.compare - count) &&& 0xffffffff

/-- Writes `TVAL`: the compare value becomes the count plus the low 32 bits
written, read as a signed number. -/
def Timer.writeRemaining (t : Timer) (count value : UInt64) : Timer :=
  { t with compare := count + value.toUInt32.toInt32.toInt64.toUInt64 }

/-- How many ticks from `count` until the line is up: `none` while the timer is
off or masked, when it never is. -/
def Timer.delay (t : Timer) (count : UInt64) : Option Nat :=
  if t.enable && !t.mask then some (t.compare.toNat - count.toNat) else none

end Odo.Spec.Timer
