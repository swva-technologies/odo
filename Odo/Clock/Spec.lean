-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# A real-time clock: specification

A guest learns what time it is from a clock of the type `arm,pl031` (Arm DDI 0224), which
lean-boot and Linux both know.  It counts the seconds since the beginning of 1970, and gives
their low 32 bits.

A guest may set its clock.  That changes how far the guest is ahead of the host, which is all
that the clock keeps, and nobody else's clock.

It has no alarm: it raises no interrupt, and its device tree node names none.  A guest that
writes any other register changes nothing, and reads zero where there is nothing to say.
-/

namespace Odo.Spec.Clock

/-- `RTCDR`, the time. -/
def time : Nat := 0x000

/-- `RTCLR`, which sets it. -/
def load : Nat := 0x008

/-- `RTCCR`, which says that the clock runs. -/
def control : Nat := 0x00c

/-- The first of the eight identification registers, one byte each and four bytes
apart. -/
def identification : Nat := 0xfe0

/-- `RTCPeriphID0` to `3`, a PL031 by Arm, and `RTCPCellID0` to `3`. -/
def identity : List Nat := [0x31, 0x10, 0x04, 0x00, 0x0d, 0xf0, 0x05, 0xb1]

/-- The time of a guest that is so many seconds ahead of the host. -/
def guestTime (now ahead : Nat) : Nat := (now + ahead) % 2 ^ 32

/-- What a guest reads at an offset, when it is `now` for the host. -/
def read (offset now ahead : Nat) : Nat :=
  if offset = time then guestTime now ahead
  else if offset = control then 1
  else if identification ≤ offset ∧ offset % 4 = 0 then
    identity.getD ((offset - identification) / 4) 0
  else 0

/-- How far a guest is ahead of the host once it wrote `value` at an offset, below 2^32. -/
def write (offset value now ahead : Nat) : Nat :=
  if offset = load then (value % 2 ^ 32 + 2 ^ 32 - now % 2 ^ 32) % 2 ^ 32 else ahead

end Odo.Spec.Clock
