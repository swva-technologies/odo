-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Prelude

/-!
# A development console: specification

A guest's early messages go to a UART of the type `arm,pl011` (Arm DDI 0183), which
Linux and lean-boot can both print to before they have any other device.  This one only
transmits.  It takes every byte at once, so it always says that it has room, and it
never has a byte to read or an interrupt to raise.  It therefore keeps no state.

A guest that writes any other register changes nothing, and reads zero where there is
nothing to say.
-/

namespace Odo.Spec.Console

/-- `UARTDR`, the data register. -/
def data : Nat := 0x000

/-- `UARTFR`, the flag register. -/
def flags : Nat := 0x018

/-- The first of the eight identification registers, one byte each and four bytes
apart. -/
def identification : Nat := 0xfe0

/-- What the flags always say: the transmitter is empty (`TXFE`, bit 7) and so is the
receiver (`RXFE`, bit 4). -/
def idle : Nat := 2 ^ 7 + 2 ^ 4

/-- `UARTPeriphID0` to `3`, a PL011 of revision 1 by Arm, and `UARTPCellID0` to
`3`. -/
def identity : List Nat := [0x11, 0x10, 0x14, 0x00, 0x0d, 0xf0, 0x05, 0xb1]

/-- What a guest reads at an offset. -/
def read (offset : Nat) : Nat :=
  if offset = flags then idle
  else if identification ≤ offset ∧ offset % 4 = 0 then
    identity.getD ((offset - identification) / 4) 0
  else 0

/-- The byte a guest sends by writing `value` at an offset, if it sends one. -/
def write (offset value : Nat) : Option Nat :=
  if offset = data then some (value % 256) else none

/-- The console never says that it is full (`TXFF`, bit 5) or busy (`BUSY`, bit 3), so
a guest that waits for room never waits. -/
theorem never_waits : idle.testBit 5 = false ∧ idle.testBit 3 = false := by decide

end Odo.Spec.Console
