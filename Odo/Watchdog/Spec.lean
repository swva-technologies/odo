-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# A watchdog: specification

A guest that asked for it has to pet its watchdog every so often.  If it does not, the watchdog
first raises an interrupt, and if the guest does not answer that in as much time again, the guest
is taken for hung.  What becomes of it then is for `Odo.Spec.Lifecycle` to say.

It is the generic watchdog of Arm's Base System Architecture (Arm DEN0094, version 0 of the
watchdog), which Linux knows as `arm,sbsa-gwdt`.  Its registers are of 32 bits and in two pages,
one to set it and one only to pet it.  Its time is the guest's count, so it stands still while the
guest is held.

**It does not matter how often somebody looks at it.**  Its state at a count is a function of what
the guest last wrote, so `pass` may be called whenever that is convenient (`pass_pass`).

A watchdog that is off says nothing, and every guest's is off when the guest begins.
-/

namespace Odo.Spec.Watchdog

/-- `WCS`, control and status. -/
def control : Nat := 0x000

/-- `WOR`, how long the guest has each time. -/
def offset : Nat := 0x008

/-- `WCV`, the low half of the count at which that is over. -/
def compareLow : Nat := 0x010

/-- And the high half. -/
def compareHigh : Nat := 0x014

/-- `WRR` in the second page: writing it pets the watchdog. -/
def pet : Nat := 0x1000

/-- `W_IIDR` in the first page, and again in the second. -/
def identification : List Nat := [0xfcc, 0x1fcc]

/-- Version 0 of the watchdog, by Arm. -/
def identity : Nat := 0x43b

/-- What is kept of a watchdog. -/
structure State where
  /-- Whether it is on. -/
  on : Bool
  /-- `WS0`: the time was over once.  This is its interrupt. -/
  warns : Bool
  /-- `WS1`: it was over again. -/
  hung : Bool
  /-- How many ticks the guest has each time. -/
  ticks : Nat
  /-- The last count of that time. -/
  last : Nat
  deriving DecidableEq, Repr

/-- As it is when the guest begins. -/
def State.new : State := ⟨false, false, false, 0, 0⟩

/-- The first time is over, and as much again begins with the next count. -/
def State.warn (s : State) (now : Nat) : State :=
  if s.on ∧ ¬s.warns ∧ s.last < now then { s with warns := true, last := s.last + 1 + s.ticks }
  else s

/-- The second time is over. -/
def State.hang (s : State) (now : Nat) : State :=
  if s.on ∧ s.warns ∧ s.last < now then { s with hung := true } else s

/-- The watchdog when the guest counts `now`. -/
def pass (s : State) (now : Nat) : State := (s.warn now).hang now

/-- The guest has all its time again. -/
def State.petted (s : State) (now : Nat) : State :=
  { s with warns := false, hung := false, last := if s.on then now + s.ticks else s.last }

/-- The guest writes a value to a register, when it counts `now`. -/
def write (s : State) (register value now : Nat) : State :=
  let s := pass s now
  if register = control then { s with on := value % 2 = 1 }.petted now
  else if register = offset then { s with ticks := value % 2 ^ 32 }.petted now
  else if register = pet then s.petted now
  else if register = compareLow then
    { s with last := s.last / 2 ^ 32 * 2 ^ 32 + value % 2 ^ 32 }
  else if register = compareHigh then
    { s with last := value % 2 ^ 32 * 2 ^ 32 + s.last % 2 ^ 32 }
  else s

/-- What the guest reads from a register, when it counts `now`. -/
def read (s : State) (register now : Nat) : Nat :=
  let s := pass s now
  if register = control then s.on.toNat + 2 * s.warns.toNat + 4 * s.hung.toNat
  else if register = offset then s.ticks
  else if register = compareLow then s.last % 2 ^ 32
  else if register = compareHigh then s.last / 2 ^ 32
  else if register ∈ identification then identity
  else 0

/-- For how many ticks it says nothing that it does not say yet, if the guest does nothing: none
if it never will. -/
def quiet (s : State) (now : Nat) : Option Nat :=
  let s := pass s now
  if s.on ∧ ¬s.hung then some (s.last - now) else none

end Odo.Spec.Watchdog
