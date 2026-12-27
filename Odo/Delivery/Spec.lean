-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Distributor.Spec

/-!
# Interrupt delivery: specification

Which interrupt a virtual processor should be offered next, and which of those
it has been offered must be taken back.

An offer lives in a list register of the processor's virtual interface, or in
the kernel's overflow set behind them, until the guest deactivates it.  `Held`
describes either.  The hardware compares an offer with the guest's priority
mask and running priority, so neither appears here.

The list also has the shared interrupts that other processors hold.  One that the
guest sends to another processor therefore moves only when the first has given it
back, and no two processors ever take it at once.

An interrupt already held is not offered again.  One that becomes pending once
more while it is active waits for the deactivation, which is when the
architecture would signal it.
-/

namespace Odo.Spec.Delivery

open Odo.Spec.Distributor

/-- How far the guest has got with an offer. -/
inductive Progress where
  /-- Not acknowledged. -/
  | pending
  /-- Acknowledged and not deactivated. -/
  | active
  deriving DecidableEq, Repr

/-- One offer the processor holds. -/
structure Held where
  /-- The interrupt. -/
  number : Nat
  /-- For an SGI, the processor that sent it; 0 for the rest. -/
  source : Nat
  /-- The priority it was offered at. -/
  priority : Nat
  /-- How far the guest has got with it. -/
  progress : Progress
  deriving DecidableEq, Repr

/-- The lowest processor in a mask.  A shared interrupt aimed at several goes
to this one alone. -/
def lowest (processors mask : Nat) : Option Nat := (List.range processors).find? mask.testBit

/-- Whether interrupt `n` goes to processor `cpu`. -/
def goesTo (s : Distributor) (cpu n : Nat) : Bool :=
  if n < 32 then true
  else if s.processors = 1 then cpu == 0
  else lowest s.processors (s.get cpu n).targets == some cpu

/-- Whether the distributor forwards interrupt `n` to processor `cpu`. -/
def forwards (s : Distributor) (cpu n : Nat) : Bool :=
  let i := s.get cpu n
  s.enabled && i.enabled && i.pending n && !i.active && goesTo s cpu n

/-- Whether interrupt `n` may be offered: it is forwarded and not held. -/
def eligible (s : Distributor) (cpu : Nat) (held : List Held) (n : Nat) : Bool :=
  forwards s cpu n && !held.any (·.number == n)

/-- The interrupt to offer among those below `n`. -/
def selectBelow (s : Distributor) (cpu : Nat) (held : List Held) : Nat → Option Nat
  | 0 => none
  | n + 1 =>
    match selectBelow s cpu held n with
    | none => if eligible s cpu held n then some n else none
    | some m =>
      if eligible s cpu held n && decide ((s.get cpu n).priority < (s.get cpu m).priority) then
        some n
      else some m

/-- The interrupt to offer next: the most urgent, and the lowest number among
equals. -/
def select (s : Distributor) (cpu : Nat) (held : List Held) : Option Nat :=
  selectBelow s cpu held s.lines

/-- The offer to make for interrupt `n`.  Several senders of one SGI are offered
one at a time, the lowest first. -/
def offer (s : Distributor) (cpu n : Nat) : Held where
  number := n
  source := if isSgi n then (lowest s.processors (s.get cpu n).sources).getD 0 else 0
  priority := (s.get cpu n).priority
  progress := .pending

/-- Whether an offer must be taken back: the guest has not acknowledged it, and
the distributor would no longer make it.  A level-sensitive interrupt whose
line has dropped is the usual case. -/
def stale (s : Distributor) (cpu : Nat) (h : Held) : Bool :=
  h.progress == .pending &&
    !(forwards s cpu h.number && (s.get cpu h.number).priority == h.priority &&
      (!isSgi h.number || (s.get cpu h.number).sources.testBit h.source))

end Odo.Spec.Delivery
