-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Allowance.Spec

/-!
# The life of a guest: specification

A guest is started, held for a while, let go on, started again and stopped.  Its manager asks for
some of this, and the guest's own end brings about the rest.  `step` says what each does, whatever
state the guest is in.  It is about one guest: nothing here can reach another.

**A paused guest's time stands still.**  A guest counts from its `origin`, a count of the
system's.  Letting it go on moves that by as long as it was held.

**A guest that keeps ending is started again only so often.**  Its manifest says whether it is
started again when it asks for it, hangs or breaks.  Each such start takes a unit of an allowance
(`Odo.Spec.Allowance`), and when there is none it waits for the next.  Its manager's own starts
take none.

**Each start has a number that none before it had**, which names what belongs to that start.
-/

namespace Odo.Spec.Lifecycle

open Odo.Spec.Allowance (Rate)

/-- Where a guest is in its life. -/
inductive Phase where
  /-- It runs. -/
  | running
  /-- It is held, and will go on from where it is. -/
  | paused
  /-- It ended, and is to be started again once its allowance has a unit. -/
  | waiting
  /-- It is being put in its memory. -/
  | starting
  /-- It does not run, and nothing but its manager starts it. -/
  | stopped
  deriving DecidableEq, Repr

/-- Why a guest does not go on by itself. -/
inductive End where
  /-- It switched itself off. -/
  | shutdown
  /-- It asked to be started again. -/
  | reset
  /-- It let its watchdog run out. -/
  | hung
  /-- It did what its machine has no answer to, or its monitor failed. -/
  | broken
  deriving DecidableEq, Repr

/-- Whether a guest that ended so is started again, if its manifest wants it `restarted`. -/
def End.again (restarted : Bool) : End → Bool
  | .shutdown => false
  | .reset | .hung | .broken => restarted

/-- What happens to a guest. -/
inductive Event where
  /-- It is in its memory, and its first processor is about to run. -/
  | begun
  /-- Its manager has it held: none of its processors runs any more. -/
  | pause
  /-- Its manager lets it go on. -/
  | resume
  /-- Its manager starts it, whether or not it ran. -/
  | start
  /-- Its manager stops it. -/
  | stop
  /-- The moment came at which it may be started again. -/
  | due
  /-- It ended by itself. -/
  | ended (why : End)
  deriving DecidableEq, Repr

/-- What is to be done about it. -/
inductive Action where
  /-- Nothing. -/
  | none
  /-- Its processors do not run until it goes on. -/
  | hold
  /-- Its processors run, and count from its origin. -/
  | go
  /-- Its processors stop for good, if any runs. -/
  | halt
  /-- Its processors stop for good, its devices let go of its memory, and it is put there anew from
  what its manifest names. -/
  | start
  deriving DecidableEq, Repr

/-- What is kept of a guest's life. -/
structure State where
  /-- Where it is in it. -/
  phase : Phase
  /-- The system's count when the guest's was 0. -/
  origin : Nat
  /-- The system's count when it was paused last. -/
  since : Nat
  /-- How often it was started, which is the number of its last start. -/
  starts : Nat
  /-- When its allowance of starts is whole again. -/
  whole : Nat
  deriving DecidableEq, Repr

/-- Before its first start. -/
def State.new : State := ⟨.stopped, 0, 0, 0, 0⟩

/-- What the guest counts when the system counts `now`: a paused one counts no further. -/
def State.count (s : State) (now : Nat) : Nat :=
  (if s.phase = .paused then s.since else now) - s.origin

/-- One more start. -/
def State.again (s : State) : State := { s with phase := .starting, starts := s.starts + 1 }

/-- Starts a guest that ended by itself, if there is a unit for it. -/
def State.retry (r : Rate) (s : State) (now : Nat) : State × Action :=
  if 0 < r.left now s.whole then ({ s.again with whole := r.after now s.whole 1 }, .start)
  else ({ s with phase := .waiting }, .halt)

/-- What happens to the guest at a count, and what is to be done.  `restarted` is what its manifest
says. -/
def step (restarted : Bool) (r : Rate) (s : State) (now : Nat) : Event → State × Action
  | .begun =>
    if s.phase = .starting then ({ s with phase := .running, origin := now }, .go) else (s, .none)
  | .pause =>
    if s.phase = .running then ({ s with phase := .paused, since := now }, .hold) else (s, .none)
  | .resume =>
    if s.phase = .paused then
      ({ s with phase := .running, origin := s.origin + (now - s.since) }, .go)
    else (s, .none)
  | .start => if s.phase = .starting then (s, .none) else (s.again, .start)
  | .stop => if s.phase = .stopped then (s, .none) else ({ s with phase := .stopped }, .halt)
  | .due => if s.phase = .waiting then s.retry r now else (s, .none)
  | .ended why =>
    if s.phase = .running then
      if why.again restarted then s.retry r now else ({ s with phase := .stopped }, .halt)
    else (s, .none)

/-- In how many ticks a guest that waits may be started again. -/
def State.delay (r : Rate) (s : State) (now : Nat) : Nat := r.delay now s.whole

/-! ## A whole life -/

/-- What becomes of a guest to which each of these happens at its count, and what is done each
time. -/
def run (restarted : Bool) (r : Rate) (s : State) :
    List (Nat × Event) → State × List Action
  | [] => (s, [])
  | (now, event) :: rest =>
    let (next, action) := step restarted r s now event
    let (last, actions) := run restarted r next rest
    (last, action :: actions)

end Odo.Spec.Lifecycle
