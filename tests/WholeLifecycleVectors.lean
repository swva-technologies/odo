-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Lifecycle.Spec

/-!
# Whole lifecycle vectors

Prints whole lives of guests by the specification, for `rust/odo-core-image`.  This file does not
import the core.  A line is decimal numbers, the first of which says what the rest are:

| First | Rest |
|---|---|
| 0 | a new guest: 1 if it is started again or 0, and the cost and the burst of its allowance |
| 1 | the count, an event and the action by their numbers, the origin, how often it was started, and 1 and in how many ticks it is due if it waits, or 0 and 0 |

The numbers are those of `Odo.Core.Lifecycle`.
-/

open Odo.Spec.Allowance Odo.Spec.Lifecycle

/-- Every event, in the order of their words. -/
def events : List Event :=
  [.begun, .pause, .resume, .start, .stop, .due, .ended .shutdown, .ended .reset, .ended .hung,
    .ended .broken]

/-- Every action, in the order of theirs. -/
def actions : List Action := [.none, .hold, .go, .halt, .start]

/-- The events that something comes of in a phase, more often those that go on. -/
def likely : Phase → List Nat
  | .running => [1, 1, 1, 7, 8, 9, 6, 3, 4]
  | .paused => [2, 2, 2, 2, 3, 4]
  | .waiting => [5, 5, 5, 5, 3, 4]
  | .starting => [0, 0, 0, 0, 4]
  | .stopped => [3]

/-- Prints a line. -/
def say (numbers : List Nat) : IO Unit :=
  IO.println (" ".intercalate (numbers.map toString))

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  let mut seed : UInt64 := 1
  for (restarted, cost, burst, start) in [(true, 1000, 5000, 0), (true, 540000000, 2700000000, 2 ^ 40),
      (false, 1000, 5000, 77), (true, 1, 1, 0), (true, 7, 2 ^ 62, 2 ^ 61)] do
    let r : Rate := ⟨cost, burst⟩
    say [0, if restarted then 1 else 0, cost, burst]
    let mut now := start
    let mut s := State.new
    for _ in List.range 600 do
      let mut drawn : List Nat := []
      for _ in List.range 4 do
        seed := seed * 6364136223846793005 + 1442695040888963407
        drawn := (seed >>> 32).toNat :: drawn
      let [a, b, c, d] := drawn | continue
      -- At once, a little later, or when a guest that waits is due, and the tick before.
      now := now + match a % 4 with
        | 0 => 0
        | 1 => b % (2 * cost + 1)
        | 2 => s.delay r now
        | _ => s.delay r now - 1
      let of := likely s.phase
      let e := if c % 6 = 0 then d % events.length else of.getD (d % of.length) 0
      let (next, action) := step restarted r s now (events.getD e .begun)
      s := next
      let due := if s.phase = .waiting then [1, s.delay r now] else [0, 0]
      say ([1, now, e, actions.idxOf action, s.origin, s.starts] ++ due)
