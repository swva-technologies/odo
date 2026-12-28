-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Lifecycle.Spec
import tests.WordVectors

/-!
# Lifecycle vectors

Prints inputs of the core's functions and the specification's answers, for
`rust/odo-core-image`.  This file does not import the core.  Function 0 is `asks`, 1 is `next`,
2 is `origin`, 3 is `since` and 4 is `starts`.
-/

open Odo.Spec.Allowance Odo.Spec.Lifecycle WordVectors

/-- Every phase, in the order of their words. -/
def phases : List Phase := [.running, .paused, .waiting, .starting, .stopped]

/-- Every event, in the order of theirs. -/
def events : List Event :=
  [.begun, .pause, .resume, .start, .stop, .due, .ended .shutdown, .ended .reset, .ended .hung,
    .ended .broken]

/-- Every action, in the order of theirs. -/
def actions : List Action := [.none, .hold, .go, .halt, .start]

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  let r : Rate := ⟨100, 1000⟩
  for (phase, p) in phases.zipIdx do
    for (event, e) in events.zipIdx do
      for restarted in [false, true] do
        let flag := if restarted then 1 else 0
        for (origin, since, now, starts) in [(0, 0, 0, 0), (5, 70, 1000, 1), (1000, 1000, 1000, 7),
            (2 ^ 40 + 3, 2 ^ 41, 2 ^ 62, 2 ^ 63), (2 ^ 63, 2 ^ 63 + 9, 2 ^ 64 - 2000, 2 ^ 64 - 2)] do
          for unit in [false, true] do
            let s : State := ⟨phase, origin, since, starts, if unit then now else now + r.burst⟩
            let (next, action) := step restarted r s now event
            let (more, _) := step restarted r { s with whole := now } now event
            let asks := event ≠ .start ∧ more.whole ≠ now
            let answer : UInt64 := .ofNat (phases.idxOf next.phase + 8 * actions.idxOf action)
            line 0 [.ofNat p, .ofNat e, flag] (some (if asks then 1 else 0))
            for units in if unit then [1, 2, 0x8000000000000000] else [0] do
              line 1 [.ofNat p, .ofNat e, flag, units] (some answer.toNat)
            line 2 [.ofNat p, answer, .ofNat origin, .ofNat since, .ofNat now] (some next.origin)
            line 3 [answer, .ofNat since, .ofNat now] (some next.since)
            line 4 [answer, .ofNat starts] (some next.starts)
