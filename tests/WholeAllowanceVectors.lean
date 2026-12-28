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
# Whole allowance vectors

Prints runs of a guest that takes from its allowance and what the specification gives it, for
`rust/odo-core-image`.  This file does not import the core.  A line is decimal
numbers, the first of which says what the rest are:

| First | Rest |
|---|---|
| 0 | a new allowance's cost and burst, and 1 if there is such a rate or 0 |
| 1 | the count, how much is wanted, the delay before, what is given and the delay after |
-/

open Odo.Spec.Allowance

/-- Prints a line. -/
def say (numbers : List Nat) : IO Unit :=
  IO.println (" ".intercalate (numbers.map toString))

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for (cost, burst) in [(0, 5), (0, 0), (6, 5), (1, 2 ^ 62 + 1), (2 ^ 63, 2 ^ 63)] do
    say [0, cost, burst, 0]
  let mut seed : UInt64 := 1
  for (cost, burst, start) in [(1, 1, 0), (1, 2 ^ 62, 1), (7, 448, 0), (100, 1000, 5000),
      (54000, 54000 * 256, 2 ^ 40), (3, 10, 2 ^ 62)] do
    let r : Rate := ⟨cost, burst⟩
    say [0, cost, burst, 1]
    let mut now := start
    let mut whole := 0
    for _ in List.range 400 do
      let mut drawn : List Nat := []
      for _ in List.range 3 do
        seed := seed * 6364136223846793005 + 1442695040888963407
        drawn := (seed >>> 32).toNat :: drawn
      let [a, b, c] := drawn | continue
      -- At once, a little later, exactly when there is something again, or the tick before.
      now := now + match a % 4 with
        | 0 => 0
        | 1 => b % (3 * cost + 1)
        | 2 => r.delay now whole
        | _ => r.delay now whole - 1
      let wanted := if c % 8 = 0 then c else c % 12
      let units := r.grant now whole wanted
      let before := r.delay now whole
      whole := r.after now whole units
      say [1, now, wanted, before, units, r.delay now whole]
