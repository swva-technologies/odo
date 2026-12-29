-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Watchdog.Spec

/-!
# Whole watchdog vectors

Prints what guests do to their watchdogs, by the specification, for `rust/odo-core-image`.  This
file does not import the core.  A line is decimal numbers, the first of which says what the rest
are:

| First | Rest |
|---|---|
| 0 | a new watchdog |
| 1 | the count, 1 for a write, 2 for a read and 0 for neither, the register, the value written or read, 1 if it warns, 1 if the guest hangs, and in how many ticks that changes, or 0 if never |
-/

open Odo.Spec.Watchdog

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  let say := fun numbers : List Nat => IO.println (" ".intercalate (numbers.map toString))
  let mut seed : UInt64 := 1
  for start in [0, 1, 2 ^ 32 - 500, 2 ^ 40, 2 ^ 62] do
    say [0]
    let mut now := start
    let mut s := State.new
    for _ in List.range 800 do
      let mut drawn : List Nat := []
      for _ in List.range 5 do
        seed := seed * 6364136223846793005 + 1442695040888963407
        drawn := (seed >>> 32).toNat :: drawn
      let [a, b, c, d, e] := drawn | continue
      -- At once, a little later, or when it says something new, and the tick before.
      now := now + match a % 4 with
        | 0 => 0
        | 1 => b % 300
        | 2 => ((quiet s now).getD 0 + 1) % 2 ^ 34
        | _ => (quiet s now).getD 0 % 2 ^ 34
      let register := [control, offset, pet, pet, pet, compareLow, compareHigh, 4].getD (c % 8) 0
      let value := if register = compareHigh then now / 2 ^ 32
        else if register = compareLow then now % 2 ^ 32 + d % 400
        else if register = control then if d % 5 = 0 then d % 7 else 1 + 2 * (d % 9)
        else d % 200
      let kind := [0, 0, 1, 1, 2].getD (e % 5) 0
      let shown := if kind = 2 then read s register now else value
      s := if kind = 1 then write s register value now else pass s now
      say [1, now, kind, register, shown, s.warns.toNat, s.hung.toNat,
        ((quiet s now).map (· + 1)).getD 0]
