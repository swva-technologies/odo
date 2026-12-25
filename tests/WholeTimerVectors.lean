-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.Timer

/-!
# Whole timer vectors

Prints runs of writes to a timer and what the specification then answers, for
`rust/odo-core-image`.  This file does not import the core.  A line is decimal
numbers, the first of which says what the rest are:

| First | Rest |
|---|---|
| 0 | a new timer's offset |
| 1 | a register (0 count, 1 remaining, 2 control, 3 compare), a value written and the count |
| 2 | the system count, the four registers' values, the line, and 1 with the delay or 0 |
-/

open Odo.Spec.Timer

/-- Prints a line. -/
def say (numbers : List Nat) : IO Unit :=
  IO.println (" ".intercalate (numbers.map toString))

/-- All that a timer answers at a system count. -/
def answers (t : Timer) (system offset : UInt64) : IO Unit :=
  let now := count system offset
  let registers := [now, t.readRemaining now, t.readControl now, t.compare].map UInt64.toNat
  say ([2, system.toNat] ++ registers ++ [(t.line now).toNat] ++
    match t.delay now with
    | none => [0]
    | some ticks => [1, ticks])

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  let mut seed : UInt64 := 1
  -- The last two make the guest's count wrap during the run.
  for (offset, start) in ([(0, 0), (1000, 5000), (0x123456789, 0x1123456789),
      (0, 0xffffffffffffff00), (5000, 4000)] : List (UInt64 × UInt64)) do
    say [0, offset.toNat]
    let mut t := Timer.reset
    let mut system := start
    answers t system offset
    for _ in List.range 400 do
      let mut drawn : List UInt64 := []
      for _ in List.range 3 do
        seed := seed * 6364136223846793005 + 1442695040888963407
        drawn := (seed >>> 32) :: drawn
      let [a, b, c] := drawn | continue
      system := system + a % 64
      let now := count system offset
      let near := b % 128 - 32
      let (register, value) := match c % 8 with
        | 0 => (0, b)
        | 1 => (1, b)
        | 2 | 3 => (1, near)
        | 4 => (3, b <<< 32 ||| a)
        | 5 => (3, now + near)
        | _ => (2, if c / 8 % 2 = 0 then 1 else b)
      say [1, register, value.toNat, system.toNat]
      t := match register with
        | 1 => t.writeRemaining now value
        | 2 => t.writeControl value
        | 3 => { t with compare := value }
        | _ => t
      answers t system offset
      -- The deadline, and the tick before it.
      if let some ticks := t.delay now then
        if 0 < ticks then answers t (system + .ofNat ticks - 1) offset
        answers t (system + .ofNat ticks) offset
