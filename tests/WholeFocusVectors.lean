-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Focus.Spec

/-!
# Whole focus vectors

Prints runs of events and changes of the focus, and who is told what, for
`rust/odo-core-image`.  This file does not import the core.  A line is decimal numbers, the
first of which says what the rest are:

| First | Rest |
|---|---|
| 0 | nothing: a new seat |
| 1 | an event, then what comes of it |
| 2 | the listener that gets the focus, then what comes of it |
| 3 | two sets of keys, then what makes someone who believes the first believe the second |

A listener is 0 for Odo and one more than its number for a machine.  An event is three numbers:
0 for a report, 1 for a key with its code and 1 if it went down, 2 and 3 for a place across and
downwards, 4 for a wheel with 1 if it is sideways and its steps as 32 bits.  Keys are five words.
What comes of a step is the listener afterwards, the keys that it believes held, then for all that
is said the listener and the event.  In a line that starts with 3 it is the events alone.
-/

open Odo.Spec.Focus
open Odo.Spec.VirtioInput (Event)

/-- Prints a line. -/
def say (numbers : List Nat) : IO Unit :=
  IO.println (" ".intercalate (numbers.map toString))

/-- An event's numbers. -/
def numbers : Event → List Nat
  | .report => [0, 0, 0]
  | .key code down => [1, code, down.toNat]
  | .across place => [2, place, 0]
  | .downwards place => [3, place, 0]
  | .wheel sideways steps => [4, sideways.toNat, (steps % 2 ^ 32).toNat]

/-- A listener's number. -/
def number : Listener → Nat
  | none => 0
  | some machine => machine + 1

/-- The words of a set of keys. -/
def words (h : Held) : List Nat :=
  (List.range 5).map fun i =>
    (List.range 64).foldl (fun sum c => sum + if h (64 * i + c) then 2 ^ c else 0) 0

/-- What comes of a step. -/
def outcome (after : Seat × List Said) : List Nat :=
  number after.1.focus :: words after.1.told ++
    after.2.flatMap fun said => number said.to :: numbers said.event

/-- The codes of the keys that are held, for a set that is looked up and not computed again. -/
def listed (h : Held) : List Nat := (List.range codes).filter h

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  let keys := [29, 97, 56, 100, 1, 1, 30, 31, 63, 64, 127, 128, 248, 272, 274, 0, 249, 271, 275,
    319, 320, 65535]
  let mut seed : UInt64 := 1
  for _ in List.range 8 do
    say [0]
    let mut seat := Seat.new
    let mut missed : Held := nothing
    for _ in List.range 200 do
      let mut drawn : List Nat := []
      for _ in List.range 3 do
        seed := seed * 6364136223846793005 + 1442695040888963407
        drawn := (seed >>> 32).toNat :: drawn
      let [a, b, c] := drawn | continue
      let event : Event := match a % 20 with
        | 0 => .report
        | 1 => .across (b % 32768)
        | 2 => .downwards (b % 32768)
        | 3 => .wheel (c % 2 = 0) ((b % 7 : Nat) - 3 : Int)
        -- More keys go down than up, so that several are held at a time.
        | _ => .key (keys.getD (b % keys.length) 0) (c % 8 < 5)
      let (first, after) := if a / 32 % 12 = 0 then
          let listener : Listener := if b % 4 = 0 then none else some (b % 4 - 1)
          ([2, number listener], seat.turnTo listener)
        else (1 :: numbers event, seat.take event)
      say (first ++ outcome after)
      let (down, told) := (listed after.1.down, listed after.1.told)
      seat := ⟨after.1.focus, down.contains, told.contains⟩
      if c / 8 % 6 = 0 then
        say (3 :: words missed ++ words seat.down ++ (settle missed seat.down).flatMap numbers)
        missed := seat.down
  -- Every key at once, down and up.
  for (before, now) in [(nothing, fun c => decide (c < codes)), (fun c => decide (c < codes), nothing),
      (nothing, nothing)] do
    say (3 :: words before ++ words now ++ (settle before now).flatMap numbers)
