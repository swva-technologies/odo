-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Windows.Spec

/-!
# Whole windows vectors

Prints runs of steps on a desk and who then draws some lines of its screen, for
`rust/odo-core-image`.  This file does not import the core.  A line is decimal numbers, the
first of which says what the rest are:

| First | Rest |
|---|---|
| 0 | a screen's width and height, and 1 if it is usable: a new desk |
| 1 | open: a machine, then the column, line, width and height wanted |
| 2 | close: a machine |
| 3 | move: as 1 |
| 4 | raise: a machine |
| 5 | a machine and its picture's column, line, width and height, all 0 without a window |
| 6 | a line of the screen, then its parts from the left: for each its first column, the owner (0 ground, 1 frame, 2 picture, 3 bar), the machine, and the column and line of the picture |
-/

open Odo.Spec.Windows

/-- Prints a line. -/
def say (numbers : List Nat) : IO Unit :=
  IO.println (" ".intercalate (numbers.map toString))

/-- An owner's four numbers. -/
def numbers : Owner → List Nat
  | .ground => [0, 0, 0, 0]
  | .frame machine => [1, machine, 0, 0]
  | .picture machine column line => [2, machine, column, line]
  | .bar => [3, 0, 0, 0]

/-- The parts of a line: a new one starts where the owner is not the last one's, going on. -/
def parts (d : Desk) (y : Nat) : List Nat := Id.run do
  let mut last := owner d.windows 0 y
  let mut found := 0 :: numbers last
  for x in List.range d.screen.width do
    let next := owner d.windows x y
    if 0 < x then
      if next != last.right 1 then found := found ++ x :: numbers next
      last := next
  return found

/-- Prints where every machine's window is, and some lines. -/
def present (d : Desk) (lines : List Nat) : IO Unit := do
  for machine in List.range 4 do
    say ([5, machine] ++ match d.windows.find? (·.machine == machine) with
      | none => [0, 0, 0, 0]
      | some w => [w.place.x, w.place.y, w.place.width, w.place.height])
  for y in lines do say ([6, y] ++ parts d y)

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for (width, height) in [(319, 200), (320, 199), (4097, 4096), (0, 0)] do say [0, width, height, 0]
  let mut seed : UInt64 := 1
  for (width, height) in [(320, 200), (400, 300), (640, 360)] do
    say [0, width, height, 1]
    let mut d : Desk := ⟨⟨width, height⟩, []⟩
    present d [0, height - 1]
    for _ in List.range 60 do
      let mut drawn : List Nat := []
      for _ in List.range 7 do
        seed := seed * 6364136223846793005 + 1442695040888963407
        drawn := (seed >>> 32).toNat :: drawn
      let [a, b, x, y, w, h, l] := drawn | continue
      let machine := b % 4
      let (x, y, w, h) := (x % width, y % height, w % (width / 2), h % (height / 2))
      -- Now and then a picture larger than the screen, wanted outside it.
      let (x, y, w, h) := if a / 8 % 8 = 0 then (x * 100, y * 100, w * 9, h * 9) else (x, y, w, h)
      match a % 8 with
      | 0 => say [2, machine]; d := d.close machine
      | 1 | 2 => say [4, machine]; d := d.raise machine
      | 3 | 4 => say [3, machine, x, y, w, h]; d := d.move machine x y w h
      | _ => say [1, machine, x, y, w, h]; d := d.open machine x y w h
      let edges := d.windows.flatMap fun v =>
        [v.place.y - titleHeight, v.place.y - 1, v.place.y, v.place.y + v.place.height]
      present d (l % height :: (edges.drop (l % 4)).take 3)
