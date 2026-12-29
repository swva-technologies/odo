-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Multiplexer.Spec

/-!
# Whole multiplexer vectors

Prints runs of what several machines write and somebody types at one terminal, for
`rust/odo-core-image`.  This file does not import the core.  A line is decimal numbers, the
first of which says what the rest are:

| First | Rest |
|---|---|
| 0 | how many machines there are at a new terminal |
| 1 | a stream and the byte that it writes, then what comes of it |
| 2 | a byte that is typed, the stream that hears it or 0, then what comes of it |

What comes of a step is the stream that is chosen afterwards, and the bytes that the terminal is sent.
-/

open Odo.Spec.Multiplexer

/-- Prints a line. -/
def say (numbers : List Nat) : IO Unit :=
  IO.println (" ".intercalate (numbers.map toString))

/-- The same screen, with what is kept for each stream looked up and not computed again. -/
def listed (s : Screen) : Screen :=
  let escapes := (List.range streams).map s.escapes
  let rows := (List.range streams).map s.rows
  ⟨s.focus, fun w => escapes.getD w .plain, fun w => rows.getD w {}⟩

/-- Pieces of text that a machine may write: words, ends of rows, orders to a terminal, whole or broken off, and
bytes that mean nothing. -/
def pieces : List (List UInt8) :=
  ["login: ", "a row\n", "\n", "2| root# ", "\t|\t", "\r\n", "0| \r3| ", "caffè"].map (·.toUTF8.toList) ++
    [[27, 91, 50, 74], [27, 91, 51, 49, 59, 49, 109, 114, 101, 100, 27, 91, 48, 109],
      [27, 93, 48, 59, 116, 105, 116, 108, 101, 7, 33], [27, 93, 53, 50, 59, 99, 27, 92, 33], [27, 80, 120], [27, 99],
      [27, 91], [27, 27], [27, 40, 66], [155, 50, 74], [0, 7, 8, 127, 128, 255], [27, 93, 10],
      List.replicate 75 120, List.replicate 160 121]

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  let mut seed : UInt64 := 1
  for machines in [1, 2, 4, 9] do
    say [0, machines]
    let mut s := Screen.new
    for _ in List.range 150 do
      let mut drawn : List Nat := []
      for _ in List.range 3 do
        seed := seed * 6364136223846793005 + 1442695040888963407
        drawn := (seed >>> 32).toNat :: drawn
      let [a, b, c] := drawn | continue
      if a % 4 = 0 then
        let byte := UInt8.ofNat (match b % 5 with
          | 0 => 29
          | 1 | 2 => 48 + c % 11
          | _ => c % 256)
        let (after, to, sent) := s.type machines byte
        say ([2, byte.toNat, to.getD 0, after.focus] ++ sent.map (·.toNat))
        s := listed after
      else
        -- The chosen one more often than the others, and Odo now and then.
        let stream := if b % 3 = 0 then s.focus else b / 3 % (machines + 1)
        for byte in pieces.getD (c % pieces.length) [] do
          let (after, sent) := s.write stream byte
          say ([1, stream, byte.toNat, after.focus] ++ sent.map (·.toNat))
          s := listed after
