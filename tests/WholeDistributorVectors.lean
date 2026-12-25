-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.Distributor

/-!
# Whole interrupt distributor vectors

Prints runs of accesses and events, and what the specification's distributor
reads, for `rust/odo-core-image`.  This file does not import the core.  A line is
decimal numbers, the first of which says what the rest are:

| First | Rest |
|---|---|
| 0 | a new distributor's processors and interrupts |
| 1 | a processor, an offset and a width in bytes, and what it reads |
| 2 | a processor, an offset, a width and a value it writes |
| 3 | a processor, an interrupt and its line's level |
| 4 | a processor, the interrupt it acknowledges and who sent that |
| 5 | a processor and the interrupt it deactivates |
-/

open Odo.Spec.Decode Odo.Spec.Distributor

/-- Prints a line. -/
def say (numbers : List Nat) : IO Unit :=
  IO.println (" ".intercalate (numbers.map toString))

/-- The bytes of a width. -/
def bytesOf : Width → Nat
  | .byte => 1
  | .half => 2
  | .word => 4
  | .double => 8

/-- A read. -/
def read (d : Distributor) (cpu offset : Nat) (width : Width) : IO Unit :=
  say [1, cpu, offset, bytesOf width, d.read cpu offset width]

/-- Everything `cpu` can read of the interrupts there are, and past them. -/
def readAll (d : Distributor) (cpu : Nat) : IO Unit := do
  for offset in [0, 4, 8, 0xf00, 0xf20, 0xf24, 0xf28, 0xf2c, 0xf30, 0x1000] do
    read d cpu offset .word
  for block in List.range (d.lines / 32 + 1) do
    for base in [0x100, 0x200, 0x300] do
      read d cpu (base + 4 * block) .word
    for half in [0, 4] do
      read d cpu (0xc00 + 8 * block + half) .word
    for four in List.range 8 do
      read d cpu (0x400 + 32 * block + 4 * four) .word
      read d cpu (0x800 + 32 * block + 4 * four) .word

/-- Offsets worth a write, each with a number below 1024 mixed in. -/
def offsets (r : Nat) : List Nat :=
  let few := r % 16 * 4
  [0, few, 0x100 + few, 0x180 + few, 0x200 + few, 0x280 + few, 0x300 + few, 0x380 + few, 0x400 + r / 4,
    0x400 + few, 0x800 + r / 4, 0x800 + few, 0xc00 + few, 0xf00, 0xf00, 0xf10 + r % 32, 0xf10 + few,
    r * 4]

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  let mut seed : UInt64 := 1
  for (processors, lines) in [(1, 32), (1, 96), (2, 64), (3, 128), (8, 96), (8, 288)] do
    say [0, processors, lines]
    let mut d := Distributor.reset processors lines
    readAll d 0
    for _ in List.range 6 do
      for _ in List.range 60 do
        let mut drawn : List Nat := []
        for _ in List.range 5 do
          seed := seed * 6364136223846793005 + 1442695040888963407
          drawn := (seed >>> 32).toNat :: drawn
        let [a, b, c, e, f] := drawn | continue
        let cpu := a % processors
        let n := b % (lines + 2)
        match c % 8 with
        | 0 =>
          say [3, cpu, n, e % 2]
          d := d.setLine cpu n (e % 2 = 1)
        | 1 =>
          -- Who sent it matters to the first 16 alone.
          let n := if e % 4 = 0 then n else n % 16
          say [4, cpu, n, f % 9]
          d := d.acknowledged cpu n (f % 9)
        | 2 =>
          say [5, cpu, n]
          d := d.deactivated cpu n
        | _ =>
          let choices := offsets (b % 1024)
          let offset := choices.getD (e % choices.length) 0
          let width := ([.word, .word, .word, .byte, .byte, .half, .double] : List Width).getD
            (e / 32 % 7) .word
          -- The registers of kinds with one bit a processor want few bits.
          let value := if e / 256 % 2 = 0 then f else f % 2 ^ 26
          say [2, cpu, offset, bytesOf width, value]
          d := d.write cpu offset width value
          read d cpu offset width
          read d (e % processors) (offset / 4 * 4) .word
      for cpu in List.range processors do
        if cpu < 3 then readAll d cpu
