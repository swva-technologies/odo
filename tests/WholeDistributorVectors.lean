-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Delivery.Spec
import Odo.Distributor.Spec

/-!
# Whole interrupt distributor vectors

Prints runs of accesses and events, and what the specification's distributor
reads, offers and takes back, for `rust/odo-core-image`.  This file does not import
the core.  A line is
decimal numbers, the first of which says what the rest are:

| First | Rest |
|---|---|
| 0 | a new distributor's processors and interrupts |
| 1 | a processor, an offset and a width in bytes, and what it reads |
| 2 | a processor, an offset, a width and a value it writes |
| 3 | a processor, an interrupt and its line's level |
| 4 | a processor, the interrupt it acknowledges and who sent that |
| 5 | a processor and the interrupt it deactivates |
| 6 | a processor, and 1 with the next offer's interrupt, sender and priority, or 0 |
| 7 | a processor, how far back it got an offer it holds, and if that is taken back |
| 8 | a processor that receives what was sent to it |
-/

open Odo.Spec.Decode Odo.Spec.Delivery Odo.Spec.Distributor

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

/-- The same distributor, held as a table.  Each step wraps the state in one more
function, and a long chain of them is slow to read. -/
def settled (d : Distributor) : Distributor :=
  let own := (Array.range d.processors).map fun b => (Array.range 32).map (d.irq b)
  let shared := (Array.range d.lines).map (d.irq 0)
  { d with irq := fun b n =>
      if n < 32 then ((own.getD b #[]).getD n (Irq.reset n))
      else shared.getD n (Irq.reset n) }

/-- `cpu` is offered interrupts until it holds six or there is none, and what it holds
unacknowledged is taken back where it must be.  Answers what it then holds, newest
first. -/
def deliver (d : Distributor) (cpu : Nat) (held : List Held) : IO (List Held) := do
  let mut kept : List Held := []
  let mut place := held.length
  for h in held.reverse do
    place := place - 1
    let back := stale d cpu { h with progress := .pending }
    say [7, cpu, place, back.toNat]
    unless back do kept := h :: kept
  for _ in List.range (6 - kept.length) do
    match select d cpu kept with
    | none =>
      say [6, cpu, 0]
      break
    | some n =>
      let h := offer d cpu n
      say [6, cpu, 1, h.number, h.source, h.priority]
      kept := h :: kept
  return kept

/-- Offsets worth a write, each with a number below 1024 mixed in. -/
def offsets (r : Nat) : List Nat :=
  let few := r % 16 * 4
  [0, few, 0x100 + few, 0x180 + few, 0x200 + few, 0x280 + few, 0x300 + few, 0x380 + few,
    0x400 + r / 4,
    0x400 + few, 0x800 + r / 4, 0x800 + few, 0xc00 + few, 0xf00, 0xf00, 0xf10 + r % 32, 0xf10 + few,
    r * 4]

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  let mut seed : UInt64 := 1
  for (processors, lines) in [(1, 32), (1, 96), (2, 64), (3, 128), (8, 96), (8, 288)] do
    say [0, processors, lines]
    let mut d := Distributor.reset processors lines
    readAll d 0
    let mut held : List (List Held) := List.replicate processors []
    for round in List.range 6 do
      if round % 2 = 1 then
        -- What a guest does when it starts: everything is on, and goes somewhere.
        let mut writes := [(0, 1)]
        for block in List.range (lines / 32) do
          writes := (0x100 + 4 * block, 2 ^ 32 - 1) :: writes
          for four in List.range 8 do
            seed := seed * 6364136223846793005 + 1442695040888963407
            let drawn := (seed >>> 32).toNat
            writes := (0x400 + 32 * block + 4 * four, drawn &&& 0xf0f0f0f0) ::
              (0x800 + 32 * block + 4 * four, drawn ||| 0x01020408) :: writes
        for (offset, value) in writes do
          say [2, 0, offset, 4, value]
          d := d.write 0 offset .word value
      for step in List.range 60 do
        if step % 10 = 0 then d := settled d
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
        if f % 3 = 0 then
          let cpu := e % processors
          say [8, cpu]
          d := d.received cpu
        if f % 4 = 0 then
          held := held.set cpu (← deliver d cpu (held.getD cpu []))
      for cpu in List.range processors do
        if cpu < 3 then readAll d cpu
