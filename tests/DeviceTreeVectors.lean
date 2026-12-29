-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Board.Spec
import tests.WordVectors

/-!
# Device tree vectors

Prints inputs of the core's three functions and the specification's answers, for
`rust/odo-core-image`.  This file does not import the core.  Function 0 is
`length`, 1 is `word` and 2 is `fits`, each with its words in the core's order.
`word` is asked for every word of some guests' trees, and about valid guests
only, which is when it is called.
-/

open Odo.Spec.Board WordVectors

/-- A guest on which nothing depends but what is given. -/
def base : Guest := {
  processors := 1, ramSize := 0x1000, initramfsStart := 0x40000000, initramfsEnd := 0x40000000
  commandLine := [], console := false, disk := false, network := false, terminal := false
  entropy := false, socket := false, window := 0, hears := false, common := 0
  variables := false }

/-- A guest that has what the core's word `has` says: from its lowest bit on, a console that only
transmits, a disk, a network device, a keyboard and a pointer, a console, a source of random
numbers, sockets and a disk for variables. -/
def having (g : Guest) (has : UInt64) : Guest :=
  let bit := fun n : Nat => has.toNat.testBit n
  { g with
    console := bit 0, disk := bit 1, network := bit 2, hears := bit 3, terminal := bit 4
    entropy := bit 5, socket := bit 6, variables := bit 7 }

/-- The length of the tree of a guest with so many processors, so long a command line, what
`has` says, and a window and a common pool unless those are 0, or 0 if there is no such guest. -/
def length (processors text has window common : UInt64) : Nat :=
  if 2048 ≤ text.toNat then 0
  else
    let g := { having base has with
      processors := processors.toNat, commandLine := List.replicate text.toNat 97
      window := if window == 0 then 0 else 0x200000, common := if common == 0 then 0 else 0x3000
      ramSize := 0x2000000, initramfsStart := 0x42000000, initramfsEnd := 0x42000000 }
    if g.Valid then (blob g).length else 0

/-- Prints every word of the tree of a guest that has what `has` says.  The command line is known
by where it stands: its words begin at word 60, or 4 later if a common pool is reserved. -/
def words (g : Guest) (has : UInt64) : IO Unit := do
  let g := having g has
  let text := g.commandLine.length
  let first := if g.common = 0 then 60 else 64
  for (w, n) in (Odo.Spec.DeviceTree.write (reservations g) names (tree g)).zipIdx do
    let answer := if first ≤ n ∧ n < first + Odo.Spec.DeviceTree.wordsFor (text + 1) then
      2 ^ 32 + (n - first) else w.toNat
    line 1 [.ofNat n, .ofNat g.processors, .ofNat text, g.ramSize, g.initramfsStart,
      g.initramfsEnd, has, g.window, g.common] (some answer)

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for w in around [4, 100, 0b1110111, 0x1000000, 0] ++
      ((List.range 256).flatMap fun has =>
        ([0, 1, 2, 3, 4, 7, 2046, 2047, 2048] : List UInt64).map fun t =>
          [.ofNat (has % 10), t, .ofNat has, .ofNat (has / 8 % 2 * 0x200000), 0]) ++
          [[1, 5, 2, 0, 0x3000], [8, 6, 4, 0, 0x3000], [2, 7, 17, 0, 0x3000],
            [3, 8, 32, 0, 0x3000], [4, 9, 119, 0, 0x3000], [5, 10, 64, 0, 0x3000], [6, 11, 130, 0, 0x3000], [7, 12, 247, 0, 0x3000]] do
    if let [processors, text, has, window, common] := w then
      -- What `length` asks nothing about, since `fits` does.
      if has < 256 && (has &&& 8 == 0 || window != 0) &&
          (common == 0 || (window == 0 && has &&& 0b1110110 != 0)) then
        line 0 w (some (length processors text has window common))
  for processors in [1, 2, 3, 4, 5, 6, 7, 8] do
    for (text, has, window) in [(0, 0b0000001, 0), (3, 0b1010000, 0), (4, 0b0100011, 0),
        (61, 0b1000110, 0x40000000), (5, 0b0111001, 0x1200000), (6, 0b0001011, 0x200000),
        (7, 0b1110101, 0), (8, 0b0011100, 0x200000),
        (10, 0b10000000, 0), (11, 0b11111110, 0x200000), (12, 0b10000011, 0)] do
      words { base with
        processors := processors, ramSize := 0x3fc0201000, initramfsStart := 0x4123456789
        initramfsEnd := 0x41fedcba98, commandLine := List.replicate text 97, window := window } has
    for (text, has, common) in [(9, 0b0100011, 0x2400000), (2, 0b1010100, 0x1000),
        (3, 0b1110111, 0x40000000), (4, 0b10100011, 0x2400000), (5, 0b11110110, 0x40000000)] do
      words { base with
        processors := processors, ramSize := 0x3fc0201000, initramfsStart := 0x4123456789
        initramfsEnd := 0x41fedcba98, commandLine := List.replicate text 97, common := common } has
  words { base with
    processors := 8, ramSize := 0x7fc0000000, initramfsStart := 0x40000000
    initramfsEnd := 0x8000000000, commandLine := List.replicate 2047 97, window := 0x2000000 }
    0b11111111
  for b in [[0x10000000, 0x42000000, 0x42123456, 0b1110110, 0, 0],
      [0x7fc0000000, 0x7fffffffff, 0x8000000000, 0, 0, 0],
      [0x1200000, 0x41200000, 0x41200000, 0b0000010, 0, 0],
      [0x1200000, 0x41200000, 0x41200000, 0b0000100, 0, 0],
      [0x1200000, 0x41200000, 0x41200000, 0b0010000, 0, 0],
      [0x1200000, 0x41200000, 0x41200000, 0b0100000, 0, 0],
      [0x1200000, 0x41200000, 0x41200000, 0b1000000, 0, 0],
      [0x1200000, 0x41200000, 0x41200000, 0b10000000, 0, 0],
      [0x10000000, 0x42200000, 0x42400000, 0b0001000, 0x1000000, 0],
      [0x10000000, 0x41400000, 0x41400000, 0b0000010, 0x200000, 0],
      [0x7fc0000000, 0x81200000, 0x81200000, 0b11111111, 0x40000000, 0],
      [0x10000000, 0x42300000, 0x42300000, 0b000010, 0, 0x2300000],
      [0x10000000, 0x42300000, 0x42300000, 0b1110000, 0, 0x2300000],
      [0x10000000, 0x42500000, 0x42500000, 0b10000010, 0, 0x2300000],
      [0x7fc0000000, 0x80200000, 0x80200000, 0b10000100, 0, 0x40000000],
      [0x7fc0000000, 0x80000000, 0x80000000, 0b000100, 0, 0x40000000]] do
    for w in around b do
      if let [ram, start, stop, has, window, common] := w then
        if has < 256 then
          let g := { having base has with
            ramSize := ram, initramfsStart := start, initramfsEnd := stop, window := window
            common := common }
          line 2 w (some (if g.Valid then 1 else 0))
