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
def base : Guest := ⟨1, 0x1000, 0x40000000, 0x40000000, [], false, false, false, 0, false, 0⟩

/-- The length of the tree of a guest with so many processors, so long a command
line, and a console, a disk, a network device, a window, a keyboard and a pointer, and a common
pool unless those are 0, or 0 if there is no such guest. -/
def length (processors text console disk network window hears common : UInt64) : Nat :=
  if 2048 ≤ text.toNat then 0
  else
    let g := { base with
      processors := processors.toNat, commandLine := List.replicate text.toNat 97,
      console := console != 0, disk := disk != 0, network := network != 0,
      window := if window == 0 then 0 else 0x200000, hears := hears != 0,
      common := if common == 0 then 0 else 0x3000,
      ramSize := 0xc00000, initramfsStart := 0x40c00000, initramfsEnd := 0x40c00000 }
    if g.Valid then (blob g).length else 0

/-- Prints every word of a guest's tree.  The command line is known by where it
stands: its words begin at word 60, or 4 later if a common pool is reserved. -/
def words (g : Guest) : IO Unit := do
  let text := g.commandLine.length
  let first := if g.common = 0 then 60 else 64
  for (w, n) in (Odo.Spec.DeviceTree.write (reservations g) names (tree g)).zipIdx do
    let answer := if first ≤ n ∧ n < first + Odo.Spec.DeviceTree.wordsFor (text + 1) then
      2 ^ 32 + (n - first) else w.toNat
    line 1 [.ofNat n, .ofNat g.processors, .ofNat text, g.ramSize, g.initramfsStart, g.initramfsEnd,
      g.console.toUInt64, g.disk.toUInt64, g.network.toUInt64, g.window,
      g.hears.toUInt64, g.common] (some answer)

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for w in around [4, 100, 1, 1, 1, 0x1000000, 1, 0] ++ (List.range 10).flatMap fun p =>
      ([0, 1, 2, 3, 4, 7, 2046, 2047, 2048] : List UInt64).map fun t =>
        [.ofNat p, t, 0, p.toUInt64 % 2, p.toUInt64 / 2 % 2, p.toUInt64 / 4 * 0x200000,
          p.toUInt64 / 8, if p = 2 then 0x3000 else 0] do
    if let [processors, text, console, disk, network, window, hears, common] := w then
      if (hears == 0 || window != 0) &&
          (common == 0 || (window == 0 && (disk != 0 || network != 0))) then
        line 0 w (some (length processors text console disk network window hears common))
  for processors in [1, 2, 3, 4, 5, 6, 7, 8] do
    for (text, console, disk, network, window, hears) in [(0, true, false, false, 0, false),
        (3, false, false, false, 0, false), (4, true, true, false, 0, false),
        (61, false, true, true, 0x40000000, false), (5, true, false, false, 0x1200000, true),
        (6, true, true, false, 0x200000, true), (7, true, false, true, 0, false),
        (8, false, false, true, 0x200000, true)] do
      words ⟨processors, 0x3fc0201000, 0x4123456789, 0x41fedcba98, List.replicate text 97,
        console, disk, network, window, hears, 0⟩
    for (text, console, disk, network, common) in [(9, true, true, false, 0x2400000),
        (2, false, false, true, 0x1000), (3, true, true, true, 0x40000000)] do
      words ⟨processors, 0x3fc0201000, 0x4123456789, 0x41fedcba98, List.replicate text 97,
        console, disk, network, 0, false, common⟩
  words ⟨8, 0x7fc0000000, 0x40000000, 0x8000000000, List.replicate 2047 97, true, true,
    true, 0x2000000, true, 0⟩
  for b in [[0x10000000, 0x42000000, 0x42123456, 1, 1, 0, 0, 0],
      [0x7fc0000000, 0x7fffffffff, 0x8000000000, 0, 0, 0, 0, 0],
      [0x1000000, 0x40a00000, 0x40a00000, 1, 0, 0, 0, 0],
      [0x1000000, 0x40a00000, 0x40a00000, 0, 1, 0, 0, 0],
      [0x10000000, 0x41a00000, 0x42000000, 0, 0, 0x1000000, 1, 0],
      [0x10000000, 0x40c00000, 0x40c00000, 1, 0, 0x200000, 0, 0],
      [0x7fc0000000, 0x80a00000, 0x80a00000, 1, 1, 0x40000000, 1, 0],
      [0x10000000, 0x42300000, 0x42300000, 1, 0, 0, 0, 0x2300000],
      [0x7fc0000000, 0x80000000, 0x80000000, 0, 1, 0, 0, 0x40000000]] do
    for w in around b do
      if let [ram, start, stop, disk, network, window, hears, common] := w then
        let g := { base with
          ramSize := ram, initramfsStart := start, initramfsEnd := stop, disk := disk != 0,
          network := network != 0, window := window, hears := hears != 0,
          common := common }
        line 2 w (some (if g.Valid then 1 else 0))
