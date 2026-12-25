-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.Board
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
def base : Guest := ⟨1, 0x1000, 0x40000000, 0x40000000, []⟩

/-- The length of the tree of a guest with so many processors and so long a
command line, or 0 if there is no such guest. -/
def length (processors text : UInt64) : Nat :=
  if 2048 ≤ text.toNat then 0
  else
    let g := { base with
      processors := processors.toNat, commandLine := List.replicate text.toNat 97 }
    if g.Valid then (blob g).length else 0

/-- Prints every word of a guest's tree.  The command line is known by where it
stands: its words begin at word 56. -/
def words (g : Guest) : IO Unit := do
  let text := g.commandLine.length
  for (w, n) in (Odo.Spec.DeviceTree.write (tree g)).zipIdx do
    let answer := if 56 ≤ n ∧ n < 56 + Odo.Spec.DeviceTree.wordsFor (text + 1) then
      2 ^ 32 + (n - 56) else w.toNat
    line 1 [.ofNat n, .ofNat g.processors, .ofNat text, g.ramSize, g.initramfsStart, g.initramfsEnd]
      (some answer)

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for w in around [4, 100] ++ (List.range 10).flatMap fun p =>
      ([0, 1, 2, 3, 4, 7, 2046, 2047, 2048] : List UInt64).map fun t => [.ofNat p, t] do
    if let [processors, text] := w then line 0 w (some (length processors text))
  for processors in [1, 2, 3, 4, 5, 6, 7, 8] do
    for text in [0, 3, 4, 61] do
      words ⟨processors, 0x3fc0201000, 0x4123456789, 0x41fedcba98, List.replicate text 97⟩
  words ⟨8, 0xffc0000000, 0x40000000, 0x10000000000, List.replicate 2047 97⟩
  for b in [[0x10000000, 0x42000000, 0x42123456], [0xffc0000000, 0xffffffffff, 0x10000000000]] do
    for w in around b do
      if let [ram, start, stop] := w then
        let g := { base with ramSize := ram, initramfsStart := start, initramfsEnd := stop }
        line 2 w (some (if g.Valid then 1 else 0))
