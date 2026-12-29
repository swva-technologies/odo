-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Extent.Spec
import tests.WordVectors

/-!
# Extent vectors

Prints inputs of the core's function and the specification's answers, for `rust/odo-core-image`.
This file does not import the core.  The answer for one extent is the sector's place, 2^62
if it is only read and was to be written, or 2^63 and its number in what follows, for which `Odo.Refinement.Extent` proves the core right.
-/

open Odo.Spec.Extent WordVectors

/-- Prints the vector for a sector and an extent, if they are ones that a caller can ask about. -/
def ask (sector first count access changes write marked : UInt64) : IO Unit := do
  if sector.toNat < 2 ^ 63 ∧ first.toNat + count.toNat ≤ 2 ^ 62 ∧
      changes.toNat + count.toNat ≤ 2 ^ 62 then
    let answer := if sector.toNat < count.toNat then
        (locate (write != 0) (marked != 0) [ofRow ⟨0, 0, first, count, 0, access, changes⟩]
          sector.toNat).getD (2 ^ 62)
      else 2 ^ 63 + (sector.toNat - count.toNat)
    line 1 [sector, first, count, access, changes, write, marked] (some answer)

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for w in around [100, 5000, 101, 2, 9000, 1, 1] ++ around [0, 1, 1, 0, 2, 1, 0] ++
      around [2 ^ 61, 2 ^ 61, 2 ^ 61, 1, 0, 0, 0] do
    if let [sector, first, count, access, changes, write, marked] := w then
      ask sector first count access changes write marked
  for sector in edges do
    for first in edges do
      for count in edges do
        for (access, write, marked) in [(0, 1, 0), (1, 0, 0), (1, 1, 0), (2, 0, 0), (2, 0, 1),
            (2, 1, 0)] do
          ask sector first count access 7 write marked
  -- The bit of a sector among a machine's changes.
  for w in around [0x5555555555555555, 70] do
    if let [word, sector] := w then
      let bit := sector.toNat % 64
      line 2 [word, sector] (some (word.toNat.testBit bit).toNat)
      line 3 [word, sector] (some (word.toNat ||| 2 ^ bit))
