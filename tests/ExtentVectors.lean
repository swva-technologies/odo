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
This file does not import the core.  The answer for one extent is the sector's place, or 2^63 and
its number in what follows, for which `Odo.Refinement.Extent` proves the core right.
-/

open Odo.Spec.Extent WordVectors

/-- Prints the vector for a sector and an extent, if they are ones that a caller can ask about. -/
def ask (sector first count : UInt64) : IO Unit := do
  if sector.toNat < 2 ^ 63 ∧ first.toNat + count.toNat ≤ 2 ^ 63 then
    let place := locate [⟨first.toNat, count.toNat⟩] sector.toNat
    line 1 [sector, first, count] (some (place.getD (2 ^ 63 + (sector.toNat - count.toNat))))

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for w in around [100, 5000, 100] ++ around [0, 1, 1] ++ around [2 ^ 62, 2 ^ 62, 2 ^ 62] do
    if let [sector, first, count] := w then ask sector first count
  for sector in edges do
    for first in edges do
      for count in edges do ask sector first count
