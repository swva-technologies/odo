-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Allowance.Spec
import tests.WordVectors

/-!
# Allowance vectors

Prints inputs of the core's functions and the specification's answers, for
`rust/odo-core-image`.  This file does not import the core.  Function 0 is `after`, 1 is `grant`
and 2 is `delay`.  Those for 0 and 2 are the ones that a caller can bring about, for which
`Odo.Refinement.Allowance` proves the core right.
-/

open Odo.Spec.Allowance WordVectors

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for w in around [5000, 5100, 8, 100, 1000] ++ around [5000, 100, 64, 7, 448] do
    if let [now, whole, wanted, cost, burst] := w then
      let r : Rate := ⟨cost.toNat, burst.toNat⟩
      let (n, t) := (now.toNat, whole.toNat)
      line 1 w (some (r.grant n t wanted.toNat))
      if n + r.burst + r.cost < 2 ^ 64 ∧ t ≤ n + r.burst then
        line 2 [now, whole, cost, burst] (some (r.delay n t))
        for units in [0, 1, wanted.toNat, r.left n t] do
          if units ≤ r.left n t then
            line 0 [now, whole, .ofNat units, cost] (some (r.after n t units))
