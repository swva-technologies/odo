-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Clock.Spec
import tests.WordVectors

/-!
# Clock vectors

Prints inputs of the core's two functions and the specification's answers, for
`rust/odo-core-image`.  This file does not import the core.  Function 0 is `write` and 1 is
`read`.
-/

open Odo.Spec.Clock WordVectors

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for w in around [8, 0x6a000000, 0x69500000, 77] ++ around [0, 1, 2, 3] do
    if let [offset, value, now, ahead] := w then
      line 0 w (some (write offset.toNat value.toNat now.toNat ahead.toNat))
  for w in around [0, 0x69500000, 0xffff0000] do
    if let [offset, now, ahead] := w then
      line 1 w (some (read offset.toNat now.toNat ahead.toNat))
  -- Every offset of the page, and those with one bit more.
  for offset in (List.range 0x1002).map UInt64.ofNat ++
      (List.range 64).flatMap (fun i =>
        ([0, 0xc, 0xfe4, 0xffc] : List UInt64).map (· ||| ((1 : UInt64) <<< UInt64.ofNat i))) do
    line 1 [offset, 1000, 5] (some (read offset.toNat 1000 5))
