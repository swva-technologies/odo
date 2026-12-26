-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Console.Spec
import tests.WordVectors

/-!
# Console vectors

Prints inputs of the core's two functions and the specification's answers, for
`rust/odo-core-image`.  This file does not import the core.  Function 0 is `write`, whose
answer is 256 and the byte, and 1 is `read`.
-/

open Odo.Spec.Console WordVectors

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for w in around [0, 0x141] ++ around [0x18, 0xffffffffffffff80] do
    if let [offset, value] := w then
      line 0 w ((write offset.toNat value.toNat).map (256 + ·))
  -- Every offset of the page, and those with one bit more.
  for offset in (List.range 0x1002).map UInt64.ofNat ++
      (List.range 64).flatMap (fun i =>
        ([0, 0x18, 0xfe4, 0xffc] : List UInt64).map (· ||| ((1 : UInt64) <<< UInt64.ofNat i))) do
    line 1 [offset] (some (read offset.toNat))
