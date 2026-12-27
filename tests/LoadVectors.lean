-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Decode.Spec
import tests.WordVectors

/-!
# Load vectors

Prints inputs of the core's `loaded` and the specification's answers, for
`rust/odo-core-image`.  This file does not import the core.  The words are the function's
number, 1, then the width as its two-bit size, whether the load is sign-extended, whether
the register is used at 64 bits, and what the device answers.
-/

open Odo.Spec.Decode WordVectors

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  let ones := (List.range 64).map fun i => (1 : UInt64) <<< UInt64.ofNat i
  let values := edges ++ ones ++ ones.map (· - 1) ++ ones.map (0 - ·) ++
    [0x7f80, 0x80ff, 0xfedcba9876543210, 0x0123456789abcdef]
  for size in List.range 4 do
    for signed in [false, true] do
      for wide in [false, true] do
        for value in values do
          line 1 [.ofNat size, .ofNat signed.toNat, .ofNat wide.toNat, value]
            (some (Access.loaded ⟨.ofSas size, signed, 0, wide, false⟩ value).toNat)
