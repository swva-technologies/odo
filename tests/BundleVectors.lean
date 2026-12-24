-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.Bundle
import tests.WordVectors

/-!
# Boot bundle vectors

Prints inputs of the core's two functions and the specification's answers, for
`rust/odo-core-image`.  This file does not import the core.  Function 0 is
`items` and function 1 is `accept`, each with its words in the core's order.
-/

open Odo.Spec.Bundle WordVectors

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for w in around [0x314c444e424f444f, 2, 0x3000, 0, 0x3000] do
    if let [magic, count, total, reserved, length] := w then
      line 0 w (items? ⟨magic, count, total, reserved⟩ length)
  for count in [1, 2, 127, 255, 256, 257] do
    for off in [0, 1, 2] do
      let total := UInt64.ofNat (31 + 32 * count + off)
      line 0 [0x314c444e424f444f, UInt64.ofNat count, total, 0, 0x4000]
        (items? ⟨0x314c444e424f444f, UInt64.ofNat count, total, 0⟩ 0x4000)
  for base in [[0x60, 0x9000, 1, 0x1000, 0x1234, 0], [0x3000, 0x3001, 2, 0x3000, 1, 0],
      [0, 0xffffffffffffffff, 3, 0xfffffffffffff000, 0xfff, 0]] do
    for w in around base do
      if let [lowest, total, kind, offset, length, reserved] := w then
        line 1 w ((accept lowest.toNat total.toNat ⟨kind, offset, length, reserved⟩).map
          Item.endOffset)
