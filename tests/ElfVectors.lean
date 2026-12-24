-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.Elf
import tests.WordVectors

/-!
# Program file vectors

Prints inputs of the core's two functions and the specification's answers, for
`rust/odo-core-image`.  This file does not import the core.  Function 0 is
`segments` and function 1 is `accept`, each with its words in the core's order.
-/

open Odo.Spec.Elf WordVectors

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  let header : List UInt64 :=
    [0x00010102464c457f, 0, 0x0000000100b70002, 64, 0x0038004000000000, 0x3000400000000003, 0x9000]
  for w in around header ++ around (header.set 0 0x03010102464c457f) do
    if let [a, b, c, d, e, f, length] := w then
      line 0 w (segments? ⟨a, b, c, d, e, f⟩ length)
  for count in List.range 20 do
    for off in [0, 1, 2] do
      let length := UInt64.ofNat (63 + 56 * count + off)
      let w := header.take 5 ++ [UInt64.ofNat count, length]
      if let [a, b, c, d, e, f, _] := w then
        line 0 w (segments? ⟨a, b, c, d, e, f⟩ length)
  for base in [[0x1000, 0x9000, 0x500000001, 0x40, 0x2000, 0x800, 0x1234],
      [0x3000, 0x5000, 0x400000001, 0x4800, 0x3000, 0x800, 0x1000],
      [0x1000, 0x5000, 0x600000001, 0, 0x7ffffffff000, 0, 0x1000]] do
    for w in around base do
      if let [lowest, length, kind, offset, address, fileBytes, bytes] := w then
        line 1 w ((accept lowest.toNat length.toNat ⟨kind, offset, address, fileBytes, bytes⟩).map
          Prod.snd)
