-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.SystemRegister
import tests.WordVectors

/-!
# System register vectors

Prints inputs of the core's two functions and the specification's answers, for
`rust/odo-core-image`.  This file does not import the core.  Function 0 is
`view`, with a register's `CRm` and `op2` in one word and the hardware's value;
1 is `classify`, with the syndrome.

The syndromes are both corners of every rule and each change of one of their
bits, so every rule is met at its edge and just outside it.
-/

open Odo.Spec.SystemRegister WordVectors

/-- The word the core answers with. -/
def answerWord (esr : UInt64) : Nat :=
  let a := Access.ofSyndrome esr
  let kind := match classify a.encoding a.read with
    | .undefined => 0
    | .zero => 1
    | .identification => 2
    | .timer .count => 4
    | .timer .remaining => 5
    | .timer .control => 6
    | .timer .compare => 7
  a.register + a.read.toNat * 2 ^ 5 + kind * 2 ^ 8 + (a.encoding.crm * 8 + a.encoding.op2) * 2 ^ 16

/-- The syndrome of an access to an encoding. -/
def syndromeOf (e : Encoding) : UInt64 :=
  UInt64.ofNat (0x62000000 + e.op0 * 2 ^ 20 + e.op2 * 2 ^ 17 + e.op1 * 2 ^ 14 + e.crn * 2 ^ 10 +
    3 * 2 ^ 5 + e.crm * 2)

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for id in List.range 128 do
    for hardware in ([0, 0xffffffffffffffff, 0x1100000010111112] : List UInt64) do
      line 0 [UInt64.ofNat id, hardware] (some (view (id / 8, id % 8) hardware.toNat))
  for w in around [0x20, 0x1100000010111112] do
    if let [id, hardware] := w then
      line 0 w (some (view (id.toNat / 8, id.toNat % 8) hardware.toNat))
  for r in rules do
    for e in [r.low, r.high] do
      let esr := syndromeOf e
      for near in esr :: (List.range 64).map fun i => esr ^^^ ((1 : UInt64) <<< UInt64.ofNat i) do
        line 1 [near] (some (answerWord near))
        line 1 [near ^^^ 1] (some (answerWord (near ^^^ 1)))
