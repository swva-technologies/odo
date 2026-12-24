-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.Exception
import tests.WordVectors

/-!
# Exception vectors

Prints inputs of the core's three functions and the specification's answers, for
`rust/odo-core-image`.  This file does not import the core.  Function 0 is
`vector`, 1 is `syndrome` and 2 is `status`, each with its words in the core's
order.
-/

open Odo.Spec.Exception WordVectors

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for base in [[0x5, 0xffff800080010800], [0x4, 0x800], [0, 0], [0x10, 0xfffffffffffff800]] do
    for w in around base do
      if let [status, table] := w then line 0 w (some (vector status table))
  -- Every exception class, from each kind of origin, with chosen bits below it.
  for (reason, code) in [(Reason.undefined, (0 : UInt64)), (.abort, 1), (.debug, 2)] do
    for esr in (List.range 64).flatMap fun c =>
        ([0, 0x2000046, 0x3c08147, 0xffffffff03ffffff] : List UInt64).map
          (· ||| UInt64.ofNat c <<< 26) do
      for status in ([0, 4, 5, 0x10, 0x600003c5] : List UInt64) do
        let far := if reportsAddress reason esr then 2 ^ 32 else 0
        line 1 [code, esr, status]
          (some ((syndrome reason esr (.ofStatus status)).value + far))
  for base in [[0x600003c5, 0x34f4d91d], [0xffffffffffffffff, 0x100000800000], [0, 0]] do
    for w in around base do
      if let [old, control] := w then line 2 w (some (status old control))
