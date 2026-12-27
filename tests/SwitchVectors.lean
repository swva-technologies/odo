-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Switch.Spec
import tests.WordVectors

/-!
# Switch vectors

Prints inputs and the specification's answers, for `rust/odo-core-image`.  This file does not
import the core.
-/

open Odo.Spec.Switch WordVectors

/-- What a switch of 64 ports does whose ports `i` and `j` have these addresses.  A word says of no
port past the last that frames may flow there. -/
def answer (flows i j own address destination source : UInt64) : Nat :=
  let i := min i.toNat 64
  let addresses := ((List.replicate 65 1).set i own.toNat).set j.toNat address.toNat
  let switch : Switch := ⟨addresses, fun _ j => j < 64 && flows.toNat.testBit j⟩
  (switch.delivers i j.toNat destination.toNat source.toNat).toNat

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  let (a, b) := (0x0100006f6402, 0x0200006f6402)
  let everyone := 0xffffffffffff
  for w in around [2, 0, 1, a, b, b, a] ++ around [1, 1, 0, b, a, everyone, b] do
    if let [flows, i, j, own, address, destination, source] := w then
      line 0 w (some (answer flows i j own address destination source))
  -- Every pair of ports, with frames that may flow to one of them alone.
  for i in List.range 66 do
    for j in List.range 66 do
      for bit in [j % 64, (j + 1) % 64] do
        let w := [2 ^ bit, i, j].map UInt64.ofNat ++ [a, b, b, a]
        if let [flows, i, j, own, address, destination, source] := w then
          line 0 w (some (answer flows i j own address destination source))
