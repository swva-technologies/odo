-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Switch.Spec

/-!
# Whole switch vectors

Prints switches and where the frames that come in at their ports go, for `rust/odo-core-image`.
This file does not import the core.  A line is decimal numbers, the first of which says what the
rest are:

| First | Rest |
|---|---|
| 0 | a new switch: for each of its 4 ports its address, and a word whose bit `j` says that frames may flow to port `j` |
| 1 | a frame: the port it comes in at, its destination, its source, and the ports it goes out at, as such a word |
-/

open Odo.Spec.Switch

/-- Prints a line. -/
def say (numbers : List Nat) : IO Unit :=
  IO.println (" ".intercalate (numbers.map toString))

/-- Ports as the bits of a word. -/
def word (ports : List Nat) : Nat := ports.foldl (fun sum port => sum + 2 ^ port) 0

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  let addresses := [0x0100006f6402, 0x0200006f6402, 0x0300006f6402, 0xffffffffff02]
  -- Everybody's, a group's, and two that no port has.
  let others := [0xffffffffffff, 0x0100005e0001, 0x0400006f6402, 0]
  let mut seed : UInt64 := 1
  for round in List.range 40 do
    seed := seed * 6364136223846793005 + 1442695040888963407
    -- The first may reach everybody, and the second nobody.
    let drawn := if round = 0 then 0xffff else if round = 1 then 0 else (seed >>> 32).toNat
    let flows := fun i j => drawn.testBit (4 * i + j)
    let switch : Switch := ⟨addresses, flows⟩
    say (0 :: (addresses.zipIdx.flatMap fun (address, i) =>
      [address, word ((List.range 4).filter (flows i))]))
    for i in List.range 4 do
      for destination in addresses ++ others do
        for source in addresses ++ others do
          say [1, i, destination, source, word (switch.receivers i destination source)]
