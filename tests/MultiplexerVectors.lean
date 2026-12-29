-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Multiplexer.Spec
import tests.WordVectors

/-!
# Vectors for one terminal for many machines

Prints inputs of the core's functions and the specification's answers, for
`rust/odo-core-image`.  This file does not import the core.
-/

open Odo.Spec.Multiplexer WordVectors

/-- What is shown of a byte, as the core says it. -/
def cleaned (e : Escape) (b : UInt8) : Nat :=
  let (after, shown) := clean e b
  (match after with
    | .plain => 0
    | .begun => 1
    | .order => 2
    | .text => 3) +
  match shown with
    | .nothing => 0
    | .character c => 256 + 65536 * c.toNat
    | .ending => 512

/-- Where rows go, as the core says it. -/
def placed (focus stream : Nat) : Nat :=
  match place focus stream with
  | .whole => 0
  | .bottom => 1
  | .above => 2
  | .nowhere => 3

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  let bytes := (List.range 256).map UInt8.ofNat
  for (e, number) in [(Escape.plain, 0), (.begun, 1), (.order, 2), (.text, 3)] do
    for b in bytes do line 0 [number, b.toUInt64] (some (cleaned e b))
  for focus in List.range streams do
    for stream in List.range streams do
      line 1 [.ofNat focus, .ofNat stream] (some (placed focus stream))
    for machines in [0, 1, 2, 5, 9] do
      for b in bytes do
        let (after, to) := hear focus machines b
        line 2 [.ofNat focus, .ofNat machines, b.toUInt64] (some (after + 256 * to.getD 0))
