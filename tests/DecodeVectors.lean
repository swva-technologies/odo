-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.Decode

/-!
# Decode vectors

Prints syndromes and the specification's answer to each, one per line, for
`rust/odo-core-image` to replay against the linked core.  The answers come from
`Odo.Spec.Decode.decode` alone; this file does not import the core.

A line is thirteen decimal numbers: the syndrome, 1 if it decodes, then `write`,
`onGuestWalk`, `cacheMaintenance`, the status and its level, 1 if the access is
described, then its width in bytes, `signExtend`, `register`, `wide` and
`ordered`.  What is absent is 0.

The inputs are chosen, then adversarial: every exception class, every status
code, every single-bit change of three base syndromes, and pseudo-random words
from a fixed seed, half of them forced to be data aborts.
-/

open Odo.Spec.Decode

/-- A status as its position in `Status` and its level. -/
def statusColumns : Status → List Nat
  | .addressSize l => [0, l]
  | .translation l => [1, l]
  | .accessFlag l => [2, l]
  | .permission l => [3, l]
  | .externalAbort => [4, 0]
  | .externalAbortOnWalk l => [5, l]
  | .alignment => [6, 0]
  | .other => [7, 0]

/-- The columns after the syndrome. -/
def answerColumns : Option DataAbort → List Nat
  | none => List.replicate 12 0
  | some d =>
    [1, d.write.toNat, d.onGuestWalk.toNat, d.cacheMaintenance.toNat] ++ statusColumns d.status ++
      match d.access with
      | none => List.replicate 6 0
      | some a =>
        [1, a.width.bytes, a.signExtend.toNat, a.register, a.wide.toNat, a.ordered.toNat]

/-- One step of the SplitMix64 generator: the next state and its output. -/
def splitMix (state : UInt64) : UInt64 × UInt64 :=
  let s := state + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (s, z ^^^ (z >>> 31))

/-- A word with its exception class replaced by a data abort's. -/
def asDataAbort (w : UInt64) : UInt64 := (w &&& 0xffffffff03ffffff) ||| 0x90000000

/-- `n` pseudo-random words, every second one a data abort. -/
def randomWords (n : Nat) : List UInt64 := Id.run do
  let mut state : UInt64 := 0x0d0
  let mut words := []
  for i in [0:n] do
    let (s, w) := splitMix state
    state := s
    words := (if i % 2 = 0 then w else asDataAbort w) :: words
  return words

/-- Every input, chosen ones first. -/
def inputs : List UInt64 :=
  let bases : List UInt64 := [0x93c08006, 0x90000000, 0xffffffffffffffff]
  (List.range 64).flatMap (fun c => bases.map fun b =>
      (b &&& (0xffffffff03ffffff : UInt64)) ||| (UInt64.ofNat c <<< 26)) ++
    (List.range 64).flatMap (fun c => bases.map fun b =>
      asDataAbort ((b &&& (0xffffffffffffffc0 : UInt64)) ||| UInt64.ofNat c)) ++
    (List.range 64).flatMap (fun i => bases.map fun b => b ^^^ ((1 : UInt64) <<< UInt64.ofNat i)) ++
    randomWords 4096

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for esr in inputs do
    IO.println (" ".intercalate ((esr.toNat :: answerColumns (decode esr)).map toString))
