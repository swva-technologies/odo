-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.Sha256
import tests.WordVectors

/-!
# SHA-256 vectors

Prints what the specification says of each step of the hash, for
`rust/odo-core-image`.  This file does not import the core.  Function 0 is `add`,
1 `round`, 2 `expand`, 3 `input`, 4 `blocks`, 5 `initial` and 6 `output`.  Two
32-bit words go in one 64-bit word, the first in its high half.
-/

open Odo.Spec.Sha256 WordVectors

/-- Two words in one. -/
def both (x y : UInt32) : UInt64 := UInt64.ofNat (x.toNat * 2 ^ 32 + y.toNat)

/-- The state whose pairs are these. -/
def stateOf (ae bf cg dh : UInt64) : State :=
  let first := fun p : UInt64 => UInt32.ofNat (p.toNat / 2 ^ 32)
  let second := fun p : UInt64 => UInt32.ofNat p.toNat
  ⟨first ae, first bf, first cg, first dh, second ae, second bf, second cg, second dh⟩

/-- The next word of a sequence that looks random. -/
def next (x : UInt64) : UInt64 :=
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 7)
  x ^^^ (x <<< 17)

/-- `n` words that look random. -/
def scattered (seed : UInt64) : Nat → List UInt64
  | 0 => []
  | n + 1 => seed :: scattered (next seed) n

/-- Prints the vectors of one set of words. -/
def step (words : List UInt64) (t : Nat) : IO Unit := do
  if let [p0, p1, p2, p3, p4, p5, p6, p7] := words then
    let s := stateOf p0 p1 p2 p3
    let half := if t % 2 = 0 then p4.toNat / 2 ^ 32 else p4.toNat
    let r := round s (constants.getD t 0) (.ofNat half)
    line 1 [p0, p1, p2, p3, .ofNat t, p4] (some (both r.a r.e).toNat)
    let sum := s.add (stateOf p4 p5 p6 p7)
    line 0 [p0, p4] (some (both sum.a sum.e).toNat)
    let w := schedule (fun i =>
      let p := (words.getD (i / 2) 0).toNat
      .ofNat (if i % 2 = 0 then p / 2 ^ 32 else p)) 18
    line 2 [p0, p1, p4, p5, p7] (some (both (w.getD 16 0) (w.getD 17 0)).toNat)
    line 6 [p0, p1, 0] (some (s.manifestWord 0).toNat)
    line 6 [p0, p1, 1] (some (s.manifestWord 2).toNat)

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for (seed, t) in (scattered 0x9e3779b97f4a7c15 1024).zipIdx do
    step (scattered seed 8) (t % 64)
  let simple := [0, 1, 0x80000000, 0x100000000, 0x8000000000000000, 0xffffffff, 0xffffffffffffffff]
  for x in simple do
    for y in simple do
      for i in List.range 8 do step ((List.replicate 8 x).set i y) i
  line 5 [0] (some (both initial.a initial.e).toNat)
  line 5 [1] (some (both initial.b initial.f).toNat)
  line 5 [2] (some (both initial.c initial.g).toNat)
  line 5 [3] (some (both initial.d initial.h).toNat)
  for length in List.range 200 do
    -- The message's bytes, and bytes past its end that are not its own.
    let words := scattered (0x123456789abcdef + .ofNat length) 32
    let byte := fun i => UInt8.ofNat ((words.getD (i / 8) 0).toNat / 2 ^ (8 * (7 - i % 8)))
    let padded := pad ((List.range length).map byte)
    line 4 [.ofNat length] (some (padded.length / 64))
    for i in List.range (padded.length / 8) do
      line 3 [words.getD i 0, .ofNat i, .ofNat length]
        (some (both (wordAt padded (8 * i)) (wordAt padded (8 * i + 4))).toNat)
  -- The longest messages the standard allows.
  for length in [2 ^ 32, 2 ^ 61 - 1, 2 ^ 61 - 8, 2 ^ 61 - 9] do
    line 4 [.ofNat length] (some (length / 64 + if length % 64 < 56 then 1 else 2))
