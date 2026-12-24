-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.Power

/-!
# Whole power call vectors

Prints guests whose processors make one call after another, and the
specification's answers, for `rust/odo-core-image`.  This file does not import
the core.  A line is decimal numbers, the first of which says what it is:

* `0 COUNT`: a guest starts with that many processors, the first of them on;
* `1 CALLER X0 X1 X2 X3 OUTCOME A B C`: a call, its outcome's position in
  `Outcome`, and the outcome's fields, or zeros;
* `2 I`: processor `i` has run its first instruction;
* `3 I`: an interrupt ended processor `i`'s suspension.

The guest's RAM is 64 KiB at 1 GiB.
-/

open Odo Odo.Spec Odo.Spec.Power

/-- The guest's RAM. -/
def ram : MemoryMap.Map := [⟨⟨⟨0x40000000⟩, 0x10000⟩, .ram⟩]

/-- Prints a line. -/
def say (columns : List Nat) : IO Unit := IO.println (" ".intercalate (columns.map toString))

/-- An outcome's columns. -/
def columns : Outcome → List Nat
  | .answer value => [0, value.toNat, 0, 0]
  | .start target entry context => [1, target, entry.toNat, context.toNat]
  | .suspend => [2, 0, 0, 0]
  | .stop => [3, 0, 0, 0]
  | .shutdown => [4, 0, 0, 0]
  | .reset => [5, 0, 0, 0]

/-- Prints a call and gives the states after it. -/
def call (s : State) (caller : Nat) (c : Call) : IO State := do
  let (after, outcome) := step ram s caller c
  say ([1, caller, c.x0.toNat, c.x1.toNat, c.x2.toNat, c.x3.toNat] ++ columns outcome)
  return after

/-- The next number of a fixed sequence that looks random. -/
def next (seed : UInt64) : UInt64 := seed * 6364136223846793005 + 1442695040888963407

/-- One of a list, chosen by some bits of the seed. -/
def pick (seed : UInt64) (shift : UInt64) (among : List UInt64) : UInt64 :=
  among.getD ((seed >>> shift) % .ofNat among.length).toNat 0

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for count in [1, 2, 4, 32] do
    let start : State := .on :: List.replicate (count - 1) .off
    say [0, count]
    let mut s := start
    let mut seed : UInt64 := .ofNat count
    for _ in List.range 1500 do
      seed := next seed
      let who := (seed >>> 33).toNat % count
      let target := pick seed 40 ((List.range (count + 1)).map UInt64.ofNat ++ [0xffffffff00000001])
      match (seed >>> 60).toNat with
      | 0 | 1 | 2 =>
        say [2, who]
        s := arrived s who
      | 3 | 4 =>
        say [3, who]
        s := woken s who
      | _ =>
        let id := pick seed 20 [0x84000003, 0xc4000003, 0xc4000003, 0xc4000003, 0xffffffffc4000003,
          0x84000002, 0x84000001, 0xc4000001, 0x84000004, 0xc4000004, 0x8400000a, 0x84000000, 0]
        let entry := pick seed 48 [0x40000000, 0x4000fffc, 0x40000100, 0x40000002, 0x40010000,
          0xffffffff40000004]
        s ← call s who ⟨id, target, if id % 8 = 4 then 0 else entry, seed⟩
      -- What the guest can see of every processor.
      if (seed >>> 56) % 8 = 0 then
        for i in List.range count do
          s ← call s who ⟨0xc4000004, .ofNat i, 0, 0⟩
    -- Each of these leaves every processor off.
    for id in [0x84000008, 0x84000009] do
      s ← call start 0 ⟨id, 0, 0, 0⟩
      say [0, count]
      s := start
