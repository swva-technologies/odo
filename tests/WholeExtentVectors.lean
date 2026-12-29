-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Extent.Spec

/-!
# Whole disks

Prints disks made of extents and where their sectors are, for `rust/odo-core-image`, which asks the
whole Rust face of the core.  A line is numbers:

| First | Rest |
|---|---|
| 0 | a new disk: for each of its extents, the first sector, how many there are and whether they are only read |
| 1 | how many sectors the disk has |
| 2 | a sector, whether the disk has it, whether it may be written, and its place |
-/

open Odo.Spec.Extent

/-- Prints a line. -/
def say (numbers : List Nat) : IO Unit :=
  IO.println (" ".intercalate (numbers.map toString))

/-- Prints a disk, and where its sectors `sectors` are. -/
def disk (extents : List Extent) (sectors : List Nat) : IO Unit := do
  say (0 :: extents.flatMap fun e => [e.first, e.count, e.readOnly.toNat])
  say [1, capacity extents]
  for sector in sectors do
    let place := locate false extents sector
    say [2, sector, place.isSome.toNat, (locate true extents sector).isSome.toNat, place.getD 0]

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  disk [] [0, 1, 2 ^ 64 - 1]
  disk [⟨0, 2 ^ 62, false⟩] [0, 1, 2 ^ 62 - 1, 2 ^ 62, 2 ^ 63, 2 ^ 64 - 1]
  disk [⟨2 ^ 62 - 1, 1, true⟩, ⟨0, 0, false⟩, ⟨7, 1, false⟩] [0, 1, 2, 3]
  let mut seed : UInt64 := 1
  let mut extents : List Extent := []
  for n in List.range 64 do
    let mut drawn : List Nat := []
    for _ in List.range 2 do
      seed := seed * 6364136223846793005 + 1442695040888963407
      drawn := (seed >>> 32).toNat :: drawn
    let [a, b] := drawn | continue
    extents := (if n % 8 = 0 then [] else extents) ++ [⟨a, b % 40, b / 40 % 3 = 0⟩]
    disk extents (List.range (capacity extents + 2))
