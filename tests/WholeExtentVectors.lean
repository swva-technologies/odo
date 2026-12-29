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
| 0 | a new disk and its machine: for each of its extents, the words of a row of the manifest that say which sectors it has and what may be done there |
| 1 | how many sectors the disk has |
| 2 | a sector, whether the disk has it and where it is read, and whether it may be written and where |
| 3 | a sector that the machine writes |
| 4 | the machine starts again |
-/

open Odo.Spec.Extent

/-- Prints a line. -/
def say (numbers : List Nat) : IO Unit :=
  IO.println (" ".intercalate (numbers.map toString))

/-- Prints where these sectors of a disk are after some were changed. -/
def places (extents : List Extent) (changed : Nat → Bool) (sectors : List Nat) : IO Unit := do
  for sector in sectors do
    let place := locate false (changed sector) extents sector
    let target := locate true false extents sector
    say [2, sector, place.isSome.toNat, place.getD 0, target.isSome.toNat, target.getD 0]

/-- Prints a disk, where its sectors `sectors` are, and that again after the machine wrote every
third of them and after it started again. -/
def disk (rows : List (Nat × Nat × Nat × Nat)) (sectors : List Nat) : IO Unit := do
  let extents := rows.map fun (first, count, access, changes) =>
    ofRow ⟨0, 0, .ofNat first, .ofNat count, 0, .ofNat access, .ofNat changes⟩
  say (0 :: rows.flatMap fun (first, count, access, changes) => [first, count, access, changes])
  say [1, capacity extents]
  places extents (fun _ => false) sectors
  let written := sectors.filter (· % 3 = 1)
  for sector in written do say [3, sector]
  places extents (written.foldl also fun _ => false) sectors
  say [4]
  places extents (fun _ => false) sectors

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  disk [] [0, 1, 2 ^ 64 - 1]
  disk [(0, 2 ^ 62, 0, 0)] [0, 1, 2 ^ 62 - 1, 2 ^ 62, 2 ^ 63, 2 ^ 64 - 1]
  disk [(2 ^ 62 - 1, 1, 1, 0), (0, 0, 0, 0), (7, 1, 2, 90)] [0, 1, 2, 3]
  let mut seed : UInt64 := 1
  let mut rows : List (Nat × Nat × Nat × Nat) := []
  for n in List.range 64 do
    let mut drawn : List Nat := []
    for _ in List.range 3 do
      seed := seed * 6364136223846793005 + 1442695040888963407
      drawn := (seed >>> 32).toNat :: drawn
    let [a, b, c] := drawn | continue
    let access := b / 40 % 3
    rows := (if n % 8 = 0 then [] else rows) ++ [(a, b % 40, access, if access = 2 then c else 0)]
    disk rows (List.range ((rows.map (·.2.1)).sum + 2))
