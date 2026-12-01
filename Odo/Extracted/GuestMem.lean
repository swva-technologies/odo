-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Odo/blob/main/LICENSE
-/

import Odo.Spec.GuestMem

/-!
# Guest-physical memory map: extracted model of `odo-core-guestmem`

An executable model of `rust/odo-core-guestmem/src/lib.rs`, following its
control flow step for step: `GuestMemMap::insert` checks overlap first and
capacity second, and answers the new region's index.  The model is executed
against `tests/fixtures/guestmem_conformance.txt` by the
`guestmem_conformance` executable, the same fixture the Rust crate's
`tests/conformance.rs` runs, so the two cannot drift apart unobserved.
-/

namespace Odo.Extracted.GuestMem

open Odo.Spec.GuestMem (Region)

/-- `GuestMemMap<N>`: `cap` is the const parameter `N`, `regions` the
occupied slots in order. -/
structure Map where
  /-- Capacity (`N`). -/
  cap : Nat
  /-- The occupied slots, in insertion order. -/
  regions : List Region
  deriving Repr

/-- `GuestMemMap::new`. -/
def Map.empty (cap : Nat) : Map := ⟨cap, []⟩

/-- `GuestMemMap::insert`: overlap check, then capacity, then append. -/
def insert (m : Map) (r : Region) : Except OdoError (Nat × Map) :=
  if m.regions.any (·.overlaps r) then .error .overlap
  else if m.regions.length ≥ m.cap then .error .capacityExhausted
  else .ok (m.regions.length, { m with regions := m.regions ++ [r] })

/-- `GuestMemMap::lookup`. -/
def lookup (m : Map) (a : Nat) : Option Nat :=
  m.regions.findIdx? (·.contains a)

end Odo.Extracted.GuestMem
