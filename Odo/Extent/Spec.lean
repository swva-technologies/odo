-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Manifest.Spec

/-!
# A disk that several machines share: specification

A machine's disk is one or more extents of a real disk, one after another.  So sector 0 of
the machine's is the first of its first extent, and what follows the last sector of an extent is
the first of the next.  `locate` says which sector of the real disk a sector of the machine's is,
that there is none past the end of its last extent, and none to write in an extent that is only
read.

A machine may have two such disks, its own and one for its firmware's variables, and each row of the
manifest says which of them it is of.

What serves the disk asks `locate` for each sector of each request, and touches no other.  The
manifest gives no sector that can be written to two machines, so `Odo.Spec.Extent.others_keep`
proves that whatever a machine writes, every other machine reads what it did before.  Several
machines may read one extent, a system that all of them start from, and `readOnly_keeps` proves
that it stays what it is whatever they do.
-/

namespace Odo.Spec.Extent

/-- Sectors of a real disk that follow one another. -/
structure Extent where
  /-- The first of them. -/
  first : Nat
  /-- How many there are. -/
  count : Nat
  /-- Whether they are only read. -/
  readOnly : Bool
  deriving DecidableEq, Repr

/-- The extent has this sector of the real disk. -/
def Extent.Has (e : Extent) (place : Nat) : Prop := e.first ≤ place ∧ place < e.first + e.count

/-- No sector is in both, or both are only read. -/
def Extent.Apart (a b : Extent) : Prop :=
  (a.readOnly = true ∧ b.readOnly = true) ∨
  a.first + a.count ≤ b.first ∨ b.first + b.count ≤ a.first

/-- How many sectors a disk of these extents has. -/
def capacity (extents : List Extent) : Nat := (extents.map (·.count)).sum

/-- The sector of the real disk that is this one of a disk of these extents, to write it or to read
it. -/
def locate (write : Bool) : List Extent → Nat → Option Nat
  | [], _ => none
  | e :: rest, sector =>
    if sector < e.count then if e.readOnly && write then none else some (e.first + sector)
    else locate write rest (sector - e.count)

/-! ## The machines at work -/

/-- What every sector of a real disk holds. -/
abbrev Content (α : Type) := Nat → α

/-- What a disk of these extents holds in a sector of its own. -/
def fetch {α : Type} (extents : List Extent) (content : Content α) (sector : Nat) : Option α :=
  (locate false extents sector).map content

/-- What the real disk holds after a sector of a disk of these extents was written, or was to be. -/
def store {α : Type} (extents : List Extent) (content : Content α) (sector : Nat) (value : α) :
    Content α :=
  match locate true extents sector with
  | none => content
  | some place => fun x => if x = place then value else content x

/-- What it holds after several were, one after the other. -/
def storeAll {α : Type} (extents : List Extent) (content : Content α) (writes : List (Nat × α)) :
    Content α :=
  writes.foldl (fun content w => store extents content w.1 w.2) content

/-! ## The disks that a manifest gives -/

/-- The extent that a row of the manifest gives. -/
def ofRow (e : Manifest.Extent) : Extent := ⟨e.first.toNat, e.count.toNat, e.readOnly⟩

/-- **A disk of machine `i`**: its extents, in the order of their rows.  It is the machine's own if
`use` is 0, and the one for its firmware's variables if that is 1. -/
def ofManifest (m : Manifest.Manifest) (i : Nat) (use : UInt64) : List Extent :=
  (m.extentsOf i use).map ofRow

/-- What a real disk holds after machines wrote sectors of their own, one after the other: each time
the machine, which of its disks, the sector there and the value. -/
def storeEach {α : Type} (m : Manifest.Manifest) (content : Content α)
    (writes : List (Nat × UInt64 × Nat × α)) : Content α :=
  writes.foldl (fun content w => store (ofManifest m w.1 w.2.1) content w.2.2.1 w.2.2.2) content

end Odo.Spec.Extent
