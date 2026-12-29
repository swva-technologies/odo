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

Several machines may read one extent, a system that all of them start from.  A machine that is to
write there too has `changes`: as many sectors of its own, where what it writes goes.  What it wrote
is found there until it starts again, and then the disk is the system as it was.  Which sectors it
wrote is kept in memory alone, so if that is lost the machine starts from the system too.

A machine may have two such disks, its own and one for its firmware's variables, and each row of the
manifest says which of them it is of.

What serves the disk asks `locate` for each sector of each request, and touches no other.  The
manifest gives no sector that is written for one machine to another, so
`Odo.Spec.Extent.others_keep` proves that whatever a machine does, every other machine reads what it
did before, and `shared_keeps` that a system stays what it is.
-/

namespace Odo.Spec.Extent

/-- What a machine may do with an extent. -/
inductive Access where
  /-- It writes there. -/
  | written
  /-- It only reads. -/
  | readOnly
  /-- What it writes goes to as many sectors from this one on, until it starts again. -/
  | fresh (changes : Nat)
  deriving DecidableEq, Repr

/-- Sectors of a real disk that follow one another. -/
structure Extent where
  /-- The first of them. -/
  first : Nat
  /-- How many there are. -/
  count : Nat
  /-- What the machine may do with them. -/
  access : Access
  deriving DecidableEq, Repr

/-- The extent has this sector of the real disk. -/
def Extent.Has (e : Extent) (place : Nat) : Prop := e.first ≤ place ∧ place < e.first + e.count

/-- What is written for the extent may be in this sector of the real disk. -/
def Extent.Writes (e : Extent) (place : Nat) : Prop :=
  match e.access with
  | .written => e.Has place
  | .readOnly => False
  | .fresh changes => changes ≤ place ∧ place < changes + e.count

/-- No sector that is written for one of them is read or written for the other. -/
def Extent.Apart (a b : Extent) : Prop :=
  ∀ place, (a.Writes place → ¬ b.Has place ∧ ¬ b.Writes place) ∧ (b.Writes place → ¬ a.Has place)

/-- Changes are kept outside the extent that they change. -/
def Extent.Kept (e : Extent) : Prop :=
  e.access ≠ .written → ∀ place, e.Writes place → ¬ e.Has place

/-- How many sectors a disk of these extents has. -/
def capacity (extents : List Extent) : Nat := (extents.map (·.count)).sum

/-- The extent that has a sector of a disk of these extents, and its number there. -/
def find : List Extent → Nat → Option (Extent × Nat)
  | [], _ => none
  | e :: rest, sector => if sector < e.count then some (e, sector) else find rest (sector - e.count)

/-- The sector of the real disk that is sector `number` of the extent, to write it or to read it.
`changed` says whether the machine wrote it since it started. -/
def Extent.place (e : Extent) (write changed : Bool) (number : Nat) : Option Nat :=
  match e.access with
  | .written => some (e.first + number)
  | .readOnly => if write then none else some (e.first + number)
  | .fresh changes => some ((if write || changed then changes else e.first) + number)

/-- The sector of the real disk that is this one of a disk of these extents. -/
def locate (write changed : Bool) (extents : List Extent) (sector : Nat) : Option Nat :=
  (find extents sector).bind fun x => x.1.place write changed x.2

/-! ## A machine at work -/

/-- What every sector of a real disk holds. -/
abbrev Content (α : Type) := Nat → α

/-- What a disk of these extents holds in a sector of its own, if the machine wrote these. -/
def fetch {α : Type} (extents : List Extent) (content : Content α) (changed : Nat → Bool)
    (sector : Nat) : Option α :=
  (locate false (changed sector) extents sector).map content

/-- What the real disk holds after a sector of a disk of these extents was written, or was to be. -/
def store {α : Type} (extents : List Extent) (content : Content α) (sector : Nat) (value : α) :
    Content α :=
  match locate true false extents sector with
  | none => content
  | some place => fun x => if x = place then value else content x

/-- The sectors that a machine changed, and this one too. -/
def also (changed : Nat → Bool) (sector : Nat) : Nat → Bool := fun x => x == sector || changed x

/-! ## The disks that a manifest gives -/

/-- The extent that a row of the manifest gives. -/
def ofRow (e : Manifest.Extent) : Extent :=
  ⟨e.first.toNat, e.count.toNat,
    if e.access = 0 then .written else if e.access = 2 then .fresh e.changes.toNat else .readOnly⟩

/-- **A disk of machine `i`**: its extents, in the order of their rows.  It is the machine's own if
`use` is 0, and the one for its firmware's variables if that is 1. -/
def ofManifest (m : Manifest.Manifest) (i : Nat) (use : UInt64) : List Extent :=
  (m.extentsOf i use).map ofRow

/-! ## All machines of a disk at work -/

/-- A real disk, and what each machine changed since it started. -/
structure State (α : Type) where
  /-- What the real disk holds. -/
  content : Content α
  /-- Whether a machine changed a sector of this disk of its own. -/
  changed : Nat → UInt64 → Nat → Bool

/-- What happens to a real disk. -/
inductive Event (α : Type) where
  /-- A machine writes a sector of a disk of its own. -/
  | write (machine : Nat) (use : UInt64) (sector : Nat) (value : α)
  /-- A machine starts, for the first time or again. -/
  | start (machine : Nat)

/-- What is so after it happened. -/
def step {α : Type} (m : Manifest.Manifest) (s : State α) : Event α → State α
  | .write i use sector value =>
    ⟨store (ofManifest m i use) s.content sector value,
      fun j other =>
        if j = i ∧ other = use then also (s.changed i use) sector else s.changed j other⟩
  | .start i => ⟨s.content, fun j other => if j = i then fun _ => false else s.changed j other⟩

/-- What is so after all of these. -/
def run {α : Type} (m : Manifest.Manifest) (s : State α) (events : List (Event α)) : State α :=
  events.foldl (step m) s

/-- What machine `i` finds in a sector of a disk of its own. -/
def read {α : Type} (m : Manifest.Manifest) (s : State α) (i : Nat) (use : UInt64)
    (sector : Nat) : Option α :=
  fetch (ofManifest m i use) s.content (s.changed i use) sector

end Odo.Spec.Extent
