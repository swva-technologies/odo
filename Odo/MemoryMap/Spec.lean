-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Decode.Spec
import Odo.GuestMem.Spec

/-!
# The guest's address map: specification

`Odo.Spec.GuestMem` says what a region is and keeps regions disjoint.  Here
each region also has a use, and an access is resolved to the one region that
holds all of it, or refused.

Two questions are asked of the map.  `resolve` answers an access the guest's
instruction made: up to eight bytes, in a direction.  `resolveRam` answers a
buffer the guest named, of any length, which must be RAM.  Both are `locate`
and then a check of the use, so both inherit `locate_in_bounds`.

The arithmetic is on numbers, not machine words, so it cannot wrap; every sum
it forms is proved below 2^64 as well, so a core may form it in a machine word.
-/

namespace Odo.Spec.MemoryMap

open Odo.Spec.Decode (Width)
open Odo.Spec.GuestMem

/-- What a region of the guest's address space is for. -/
inductive Use where
  /-- RAM the guest reads and writes. -/
  | ram
  /-- Memory the guest may only read. -/
  | rom
  /-- The registers of the emulated device with this index. -/
  | device (index : Nat)
  deriving DecidableEq, Repr

/-- One region and its use. -/
structure Entry where
  /-- Where it is. -/
  region : Region
  /-- What it is for. -/
  use : Use
  deriving DecidableEq, Repr

/-- A guest's address map. -/
abbrev Map := List Entry

/-- What the map keeps: every region ends below 2^64, and no two overlap. -/
structure WellFormed (m : Map) : Prop where
  /-- No region reaches the end of the address space. -/
  inRange : ∀ e ∈ m, e.region.endAddr < wordLimit
  /-- Regions are pairwise disjoint. -/
  disjoint : Disjoint (m.map (·.region))

/-- Adds a region, refused as `Region.mk?` and `GuestMem.insert` refuse it. -/
def add (m : Map) (use : Use) (base : Ipa) (size : UInt64) : Except OdoError Map :=
  match Region.mk? base size with
  | .error e => .error e
  | .ok r =>
    match GuestMem.insert (m.map (·.region)) r with
    | .error e => .error e
    | .ok _ => .ok (m ++ [⟨r, use⟩])

/-- The end of the map's last region; 0 if it has none. -/
def limit (m : Map) : Nat :=
  match m.getLast? with
  | none => 0
  | some e => e.region.endAddr

/-- Adds a region above every one present, so that the map stays sorted and can
be searched by halves.  It adds what `add` adds (`append_eq_add`) and refuses
more: a region below the last one. -/
def append (m : Map) (use : Use) (base : Ipa) (size : UInt64) : Except OdoError Map :=
  match Region.mk? base size with
  | .error e => .error e
  | .ok r => if r.base.toNat < limit m then .error .overlap else .ok (m ++ [⟨r, use⟩])

/-- What `append` keeps. -/
structure Ordered (m : Map) : Prop where
  /-- Every region ends inside the address space and is a whole number of
  pages. -/
  regions : ∀ e ∈ m, e.region.endAddr < wordLimit ∧ e.region.size.toNat % pageSize = 0
  /-- Each region ends before any later one begins. -/
  ascending : m.Pairwise fun a b => a.region.endAddr ≤ b.region.base.toNat

/-- Where an access fell. -/
structure Place where
  /-- The position of its region in the map. -/
  index : Nat
  /-- Its distance from the region's base. -/
  offset : Nat
  deriving DecidableEq, Repr

/-- Why an access was refused. -/
inductive Refusal where
  /-- No region holds its first byte. -/
  | unmapped
  /-- It starts in a region and runs past that region's end. -/
  | straddles
  /-- The region's use does not allow it. -/
  | notAllowed
  /-- An access to a device register that is not aligned to its own width. -/
  | misaligned
  deriving DecidableEq, Repr

/-- The region holding all of `[a, a + length)`, and that region's entry. -/
def locate (m : Map) (a : Ipa) (length : Nat) : Except Refusal (Place × Entry) :=
  match m.findIdx? (·.region.contains a) with
  | none => .error .unmapped
  | some i =>
    match m[i]? with
    | none => .error .unmapped
    | some e =>
      if a.toNat + length ≤ e.region.endAddr then .ok (⟨i, a.toNat - e.region.base.toNat⟩, e)
      else .error .straddles

/-- Resolves an access the guest's instruction made. -/
def resolve (m : Map) (a : Ipa) (width : Width) (write : Bool) : Except Refusal Place :=
  match locate m a width.bytes with
  | .error e => .error e
  | .ok (p, e) =>
    match e.use with
    | .ram => .ok p
    | .rom => if write then .error .notAllowed else .ok p
    | .device _ => if p.offset % width.bytes = 0 then .ok p else .error .misaligned

/-- Resolves a buffer the guest named, which must lie in one region of RAM. -/
def resolveRam (m : Map) (a : Ipa) (length : Nat) : Except Refusal Place :=
  match locate m a length with
  | .error e => .error e
  | .ok (p, e) => if e.use = .ram then .ok p else .error .notAllowed

end Odo.Spec.MemoryMap
