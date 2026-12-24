-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Prelude

/-!
# Program files: specification

Which ELF files Odo's initialiser loads, and what it takes from one.  The
subset is what `rust/odo-rt/component.ld` produces: a 64-bit little-endian
AArch64 executable whose program headers follow the file header, each a
loadable segment on its own pages, in ascending order of address.  Anything
else is refused, never repaired.

`scan_sound` is what a loader relies on: every segment's bytes are in the file,
its memory is in the user half of the address space, no two segments share a
page, and none is both writable and executable.

Not checked: the entry point.  A wrong one faults when the program starts, in
that program alone.
-/

namespace Odo.Spec.Elf

/-- The first address past those a program may use. -/
def addressLimit : Nat := 2 ^ 47

/-- The most segments a program may have. -/
def maxSegments : Nat := 16

/-- The words of the file header that are read, by their byte offset. -/
structure Header where
  /-- Offset 0: magic number, class, byte order, version, and a system: 0, or 3
  where the linker met a GNU extension.  Both load alike. -/
  identity : UInt64
  /-- Offset 8: padding. -/
  padding : UInt64
  /-- Offset 16: type, machine and version. -/
  machine : UInt64
  /-- Offset 32: where the program headers are. -/
  table : UInt64
  /-- Offset 48: flags, and the sizes of the two kinds of header. -/
  sizes : UInt64
  /-- Offset 56: the number of program headers in bits 15:0. -/
  counts : UInt64
  deriving DecidableEq, Repr

/-- The number of segments, if the header is one that is loaded and the
program headers are in a file of `length` bytes. -/
def segments? (h : Header) (length : UInt64) : Option Nat :=
  let count := h.counts.toNat % 2 ^ 16
  if (h.identity = 0x00010102464c457f ∨ h.identity = 0x03010102464c457f) ∧ h.padding = 0 ∧
      h.machine = 0x0000000100b70002 ∧
      h.table = 64 ∧ h.sizes = 0x0038004000000000 ∧
      0 < count ∧ count ≤ maxSegments ∧ 64 + 56 * count ≤ length.toNat then
    some count
  else none

/-- The words of a program header that are read, by their byte offset. -/
structure ProgramHeader where
  /-- Offset 0: type in bits 31:0, permissions in bits 34:32. -/
  kind : UInt64
  /-- Offset 8: where the segment's bytes are in the file. -/
  offset : UInt64
  /-- Offset 16: the segment's address. -/
  address : UInt64
  /-- Offset 32: how many bytes the file holds. -/
  fileBytes : UInt64
  /-- Offset 40: how many bytes of memory it fills; the rest are zero. -/
  bytes : UInt64
  deriving DecidableEq, Repr

/-- What a program may do with a segment's memory. -/
inductive Permission where
  /-- Read. -/
  | read
  /-- Read and execute. -/
  | execute
  /-- Read and write. -/
  | write
  deriving DecidableEq, Repr

/-- A loadable segment's permission; no value stands for writable and
executable. -/
def permission? (kind : UInt64) : Option Permission :=
  if kind = 0x400000001 then some .read
  else if kind = 0x500000001 then some .execute
  else if kind = 0x600000001 then some .write
  else none

/-- A segment to load. -/
structure Segment where
  /-- What the program may do with it. -/
  permission : Permission
  /-- Where its bytes are in the file. -/
  offset : Nat
  /-- Its first address. -/
  address : Nat
  /-- How many bytes the file holds. -/
  fileBytes : Nat
  /-- How many bytes of memory it fills. -/
  bytes : Nat
  deriving DecidableEq, Repr

/-- `n` rounded up to a page. -/
def pageUp (n : Nat) : Nat := (n + (pageSize - 1)) / pageSize * pageSize

/-- One past the last page the segment touches. -/
def Segment.pagesEnd (s : Segment) : Nat := pageUp (s.address + s.bytes)

/-- What makes a segment safe to load from a file of `length` bytes. -/
structure Segment.Loadable (s : Segment) (length : Nat) : Prop where
  /-- Its bytes are in the file. -/
  inFile : s.offset + s.fileBytes ≤ length
  /-- Its bytes fit its memory. -/
  fits : s.fileBytes ≤ s.bytes
  /-- It has memory. -/
  nonempty : 0 < s.bytes
  /-- It starts a page. -/
  aligned : s.address % pageSize = 0
  /-- Its pages are ones a program may use. -/
  inRange : s.pagesEnd ≤ addressLimit

/-- Accepts one program header.  `lowest` is the first address not taken by an
earlier segment; the answer has the one for the next. -/
def accept (lowest length : Nat) (h : ProgramHeader) : Option (Segment × Nat) :=
  match permission? h.kind with
  | none => none
  | some permission =>
    if h.address.toNat % pageSize = 0 ∧ lowest ≤ h.address.toNat ∧ 0 < h.bytes.toNat ∧
        h.address.toNat + h.bytes.toNat ≤ addressLimit ∧ h.fileBytes.toNat ≤ h.bytes.toNat ∧
        h.offset.toNat + h.fileBytes.toNat ≤ length then
      let s : Segment := ⟨permission, h.offset.toNat, h.address.toNat, h.fileBytes.toNat,
        h.bytes.toNat⟩
      some (s, s.pagesEnd)
    else none

/-- Accepts every program header in turn, or refuses the file. -/
def scan (length : Nat) : Nat → List ProgramHeader → Option (List Segment)
  | _, [] => some []
  | lowest, h :: rest =>
    match accept lowest length h with
    | none => none
    | some (s, next) => (scan length next rest).map (s :: ·)

/-- The first address a segment may have: page 0 stays unmapped. -/
def firstAddress : Nat := pageSize

/-- Rounding up does not go below. -/
theorem le_pageUp (n : Nat) : n ≤ pageUp n := by
  simp only [pageUp, pageSize]; omega

/-- Rounding up does not pass a page boundary. -/
theorem pageUp_le_limit {n : Nat} (h : n ≤ addressLimit) : pageUp n ≤ addressLimit := by
  simp only [pageUp, pageSize, addressLimit] at *; omega

/-- An accepted segment is safe to load and starts past the earlier ones. -/
theorem accept_sound {lowest length next : Nat} {h : ProgramHeader} {s : Segment}
    (ha : accept lowest length h = some (s, next)) :
    s.Loadable length ∧ lowest ≤ s.address ∧ next = s.pagesEnd := by
  unfold accept at ha
  split at ha
  · cases ha
  · split at ha
    · rename_i hc
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
      cases ha
      exact ⟨⟨h6, h5, h3, h1, pageUp_le_limit h4⟩, h2, rfl⟩
    · cases ha

/-- **Soundness.**  Every segment of an accepted file is safe to load and lies
at or above `lowest`, and each ends, in whole pages, before any later one
begins. -/
theorem scan_sound {length : Nat} {hs : List ProgramHeader} {lowest : Nat} {ss : List Segment}
    (h : scan length lowest hs = some ss) :
    (∀ s ∈ ss, s.Loadable length ∧ lowest ≤ s.address) ∧
      ss.Pairwise fun a b => a.pagesEnd ≤ b.address := by
  induction hs generalizing lowest ss with
  | nil => cases h; exact ⟨fun _ hs => (nomatch hs), List.Pairwise.nil⟩
  | cons p rest ih =>
    unfold scan at h
    split at h
    · cases h
    · rename_i s next ha
      obtain ⟨hl, hlow, rfl⟩ := accept_sound ha
      obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hall, hpair⟩ := ih ht
      have hup : s.address ≤ s.pagesEnd :=
        Nat.le_trans (Nat.le_add_right _ _) (le_pageUp _)
      refine ⟨?_, List.pairwise_cons.mpr ⟨fun b hb => (hall b hb).2, hpair⟩⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨hl, hlow⟩
      · exact ⟨(hall b hb).1, Nat.le_trans hlow (Nat.le_trans hup (hall b hb).2)⟩

/-- No address is on a page of two segments of an accepted file. -/
theorem scan_pages_disjoint {length : Nat} {hs : List ProgramHeader} {lowest : Nat}
    {ss : List Segment} (h : scan length lowest hs = some ss) :
    ss.Pairwise fun a b => ∀ x, ¬ (a.address ≤ x ∧ x < a.pagesEnd ∧
      b.address ≤ x ∧ x < b.pagesEnd) :=
  (scan_sound h).2.imp fun hab x hx => by omega

/-- The program headers of an accepted file header are in the file. -/
theorem segments?_in_file {h : Header} {length : UInt64} {n : Nat}
    (hn : segments? h length = some n) :
    0 < n ∧ n ≤ maxSegments ∧ 64 + 56 * n ≤ length.toNat := by
  unfold segments? at hn
  simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hn
  obtain ⟨⟨_, _, _, _, _, h1, h2, h3⟩, rfl⟩ := hn
  exact ⟨h1, h2, h3⟩

end Odo.Spec.Elf
