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
# The boot bundle: specification

One file holds everything Odo starts from: the images of its components, the
guests' images and the manifest.  `scripts/make_bundle.py` writes it on the build
machine and the initialiser reads it on the target, so nothing about it is
taken on trust.

All numbers are 64-bit and little-endian.

| Offset | Content |
|---|---|
| 0 | the magic number, `ODOBNDL1` |
| 8 | the number of items |
| 16 | the bundle's length in bytes |
| 24 | 0 |
| 32 + 32·i | item `i`: its kind, its offset, its length, and 0 |

Each item starts on a page, after the table and after the item before it.
`scan_sound` proves that the items of an accepted bundle lie inside it and
share no byte with each other or with the table.
-/

namespace Odo.Spec.Bundle

/-- The most items a bundle may hold. -/
def maxItems : Nat := 256

/-- The first four words. -/
structure Header where
  /-- Offset 0. -/
  magic : UInt64
  /-- Offset 8. -/
  count : UInt64
  /-- Offset 16. -/
  total : UInt64
  /-- Offset 24. -/
  reserved : UInt64
  deriving DecidableEq, Repr

/-- One past the last byte of a table of `count` items. -/
def tableEnd (count : Nat) : Nat := 32 + 32 * count

/-- The number of items, if the bundle is all there: `length` is the number of
bytes the reader has. -/
def items? (h : Header) (length : UInt64) : Option Nat :=
  if h.magic = 0x314c444e424f444f ∧ h.reserved = 0 ∧ 0 < h.count.toNat ∧
      h.count.toNat ≤ maxItems ∧ tableEnd h.count.toNat ≤ h.total.toNat ∧
      h.total.toNat ≤ length.toNat then
    some h.count.toNat
  else none

/-- What an item is. -/
inductive Kind where
  /-- A program of Odo's own, as an ELF file. -/
  | component
  /-- A file a guest starts from. -/
  | guest
  /-- The system's description. -/
  | manifest
  deriving DecidableEq, Repr

/-- The kind a number stands for. -/
def kind? (w : UInt64) : Option Kind :=
  if w = 1 then some .component
  else if w = 2 then some .guest
  else if w = 3 then some .manifest
  else none

/-- One line of the table. -/
structure Entry where
  /-- Offset 0. -/
  kind : UInt64
  /-- Offset 8. -/
  offset : UInt64
  /-- Offset 16. -/
  length : UInt64
  /-- Offset 24. -/
  reserved : UInt64
  deriving DecidableEq, Repr

/-- An item of the bundle. -/
structure Item where
  /-- What it is. -/
  kind : Kind
  /-- Its first byte. -/
  offset : Nat
  /-- Its length in bytes. -/
  length : Nat
  deriving DecidableEq, Repr

/-- One past the item's last byte. -/
def Item.endOffset (i : Item) : Nat := i.offset + i.length

/-- Accepts one line.  `lowest` is one past the last byte already taken. -/
def accept (lowest total : Nat) (e : Entry) : Option Item :=
  match kind? e.kind with
  | none => none
  | some kind =>
    if e.reserved = 0 ∧ e.offset.toNat % pageSize = 0 ∧ lowest ≤ e.offset.toNat ∧
        0 < e.length.toNat ∧ e.offset.toNat + e.length.toNat ≤ total then
      some ⟨kind, e.offset.toNat, e.length.toNat⟩
    else none

/-- Accepts every line in turn, or refuses the bundle. -/
def scan (total : Nat) : Nat → List Entry → Option (List Item)
  | _, [] => some []
  | lowest, e :: rest =>
    match accept lowest total e with
    | none => none
    | some i => (scan total i.endOffset rest).map (i :: ·)

/-- An accepted item is not empty, starts a page past what was taken, and ends
inside the bundle. -/
theorem accept_sound {lowest total : Nat} {e : Entry} {i : Item}
    (h : accept lowest total e = some i) :
    lowest ≤ i.offset ∧ 0 < i.length ∧ i.endOffset ≤ total ∧ i.offset % pageSize = 0 := by
  unfold accept at h
  split at h
  · cases h
  · split at h
    · rename_i hc
      obtain ⟨_, h2, h3, h4, h5⟩ := hc
      cases h
      exact ⟨h3, h4, h5, h2⟩
    · cases h

/-- **Soundness.**  Every item of an accepted bundle lies inside it, past
`lowest`, and each ends before any later one begins. -/
theorem scan_sound {total : Nat} {es : List Entry} {lowest : Nat} {is : List Item}
    (h : scan total lowest es = some is) :
    (∀ i ∈ is, lowest ≤ i.offset ∧ 0 < i.length ∧ i.endOffset ≤ total ∧
        i.offset % pageSize = 0) ∧
      is.Pairwise fun a b => a.endOffset ≤ b.offset := by
  induction es generalizing lowest is with
  | nil => cases h; exact ⟨fun _ hi => (nomatch hi), List.Pairwise.nil⟩
  | cons e rest ih =>
    unfold scan at h
    split at h
    · cases h
    · rename_i i ha
      have hi := accept_sound ha
      obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hall, hpair⟩ := ih ht
      refine ⟨?_, List.pairwise_cons.mpr ⟨fun b hb => (hall b hb).1, hpair⟩⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hi
      · have hlow : lowest ≤ b.offset :=
          Nat.le_trans hi.1 (Nat.le_trans (Nat.le_add_right _ _) (hall b hb).1)
        exact ⟨hlow, (hall b hb).2⟩

/-- A bundle whose reader has fewer bytes than it says it holds is refused. -/
theorem items?_truncated {h : Header} {length : UInt64} (ht : length.toNat < h.total.toNat) :
    items? h length = none := by
  unfold items?
  rw [ite_eq_right]
  rintro ⟨_, _, _, _, _, h6⟩
  omega

/-- The table of an accepted bundle is inside it. -/
theorem items?_table_inside {h : Header} {length : UInt64} {n : Nat}
    (hn : items? h length = some n) :
    0 < n ∧ n ≤ maxItems ∧ tableEnd n ≤ h.total.toNat ∧ h.total.toNat ≤ length.toNat := by
  unfold items? at hn
  simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hn
  obtain ⟨⟨_, _, h1, h2, h3, h4⟩, rfl⟩ := hn
  exact ⟨h1, h2, h3, h4⟩

end Odo.Spec.Bundle
