-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.GuestMem

/-!
# Where a guest kernel is loaded: specification

An arm64 kernel in the `Image` format begins with a 64-byte header, and a boot
loader must place the kernel, its initial file system and its device tree in the
guest's RAM as Linux's boot protocol says (`Documentation/arch/arm64/booting.rst`).
The header, in little-endian words of eight bytes:

| Word | Field |
|---|---|
| 0 | the first two instructions |
| 1 | `text_offset`: the kernel's distance from a 2 MiB boundary |
| 2 | `image_size`: how much memory the kernel needs from its start |
| 3 | flags |
| 4 to 6 | reserved |
| 7 | the magic number `ARM\x64` in the low half |

`place` puts the three in one region of RAM: the kernel as low as the protocol
allows, then the file system, then the device tree, each on a new page.  Offsets
are from the region's base.

Choices:

* A header without `image_size`, from before Linux 3.17, is refused: nothing says
  how much memory such a kernel needs.
* The protocol wants the file system within 32 GiB of the 1 GiB boundary below the
  kernel.  The device tree is held to the same window, which costs nothing.
* The flags are not judged.  A kernel built for a page size the processor lacks
  stops itself.
-/

namespace Odo.Spec.KernelImage

open Odo.Spec.GuestMem (Region)

/-- What the header says that placement needs. -/
structure Header where
  /-- The magic number. -/
  magic : Nat
  /-- `text_offset`. -/
  textOffset : Nat
  /-- `image_size`. -/
  imageSize : Nat
  deriving DecidableEq, Repr

/-- Reads a header's words 1, 2 and 7. -/
def Header.ofWords (word1 word2 word7 : UInt64) : Header where
  magic := word7.toNat % 2 ^ 32
  textOffset := word1.toNat
  imageSize := word2.toNat

/-- Why a guest's images are refused. -/
inductive Refusal where
  /-- The magic number is not there. -/
  | notAnImage
  /-- `image_size` is zero. -/
  | noSize
  /-- The first instruction would not be aligned. -/
  | misaligned
  /-- The device tree is longer than 2 MiB. -/
  | treeTooLong
  /-- The region has no room for all three. -/
  | doesNotFit
  deriving DecidableEq, Repr

/-- Where each image begins, as an offset in the region. -/
structure Layout where
  /-- The kernel, whose first byte is its entry point. -/
  kernel : Nat
  /-- The initial file system. -/
  initramfs : Nat
  /-- The device tree. -/
  tree : Nat
  deriving DecidableEq, Repr

/-- The first multiple of `unit` at or above `n`. -/
def roundUp (unit n : Nat) : Nat := (n + (unit - 1)) / unit * unit

/-- The memory the kernel takes: what it asks for, and never less than its
file. -/
def Header.extent (h : Header) (file : Nat) : Nat := max h.imageSize file

/-- The end of the window that must hold the file system: 32 GiB above the 1 GiB
boundary below the kernel. -/
def windowEnd (kernel : Nat) : Nat := kernel / 2 ^ 30 * 2 ^ 30 + 2 ^ 35

/-- The kernel's offset. -/
def placeKernel (ram : Region) (h : Header) (file : Nat) : Except Refusal Nat :=
  let offset := roundUp (2 ^ 21) ram.base.toNat - ram.base.toNat + h.textOffset
  if h.magic ≠ 0x644d5241 then .error .notAnImage
  else if h.imageSize = 0 then .error .noSize
  else if h.textOffset % 4 ≠ 0 then .error .misaligned
  else if ram.size.toNat < offset + h.extent file then .error .doesNotFit
  else .ok offset

/-- The offset of an image of `length` bytes on the first page after `used`. -/
def placeAfter (ram : Region) (kernel used length : Nat) : Except Refusal Nat :=
  let offset := roundUp 4096 used
  if ram.size.toNat < offset + length ∨
      windowEnd (ram.base.toNat + kernel) < ram.base.toNat + offset + length then
    .error .doesNotFit
  else .ok offset

/-- Places a kernel of `file` bytes, a file system and a device tree. -/
def place (ram : Region) (h : Header) (file initramfs tree : Nat) : Except Refusal Layout := do
  let k ← placeKernel ram h file
  let i ← placeAfter ram k (k + h.extent file) initramfs
  if 2 ^ 21 < tree then throw .treeTooLong
  let t ← placeAfter ram k (i + initramfs) tree
  return ⟨k, i, t⟩

/-- Rounding up reaches the next multiple and no further. -/
theorem roundUp_spec {unit : Nat} (hu : 0 < unit) (n : Nat) :
    n ≤ roundUp unit n ∧ roundUp unit n < n + unit ∧ roundUp unit n % unit = 0 := by
  unfold roundUp
  have h := Nat.div_add_mod (n + (unit - 1)) unit
  have hm := Nat.mod_lt (n + (unit - 1)) hu
  rw [Nat.mul_comm] at h
  refine ⟨by omega, by omega, Nat.mul_mod_left ..⟩

/-- What the boot protocol asks of a layout. -/
structure Layout.Good (l : Layout) (ram : Region) (h : Header) (file initramfs tree : Nat) :
    Prop where
  /-- The kernel's memory ends before the file system begins. -/
  kernel_first : l.kernel + max h.imageSize file ≤ l.initramfs
  /-- The file system ends before the device tree begins. -/
  tree_last : l.initramfs + initramfs ≤ l.tree
  /-- All three are in the region. -/
  in_ram : l.tree + tree ≤ ram.size.toNat
  /-- The kernel is `text_offset` bytes above a 2 MiB boundary in the region. -/
  kernel_aligned : ∃ start, start % 2 ^ 21 = 0 ∧ ram.base.toNat ≤ start ∧
    ram.base.toNat + l.kernel = start + h.textOffset
  /-- Its first instruction is aligned. -/
  entry_aligned : (ram.base.toNat + l.kernel) % 4 = 0
  /-- The file system and the kernel are in one 1 GiB-aligned window of 32 GiB. -/
  in_window : ram.base.toNat + l.initramfs + initramfs ≤
    (ram.base.toNat + l.kernel) / 2 ^ 30 * 2 ^ 30 + 2 ^ 35
  /-- The device tree is at a multiple of 8 and at most 2 MiB long. -/
  tree_aligned : (ram.base.toNat + l.tree) % 8 = 0 ∧ tree ≤ 2 ^ 21

/-- Every layout `place` gives in a region on a page boundary is what the protocol
asks for. -/
theorem place_good {ram : Region} {h : Header} {file initramfs tree : Nat} {l : Layout}
    (hbase : ram.base.toNat % 4096 = 0)
    (hp : place ram h file initramfs tree = .ok l) : l.Good ram h file initramfs tree := by
  unfold place at hp
  simp only [bind, Except.bind, pure, Except.pure] at hp
  split at hp; · cases hp
  rename_i k hk
  split at hp; · cases hp
  rename_i i hi
  split at hp; · cases hp
  rename_i htree
  split at hp; · cases hp
  rename_i t ht
  cases hp
  unfold placeKernel at hk
  simp only at hk
  split at hk; · cases hk
  split at hk; · cases hk
  split at hk; · cases hk
  split at hk; · cases hk
  cases hk
  unfold placeAfter at hi ht
  simp only at hi ht
  split at hi; · cases hi
  split at ht; · cases ht
  cases hi
  cases ht
  rename_i hoff _ hwin _
  obtain ⟨a1, a2, a3⟩ := roundUp_spec (unit := 2 ^ 21) (by decide) ram.base.toNat
  generalize roundUp (2 ^ 21) ram.base.toNat = start at *
  obtain ⟨b1, b2, b3⟩ := roundUp_spec (unit := 4096) (by decide)
    (start - ram.base.toNat + h.textOffset + h.extent file)
  generalize roundUp 4096 (start - ram.base.toNat + h.textOffset + h.extent file) = i at *
  obtain ⟨c1, c2, c3⟩ := roundUp_spec (unit := 4096) (by decide) (i + initramfs)
  generalize roundUp 4096 (i + initramfs) = t at *
  simp only [Header.extent, windowEnd] at *
  constructor <;> dsimp only
  · omega
  · omega
  · omega
  · exact ⟨start, a3, a1, by omega⟩
  · simp only [Nat.reducePow] at a3; omega
  · omega
  · omega

end Odo.Spec.KernelImage
