-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# Where a guest kernel is loaded: the core

The code that runs.  Each function gives an offset in the guest's region of RAM,
which begins at `base` and has `size` bytes, or a refusal.  Offsets are multiples
of 4, and refusals are odd:

| Word | Refusal |
|---|---|
| 1 | not an `Image` |
| 3 | no `image_size` |
| 5 | the first instruction would not be aligned |
| 7 | the device tree is too long |
| 9 | no room |

`Odo.Refinement.KernelImage` proves that the three together are the
specification's `place`.
-/

namespace Odo.Core.KernelImage

/-- The kernel's memory: what its header's word 2 asks for, and never less than
its file. -/
@[inline] def extent (word2 file : UInt64) : UInt64 := if word2 < file then file else word2

/-- The kernel's offset, from words 1, 2 and 7 of its header and its file's
length. -/
@[export odo_core_image_kernel]
def kernel (base size word1 word2 word7 file : UInt64) : UInt64 :=
  -- Up to the next 2 MiB boundary.
  let gap := (0 - base) % 0x200000
  if word7 % 0x100000000 != 0x644d5241 then 1
  else if word2 == 0 then 3
  else if word1 % 4 != 0 then 5
  else if gap ≤ size && word1 ≤ size - gap && extent word2 file ≤ size - gap - word1 then
    gap + word1
  else 9

/-- The offset of an image of `length` bytes on the first page after `used`,
inside the region and the kernel's 32 GiB window. -/
@[inline] def after (base size kernel used length : UInt64) : UInt64 :=
  let offset := used + (0 - used) % 0x1000
  if length ≤ size - offset &&
      (base + offset + length - (base + kernel) / 0x40000000 * 0x40000000) ≤ 0x800000000 then
    offset
  else 9

/-- The initial file system's offset, given the kernel's. -/
@[export odo_core_image_initramfs]
def initramfs (base size kernel word2 file length : UInt64) : UInt64 :=
  after base size kernel (kernel + extent word2 file) length

/-- The device tree's offset, given the kernel's and the file system's. -/
@[export odo_core_image_tree]
def tree (base size kernel initramfs initramfs_length length : UInt64) : UInt64 :=
  if 0x200000 < length then 7
  else after base size kernel (initramfs + initramfs_length) length

end Odo.Core.KernelImage
