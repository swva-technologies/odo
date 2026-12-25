-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.KernelImage
import tests.WordVectors

/-!
# Whole kernel placement vectors

Prints regions, kernel headers and image lengths, and where the specification
puts the images, for `rust/odo-core-image`.  This file does not import the core.
A line is decimal numbers: the region's base and size; the header's words 1, 2
and 7; the lengths of the kernel, the initial file system and the device tree;
then 1 and the address of each image in that order, or 0, the refusal's position
in `Refusal`, and two zeros.
-/

open Odo.Spec.GuestMem Odo.Spec.KernelImage WordVectors

/-- The specification's answer.  What is not a region has no room for anything. -/
def answer : List UInt64 → List Nat
  | [base, size, word1, word2, word7, file, initramfs, tree] =>
    if base.toNat % 4096 ≠ 0 ∨ size.toNat % 4096 ≠ 0 ∨ 2 ^ 64 ≤ base.toNat + size.toNat then
      [0, Refusal.doesNotFit.ctorIdx, 0, 0]
    else
      match place ⟨⟨base⟩, size⟩ (.ofWords word1 word2 word7) file.toNat initramfs.toNat
          tree.toNat with
      | .ok l => [1, base.toNat + l.kernel, base.toNat + l.initramfs, base.toNat + l.tree]
      | .error e => [0, e.ctorIdx, 0, 0]
  | _ => []

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for base in [[0x40100000, 0x10000000, 0x80000, 0x2000000, 0x644d5241, 0x1ff0000, 0x123456,
    0x8000],
      [0x3fe00000, 0x900000000, 0, 0x1000, 0xffffffff644d5241, 0x2000, 0x7ffffe000, 0x1000]] do
    for w in around base do
      IO.println (" ".intercalate ((w.map UInt64.toNat ++ answer w).map toString))
