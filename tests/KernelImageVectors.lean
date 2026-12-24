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
# Kernel image vectors

Prints inputs of the core's three functions and the specification's answers, for
`rust/odo-core-image`.  This file does not import the core.  Function 0 is
`initramfs`, 1 is `kernel` and 2 is `tree`, each with its words in the core's
order.  They are asked only about valid regions, and `initramfs` and `tree` only
about images placed after a kernel that fits, which is when the core is called.
-/

open Odo.Spec.GuestMem Odo.Spec.KernelImage WordVectors

/-- The word an offset or a refusal is answered with. -/
def answerWord : Except Refusal Nat → Nat
  | .ok offset => offset
  | .error .notAnImage => 1
  | .error .noSize => 3
  | .error .misaligned => 5
  | .error .treeTooLong => 7
  | .error .doesNotFit => 9

/-- Entry point: prints every vector. -/
def main : IO Unit := do
  for base in [[0x40100000, 0x10000000, 0x80000, 0x2000000, 0x644d5241, 0x1ff0000],
      [0xfffffffff0000000, 0xfff0000, 0, 0x1000, 0xffffffff644d5241, 0xffe0000]] do
    for w in around base do
      if let [at_, size, word1, word2, word7, file] := w then
        if let .ok ram := Region.mk? ⟨at_⟩ size then
          line 1 w (some (answerWord (placeKernel ram (.ofWords word1 word2 word7) file.toNat)))
  for base in [[0x40100000, 0x10000000, 0x180000, 0x2000000, 0x1ff0000, 0x123456],
      [0x3fe00000, 0x900000000, 0, 0x7ffffe000, 0, 0x2000]] do
    for w in around base do
      if let [at_, size, kernel, word2, file, length] := w then
        if let .ok ram := Region.mk? ⟨at_⟩ size then
          let used := kernel.toNat + max word2.toNat file.toNat
          if used ≤ size.toNat then
            line 0 w (some (answerWord (placeAfter ram kernel.toNat used length.toNat)))
  for base in [[0x40100000, 0x10000000, 0x180000, 0x2181000, 0x123456, 0x200000],
      [0x3fe00000, 0x900000000, 0, 0x7ffffe000, 0x1000, 0x1000]] do
    for w in around base do
      if let [at_, size, kernel, initramfs, before, length] := w then
        if let .ok ram := Region.mk? ⟨at_⟩ size then
          let used := initramfs.toNat + before.toNat
          if kernel ≤ initramfs ∧ used ≤ size.toNat then
            let answer := if 2 ^ 21 < length.toNat then .error .treeTooLong
              else placeAfter ram kernel.toNat used length.toNat
            line 2 w (some (answerWord answer))
