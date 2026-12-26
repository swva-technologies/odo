-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.KernelImage.Refinement

/-!
# Where a guest kernel is loaded: theorems
-/

namespace Odo.Spec.KernelImage

open Odo.Spec.GuestMem (Region)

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
