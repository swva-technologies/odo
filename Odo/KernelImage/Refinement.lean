-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Decode.Refinement
import Odo.KernelImage.Impl
import Odo.KernelImage.Spec

/-!
# Where a guest kernel is loaded: the core meets its specification
-/

namespace Odo.Spec.KernelImage

open Odo.Spec.GuestMem (Region)

/-- Rounding up reaches the next multiple and no further. -/
theorem roundUp_spec {unit : Nat} (hu : 0 < unit) (n : Nat) :
    n ≤ roundUp unit n ∧ roundUp unit n < n + unit ∧ roundUp unit n % unit = 0 := by
  unfold roundUp
  have h := Nat.div_add_mod (n + (unit - 1)) unit
  have hm := Nat.mod_lt (n + (unit - 1)) hu
  rw [Nat.mul_comm] at h
  refine ⟨by omega, by omega, Nat.mul_mod_left ..⟩

end Odo.Spec.KernelImage

namespace Odo.Refinement.KernelImage

open Odo.Spec.GuestMem (Region)
open Odo.Spec.KernelImage
open Odo.Refinement.Decode (word_eq_iff)

/-- The word a refusal is answered with. -/
noncomputable def refusalWord : Refusal → Nat
  | .notAnImage => 1
  | .noSize => 3
  | .misaligned => 5
  | .treeTooLong => 7
  | .doesNotFit => 9

/-- The word an offset or a refusal is answered with. -/
noncomputable def answerWord : Except Refusal Nat → Nat
  | .ok offset => offset
  | .error e => refusalWord e

theorem extent_eq (word1 word2 word7 file : UInt64) :
    (Core.KernelImage.extent word2 file).toNat =
      (Header.ofWords word1 word2 word7).extent file.toNat := by
  unfold Core.KernelImage.extent Header.extent Header.ofWords
  simp only [UInt64.lt_iff_toNat_lt]
  split <;> omega

/-- The distance to the next multiple of a power of two. -/
theorem gap_eq (w unit : UInt64) {n : Nat} (hn : n ≤ 63) (hu : unit.toNat = 2 ^ n) :
    ((0 - w) % unit).toNat = roundUp (2 ^ n) w.toNat - w.toNat := by
  have hw := w.toNat_lt
  obtain ⟨q, hq⟩ : ∃ q, 2 ^ 64 = 2 ^ n * q := ⟨2 ^ (64 - n), by rw [← Nat.pow_add]; congr 1; omega⟩
  obtain ⟨h1, h2, h3⟩ := roundUp_spec (Nat.two_pow_pos n) w.toNat
  rw [UInt64.toNat_mod, hu, UInt64.toNat_sub]
  show (2 ^ 64 - w.toNat + 0) % 2 ^ 64 % 2 ^ n = _
  rw [Nat.mod_mod_of_dvd _ ⟨q, hq⟩, Nat.add_zero]
  generalize roundUp (2 ^ n) w.toNat = r at *
  obtain ⟨d, hd⟩ : ∃ d, r = 2 ^ n * d := ⟨r / 2 ^ n, by
    have := Nat.div_add_mod r (2 ^ n); omega⟩
  have hrq : d ≤ q := by
    rcases Nat.lt_or_ge q d with h | h
    · have : 2 ^ n * (q + 1) ≤ 2 ^ n * d := Nat.mul_le_mul_left _ h
      rw [Nat.mul_add] at this
      omega
    · exact h
  have : 2 ^ 64 - w.toNat = (r - w.toNat) + 2 ^ n * (q - d) := by
    have : 2 ^ n * q = 2 ^ n * d + 2 ^ n * (q - d) := by rw [← Nat.mul_add]; congr 1; omega
    omega
  rw [this, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

/-- **Refinement**, for the kernel. -/
theorem kernel_eq_spec (ram : Region) (word1 word2 word7 file : UInt64) :
    (Core.KernelImage.kernel ram.base.val ram.size word1 word2 word7 file).toNat =
      answerWord (placeKernel ram (Header.ofWords word1 word2 word7) file.toNat) := by
  have hx := extent_eq word1 word2 word7 file
  have hg := gap_eq ram.base.val 0x200000 (n := 21) (by decide) rfl
  unfold Core.KernelImage.kernel placeKernel
  simp only
  generalize Core.KernelImage.extent word2 file = x at hx ⊢
  generalize (0 - ram.base.val) % 0x200000 = gap at hg ⊢
  rw [← hx]
  change gap.toNat = roundUp (2 ^ 21) ram.base.toNat - ram.base.toNat at hg
  rw [← hg]
  have e1 : (word7 % 0x100000000 != 0x644d5241) =
      decide ((Header.ofWords word1 word2 word7).magic ≠ 0x644d5241) := by
    rw [bne, word_eq_iff, UInt64.toNat_mod, decide_not]; rfl
  have e2 : (word2 == 0) = decide ((Header.ofWords word1 word2 word7).imageSize = 0) := by
    rw [word_eq_iff]; rfl
  have e3 : (word1 % 4 != 0) = decide ((Header.ofWords word1 word2 word7).textOffset % 4 ≠ 0) := by
    rw [bne, word_eq_iff, UInt64.toNat_mod, decide_not]; rfl
  have e4 : (Header.ofWords word1 word2 word7).textOffset = word1.toNat := rfl
  simp only [e1, e2, e3, decide_eq_true_eq]
  split; · rfl
  split; · rfl
  split; · rfl
  rw [e4]
  have hs := ram.size.toNat_lt
  by_cases h : ram.size.toNat < gap.toNat + word1.toNat + x.toNat
  · rw [ite_eq_left h, ite_eq_right]
    · rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le]
      intro ⟨⟨h1, h2⟩, h3⟩
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)] at h2
      rw [UInt64.toNat_sub_of_le _ _ (by
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)]
        exact h2), UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)] at h3
      omega
  · have h1 : gap ≤ ram.size := by rw [UInt64.le_iff_toNat_le]; omega
    have s1 := UInt64.toNat_sub_of_le _ _ h1
    have h2 : word1 ≤ ram.size - gap := by rw [UInt64.le_iff_toNat_le, s1]; omega
    have s2 := UInt64.toNat_sub_of_le _ _ h2
    have h3 : x ≤ ram.size - gap - word1 := by rw [UInt64.le_iff_toNat_le, s2, s1]; omega
    rw [ite_eq_right h, ite_eq_left (by simp [h1, h2, h3])]
    show (gap + word1).toNat = gap.toNat + word1.toNat
    rw [UInt64.toNat_add]; omega

/-- **Refinement**, for an image after the kernel. -/
theorem after_eq_spec {ram : Region} (hsize : ram.size.toNat % 4096 = 0)
    (hend : ram.base.toNat + ram.size.toNat < 2 ^ 64) {kernel used : UInt64} (length : UInt64)
    (hk : kernel ≤ used) (hu : used.toNat ≤ ram.size.toNat) :
    (Core.KernelImage.after ram.base.val ram.size kernel used length).toNat =
      answerWord (placeAfter ram kernel.toNat used.toNat length.toNat) := by
  have hg := gap_eq used 0x1000 (n := 12) (by decide) rfl
  obtain ⟨r1, r2, r3⟩ := roundUp_spec (unit := 4096) (by decide) used.toNat
  rw [UInt64.le_iff_toNat_le] at hk
  unfold Core.KernelImage.after placeAfter
  simp only
  generalize (0 - used) % 0x1000 = gap at hg ⊢
  simp only [Nat.reducePow] at hg
  generalize roundUp 4096 used.toNat = offset at *
  have ho : (used + gap).toNat = offset := by rw [UInt64.toNat_add]; omega
  generalize used + gap = o at ho ⊢
  subst ho
  have h1 : o ≤ ram.size := by rw [UInt64.le_iff_toNat_le]; omega
  have s1 := UInt64.toNat_sub_of_le _ _ h1
  by_cases hl : ram.size.toNat < o.toNat + length.toNat
  · rw [ite_eq_left (Or.inl hl), ite_eq_right]
    · rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, s1]
      omega
  · have hb := ram.base.val.toNat_lt
    change ram.base.toNat < 2 ^ 64 at hb
    have he : (ram.base.val + o + length).toNat = ram.base.toNat + o.toNat + length.toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_add]
      change ((ram.base.toNat + o.toNat) % 2 ^ 64 + length.toNat) % 2 ^ 64 = _
      omega
    have hf : ((ram.base.val + kernel) / 0x40000000 * 0x40000000).toNat =
        (ram.base.toNat + kernel.toNat) / 2 ^ 30 * 2 ^ 30 := by
      rw [UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_add]
      change (ram.base.toNat + kernel.toNat) % 2 ^ 64 / 2 ^ 30 * 2 ^ 30 % 2 ^ 64 = _
      omega
    have s2 := UInt64.toNat_sub_of_le (ram.base.val + o + length)
      ((ram.base.val + kernel) / 0x40000000 * 0x40000000)
      (by rw [UInt64.le_iff_toNat_le, he, hf]; omega)
    rw [he, hf] at s2
    have hw : (length ≤ ram.size - o && ram.base.val + o + length -
          (ram.base.val + kernel) / 0x40000000 * 0x40000000 ≤ 0x800000000) =
        decide (¬ windowEnd (ram.base.toNat + kernel.toNat) <
          ram.base.toNat + o.toNat + length.toNat) := by
      unfold windowEnd
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, s1, s2,
        UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    rw [hw]
    by_cases h : windowEnd (ram.base.toNat + kernel.toNat) < ram.base.toNat + o.toNat + length.toNat
    · rw [ite_eq_left (Or.inr h), ite_eq_right (by simpa using h)]; rfl
    · rw [ite_eq_right (not_or.mpr ⟨hl, h⟩), ite_eq_left (by simpa using h)]; rfl

/-- The three functions in turn, as the Rust face calls them: an odd word is a
refusal, and ends it. -/
noncomputable def layout (ram : Region) (word1 word2 word7 file initramfs tree : UInt64) :
    Except UInt64 (UInt64 × UInt64 × UInt64) :=
  let base := ram.base.val
  let kernel := Core.KernelImage.kernel base ram.size word1 word2 word7 file
  if kernel % 2 = 1 then .error kernel else
  let first := Core.KernelImage.initramfs base ram.size kernel word2 file initramfs
  if first % 2 = 1 then .error first else
  let last := Core.KernelImage.tree base ram.size kernel first initramfs tree
  if last % 2 = 1 then .error last else .ok (kernel, first, last)

/-- The numbers of a layout. -/
noncomputable def numbers (l : UInt64 × UInt64 × UInt64) : Layout := ⟨l.1.toNat, l.2.1.toNat, l.2.2.toNat⟩

theorem odd_iff (w : UInt64) : w % 2 = 1 ↔ w.toNat % 2 = 1 := by
  rw [← UInt64.toNat_inj, UInt64.toNat_mod]; rfl

theorem refusal_odd (e : Refusal) : refusalWord e % 2 = 1 := by cases e <;> rfl

/-- **Refinement**: the three functions in turn give the specification's layout or
its refusal, for every region of RAM and every header and length. -/
theorem layout_eq_spec {ram : Region} (hbase : ram.base.toNat % 4096 = 0)
    (hsize : ram.size.toNat % 4096 = 0) (hend : ram.base.toNat + ram.size.toNat < 2 ^ 64)
    (word1 word2 word7 file initramfs tree : UInt64) :
    match place ram (Header.ofWords word1 word2 word7) file.toNat initramfs.toNat tree.toNat with
    | .ok l => ∃ w, layout ram word1 word2 word7 file initramfs tree = .ok w ∧ numbers w = l
    | .error e => ∃ w, layout ram word1 word2 word7 file initramfs tree = .error w ∧
        w.toNat = refusalWord e := by
  have hx := extent_eq word1 word2 word7 file
  have hk := kernel_eq_spec ram word1 word2 word7 file
  unfold layout place
  simp only [bind, Except.bind, pure, Except.pure]
  generalize Core.KernelImage.kernel ram.base.val ram.size word1 word2 word7 file = k at hk ⊢
  cases hp : placeKernel ram (Header.ofWords word1 word2 word7) file.toNat with
  | error e =>
    rw [hp] at hk
    have : k % 2 = 1 := (odd_iff k).mpr (by rw [hk]; exact refusal_odd e)
    simp only [this, ite_true]
    exact ⟨k, rfl, hk⟩
  | ok n =>
    rw [hp] at hk
    change k.toNat = n at hk
    subst hk
    have facts : k.toNat % 4 = 0 ∧
        k.toNat + (Header.ofWords word1 word2 word7).extent file.toNat ≤ ram.size.toNat := by
      unfold placeKernel at hp
      obtain ⟨a1, a2, a3⟩ := roundUp_spec (unit := 2 ^ 21) (by decide) ram.base.toNat
      simp only [Nat.reducePow] at hp a1 a2 a3
      generalize roundUp 2097152 ram.base.toNat = start at *
      split at hp; · cases hp
      split at hp; · cases hp
      split at hp; · cases hp
      split at hp; · cases hp
      injection hp with hp
      omega
    rw [← hx] at facts ⊢
    have hsz := ram.size.toNat_lt
    have even : ¬ k % 2 = 1 := by rw [odd_iff]; omega
    simp only [even, ite_false]
    unfold Core.KernelImage.initramfs
    generalize Core.KernelImage.extent word2 file = x at *
    have hu : (k + x).toNat = k.toNat + x.toNat := by rw [UInt64.toNat_add]; omega
    have hi := after_eq_spec (ram := ram) hsize hend (kernel := k) (used := k + x) initramfs
      (by rw [UInt64.le_iff_toNat_le]; omega) (by omega)
    rw [hu] at hi
    generalize Core.KernelImage.after ram.base.val ram.size k (k + x) initramfs = i at hi ⊢
    cases hq : placeAfter ram k.toNat (k.toNat + x.toNat) initramfs.toNat with
    | error e =>
      rw [hq] at hi
      have : i % 2 = 1 := (odd_iff i).mpr (by rw [hi]; exact refusal_odd e)
      simp only [this, ite_true]
      exact ⟨i, rfl, hi⟩
    | ok n =>
      rw [hq] at hi
      change i.toNat = n at hi
      subst hi
      have aligned : ∀ {used length n : Nat}, placeAfter ram k.toNat used length = .ok n →
          used ≤ n ∧ n % 4096 = 0 ∧ n + length ≤ ram.size.toNat := by
        intro used length n h
        obtain ⟨b1, _, b3⟩ := roundUp_spec (unit := 4096) (by decide) used
        unfold placeAfter at h
        simp only at h
        split at h; · cases h
        injection h with h
        omega
      obtain ⟨c1, c2, c3⟩ := aligned hq
      have even : ¬ i % 2 = 1 := by rw [odd_iff]; omega
      simp only [even, ite_false]
      unfold Core.KernelImage.tree
      by_cases ht : 2 ^ 21 < tree.toNat
      · have ht' : 0x200000 < tree := ht
        simp only [ht, ht', ite_true]
        exact ⟨7, rfl, rfl⟩
      · have ht' : ¬ 0x200000 < tree := ht
        simp only [ht, ht', ite_false]
        have hv : (i + initramfs).toNat = i.toNat + initramfs.toNat := by
          rw [UInt64.toNat_add]; omega
        have hl := after_eq_spec (ram := ram) hsize hend (kernel := k) (used := i + initramfs) tree
          (by rw [UInt64.le_iff_toNat_le]; omega) (by omega)
        rw [hv] at hl
        generalize Core.KernelImage.after ram.base.val ram.size k (i + initramfs) tree = t at hl ⊢
        cases hr : placeAfter ram k.toNat (i.toNat + initramfs.toNat) tree.toNat with
        | error e =>
          rw [hr] at hl
          have : t % 2 = 1 := (odd_iff t).mpr (by rw [hl]; exact refusal_odd e)
          simp only [this, ite_true]
          exact ⟨t, rfl, hl⟩
        | ok n =>
          rw [hr] at hl
          change t.toNat = n at hl
          subst hl
          have := (aligned hr).2.1
          have even : ¬ t % 2 = 1 := by rw [odd_iff]; omega
          simp only [even, ite_false]
          exact ⟨_, rfl, rfl⟩

end Odo.Refinement.KernelImage
