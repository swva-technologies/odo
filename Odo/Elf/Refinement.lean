-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Elf.Impl
import Odo.Elf.Spec

/-!
# Program files: the core meets its specification

`segments_eq_spec` and `accept_eq_spec` say that the two functions answer as
the specification does, on every input.  `scan_eq_spec` says the same of the
loop a caller runs: `accept` on each header in turn, each time with the last
answer, from page 1.
-/

namespace Odo.Spec.Elf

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

end Odo.Spec.Elf

namespace Odo.Refinement.Elf

open Odo.Spec.Elf

/-- Reads an answer word: 0 is a refusal. -/
noncomputable def unpack (w : UInt64) : Option Nat := if w = 0 then none else some w.toNat

/-- Masking with `2 ^ n - 1` is the remainder. -/
theorem toNat_and_mask (w m : UInt64) (n : Nat) (hm : m.toNat = 2 ^ n - 1) :
    (w &&& m).toNat = w.toNat % 2 ^ n := by
  rw [UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

/-- **Refinement**, for the file header. -/
theorem segments_eq_spec (h : Header) (length : UInt64) :
    unpack (Core.Elf.segments h.identity h.padding h.machine h.table h.sizes h.counts length) =
      segments? h length := by
  have hc : (h.counts &&& 0xffff).toNat = h.counts.toNat % 2 ^ 16 :=
    toNat_and_mask _ _ 16 (by decide)
  unfold Core.Elf.segments segments?
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, and_assoc]
  generalize h.counts &&& 0xffff = c at hc ⊢
  rw [← hc]
  have hs : c.toNat ≤ 16 → (64 + 56 * c).toNat = 64 + 56 * c.toNat := by
    intro hle
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat]
    omega
  have hiff : (0 < c.toNat ∧ c.toNat ≤ 16 ∧ (64 + 56 * c).toNat ≤ length.toNat) ↔
      (0 < c.toNat ∧ c.toNat ≤ maxSegments ∧ 64 + 56 * c.toNat ≤ length.toNat) := by
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, hs h2 ▸ h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (hs h2).symm ▸ h3⟩
  change unpack (if _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ (0 < c.toNat ∧ c.toNat ≤ 16 ∧ _) then _ else _) = _
  simp only [hiff]
  split
  · rename_i hall
    have : c ≠ 0 := by
      intro h0; subst h0; exact absurd hall.2.2.2.2.2.1 (by decide)
    simp [unpack, this]
  · rfl

/-- The core's test of the header's kind is the specification's. -/
theorem kind_eq (kind : UInt64) :
    (kind == 0x400000001 || kind == 0x500000001 || kind == 0x600000001) =
      (permission? kind).isSome := by
  unfold permission?
  by_cases h1 : kind = 0x400000001
  · simp [h1]
  · by_cases h2 : kind = 0x500000001
    · simp [h2]
    · by_cases h3 : kind = 0x600000001
      · simp [h3]
      · simp [h1, h2, h3]

/-- The core's bounds are the specification's, whose sums cannot wrap. -/
theorem bounds_iff (lowest length offset address fileBytes bytes : UInt64) :
    ((address &&& 0xfff == 0 && decide (lowest ≤ address) && decide (0 < bytes) &&
      decide (address ≤ 0x800000000000) && decide (bytes ≤ 0x800000000000 - address) &&
      decide (fileBytes ≤ bytes) && decide (fileBytes ≤ length) &&
      decide (offset ≤ length - fileBytes)) = true) ↔
    (address.toNat % pageSize = 0 ∧ lowest.toNat ≤ address.toNat ∧ 0 < bytes.toNat ∧
      address.toNat + bytes.toNat ≤ addressLimit ∧ fileBytes.toNat ≤ bytes.toNat ∧
      offset.toNat + fileBytes.toNat ≤ length.toNat) := by
  have ha : (address &&& 0xfff).toNat = address.toNat % 4096 :=
    toNat_and_mask _ _ 12 (by decide)
  have hz : ∀ w : UInt64, w = 0 ↔ w.toNat = 0 := fun w => by
    rw [← UInt64.toNat_inj]; rfl
  have hk : (0x800000000000 : UInt64).toNat = 2 ^ 47 := by decide
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le, hz, ha, hk, pageSize, addressLimit]
  have h0 : (0 : UInt64).toNat = 0 := rfl
  rw [h0]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hk ▸ h4)), hk] at h5
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h7)] at h8
    omega
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have h7 : address.toNat ≤ 2 ^ 47 := by omega
    have h8 : fileBytes.toNat ≤ length.toNat := by omega
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hk ▸ h7)), hk,
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h8)]
    omega

/-- The core's rounding is the specification's, below the address limit. -/
theorem pageUp_eq {address bytes : UInt64} (h : address.toNat + bytes.toNat ≤ addressLimit) :
    (((address + bytes + 0xfff) >>> 12) <<< 12).toNat =
      pageUp (address.toNat + bytes.toNat) := by
  have h1 : (0xfff : UInt64).toNat = 4095 := rfl
  have h2 : (12 : UInt64).toNat % 64 = 12 := rfl
  simp only [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, UInt64.toNat_add, h1, h2,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, pageUp, pageSize, addressLimit] at *
  omega

/-- **Refinement**, for one program header. -/
theorem accept_eq_spec (lowest length : UInt64) (h : ProgramHeader) :
    unpack (Core.Elf.accept lowest length h.kind h.offset h.address h.fileBytes h.bytes) =
      (accept lowest.toNat length.toNat h).map Prod.snd := by
  have hb := bounds_iff lowest length h.offset h.address h.fileBytes h.bytes
  simp only [Bool.and_assoc] at hb
  unfold Core.Elf.accept Spec.Elf.accept
  simp only [kind_eq, Bool.and_assoc]
  cases permission? h.kind with
  | none => rfl
  | some p =>
    simp only [Option.isSome_some, Bool.true_and, hb]
    split
    · rename_i hall
      obtain ⟨_, _, h3, h4, _, _⟩ := hall
      have hv := pageUp_eq h4
      have hle := le_pageUp (h.address.toNat + h.bytes.toNat)
      have hne : ((h.address + h.bytes + 0xfff) >>> 12) <<< 12 ≠ 0 := by
        intro h0
        rw [h0] at hv
        have : (0 : UInt64).toNat = 0 := rfl
        omega
      simp only [unpack, hne, ite_false, hv, Option.map_some, Segment.pagesEnd]
    · rfl

/-- The loop a caller runs over the program headers: true if none is
refused. -/
noncomputable def scan (length : UInt64) : UInt64 → List ProgramHeader → Bool
  | _, [] => true
  | lowest, h :: rest =>
    let next := Core.Elf.accept lowest length h.kind h.offset h.address h.fileBytes h.bytes
    next != 0 && scan length next rest

/-- The loop accepts exactly the files the specification does, so
`Odo.Spec.Elf.scan_sound` holds of what it accepts. -/
theorem scan_eq_spec (length lowest : UInt64) (hs : List ProgramHeader) :
    scan length lowest hs = (Spec.Elf.scan length.toNat lowest.toNat hs).isSome := by
  induction hs generalizing lowest with
  | nil => rfl
  | cons h rest ih =>
    have ha := accept_eq_spec lowest length h
    unfold scan Spec.Elf.scan
    generalize Core.Elf.accept lowest length h.kind h.offset h.address h.fileBytes h.bytes = w
      at ha ⊢
    by_cases hw : w = 0
    · subst hw
      cases hs : Spec.Elf.accept lowest.toNat length.toNat h with
      | none => rfl
      | some p => rw [hs] at ha; cases ha
    · cases hs : Spec.Elf.accept lowest.toNat length.toNat h with
      | none => rw [hs] at ha; simp [unpack, hw] at ha
      | some p =>
        obtain ⟨s, next⟩ := p
        rw [hs] at ha
        simp only [unpack, hw, ite_false, Option.map_some, Option.some.injEq] at ha
        simp [hw, ih, ha]

end Odo.Refinement.Elf
