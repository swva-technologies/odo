-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Core.Bundle
import Odo.Spec.Bundle

/-!
# The boot bundle: the core meets its specification

`items_eq_spec` and `accept_eq_spec` cover every input.  `scan_eq_spec` covers
the loop a caller runs over the table, starting just past it.
-/

namespace Odo.Refinement.Bundle

open Odo.Spec.Bundle

/-- Reads an answer word: 0 is a refusal. -/
def unpack (w : UInt64) : Option Nat := if w = 0 then none else some w.toNat

/-- **Refinement**, for the header. -/
theorem items_eq_spec (h : Header) (length : UInt64) :
    unpack (Core.Bundle.items h.magic h.count h.total h.reserved length) = items? h length := by
  obtain ⟨magic, c, total, reserved⟩ := h
  have hs : c.toNat ≤ 256 → (32 + 32 * c).toNat = tableEnd c.toNat := by
    intro hle
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, tableEnd]
    omega
  have hiff : (c.toNat ≤ 256 ∧ (32 + 32 * c).toNat ≤ total.toNat ∧ total.toNat ≤ length.toNat) ↔
      (c.toNat ≤ maxItems ∧ tableEnd c.toNat ≤ total.toNat ∧ total.toNat ≤ length.toNat) := by
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, hs h1 ▸ h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, (hs h1).symm ▸ h2, h3⟩
  unfold Core.Bundle.items items?
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le, and_assoc]
  change unpack (if _ ∧ _ ∧ 0 < c.toNat ∧ (c.toNat ≤ 256 ∧ _) then _ else _) = _
  simp only [hiff]
  split
  · rename_i hall
    have : c ≠ 0 := by
      intro h0; subst h0; exact absurd hall.2.2.1 (by decide)
    simp [unpack, this]
  · rfl

/-- The core's test of the kind is the specification's. -/
theorem kind_eq (kind : UInt64) :
    (kind == 1 || kind == 2 || kind == 3) = (kind? kind).isSome := by
  unfold kind?
  by_cases h1 : kind = 1
  · simp [h1]
  · by_cases h2 : kind = 2
    · simp [h2]
    · by_cases h3 : kind = 3
      · simp [h3]
      · simp [h1, h2, h3]

/-- The core's bounds are the specification's, whose sum cannot wrap. -/
theorem bounds_iff (lowest total offset length reserved : UInt64) :
    ((reserved == 0 && offset &&& 0xfff == 0 && decide (lowest ≤ offset) &&
      decide (0 < length) && decide (length ≤ total) && decide (offset ≤ total - length)) =
        true) ↔
    (reserved = 0 ∧ offset.toNat % pageSize = 0 ∧ lowest.toNat ≤ offset.toNat ∧
      0 < length.toNat ∧ offset.toNat + length.toNat ≤ total.toNat) := by
  have ha : (offset &&& 0xfff).toNat = offset.toNat % 4096 := by
    rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 12
  have hz : offset &&& 0xfff = 0 ↔ offset.toNat % 4096 = 0 := by
    rw [← ha, ← UInt64.toNat_inj]; rfl
  have h0 : (0 : UInt64).toNat = 0 := rfl
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le, hz, pageSize, h0]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h5)] at h6
    exact ⟨h1, h2, h3, h4, by omega⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have h6 : length.toNat ≤ total.toNat := by omega
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h6)]
    exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h6⟩, by omega⟩

/-- **Refinement**, for one line of the table. -/
theorem accept_eq_spec (lowest total : UInt64) (e : Entry) :
    unpack (Core.Bundle.accept lowest total e.kind e.offset e.length e.reserved) =
      (accept lowest.toNat total.toNat e).map Item.endOffset := by
  have hb := bounds_iff lowest total e.offset e.length e.reserved
  simp only [Bool.and_assoc] at hb
  unfold Core.Bundle.accept Spec.Bundle.accept
  simp only [kind_eq, Bool.and_assoc]
  cases kind? e.kind with
  | none => rfl
  | some k =>
    simp only [Option.isSome_some, Bool.true_and, hb]
    split
    · rename_i hall
      obtain ⟨_, _, _, h4, h5⟩ := hall
      have ht := total.toNat_lt
      have hv : (e.offset + e.length).toNat = e.offset.toNat + e.length.toNat := by
        rw [UInt64.toNat_add]; omega
      have hne : e.offset + e.length ≠ 0 := by
        intro h0
        rw [h0] at hv
        have : (0 : UInt64).toNat = 0 := rfl
        omega
      simp only [unpack, hne, ite_false, hv, Option.map_some, Item.endOffset]
    · rfl

/-- The loop a caller runs over the table: true if no line is refused. -/
def scan (total : UInt64) : UInt64 → List Entry → Bool
  | _, [] => true
  | lowest, e :: rest =>
    let next := Core.Bundle.accept lowest total e.kind e.offset e.length e.reserved
    next != 0 && scan total next rest

/-- The loop accepts exactly the tables the specification does, so
`Odo.Spec.Bundle.scan_sound` holds of what it accepts. -/
theorem scan_eq_spec (total lowest : UInt64) (es : List Entry) :
    scan total lowest es = (Spec.Bundle.scan total.toNat lowest.toNat es).isSome := by
  induction es generalizing lowest with
  | nil => rfl
  | cons e rest ih =>
    have ha := accept_eq_spec lowest total e
    unfold scan Spec.Bundle.scan
    generalize Core.Bundle.accept lowest total e.kind e.offset e.length e.reserved = w at ha ⊢
    cases hs : Spec.Bundle.accept lowest.toNat total.toNat e with
    | none =>
      rw [hs] at ha
      by_cases hw : w = 0
      · simp [hw]
      · simp [unpack, hw] at ha
    | some i =>
      rw [hs] at ha
      by_cases hw : w = 0
      · simp [unpack, hw] at ha
      · simp only [unpack, hw, ite_false, Option.map_some, Option.some.injEq] at ha
        simp [hw, ih, ha]

end Odo.Refinement.Bundle
