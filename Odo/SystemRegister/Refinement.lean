-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Decode.Refinement
import Odo.Lanes.Refinement
import Odo.SystemRegister.Impl
import Odo.SystemRegister.Spec

/-!
# Trapped system registers: the core meets its specification
-/

namespace Odo.Spec.SystemRegister

open Odo.Spec.Decode (field flag)
open Odo.Spec.Lanes

/-- No two rules overlap. -/
theorem rules_apart : rules.Pairwise fun r s => r.apart s = true := by decide

/-- An encoding is covered by at most one rule, so its class does not depend on
the order they are written in. -/
theorem rule_unique {e : Encoding} {i j : Nat} (hi : i < rules.length) (hj : j < rules.length)
    (ci : rules[i].covers e = true) (cj : rules[j].covers e = true) : i = j := by
  have clash : ∀ r s : Rule, r.apart s = true → r.covers e = true → s.covers e = true → False := by
    intro r s ha hr hs
    simp only [Rule.apart, Rule.covers, decide_eq_true_eq] at ha hr hs
    omega
  have hp := List.pairwise_iff_getElem.mp rules_apart
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (clash _ _ (hp i j hi hj h) ci cj).elim
  · exact h
  · exact (clash _ _ (hp j i hj hi h) cj ci).elim

/-- A field reads what `shown` says, for every hardware value. -/
theorem view_field (r : IdRegister) (hardware : Nat) {i : Nat} (h : i < 16) :
    lane 4 (view r hardware) i =
      match shown r i with
      | .hardware => lane 4 hardware i
      | .fixed v => v % 16 := by
  rw [view, lane_pack 4 16 i _ h]
  cases shown r i with
  | hardware => exact Nat.mod_eq_of_lt (lane_lt 4 hardware i)
  | fixed v => rfl

/-- So does an identification register with no listed field. -/
theorem view_unlisted {r : IdRegister} (h : ∀ f ∈ fields, f.1 ≠ r) (hardware : Nat) :
    view r hardware = 0 := by
  have hs : ∀ i, shown r i = .fixed 0 := by
    intro i
    have : fields.find? (fun f => f.1 == r && f.2.1 == i) = none :=
      List.find?_eq_none.mpr fun f hf => by simp [h f hf]
    simp only [shown, this]
  simp only [view, hs]
  decide

end Odo.Spec.SystemRegister

namespace Odo.Refinement.SystemRegister

open Odo.Spec.Decode (field flag field_lt)
open Odo.Spec.Lanes
open Odo.Spec.SystemRegister
open Odo.Refinement.Decode (flag_eq_testBit word_eq_iff)

/-- The class a number stands for (bits 10:8 of the answer). -/
noncomputable def classOf : Nat → Class
  | 1 => .zero
  | 2 => .identification
  | 4 => .timer .count
  | 5 => .timer .remaining
  | 6 => .timer .control
  | 7 => .timer .compare
  | _ => .undefined

/-- If a rule covers an encoding, it is the one that answers it. -/
theorem classify_of_covers {e : Encoding} {r : Rule} (hr : r ∈ rules) (hc : r.covers e = true)
    (read : Bool) :
    classify e read = if r.direction.allows read then r.answer else .undefined := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  unfold classify
  cases hf : rules.find? (·.covers e) with
  | none =>
    have := List.find?_eq_none.mp hf _ hr
    exact absurd hc this
  | some s =>
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hf)
    have hs : rules[j].covers e = true := by simpa using List.find?_some hf
    have := rule_unique hi hj hc hs
    subst this
    rfl

/-- The encoding two of the core's numbers stand for. -/
noncomputable def encodingOf (rest crm : Nat) : Encoding :=
  ⟨rest / 1024, rest / 16 % 8, rest % 16, crm, rest / 128 % 8⟩

/-- The core's answer for one encoding outside the two ranges. -/
theorem kind_at {rest crm read : UInt64} {r c : Nat} {k : Class × Class}
    (hr : rest.toNat = r) (hc : crm.toNat = c) (hread : read.toNat < 2)
    (table : (classOf (Core.SystemRegister.kind (UInt64.ofNat r) (UInt64.ofNat c) 0).toNat,
      classOf (Core.SystemRegister.kind (UInt64.ofNat r) (UInt64.ofNat c) 1).toNat) = k) :
    classOf (Core.SystemRegister.kind rest crm read).toNat = if read == 1 then k.2 else k.1 := by
  have h1 : rest = UInt64.ofNat r := by rw [← hr, UInt64.ofNat_toNat]
  have h2 : crm = UInt64.ofNat c := by rw [← hc, UInt64.ofNat_toNat]
  have h3 : read = 0 ∨ read = 1 := by
    rw [← UInt64.toNat_inj, ← UInt64.toNat_inj]
    have : (0 : UInt64).toNat = 0 := rfl
    have : (1 : UInt64).toNat = 1 := rfl
    omega
  subst h1 h2 table
  rcases h3 with rfl | rfl <;> rfl

/-- The core agrees with a rule for one encoding. -/
theorem kind_one {rest crm read : UInt64} {op0 op1 crn m op2 : Nat} {d : Direction} {c : Class}
    (hcov : (one op0 op1 crn m op2 d c).covers (encodingOf rest.toNat crm.toNat) = true)
    (hread : read.toNat < 2)
    (table : (classOf (Core.SystemRegister.kind
          (UInt64.ofNat (op0 * 1024 + op2 * 128 + op1 * 16 + crn)) (UInt64.ofNat m) 0).toNat,
        classOf (Core.SystemRegister.kind
          (UInt64.ofNat (op0 * 1024 + op2 * 128 + op1 * 16 + crn)) (UInt64.ofNat m) 1).toNat) =
      (if d.allows false then c else .undefined, if d.allows true then c else .undefined)) :
    classOf (Core.SystemRegister.kind rest crm read).toNat =
      if d.allows (read == 1) then c else .undefined := by
  unfold one Rule.covers encodingOf at hcov
  simp only [decide_eq_true_eq] at hcov
  rw [kind_at (r := op0 * 1024 + op2 * 128 + op1 * 16 + crn) (c := m) (by omega) (by omega)
    hread table]
  cases read == 1 <;> rfl

/-- The core's answer is the rules'. -/
theorem kind_eq (rest crm read : UInt64) (hr : rest.toNat < 4096) (hc : crm.toNat < 16)
    (hread : read.toNat < 2) :
    classOf (Core.SystemRegister.kind rest crm read).toNat =
      classify (encodingOf rest.toNat crm.toNat) (read == 1) := by
  have hkey : (rest * 0x400 + crm * 2).toNat = rest.toNat * 1024 + crm.toNat * 2 := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod]
    omega
  by_cases h : ∃ r ∈ rules, r.covers (encodingOf rest.toNat crm.toNat) = true
  · obtain ⟨r, hm, hcov⟩ := h
    rw [classify_of_covers hm hcov]
    simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | hm
    · unfold Rule.covers encodingOf at hcov
      simp only [decide_eq_true_eq] at hcov
      have h1 : rest.toNat / 1024 = 3 := by omega
      have h2 : rest.toNat % 128 = 0 := by omega
      unfold Core.SystemRegister.kind
      simp only [word_eq_iff, UInt64.toNat_div, UInt64.toNat_mod, UInt64.toNat_ofNat,
        Nat.reducePow, Nat.reduceMod, h1, h2, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt,
        show 1 ≤ crm.toNat by omega, show crm.toNat < 8 by omega, decide_true, Bool.and_self,
        ite_true, Direction.allows]
      split <;> rfl
    by_cases hd : rest.toNat / 512 = 5 ∧ rest.toNat % 128 = 0
    · have hr' : r = ⟨⟨2, 0, 0, 0, 4⟩, ⟨2, 0, 0, 15, 7⟩, .both, .zero⟩ := by
        rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
          h | h | h | h | h | h | h <;> subst h <;> first
          | rfl
          | (unfold one Rule.covers encodingOf at hcov; simp only [decide_eq_true_eq] at hcov; omega)
      subst hr'
      have miss : ∀ w : UInt64, w.toNat / 0x80000 ≠ 5 → (rest * 0x400 + crm * 2 == w) = false := by
        intro w hw
        rw [word_eq_iff, decide_eq_false_iff_not, hkey]
        omega
      have h3 : rest.toNat / 1024 = 2 := by omega
      have b : (rest / 0x400 == 3) = false := by
        simp only [word_eq_iff, UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow,
          Nat.reduceMod, h3]
        rfl
      have d1 : (rest / 0x200 == 5) = true := by
        simp only [word_eq_iff, UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow,
          Nat.reduceMod, hd.1]
        rfl
      have d2 : (rest % 0x80 == 0) = true := by
        simp only [word_eq_iff, UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.reducePow,
          Nat.reduceMod, hd.2]
        rfl
      simp only [Core.SystemRegister.kind, b, d1, d2, miss 0x32f800 (by decide),
        miss 0x30f804 (by decide), miss 0x32f804 (by decide), miss 0x34f804 (by decide)]
      rfl
    · rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h | h | h | h | h | h <;> subst h <;>
      first
      | exact kind_one hcov hread rfl
      | (unfold Rule.covers encodingOf at hcov; simp only [decide_eq_true_eq] at hcov; omega)
  · have hnone : classify (encodingOf rest.toNat crm.toNat) (read == 1) = .undefined := by
      unfold classify
      rw [List.find?_eq_none.mpr fun r hm hc => h ⟨r, hm, hc⟩]
    -- A key the core compares with is one that some rule names.
    have miss : ∀ w : UInt64, (∃ r ∈ rules, r.low = r.high ∧ r.low.op1 < 8 ∧ r.low.crn < 16 ∧
        r.low.crm < 16 ∧ r.low.op2 < 8 ∧
        w.toNat = (r.low.op0 * 1024 + r.low.op2 * 128 + r.low.op1 * 16 + r.low.crn) * 1024 +
          r.low.crm * 2) → (rest * 0x400 + crm * 2 == w) = false := by
      intro w ⟨r, hm, hl, h1, h2, h3, h4, hw⟩
      rw [word_eq_iff, decide_eq_false_iff_not, hkey, hw]
      intro heq
      refine h ⟨r, hm, ?_⟩
      unfold Rule.covers encodingOf
      simp only [← hl, decide_eq_true_eq]
      omega
    have ids : (rest / 0x400 == 3 && rest % 0x80 == 0 && 1 ≤ crm && crm < 8) = false := by
      rw [Bool.eq_false_iff]
      intro ht
      simp only [word_eq_iff, UInt64.toNat_div, UInt64.toNat_mod, UInt64.toNat_ofNat,
        Nat.reducePow, Nat.reduceMod, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt,
        Bool.and_eq_true, decide_eq_true_eq] at ht
      refine h ⟨_, List.mem_cons_self, ?_⟩
      unfold Rule.covers encodingOf
      simp only [decide_eq_true_eq]
      omega
    have debug : (rest / 0x200 == 5 && rest % 0x80 == 0) = false := by
      rw [Bool.eq_false_iff]
      intro ht
      simp only [word_eq_iff, UInt64.toNat_div, UInt64.toNat_mod, UInt64.toNat_ofNat,
        Nat.reducePow, Nat.reduceMod, Bool.and_eq_true, decide_eq_true_eq] at ht
      refine h ⟨⟨⟨2, 0, 0, 0, 4⟩, ⟨2, 0, 0, 15, 7⟩, .both, .zero⟩, by decide, ?_⟩
      unfold Rule.covers encodingOf
      simp only [decide_eq_true_eq]
      omega
    rw [hnone]
    simp only [Core.SystemRegister.kind, ids, debug,
      miss 0x32f800 (by decide), miss 0x30f804 (by decide), miss 0x32f804 (by decide),
      miss 0x34f804 (by decide), miss 0x320400 (by decide), miss 0x200004 (by decide),
      miss 0x240004 (by decide), miss 0x240000 (by decide), miss 0x240006 (by decide),
      miss 0x24000c (by decide), miss 0x280406 (by decide), miss 0x280408 (by decide),
      miss 0x2c1c10 (by decide), miss 0x2c1c12 (by decide), miss 0x20c008 (by decide),
      miss 0x20c00a (by decide), miss 0x200400 (by decide), miss 0x280402 (by decide),
      miss 0x2c1c1c (by decide), miss 0x20c002 (by decide), miss 0x141c0c (by decide),
      miss 0x141c14 (by decide), miss 0x141c1c (by decide), miss 0x280400 (by decide)]
    rfl

/-- The specification's encoding of a syndrome, from the core's numbers. -/
theorem encoding_eq (esr : UInt64) :
    (Access.ofSyndrome esr).encoding =
      encodingOf (esr.toNat / 1024 % 4096) (esr.toNat / 2 % 16) := by
  have inner : ∀ n k m, n % (k * m) / k = n / k % m := fun _ _ _ => Nat.mod_mul_right_div_self ..
  have split : ∀ k, esr.toNat / (1024 * k) = esr.toNat / 1024 / k := fun _ =>
    (Nat.div_div_eq_div_mul ..).symm
  have e4 := inner (esr.toNat / 1024) 16 256
  have e7 := inner (esr.toNat / 1024) 128 32
  have e10 := inner (esr.toNat / 1024) 1024 4
  have d4 := split 16
  have d7 := split 128
  have d10 := split 1024
  simp only [Nat.reduceMul] at e4 e7 e10 d4 d7 d10
  simp only [encodingOf, Access.ofSyndrome, field, Nat.reducePow, d4, d7, d10, e4, e7, e10,
    Encoding.mk.injEq]
  generalize esr.toNat / 1024 = n
  refine ⟨trivial, ?_, ?_, trivial, ?_⟩ <;> omega

/-- **`classify` is the specification**: its answer holds the register, the
direction, the class of the access and the identification register it names. -/
theorem classify_eq_spec (esr : UInt64) :
    let answer := (Core.SystemRegister.classify esr).toNat
    let access := Access.ofSyndrome esr
    answer % 32 = access.register ∧
    answer.testBit 5 = access.read ∧
    classOf (answer / 256 % 8) = classify access.encoding access.read ∧
    answer / 65536 = access.encoding.crm * 8 + access.encoding.op2 := by
  have hread : (esr % 2).toNat < 2 := by
    simp only [UInt64.toNat_mod, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have hcrm : (esr / 2 % 16).toNat = esr.toNat / 2 % 16 := by
    simp only [UInt64.toNat_mod, UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have hrest : (esr / 0x400 % 0x1000).toNat = esr.toNat / 1024 % 4096 := by
    simp only [UInt64.toNat_mod, UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have hkind := kind_eq (esr / 0x400 % 0x1000) (esr / 2 % 16) (esr % 2)
    (by omega) (by omega) hread
  have hk : (Core.SystemRegister.kind (esr / 0x400 % 0x1000) (esr / 2 % 16)
      (esr % 2)).toNat < 8 := by
    unfold Core.SystemRegister.kind
    simp only []
    repeat' split
    all_goals decide
  have hflag : (esr % 2 == 1) = flag esr 0 := by
    rw [flag_eq_testBit, word_eq_iff]
    simp [Nat.testBit_zero, UInt64.toNat_mod]
  have henc : encodingOf (esr / 0x400 % 0x1000).toNat (esr / 2 % 16).toNat =
      (Access.ofSyndrome esr).encoding := by
    rw [hrest, hcrm, encoding_eq]
  rw [henc, hflag] at hkind
  have total : (Core.SystemRegister.classify esr).toNat =
      esr.toNat / 32 % 32 + esr.toNat % 2 * 32 +
      (Core.SystemRegister.kind (esr / 0x400 % 0x1000) (esr / 2 % 16) (esr % 2)).toNat * 256 +
      esr.toNat / 1024 % 4096 / 128 % 8 * 65536 + esr.toNat / 2 % 16 * 524288 := by
    unfold Core.SystemRegister.classify
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.toNat_div,
      UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    generalize (Core.SystemRegister.kind _ _ _).toNat = k at hk ⊢
    omega
  generalize (Core.SystemRegister.kind _ _ _).toNat = k at hk hkind total
  have h2 : (Access.ofSyndrome esr).encoding.op2 = esr.toNat / 1024 % 4096 / 128 % 8 := by
    rw [encoding_eq]; rfl
  have h3 : (Access.ofSyndrome esr).encoding.crm = esr.toNat / 2 % 16 := rfl
  have h4 : (Access.ofSyndrome esr).register = esr.toNat / 32 % 32 := rfl
  have h6 : flag esr 0 = decide (esr.toNat % 2 = 1) := by
    rw [flag_eq_testBit, Nat.testBit_zero]
  have h5 : (Access.ofSyndrome esr).read = decide (esr.toNat % 2 = 1) := h6
  have b2 := Nat.mod_lt (esr.toNat / 1024 % 4096 / 128) (show 8 > 0 by decide)
  have b3 := Nat.mod_lt (esr.toNat / 2) (show 16 > 0 by decide)
  have b4 := Nat.mod_lt (esr.toNat / 32) (show 32 > 0 by decide)
  have b5 := Nat.mod_lt esr.toNat (show 2 > 0 by decide)
  simp only [h2, h3, h4, h5, h6, total] at hkind ⊢
  generalize esr.toNat / 1024 % 4096 / 128 % 8 = op2 at *
  generalize esr.toNat / 2 % 16 = crm at *
  generalize esr.toNat / 32 % 32 = register at *
  generalize esr.toNat % 2 = read at *
  refine ⟨by omega, ?_, ?_, by omega⟩
  · rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide]
    omega
  · rw [show (register + read * 32 + k * 256 + op2 * 65536 + crm * 524288) / 256 % 8 = k by omega]
    exact hkind

/-- A packed value of sixteen fields fits in a word. -/
theorem pack_lt (f : Nat → Nat) : ∀ count, pack 4 count f < 16 ^ count := by
  intro count
  induction count generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have := ih fun i => f (i + 1)
    rw [pack, Nat.pow_succ]
    omega

/-- A masked word with some bits set is a register's view, if the mask holds the
fields the hardware shows and the set bits are the fixed fields. -/
theorem masked_eq_view {r : IdRegister} {mask set : UInt64} (hardware : UInt64)
    (table : ∀ i : Fin 64, (mask.toNat.testBit i, set.toNat.testBit i) =
      match shown r (i / 4) with
      | .hardware => (true, false)
      | .fixed v => (false, v.testBit (i % 4))) :
    (hardware &&& mask ||| set).toNat = view r hardware.toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · have bit : ∀ n : Nat, n.testBit i = (lane 4 n (i / 4)).testBit (i % 4) := by
      intro n
      rw [lane, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
        show i % 4 + 4 * (i / 4) = i by omega]
      simp [show i % 4 < 4 by omega]
    have ht := table ⟨i, hi⟩
    rw [bit (view r hardware.toNat), view_field r _ (by omega)]
    simp only [UInt64.toNat_or, UInt64.toNat_and, Nat.testBit_or, Nat.testBit_and]
    simp only at ht
    cases hs : shown r (i / 4) with
    | hardware =>
      rw [hs] at ht
      simp only [Prod.mk.injEq] at ht
      simp only [ht.1, ht.2, Bool.and_true, Bool.or_false]
      exact bit _
    | fixed v =>
      rw [hs] at ht
      simp only [Prod.mk.injEq] at ht
      simp only [ht.1, ht.2, Bool.and_false, Bool.false_or]
      rw [show 16 = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow]
      simp [show i % 4 < 4 by omega]
  · have high : ∀ n < 2 ^ 64, n.testBit i = false := fun n hn =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [high _ (UInt64.toNat_lt _), high (view r hardware.toNat) (pack_lt _ 16)]

/-- **`view` is the specification**: what a guest reads of an identification
register is the hardware's value with only the listed fields. -/
theorem view_eq_spec (register hardware : UInt64) :
    (Core.SystemRegister.view register hardware).toNat =
      view (register.toNat / 8, register.toNat % 8) hardware.toNat := by
  unfold Core.SystemRegister.view
  simp only [beq_iff_eq]
  split
  · subst register
    exact masked_eq_view hardware (by decide)
  split
  · subst register
    simpa using masked_eq_view (r := (4, 1)) (mask := 0xf0) (set := 0) hardware
      (by decide)
  split
  · subst register
    simpa using masked_eq_view (r := (5, 0)) (mask := 0) (set := 0x101006) hardware (by decide)
  split
  · subst register
    simpa using masked_eq_view (r := (6, 0)) (mask := 0x0000f000f0fffff0) (set := 0) hardware
      (by decide)
  split
  · subst register
    simpa using masked_eq_view (r := (6, 1)) (mask := 0xf0000f) (set := 0) hardware
      (by decide)
  split
  · subst register
    simpa using masked_eq_view (r := (7, 0)) (mask := 0xffff0fff) (set := 0) hardware
      (by decide)
  split
  · subst register
    simpa using masked_eq_view (r := (7, 1)) (mask := 0xf0f00f) (set := 0) hardware
      (by decide)
  split
  · subst register
    simpa using masked_eq_view (r := (7, 2)) (mask := 0xf00ff) (set := 0) hardware
      (by decide)
  rename_i h0 h1 h2 h3 h4 h5 h6 h7
  rw [view_unlisted]
  · rfl
  · intro f hf he
    have listed : ∀ f ∈ fields, f.1.2 < 8 ∧ f.1.1 * 8 + f.1.2 ∈
        [0x20, 0x21, 0x28, 0x30, 0x31, 0x38, 0x39, 0x3a] := by decide
    obtain ⟨_, hl⟩ := listed f hf
    rw [he] at hl
    simp only [← UInt64.toNat_inj, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      at h0 h1 h2 h3 h4 h5 h6 h7
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    omega

end Odo.Refinement.SystemRegister
