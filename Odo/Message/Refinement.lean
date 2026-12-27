-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Decode.Refinement
import Odo.Message.Impl
import Odo.Message.Spec

/-!
# Messages between Odo's programs: the core meets its specification

`kind_eq_spec` says that the core accepts the frames the specification does,
each as the kind it is.  `pack_eq_spec` and `detail_eq_spec` say that it makes
a message's first word and takes it apart as the specification does.
-/

namespace Odo.Spec.Message

open Odo.Spec.Decode (Width)

/-- A message's halves fit in a word. -/
theorem halves_lt (m : Message) : m.kind < 2 ^ 32 ∧ m.detail < 2 ^ 32 := by
  constructor
  · cases m <;> simp [Message.kind]
  · cases m with
    | access _ width write _ =>
      show direction width write < 2 ^ 32
      cases width <;> cases write <;> decide
    | power function => exact function.toNat_lt
    | done => exact (by decide : 0 < 2 ^ 32)
    | refused e =>
      show e.code.toNat < 2 ^ 32
      cases e <;> decide
    | trace event => exact event.toNat_lt

end Odo.Spec.Message

namespace Odo.Refinement.Message

open Odo.Spec.Message
open Odo.Refinement.Decode (word_eq_iff)

/-- **Refinement**, for a message's first word. -/
theorem pack_eq_spec (m : Message) :
    Core.Message.pack (UInt64.ofNat m.kind) (UInt64.ofNat m.detail) = (encode m).first := by
  obtain ⟨hk, hd⟩ := halves_lt m
  have hf : (encode m).first = pack m.kind m.detail := by cases m <;> rfl
  have h32 : (32 : UInt64).toNat % 64 = 32 := rfl
  rw [hf]
  unfold Core.Message.pack pack
  rw [← UInt64.toNat_inj, UInt64.toNat_add, UInt64.toNat_shiftLeft, h32, Nat.shiftLeft_eq,
    UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat']
  omega

/-- **Refinement**, for the high half of a first word. -/
theorem detail_eq_spec (w : UInt64) : (Core.Message.detail w).toNat = w.toNat / 2 ^ 32 := by
  have h32 : (32 : UInt64).toNat % 64 = 32 := rfl
  unfold Core.Message.detail
  rw [UInt64.toNat_shiftRight, h32, Nat.shiftRight_eq_div_pow]

/-- The low half of a word. -/
theorem low_eq (w : UInt64) : (w &&& 0xffffffff).toNat = w.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 32

/-- A word shifted right by `n` is 0 exactly when it is below `2 ^ n`. -/
theorem shift_eq_zero (w s : UInt64) (n : Nat) (hs : s.toNat % 64 = n) :
    (w >>> s == 0) = decide (w.toNat < 2 ^ n) := by
  have h0 : (0 : UInt64).toNat = 0 := rfl
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt64.toNat_inj,
    UInt64.toNat_shiftRight, hs, h0, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]
  have := Nat.two_pow_pos n
  omega

/-- What `direction?` and `fits` say of an access, as one test. -/
noncomputable def accessTest (detail : Nat) (value : UInt64) : Bool :=
  match direction? detail with
  | none => false
  | some (width, write) => if write then fits width value else decide (value = 0)

/-- The core's test of an access is the specification's. -/
theorem accessOk_eq (detail value : UInt64) :
    Core.Message.accessOk detail value = accessTest detail.toNat value := by
  have hv := value.toNat_lt
  have h8 := shift_eq_zero value 8 8 rfl
  have h16 := shift_eq_zero value 16 16 rfl
  have h32 := shift_eq_zero value 32 32 rfl
  have hz : (value == 0) = decide (value = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  unfold Core.Message.accessOk accessTest direction?
  simp only [h8, h16, h32, hz, word_eq_iff detail]
  generalize detail.toNat = d
  simp only [show (1 : UInt64).toNat = 1 from rfl, show (2 : UInt64).toNat = 2 from rfl,
    show (4 : UInt64).toNat = 4 from rfl, show (8 : UInt64).toNat = 8 from rfl,
    show (257 : UInt64).toNat = 257 from rfl, show (258 : UInt64).toNat = 258 from rfl,
    show (260 : UInt64).toNat = 260 from rfl, show (264 : UInt64).toNat = 264 from rfl]
  by_cases d1 : d = 1
  · simp [d1]
  by_cases d2 : d = 2
  · simp [d2]
  by_cases d4 : d = 4
  · simp [d4]
  by_cases d8 : d = 8
  · simp [d8]
  by_cases e1 : d = 257
  · simp [e1, fits, Spec.Decode.Width.bytes]
  by_cases e2 : d = 258
  · simp [e2, fits, Spec.Decode.Width.bytes]; rfl
  by_cases e4 : d = 260
  · simp [e4, fits, Spec.Decode.Width.bytes]; rfl
  by_cases e8 : d = 264
  · simp [e8, fits, Spec.Decode.Width.bytes, hv]
  · simp [d1, d2, d4, d8, e1, e2, e4, e8]

/-- The core's test of an error code is the specification's. -/
theorem error_eq (code : UInt64) : decide (code - 1 < 5) = (error? code.toNat).isSome := by
  have hs : (code - 1).toNat = (2 ^ 64 - 1 + code.toNat) % 2 ^ 64 := by
    rw [UInt64.toNat_sub]; rfl
  have hl := code.toNat_lt
  have h5 : (5 : UInt64).toNat = 5 := rfl
  rw [Bool.eq_iff_iff, decide_eq_true_iff, UInt64.lt_iff_toNat_lt, hs, h5]
  unfold error?
  repeat' split
  all_goals simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true, iff_true,
    iff_false]
  all_goals omega

/-- **Refinement.**  The core's answer is the kind of the message the
specification reads, or 0 where it refuses the frame. -/
theorem kind_eq_spec (f : Frame) :
    (Core.Message.kind f.info f.first f.second f.third f.fourth).toNat =
      ((decode f).map Message.kind).getD 0 := by
  obtain ⟨i, w, b, c, d⟩ := f
  have hh : (w >>> 32).toNat = w.toNat / 2 ^ 32 := detail_eq_spec w
  have hl : ∀ k : UInt64, (w &&& 0xffffffff == k) = decide (w.toNat % 2 ^ 32 = k.toNat) :=
    fun k => by rw [word_eq_iff, low_eq]
  have ha := accessOk_eq (w >>> 32) c
  have he := error_eq (w >>> 32)
  have hz := word_eq_iff (w >>> 32) 0
  rw [hh] at ha he hz
  unfold Core.Message.kind decode
  simp only [hl, ha, hz, bne_iff_ne, ne_eq, ite_not, info, beq_iff_eq, decide_eq_true_iff,
    Bool.and_eq_true, show (1 : UInt64).toNat = 1 from rfl, show (2 : UInt64).toNat = 2 from rfl,
    show (3 : UInt64).toNat = 3 from rfl, show (4 : UInt64).toNat = 4 from rfl,
    show (5 : UInt64).toNat = 5 from rfl, show (0 : UInt64).toNat = 0 from rfl]
  generalize w.toNat % 2 ^ 32 = low
  generalize w.toNat / 2 ^ 32 = high at he ⊢
  have he' : (w >>> 32 - 1 < 5) ↔ (error? high).isSome = true := by
    rw [← he, decide_eq_true_iff]
  simp only [he']
  by_cases hi : i = 4
  · simp only [hi, ite_true]
    unfold Spec.Message.read
    by_cases l1 : low = 1
    · simp only [l1, ite_true]
      unfold accessTest
      cases hd : direction? high with
      | none => simp
      | some p =>
        obtain ⟨width, write⟩ := p
        cases write
        · by_cases hc : d = 0 ∧ c = 0 <;> simp [hc, Message.kind]
        · by_cases hc : d = 0 ∧ fits width c = true <;> simp [hc, Message.kind]
    by_cases l2 : low = 2
    · simp [l2, Message.kind]
    by_cases l3 : low = 3
    · by_cases hc : high = 0 ∧ c = 0 ∧ d = 0
      · simp [l3, hc, Message.kind]
      · simp [l3, hc, and_assoc]
    by_cases l4 : low = 4
    · by_cases hc : b = 0 ∧ c = 0 ∧ d = 0
      · cases error? high <;> simp [l4, hc, Message.kind]
      · have : ¬ (((b = 0 ∧ c = 0) ∧ d = 0) ∧ (error? high).isSome = true) :=
          fun h => hc ⟨h.1.1.1, h.1.1.2, h.1.2⟩
        simp [l4, hc, this]
    by_cases l5 : low = 5
    · simp [l5, Message.kind]
    · simp [l1, l2, l3, l4, l5]
  · simp [hi]

end Odo.Refinement.Message
