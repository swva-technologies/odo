-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Core.Message
import Odo.Spec.Message

/-!
# Messages between Odo's programs: the core meets its specification

`kind_eq_spec` says that the core accepts the frames the specification does,
each as the kind it is; `info_eq_spec` that it labels each kind as the
specification does.
-/

namespace Odo.Refinement.Message

open Odo.Spec.Message

/-- **Refinement**, for the message-info word. -/
theorem info_eq_spec (m : Message) : Core.Message.info (UInt64.ofNat m.kind) = (encode m).info := by
  cases m
  · exact (by decide : Core.Message.info 1 = info 1)
  · exact (by decide : Core.Message.info 2 = info 2)
  · exact (by decide : Core.Message.info 3 = info 3)
  · exact (by decide : Core.Message.info 4 = info 4)
  · exact (by decide : Core.Message.info 5 = info 5)

/-- A word shifted right by `n` is 0 exactly when it is below `2 ^ n`. -/
theorem shift_eq_zero (w s : UInt64) (n : Nat) (hs : s.toNat % 64 = n) :
    (w >>> s == 0) = decide (w.toNat < 2 ^ n) := by
  have h0 : (0 : UInt64).toNat = 0 := rfl
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt64.toNat_inj,
    UInt64.toNat_shiftRight, hs, h0, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]
  have := Nat.two_pow_pos n
  omega

/-- The core's test of an access is the specification's. -/
theorem accessOk_eq (f : Frame) :
    Core.Message.accessOk f.second f.third f.fourth = (access? f).isSome := by
  have h8 := shift_eq_zero f.fourth 8 8 rfl
  have h16 := shift_eq_zero f.fourth 16 16 rfl
  have h32 := shift_eq_zero f.fourth 32 32 rfl
  have h64 : f.fourth.toNat < 2 ^ 64 := f.fourth.toNat_lt
  unfold Core.Message.accessOk access? width?
  simp only [h8, h16, h32]
  by_cases b1 : f.second = 1
  · by_cases w0 : f.third = 0
    · by_cases v0 : f.fourth = 0 <;> simp [b1, w0, v0]
    · by_cases w1 : f.third = 1 <;> simp [b1, w0, w1, fits, Spec.Decode.Width.bytes] <;>
        split <;> simp_all
  · by_cases b2 : f.second = 2
    · by_cases w0 : f.third = 0
      · by_cases v0 : f.fourth = 0 <;> simp [b2, w0, v0]
      · by_cases w1 : f.third = 1 <;> simp [b2, w0, w1, fits, Spec.Decode.Width.bytes] <;>
          split <;> simp_all
    · by_cases b4 : f.second = 4
      · by_cases w0 : f.third = 0
        · by_cases v0 : f.fourth = 0 <;> simp [b4, w0, v0]
        · by_cases w1 : f.third = 1 <;> simp [b4, w0, w1, fits, Spec.Decode.Width.bytes] <;>
            split <;> simp_all
      · by_cases b8 : f.second = 8
        · by_cases w0 : f.third = 0
          · by_cases v0 : f.fourth = 0 <;> simp [b8, w0, v0]
          · by_cases w1 : f.third = 1 <;>
              simp [b8, w0, w1, fits, Spec.Decode.Width.bytes, h64]
        · simp [b1, b2, b4, b8]

/-- The core's test of an error code is the specification's. -/
theorem error_eq (code : UInt64) : (error? code).isSome = decide (code - 1 < 5) := by
  have hs : (code - 1).toNat = (2 ^ 64 - 1 + code.toNat) % 2 ^ 64 := by
    rw [UInt64.toNat_sub]; rfl
  have hl := code.toNat_lt
  have h5 : (5 : UInt64).toNat = 5 := rfl
  have key : ∀ k : UInt64, code = k ↔ code.toNat = k.toNat := fun k => UInt64.toNat_inj.symm
  rw [Bool.eq_iff_iff, decide_eq_true_iff, UInt64.lt_iff_toNat_lt, hs, h5]
  unfold error?
  have e1 := key 1; have e2 := key 2; have e3 := key 3; have e4 := key 4; have e5 := key 5
  simp only [show (1 : UInt64).toNat = 1 from rfl, show (2 : UInt64).toNat = 2 from rfl,
    show (3 : UInt64).toNat = 3 from rfl, show (4 : UInt64).toNat = 4 from rfl, h5]
    at e1 e2 e3 e4 e5
  simp only [e1, e2, e3, e4, e5]
  repeat' split
  all_goals simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true, true_iff,
    false_iff]
  all_goals omega

/-- What an access frame carries is an access. -/
theorem access?_kind {f : Frame} {m : Message} (h : access? f = some m) : m.kind = 1 := by
  unfold access? at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

/-- **Refinement.**  The core's answer is the kind of the message the
specification reads, or 0 where it refuses the frame. -/
theorem kind_eq_spec (f : Frame) :
    (Core.Message.kind f.info f.first f.second f.third f.fourth).toNat =
      ((decode f).map Message.kind).getD 0 := by
  have i1 : info 1 = 0x1004 := by decide
  have i2 : info 2 = 0x2004 := by decide
  have i3 : info 3 = 0x3001 := by decide
  have i4 : info 4 = 0x4001 := by decide
  have i5 : info 5 = 0x5004 := by decide
  unfold Core.Message.kind decode
  simp only [i1, i2, i3, i4, i5, beq_iff_eq, accessOk_eq]
  split
  · cases h : access? f with
    | none => rfl
    | some m => simp [access?_kind h]
  · split
    · rfl
    · split
      · rfl
      · split
        · have he := error_eq f.first
          cases h : error? f.first with
          | none =>
            rw [h] at he
            rw [if_neg (of_decide_eq_false he.symm)]
            rfl
          | some e =>
            rw [h] at he
            rw [if_pos (of_decide_eq_true he.symm)]
            rfl
        · split <;> rfl

end Odo.Refinement.Message
