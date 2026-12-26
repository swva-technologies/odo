-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Timer.Refinement

/-!
# The generic timer: theorems
-/

namespace Odo.Spec.Timer

/-- The deadline is right: the line is up `d` ticks from now, and at no tick
before. -/
theorem delay_correct {t : Timer} {now : UInt64} {d : Nat} (h : t.delay now = some d) :
    t.line (now + UInt64.ofNat d) = true ∧
      ∀ k < d, t.line (now + UInt64.ofNat k) = false := by
  unfold Timer.delay at h
  split at h
  · rename_i hon
    cases h
    have hc := t.compare.toNat_lt
    have hn := now.toNat_lt
    have sum : ∀ k ≤ t.compare.toNat - now.toNat,
        (now + UInt64.ofNat k).toNat = now.toNat + k := by
      intro k hk
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
    refine ⟨?_, fun k hk => ?_⟩
    · simp only [Timer.line, hon, Timer.met, Bool.true_and, decide_eq_true_eq,
        UInt64.le_iff_toNat_le, sum _ (Nat.le_refl _)]
      omega
    · simp only [Timer.line, hon, Timer.met, Bool.true_and, decide_eq_false_iff_not,
        UInt64.le_iff_toNat_le, sum k (Nat.le_of_lt hk)]
      omega
  · cases h

/-- With no deadline the line is down at every count. -/
theorem delay_none {t : Timer} {now : UInt64} (h : t.delay now = none) (count : UInt64) :
    t.line count = false := by
  unfold Timer.delay at h
  split at h
  · cases h
  · rename_i hoff
    simp only [Timer.line, Bool.eq_false_iff.mpr hoff, Bool.false_and]

/-- The guest's count advances with the system's: a delay on one is the same
delay on the other. -/
theorem count_add (system offset ticks : UInt64) :
    count (system + ticks) offset = count system offset + ticks := by
  simp only [count, UInt64.sub_eq_add_neg]
  ac_rfl

/-- The low-word mask has no bit above 31. -/
theorem maskHigh {i : Nat} (hi : i < 64) (h : ¬ i < 32) : (4294967295#64)[i] = false := by
  have table : ∀ j : Fin 64, ¬ j.val < 32 → (4294967295#64).getLsbD j = false := by decide
  exact (BitVec.getLsbD_eq_getElem hi).symm.trans (table ⟨i, hi⟩ h)

/-- Reading back what `TVAL` was set to gives it, at the same count. -/
theorem readRemaining_writeRemaining (t : Timer) (count value : UInt64) :
    (t.writeRemaining count value).readRemaining count = value &&& 0xffffffff := by
  have cancel : ∀ a b : UInt64, a + b - a = b := fun a b => by
    rw [UInt64.add_comm, UInt64.add_sub_cancel]
  simp only [Timer.readRemaining, Timer.writeRemaining, cancel]
  apply UInt64.toBitVec_inj.mp
  ext i hi
  simp only [UInt64.toBitVec_and, Int64.toBitVec_toUInt64, Int32.toBitVec_toInt64,
    UInt32.toBitVec_toInt32, UInt64.toBitVec_toUInt32]
  by_cases h : i < 32
  · simp [BitVec.getElem_signExtend, h, BitVec.getLsbD_eq_getElem hi]
  · simp [BitVec.getElem_signExtend, h, maskHigh hi h]

end Odo.Spec.Timer

namespace Odo.Refinement.Timer

open Odo.Spec.Timer
open Odo.Spec.SystemRegister (TimerRegister)

/-- **The linked core's deadline is right.**  After any run of writes, if it says `d`
ticks then its interrupt line is up `d` ticks from now and at no tick before, and if
it says none the line is down at every count. -/
theorem deadline_correct (offset : UInt64) (writes : List Write) (now : UInt64) :
    let w := Words.run offset writes
    (∀ d, w.delay now offset = some d → w.line (now + d) offset = true ∧
      ∀ k < d, w.line (now + k) offset = false) ∧
    (w.delay now offset = none → ∀ system, w.line system offset = false) := by
  obtain ⟨h, _⟩ := run_eq offset writes
  have hd := delay_eq h now offset
  refine ⟨fun d e => ?_, fun e system => ?_⟩
  · rw [e] at hd
    obtain ⟨up, before⟩ := delay_correct hd.symm
    refine ⟨?_, fun k hk => ?_⟩
    · rw [line_eq h, count_add]
      simpa using up
    · rw [line_eq h, count_add]
      simpa using before k.toNat (UInt64.lt_iff_toNat_lt.mp hk)
  · rw [e] at hd
    rw [line_eq h]
    exact delay_none hd.symm _

end Odo.Refinement.Timer
