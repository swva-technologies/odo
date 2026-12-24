-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# The generic timer: specification

One of a virtual CPU's two timers, as the Arm Architecture Reference Manual
(DDI 0487, "The Generic Timer") defines it.  The virtual timer and the
emulated physical timer behave alike, so one description serves both.

The guest sees `count = system count - offset`, a 64-bit counter.  The timer's
condition is `count - compare ≥ 0` with both read as unsigned numbers, so it
is a comparison.  The interrupt line is up while the timer is enabled, its
condition holds and it is not masked.

Counter arithmetic wraps, as the hardware's does.  `delay` is therefore a
number of ticks from now, not an absolute count, and `delay_correct` holds
with no assumption that the counter is far from wrapping.
-/

namespace Odo.Spec.Timer

/-- One timer's registers. -/
structure Timer where
  /-- `CTL.ENABLE`. -/
  enable : Bool
  /-- `CTL.IMASK`: the line is held down. -/
  mask : Bool
  /-- `CVAL`, the compare value. -/
  compare : UInt64
  deriving DecidableEq, Repr

/-- Off, as after reset (the architecture leaves the other fields unknown). -/
def Timer.reset : Timer := ⟨false, false, 0⟩

/-- The count the guest reads. -/
def count (system offset : UInt64) : UInt64 := system - offset

/-- The timer's condition at a count. -/
def Timer.met (t : Timer) (count : UInt64) : Bool := decide (t.compare ≤ count)

/-- The interrupt line at a count. -/
def Timer.line (t : Timer) (count : UInt64) : Bool := t.enable && !t.mask && t.met count

/-- Reads `CTL`: `ENABLE` in bit 0, `IMASK` in bit 1, `ISTATUS` in bit 2.  The
architecture leaves `ISTATUS` unknown while the timer is off; it reads 0
here. -/
def Timer.readControl (t : Timer) (count : UInt64) : UInt64 :=
  (if t.enable then 1 else 0) ||| (if t.mask then 2 else 0) |||
    (if t.enable && t.met count then 4 else 0)

/-- Writes `CTL`: bits 0 and 1; `ISTATUS` and the reserved bits are ignored. -/
def Timer.writeControl (t : Timer) (value : UInt64) : Timer :=
  { t with enable := value &&& 1 != 0, mask := value &&& 2 != 0 }

/-- Reads `TVAL`: the low 32 bits of `compare - count`. -/
def Timer.readRemaining (t : Timer) (count : UInt64) : UInt64 :=
  (t.compare - count) &&& 0xffffffff

/-- Writes `TVAL`: the compare value becomes the count plus the low 32 bits
written, read as a signed number. -/
def Timer.writeRemaining (t : Timer) (count value : UInt64) : Timer :=
  { t with compare := count + value.toUInt32.toInt32.toInt64.toUInt64 }

/-- How many ticks from `count` until the line is up: `none` while the timer is
off or masked, when it never is. -/
def Timer.delay (t : Timer) (count : UInt64) : Option Nat :=
  if t.enable && !t.mask then some (t.compare.toNat - count.toNat) else none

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
