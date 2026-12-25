-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Core.Timer
import Odo.Spec.SystemRegister
import Odo.Spec.Timer

/-!
# The generic timer: the core meets its specification

`Words` is what the face keeps, and its functions are the calls the face makes.
`timer_eq_spec` covers any run of writes at any counts, and `deadline_correct` states
that the linked core's deadline is the first tick its interrupt line is up.
-/

namespace Odo.Refinement.Timer

open Odo.Spec.Timer
open Odo.Spec.SystemRegister (TimerRegister)

/-- What the face keeps of a timer: its control word and its compare value. -/
structure Words where
  /-- `ENABLE` in bit 0 and `IMASK` in bit 1. -/
  control : UInt64
  /-- The compare value. -/
  compare : UInt64

/-- The timer they stand for. -/
def Words.timer (w : Words) : Timer := ⟨w.control &&& 1 != 0, w.control &&& 2 != 0, w.compare⟩

/-- The control word has no other bit. -/
def Words.Valid (w : Words) : Prop :=
  w.control = 0 ∨ w.control = 1 ∨ w.control = 2 ∨ w.control = 3

/-- Off, as after reset. -/
def Words.reset : Words := ⟨0, 0⟩

/-- How the face names a register to the core. -/
def code : TimerRegister → UInt64
  | .count => 0
  | .remaining => 1
  | .control => 2
  | .compare => 3

/-- The guest reads a register at a system count. -/
def Words.read (w : Words) (system offset : UInt64) (r : TimerRegister) : UInt64 :=
  Core.Timer.read (code r) w.control w.compare (Core.Timer.count system offset)

/-- The guest writes a register at a system count.  The count itself is read-only. -/
def Words.write (w : Words) (system offset value : UInt64) : TimerRegister → Words
  | .count => w
  | .remaining => { w with compare := Core.Timer.remaining (Core.Timer.count system offset) value }
  | .control => { w with control := Core.Timer.control value }
  | .compare => { w with compare := value }

/-- The interrupt line at a system count. -/
def Words.line (w : Words) (system offset : UInt64) : Bool :=
  Core.Timer.line w.control w.compare (Core.Timer.count system offset) == 1

/-- How many ticks until the line is up, if it ever is. -/
def Words.delay (w : Words) (system offset : UInt64) : Option UInt64 :=
  if Core.Timer.armed w.control == 1 then
    some (Core.Timer.delay w.compare (Core.Timer.count system offset))
  else none

/-- What the specification reads. -/
def specRead (t : Timer) (count : UInt64) : TimerRegister → UInt64
  | .count => count
  | .remaining => t.readRemaining count
  | .control => t.readControl count
  | .compare => t.compare

/-- What the specification's timer is after a write. -/
def specWrite (t : Timer) (count value : UInt64) : TimerRegister → Timer
  | .count => t
  | .remaining => t.writeRemaining count value
  | .control => t.writeControl value
  | .compare => { t with compare := value }

private theorem three (value : UInt64) :
    (value &&& 3 = 0 ∨ value &&& 3 = 1 ∨ value &&& 3 = 2 ∨ value &&& 3 = 3) ∧
      (value &&& 3) &&& 1 = value &&& 1 ∧ (value &&& 3) &&& 2 = value &&& 2 := by
  refine ⟨?_, by rw [UInt64.and_assoc]; rfl, by rw [UInt64.and_assoc]; rfl⟩
  have h : (value &&& 3).toNat = value.toNat % 4 := by
    rw [UInt64.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod value.toNat 2
  have : (value &&& 3).toNat = 0 ∨ (value &&& 3).toNat = 1 ∨ (value &&& 3).toNat = 2 ∨
      (value &&& 3).toNat = 3 := by omega
  rcases this with e | e | e | e
  · exact .inl (UInt64.toNat_inj.mp e)
  · exact .inr (.inl (UInt64.toNat_inj.mp e))
  · exact .inr (.inr (.inl (UInt64.toNat_inj.mp e)))
  · exact .inr (.inr (.inr (UInt64.toNat_inj.mp e)))

/-- A read answers as the specification's. -/
theorem read_eq {w : Words} (h : w.Valid) (system offset : UInt64) (r : TimerRegister) :
    w.read system offset r = specRead w.timer (count system offset) r := by
  obtain ⟨control, compare⟩ := w
  cases r with
  | count | remaining | compare => rfl
  | control =>
    simp only [Words.read, code, Core.Timer.read, Core.Timer.count, specRead, Timer.readControl,
      Words.timer, Timer.met, count]
    by_cases hc : compare ≤ system - offset <;>
      rcases h with h | h | h | h <;> simp only at h <;> subst h <;> simp [hc] <;> decide

/-- A write leaves what the specification's does. -/
theorem write_eq {w : Words} (h : w.Valid) (system offset value : UInt64) (r : TimerRegister) :
    (w.write system offset value r).Valid ∧ (w.write system offset value r).timer =
      specWrite w.timer (count system offset) value r := by
  cases r with
  | count | remaining | compare => exact ⟨h, rfl⟩
  | control =>
    obtain ⟨hv, h1, h2⟩ := three value
    refine ⟨hv, ?_⟩
    simp only [Words.write, Core.Timer.control, Words.timer, specWrite, Timer.writeControl, h1, h2]

/-- The line is the specification's. -/
theorem line_eq {w : Words} (h : w.Valid) (system offset : UInt64) :
    w.line system offset = w.timer.line (count system offset) := by
  obtain ⟨control, compare⟩ := w
  simp only [Words.line, Core.Timer.line, Core.Timer.count, Timer.line, Words.timer, Timer.met,
    count]
  by_cases hc : compare ≤ system - offset <;>
    rcases h with h | h | h | h <;> simp only at h <;> subst h <;> simp [hc] <;> decide

/-- The deadline is the specification's. -/
theorem delay_eq {w : Words} (h : w.Valid) (system offset : UInt64) :
    (w.delay system offset).map UInt64.toNat = w.timer.delay (count system offset) := by
  obtain ⟨control, compare⟩ := w
  have hd : (Core.Timer.delay compare (system - offset)).toNat =
      compare.toNat - (system - offset).toNat := by
    unfold Core.Timer.delay
    split
    · next hc => rw [Nat.sub_eq_zero_of_le (UInt64.le_iff_toNat_le.mp hc)]; rfl
    · next hc =>
      rw [UInt64.toNat_sub_of_le]
      rw [UInt64.le_iff_toNat_le] at hc ⊢
      omega
  simp only [Words.delay, Core.Timer.armed, Core.Timer.count, Timer.delay, Words.timer, count]
  rcases h with h | h | h | h <;> simp only at h <;> subst h <;> simp [hd] <;> decide

/-- A write at a system count. -/
structure Write where
  /-- The system count. -/
  system : UInt64
  /-- The register. -/
  register : TimerRegister
  /-- The value. -/
  value : UInt64

/-- The words after a run of writes. -/
def Words.run (offset : UInt64) (writes : List Write) : Words :=
  writes.foldl (fun w e => w.write e.system offset e.value e.register) .reset

/-- The specification's timer after a run of writes. -/
def specRun (offset : UInt64) (writes : List Write) : Timer :=
  writes.foldl (fun t e => specWrite t (count e.system offset) e.value e.register) .reset

/-- What the face keeps, after any run, stands for the specification's timer. -/
theorem run_eq (offset : UInt64) (writes : List Write) :
    (Words.run offset writes).Valid ∧
      (Words.run offset writes).timer = specRun offset writes := by
  have go : ∀ (writes : List Write) (w : Words) (t : Timer), w.Valid → w.timer = t →
      let w := writes.foldl (fun w e => w.write e.system offset e.value e.register) w
      w.Valid ∧ w.timer =
        writes.foldl (fun t e => specWrite t (count e.system offset) e.value e.register) t := by
    intro writes
    induction writes with
    | nil => intro w t h ht; exact ⟨h, ht⟩
    | cons e writes ih =>
      intro w t h ht
      obtain ⟨hv, he⟩ := write_eq h e.system offset e.value e.register
      exact ih _ _ hv (ht ▸ he)
  exact go writes _ _ (.inl rfl) rfl

/-- **The face's timer is the specification's.**  After reset and any run of writes,
at any system counts, every read of every register, the interrupt line and the
deadline are the specification's, at every count. -/
theorem timer_eq_spec (offset : UInt64) (writes : List Write) (system : UInt64) :
    let w := Words.run offset writes
    let t := specRun offset writes
    (∀ r, w.read system offset r = specRead t (count system offset) r) ∧
      w.line system offset = t.line (count system offset) ∧
      (w.delay system offset).map UInt64.toNat = t.delay (count system offset) := by
  obtain ⟨h, ht⟩ := run_eq offset writes
  simp only [← ht]
  exact ⟨read_eq h system offset, line_eq h system offset, delay_eq h system offset⟩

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
