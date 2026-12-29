-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Decode.Refinement
import Odo.Watchdog.Impl
import Odo.Watchdog.Spec

/-!
# A watchdog: the core meets its specification

A guest's count stays far from the end of a word: `Odo.Spec.Timer` has the same limit.
-/

namespace Odo.Refinement.Watchdog

open Odo.Refinement.Decode (word_eq_iff)
open Odo.Spec.Watchdog (State pass quiet)

/-- What the Rust face keeps of a watchdog. -/
structure Words where
  /-- Its status, as `WCS` shows it. -/
  status : UInt64
  /-- How many ticks the guest has each time. -/
  ticks : UInt64
  /-- The last count of that time. -/
  last : UInt64

/-- The status of a watchdog. -/
noncomputable def statusOf (s : State) : UInt64 :=
  s.on.toUInt64 ||| s.warns.toUInt64 <<< 1 ||| s.hung.toUInt64 <<< 2

/-- What a watchdog's words stand for. -/
structure Words.Hold (w : Words) (s : State) : Prop where
  /-- Its status. -/
  status : w.status = statusOf s
  /-- Its time. -/
  ticks : w.ticks.toNat = s.ticks
  /-- That is what a register of 32 bits holds. -/
  small : s.ticks < 2 ^ 32
  /-- The last count of it. -/
  last : w.last.toNat = s.last

/-- What the face makes of a watchdog when the guest counts `now`. -/
noncomputable def passed (w : Words) (now : UInt64) : Words :=
  ⟨Core.Watchdog.passStatus w.status w.ticks w.last now, w.ticks,
    Core.Watchdog.passLast w.status w.ticks w.last now⟩

/-- And when the guest writes to a register then. -/
noncomputable def written (w : Words) (register value now : UInt64) : Words :=
  let w := passed w now
  ⟨Core.Watchdog.writeStatus register value w.status,
    Core.Watchdog.writeTicks register value w.ticks,
    Core.Watchdog.writeLast register value w.status w.ticks w.last now⟩

private theorem add_three {a b c : UInt64} (h : a.toNat + b.toNat + c.toNat < 2 ^ 64) :
    (a + b + c).toNat = a.toNat + b.toNat + c.toNat := by
  rw [UInt64.toNat_add, UInt64.toNat_add]; omega

/-- **Refinement**, for the time that passes. -/
theorem pass_eq_spec {w : Words} {s : State} {now : UInt64} (hw : w.Hold s)
    (hn : now.toNat < 2 ^ 63) : (passed w now).Hold (pass s now.toNat) := by
  obtain ⟨status, ticks, last⟩ := w
  obtain ⟨on, warns, hung, each, stop⟩ := s
  obtain ⟨h1, h2, h3, h4⟩ := hw
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h4
  have hlt : last < now ↔ last.toNat < now.toNat := UInt64.lt_iff_toNat_lt
  have hadd : last < now → (last + 1 + ticks).toNat = last.toNat + 1 + ticks.toNat := by
    intro h; rw [hlt] at h; exact add_three (by show _ + 1 + _ < _; omega)
  have hlt' : last < now → (last + 1 + ticks < now ↔ last.toNat + 1 + ticks.toNat < now.toNat) := by
    intro h; rw [UInt64.lt_iff_toNat_lt, hadd h]
  unfold passed Core.Watchdog.passStatus Core.Watchdog.passLast Core.Watchdog.warns
  unfold pass State.warn State.hang
  by_cases h : last < now
  · have hn := hlt.mp h
    by_cases h' : last + 1 + ticks < now
    · have hn' := (hlt' h).mp h'
      cases on <;> cases warns <;> cases hung <;> constructor <;>
        simp_all [statusOf, Bool.toUInt64]
    · have hn' := mt (hlt' h).mpr h'
      cases on <;> cases warns <;> cases hung <;> constructor <;>
        simp [statusOf, Bool.toUInt64, h, h', hn, hn', hadd h, h3]
  · have hn := mt hlt.mpr h
    cases on <;> cases warns <;> cases hung <;> constructor <;>
      simp [statusOf, Bool.toUInt64, h, hn, h3]

/-- What the bits of a status are. -/
private theorem status_bits (on warns hung : Bool) :
    let status := on.toUInt64 ||| warns.toUInt64 <<< 1 ||| hung.toUInt64 <<< 2
    status &&& 1 = on.toUInt64 ∧ status.toNat = on.toNat + 2 * warns.toNat + 4 * hung.toNat ∧
      (status &&& 5 == 1) = (on && !hung) := by
  revert on warns hung; decide

private theorem low (x : UInt64) : (x &&& 0xffffffff).toNat = x.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 32

private theorem word_of_halves (above below : UInt64) :
    (above <<< 32 ||| below &&& 0xffffffff).toNat =
      above.toNat % 2 ^ 32 * 2 ^ 32 + below.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, show (32 : UInt64).toNat % 64 = 32 from rfl, low,
    Nat.shiftLeft_eq,
    show above.toNat * 2 ^ 32 % 2 ^ 64 = 2 ^ 32 * (above.toNat % 2 ^ 32) by omega,
    ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide)), Nat.mul_comm]

private theorem high (x : UInt64) : (x >>> 32).toNat = x.toNat / 2 ^ 32 := by
  rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ 32

/-- The guest has all its time again. -/
private theorem petted {s : State} {on : Bool} {ticks last now : UInt64}
    (hn : now.toNat < 2 ^ 63) (ht : ticks.toNat < 2 ^ 32) :
    (⟨on.toUInt64, ticks, if on.toUInt64 &&& 1 == 1 then now + ticks else last⟩ : Words).Hold
      ((⟨on, s.warns, s.hung, ticks.toNat, last.toNat⟩ : State).petted now.toNat) := by
  have : (now + ticks).toNat = now.toNat + ticks.toNat := by rw [UInt64.toNat_add]; omega
  cases on <;> constructor <;> simp [State.petted, statusOf, Bool.toUInt64, ht, this]

/-- **Refinement**, for a write, at every register and value. -/
theorem write_eq_spec {w : Words} {s : State} {register value now : UInt64} (hw : w.Hold s)
    (hn : now.toNat < 2 ^ 63) :
    (written w register value now).Hold
      (Spec.Watchdog.write s register.toNat value.toNat now.toNat) := by
  have hp := pass_eq_spec hw hn
  unfold written Spec.Watchdog.write
  dsimp only
  generalize passed w now = p at hp ⊢
  generalize pass s now.toNat = q at hp ⊢
  obtain ⟨status, ticks, last⟩ := p
  obtain ⟨on, warns, hung, each, stop⟩ := q
  obtain ⟨h1, h2, h3, h4⟩ := hp
  dsimp only [statusOf] at h1 h2 h3 h4
  subst h1 h2 h4
  have hon := (status_bits on warns hung).1
  have hv : (value &&& 1) = (decide (value.toNat % 2 = 1)).toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, show (1 : UInt64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    rcases Nat.mod_two_eq_zero_or_one value.toNat with h | h <;> simp [h, Bool.toUInt64]
  have ha : ∀ on : Bool, on.toUInt64 &&& 1 = on.toUInt64 := by decide
  unfold Core.Watchdog.writeStatus Core.Watchdog.writeTicks Core.Watchdog.writeLast
    Core.Watchdog.writeStatus Core.Watchdog.writeTicks
  unfold Spec.Watchdog.control Spec.Watchdog.offset Spec.Watchdog.pet Spec.Watchdog.compareLow
    Spec.Watchdog.compareHigh
  by_cases r0 : register = 0
  · subst r0
    simpa [hv, ha] using petted (s := ⟨on, warns, hung, 0, 0⟩)
      (on := decide (value.toNat % 2 = 1)) (last := last) hn h3
  have n0 : register.toNat ≠ 0 := fun h => r0 (UInt64.toNat_inj.mp h)
  by_cases r8 : register = 8
  · subst r8
    have := petted (s := ⟨on, warns, hung, 0, 0⟩) (on := on) (last := last)
      (ticks := value &&& 0xffffffff) hn (by rw [low]; omega)
    rw [low] at this
    simpa [hon, ha] using this
  have n8 : register.toNat ≠ 8 := fun h => r8 (UInt64.toNat_inj.mp h)
  by_cases r1 : register = 0x1000
  · subst r1
    simpa [hon, ha] using petted (s := ⟨on, warns, hung, 0, 0⟩) (on := on) (last := last) hn h3
  have n1 : register.toNat ≠ 0x1000 := fun h => r1 (UInt64.toNat_inj.mp h)
  by_cases r2 : register = 0x10
  · subst r2
    have := word_of_halves (last >>> 32) value
    rw [high, Nat.mod_eq_of_lt (a := last.toNat / 2 ^ 32) (by have := last.toNat_lt; omega)] at this
    constructor <;> simp [statusOf, h3]
    exact this
  have n2 : register.toNat ≠ 0x10 := fun h => r2 (UInt64.toNat_inj.mp h)
  by_cases r3 : register = 0x14
  · subst r3
    constructor <;> simp [statusOf, h3]
    exact word_of_halves value last
  have n3 : register.toNat ≠ 0x14 := fun h => r3 (UInt64.toNat_inj.mp h)
  constructor <;> simp [statusOf, h3, r0, r8, r1, r2, r3, n0, n8, n1, n2, n3]

/-- **Refinement**, for a read, at every register. -/
theorem read_eq_spec {w : Words} {s : State} {register now : UInt64} (hw : w.Hold s)
    (hn : now.toNat < 2 ^ 63) :
    (let w := passed w now; Core.Watchdog.read register w.status w.ticks w.last).toNat =
      Spec.Watchdog.read s register.toNat now.toNat := by
  have hp := pass_eq_spec hw hn
  unfold Spec.Watchdog.read
  dsimp only
  generalize passed w now = p at hp ⊢
  generalize pass s now.toNat = q at hp ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have hs := (status_bits q.on q.warns q.hung).2.1
  unfold Core.Watchdog.read Spec.Watchdog.control Spec.Watchdog.offset Spec.Watchdog.compareLow
    Spec.Watchdog.compareHigh Spec.Watchdog.identification Spec.Watchdog.identity
  simp only [word_eq_iff register 0, word_eq_iff register 8, word_eq_iff register 0x10,
    word_eq_iff register 0x14, word_eq_iff register 0xfcc, word_eq_iff register 0x1fcc,
    decide_eq_true_eq, Bool.or_eq_true, List.mem_cons, List.not_mem_nil, or_false,
    UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  repeat' split
  · rw [h1]; exact hs
  · exact h2
  · rw [low, h4]
  · rw [high, h4]
  · rfl
  · rfl

/-- **Refinement**, for how long it says nothing new. -/
theorem quiet_eq_spec {w : Words} {s : State} {now : UInt64} (hw : w.Hold s)
    (hn : now.toNat < 2 ^ 63) :
    (let w := passed w now; Core.Watchdog.quiet w.status w.last now).toNat =
      (quiet s now.toNat).getD (2 ^ 64 - 1) := by
  have hp := pass_eq_spec hw hn
  have hl : (pass s now.toNat).on = true → (pass s now.toNat).hung = false →
      now.toNat ≤ (pass s now.toNat).last := by
    obtain ⟨on, warns, hung, each, last⟩ := s
    cases on <;> cases warns <;> cases hung <;>
      simp only [pass, State.warn, State.hang] <;> (repeat' split) <;> simp_all <;> omega
  unfold quiet Core.Watchdog.quiet
  dsimp only
  generalize passed w now = p at hp ⊢
  generalize pass s now.toNat = q at hp hl ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have hs := (status_bits q.on q.warns q.hung).2.2
  rw [h1]
  unfold statusOf
  rw [hs]
  cases h5 : q.on <;> cases h6 : q.hung <;> simp
  rw [← h4, UInt64.toNat_sub_of_le]
  rw [UInt64.le_iff_toNat_le, h4]; exact hl h5 h6

end Odo.Refinement.Watchdog
