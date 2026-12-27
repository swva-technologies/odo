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
import Odo.Power.Impl
import Odo.Power.Spec

/-!
# Power calls: the core meets its specification
-/

namespace Odo.Refinement.Power

open Odo.Spec.Lanes
open Odo.Spec.Power
open Odo.Refinement.Decode (word_eq_iff)

/-- The state two bits stand for. -/
noncomputable def powerOf : Nat → Power
  | 0 => .off
  | 1 => .on
  | 2 => .suspended
  | _ => .pending

/-- The states a word holds, for `count` processors. -/
noncomputable def statesOf (states count : UInt64) : State :=
  (List.range count.toNat).map fun i => powerOf (lane 2 states.toNat i)

/-- The outcome a word stands for, of a call naming this target, entry point and
context. -/
noncomputable def outcomeOf (answer target entry context : UInt64) : Outcome :=
  if answer = 0x100000000 then .start target.toNat entry context
  else if answer = 0x100000001 then .suspend
  else if answer = 0x100000002 then .stop
  else if answer = 0x100000003 then .shutdown
  else if answer = 0x100000004 then .reset
  else .answer answer

theorem statesOf_get (states count : UInt64) (i : Nat) :
    (statesOf states count)[i]? =
      if i < count.toNat then some (powerOf (lane 2 states.toNat i)) else none := by
  unfold statesOf
  by_cases h : i < count.toNat <;> simp [h]

theorem shift_toNat {i : UInt64} (hi : i.toNat < 32) : (2 * i).toNat % 64 = 2 * i.toNat := by
  simp only [UInt64.toNat_mul, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega

theorem stateOf_eq {states i : UInt64} (hi : i.toNat < 32) :
    (Core.Power.stateOf states i).toNat = lane 2 states.toNat i.toNat := by
  unfold Core.Power.stateOf lane
  rw [UInt64.toNat_mod, UInt64.toNat_shiftRight, shift_toNat hi, Nat.shiftRight_eq_div_pow]
  rfl

/-- Two bits, from their two bits. -/
theorem lane_ext {a b i j : Nat}
    (h : ∀ k < 2, a.testBit (2 * i + k) = b.testBit (2 * j + k)) : lane 2 a i = lane 2 b j := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hk : k < 2
  · have := h k hk
    simp only [hk, decide_true, Bool.true_and]
    rw [Nat.add_comm k, Nat.add_comm k]
    exact this
  · simp [hk]

theorem set_lane {states count i state : UInt64} (hc : count.toNat ≤ 32)
    (hs : state.toNat < 4) (j : Nat) (hj : j < count.toNat) :
    lane 2 (Core.Power.set states count i state).toNat j =
      if j = i.toNat then state.toNat else lane 2 states.toNat j := by
  unfold Core.Power.set
  by_cases hi : i < count
  · rw [ite_eq_left hi]
    rw [UInt64.lt_iff_toNat_lt] at hi
    have hi32 : i.toNat < 32 := by omega
    have hold := stateOf_eq (states := states) hi32
    generalize Core.Power.stateOf states i = old at hold
    have bit : ∀ k, (states ^^^ ((old ^^^ state) <<< (2 * i))).toNat.testBit k =
        (states.toNat.testBit k ^^ (decide (k < 64) && (decide (2 * i.toNat ≤ k) &&
          (old.toNat.testBit (k - 2 * i.toNat) ^^ state.toNat.testBit (k - 2 * i.toNat))))) := by
      intro k
      rw [UInt64.toNat_xor, Nat.testBit_xor, UInt64.toNat_shiftLeft, shift_toNat hi32,
        Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, UInt64.toNat_xor, Nat.testBit_xor]
    have small : ∀ k, state.toNat.testBit (2 + k) = false := fun k =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (n := 2) (by decide)
        (Nat.le_add_right 2 k)))
    have oldBit : ∀ k, old.toNat.testBit k =
        (decide (k < 2) && states.toNat.testBit (2 * i.toNat + k)) := by
      intro k
      rw [hold, lane, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm k]
    by_cases hji : j = i.toNat
    · rw [ite_eq_left hji]
      subst hji
      have : state.toNat = lane 2 state.toNat 0 := by
        simp only [lane, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
        exact (Nat.mod_eq_of_lt hs).symm
      rw [this]
      apply lane_ext
      intro k hk
      rw [bit, oldBit, show 2 * i.toNat + k - 2 * i.toNat = k by omega]
      simp [hk, show 2 * i.toNat + k < 64 by omega]
    · rw [ite_eq_right hji]
      apply lane_ext
      intro k hk
      rw [bit]
      by_cases hle : 2 * i.toNat ≤ 2 * j + k
      · obtain ⟨d, hd⟩ : ∃ d, 2 * j + k - 2 * i.toNat = 2 + d :=
          ⟨2 * j + k - 2 * i.toNat - 2, by omega⟩
        rw [hd, oldBit, small]
        simp [show ¬ 2 + d < 2 by omega]
      · simp [hle]
  · rw [ite_eq_right hi]
    rw [UInt64.lt_iff_toNat_lt] at hi
    rw [ite_eq_right (by omega)]

theorem set_eq {states count i state : UInt64} (hc : count.toNat ≤ 32) (hs : state.toNat < 4) :
    statesOf (Core.Power.set states count i state) count =
      (statesOf states count).set i.toNat (powerOf state.toNat) := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_set, statesOf_get, statesOf_get]
  have hl : (statesOf states count).length = count.toNat := by simp [statesOf]
  rw [hl]
  by_cases hj : j < count.toNat
  · rw [ite_eq_left hj, set_lane hc hs j hj]
    by_cases hji : i.toNat = j
    · subst hji; simp [hj]
    · simp [hj, hji, Ne.symm hji]
  · simp only [hj, ite_false]
    by_cases hji : i.toNat = j
    · subst hji; simp [hj]
    · simp [hji]

/-- The argument both read. -/
theorem argument_eq (c : Call) (x : UInt64) : Core.Power.argument c.x0 x = c.argument x := by
  unfold Core.Power.argument Call.argument Call.id
  have h : (c.x0 / 0x40000000 % 2 == 1) = decide (c.x0.toNat % 2 ^ 32 / 2 ^ 30 % 2 = 1) := by
    rw [word_eq_iff]
    simp only [UInt64.toNat_mod, UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod, decide_eq_decide]
    omega
  have m : x % 0x100000000 = x &&& 0xffffffff := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mod, UInt64.toNat_and]
    exact (Nat.and_two_pow_sub_one_eq_mod x.toNat 32).symm
  rw [h, m]
  simp only [decide_eq_true_eq]

/-- `Function.ofId?`, one comparison at a time. -/
theorem ofId_eq (n : Nat) : Function.ofId? n =
    if n = 0x84000001 ∨ n = 0xc4000001 then some .cpuSuspend
    else if n = 0x84000002 then some .cpuOff
    else if n = 0x84000003 ∨ n = 0xc4000003 then some .cpuOn
    else if n = 0x84000004 ∨ n = 0xc4000004 then some .affinityInfo
    else if n = 0x84000008 then some .systemOff
    else if n = 0x84000009 then some .systemReset
    else if n = 0x84000000 then some .version
    else if n = 0x80000000 then some .conventionVersion
    else if n = 0x84000006 then some .migrateInfoType
    else if n = 0x8400000a then some .features
    else if n = 0x80000001 then some .conventionFeatures
    else none := by
  unfold Function.ofId?
  split
  all_goals first
    | rfl
    | simp_all

/-- What the core answers `PSCI_FEATURES`. -/
theorem features_eq (w : UInt64) :
    (if (w == 0x80000000 || w == 0xc4000001 || w == 0xc4000003 || w == 0xc4000004 ||
      (0x84000000 ≤ w && w ≤ 0x8400000a && !(w == 0x84000005 || w == 0x84000007))) = true then
      (0 : UInt64) else 0xffffffffffffffff) = features w.toNat := by
  simp only [word_eq_iff, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod]
  generalize w.toNat = n
  by_cases h : n = 0x84000000 ∨ n = 0x84000001 ∨ n = 0x84000002 ∨ n = 0x84000003 ∨
      n = 0x84000004 ∨ n = 0x84000006 ∨ n = 0x84000008 ∨ n = 0x84000009 ∨ n = 0x8400000a ∨
      n = 0x80000000 ∨ n = 0x80000001 ∨ n = 0xc4000001 ∨ n = 0xc4000003 ∨ n = 0xc4000004
  · rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> rfl
  · have hn : Function.ofId? n = none := by
      rw [ofId_eq]
      repeat rw [ite_eq_right (by omega)]
    rw [features, hn, ite_eq_right]
    · rfl
    · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
        decide_eq_true_eq, decide_eq_false_iff_not]
      omega

/-- What it answers `SMCCC_ARCH_FEATURES`. -/
theorem conventionFeatures_eq (w : UInt64) :
    (if (w == 0x80000000 || w == 0x80000001) = true then (0 : UInt64) else 0xffffffffffffffff) =
      conventionFeatures w.toNat := by
  simp only [word_eq_iff, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, conventionFeatures,
    Bool.or_eq_true, decide_eq_true_eq]
  generalize w.toNat = n
  by_cases h0 : n = 0x80000000
  · subst h0; rfl
  by_cases h1 : n = 0x80000001
  · subst h1; rfl
  have other : ∀ f, Function.ofId? n = some f → f.isConvention = false := by
    intro f hf
    rw [ofId_eq] at hf
    simp only [h0, h1, ite_false] at hf
    repeat' split at hf
    all_goals first
      | (cases hf; rfl)
      | exact absurd hf (by simp)
  rw [ite_eq_right (by omega)]
  split
  · rename_i f hf
    rw [other f hf]; rfl
  · rfl

/-- What a state's two bits say. -/
theorem state_cases (w : UInt64) (h : w.toNat < 4) : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by
  simp only [← UInt64.toNat_inj]
  have : (0 : UInt64).toNat = 0 ∧ (1 : UInt64).toNat = 1 ∧ (2 : UInt64).toNat = 2 ∧
    (3 : UInt64).toNat = 3 := ⟨rfl, rfl, rfl, rfl⟩
  omega

/-- An answer changes no state. -/
theorem answered {a : UInt64} (h : a.toNat < 2 ^ 32 ∨ 2 ^ 63 ≤ a.toNat)
    (states count caller target t entry context : UInt64) :
    (statesOf (Core.Power.next a states count caller target) count,
      outcomeOf a t entry context) = (statesOf states count, .answer a) := by
  have ne : ∀ w : UInt64, 2 ^ 32 ≤ w.toNat → w.toNat < 2 ^ 63 → a ≠ w := by
    intro w h1 h2 e; subst e; omega
  have h0 := ne 0x100000000 (by decide) (by decide)
  have h1 := ne 0x100000001 (by decide) (by decide)
  have h2 := ne 0x100000002 (by decide) (by decide)
  have h3 := ne 0x100000003 (by decide) (by decide)
  have h4 := ne 0x100000004 (by decide) (by decide)
  simp [Core.Power.next, outcomeOf, h0, h1, h2, h3, h4]

/-- The core's answer to a call, with whether its entry point is in RAM. -/
noncomputable def answerTo (m : Spec.MemoryMap.Map) (states count : UInt64) (c : Call) : UInt64 :=
  Core.Power.outcome c.x0 c.x1 c.x2 states count
    (if (Spec.MemoryMap.resolveRam m ⟨c.argument c.x2⟩ 4).toOption.isSome then 1 else 0)

/-- **Refinement**: the core's outcome and next states are the specification's,
for every call, in every state of up to 32 processors. -/
theorem step_eq_spec (m : Spec.MemoryMap.Map) {states count : UInt64} (hc : count.toNat ≤ 32)
    (caller : UInt64) (c : Call) :
    (statesOf (Core.Power.next (answerTo m states count c) states count caller
        (Core.Power.argument c.x0 c.x1)) count,
      outcomeOf (answerTo m states count c) (c.argument c.x1) (c.argument c.x2)
        (c.argument c.x3)) =
    step m (statesOf states count) caller.toNat c := by
  have hid : ∀ w : UInt64, (c.x0 % 0x100000000 == w) = decide (c.id = w.toNat) := by
    intro w; rw [word_eq_iff, UInt64.toNat_mod]; rfl
  have get := statesOf_get states count (c.argument c.x1).toNat
  have off : statesOf 0 count = (statesOf states count).map fun _ => .off := by
    simp only [statesOf, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    show powerOf (0 / 2 ^ (2 * i) % 2 ^ 2) = .off
    rw [Nat.zero_div]; rfl
  unfold answerTo Core.Power.outcome step
  rw [ofId_eq]
  simp only [argument_eq, hid, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Bool.or_eq_true,
    decide_eq_true_eq]
  by_cases h : c.id = 0x84000001 ∨ c.id = 0xc4000001
  · simp only [h, ite_true]
    exact Prod.ext (set_eq hc (by decide)) rfl
  simp only [h, ite_false]
  by_cases h : c.id = 0x84000002
  · simp only [h, ite_true]
    exact Prod.ext (set_eq hc (by decide)) rfl
  simp only [h, ite_false]
  by_cases h : c.id = 0x84000003 ∨ c.id = 0xc4000003
  · simp only [h, ite_true, cpuOn, get, UInt64.lt_iff_toNat_lt]
    by_cases ht : (c.argument c.x1).toNat < count.toNat
    · have hs := stateOf_eq (states := states) (i := c.argument c.x1) (by omega)
      have hl := lane_lt 2 states.toNat (c.argument c.x1).toNat
      rw [← hs] at hl ⊢
      have aligned : (c.argument c.x2 % 4 == 0) = ((c.argument c.x2).toNat % 4 == 0) := by
        rw [word_eq_iff, UInt64.toNat_mod]; rfl
      simp only [ht, ite_true, entryOk, aligned]
      generalize Core.Power.stateOf states (c.argument c.x1) = state at hl
      rcases Bool.eq_false_or_eq_true ((c.argument c.x2).toNat % 4 == 0) with ha | ha
      rotate_left
      · simp only [ha, Bool.false_and, Bool.false_eq_true, ite_false]
        exact answered (by decide) ..
      rcases Bool.eq_false_or_eq_true
        (Spec.MemoryMap.resolveRam m ⟨c.argument c.x2⟩ 4).toOption.isSome with hr | hr
      rotate_left
      · simp only [ha, hr, show ((0 : UInt64) == 1) = false from rfl, Bool.and_false,
          Bool.false_eq_true, ite_false]
        exact answered (by decide) ..
      simp only [ha, hr, ite_true, Bool.true_and, beq_self_eq_true]
      rcases state_cases state hl with h | h | h | h <;> subst h
      · exact Prod.ext (set_eq hc (by decide)) rfl
      · exact answered (by decide) ..
      · exact answered (by decide) ..
      · exact answered (by decide) ..
    · simp only [ht, ite_false]
      exact answered (by decide) ..
  simp only [h, ite_false]
  by_cases h : c.id = 0x84000004 ∨ c.id = 0xc4000004
  · simp only [h, ite_true, affinityInfo, get, UInt64.lt_iff_toNat_lt]
    by_cases ht : (c.argument c.x1).toNat < count.toNat
    · have hs := stateOf_eq (states := states) (i := c.argument c.x1) (by omega)
      have hl := lane_lt 2 states.toNat (c.argument c.x1).toNat
      rw [← hs] at hl ⊢
      simp only [ht, ite_true, decide_true, Bool.true_and, beq_iff_eq]
      generalize Core.Power.stateOf states (c.argument c.x1) = state at hl
      by_cases h0 : c.argument c.x2 = 0
      · simp only [h0, ite_true]
        rcases state_cases state hl with h | h | h | h <;> subst h <;>
          exact answered (by decide) ..
      · simp only [h0, ite_false]
        exact answered (by decide) ..
    · simp only [ht, ite_false, decide_false, Bool.false_and, Bool.false_eq_true]
      exact answered (by decide) ..
  simp only [h, ite_false]
  by_cases h : c.id = 0x84000008
  · simp only [h, ite_true]
    exact Prod.ext off rfl
  simp only [h, ite_false]
  by_cases h : c.id = 0x84000009
  · simp only [h, ite_true]
    exact Prod.ext off rfl
  simp only [h, ite_false]
  by_cases h : c.id = 0x84000000
  · simp only [h, ite_true, true_or]
    rfl
  by_cases h' : c.id = 0x80000000
  · simp only [h', ite_true, or_true]
    rfl
  simp only [h, h', ite_false, or_false]
  by_cases h : c.id = 0x84000006
  · simp only [h, ite_true]
    rfl
  simp only [h, ite_false]
  by_cases h : c.id = 0x8400000a
  · simp only [h, ite_true]
    have e := features_eq (c.argument c.x1)
    simp only [Bool.or_eq_true] at e
    rw [e]
    refine answered ?_ ..
    rw [← e]; split <;> decide
  simp only [h, ite_false]
  by_cases h : c.id = 0x80000001
  · simp only [h, ite_true]
    have e := conventionFeatures_eq (c.argument c.x1)
    simp only [Bool.or_eq_true] at e
    rw [e]
    refine answered ?_ ..
    rw [← e]; split <;> decide
  simp only [h, ite_false]
  rfl

/-- A processor in one state is on after it; any other keeps its state. -/
theorem resumed_eq {states count i from_ : UInt64} (hc : count.toNat ≤ 32)
    (hf : from_.toNat < 4) :
    statesOf (Core.Power.resumed states count i from_) count =
      if (statesOf states count)[i.toNat]? = some (powerOf from_.toNat) then
        (statesOf states count).set i.toNat .on
      else statesOf states count := by
  have get := statesOf_get states count i.toNat
  unfold Core.Power.resumed
  by_cases hi : i.toNat < count.toNat
  · have hs := stateOf_eq (states := states) (i := i) (by omega)
    have hl := lane_lt 2 states.toNat i.toNat
    have inj : ∀ a < 4, ∀ b < 4, powerOf a = powerOf b → a = b := by decide
    have same : (Core.Power.stateOf states i == from_) =
        decide (powerOf (lane 2 states.toNat i.toNat) = powerOf from_.toNat) := by
      rw [word_eq_iff, hs, decide_eq_decide]
      exact ⟨fun h => by rw [h], inj _ hl _ hf⟩
    simp only [get, hi, same, UInt64.lt_iff_toNat_lt, ite_true, Option.some.injEq, decide_true,
      Bool.true_and, decide_eq_true_eq]
    split
    · exact set_eq hc (by decide)
    · rfl
  · simp only [get, hi, UInt64.lt_iff_toNat_lt, ite_false, decide_false, Bool.false_and,
      Bool.false_eq_true, reduceCtorEq]

/-- **Refinement**, for a processor's first instruction after a start. -/
theorem arrived_eq_spec {states count : UInt64} (hc : count.toNat ≤ 32) (i : UInt64) :
    statesOf (Core.Power.resumed states count i 3) count =
      arrived (statesOf states count) i.toNat := resumed_eq hc (by decide)

/-- **Refinement**, for the interrupt that ends a processor's wait. -/
theorem woken_eq_spec {states count : UInt64} (hc : count.toNat ≤ 32) (i : UInt64) :
    statesOf (Core.Power.resumed states count i 2) count =
      woken (statesOf states count) i.toNat := resumed_eq hc (by decide)

/-- The core says which call has an entry point: `CPU_ON`. -/
theorem starts_eq_spec (c : Call) :
    Core.Power.starts c.x0 = 1 ↔ Function.ofId? c.id = some .cpuOn := by
  have hid : ∀ w : UInt64, (c.x0 % 0x100000000 == w) = decide (c.id = w.toNat) := by
    intro w; rw [word_eq_iff, UInt64.toNat_mod]; rfl
  unfold Core.Power.starts
  rw [ofId_eq]
  simp only [hid, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Bool.or_eq_true,
    decide_eq_true_eq]
  by_cases h : c.id = 0x84000003 ∨ c.id = 0xc4000003
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · rw [ite_eq_right h]
    refine ⟨fun h => absurd h (by decide), fun hf => ?_⟩
    simp only [h, ite_false] at hf
    repeat' split at hf
    all_goals exact absurd hf (by simp)

end Odo.Refinement.Power
