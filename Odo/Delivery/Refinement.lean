-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Delivery.Spec
import Odo.Distributor.Refinement.Run

/-!
# Interrupt delivery: the core meets its specification

`offerNext` and `staleAt` are the calls the face makes to choose what a processor is
offered next and what must be taken back.  `delivery_eq_spec` states that they answer
as `Odo.Spec.Delivery` does, after any run.
-/

namespace Odo.Spec.Delivery

open Odo.Spec.Distributor

/-- What `selectBelow` answers. -/
theorem selectBelow_spec (s : Distributor) (cpu : Nat) (held : List Held) : ∀ limit,
    match selectBelow s cpu held limit with
    | none => ∀ m < limit, eligible s cpu held m = false
    | some n => n < limit ∧ eligible s cpu held n = true ∧
        ∀ m < limit, eligible s cpu held m = true →
          (s.get cpu n).priority < (s.get cpu m).priority ∨
            ((s.get cpu n).priority = (s.get cpu m).priority ∧ n ≤ m)
  | 0 => fun m h => absurd h (Nat.not_lt_zero m)
  | limit + 1 => by
    have ih := selectBelow_spec s cpu held limit
    cases hsel : selectBelow s cpu held limit with
    | none =>
      rw [hsel] at ih
      simp only [selectBelow, hsel]
      by_cases he : eligible s cpu held limit = true
      · rw [ite_eq_left he]
        refine ⟨Nat.lt_succ_self _, he, fun m hm hme => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · rw [ih m hlt] at hme; cases hme
        · exact .inr ⟨rfl, Nat.le_refl _⟩
      · rw [ite_eq_right he]
        intro m hm
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · exact ih m hlt
        · exact Bool.eq_false_iff.mpr he
    | some n =>
      rw [hsel] at ih
      obtain ⟨hn, hne, hbest⟩ := ih
      simp only [selectBelow, hsel]
      by_cases hc : (eligible s cpu held limit &&
          decide ((s.get cpu limit).priority < (s.get cpu n).priority)) = true
      · rw [ite_eq_left hc]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        refine ⟨Nat.lt_succ_self _, hc.1, fun m hm hme => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · rcases hbest m hlt hme with h | h <;> exact .inl (by omega)
        · exact .inr ⟨rfl, Nat.le_refl _⟩
      · rw [ite_eq_right hc]
        refine ⟨Nat.lt_succ_of_lt hn, hne, fun m hm hme => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · exact hbest m hlt hme
        · simp only [hme, Bool.true_and, decide_eq_true_eq] at hc
          omega

/-- The selected interrupt exists, is enabled and pending, is not held, and is
the most urgent such interrupt, the lowest number among equals. -/
theorem selected_is_highest_pending_enabled {s : Distributor} {cpu : Nat} {held : List Held}
    {n : Nat} (h : select s cpu held = some n) :
    n < s.lines ∧ (s.get cpu n).enabled = true ∧ (s.get cpu n).pending n = true ∧
      (∀ x ∈ held, x.number ≠ n) ∧
      ∀ m < s.lines, eligible s cpu held m = true →
        (s.get cpu n).priority < (s.get cpu m).priority ∨
          ((s.get cpu n).priority = (s.get cpu m).priority ∧ n ≤ m) := by
  have hs := selectBelow_spec s cpu held s.lines
  rw [show selectBelow s cpu held s.lines = some n from h] at hs
  obtain ⟨hn, he, hbest⟩ := hs
  simp only [eligible, forwards, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
    beq_iff_eq] at he
  exact ⟨hn, he.1.1.1.1.2, he.1.1.1.2, he.2, hbest⟩

end Odo.Spec.Delivery

namespace Odo.Refinement.Distributor

open Odo.Spec.Distributor
open Odo.Spec.Delivery
open Odo.Spec.Lanes
open Odo.Core.Distributor (occupied everyone)

/-- The interrupts of a block that are forwarded to `cpu`, one bit each. -/
noncomputable def Banks.forwardedAt (m : Banks) (cpu block : Nat) : UInt64 :=
  let w := m.word (m.bank cpu block)
  if m.enabled && w 0 != 0 then
    Core.Distributor.forwarded (.ofNat block)
      (Core.Distributor.pending (.ofNat block) (w 1) (w 2) (w 4) (w 9) (w 10))
      (w 0) (w 3) (w 9) (w 10) (w 11) (w 12) (.ofNat cpu) (.ofNat m.processors)
  else 0

/-- The interrupts of a block that are held, one bit each. -/
noncomputable def heldAt (held : List Held) (block : Nat) : UInt64 :=
  held.foldl (fun x h => if h.number / 32 = block then
    Core.Distributor.put x (.ofNat (h.number % 32)) 1 else x) 0

/-- No interrupt, as `urgent` writes it. -/
noncomputable def nothing : UInt64 := 0xffffffffffffffff

/-- The most urgent interrupt among `best` and those of a block. -/
noncomputable def Banks.selectIn (m : Banks) (cpu : Nat) (held : List Held) (best : UInt64) (block : Nat) :
    UInt64 :=
  let forwarded := m.forwardedAt cpu block
  if forwarded = 0 then best
  else (List.range 4).foldl (fun best q =>
    Core.Distributor.urgent forwarded (heldAt held block)
      (m.word (m.bank cpu block) (5 + q)) (.ofNat (32 * block + 8 * q)) best) best

/-- What `cpu` is offered next: the interrupt, or `nothing`. -/
noncomputable def Banks.selectAt (m : Banks) (cpu : Nat) (held : List Held) : UInt64 :=
  (List.range m.blocks).foldl (m.selectIn cpu held) nothing

/-- The offer of a selected interrupt. -/
noncomputable def Banks.offerAt (m : Banks) (cpu : Nat) (selected : UInt64) : Held where
  number := selected.toNat % 1024
  source := if selected.toNat % 1024 < 16 then
      (Core.Distributor.sender (m.word cpu (9 + selected.toNat % 1024 / 8))
        (.ofNat (selected.toNat % 1024)) (.ofNat m.processors)).toNat
    else 0
  priority := selected.toNat / 1024
  progress := .pending

/-- The next offer to `cpu`, if there is one. -/
noncomputable def Banks.offerNext (m : Banks) (cpu : Nat) (held : List Held) : Option Held :=
  if m.selectAt cpu held = nothing then none else some (m.offerAt cpu (m.selectAt cpu held))

/-- Whether an offer must be taken back. -/
noncomputable def Banks.staleAt (m : Banks) (cpu : Nat) (h : Held) : Bool :=
  if h.progress = .active then false
  else if m.blocks ≤ h.number / 32 then true
  else
    let w := m.word (m.bank cpu (h.number / 32))
    let q := h.number % 32 / 8
    Core.Distributor.stale (.ofNat h.number) (.ofNat h.source) (.ofNat h.priority)
      (m.forwardedAt cpu (h.number / 32)) (w (5 + q)) (w (9 + q)) = 1

/-! ## What is forwarded -/

private theorem eight_testBit (cpu : Nat) (hc : cpu < 8) (j k : Nat) (hj : j < 8) (hk : k < 8) :
    (Core.Distributor.eight ((1 : UInt64) <<< UInt64.ofNat cpu)).toNat.testBit (8 * j + k) =
        (2 ^ cpu).testBit k ∧
      (Core.Distributor.eight ((1 : UInt64) <<< UInt64.ofNat cpu * 2 - 1)).toNat.testBit
        (8 * j + k) = (2 ^ (cpu + 1) - 1).testBit k := by
  have : ∀ c j k : Fin 8,
      (Core.Distributor.eight ((1 : UInt64) <<< UInt64.ofNat c)).toNat.testBit (8 * j.val + k.val) =
        (2 ^ c.val).testBit k ∧
      (Core.Distributor.eight ((1 : UInt64) <<< UInt64.ofNat c * 2 - 1)).toNat.testBit
        (8 * j.val + k.val) = (2 ^ (c.val + 1) - 1).testBit k := by decide +kernel
  exact this ⟨cpu, hc⟩ ⟨j, hj⟩ ⟨k, hk⟩

private theorem lowest_iff : ∀ p : Fin 9, ∀ c : Fin 8, c.val < p.val → ∀ v : Fin 256,
    (((v.val ^^^ 2 ^ c.val) &&& (2 ^ (c.val + 1) - 1)) == 0) = (lowest p v == some c.val) := by
  decide +kernel

private theorem aimed_testBit {processors cpu : Nat} (hp : processors ≤ 8) (hc : cpu < processors)
    (t : UInt64) (j : Nat) :
    (Core.Distributor.aimed t (.ofNat cpu)).toNat.testBit j =
      (decide (j < 8) && (lowest processors (lane 8 t.toNat j) == some cpu)) := by
  unfold Core.Distributor.aimed
  simp only
  rw [UInt64.toNat_xor, Nat.testBit_xor, occupied_testBit,
    show (0xff : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < 8
  · have hl : lane 8 ((t ^^^ Core.Distributor.eight ((1 : UInt64) <<< UInt64.ofNat cpu)) &&&
        Core.Distributor.eight ((1 : UInt64) <<< UInt64.ofNat cpu * 2 - 1)).toNat j =
        (lane 8 t.toNat j ^^^ 2 ^ cpu) &&& (2 ^ (cpu + 1) - 1) := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [lane_testBit, Nat.testBit_and, Nat.testBit_xor, lane_testBit]
      by_cases hk : k < 8
      · obtain ⟨h1, h2⟩ := eight_testBit cpu (by omega) j k hj hk
        rw [UInt64.toNat_and, Nat.testBit_and, UInt64.toNat_xor, Nat.testBit_xor, h1, h2]
        simp [hk]
      · simp [hk, Nat.testBit_two_pow_sub_one, show ¬ k < cpu + 1 by omega]
    have := lowest_iff ⟨processors, by omega⟩ ⟨cpu, by omega⟩ hc ⟨_, lane_lt 8 t.toNat j⟩
    simp only at this
    rw [hl, ← this]
    simp only [hj, decide_true, Bool.true_and, bne]
    cases (_ == 0) <;> rfl
  · simp [hj]

private theorem ofNat_block {b : Nat} (hb : b < 32) :
    ((UInt64.ofNat b) == 0) = decide (b = 0) := by
  rw [beq_toNat, UInt64.toNat_ofNat_of_lt' (show b < 2 ^ 64 by omega)]; rfl

/-- `forwardedAt` has the bit of each interrupt that is forwarded. -/
theorem forwardedAt_testBit {m : Banks} (h : m.Valid) {cpu block i : Nat} (hc : cpu < m.processors)
    (hb : block < m.blocks) (hi : i < 32) :
    (m.forwardedAt cpu block).toNat.testBit i = forwards m.distributor cpu (32 * block + i) := by
  have hp := h.processors
  have hbl := h.blocks
  have hg := get_eq h hc (n := 32 * block + i) (by omega)
  rw [show (32 * block + i) / 32 = block by omega] at hg
  obtain ⟨_, hbits⟩ := pending_bits h (m.bank cpu block) block (by omega)
  unfold forwards Banks.forwardedAt
  simp only [hg, show m.distributor.enabled = m.enabled from rfl]
  by_cases h0 : m.word (m.bank cpu block) 0 = 0
  · simp [h0, irqOf, lane]
  rw [show (m.word (m.bank cpu block) 0 != 0) = true from bne_iff_ne.mpr h0, Bool.and_true]
  cases m.enabled with
  | false => simp
  | true =>
    simp only [ite_true, Bool.true_and]
    have hpend := hbits i hi
    simp -failIfUnchanged only at hpend
    generalize Core.Distributor.pending _ _ _ _ _ _ = pend at *
    generalize m.word (m.bank cpu block) = w at *
    have hready : (pend &&& w 0 &&& (w 3 ^^^ 0xffffffffffffffff)).toNat.testBit i =
        ((irqOf w (32 * block + i)).enabled &&
          (irqOf w (32 * block + i)).pending (32 * block + i) &&
          !(irqOf w (32 * block + i)).active) := by
      rw [clear_testBit, UInt64.toNat_and, Nat.testBit_and, hpend]
      simp only [irqOf, show (32 * block + i) % 32 = i by omega]
      rw [Bool.and_comm (Irq.pending _ _)]
    unfold Core.Distributor.forwarded
    simp only
    rw [← hready]
    generalize pend &&& w 0 &&& (w 3 ^^^ 0xffffffffffffffff) = ready
    have h1 : ((UInt64.ofNat m.processors) == 1) = decide (m.processors = 1) := by
      rw [beq_toNat, UInt64.toNat_ofNat_of_lt' (show m.processors < 2 ^ 64 by omega)]; rfl
    rw [ofNat_block (by omega), h1]
    unfold goesTo
    rw [show m.distributor.processors = m.processors from rfl, hg]
    by_cases hz : ready = 0
    · subst hz; simp
    rw [show (ready == 0) = false from beq_eq_false_iff_ne.mpr hz]
    by_cases hb0 : block = 0
    · simp [hb0, hi]
    by_cases hp1 : m.processors = 1
    · simp [hp1, show ¬ 32 * block + i < 32 by omega, show cpu = 0 by omega]
    simp only [hb0, hp1, decide_false, Bool.or_false, Bool.false_eq_true, ite_false,
      show ¬ 32 * block + i < 32 by omega]
    rw [UInt64.toNat_and, Nat.testBit_and]
    congr 1
    simp only [or_testBit, shl_testBit _ (show (8 : UInt64).toNat < 64 by decide),
      shl_testBit _ (show (16 : UInt64).toNat < 64 by decide),
      shl_testBit _ (show (24 : UInt64).toNat < 64 by decide), aimed_testBit hp.2 hc,
      irqOf, show (32 * block + i) % 32 = i by omega, show ¬ 32 * block + i < 32 by omega,
        ite_false]
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    have : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 := by omega
    rcases this with hq | hq | hq | hq <;> rw [hq]
    · simp [show i < 8 by omega, show ¬ 8 ≤ i by omega, show ¬ 16 ≤ i by omega,
        show ¬ 24 ≤ i by omega, show i % 8 = i by omega]
    · simp [show ¬ i < 8 by omega, show 8 ≤ i by omega, show ¬ 16 ≤ i by omega,
        show ¬ 24 ≤ i by omega, show i - 8 < 8 by omega, show i % 8 = i - 8 by omega,
        show i < 64 by omega]
    · simp [show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega, show 16 ≤ i by omega,
        show ¬ 24 ≤ i by omega, show i - 16 < 8 by omega, show i % 8 = i - 16 by omega,
        show i < 64 by omega]
    · simp [show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega,
        show 24 ≤ i by omega, show i - 24 < 8 by omega, show i % 8 = i - 24 by omega,
        show i < 64 by omega]

/-- `heldAt` has the bit of each interrupt that is held. -/
theorem heldAt_testBit (held : List Held) (block : Nat) {i : Nat} (hi : i < 32) :
    (heldAt held block).toNat.testBit i = held.any (·.number == 32 * block + i) := by
  have gen : ∀ (held : List Held) (x : UInt64),
      (held.foldl (fun x h => if h.number / 32 = block then
        Core.Distributor.put x (.ofNat (h.number % 32)) 1 else x) x).toNat.testBit i =
        (x.toNat.testBit i || held.any (·.number == 32 * block + i)) := by
    intro held
    induction held with
    | nil => intro x; simp
    | cons h held ih =>
      intro x
      rw [List.foldl_cons, ih, List.any_cons, ← Bool.or_assoc]
      congr 1
      by_cases hb : h.number / 32 = block
      · have ht : (UInt64.ofNat (h.number % 32)).toNat = h.number % 32 :=
          UInt64.toNat_ofNat_of_lt' (show h.number % 32 < 2 ^ 64 by omega)
        rw [ite_eq_left hb, put_testBit _ (by omega) (.inr rfl), ht]
        by_cases hn : i = h.number % 32
        · rw [ite_eq_left hn,
            show (h.number == 32 * block + i) = true from beq_iff_eq.mpr (by omega)]
          simp
        · rw [ite_eq_right hn, show (h.number == 32 * block + i) = false from
            beq_eq_false_iff_ne.mpr (by omega)]
          simp
      · rw [ite_eq_right hb, show (h.number == 32 * block + i) = false from
          beq_eq_false_iff_ne.mpr (by omega)]
        simp
  simpa [heldAt] using gen held 0

/-! ## What is offered -/

/-- How `urgent` writes an interrupt. -/
noncomputable def written (s : Distributor) (cpu : Nat) : Option Nat → Nat
  | none => 2 ^ 64 - 1
  | some n => (s.get cpu n).priority * 1024 + n

private theorem pick_toNat (ready priorities first i best : UInt64) (hi : i.toNat < 8)
    (hf : first.toNat < 1024) :
    (Core.Distributor.pick ready priorities first i best).toNat =
      if ready.toNat.testBit i.toNat = true ∧
          lane 8 priorities.toNat i.toNat * 1024 + (first.toNat + i.toNat) < best.toNat then
        lane 8 priorities.toNat i.toNat * 1024 + (first.toNat + i.toNat)
      else best.toNat := by
  have h8 : (8 * i).toNat = 8 * i.toNat := by
    rw [UInt64.toNat_mul]; simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have hl : (priorities >>> (8 * i) &&& 0xff).toNat = lane 8 priorities.toNat i.toNat := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, h8, Nat.mod_eq_of_lt (by omega),
      show (0xff : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow]
    rfl
  have hk : ((priorities >>> (8 * i) &&& 0xff) * 1024 + (first + i)).toNat =
      lane 8 priorities.toNat i.toNat * 1024 + (first.toNat + i.toNat) := by
    have := lane_lt 8 priorities.toNat i.toNat
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_add, hl]
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this ⊢
    omega
  have hb : (ready >>> i &&& 1 == 1) = ready.toNat.testBit i.toNat := by
    rw [beq_toNat, UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt (by omega),
      show (1 : UInt64).toNat = 1 from rfl, Nat.testBit, Nat.and_comm, Nat.one_and_eq_mod_two]
    rcases Nat.mod_two_eq_zero_or_one (ready.toNat >>> i.toNat) with h | h <;> rw [h] <;> rfl
  unfold Core.Distributor.pick
  simp only [hb, Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hk]
  split <;> simp_all

private theorem written_lt {s : Distributor} {cpu : Nat} (hp : ∀ n, (s.get cpu n).priority < 256)
    {n : Nat} (hn : n < 1024) : written s cpu (some n) < 2 ^ 18 := by
  have := hp n
  simp only [written]; omega

/-- One interrupt more. -/
private theorem written_step {s : Distributor} {cpu : Nat} {held : List Held}
    (hp : ∀ n, (s.get cpu n).priority < 256) {n best : Nat} (hn : n < 1024)
    (hb : best = written s cpu (selectBelow s cpu held n)) :
    (if eligible s cpu held n = true ∧ (s.get cpu n).priority * 1024 + n < best then
      (s.get cpu n).priority * 1024 + n else best) =
      written s cpu (selectBelow s cpu held (n + 1)) := by
  have hspec := selectBelow_spec s cpu held n
  have hkey := written_lt hp hn
  simp only [written] at hkey
  subst hb
  rw [selectBelow.eq_2]
  cases hsel : selectBelow s cpu held n with
  | none =>
    simp only [written]
    simp only [show (s.get cpu n).priority * 1024 + n < 2 ^ 64 - 1 by omega, and_true]
    split <;> rfl
  | some k =>
    rw [hsel] at hspec
    have hk := hspec.1
    simp only [written, Bool.and_eq_true, decide_eq_true_eq]
    simp only [show (s.get cpu n).priority * 1024 + n < (s.get cpu k).priority * 1024 + k ↔
      (s.get cpu n).priority < (s.get cpu k).priority by omega]
    split <;> rfl

private theorem selectBelow_skip {s : Distributor} {cpu : Nat} {held : List Held} {n : Nat} :
    ∀ k, (∀ i < k, eligible s cpu held (n + i) = false) →
      selectBelow s cpu held (n + k) = selectBelow s cpu held n
  | 0, _ => rfl
  | k + 1, h => by
    rw [← Nat.add_assoc, selectBelow, h k (Nat.lt_succ_self k),
      selectBelow_skip k fun i hi => h i (Nat.lt_succ_of_lt hi)]
    cases selectBelow s cpu held n <;> rfl

/-- Eight interrupts more. -/
private theorem urgent_eq {s : Distributor} {cpu : Nat} {held : List Held}
    (hp : ∀ n, (s.get cpu n).priority < 256) {forwarded mask priorities best : UInt64} {first : Nat}
    (h8 : first % 8 = 0) (hf : first + 8 ≤ 1024)
    (hready : ∀ i < 8, (forwarded.toNat.testBit (first % 32 + i) &&
      !mask.toNat.testBit (first % 32 + i)) = eligible s cpu held (first + i))
    (hprio : ∀ i < 8, lane 8 priorities.toNat i = (s.get cpu (first + i)).priority)
    (hb : best.toNat = written s cpu (selectBelow s cpu held first)) :
    (Core.Distributor.urgent forwarded mask priorities (.ofNat first) best).toNat =
      written s cpu (selectBelow s cpu held (first + 8)) := by
  have hfn : (UInt64.ofNat first).toNat = first :=
    UInt64.toNat_ofNat_of_lt' (show first < 2 ^ 64 by omega)
  have hs : (UInt64.ofNat first &&& 31).toNat = first % 32 := by
    rw [UInt64.toNat_and, hfn, show (31 : UInt64).toNat = 2 ^ 5 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have step : ∀ (i : UInt64) (best : UInt64), i.toNat < 8 →
      best.toNat = written s cpu (selectBelow s cpu held (first + i.toNat)) →
      (Core.Distributor.pick ((forwarded &&& (mask ^^^ 0xffffffffffffffff)) >>>
        (UInt64.ofNat first &&& 31)) priorities (.ofNat first) i best).toNat =
        written s cpu (selectBelow s cpu held (first + (i.toNat + 1))) := by
    intro i best hi hb
    rw [pick_toNat _ _ _ _ _ hi (by omega), hfn, shr_testBit _ (by omega), hs, clear_testBit,
      hready _ hi, hprio _ hi]
    exact written_step hp (by omega) hb
  unfold Core.Distributor.urgent
  simp only
  split
  · next hz =>
    rw [hb, selectBelow_skip 8]
    intro i hi
    have := congrArg (Nat.testBit · i) (congrArg UInt64.toNat (beq_iff_eq.mp hz))
    simp -failIfUnchanged only at this
    rw [UInt64.toNat_and, Nat.testBit_and, shr_testBit _ (by omega), hs, clear_testBit,
      hready i hi, show (0xff : UInt64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.testBit_two_pow_sub_one] at this
    simpa [hi] using this
  exact step 7 _ (by decide) <| step 6 _ (by decide) <| step 5 _ (by decide) <|
    step 4 _ (by decide) <| step 3 _ (by decide) <| step 2 _ (by decide) <|
    step 1 _ (by decide) <| step 0 _ (by decide) hb

/-- No priority is above 255. -/
private theorem priority_lt (m : Banks) (cpu n : Nat) :
    (m.distributor.get cpu n).priority < 256 := by
  have shape : ∀ (p : Prop) [Decidable p] (w : Nat → UInt64),
      (if p then irqOf w n else Irq.reset n).priority < 256 := by
    intro p _ w
    split
    · exact lane_lt 8 _ _
    · exact Nat.two_pow_pos 8
  exact shape _ _

private theorem selectIn_eq {m : Banks} (h : m.Valid) {cpu block : Nat} (hc : cpu < m.processors)
    (hb : block < m.blocks) (held : List Held) {best : UInt64}
    (hbest : best.toNat = written m.distributor cpu (selectBelow m.distributor cpu held
      (32 * block))) :
    (m.selectIn cpu held best block).toNat =
      written m.distributor cpu (selectBelow m.distributor cpu held (32 * (block + 1))) := by
  have hbl := h.blocks
  have ready : ∀ i < 32, ((m.forwardedAt cpu block).toNat.testBit i &&
      !(heldAt held block).toNat.testBit i) =
      eligible m.distributor cpu held (32 * block + i) := fun i hi => by
    rw [forwardedAt_testBit h hc hb hi, heldAt_testBit held block hi]; rfl
  unfold Banks.selectIn
  simp only
  split
  · next hz =>
    rw [hbest, show 32 * (block + 1) = 32 * block + 32 by omega, selectBelow_skip 32]
    intro i hi
    rw [← ready i hi, hz]
    simp
  · have step : ∀ q ≤ 4, ((List.range q).foldl (fun best q =>
        Core.Distributor.urgent (m.forwardedAt cpu block) (heldAt held block)
          (m.word (m.bank cpu block) (5 + q)) (.ofNat (32 * block + 8 * q)) best) best).toNat =
        written m.distributor cpu (selectBelow m.distributor cpu held (32 * block + 8 * q)) := by
      intro q
      induction q with
      | zero => intro _; exact hbest
      | succ q ih =>
        intro hq
        rw [List.range_succ, List.foldl_append]
        refine urgent_eq (priority_lt m cpu) (by omega) (by omega) (fun i hi => ?_)
          (fun i hi => ?_) (ih (by omega))
        · rw [show (32 * block + 8 * q) % 32 + i = 8 * q + i by omega, ready _ (by omega),
            Nat.add_assoc]
        · rw [get_eq h hc (by omega), show (32 * block + 8 * q + i) / 32 = block by omega]
          simp only [irqOf]
          rw [show (32 * block + 8 * q + i) % 32 / 8 = q by omega,
            show (32 * block + 8 * q + i) % 32 % 8 = i by omega]
    exact step 4 (Nat.le_refl 4)

/-- The face selects the interrupt the specification does. -/
theorem selectAt_eq {m : Banks} (h : m.Valid) {cpu : Nat} (hc : cpu < m.processors)
    (held : List Held) :
    (m.selectAt cpu held).toNat =
      written m.distributor cpu (select m.distributor cpu held) := by
  have step : ∀ b ≤ m.blocks, ((List.range b).foldl (m.selectIn cpu held) nothing).toNat =
      written m.distributor cpu (selectBelow m.distributor cpu held (32 * b)) := by
    intro b
    induction b with
    | zero => intro _; rfl
    | succ b ih =>
      intro hb
      rw [List.range_succ, List.foldl_append]
      exact selectIn_eq h hc (by omega) held (ih (by omega))
  exact step _ (Nat.le_refl _)

private theorem sender_near : ∀ p : Fin 9, ∀ v : Fin 256,
    (Core.Distributor.sender (.ofNat v) 0 (.ofNat p)).toNat = (lowest p v).getD 0 := by
  decide +kernel

private theorem sender_eq (w : UInt64) {n p : Nat} (hn : n < 16) (hp : p ≤ 8) :
    (Core.Distributor.sender w (.ofNat n) (.ofNat p)).toNat =
      (lowest p (lane 8 w.toNat (n % 8))).getD 0 := by
  rw [← sender_near ⟨p, by omega⟩ ⟨_, lane_lt 8 _ _⟩]
  have hs : (8 * (UInt64.ofNat n &&& 7)).toNat = 8 * (n % 8) := by
    rw [UInt64.toNat_mul, UInt64.toNat_and,
      UInt64.toNat_ofNat_of_lt' (show n < 2 ^ 64 by omega),
      show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  have : w >>> (8 * (UInt64.ofNat n &&& 7)) &&& everyone (.ofNat p) =
      UInt64.ofNat (lane 8 w.toNat (n % 8)) >>> (8 * ((0 : UInt64) &&& 7)) &&&
        everyone (.ofNat p) := by
    apply UInt64.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro j
    rw [UInt64.toNat_and, UInt64.toNat_and, Nat.testBit_and, Nat.testBit_and, everyone_toNat _ hp,
      Nat.testBit_two_pow_sub_one, shr_testBit _ (by omega), shr_testBit _ (by decide), hs,
      UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (lane_lt 8 _ _) (by decide)),
      show (8 * ((0 : UInt64) &&& 7)).toNat = 0 from rfl, Nat.zero_add, lane_testBit]
    by_cases hj : j < p
    · simp [hj, show j < 8 by omega]
    · simp [hj]
  unfold Core.Distributor.sender
  simp only [this]

/-- What the face offers is what the specification does. -/
theorem offerAt_eq {m : Banks} (h : m.Valid) {cpu : Nat} (hc : cpu < m.processors)
    (held : List Held) :
    m.offerNext cpu held =
      (select m.distributor cpu held).map (offer m.distributor cpu) := by
  unfold Banks.offerNext
  have hs := selectAt_eq h hc held
  have hbl := h.blocks
  cases hsel : select m.distributor cpu held with
  | none =>
    rw [hsel] at hs
    rw [ite_eq_left (UInt64.toNat_inj.mp hs)]; rfl
  | some n =>
    rw [hsel] at hs
    have hn : n < 32 * m.blocks := (selected_is_highest_pending_enabled hsel).1
    have hlt := written_lt (priority_lt m cpu) (n := n) (by omega)
    rw [ite_eq_right (fun e => by rw [e] at hs; rw [← hs] at hlt; exact absurd hlt (by decide))]
    simp only [written] at hs
    have h1 : (m.selectAt cpu held).toNat % 1024 = n := by omega
    have h2 : (m.selectAt cpu held).toNat / 1024 = (m.distributor.get cpu n).priority := by omega
    unfold Banks.offerAt offer
    simp only [h1, h2, Option.map_some, Option.some.injEq, Held.mk.injEq, true_and, and_true]
    simp only [isSgi, decide_eq_true_eq]
    split
    · next h16 =>
      rw [sender_eq _ h16 h.processors.2, get_eq h hc hn, show n / 32 = 0 by omega]
      simp only [irqOf, Banks.bank, h16, ite_true, Nat.mod_eq_of_lt (show n < 32 by omega)]
      rfl
    · rfl

/-- What the face takes back is what the specification does, for an offer whose
numbers are words. -/
theorem staleAt_eq {m : Banks} (h : m.Valid) {cpu : Nat} (hc : cpu < m.processors) {x : Held}
    (hs : x.source < 2 ^ 64) (hp : x.priority < 2 ^ 64) :
    m.staleAt cpu x = stale m.distributor cpu x := by
  have hbl := h.blocks
  unfold Banks.staleAt stale
  cases x.progress with
  | active => rfl
  | pending =>
    rw [ite_eq_right (by decide)]
    simp only [beq_self_eq_true, Bool.true_and]
    split
    · next hx =>
      have : forwards m.distributor cpu x.number = false := by
        unfold forwards Distributor.get Banks.distributor
        simp only
        rw [ite_eq_right (by omega)]
        simp only [Irq.reset, Irq.pending]
        cases isSgi x.number <;> simp
      simp [this]
    · next hx =>
      have hf := forwardedAt_testBit h hc (block := x.number / 32) (i := x.number % 32) (by omega)
        (by omega)
      rw [show 32 * (x.number / 32) + x.number % 32 = x.number by omega] at hf
      have hnum : (UInt64.ofNat x.number).toNat = x.number :=
        UInt64.toNat_ofNat_of_lt' (show x.number < 2 ^ 64 by omega)
      have hsrc : (UInt64.ofNat x.source).toNat = x.source := UInt64.toNat_ofNat_of_lt' hs
      have hpri : (UInt64.ofNat x.priority).toNat = x.priority := UInt64.toNat_ofNat_of_lt' hp
      have one : ∀ (w s : UInt64), s.toNat < 64 →
          (w >>> s &&& 1 == 1) = w.toNat.testBit s.toNat := by
        intro w s hs
        rw [beq_toNat, UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hs,
          show (1 : UInt64).toNat = 1 from rfl, Nat.testBit, Nat.and_comm, Nat.one_and_eq_mod_two]
        rcases Nat.mod_two_eq_zero_or_one (w.toNat >>> s.toNat) with h | h <;> rw [h] <;> rfl
      have h7 : (8 * (UInt64.ofNat x.number &&& 7)).toNat = 8 * (x.number % 8) := by
        rw [UInt64.toNat_mul, UInt64.toNat_and, hnum,
          show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
        omega
      have h31 : (UInt64.ofNat x.number &&& 31).toNat = x.number % 32 := by
        rw [UInt64.toNat_and, hnum, show (31 : UInt64).toNat = 2 ^ 5 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]
      rw [get_eq h hc (by omega)]
      generalize m.word (m.bank cpu (x.number / 32)) = w at *
      have hprio : (w (5 + x.number % 32 / 8) >>> (8 * (UInt64.ofNat x.number &&& 7)) &&& 0xff ==
          UInt64.ofNat x.priority) = ((irqOf w x.number).priority == x.priority) := by
        rw [beq_toNat, UInt64.toNat_and, UInt64.toNat_shiftRight, h7, hpri,
          Nat.mod_eq_of_lt (show 8 * (x.number % 8) < 64 by omega),
          show (0xff : UInt64).toNat = 2 ^ 8 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
        simp only [irqOf, lane, show x.number % 32 % 8 = x.number % 8 by omega]
        rfl
      have hsend : x.number < 16 → (decide (UInt64.ofNat x.source < 8) &&
          (w (9 + x.number % 32 / 8) >>> (8 * (UInt64.ofNat x.number &&& 7) +
            UInt64.ofNat x.source) &&& 1 == 1)) =
          (irqOf w x.number).sources.testBit x.source := by
        intro h16
        simp only [irqOf, h16, ite_true, lane_testBit,
          show x.number % 32 % 8 = x.number % 8 by omega]
        have hlt : decide (UInt64.ofNat x.source < 8) = decide (x.source < 8) := by
          simp only [UInt64.lt_iff_toNat_lt, hsrc]; rfl
        rw [hlt]
        by_cases h8 : x.source < 8
        · have ht : (8 * (UInt64.ofNat x.number &&& 7) + UInt64.ofNat x.source).toNat =
              8 * (x.number % 8) + x.source := by
            rw [UInt64.toNat_add, h7, hsrc]; omega
          rw [one _ _ (by omega), ht]
        · simp [h8]
      have h16 : decide ((16 : UInt64) ≤ UInt64.ofNat x.number) = !isSgi x.number := by
        simp only [isSgi, UInt64.le_iff_toNat_le, hnum]
        rw [← decide_not]
        exact decide_eq_decide.mpr (by
          simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega)
      have hlast : (!isSgi x.number || decide (UInt64.ofNat x.source < 8) &&
          (w (9 + x.number % 32 / 8) >>> (8 * (UInt64.ofNat x.number &&& 7) +
            UInt64.ofNat x.source) &&& 1 == 1)) =
          (!isSgi x.number || (irqOf w x.number).sources.testBit x.source) := by
        by_cases hsgi : x.number < 16
        · rw [hsend hsgi]
        · simp [isSgi, hsgi]
      unfold Core.Distributor.stale
      simp only [one _ _ (show (UInt64.ofNat x.number &&& 31).toNat < 64 by omega), h31, hf, hprio,
        h16, hlast]
      cases _ && _ && _ <;> rfl

/-- An offer whose numbers are words. -/
def Held.InWords (h : Held) : Prop := h.source < 2 ^ 64 ∧ h.priority < 2 ^ 64

/-- **What the face offers and takes back is what the specification does.**  After
reset and any run of writes and events, whatever a processor holds: the interrupt
it is offered next is the one the specification selects, from the same sender and
at the same priority; it is offered nothing only when the specification selects
nothing; and an offer is taken back exactly when the specification's is stale. -/
theorem delivery_eq_spec {processors blocks : Nat} (hp : 1 ≤ processors ∧ processors ≤ 8)
    (hb : 1 ≤ blocks ∧ blocks ≤ 32) (events : List (Nat × Event))
    (he : ∀ e ∈ events, Possible processors e) {cpu : Nat} (hc : cpu < processors)
    (held : List Held) :
    let m := events.foldl (fun m e => m.step e.1 e.2) (Banks.reset processors blocks)
    let s := events.foldl (fun s e => specStep s e.1 e.2) (.reset processors (32 * blocks))
    m.offerNext cpu held = (select s cpu held).map (offer s cpu) ∧
      ∀ h, Held.InWords h → m.staleAt cpu h = stale s cpu h := by
  obtain ⟨h, hm, hd⟩ := run_eq hp hb events he
  simp only [← hd]
  rw [← hm] at hc
  exact ⟨offerAt_eq h hc held, fun x hx => staleAt_eq h hc hx.1 hx.2⟩

end Odo.Refinement.Distributor
