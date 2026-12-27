-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Distributor.Refinement.Registers

/-!
# The interrupt distributor: the core meets its specification

The events that are not register accesses, and what the face's memory keeps true
from reset on, however it is used.
-/

namespace Odo.Refinement.Distributor

open Odo.Spec.Distributor
open Odo.Spec.Lanes

/-! ## Events -/

/-- Moving a line in the face's memory moves it in the distributor. -/
theorem lineTo_eq {m : Banks} {cpu n : Nat} (hc : cpu < m.processors) (level : Bool) :
    (m.lineTo cpu n level).distributor = m.distributor.setLine cpu n level := by
  unfold Banks.lineTo Distributor.setLine
  split
  · exact (modify_absent _ _ _ _ _ (show 32 * m.blocks ≤ n by omega)).symm
  have hi : (UInt64.ofNat (n % 32)).toNat = n % 32 :=
    UInt64.toNat_ofNat_of_lt' (show n % 32 < 2 ^ 64 by omega)
  have hv : (if level then (1 : UInt64) else 0) = 0 ∨ (if level then (1 : UInt64) else 0) = 1 := by
    cases level <;> decide
  have hd : decide ((if level then (1 : UInt64) else 0) = 1) = level := by cases level <;> decide
  have first := set_modify (m := m) (cpu := cpu) (first := n) (count := 1) (w := 1)
    (v := Core.Distributor.risen (m.word (m.bank cpu (n / 32)) 1) (m.word (m.bank cpu (n / 32)) 2)
      (m.word (m.bank cpu (n / 32)) 4) (.ofNat (n % 32)) (if level then 1 else 0)) hc rfl (by omega)
    (fun _ i => { i with latch := i.latch || (i.edge && level && !i.line) }) ?_
  · simp only
    generalize m.set (m.bank cpu (n / 32)) 1 _ = m' at *
    have hp : m'.processors = m.processors := congrArg Distributor.processors first
    rw [putBit_eq (m := m') (by rw [hp]; exact hc) (by decide) hv
      (fun i => { i with line := level })
      (fun i => by rw [hd]; rfl), first, modify_modify]
  intro k hk
  rw [changed_mask _ (by decide)]
  have hr : ∀ l i e : UInt64, (Core.Distributor.risen l i e (.ofNat (n % 32))
      (if level then 1 else 0)).toNat.testBit (k % 32) = (l.toNat.testBit (k % 32) ||
        (decide (k % 32 = n % 32) && e.toNat.testBit (k % 32) && level &&
          !i.toNat.testBit (k % 32))) := by
    intro l i e
    unfold Core.Distributor.risen
    rw [or_testBit, clear_testBit, UInt64.toNat_and, Nat.testBit_and,
      shl_testBit _ (by rw [hi]; omega), hi]
    congr 2
    by_cases h : k % 32 = n % 32
    · cases level <;> simp [h, show n % 32 < 64 by omega]
    · have hb : (if level = true then (1 : UInt64) else 0).toNat.testBit (k % 32 - n % 32) =
          (level && decide (k % 32 - n % 32 = 0)) := by
        cases level
        · simp
        · exact one_testBit _
      rw [hb]
      by_cases hle : n % 32 ≤ k % 32
      · simp [h, show ¬ k % 32 - n % 32 = 0 by omega]
      · simp [h, hle]
  rw [hr]
  by_cases hkn : k = n
  · subst hkn
    rw [ite_eq_left (show k ≤ k ∧ k < k + 1 by omega)]
    simp (decide := true) [irqOf]
  · rw [ite_eq_right (show ¬ (n ≤ k ∧ k < n + 1) by omega)]
    simp (decide := true) [irqOf, show ¬ k % 32 = n % 32 by omega]

/-- Deactivating an interrupt in the face's memory does so in the distributor. -/
theorem deactivate_eq {m : Banks} {cpu n : Nat} (hc : cpu < m.processors) :
    (m.deactivate cpu n).distributor = m.distributor.deactivated cpu n := by
  unfold Banks.deactivate Distributor.deactivated
  split
  · exact (modify_absent _ _ _ _ _ (show 32 * m.blocks ≤ n by omega)).symm
  · exact putBit_eq hc (by decide) (.inl rfl) _ fun _ => rfl

/-- Acknowledging an interrupt in the face's memory does so in the
distributor. -/
theorem acknowledge_eq {m : Banks} {cpu n : Nat} (hc : cpu < m.processors) (source : Nat) :
    (m.acknowledge cpu n source).distributor = m.distributor.acknowledged cpu n source := by
  unfold Banks.acknowledge Distributor.acknowledged
  split
  · exact (modify_absent _ _ _ _ _ (show 32 * m.blocks ≤ n by omega)).symm
  next hx =>
  have two : ((m.putBit cpu n 3 (n % 32) 1).putBit cpu n 1 (n % 32) 0).distributor =
      m.distributor.modify cpu n 1 fun _ i => { i with active := true, latch := false } := by
    rw [putBit_eq (m := m.putBit cpu n 3 (n % 32) 1) hc (by decide) (.inl rfl)
      (fun i => { i with latch := false }) (fun _ => rfl),
      putBit_eq hc (by decide) (.inr rfl) (fun i => { i with active := true }) (fun _ => rfl),
      modify_modify]
  generalize hm : (m.putBit cpu n 3 (n % 32) 1).putBit cpu n 1 (n % 32) 0 = m' at *
  have hp' : cpu < m'.processors := by rw [← hm]; exact hc
  simp only
  split
  · next hs =>
    have hi : (UInt64.ofNat (8 * (n % 8) + source)).toNat = 8 * (n % 8) + source :=
      UInt64.toNat_ofNat_of_lt' (show 8 * (n % 8) + source < 2 ^ 64 by omega)
    rw [Banks.putBit, set_modify (first := n) (count := 1) hp' rfl (by omega)
      (fun _ i => { i with sources := i.sources ^^^ (i.sources &&& 2 ^ source) }) ?_, two,
      modify_modify]
    intro k hk
    rw [changed_targets _ _ _ (.inl (by omega)), ite_eq_right (show ¬ (k % 32 / 8 = n / 8 ∧ 32 ≤ k) by omega)]
    by_cases hq : k % 32 / 8 = n / 8 ∧ k < 16
    · have ho : (irqOf (m'.word (m'.bank cpu (n / 32))) k).sources =
          lane 8 (m'.word (m'.bank cpu (n / 32)) (9 + n / 8)).toNat (k % 8) := by
        simp only [irqOf]
        rw [ite_eq_left hq.2, hq.1, show k % 32 % 8 = k % 8 by omega]
      have hl : lane 8 (Core.Distributor.put (m'.word (m'.bank cpu (n / 32)) (9 + n / 8))
          (.ofNat (8 * (n % 8) + source)) 0).toNat (k % 32 % 8) =
          if k = n then (irqOf (m'.word (m'.bank cpu (n / 32))) k).sources ^^^
            ((irqOf (m'.word (m'.bank cpu (n / 32))) k).sources &&& 2 ^ source)
          else (irqOf (m'.word (m'.bank cpu (n / 32))) k).sources := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [lane_testBit, put_testBit _ (by omega) (.inl rfl), hi]
        by_cases hkn : k = n
        · rw [ite_eq_left hkn, clear_bit, ho, lane_testBit, show k % 32 % 8 = k % 8 by omega]
          by_cases hj : j = source
          · subst hj; rw [ite_eq_left (by omega)]; simp
          · by_cases hj8 : j < 8
            · rw [ite_eq_right (by omega)]; simp [hj]
            · simp [hj8]
        · rw [ite_eq_right hkn, ho, lane_testBit, show k % 32 % 8 = k % 8 by omega]
          by_cases hj8 : j < 8
          · rw [ite_eq_right (by omega)]
          · simp [hj8]
      rw [ite_eq_left hq, hl]
      by_cases hkn : k = n
      · rw [ite_eq_left hkn, ite_eq_left (by omega)]
      · rw [ite_eq_right hkn, ite_eq_right (by omega)]
    · rw [ite_eq_right hq, ite_eq_right (by omega)]
  · next hs =>
    rw [two]
    have hnone : ∀ w k, ¬ (k < 16 ∧ source < 8) → (irqOf w k).sources ^^^
        ((irqOf w k).sources &&& 2 ^ source) = (irqOf w k).sources := by
      intro w k hk
      apply Nat.eq_of_testBit_eq
      intro j
      rw [clear_bit]
      by_cases hj : j = source
      · subst hj
        simp only [irqOf]
        split
        · rw [lane_testBit]; simp [show ¬ j < 8 by omega]
        · simp
      · simp [hj]
    unfold Distributor.modify
    simp only [Distributor.mk.injEq, true_and]
    funext b k
    split
    · next h =>
      have hkn : k = n := by omega
      subst hkn
      have : ((m.distributor.irq b k).sources ^^^
          ((m.distributor.irq b k).sources &&& 2 ^ source)) = (m.distributor.irq b k).sources := by
        by_cases hx : k < 32 * m.blocks ∧ (if k < 32 then b < m.processors else b = 0)
        · rw [show m.distributor.irq b k = irqOf (m.word (m.bank b (k / 32))) k from ite_eq_left hx]
          exact hnone _ _ hs
        · rw [show m.distributor.irq b k = .reset k from ite_eq_right hx]
          simp [Irq.reset]
      simp only [this]
    · rfl

/-- A processor receives in the face's memory what it does in the distributor. -/
theorem receive_eq {m : Banks} (h : m.Valid) {cpu : Nat} (hc : cpu < m.processors) :
    (m.receive cpu).distributor = m.distributor.received cpu := by
  have hb := h.blocks
  have half : ∀ m' : Banks, cpu < m'.processors → ∀ q < 2,
      ((m'.set cpu (9 + q) (Core.Distributor.received (m'.word cpu (9 + q))
        (m'.word cpu (11 + q)))).set cpu (11 + q) 0).distributor =
      m'.distributor.modify cpu (8 * q) 8 fun _ i =>
        { i with sources := i.sources ||| i.sent, sent := 0 } := by
    intro m' hc q hq
    have hbank : ∀ m : Banks, m.bank cpu 0 = cpu := fun _ => rfl
    have one := set_modify (m := m') (cpu := cpu) (block := 0) (first := 8 * q) (count := 8)
      (w := 9 + q)
      (v := Core.Distributor.received (m'.word cpu (9 + q)) (m'.word cpu (11 + q))) hc (by omega)
      (by omega) (fun _ i => { i with sources := i.sources ||| i.sent }) ?_
    · have two := set_modify
        (m := m'.set cpu (9 + q) (Core.Distributor.received (m'.word cpu (9 + q))
          (m'.word cpu (11 + q)))) (cpu := cpu) (block := 0) (first := 8 * q) (count := 8)
        (w := 11 + q) (v := 0) hc (by omega) (by omega) (fun _ i => { i with sent := 0 }) ?_
      · rw [hbank] at one two
        rw [two, one, modify_modify]
      · intro k hk
        rw [changed_sent _ _ (by omega)]
        by_cases hin : 8 * q ≤ k ∧ k < 8 * q + 8
        · rw [ite_eq_left hin, ite_eq_left (by omega)]
          simp [lane]
        · rw [ite_eq_right hin, ite_eq_right (by omega)]
    · intro k hk
      rw [hbank, changed_targets _ _ _ (.inl hq), ite_eq_right (by omega)]
      by_cases hin : 8 * q ≤ k ∧ k < 8 * q + 8
      · rw [ite_eq_left hin, ite_eq_left (by omega)]
        have hs : (irqOf (m'.word cpu) k).sources = lane 8 (m'.word cpu (9 + q)).toNat (k % 8) := by
          simp only [irqOf]
          rw [ite_eq_left (by omega), show k % 32 / 8 = q by omega, show k % 32 % 8 = k % 8 by omega]
        have ht : (irqOf (m'.word cpu) k).sent = lane 8 (m'.word cpu (11 + q)).toNat (k % 8) := by
          simp only [irqOf]
          rw [ite_eq_left (by omega), show k % 32 / 8 = q by omega, show k % 32 % 8 = k % 8 by omega]
        have hl : lane 8 (Core.Distributor.received (m'.word cpu (9 + q))
            (m'.word cpu (11 + q))).toNat (k % 32 % 8) =
            (irqOf (m'.word cpu) k).sources ||| (irqOf (m'.word cpu) k).sent := by
          rw [hs, ht, show k % 32 % 8 = k % 8 by omega]
          apply Nat.eq_of_testBit_eq
          intro j
          unfold Core.Distributor.received
          rw [Nat.testBit_or, lane_testBit, lane_testBit, lane_testBit, or_testBit]
          cases decide (j < 8) <;> simp
        rw [hl]
      · rw [ite_eq_right hin, ite_eq_right (by omega)]
  unfold Banks.receive Distributor.received
  simp only
  rw [half _ (by exact hc) 1 (by decide), half m hc 0 (by decide)]
  unfold Distributor.modify
  simp only [Distributor.mk.injEq, true_and]
  funext b k
  by_cases h0 : k < 8 <;> by_cases h1 : k < 16 <;>
    by_cases hx : k < m.distributor.lines ∧ b = Odo.Spec.Distributor.bank cpu k <;>
    simp [h0, h1, hx, show (8 ≤ k) = ¬ k < 8 by simp] <;> omega

/-- The memory after reset stands for the distributor after reset. -/
theorem reset_eq {processors blocks : Nat} (hp : 1 ≤ processors ∧ processors ≤ 8)
    (hb : 1 ≤ blocks ∧ blocks ≤ 32) :
    (Banks.reset processors blocks).Valid ∧
      (Banks.reset processors blocks).distributor = .reset processors (32 * blocks) := by
  refine ⟨⟨hp, hb, fun b w _ => ?_⟩, ?_⟩
  · simp only [Banks.reset]; split <;> decide
  · unfold Banks.distributor Banks.reset Distributor.reset
    simp only [Distributor.mk.injEq, true_and]
    funext b n
    by_cases h : n < 32 * blocks ∧ (if n < 32 then b < processors else b = 0)
    · rw [ite_eq_left h]
      have hz : ∀ k i, lane k (UInt64.toNat 0) i = 0 := by intros; simp [lane]
      simp only [irqOf, Irq.reset, Banks.bank, isSgi]
      by_cases h32 : n < 32
      · have hbn := h.2
        rw [ite_eq_left h32] at hbn
        have k0 : ∀ n : Fin 32, (0xffff : UInt64).toNat.testBit n.val = decide (n.val < 16) := by
          decide +kernel
        have := k0 ⟨n, h32⟩
        simp (decide := true) only [show n / 32 = 0 by omega, hbn, hz, Nat.mod_eq_of_lt h32,
          show ∀ j, ¬ 5 + j = 0 by omega, show ∀ j, ¬ 5 + j = 4 by omega, this,
          show ∀ j, ¬ 9 + j = 0 by omega, show ∀ j, ¬ 9 + j = 4 by omega,
          show ∀ j, ¬ 11 + j = 0 by omega, show ∀ j, ¬ 11 + j = 4 by omega, ite_true, ite_false,
          or_false, and_true, and_false, ite_self]
        simp
      · simp (decide := true) only [show ¬ n / 32 = 0 by omega, ite_false, false_and, ite_self,
          show ¬ processors + n / 32 - 1 < processors by omega, hz, show ¬ n < 16 by omega]
        simp
    · rw [ite_eq_right h]

private theorem set_valid {m : Banks} (h : m.Valid) {b w : Nat} {v : UInt64}
    (hv : w < 5 → v.toNat < 2 ^ 32) : (m.set b w v).Valid := by
  refine ⟨h.processors, h.blocks, fun b' w' hw => ?_⟩
  simp only [Banks.set]
  split
  · next e => exact hv (e.2 ▸ hw)
  · exact h.masks b' w' hw

private theorem high {x : UInt64} (h : x.toNat < 2 ^ 32) {i : Nat} (hi : 32 ≤ i) :
    x.toNat.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi))

private theorem putBit_valid {m : Banks} (h : m.Valid) (cpu n w : Nat) {place : Nat} {v : UInt64}
    (hp : place < 64) (hq : w < 5 → place < 32) (hv : v = 0 ∨ v = 1) :
    (m.putBit cpu n w place v).Valid := by
  have hi : (UInt64.ofNat place).toNat = place :=
    UInt64.toNat_ofNat_of_lt' (show place < 2 ^ 64 by omega)
  refine set_valid h fun hw => lt_of_bits fun i hi32 => ?_
  have := hq hw
  rw [put_testBit _ (by omega) hv, hi, ite_eq_right (by omega)]
  exact high (h.masks _ _ hw) hi32

/-- Every event keeps the memory as the proofs need it. -/
theorem events_valid {m : Banks} (h : m.Valid) (cpu n source : Nat) (level : Bool) :
    (m.lineTo cpu n level).Valid ∧ (m.acknowledge cpu n source).Valid ∧
      (m.deactivate cpu n).Valid ∧ (m.receive cpu).Valid := by
  have hv : (if level then (1 : UInt64) else 0) = 0 ∨ (if level then (1 : UInt64) else 0) = 1 := by
    cases level <;> decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Banks.lineTo
    split
    · exact h
    · refine putBit_valid (set_valid h fun _ => lt_of_bits fun i hi => ?_) _ _ _ (by omega)
        (fun _ => by omega) hv
      unfold Core.Distributor.risen
      rw [or_testBit, clear_testBit, UInt64.toNat_and, Nat.testBit_and,
        high (h.masks _ 1 (by decide)) hi, high (h.masks _ 4 (by decide)) hi]
      simp
  · unfold Banks.acknowledge
    split
    · exact h
    · have two := putBit_valid (putBit_valid h cpu n 3 (place := n % 32) (by omega)
        (fun _ => by omega) (.inr rfl)) cpu n 1 (place := n % 32) (v := 0) (by omega)
        (fun _ => by omega) (.inl rfl)
      simp only
      split
      · exact putBit_valid two _ _ _ (by omega) (fun _ => by omega) (.inl rfl)
      · exact two
  · unfold Banks.deactivate
    split
    · exact h
    · exact putBit_valid h _ _ _ (by omega) (fun _ => by omega) (.inl rfl)
  · unfold Banks.receive
    exact set_valid (set_valid (set_valid (set_valid h (by omega)) (by omega)) (by omega))
      (by omega)

/-- So does every write. -/
theorem write_valid {m : Banks} (h : m.Valid) (cpu : Nat) (offset value : UInt64)
    {b : UInt64} (hb : b ∈ ([1, 2, 4, 8] : List UInt64)) :
    (m.writeAt cpu offset b value).Valid := by
  unfold Banks.writeAt
  simp only
  split
  · exact h
  split
  · exact ⟨h.processors, h.blocks, h.masks⟩
  split
  · exact sendTo_valid h _ _ _
  split
  · exact h
  · exact set_valid h fun hw => write_lt (h.masks _ _ hw) offset hb hw

/-! ## A whole run -/

/-- Something that changes a distributor. -/
inductive Event where
  /-- A processor writes `value` in `bytes` bytes at `offset`. -/
  | write (offset bytes value : UInt64)
  /-- A device moves the line of interrupt `n`. -/
  | line (n : Nat) (level : Bool)
  /-- A processor acknowledges interrupt `n`, sent by `source`. -/
  | acknowledge (n source : Nat)
  /-- A processor deactivates interrupt `n`. -/
  | deactivate (n : Nat)
  /-- A processor receives what was sent to it. -/
  | receive

/-- The bytes an access may have. -/
noncomputable def accessBytes : List UInt64 := [1, 2, 4, 8]

/-- The memory after an event at processor `cpu`. -/
noncomputable def Banks.step (m : Banks) (cpu : Nat) : Event → Banks
  | .write offset bytes value => m.writeAt cpu offset bytes value
  | .line n level => m.lineTo cpu n level
  | .acknowledge n source => m.acknowledge cpu n source
  | .deactivate n => m.deactivate cpu n
  | .receive => m.receive cpu

/-- The specification's distributor after the same event. -/
noncomputable def specStep (s : Distributor) (cpu : Nat) : Event → Distributor
  | .write offset bytes value => s.write cpu offset.toNat (widthOf bytes) value.toNat
  | .line n level => s.setLine cpu n level
  | .acknowledge n source => s.acknowledged cpu n source
  | .deactivate n => s.deactivated cpu n
  | .receive => s.received cpu

/-- An event that can happen: at a processor there is, with a width there is. -/
def Possible (processors : Nat) (e : Nat × Event) : Prop :=
  e.1 < processors ∧ ∀ offset bytes value, e.2 = .write offset bytes value → bytes ∈ accessBytes

private theorem step_eq {m : Banks} (h : m.Valid) {e : Nat × Event}
    (he : Possible m.processors e) :
    (m.step e.1 e.2).Valid ∧ (m.step e.1 e.2).distributor = specStep m.distributor e.1 e.2 := by
  obtain ⟨cpu, e⟩ := e
  obtain ⟨hc, hb⟩ := he
  cases e with
  | write offset bytes value =>
    have := hb _ _ _ rfl
    exact ⟨write_valid h cpu offset value this, write_eq h hc offset value this⟩
  | line n level => exact ⟨(events_valid h cpu n 0 level).1, lineTo_eq hc level⟩
  | acknowledge n source =>
    exact ⟨(events_valid h cpu n source false).2.1, acknowledge_eq hc source⟩
  | deactivate n => exact ⟨(events_valid h cpu n 0 false).2.2.1, deactivate_eq hc⟩
  | receive => exact ⟨(events_valid h cpu 0 0 false).2.2.2, receive_eq h hc⟩

private theorem specStep_processors (s : Distributor) (cpu : Nat) (e : Event) :
    (specStep s cpu e).processors = s.processors := by
  cases e with
  | write offset bytes value =>
    simp only [specStep, Distributor.write]
    split
    · rfl
    · next r _ => cases r <;> rfl
  | _ => rfl

/-- The memory the face keeps, after any run, stands for the specification's
distributor after the same run. -/
theorem run_eq {processors blocks : Nat} (hp : 1 ≤ processors ∧ processors ≤ 8)
    (hb : 1 ≤ blocks ∧ blocks ≤ 32) (events : List (Nat × Event))
    (he : ∀ e ∈ events, Possible processors e) :
    let m := events.foldl (fun m e => m.step e.1 e.2) (Banks.reset processors blocks)
    m.Valid ∧ m.processors = processors ∧ m.distributor =
      events.foldl (fun s e => specStep s e.1 e.2) (.reset processors (32 * blocks)) := by
  have run : ∀ (events : List (Nat × Event)) (m : Banks) (s : Distributor), m.Valid →
      m.processors = processors → m.distributor = s → (∀ e ∈ events, Possible processors e) →
      let m := events.foldl (fun m e => m.step e.1 e.2) m
      m.Valid ∧ m.processors = processors ∧
        m.distributor = events.foldl (fun s e => specStep s e.1 e.2) s := by
    intro events
    induction events with
    | nil => intro m s h hm hs _; exact ⟨h, hm, hs⟩
    | cons e events ih =>
      intro m s h hm hs he
      obtain ⟨hv, hd⟩ := step_eq h (hm ▸ he e (.head _))
      refine ih _ _ hv ?_ (hs ▸ hd) fun e' h' => he e' (.tail _ h')
      have : (m.step e.1 e.2).distributor.processors = m.distributor.processors := by
        rw [hd, specStep_processors]
      exact this.trans hm
  obtain ⟨hv, hs⟩ := reset_eq hp hb
  exact run events _ _ hv rfl hs he

/-- **The face's distributor is the specification's.**  After reset and any run of
writes and events, by any of the guest's processors, the memory the face keeps
stands for the distributor the specification reaches by the same run, and every
read of every register, at any offset and width, answers alike. -/
theorem distributor_eq_spec {processors blocks : Nat} (hp : 1 ≤ processors ∧ processors ≤ 8)
    (hb : 1 ≤ blocks ∧ blocks ≤ 32) (events : List (Nat × Event))
    (he : ∀ e ∈ events, Possible processors e) :
    let m := events.foldl (fun m e => m.step e.1 e.2) (Banks.reset processors blocks)
    let s := events.foldl (fun s e => specStep s e.1 e.2) (.reset processors (32 * blocks))
    m.distributor = s ∧ ∀ cpu < processors, ∀ offset, ∀ bytes ∈ accessBytes,
      (m.readAt cpu offset bytes).toNat = s.read cpu offset.toNat (widthOf bytes) := by
  obtain ⟨h, hm, hd⟩ := run_eq hp hb events he
  refine ⟨hd, fun cpu hc offset bytes hbytes => ?_⟩
  rw [← hd]
  exact read_eq h (Nat.lt_of_lt_of_eq hc hm.symm) offset hbytes

end Odo.Refinement.Distributor
