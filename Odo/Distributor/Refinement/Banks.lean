-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Distributor.Refinement.Bits

/-!
# The memory the interrupt distributor's face keeps

`Banks` is that memory, and `readAt`, `writeAt`, `lineTo`, `acknowledge` and
`deactivate` are the calls the face makes, in order.  `distributor` says which
distributor of the specification the memory stands for, and `set_modify` how that
distributor changes when one word does.
-/

namespace Odo.Refinement.Distributor

open Odo.Spec.Distributor
open Odo.Spec.Lanes
open Odo.Core.Distributor (part)

/-- What the face keeps: the banks, the global enable, and the two sizes. -/
structure Banks where
  /-- Word `w` of bank `b`. -/
  word : Nat → Nat → UInt64
  /-- `GICD_CTLR`. -/
  enabled : Bool
  /-- How many processors there are. -/
  processors : Nat
  /-- How many blocks of 32 interrupts there are. -/
  blocks : Nat

/-- The bank that holds `cpu`'s copy of a block: its own for the first, and the
shared ones come after those of all processors. -/
noncomputable def Banks.bank (m : Banks) (cpu block : Nat) : Nat :=
  if block = 0 then cpu else m.processors + block - 1

/-- The memory with one word replaced. -/
noncomputable def Banks.set (m : Banks) (b w : Nat) (v : UInt64) : Banks :=
  { m with word := fun b' w' => if b' = b ∧ w' = w then v else m.word b' w' }

/-- Interrupt `n`, from the words of its bank. -/
noncomputable def irqOf (w : Nat → UInt64) (n : Nat) : Irq :=
  let k := n % 32
  { enabled := (w 0).toNat.testBit k
    latch := (w 1).toNat.testBit k
    line := (w 2).toNat.testBit k
    active := (w 3).toNat.testBit k
    edge := (w 4).toNat.testBit k
    priority := lane 8 (w (5 + k / 8)).toNat (k % 8)
    targets := if n < 32 then 0 else lane 8 (w (9 + k / 8)).toNat (k % 8)
    sources := if n < 16 then lane 8 (w (9 + k / 8)).toNat (k % 8) else 0
    sent := if n < 16 then lane 8 (w (11 + k / 8)).toNat (k % 8) else 0 }

/-- The distributor the memory stands for. -/
noncomputable def Banks.distributor (m : Banks) : Distributor where
  processors := m.processors
  lines := 32 * m.blocks
  enabled := m.enabled
  irq b n :=
    if n < 32 * m.blocks ∧ (if n < 32 then b < m.processors else b = 0) then
      irqOf (m.word (m.bank b (n / 32))) n
    else .reset n

/-- Processor `cpu` reads `bytes` bytes at `offset`. -/
noncomputable def Banks.readAt (m : Banks) (cpu : Nat) (offset bytes : UInt64) : UInt64 :=
  let code := Core.Distributor.register offset bytes
  let kind := part code 0
  let block := (part code 2).toNat
  if kind = 1 then if m.enabled then 1 else 0
  else if kind = 2 then Core.Distributor.type (.ofNat m.blocks) (.ofNat m.processors)
  else if kind = 3 then 0x43b
  else if m.blocks ≤ block then 0
  else
    let w := m.word (m.bank cpu block)
    if kind = 5 then
      Core.Distributor.pending (.ofNat block) (w 1) (w 2) (w 4) (w 9) (w 10)
    else Core.Distributor.read code (w (part code 3).toNat) (.ofNat cpu) (.ofNat m.processors)

/-- Adds `cpu` to those whose sending of interrupt `n` each processor of `targets` is to
receive. -/
noncomputable def Banks.sendTo (m : Banks) (cpu n : Nat) (targets : UInt64) : Banks :=
  (List.range m.processors).foldl (fun m c =>
    if targets.toNat.testBit c then
      m.set c (11 + n / 8)
        (Core.Distributor.put (m.word c (11 + n / 8)) (.ofNat (8 * (n % 8) + cpu)) 1)
    else m) m

/-- Processor `cpu` writes `value` in `bytes` bytes at `offset`. -/
noncomputable def Banks.writeAt (m : Banks) (cpu : Nat) (offset bytes value : UInt64) : Banks :=
  let code := Core.Distributor.register offset bytes
  let kind := part code 0
  let block := (part code 2).toNat
  if kind = 0 then m
  else if kind = 1 then { m with enabled := value % 2 == 1 }
  else if kind = 10 then
    m.sendTo cpu (value.toNat % 16)
      (Core.Distributor.recipients value (.ofNat cpu) (.ofNat m.processors))
  else if m.blocks ≤ block then m
  else
    let b := m.bank cpu block
    let w := (part code 3).toNat
    m.set b w (Core.Distributor.write code (m.word b w) value (.ofNat m.processors))

/-- Word `w` of the bank of `cpu`'s copy of interrupt `n`, with `v` in the place
of the interrupt's bit. -/
noncomputable def Banks.putBit (m : Banks) (cpu n w place : Nat) (v : UInt64) : Banks :=
  let b := m.bank cpu (n / 32)
  m.set b w (Core.Distributor.put (m.word b w) (.ofNat place) v)

/-- A device moves the line of interrupt `n`, as `cpu` sees it. -/
noncomputable def Banks.lineTo (m : Banks) (cpu n : Nat) (level : Bool) : Banks :=
  if m.blocks ≤ n / 32 then m
  else
    let b := m.bank cpu (n / 32)
    let level : UInt64 := if level then 1 else 0
    (m.set b 1 (Core.Distributor.risen (m.word b 1) (m.word b 2) (m.word b 4) (.ofNat (n % 32))
      level)).putBit cpu n 2 (n % 32) level

/-- Processor `cpu` acknowledges interrupt `n`, which `source` sent if it is
software-generated. -/
noncomputable def Banks.acknowledge (m : Banks) (cpu n source : Nat) : Banks :=
  if m.blocks ≤ n / 32 then m
  else
    let m := (m.putBit cpu n 3 (n % 32) 1).putBit cpu n 1 (n % 32) 0
    if n < 16 ∧ source < 8 then m.putBit cpu n (9 + n / 8) (8 * (n % 8) + source) 0 else m

/-- Processor `cpu` deactivates interrupt `n`. -/
noncomputable def Banks.deactivate (m : Banks) (cpu n : Nat) : Banks :=
  if m.blocks ≤ n / 32 then m else m.putBit cpu n 3 (n % 32) 0

/-- Processor `cpu` receives what was sent to it. -/
noncomputable def Banks.receive (m : Banks) (cpu : Nat) : Banks :=
  let half (m : Banks) (q : Nat) :=
    (m.set cpu (9 + q) (Core.Distributor.received (m.word cpu (9 + q)) (m.word cpu (11 + q)))).set
      cpu (11 + q) 0
  half (half m 0) 1

/-- The memory after reset: the software-generated interrupts are enabled and
edge-triggered, and everything else is 0. -/
noncomputable def Banks.reset (processors blocks : Nat) : Banks where
  word b w := if b < processors ∧ (w = 0 ∨ w = 4) then 0xffff else 0
  enabled := false
  processors := processors
  blocks := blocks

/-- What the face keeps true: sizes the registers can hold, and masks of 32 bits
in 64-bit words. -/
structure Banks.Valid (m : Banks) : Prop where
  /-- The distributor serves up to eight processors. -/
  processors : 1 ≤ m.processors ∧ m.processors ≤ 8
  /-- It has up to 1024 interrupts, and at least those of a processor's own. -/
  blocks : 1 ≤ m.blocks ∧ m.blocks ≤ 32
  /-- Words 0 to 4 have a bit for each of 32 interrupts. -/
  masks : ∀ b w, w < 5 → (m.word b w).toNat < 2 ^ 32

/-- An interrupt that exists, as a processor that exists sees it. -/
theorem get_eq {m : Banks} (h : m.Valid) {cpu n : Nat} (hc : cpu < m.processors)
    (hn : n < 32 * m.blocks) :
    m.distributor.get cpu n = irqOf (m.word (m.bank cpu (n / 32))) n := by
  have := h.processors
  unfold Distributor.get Odo.Spec.Distributor.bank Banks.distributor Banks.bank
  by_cases h32 : n < 32
  · simp only [h32, ite_true, hn, hc, and_self, show n / 32 = 0 by omega]
  · simp only [h32, ite_false, hn, and_self, ite_true, show ¬ n / 32 = 0 by omega]

/-- Two copies of interrupts share a bank if they share a block and, below 32, a processor. -/
theorem bank_inj {m : Banks} {cpu b n block : Nat} (hc : cpu < m.processors)
    (hn : if n < 32 then b < m.processors else b = 0) :
    m.bank b (n / 32) = m.bank cpu block ↔
      n / 32 = block ∧ b = Odo.Spec.Distributor.bank cpu n := by
  unfold Banks.bank Odo.Spec.Distributor.bank
  by_cases h32 : n < 32 <;> simp only [h32, ite_true,
    ite_false] at hn ⊢ <;> split <;> split <;> omega

/-- Interrupt `n` after one word of its bank changes. -/
noncomputable def changed (w : Nat → UInt64) (k : Nat) (v : UInt64) (n : Nat) : Irq :=
  irqOf (fun k' => if k' = k then v else w k') n

/-- If a new word changes a run of interrupts as `f` does, the memory changes as
`modify` says. -/
theorem set_modify {m : Banks} {cpu block first count w : Nat} {v : UInt64}
    (hc : cpu < m.processors) (hf : first / 32 = block) (hr : first % 32 + count ≤ 32)
    (f : Nat → Irq → Irq)
    (hv : ∀ n, n / 32 = block → changed (m.word (m.bank cpu block)) w v n =
      if first ≤ n ∧ n < first + count then f (n - first) (irqOf (m.word (m.bank cpu block)) n)
      else irqOf (m.word (m.bank cpu block)) n) :
    (m.set (m.bank cpu block) w v).distributor = m.distributor.modify cpu first count f := by
  unfold Distributor.modify Banks.distributor
  simp only [Distributor.mk.injEq]
  refine ⟨rfl, rfl, rfl, ?_⟩
  funext b n
  by_cases hn : n < 32 * m.blocks ∧ (if n < 32 then b < m.processors else b = 0)
  · have hi := bank_inj (block := block) hc hn.2
    simp only [Banks.set, hn, and_self, ite_true, true_and]
    show irqOf (fun w' => if m.bank b (n / 32) = m.bank cpu block ∧ w' = w then v
      else m.word (m.bank b (n / 32)) w') n = _
    by_cases hb : n / 32 = block ∧ b = Odo.Spec.Distributor.bank cpu n
    · have e := hi.mpr hb
      have := hv n hb.1
      simp only [changed] at this
      simp only [e, true_and]
      rw [this]
      simp only [show (b = Odo.Spec.Distributor.bank cpu n) = True from eq_true hb.2, and_true]
    · have e := mt hi.mp hb
      simp only [e, false_and, ite_false]
      rw [ite_eq_right fun x => hb ⟨by omega, x.2.2⟩]
  · have hne : ¬ (first ≤ n ∧ n < first + count ∧ n < 32 * m.blocks ∧
        b = Odo.Spec.Distributor.bank cpu n) := by
      intro x
      apply hn
      refine ⟨x.2.2.1, ?_⟩
      have := x.2.2.2
      unfold Odo.Spec.Distributor.bank at this
      by_cases h : n < 32
      · rw [ite_eq_left h] at this ⊢; omega
      · rw [ite_eq_right h] at this ⊢; exact this
    simp only [hne, ite_false]
    exact ite_eq_right hn |>.trans (ite_eq_right hn).symm

/-- A run past the last interrupt changes nothing. -/
theorem modify_absent (s : Distributor) (cpu first count : Nat) (f : Nat → Irq → Irq)
    (h : s.lines ≤ first) : s.modify cpu first count f = s := by
  unfold Distributor.modify
  have : ∀ b n, ¬ (first ≤ n ∧ n < first + count ∧ n < s.lines ∧
      b = Odo.Spec.Distributor.bank cpu n) := by intros; omega
  simp only [this, ite_false]

/-- Two changes of the same run are one. -/
theorem modify_modify (s : Distributor) (cpu first count : Nat) (f g : Nat → Irq → Irq) :
    (s.modify cpu first count f).modify cpu first count g =
      s.modify cpu first count fun k i => g k (f k i) := by
  unfold Distributor.modify
  simp only [Distributor.mk.injEq, true_and]
  funext b n
  by_cases h : first ≤ n ∧ n < first + count ∧ n < s.lines ∧ b = Odo.Spec.Distributor.bank cpu n
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h]

/-- An interrupt after one of its bank's masks changes. -/
theorem changed_mask (w : Nat → UInt64) {k : Nat} (hk : k < 5) (v : UInt64) (n : Nat) :
    changed w k v n = { irqOf w n with
      enabled := if 0 = k then v.toNat.testBit (n % 32) else (irqOf w n).enabled
      latch := if 1 = k then v.toNat.testBit (n % 32) else (irqOf w n).latch
      line := if 2 = k then v.toNat.testBit (n % 32) else (irqOf w n).line
      active := if 3 = k then v.toNat.testBit (n % 32) else (irqOf w n).active
      edge := if 4 = k then v.toNat.testBit (n % 32) else (irqOf w n).edge } := by
  simp only [changed, irqOf, show ∀ j, ¬ 5 + j = k by omega, show ∀ j, ¬ 9 + j = k by omega,
    show ∀ j, ¬ 11 + j = k by omega, ite_false, Irq.mk.injEq, true_and, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> split <;> rfl

/-- An interrupt after a word of priorities changes. -/
theorem changed_priority (w : Nat → UInt64) {q : Nat} (hq : q < 4) (v : UInt64) (n : Nat) :
    changed w (5 + q) v n = { irqOf w n with
      priority := if n % 32 / 8 = q then lane 8 v.toNat (n % 32 % 8)
        else (irqOf w n).priority } := by
  simp only [changed, irqOf, show ¬ 0 = 5 + q by omega, show ¬ 1 = 5 + q by omega,
    show ¬ 2 = 5 + q by omega, show ¬ 3 = 5 + q by omega, show ¬ 4 = 5 + q by omega,
    show ∀ j, ¬ 9 + j = 5 + q by omega, show ∀ j, ¬ 11 + j = 5 + q by omega, Nat.add_left_cancel_iff, ite_false, Irq.mk.injEq, true_and,
    and_true]
  split <;> rfl

/-- An interrupt after a word of targets or senders changes. -/
theorem changed_targets (w : Nat → UInt64) {q : Nat} (v : UInt64) (n : Nat)
    (h : q < 2 ∨ 32 ≤ n) :
    changed w (9 + q) v n = { irqOf w n with
      targets := if n % 32 / 8 = q ∧ 32 ≤ n then lane 8 v.toNat (n % 32 % 8)
        else (irqOf w n).targets
      sources := if n % 32 / 8 = q ∧ n < 16 then lane 8 v.toNat (n % 32 % 8)
        else (irqOf w n).sources } := by
  simp only [changed, irqOf, show ¬ 0 = 9 + q by omega, show ¬ 1 = 9 + q by omega,
    show ¬ 2 = 9 + q by omega, show ¬ 3 = 9 + q by omega, show ¬ 4 = 9 + q by omega,
    show ¬ 5 + n % 32 / 8 = 9 + q by omega, Nat.add_left_cancel_iff, ite_false, Irq.mk.injEq,
    true_and]
  refine ⟨?_, ?_, ?_⟩
  · by_cases hq : n % 32 / 8 = q <;> by_cases h' : n < 32 <;>
      simp [hq, h', show (32 ≤ n) = ¬ n < 32 by simp]
  · by_cases hq : n % 32 / 8 = q <;> simp only [hq, ite_true, ite_false, true_and, false_and]
    split <;> rfl
  · by_cases h' : n < 16
    · rw [ite_eq_right (show ¬ 11 + n % 32 / 8 = 9 + q by omega)]
    · simp only [h', ite_false]

/-- An interrupt of a processor's own after a word of what it is to receive changes. -/
theorem changed_sent (w : Nat → UInt64) {q : Nat} (v : UInt64) {n : Nat} (hn : n < 32) :
    changed w (11 + q) v n = { irqOf w n with
      sent := if n % 32 / 8 = q ∧ n < 16 then lane 8 v.toNat (n % 32 % 8)
        else (irqOf w n).sent } := by
  simp only [changed, irqOf, show ¬ 0 = 11 + q by omega, show ¬ 1 = 11 + q by omega,
    show ¬ 2 = 11 + q by omega, show ¬ 3 = 11 + q by omega, show ¬ 4 = 11 + q by omega,
    show ¬ 5 + n % 32 / 8 = 11 + q by omega, Nat.add_left_cancel_iff, ite_false, Irq.mk.injEq,
    true_and, hn, ite_true]
  refine ⟨?_, ?_⟩
  · by_cases h' : n < 16
    · rw [ite_eq_right (show ¬ 9 + n % 32 / 8 = 11 + q by omega)]
    · simp only [h', ite_false]
  · by_cases hq : n % 32 / 8 = q <;> simp only [hq, ite_true, ite_false, true_and, false_and]
    split <;> rfl

/-- A word replaced by itself changes no interrupt. -/
theorem changed_same (w : Nat → UInt64) (k n : Nat) : changed w k (w k) n = irqOf w n := by
  unfold changed
  congr 1
  funext k'
  split
  · next h => rw [h]
  · rfl

/-- A word replaced by itself changes no memory. -/
theorem set_same (m : Banks) (b w : Nat) : m.set b w (m.word b w) = m := by
  unfold Banks.set
  congr 1
  funext b' w'
  split
  · next h => rw [h.1, h.2]
  · rfl

/-- One interrupt's bit put in a mask. -/
theorem putBit_eq {m : Banks} {cpu n w : Nat} (hc : cpu < m.processors) (hw : w < 5)
    {v : UInt64} (hv : v = 0 ∨ v = 1) (f : Irq → Irq)
    (hf : ∀ i : Irq, f i = { i with
      enabled := if 0 = w then decide (v = 1) else i.enabled
      latch := if 1 = w then decide (v = 1) else i.latch
      line := if 2 = w then decide (v = 1) else i.line
      active := if 3 = w then decide (v = 1) else i.active
      edge := if 4 = w then decide (v = 1) else i.edge }) :
    (m.putBit cpu n w (n % 32) v).distributor = m.distributor.modify cpu n 1 fun _ => f := by
  refine set_modify hc rfl (by omega) _ fun k hk => ?_
  have hi : (UInt64.ofNat (n % 32)).toNat = n % 32 :=
    UInt64.toNat_ofNat_of_lt' (show n % 32 < 2 ^ 64 by omega)
  rw [changed_mask _ hw, put_testBit _ (by omega) hv, hi]
  by_cases hkn : k = n
  · subst hkn
    rw [ite_eq_left (show k % 32 = k % 32 from rfl), ite_eq_left (show k ≤ k ∧ k < k + 1 by omega),
      hf]
  · rw [ite_eq_right (show ¬ k % 32 = n % 32 by omega),
      ite_eq_right (show ¬ (n ≤ k ∧ k < n + 1) by omega)]
    have : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by omega
    rcases this with h | h | h | h | h <;> subst h <;> rfl

end Odo.Refinement.Distributor
