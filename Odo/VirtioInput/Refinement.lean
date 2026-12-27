-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.VirtioDevice.Refinement
import Odo.VirtioInput.Impl
import Odo.VirtioInput.Spec

/-!
# The keyboard and pointer devices: the core's proof

`space_words` proves that a device's configuration is the 17 words that the core gives,
`question_correct` that the core takes a driver's question as `Question.write` does, and
`event_correct` that it writes an event if the device may say it, and never another.
-/

namespace Odo.Refinement.VirtioInput

open Odo.Spec.VirtioInput
open Odo.Spec.VirtioDevice (number encode)
open Odo.Refinement.VirtioDevice (space)

/-- A device as the core has it. -/
noncomputable def device : Kind → UInt64
  | .keyboard => 0
  | .pointer => 1

/-- A question as the core has it. -/
noncomputable def packed (q : Question) : UInt64 := .ofNat (q.select + 256 * q.detail)

/-- The questions that some device answers. -/
private noncomputable def known : List (Nat × Nat) :=
  [(1, 0), (3, 0), (0x11, 1), (0x11, 0x14), (0x11, 2), (0x11, 3), (0x12, 0), (0x12, 1)]

private theorem space_known : ∀ k, ∀ q ∈ known,
    space ((List.range 17).map fun n =>
      Core.VirtioInput.configuration (device k) (packed ⟨q.1, q.2⟩) (.ofNat n)) =
        configuration k ⟨q.1, q.2⟩ := by
  intro k; cases k <;> decide +kernel

private theorem answer_unknown {k : Kind} {s d : Nat} (h : (s, d) ∉ known) :
    k.answer s d = [] := by
  unfold Kind.answer
  split <;> first | rfl | exact absurd (by decide) h

private theorem packed_toNat {q : Question} (hs : q.select < 256) (hd : q.detail < 256) :
    (packed q).toNat = q.select + 256 * q.detail := UInt64.toNat_ofNat_of_lt' (by
  show _ < 2 ^ 64; omega)

/-- The core gives nothing for the other questions. -/
private theorem core_unknown {q : Question} (hs : q.select < 256) (hd : q.detail < 256)
    (h : (q.select, q.detail) ∉ known) (device n : UInt64) :
    Core.VirtioInput.configuration device (packed q) n = if n = 0 then packed q else 0 := by
  have ne : ∀ s d : Nat, (s, d) ∈ known → s < 256 → d < 256 →
      (packed q == .ofNat (s + 256 * d)) = false := by
    intro s d hm h1 h2
    rw [beq_eq_false_iff_ne]
    intro e
    have := congrArg UInt64.toNat e
    rw [packed_toNat hs hd, UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)] at this
    exact h (by rw [show q.select = s by omega, show q.detail = d by omega]; exact hm)
  have l1 : (packed q == 0x0001) = false := ne 1 0 (by decide) (by decide) (by decide)
  have l2 : (packed q == 0x0003) = false := ne 3 0 (by decide) (by decide) (by decide)
  have l3 : (packed q == 0x0111) = false := ne 0x11 1 (by decide) (by decide) (by decide)
  have l4 : (packed q == 0x1411) = false := ne 0x11 0x14 (by decide) (by decide) (by decide)
  have l5 : (packed q == 0x0211) = false := ne 0x11 2 (by decide) (by decide) (by decide)
  have l6 : (packed q == 0x0311) = false := ne 0x11 3 (by decide) (by decide) (by decide)
  have l7 : (packed q == 0x0012) = false := ne 0x12 0 (by decide) (by decide) (by decide)
  have l8 : (packed q == 0x0112) = false := ne 0x12 1 (by decide) (by decide) (by decide)
  unfold Core.VirtioInput.configuration Core.VirtioInput.length Core.VirtioInput.answer
  simp only [l1, l2, l3, l4, l5, l6, l7, l8, Bool.false_eq_true, ite_false, ite_self, beq_iff_eq]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn]

/-- **Refinement**: what a driver reads is the device's configuration. -/
theorem space_words (k : Kind) (q : Question) (hs : q.select < 256) (hd : q.detail < 256) :
    space ((List.range 17).map fun n =>
      Core.VirtioInput.configuration (device k) (packed q) (.ofNat n)) = configuration k q := by
  by_cases h : (q.select, q.detail) ∈ known
  · have := space_known k _ h
    exact this
  · simp only [core_unknown hs hd h]
    unfold configuration
    rw [answer_unknown h]
    have first : encode 8 (packed q).toNat =
        [UInt8.ofNat q.select, UInt8.ofNat q.detail, 0, 0, 0, 0, 0, 0] := by
      rw [packed_toNat hs hd]
      simp only [encode, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
        simp only [UInt8.toNat_ofNat', UInt8.toNat_ofNat] <;> omega
    show encode 8 (packed q).toNat ++ _ = _
    have rest : ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16].map fun n =>
        if UInt64.ofNat n = 0 then packed q else 0) = List.replicate 16 0 := by simp
    rw [first, rest]
    rfl

/-- **Refinement**, for a write to the configuration. -/
theorem question_correct (q : Question) (hs : q.select < 256) (hd : q.detail < 256)
    (offset size value : UInt64) :
    Core.VirtioInput.question (packed q) offset size value =
      packed (q.write offset.toNat size.toNat value.toNat) := by
  have hp := packed_toNat hs hd
  have low : (packed q &&& 0xff).toNat = q.select := by
    rw [VirtioDevice.and_ones _ _ 8 rfl, hp]; omega
  have byte : (value &&& 0xff).toNat = value.toNat % 256 := VirtioDevice.and_ones _ _ 8 rfl
  have eq : ∀ (a : UInt64) (n : Nat), n < 2 ^ 64 → ((a == .ofNat n) = true ↔ a.toNat = n) := by
    intro a n hn
    rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_ofNat_of_lt' hn]
  have e1 : (size == 1) = true ↔ size.toNat = 1 := eq size 1 (by decide)
  have e2 : (offset == 0) = true ↔ offset.toNat = 0 := eq offset 0 (by decide)
  have e3 : (offset == 1) = true ↔ offset.toNat = 1 := eq offset 1 (by decide)
  unfold Core.VirtioInput.question
  by_cases h1 : size.toNat = 1
  · have h1' : (size != 1) = false := by rw [bne_eq_false_iff_eq]; exact beq_iff_eq.mp (e1.mpr h1)
    rw [h1', h1]
    by_cases h2 : offset.toNat = 0
    · rw [ite_eq_right (by decide), ite_eq_left (e2.mpr h2), h2]
      apply UInt64.toNat_inj.mp
      rw [show q.write 0 1 value.toNat = ⟨value.toNat % 256, q.detail⟩ from rfl,
        packed_toNat (q := ⟨value.toNat % 256, q.detail⟩) (Nat.mod_lt _ (by decide)) hd,
        UInt64.toNat_or, byte, UInt64.toNat_shiftLeft,
        UInt64.toNat_shiftRight, hp, show (8 : UInt64).toNat % 64 = 8 from rfl,
        Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
        show (q.select + 256 * q.detail) / 2 ^ 8 = q.detail by omega,
        Nat.mod_eq_of_lt (by omega), Nat.mul_comm q.detail,
        ← Nat.two_pow_add_eq_or_of_lt (show value.toNat % 256 < 2 ^ 8 from Nat.mod_lt _ (by decide))]
      exact Nat.add_comm _ _
    · by_cases h3 : offset.toNat = 1
      · rw [ite_eq_right (by decide), ite_eq_right (mt e2.mp h2), ite_eq_left (e3.mpr h3), h3]
        apply UInt64.toNat_inj.mp
        rw [show q.write 1 1 value.toNat = ⟨q.select, value.toNat % 256⟩ from rfl,
          packed_toNat (q := ⟨q.select, value.toNat % 256⟩) hs (Nat.mod_lt _ (by decide)),
          UInt64.toNat_or, low, UInt64.toNat_shiftLeft, byte, show (8 : UInt64).toNat % 64 = 8 from rfl, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (by omega), Nat.or_comm, Nat.mul_comm,
          ← Nat.two_pow_add_eq_or_of_lt (show q.select < 2 ^ 8 from hs)]
        exact Nat.add_comm _ _
      · rw [ite_eq_right (by decide), ite_eq_right (mt e2.mp h2), ite_eq_right (mt e3.mp h3)]
        unfold Question.write
        split
        · exact absurd ‹_› h2
        · exact absurd ‹_› h3
        · rfl
  · have h1' : (size != 1) = true := by rw [bne_iff_ne]; exact fun e => h1 (e1.mp (by simp [e]))
    rw [h1', ite_eq_left rfl]
    unfold Question.write
    split
    · exact absurd ‹_› h1
    · exact absurd ‹_› h1
    · rfl

/-- An event whose numbers have the sizes that they have on their way to a device. -/
def Small : Event → Prop
  | .report => True
  | .key code _ => code < 2 ^ 16
  | .across place | .downwards place => place < 2 ^ 16
  | .wheel _ steps => -(2 ^ 31) ≤ steps ∧ steps < 2 ^ 31

/-- **Refinement**, for an event: the core gives its 8 bytes as a number if the device may say it,
and a number that no event has if not. -/
theorem event_correct (k : Kind) (e : Event) (h : Small e) :
    (Core.VirtioInput.event (device k) (.ofNat e.type) (.ofNat e.code) (.ofNat e.value)).toNat =
      if k.says e then number e.bytes 0 8 else 2 ^ 64 - 1 := by
  have hc : e.code < 2 ^ 16 := by cases e <;> simp only [Small, Event.code] at h ⊢ <;> (try split) <;> omega
  have hv : e.value < 2 ^ 32 := by
    cases e with
    | key _ down => cases down <;> simp [Event.value]
    | wheel _ steps => simp only [Event.value]; omega
    | _ => simp only [Small, Event.value] at h ⊢ <;> omega
  have ht : e.type < 4 := by cases e <;> simp [Event.type]
  have hN : ∀ n, n < 2 ^ 64 → (UInt64.ofNat n).toNat = n := fun n h => UInt64.toNat_ofNat_of_lt' h
  have eq : ∀ a n : Nat, a < 2 ^ 64 → n < 2 ^ 64 → (UInt64.ofNat a == UInt64.ofNat n) = decide (a = n) := by
    intro a n ha hn
    rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toNat_inj, hN _ ha, hN _ hn, decide_eq_true_iff]
  have written : (UInt64.ofNat e.type ||| (UInt64.ofNat e.code <<< 16) ||| (UInt64.ofNat e.value <<< 32)).toNat =
      number e.bytes 0 8 := by
    have h1 := VirtioDevice.encode_append 2 2 e.type e.code (by omega)
    have h2 := VirtioDevice.encode_append 4 4 (e.type + 256 ^ 2 * e.code) e.value (by omega)
    unfold Event.bytes
    rw [h1, h2]
    have := VirtioDevice.number_of_encode 0 8 8 (e.type + 256 ^ 2 * e.code + 256 ^ 4 * e.value)
      (by omega)
    rw [this]
    simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, hN _ (show e.type < 2 ^ 64 by omega),
      hN _ (show e.code < 2 ^ 64 by omega), hN _ (show e.value < 2 ^ 64 by omega),
      show (16 : UInt64).toNat % 64 = 16 from rfl, show (32 : UInt64).toNat % 64 = 32 from rfl,
      Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (show e.code * 2 ^ 16 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show e.value * 2 ^ 32 < 2 ^ 64 by omega), Nat.or_comm e.type,
      Nat.mul_comm e.code, ← Nat.two_pow_add_eq_or_of_lt (show e.type < 2 ^ 16 by omega),
      Nat.or_comm, Nat.mul_comm e.value, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
    omega
  have may : ∀ b : Bool, b = k.says e →
      (if b then UInt64.ofNat e.type ||| (UInt64.ofNat e.code <<< 16) ||| (UInt64.ofNat e.value <<< 32)
        else 0xffffffffffffffff).toNat = if k.says e then number e.bytes 0 8 else 2 ^ 64 - 1 := by
    intro b hb
    subst hb
    split
    · exact written
    · rfl
  refine may _ ?_
  have le : ∀ a n : Nat, a < 2 ^ 64 → n < 2 ^ 64 →
      decide (UInt64.ofNat a ≤ UInt64.ofNat n) = decide (a ≤ n) := by
    intro a n ha hn
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, UInt64.le_iff_toNat_le, hN _ ha,
      hN _ hn]
  have among : ∀ a n m : Nat, a < 2 ^ 16 → n < 2 ^ 16 → m < 2 ^ 16 →
      decide (UInt64.ofNat a - .ofNat n < .ofNat m) = decide (n ≤ a ∧ a < n + m) := by
    intro a n m ha hn hm
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, UInt64.lt_iff_toNat_lt,
      UInt64.toNat_sub, hN _ (by omega), hN _ (by omega), hN _ (by omega)]
    omega
  cases e with
  | report => cases k <;> decide
  | key code down =>
    have hd : decide (UInt64.ofNat down.toNat ≤ 1) = true := by cases down <;> decide
    cases k
    · have := among code 1 248 h (by decide) (by decide)
      show (decide (UInt64.ofNat down.toNat ≤ 1) && decide (UInt64.ofNat code - 1 < 248)) = isKey code
      rw [hd, Bool.true_and]
      refine this.trans ?_
      unfold isKey
      rw [decide_eq_decide]; omega
    · have := among code 0x110 3 h (by decide) (by decide)
      show (decide (UInt64.ofNat down.toNat ≤ 1) && decide (UInt64.ofNat code - 0x110 < 3)) =
        isButton code
      rw [hd, Bool.true_and]
      refine this.trans ?_
      unfold isButton
      rw [decide_eq_decide]; omega
  | across place =>
    cases k
    · rfl
    · have h : place < 2 ^ 16 := h
      exact le place 32767 (by omega) (by decide)
  | downwards place =>
    cases k
    · rfl
    · have h : place < 2 ^ 16 := h
      exact le place 32767 (by omega) (by decide)
  | wheel sideways steps =>
    cases k
    · rfl
    · have hw : decide (UInt64.ofNat (Event.wheel sideways steps).value ≤ 0xffffffff) = true := by
        refine (le _ 0xffffffff (by omega) (by decide)).trans (decide_eq_true ?_); omega
      have hs : Kind.pointer.says (.wheel sideways steps) = true := decide_eq_true h
      rw [hs]
      cases sideways <;> exact hw

end Odo.Refinement.VirtioInput
