-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/
import Odo.Socket.Impl
import Odo.Socket.Spec
import Odo.VirtioDevice.Refinement

/-!
# Sockets between machines: the core meets its specification
-/

namespace Odo.Refinement.Socket

open Odo.Refinement.Decode (word_eq_iff)
open Odo.Refinement.VirtioDevice (and_ones number_prefix encode_append)
open Odo.Spec.Socket
open Odo.Spec.VirtioDevice

/-! ## The fields of a word -/

/-- A number of `a + b` bytes is one of `a` and one of `b`. -/
theorem number_split (bytes : List UInt8) (b : Nat) : ∀ (a start : Nat),
    number bytes start (a + b) = number bytes start a + 256 ^ a * number bytes (start + a) b
  | 0, start => by simp [number]
  | a + 1, start => by
    have ih := number_split bytes b a (start + 1)
    rw [show a + 1 + b = a + b + 1 by omega]
    simp only [number, ih, Nat.pow_succ, show start + 1 + a = start + (a + 1) by omega]
    generalize number bytes (start + 1) a = x
    generalize number bytes (start + (a + 1)) b = y
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 256 (256 ^ a), Nat.add_assoc]

/-- A number is below 256 to the number of its bytes. -/
theorem number_below (bytes : List UInt8) (start count : Nat) :
    number bytes start count < 256 ^ count := by
  have := number_prefix bytes count 0 start
  rw [Nat.add_zero] at this
  rw [← this]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

/-- The upper bytes of a number. -/
theorem number_upper (bytes : List UInt8) (start a b : Nat) :
    number bytes start (a + b) / 256 ^ a = number bytes (start + a) b := by
  have hl := number_below bytes start a
  rw [number_split, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hl,
    Nat.zero_add]

private theorem shift_toNat (w n : UInt64) (k : Nat) (h : n.toNat = k) (hk : k < 64) :
    (w >>> n).toNat = w.toNat / 2 ^ k := by
  rw [UInt64.toNat_shiftRight, h, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]

section fields

variable {bytes : List UInt8} {word : UInt64} {start : Nat} (h : word.toNat = number bytes start 8)
include h

private theorem low32 : (word &&& 0xffffffff).toNat = number bytes start 4 := by
  rw [and_ones _ _ 32 rfl, h]; exact number_prefix bytes 4 4 start

private theorem high32 : (word >>> 32).toNat = number bytes (start + 4) 4 := by
  rw [shift_toNat _ _ 32 rfl (by decide), h]; exact number_upper bytes start 4 4

private theorem third16 : ((word >>> 32) &&& 0xffff).toNat = number bytes (start + 4) 2 := by
  rw [and_ones _ _ 16 rfl, high32 h]; exact number_prefix bytes 2 2 (start + 4)

private theorem last16 : (word >>> 48).toNat = number bytes (start + 6) 2 := by
  rw [shift_toNat _ _ 48 rfl (by decide), h]; exact number_upper bytes start 6 2

end fields

/-! ## What to do with a packet -/

/-- Reads the word the core answers a packet with. -/
noncomputable def meaning (answer : UInt64) : Action :=
  match answer.toNat with
  | 0 => .refuse
  | 1 => .drop
  | 2 => .reset
  | n + 3 => .pass n

/-- The core's test of whether the receiver is reached is the specification's. -/
private theorem reach_eq {reach : Nat → Bool} {set destination : UInt64} {to : Nat}
    (hr : ∀ j, set.toNat.testBit j = reach j) (h : destination.toNat = to) :
    (decide (3 ≤ destination) && decide ((destination - 3).toNat < 64) &&
      decide ((set >>> (destination - 3) &&& 1).toNat = 1)) =
        decide (3 ≤ to ∧ reach (to - 3) = true) := by
  subst h
  by_cases h3 : 3 ≤ destination.toNat
  · have h3' : (3 : UInt64) ≤ destination := UInt64.le_iff_toNat_le.mpr h3
    have hs : (destination - 3).toNat = destination.toNat - 3 := UInt64.toNat_sub_of_le _ _ h3'
    rw [← hr, hs]
    by_cases hb : destination.toNat - 3 < 64
    · rw [and_ones _ _ 1 rfl, shift_toNat _ _ _ hs hb, Nat.testBit_eq_decide_div_mod_eq]
      simp [h3, h3', hb]
    · have : set.toNat.testBit (destination.toNat - 3) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le set.toNat_lt
          (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hb)))
      simp [hb, this]
  · have h3' : ¬(3 : UInt64) ≤ destination := fun e => h3 (UInt64.le_iff_toNat_le.mp e)
    simp [h3, h3']

/-- **Refinement**: the core does with a packet what the specification says.  `bytes` is the relay's copy
of the header, and `set` has bit `j` where `reach` has machine `j`. -/
theorem judge_eq_spec {reach : Nat → Bool} {own set source destination kind readable writable : UInt64}
    {bytes : List UInt8} (hr : ∀ j, set.toNat.testBit j = reach j) (ho : own.toNat < 2 ^ 32)
    (length : bytes.length = min socketHeader readable.toNat)
    (h0 : source.toNat = number bytes 0 8) (h1 : destination.toNat = number bytes 8 8)
    (h3 : kind.toNat = number bytes 24 8) :
    meaning (Core.Socket.judge own set source destination kind readable writable) =
      action reach own.toNat bytes readable.toNat writable.toNat := by
  have hw : (writable != 0) = decide (writable.toNat ≠ 0) := by
    rw [bne, word_eq_iff, ← decide_not]; rfl
  have hl := low32 h3
  have ht := third16 h3
  have hop := last16 h3
  simp only [Nat.reduceAdd] at ht hop
  have hown : (own + 3).toNat = own.toNat + 3 := by
    rw [UInt64.toNat_add, show (3 : UInt64).toNat = 3 from rfl]; omega
  unfold Core.Socket.judge action
  by_cases hz : writable.toNat ≠ 0
  · simp [hw, hz, meaning]
  simp only [hw, hz, decide_false, Bool.false_or, ite_false, UInt64.lt_iff_toNat_lt,
    UInt64.reduceToNat, decide_eq_true_eq]
  unfold parseSocket
  rw [length]
  by_cases hs : readable.toNat < 44
  · rw [ite_eq_left hs, ite_eq_left (show min socketHeader readable.toNat < socketHeader by
      unfold socketHeader; omega)]
    rfl
  rw [ite_eq_right hs, ite_eq_right (show ¬min socketHeader readable.toNat < socketHeader by
    unfold socketHeader; omega)]
  have room : (readable - 44).toNat = readable.toNat - socketHeader :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt hs))
  simp only [bne, word_eq_iff, ht, hop, hl, h0, hown, room, UInt64.reduceToNat]
  rcases Decidable.em (number bytes 28 2 = 1) with h1t | h1t
  · rcases Decidable.em (number bytes 0 8 = own.toNat + 3) with hsrc | hsrc
    · rw [reach_eq hr h1]
      simp only [h1t, hsrc, address, decide_true, Bool.not_true, Bool.false_eq_true, ite_false,
        ne_eq, not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not]
      have hd : ∀ x y : Action, (if 3 ≤ number bytes 8 8 ∧ reach (number bytes 8 8 - 3) = true
          then meaning destination else x) = if 3 ≤ number bytes 8 8 ∧
            reach (number bytes 8 8 - 3) = true then .pass (number bytes 8 8 - 3) else x := by
        intro x _
        split
        · rename_i h
          obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h.1
          rw [Nat.add_comm] at hn
          simp only [meaning, h1, hn, Nat.add_sub_cancel]
        · rfl
      generalize number bytes 30 2 = op
      generalize number bytes 24 4 = len
      match op with
      | 0 => simp [SocketOperation.ofCode?, meaning]
      | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
        simp only [SocketOperation.ofCode?, apply_ite meaning]
        simp [hd _ .refuse]
        try simp [meaning]
      | n + 8 => simp [SocketOperation.ofCode?, meaning, show 7 < n + 8 by omega]
    · simp [h1t, hsrc, address, meaning]
  · simp [h1t, meaning]

/-! ## The header that somebody gets -/

/-- A header by its words, of which the last has 4 bytes. -/
noncomputable def header (word : UInt64 → UInt64) : List UInt8 :=
  encode 8 (word 0).toNat ++ encode 8 (word 1).toNat ++ encode 8 (word 2).toNat ++
    encode 8 (word 3).toNat ++ encode 8 (word 4).toNat ++ encode 4 (word 5).toNat

/-- Two halves of a word. -/
private theorem halves (low high : UInt64) (h : low.toNat < 2 ^ 32) :
    (low ||| high <<< 32).toNat = low.toNat + 256 ^ 4 * (high.toNat % 2 ^ 32) := by
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, show (32 : UInt64).toNat % 64 = 32 from rfl,
    Nat.shiftLeft_eq, show high.toNat * 2 ^ 32 % 2 ^ 64 = 2 ^ 32 * (high.toNat % 2 ^ 32) by omega,
    Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt h]
  omega

/-- The numbers of the words are different ones. -/
private theorem differ :
    ((1 : UInt64) == 0) = false ∧ ((2 : UInt64) == 0) = false ∧ ((2 : UInt64) == 1) = false ∧
    ((3 : UInt64) == 0) = false ∧ ((3 : UInt64) == 1) = false ∧ ((3 : UInt64) == 2) = false ∧
    ((4 : UInt64) == 0) = false ∧ ((4 : UInt64) == 1) = false ∧ ((4 : UInt64) == 2) = false ∧
    ((4 : UInt64) == 3) = false ∧ ((5 : UInt64) == 0) = false ∧ ((5 : UInt64) == 1) = false ∧
    ((5 : UInt64) == 2) = false ∧ ((5 : UInt64) == 3) = false ∧ ((5 : UInt64) == 4) = false := by
  decide

/-- **Refinement**, for the header of a piece of a packet and for a reset: the core's six words are the
bytes that the specification gives. -/
theorem word_eq_spec {own reset piece source destination ports kind flags taken : UInt64}
    {bytes : List UInt8} (ho : own.toNat < 2 ^ 32) (hp : piece.toNat < 2 ^ 32)
    (h0 : source.toNat = number bytes 0 8) (h1 : destination.toNat = number bytes 8 8)
    (h2 : ports.toNat = number bytes 16 8) (h3 : kind.toNat = number bytes 24 8)
    (h4 : flags.toNat = number bytes 32 8) (h5 : taken.toNat = number bytes 40 4) :
    header (Core.Socket.word · own reset piece source destination ports kind flags taken) =
      if reset = 1 then answered own.toNat bytes else passed bytes piece.toNat := by
  have hown : (own + 3).toNat = own.toNat + 3 := by
    rw [UInt64.toNat_add, show (3 : UInt64).toNat = 3 from rfl]; omega
  have pair (a b c d : Nat) (h : c < 256 ^ a) :
      encode a c ++ encode b d = encode (a + b) (c + 256 ^ a * d) := encode_append a b c d h
  have ht := third16 h3
  have hop := last16 h3
  have hk := high32 h3
  have hf := high32 h4
  have hl := low32 h4
  have p1 := low32 h2
  have p2 := high32 h2
  simp only [Nat.reduceAdd] at ht hop hk hf hl p1 p2
  have b4 := fun start => number_below bytes start 4
  have b2 := fun start => number_below bytes start 2
  simp only [Nat.reducePow] at b4 b2
  unfold header Core.Socket.word
  by_cases hr : reset = 1
  · subst hr
    have w2 : ((ports >>> 32) ||| (ports <<< 32)).toNat =
        number bytes 20 4 + 256 ^ 4 * number bytes 16 4 := by
      rw [halves _ _ (by rw [p2]; exact b4 20), p2, h2]
      exact congrArg _ (congrArg _ (number_prefix bytes 4 4 16))
    have w3 : (((kind >>> 32) &&& 0xffff ||| 0x30000) <<< 32).toNat =
        0 + 256 ^ 4 * (number bytes 28 2 + 256 ^ 2 * 3) := by
      have h16 : ((kind >>> 32) &&& 0xffff ||| 0x30000).toNat =
          number bytes 28 2 + 256 ^ 2 * 3 := by
        have hb := b2 28
        rw [UInt64.toNat_or, ht, show (0x30000 : UInt64).toNat = 2 ^ 16 * 3 from rfl,
          Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt hb]
        omega
      have := halves 0 ((kind >>> 32) &&& 0xffff ||| 0x30000) (by decide)
      rw [h16, Nat.mod_eq_of_lt (by have := b2 28; omega)] at this
      simpa using this
    simp only [beq_self_eq_true, ite_true, answered, address, h1, hown, differ,
      Bool.false_eq_true, ite_false, w2, w3]
    simp only [← pair 4 4 _ _ (b4 20), ← pair 4 4 0 _ (by decide), ← pair 2 2 _ _ (b2 28),
      List.append_assoc]
    rfl
  · have hrb : (reset == 1) = false := by simpa using hr
    have w3 : (piece ||| ((kind >>> 32) <<< 32)).toNat =
        piece.toNat + 256 ^ 4 * (number bytes 28 2 + 256 ^ 2 * number bytes 30 2) := by
      rw [halves _ _ hp, hk, Nat.mod_eq_of_lt (b4 28)]
      exact congrArg _ (congrArg _ (number_split bytes 2 2 28))
    have w4 : ((if kind >>> 48 == 4 then flags &&& 3 else 0) ||| ((flags >>> 32) <<< 32)).toNat =
        (if number bytes 30 2 = 4 then number bytes 32 4 % 4 else 0) +
          256 ^ 4 * number bytes 36 4 := by
      have low : (if kind >>> 48 == 4 then flags &&& 3 else 0).toNat =
          if number bytes 30 2 = 4 then number bytes 32 4 % 4 else 0 := by
        have h4' : (flags &&& 3).toNat = number bytes 32 4 % 4 := by
          rw [and_ones _ _ 2 rfl, h4, number_split bytes 4 4 32]; omega
        simp only [word_eq_iff, hop, UInt64.reduceToNat, decide_eq_true_eq]
        split
        · exact h4'
        · rfl
      rw [halves _ _ (by rw [low]; split <;> omega), low, hf, Nat.mod_eq_of_lt (b4 36)]
    simp only [hr, hrb, passed, h0, h1, h2, h5, beq_self_eq_true, ite_true, differ,
      Bool.false_eq_true, ite_false, w3, w4]
    simp only [← pair 4 4 _ _ hp, ← pair 2 2 _ _ (b2 28),
      ← pair 4 4 (if number bytes 30 2 = 4 then number bytes 32 4 % 4 else 0) _
        (by split <;> omega), List.append_assoc]

/-! ## The data -/

/-- **Refinement**, for how much data goes in a chain of buffers. -/
theorem piece_eq_spec (left writable : UInt64) (h : left.toNat < 2 ^ 32) :
    (Core.Socket.piece left writable).toNat =
      match piece left.toNat writable.toNat with
      | none => 0
      | some n => n + 1 := by
  have hz : (left != 0 && writable == 44) =
      decide (left.toNat ≠ 0 ∧ writable.toNat = 44) := by
    simp [bne, word_eq_iff]
  unfold Core.Socket.piece piece socketHeader
  simp only [hz, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]
  by_cases hs : writable.toNat < 44 ∨ (left.toNat ≠ 0 ∧ writable.toNat = 44)
  · rw [ite_eq_left (by simpa using hs), ite_eq_left hs]; rfl
  · rw [ite_eq_right (by simpa using hs), ite_eq_right hs]
    have hw : (44 : UInt64) ≤ writable := UInt64.le_iff_toNat_le.mpr (by simp; omega)
    have s44 : (writable - 44).toNat = writable.toNat - 44 := UInt64.toNat_sub_of_le _ _ hw
    have s43 : (writable - 43).toNat = writable.toNat - 43 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
    simp only [UInt64.le_iff_toNat_le, s44]
    split
    · rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]; omega
    · rw [s43]; omega

end Odo.Refinement.Socket
