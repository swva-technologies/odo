-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Sha256.Impl
import Odo.Sha256.Spec

/-!
# SHA-256: the core meets its specification

`hash` is the loops around the core's functions, as `rust/odo-core-sha256` runs
them.  `sha256_eq_spec` says that they compute the specification's hash of every
message shorter than `2 ^ 61` bytes, which is as long as the standard allows.
-/

namespace Odo.Spec.Sha256

/-! ## What the definitions give -/

/-- A schedule has as many words as were asked for. -/
theorem schedule_size (block : Nat → UInt32) (n : Nat) : (schedule block n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [schedule, ih]

/-- Word `t` of a schedule does not depend on how many words follow it. -/
theorem schedule_getD (block : Nat → UInt32) {t n : Nat} (h : t < n) :
    (schedule block n).getD t 0 = (schedule block (t + 1)).getD t 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : t = n
    · rw [e]
    · have hs := schedule_size block n
      rw [← ih (by omega)]
      conv => lhs; unfold schedule
      simp [Array.getElem?_push, hs, e]

/-- The schedule's words, as the standard gives them. -/
theorem schedule_word (block : Nat → UInt32) {t n : Nat} (h : t < n) :
    (schedule block n).getD t 0 =
      let w := fun t => (schedule block n).getD t 0
      if t < 16 then block t else
        smallSigma1 (w (t - 2)) + w (t - 7) + smallSigma0 (w (t - 15)) + w (t - 16) := by
  have hs := schedule_size block t
  rw [schedule_getD block h]
  conv => lhs; unfold schedule
  have he : ∀ i, 0 < i → 16 ≤ t → (schedule block n).getD (t - i) 0 =
      (schedule block t).getD (t - i) 0 := fun i hi ht => by
    rw [schedule_getD block (show t - i < n by omega),
      schedule_getD block (show t - i < t by omega)]
  by_cases h16 : t < 16
  · simp [h16, hs, Array.getElem_push]
  · simp only [h16, ite_false]
    rw [he 2 (by omega) (by omega), he 7 (by omega) (by omega), he 15 (by omega) (by omega),
      he 16 (by omega) (by omega)]
    simp [hs, Array.getElem_push]

/-- A padded message is whole blocks: one more than the message fills, or two
if the length does not fit after it. -/
theorem pad_length (m : List UInt8) :
    (pad m).length = 64 * (m.length / 64 + if m.length % 64 < 56 then 1 else 2) := by
  simp only [pad, List.length_append, List.length_replicate, List.length_map, List.length_range,
    List.length_cons, List.length_nil]
  split <;> omega

/-- Byte `k` of a padded message. -/
theorem pad_getD (m : List UInt8) (k : Nat) :
    (pad m).getD k 0 =
      if h : k < m.length then m[k]
      else if k = m.length then 0x80
      else if k < (pad m).length - 8 then 0
      else if k < (pad m).length then lengthByte (8 * m.length) (k + 8 - (pad m).length)
      else 0 := by
  have hl : (pad m).length = m.length + 1 + (119 - m.length % 64) % 64 + 8 := by
    simp only [pad, List.length_append, List.length_replicate, List.length_map, List.length_range,
      List.length_cons, List.length_nil]
  rw [hl]
  generalize hz : (119 - m.length % 64) % 64 = z
  unfold pad
  rw [hz]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_append,
    List.length_replicate, List.length_cons, List.length_nil]
  by_cases h1 : k < m.length
  · simp [h1, show k < m.length + 1 + z by omega, show k < m.length + 1 by omega]
  by_cases h2 : k = m.length
  · simp [h2, show m.length < m.length + 1 + z by omega]
  by_cases h3 : k < m.length + 1 + z
  · simp [h1, h2, h3, show ¬ k < m.length + 1 by omega,
      show k - (m.length + 1) < z by omega]
  · by_cases h4 : k < m.length + 1 + z + 8
    · simp [h1, h2, h3, h4, List.getElem?_range (show k - (m.length + 1 + z) < 8 by omega),
        show k + 8 - (m.length + 1 + z + 8) = k - (m.length + 1 + z) by omega]
    · simp [h1, h2, h3, h4, show 8 ≤ k - (m.length + 1 + z) by omega]

end Odo.Spec.Sha256

namespace Odo.Refinement.Sha256

open Odo.Spec.Sha256
open Odo.Core.Sha256 (pair first second)

/-! ## The loops -/

/-- The hash value as four pairs. -/
structure Pairs where
  /-- The words `a` and `e`. -/
  ae : UInt64
  /-- The words `b` and `f`. -/
  bf : UInt64
  /-- The words `c` and `g`. -/
  cg : UInt64
  /-- The words `d` and `h`. -/
  dh : UInt64

/-- The next eight pairs of the schedule. -/
structure Window where
  /-- The pair for this step's two rounds. -/
  p0 : UInt64
  /-- The pair one step on. -/
  p1 : UInt64
  /-- The pair two steps on. -/
  p2 : UInt64
  /-- The pair three steps on. -/
  p3 : UInt64
  /-- The pair four steps on. -/
  p4 : UInt64
  /-- The pair five steps on. -/
  p5 : UInt64
  /-- The pair six steps on. -/
  p6 : UInt64
  /-- The pair seven steps on. -/
  p7 : UInt64

/-- Round `t`. -/
noncomputable def round (s : Pairs) (t : Nat) (p : UInt64) : Pairs :=
  ⟨Core.Sha256.round s.ae s.bf s.cg s.dh (.ofNat t) p, s.ae, s.bf, s.cg⟩

/-- Step `k`: two rounds, and the schedule moves on by a pair.  The last eight
steps need no new pair. -/
noncomputable def step (x : Pairs × Window) (k : Nat) : Pairs × Window :=
  let ⟨s, w⟩ := x
  (round (round s (2 * k) w.p0) (2 * k + 1) w.p0,
    ⟨w.p1, w.p2, w.p3, w.p4, w.p5, w.p6, w.p7,
      if k < 24 then Core.Sha256.expand w.p0 w.p1 w.p4 w.p5 w.p7 else 0⟩)

/-- Block `b` of a message of `length` bytes.  `load i` is the message's bytes
`8 i` to `8 i + 7`, the first in the highest place; those past the end may be
anything. -/
noncomputable def block (load : Nat → UInt64) (length : UInt64) (s : Pairs) (b : Nat) : Pairs :=
  let input := fun j => Core.Sha256.input (load (8 * b + j)) (.ofNat (8 * b + j)) length
  let window := ⟨input 0, input 1, input 2, input 3, input 4, input 5, input 6, input 7⟩
  let after := ((List.range 32).foldl step (s, window)).1
  ⟨Core.Sha256.add after.ae s.ae, Core.Sha256.add after.bf s.bf, Core.Sha256.add after.cg s.cg,
    Core.Sha256.add after.dh s.dh⟩

/-- The hash of a message of `length` bytes, as the manifest holds it. -/
noncomputable def hash (load : Nat → UInt64) (length : UInt64) : List UInt64 :=
  let start := ⟨Core.Sha256.initial 0, Core.Sha256.initial 1, Core.Sha256.initial 2,
    Core.Sha256.initial 3⟩
  let s := (List.range (Core.Sha256.blocks length).toNat).foldl (block load length) start
  [Core.Sha256.output s.ae s.bf 0, Core.Sha256.output s.cg s.dh 0,
    Core.Sha256.output s.ae s.bf 1, Core.Sha256.output s.cg s.dh 1]

/-! ## Pairs -/

/-- A pair as a number. -/
theorem pair_toNat (x y : UInt32) : (pair x y).toNat = x.toNat * 2 ^ 32 + y.toNat := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  have h32 : (32 : UInt64).toNat % 64 = 32 := rfl
  unfold pair
  rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, h32, Nat.shiftLeft_eq, UInt32.toNat_toUInt64,
    UInt32.toNat_toUInt64]
  omega

/-- A pair's first word as a number. -/
theorem first_toNat (p : UInt64) : (first p).toNat = p.toNat / 2 ^ 32 := by
  have hp := p.toNat_lt
  have h32 : (32 : UInt64).toNat % 64 = 32 := rfl
  unfold first
  rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, h32, Nat.shiftRight_eq_div_pow]
  omega

/-- A pair's second word as a number. -/
theorem second_toNat (p : UInt64) : (second p).toNat = p.toNat % 2 ^ 32 := by
  unfold second
  rw [UInt64.toNat_toUInt32]

/-- A pair holds its first word. -/
@[simp] theorem first_pair (x y : UInt32) : first (pair x y) = x := by
  have hy := y.toNat_lt
  rw [← UInt32.toNat_inj, first_toNat, pair_toNat]
  omega

/-- A pair holds its second word. -/
@[simp] theorem second_pair (x y : UInt32) : second (pair x y) = y := by
  have hy := y.toNat_lt
  rw [← UInt32.toNat_inj, second_toNat, pair_toNat]
  omega

/-! ## Rounds and the schedule -/

/-- The core's table is the specification's. -/
theorem constant_eq {t : Nat} (h : t < 64) :
    Core.Sha256.constant (.ofNat t) = constants.getD t 0 := by
  have : ∀ t : Fin 64, Core.Sha256.constant (.ofNat t) = constants.getD t 0 := by decide
  exact this ⟨t, h⟩

/-- The core chooses with one operation less. -/
theorem ch_eq (x y z : UInt32) : z ^^^ (x &&& (y ^^^ z)) = ch x y z := by
  unfold ch
  rw [← UInt32.toBitVec_inj]
  ext i
  simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and, UInt32.toBitVec_not, BitVec.getElem_xor,
    BitVec.getElem_and, BitVec.getElem_not]
  cases x.toBitVec[i] <;> cases y.toBitVec[i] <;> cases z.toBitVec[i] <;> rfl

/-- The core finds the majority with one operation less. -/
theorem maj_eq (x y z : UInt32) : (x &&& y) ||| (z &&& (x ||| y)) = maj x y z := by
  unfold maj
  rw [← UInt32.toBitVec_inj]
  ext i
  simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getElem_xor,
    BitVec.getElem_and, BitVec.getElem_or]
  cases x.toBitVec[i] <;> cases y.toBitVec[i] <;> cases z.toBitVec[i] <;> rfl

/-- The specification's working variables as the core holds them. -/
noncomputable def pairs (s : State) : Pairs := ⟨pair s.a s.e, pair s.b s.f, pair s.c s.g, pair s.d s.h⟩

/-- A round of the core is a round of the specification. -/
theorem round_eq_spec (s : State) {t : Nat} (ht : t < 64) (x y : UInt32) :
    round (pairs s) t (pair x y) =
      pairs (Spec.Sha256.round s (constants.getD t 0) (if t % 2 = 0 then x else y)) := by
  have hw : (UInt64.ofNat t &&& 1 == 0) = decide (t % 2 = 0) := by
    have : ∀ t : Fin 64, (UInt64.ofNat t &&& 1 == 0) = decide (t.val % 2 = 0) := by decide
    exact this ⟨t, ht⟩
  unfold round pairs Core.Sha256.round Spec.Sha256.round
  simp only [first_pair, second_pair, constant_eq ht, ch_eq, maj_eq, hw, decide_eq_true_eq]
  rfl

/-- The core's next pair of the schedule is the specification's next two words. -/
theorem expand_eq_spec (blk : Nat → UInt32) {k : Nat} (hk : k + 8 < 32) :
    let w := fun t => (schedule blk 64).getD t 0
    let p := fun i => pair (w (2 * i)) (w (2 * i + 1))
    Core.Sha256.expand (p k) (p (k + 1)) (p (k + 4)) (p (k + 5)) (p (k + 7)) = p (k + 8) := by
  intro w p
  have h0 : w (2 * (k + 8)) = smallSigma1 (w (2 * (k + 7))) + w (2 * (k + 4) + 1) +
      smallSigma0 (w (2 * k + 1)) + w (2 * k) := by
    show (schedule blk 64).getD _ 0 = _
    rw [schedule_word blk (by omega), ite_eq_right (by omega)]
    rfl
  have h1 : w (2 * (k + 8) + 1) = smallSigma1 (w (2 * (k + 7) + 1)) + w (2 * (k + 5)) +
      smallSigma0 (w (2 * (k + 1))) + w (2 * k + 1) := by
    show (schedule blk 64).getD _ 0 = _
    rw [schedule_word blk (by omega), ite_eq_right (by omega)]
    rfl
  show Core.Sha256.expand _ _ _ _ _ = pair (w _) (w _)
  rw [h0, h1]
  unfold Core.Sha256.expand
  simp only [p, first_pair, second_pair]
  rfl

/-- The working variables after `n` rounds. -/
noncomputable def after (blk : Nat → UInt32) (s : State) (n : Nat) : State :=
  (List.range n).foldl
    (fun s t => Spec.Sha256.round s (constants.getD t 0) ((schedule blk 64).getD t 0)) s

/-- What the loop holds before step `k`: the working variables after `2 k`
rounds, and the pairs of the schedule still to come. -/
theorem steps_eq_spec (blk : Nat → UInt32) (s : State) (window : Window) :
    let w := fun t => (schedule blk 64).getD t 0
    let p := fun i => pair (w (2 * i)) (w (2 * i + 1))
    (window = ⟨p 0, p 1, p 2, p 3, p 4, p 5, p 6, p 7⟩) → ∀ k ≤ 32,
      let x := (List.range k).foldl step (pairs s, window)
      x.1 = pairs (after blk s (2 * k)) ∧ (k < 32 → x.2.p0 = p k) ∧
        (k + 1 < 32 → x.2.p1 = p (k + 1)) ∧ (k + 2 < 32 → x.2.p2 = p (k + 2)) ∧
        (k + 3 < 32 → x.2.p3 = p (k + 3)) ∧ (k + 4 < 32 → x.2.p4 = p (k + 4)) ∧
        (k + 5 < 32 → x.2.p5 = p (k + 5)) ∧ (k + 6 < 32 → x.2.p6 = p (k + 6)) ∧
        (k + 7 < 32 → x.2.p7 = p (k + 7)) := by
  intro w p hw k hk
  induction k with
  | zero => subst hw; simp [after]
  | succ k ih =>
    obtain ⟨hs, h0, h1, h2, h3, h4, h5, h6, h7⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append]
    generalize (List.range k).foldl step (pairs s, window) = x at *
    obtain ⟨r, v⟩ := x
    simp only at hs h0 h1 h2 h3 h4 h5 h6 h7
    simp only [List.foldl_cons, List.foldl_nil, step]
    refine ⟨?_, fun h => h1 h, fun h => h2 (by omega), fun h => h3 (by omega),
      fun h => h4 (by omega), fun h => h5 (by omega), fun h => h6 (by omega),
      fun h => h7 (by omega), fun h => ?_⟩
    · rw [hs, h0 (by omega), round_eq_spec _ (by omega), round_eq_spec _ (by omega),
        ite_eq_left (by omega), ite_eq_right (by omega), show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
      unfold after
      rw [List.range_succ, List.foldl_append, List.range_succ, List.foldl_append]
      rfl
    · rw [ite_eq_left (by omega), h0 (by omega), h1 (by omega), h4 (by omega), h5 (by omega),
        h7 (by omega)]
      exact expand_eq_spec blk (by omega)

/-! ## Padding -/

/-- `load` gives the message's bytes, eight at a time. -/
def Loads (load : Nat → UInt64) (m : List UInt8) : Prop :=
  ∀ i j, j < 8 → ∀ h : 8 * i + j < m.length,
    (load i).toNat / 2 ^ (8 * (7 - j)) % 256 = m[8 * i + j].toNat

/-- The number of blocks. -/
theorem blocks_eq_spec (m : List UInt8) (hm : m.length < 2 ^ 61) :
    (Core.Sha256.blocks (.ofNat m.length)).toNat = (pad m).length / 64 := by
  have hn : (UInt64.ofNat m.length).toNat = m.length := UInt64.toNat_ofNat_of_lt' (by
    show _ < 2 ^ 64; omega)
  have h6 : (6 : UInt64).toNat % 64 = 6 := rfl
  have hl : (UInt64.ofNat m.length &&& 63).toNat = m.length % 64 := by
    rw [UInt64.toNat_and, hn]
    exact Nat.and_two_pow_sub_one_eq_mod _ 6
  have h56 : (56 : UInt64).toNat = 56 := rfl
  rw [pad_length]
  unfold Core.Sha256.blocks
  simp only [UInt64.lt_iff_toNat_lt, hl, h56]
  rw [UInt64.toNat_add, UInt64.toNat_shiftRight, hn, h6, Nat.shiftRight_eq_div_pow]
  split
  · rw [show (1 : UInt64).toNat = 1 from rfl]; omega
  · rw [show (2 : UInt64).toNat = 2 from rfl]; omega

/-- Two words of a list of bytes, as one number. -/
theorem pair_wordAt (bytes : List UInt8) (i : Nat) :
    let byte := fun j => (bytes.getD (i + j) 0).toNat
    (pair (wordAt bytes i) (wordAt bytes (i + 4))).toNat =
      byte 0 * 2 ^ 56 + byte 1 * 2 ^ 48 + byte 2 * 2 ^ 40 + byte 3 * 2 ^ 32 + byte 4 * 2 ^ 24 +
        byte 5 * 2 ^ 16 + byte 6 * 2 ^ 8 + byte 7 := by
  intro byte
  have hb : ∀ j, byte j < 256 := fun j => (bytes.getD (i + j) 0).toNat_lt
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have h4 := hb 4; have h5 := hb 5; have h6 := hb 6; have h7 := hb 7
  rw [pair_toNat]
  unfold wordAt
  simp only [Nat.add_assoc i 4, UInt32.toNat_ofNat']
  show (byte 0 * 2 ^ 24 + byte 1 * 2 ^ 16 + byte 2 * 2 ^ 8 + byte 3) % 2 ^ 32 * 2 ^ 32 +
    (byte 4 * 2 ^ 24 + byte 5 * 2 ^ 16 + byte 6 * 2 ^ 8 + byte 7) % 2 ^ 32 = _
  omega

/-- The number in the pair that holds the end of the message. -/
theorem last_toNat (w length : UInt64) {r : Nat} (hr : length.toNat % 8 = r) :
    let free : UInt64 := 63 - ((length &&& (7 : UInt64)) <<< (3 : UInt64))
    ((((w >>> 1 >>> free) <<< 1) + 1) <<< free).toNat =
      (w.toNat / 2 ^ (64 - 8 * r) * 2 + 1) * 2 ^ (63 - 8 * r) := by
  intro free
  have hw := w.toNat_lt
  have hl : (length &&& 7).toNat = r := by
    rw [UInt64.toNat_and, ← hr]
    exact Nat.and_two_pow_sub_one_eq_mod _ 3
  have hr8 : r < 8 := by omega
  have hf : free.toNat = 63 - 8 * r := by
    show (63 - ((length &&& (7 : UInt64)) <<< (3 : UInt64))).toNat = _
    rw [UInt64.toNat_sub, UInt64.toNat_shiftLeft, hl, Nat.shiftLeft_eq,
      show (3 : UInt64).toNat % 64 = 3 from rfl, show (63 : UInt64).toNat = 63 from rfl]
    omega
  have hq : (w >>> 1 >>> free).toNat = w.toNat / 2 ^ (64 - 8 * r) := by
    rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftRight, hf, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, show (1 : UInt64).toNat % 64 = 1 from rfl,
      Nat.mod_eq_of_lt (show 63 - 8 * r < 64 by omega), ← Nat.pow_add,
      show 1 + (63 - 8 * r) = 64 - 8 * r by omega]
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_add, UInt64.toNat_shiftLeft, hq, hf,
    show (1 : UInt64).toNat % 64 = 1 from rfl, show (1 : UInt64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (show 63 - 8 * r < 64 by omega), Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases this with h | h | h | h | h | h | h | h <;> subst h <;>
    simp only [Nat.mul_zero, Nat.sub_zero, Nat.reduceMul, Nat.reduceSub] <;> omega

/-- A number below `2 ^ 64` is its bytes. -/
theorem split_bytes {w : Nat} (hw : w < 2 ^ 64) :
    let byte := fun j => w / 2 ^ (8 * (7 - j)) % 256
    w = byte 0 * 2 ^ 56 + byte 1 * 2 ^ 48 + byte 2 * 2 ^ 40 + byte 3 * 2 ^ 32 + byte 4 * 2 ^ 24 +
      byte 5 * 2 ^ 16 + byte 6 * 2 ^ 8 + byte 7 := by
  simp only [Nat.reduceSub, Nat.reduceMul]
  omega

/-- `last_toNat`'s number is the first `r` bytes of `w`, the byte 128 and
zeros. -/
theorem last_bytes {w r : Nat} (hw : w < 2 ^ 64) (hr : r < 8) :
    let byte := fun j =>
      if j < r then w / 2 ^ (8 * (7 - j)) % 256 else if j = r then 128 else 0
    (w / 2 ^ (64 - 8 * r) * 2 + 1) * 2 ^ (63 - 8 * r) =
      byte 0 * 2 ^ 56 + byte 1 * 2 ^ 48 + byte 2 * 2 ^ 40 + byte 3 * 2 ^ 32 + byte 4 * 2 ^ 24 +
        byte 5 * 2 ^ 16 + byte 6 * 2 ^ 8 + byte 7 := by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases this with h | h | h | h | h | h | h | h <;> subst h <;>
    simp only [Nat.reduceSub, Nat.reduceMul, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false,
      Nat.lt_irrefl, Nat.not_lt_zero] <;> omega

/-- The core's pairs are those of the padded message. -/
theorem input_eq_spec {load : Nat → UInt64} {m : List UInt8} (hload : Loads load m)
    (hm : m.length < 2 ^ 61) {i : Nat} (hi : 8 * i < (pad m).length) :
    Core.Sha256.input (load i) (.ofNat i) (.ofNat m.length) =
      pair (wordAt (pad m) (8 * i)) (wordAt (pad m) (8 * i + 4)) := by
  have hp := pad_length m
  have hn : (UInt64.ofNat m.length).toNat = m.length := UInt64.toNat_ofNat_of_lt' (by
    show _ < 2 ^ 64; omega)
  have hb : (pad m).length ≤ m.length + 128 := by split at hp <;> omega
  have hin : (UInt64.ofNat i).toNat = i := UInt64.toNat_ofNat_of_lt' (by
    show _ < 2 ^ 64; omega)
  have hq : (UInt64.ofNat m.length >>> 3).toNat = m.length / 8 := by
    rw [UInt64.toNat_shiftRight, hn, Nat.shiftRight_eq_div_pow]; rfl
  have h7 : (UInt64.ofNat i &&& 7).toNat = i % 8 := by
    rw [UInt64.toNat_and, hin]
    exact Nat.and_two_pow_sub_one_eq_mod _ 3
  have hw := (load i).toNat_lt
  have hlen : (pad m).length % 64 = 0 := by omega
  have hroom : m.length + 9 ≤ (pad m).length := by split at hp <;> omega
  have hroom' : (pad m).length < m.length + 73 := by split at hp <;> omega
  rw [← UInt64.toNat_inj, pair_wordAt]
  unfold Core.Sha256.input
  simp only [UInt64.lt_iff_toNat_lt, beq_iff_eq, ← UInt64.toNat_inj, hin, hq, h7,
    show (7 : UInt64).toNat = 7 from rfl]
  have byte := fun j => pad_getD m (8 * i + j)
  have loaded := fun j hj h => hload i j hj h
  generalize (pad m).length = total at *
  by_cases c1 : i < m.length / 8
  · rw [ite_eq_left c1]
    have b0 := byte 0; have b1 := byte 1; have b2 := byte 2; have b3 := byte 3
    have b4 := byte 4; have b5 := byte 5; have b6 := byte 6; have b7 := byte 7
    rw [dite_eq_left (by omega)] at b0 b1 b2 b3 b4 b5 b6 b7
    rw [b0, b1, b2, b3, b4, b5, b6, b7, ← loaded 0 (by omega) (by omega),
      ← loaded 1 (by omega) (by omega), ← loaded 2 (by omega) (by omega),
      ← loaded 3 (by omega) (by omega), ← loaded 4 (by omega) (by omega),
      ← loaded 5 (by omega) (by omega), ← loaded 6 (by omega) (by omega),
      ← loaded 7 (by omega) (by omega)]
    exact split_bytes hw
  rw [ite_eq_right c1]
  by_cases c2 : i = m.length / 8
  · rw [ite_eq_left c2, last_toNat (load i) _ (r := m.length % 8) (by rw [hn])]
    have part : ∀ j < 8, ((pad m).getD (8 * i + j) 0).toNat =
        if j < m.length % 8 then (load i).toNat / 2 ^ (8 * (7 - j)) % 256
        else if j = m.length % 8 then 128 else 0 := by
      intro j hj
      rw [byte j]
      by_cases d1 : j < m.length % 8
      · rw [dite_eq_left (by omega), ite_eq_left d1, loaded j hj]
      · rw [dite_eq_right (by omega), ite_eq_right d1]
        by_cases d2 : j = m.length % 8
        · rw [ite_eq_left (by omega), ite_eq_left d2]; rfl
        · rw [ite_eq_right (by omega), ite_eq_right d2, ite_eq_left (by omega)]; rfl
    rw [part 0 (by omega), part 1 (by omega), part 2 (by omega), part 3 (by omega),
      part 4 (by omega), part 5 (by omega), part 6 (by omega), part 7 (by omega)]
    exact last_bytes hw (by omega)
  rw [ite_eq_right c2]
  by_cases c3 : i % 8 = 7
  · rw [ite_eq_left c3]
    have part : ∀ j < 8, ((pad m).getD (8 * i + j) 0).toNat =
        8 * m.length / 2 ^ (8 * (7 - j)) % 256 := by
      intro j hj
      rw [byte j, dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega),
        show 8 * i + j + 8 - total = j by omega]
      unfold lengthByte
      rw [UInt8.toNat_ofNat']
    rw [part 0 (by omega), part 1 (by omega), part 2 (by omega), part 3 (by omega),
      part 4 (by omega), part 5 (by omega), part 6 (by omega), part 7 (by omega),
      UInt64.toNat_shiftLeft, hn, show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftLeft_eq,
      show m.length * 2 ^ 3 % 2 ^ 64 = 8 * m.length by omega]
    exact split_bytes (by omega)
  · rw [ite_eq_right c3]
    have part : ∀ j < 8, ((pad m).getD (8 * i + j) 0).toNat = 0 := by
      intro j hj
      rw [byte j, dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      rfl
    rw [part 0 (by omega), part 1 (by omega), part 2 (by omega), part 3 (by omega),
      part 4 (by omega), part 5 (by omega), part 6 (by omega), part 7 (by omega)]
    rfl

/-! ## The whole hash -/

/-- A block of the core's loop is a block of the specification's. -/
theorem block_eq_spec {load : Nat → UInt64} {m : List UInt8} (hload : Loads load m)
    (hm : m.length < 2 ^ 61) (s : State) {b : Nat} (hb : b < (pad m).length / 64) :
    block load (.ofNat m.length) (pairs s) b =
      pairs (compress s fun t => wordAt (pad m) (64 * b + 4 * t)) := by
  let blk := fun t => wordAt (pad m) (64 * b + 4 * t)
  have hin : ∀ j < 8, Core.Sha256.input (load (8 * b + j)) (.ofNat (8 * b + j)) (.ofNat m.length) =
      pair ((schedule blk 64).getD (2 * j) 0) ((schedule blk 64).getD (2 * j + 1) 0) := by
    intro j hj
    rw [input_eq_spec hload hm (by omega), schedule_word blk (by omega),
      schedule_word blk (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    show _ = pair (wordAt _ _) (wordAt _ _)
    rw [show 8 * (8 * b + j) = 64 * b + 4 * (2 * j) by omega,
      show 64 * b + 4 * (2 * j) + 4 = 64 * b + 4 * (2 * j + 1) by omega]
  have h := (steps_eq_spec blk s _ rfl 32 (Nat.le_refl _)).1
  unfold block
  simp only
  rw [hin 0 (by omega), hin 1 (by omega), hin 2 (by omega), hin 3 (by omega), hin 4 (by omega),
    hin 5 (by omega), hin 6 (by omega), hin 7 (by omega), h]
  unfold compress pairs Core.Sha256.add State.add
  simp only [first_pair, second_pair]
  rfl

/-- The core's loop over the blocks is the specification's. -/
theorem blocks_foldl {load : Nat → UInt64} {m : List UInt8} (hload : Loads load m)
    (hm : m.length < 2 ^ 61) (s : State) : ∀ n ≤ (pad m).length / 64,
      (List.range n).foldl (block load (.ofNat m.length)) (pairs s) =
        pairs ((List.range n).foldl
          (fun s i => compress s fun t => wordAt (pad m) (64 * i + 4 * t)) s) := by
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append, ih (by omega)]
    exact block_eq_spec hload hm _ (by omega)

/-- A word's bytes reversed, as a number. -/
theorem reverse_toNat (w : UInt32) : (Core.Sha256.reverse w).toNat =
    w.toNat / 2 ^ 24 % 256 + 256 * (w.toNat / 2 ^ 16 % 256) + 65536 * (w.toNat / 2 ^ 8 % 256) +
      16777216 * (w.toNat % 256) := by
  have hw := w.toNat_lt
  unfold Core.Sha256.reverse
  simp only [UInt32.toNat_add, UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, show (24 : UInt32).toNat % 32 = 24 from rfl,
    show (16 : UInt32).toNat % 32 = 16 from rfl, show (8 : UInt32).toNat % 32 = 8 from rfl]
  generalize w.toNat = n at hw
  have h0 : n * 2 ^ 24 % 2 ^ 32 = 2 ^ 24 * (n % 2 ^ 8) := by omega
  have h1 : n / 2 ^ 8 * 2 ^ 24 % 2 ^ 32 / 2 ^ 8 = 2 ^ 16 * (n / 2 ^ 8 % 2 ^ 8) := by
    rw [show 2 ^ 32 = 2 ^ 8 * 2 ^ 24 from rfl, Nat.mul_mod_mul_right]; omega
  have h2 : n / 2 ^ 16 * 2 ^ 24 % 2 ^ 32 / 2 ^ 16 = 2 ^ 8 * (n / 2 ^ 16 % 2 ^ 8) := by
    rw [show 2 ^ 32 = 2 ^ 8 * 2 ^ 24 from rfl, Nat.mul_mod_mul_right]; omega
  have h3 : n / 2 ^ 24 = n / 2 ^ 24 % 2 ^ 8 := by omega
  rw [h0, h1, h2]
  conv => lhs; rw [h3]
  have b0 := Nat.mod_lt n (show 2 ^ 8 > 0 by decide)
  have b1 := Nat.mod_lt (n / 2 ^ 8) (show 2 ^ 8 > 0 by decide)
  have b2 := Nat.mod_lt (n / 2 ^ 16) (show 2 ^ 8 > 0 by decide)
  have b3 := Nat.mod_lt (n / 2 ^ 24) (show 2 ^ 8 > 0 by decide)
  simp only [show (256 : Nat) = 2 ^ 8 from rfl]
  generalize n % 2 ^ 8 = c0 at *
  generalize n / 2 ^ 8 % 2 ^ 8 = c1 at *
  generalize n / 2 ^ 16 % 2 ^ 8 = c2 at *
  generalize n / 2 ^ 24 % 2 ^ 8 = c3 at *
  omega

/-- Two words of the hash in one, as the manifest holds them. -/
theorem reversed_pair (x y : UInt32) :
    pair (Core.Sha256.reverse y) (Core.Sha256.reverse x) =
      .ofNat (([x, y].flatMap fun w =>
        (List.range 4).map fun i => UInt8.ofNat (w.toNat / 2 ^ (8 * (3 - i)))).foldr
          (fun b n => b.toNat + 256 * n) 0) := by
  rw [← UInt64.toNat_inj, pair_toNat, reverse_toNat, reverse_toNat, UInt64.toNat_ofNat']
  simp only [List.range, List.range.loop, List.map, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, List.append_nil, List.foldr, UInt8.toNat_ofNat',
    Nat.reduceSub, Nat.reduceMul, show (256 : Nat) = 2 ^ 8 from rfl, Nat.pow_zero, Nat.div_one]
  have bound := fun n => Nat.mod_lt n (show 2 ^ 8 > 0 by decide)
  have x0 := bound x.toNat
  have x1 := bound (x.toNat / 2 ^ 8)
  have x2 := bound (x.toNat / 2 ^ 16)
  have x3 := bound (x.toNat / 2 ^ 24)
  have y0 := bound y.toNat
  have y1 := bound (y.toNat / 2 ^ 8)
  have y2 := bound (y.toNat / 2 ^ 16)
  have y3 := bound (y.toNat / 2 ^ 24)
  generalize x.toNat % 2 ^ 8 = a0 at *
  generalize x.toNat / 2 ^ 8 % 2 ^ 8 = a1 at *
  generalize x.toNat / 2 ^ 16 % 2 ^ 8 = a2 at *
  generalize x.toNat / 2 ^ 24 % 2 ^ 8 = a3 at *
  generalize y.toNat % 2 ^ 8 = b0 at *
  generalize y.toNat / 2 ^ 8 % 2 ^ 8 = b1 at *
  generalize y.toNat / 2 ^ 16 % 2 ^ 8 = b2 at *
  generalize y.toNat / 2 ^ 24 % 2 ^ 8 = b3 at *
  omega

/-- What the core puts out is what the manifest holds. -/
theorem output_eq_spec (s : State) :
    let p := pairs s
    [Core.Sha256.output p.ae p.bf 0, Core.Sha256.output p.cg p.dh 0,
      Core.Sha256.output p.ae p.bf 1, Core.Sha256.output p.cg p.dh 1] =
      (List.range 4).map s.manifestWord := by
  have h0 : ∀ p q, Core.Sha256.output p q 0 =
    pair (Core.Sha256.reverse (first q)) (Core.Sha256.reverse (first p)) := fun _ _ => rfl
  have h1 : ∀ p q, Core.Sha256.output p q 1 =
    pair (Core.Sha256.reverse (second q)) (Core.Sha256.reverse (second p)) := fun _ _ => rfl
  simp only [pairs, h0, h1, first_pair, second_pair, reversed_pair]
  rfl

/-- **Refinement.**  The core's loops compute the hash of every message the
standard allows. -/
theorem sha256_eq_spec {load : Nat → UInt64} {m : List UInt8} (hload : Loads load m)
    (hm : m.length < 2 ^ 61) :
    hash load (.ofNat m.length) = (List.range 4).map (digest m).manifestWord := by
  have hs : (⟨Core.Sha256.initial 0, Core.Sha256.initial 1, Core.Sha256.initial 2,
      Core.Sha256.initial 3⟩ : Pairs) = pairs initial := by
    simp only [pairs, Pairs.mk.injEq]
    decide
  unfold hash
  simp only
  rw [blocks_eq_spec m hm, hs, blocks_foldl hload hm initial _ (Nat.le_refl _)]
  exact output_eq_spec _

end Odo.Refinement.Sha256
