-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Distributor.Refinement.Banks

/-!
# The interrupt distributor's registers: the core meets its specification

`read_eq` and `write_eq` say that a guest's access to the memory the face keeps
is the specification's access to the distributor it stands for, for every offset
and every value.
-/

namespace Odo.Spec.Distributor

open Odo.Spec.Decode (Width)
open Odo.Spec.Lanes

/-! ## What holds -/

/-- A processor receives an SGI exactly when the write named it: afterwards the
sender is among its sources. -/
theorem send_received (s : Distributor) {cpu n targets c : Nat} (hn : n < 16)
    (ht : targets.testBit c = true) (hs : cpu < s.processors) :
    ((s.send cpu n targets).get c n).pending n = true := by
  have hb : bank c n = c := by simp only [bank]; rw [ite_eq_left (by omega)]
  have he : 2 ^ cpu &&& s.everyone = 2 ^ cpu := by
    rw [Distributor.everyone, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hs)
  simp only [Irq.pending, isSgi, hn, decide_true, ite_true, Distributor.send, Distributor.get, hb,
    ht, and_self, he, bne_iff_ne, ne_eq]
  intro h
  have := congrArg (Nat.testBit · cpu) h
  simp at this

end Odo.Spec.Distributor

namespace Odo.Refinement.Distributor

open Odo.Spec.Decode (Width)
open Odo.Spec.Distributor
open Odo.Spec.Lanes
open Odo.Core.Distributor (part four spread gather everyone)

/-! ## Reading -/

private theorem field_read {w : UInt64} {place i count : Nat} (hp : place % 8 + count ≤ 8)
    (hi : i < count) {s : UInt64} (hs : s.toNat = 8 * (place % 8)) {m : UInt64}
    (hm : m.toNat = 2 ^ (8 * count) - 1) :
    lane 8 ((w >>> s) &&& m).toNat i = lane 8 w.toNat (place % 8 + i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [lane_testBit, lane_testBit]
  by_cases hj : j < 8
  · rw [UInt64.toNat_and, Nat.testBit_and, shr_testBit _ (by omega), hm,
      Nat.testBit_two_pow_sub_one, hs]
    simp only [hj, decide_true, Bool.true_and, show 8 * i + j < 8 * count by omega, Bool.and_true]
    congr 1; omega
  · simp [hj]

private theorem irqOf_byte {w : Nat → UInt64} {first i : Nat} (hi : first % 32 % 8 + i < 8) :
    (irqOf w (first + i)).priority =
        lane 8 (w (5 + first % 32 / 8)).toNat (first % 32 % 8 + i) ∧
      (32 ≤ first → (irqOf w (first + i)).targets =
        lane 8 (w (9 + first % 32 / 8)).toNat (first % 32 % 8 + i)) ∧
      (first < 16 → (irqOf w (first + i)).sources =
        lane 8 (w (9 + first % 32 / 8)).toNat (first % 32 % 8 + i)) := by
  have h1 : (first + i) % 32 / 8 = first % 32 / 8 := by omega
  have h2 : (first + i) % 32 % 8 = first % 32 % 8 + i := by omega
  unfold irqOf
  simp only [h1, h2]
  refine ⟨trivial, fun h => ?_, fun h => ?_⟩
  · rw [ite_eq_right (by omega)]
  · rw [ite_eq_left (by omega)]

/-- The parts of a code, as numbers. -/
private structure Names (c kind : UInt64) (set : Bool) (first word place : Nat)
    (bytes : UInt64) : Prop where
  kind : part c 0 = kind
  set : part c 1 = if set then 1 else 0
  block : (part c 2).toNat = first / 32
  word : (part c 3).toNat = word
  start : (part c 4).toNat = place
  bytes : part c 5 = bytes
  within : first % 32 = place
  exists_ : first < 1024

private theorem says_names {c kind : UInt64} {set : Bool} {first word place : Nat} {bytes : UInt64}
    (hw : word < 2 ^ 64) (hp : place < 2 ^ 64) (hf : first < 1024)
    (h : says c kind (if set then 1 else 0) (.ofNat first) (.ofNat word) (.ofNat place) bytes) :
    Names c kind set first word place bytes := by
  simp only [says, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩ := h
  have hn : (UInt64.ofNat first).toNat = first :=
    UInt64.toNat_ofNat_of_lt' (show first < 2 ^ 64 by omega)
  refine ⟨h0, h1, ?_, ?_, ?_, h5, ?_, hf⟩
  · rw [h2, UInt64.toNat_div, hn]; rfl
  · rw [h3]; exact UInt64.toNat_ofNat_of_lt' hw
  · rw [h4]; exact UInt64.toNat_ofNat_of_lt' hp
  · have := congrArg UInt64.toNat h6
    rw [UInt64.toNat_mod, hn, UInt64.toNat_ofNat_of_lt' hp] at this
    exact this

/-- Fields read zero past the last interrupt. -/
private theorem readFields_absent (s : Distributor) (cpu bits first count : Nat)
    (f : Nat → Irq → Nat) (h : s.lines ≤ first) : s.readFields cpu bits first count f = 0 := by
  unfold Distributor.readFields
  rw [show (fun i => if first + i < s.lines then f (first + i) (s.get cpu (first + i)) else 0) =
    fun _ => 0 from funext fun i => ite_eq_right (by omega)]
  exact pack_zero bits count

/-- A word whose fields are the interrupts' is what the register reads. -/
private theorem readFields_eq {m : Banks} (h : m.Valid) {cpu bits first count v : Nat}
    (hc : cpu < m.processors) {f : Nat → Irq → Nat} (hb : first / 32 < m.blocks)
    (hr : first % 32 + count ≤ 32) (hv : v < 2 ^ (bits * count))
    (hf : ∀ i < count, lane bits v i =
      f (first + i) (irqOf (m.word (m.bank cpu (first / 32))) (first + i)) % 2 ^ bits) :
    v = m.distributor.readFields cpu bits first count f := by
  symm
  apply pack_eq _ _ _ _ hv
  intro i hi
  have hl : first + i < 32 * m.blocks := by omega
  rw [hf i hi, ite_eq_left (show first + i < m.distributor.lines from hl), get_eq h hc hl,
    show (first + i) / 32 = first / 32 by omega]

private theorem toNat_mod (b : Bool) : b.toNat % 2 ^ 1 = b.toNat := by cases b <;> rfl

private theorem mask_field {w : Nat → UInt64} {k first i : Nat} (h0 : first % 32 = 0)
    (hi : i < 32) :
    lane 1 (w k).toNat i = ((w k).toNat.testBit ((first + i) % 32)).toNat := by
  rw [lane_one, show (first + i) % 32 = i by omega]

private theorem span_toNat {b : UInt64} (hb : b = 1 ∨ b = 4) :
    (Core.Distributor.span b).toNat = 2 ^ (8 * b.toNat) - 1 := by
  rcases hb with h | h <;> subst h <;> rfl

private theorem shift_toNat {c : UInt64} {place : Nat} (h : (part c 4).toNat = place) :
    (8 * (part c 4 &&& 7)).toNat = 8 * (place % 8) := by
  rw [UInt64.toNat_mul, UInt64.toNat_and, h,
    show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

/-- What a read of byte fields yields, and how big it is. -/
private theorem bytes_read {c w : UInt64} {place : Nat} {b : UInt64} (hb : b = 1 ∨ b = 4)
    (hp : (part c 4).toNat = place) (ha : place % 8 + b.toNat ≤ 8) :
    (w >>> (8 * (part c 4 &&& 7)) &&& Core.Distributor.span b).toNat < 2 ^ (8 * b.toNat) ∧
      ∀ i < b.toNat, lane 8 (w >>> (8 * (part c 4 &&& 7)) &&& Core.Distributor.span b).toNat i =
        lane 8 w.toNat (place % 8 + i) := by
  refine ⟨?_, fun i hi => field_read ha hi (shift_toNat hp) (span_toNat hb)⟩
  rw [UInt64.toNat_and, span_toNat hb]
  exact Nat.and_lt_two_pow _ (Nat.sub_lt (Nat.two_pow_pos _) (by decide))

private theorem four_read (cpu b : UInt64) (hc : cpu.toNat < 8) (hb : b = 1 ∨ b = 4) :
    (four ((1 : UInt64) <<< cpu) &&& Core.Distributor.span b).toNat < 2 ^ (8 * b.toNat) ∧
      ∀ i < b.toNat, lane 8 (four ((1 : UInt64) <<< cpu) &&& Core.Distributor.span b).toNat i =
        2 ^ cpu.toNat := by
  have key : ((List.range 8).all fun c => ([1, 4] : List UInt64).all fun b =>
      let w := (four ((1 : UInt64) <<< UInt64.ofNat c) &&& Core.Distributor.span b).toNat
      decide (w < 2 ^ (8 * b.toNat)) && (List.range b.toNat).all fun i =>
        lane 8 w i == 2 ^ c) = true := by decide +kernel
  have := List.all_eq_true.mp (List.all_eq_true.mp key _ (List.mem_range.mpr hc)) b
    (by simpa using hb)
  simpa using this

/-- The pending interrupts of a block, one bit each. -/
theorem pending_bits {m : Banks} (h : m.Valid) (b block : Nat) (hb : block < 32) :
    let w := m.word b
    let v := Core.Distributor.pending (.ofNat block) (w 1) (w 2) (w 4) (w 9) (w 10)
    v.toNat < 2 ^ 32 ∧
      ∀ i < 32, v.toNat.testBit i = (irqOf w (32 * block + i)).pending (32 * block + i) := by
  intro w v
  have h1 := h.masks b 1 (by decide)
  have h2 := h.masks b 2 (by decide)
  have hz : ∀ (x : UInt64) i, x.toNat < 2 ^ 32 → 32 ≤ i → x.toNat.testBit i = false :=
    fun x i hx hi =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))
  have shared : ∀ i, (w 1 ||| (w 2 &&& (w 4 ^^^ 0xffffffff))).toNat.testBit i =
      ((w 1).toNat.testBit i || (!(w 4).toNat.testBit i && (w 2).toNat.testBit i)) := by
    intro i
    rw [UInt64.toNat_or, Nat.testBit_or, UInt64.toNat_and, Nat.testBit_and, UInt64.toNat_xor,
      Nat.testBit_xor, show (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.testBit_two_pow_sub_one]
    by_cases hi : i < 32
    · simp [hi, Bool.and_comm]
    · rw [hz _ i h1 (by omega), hz _ i h2 (by omega)]; simp
  have hblock : ((UInt64.ofNat block) == 0) = decide (block = 0) := by
    by_cases hb0 : block = 0
    · subst hb0; rfl
    · simp only [hb0, decide_false, beq_eq_false_iff_ne]
      intro e
      have := congrArg UInt64.toNat e
      rw [UInt64.toNat_ofNat_of_lt' (show block < 2 ^ 64 by omega)] at this
      exact hb0 this
  by_cases hb0 : block = 0
  · subst hb0
    have hv : ∀ i, v.toNat.testBit i =
        (((w 1).toNat.testBit i || (!(w 4).toNat.testBit i && (w 2).toNat.testBit i)) &&
          (decide (16 ≤ i) && decide (i < 32)) ||
        (decide (i < 8) && (lane 8 (w 9).toNat i != 0)) ||
        (decide (i < 64) && decide (8 ≤ i) && (decide (i - 8 < 8) &&
          (lane 8 (w 10).toNat (i - 8) != 0)))) := by
      intro i
      show (Core.Distributor.pending _ _ _ _ _ _).toNat.testBit i = _
      unfold Core.Distributor.pending
      simp only [hblock, decide_true, ite_true]
      rw [UInt64.toNat_or, Nat.testBit_or, UInt64.toNat_or, Nat.testBit_or, UInt64.toNat_and,
        Nat.testBit_and, shared, occupied_testBit, shl_testBit _ (by decide), occupied_testBit]
      congr 3
      by_cases hi : i < 32
      · have : ∀ i : Fin 32, (0xffff0000 : UInt64).toNat.testBit i.val =
            (decide (16 ≤ i.val) && decide (i.val < 32)) := by decide +kernel
        exact this ⟨i, hi⟩
      · rw [hz _ i (by decide) (by omega)]; simp [hi]
    refine ⟨lt_of_bits fun i hi => ?_, fun i hi => ?_⟩
    · rw [hv]
      simp [show ¬ i < 32 by omega, show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega]
    · rw [hv]
      simp only [Nat.mul_zero, Nat.zero_add, Irq.pending, isSgi, irqOf, Nat.mod_eq_of_lt hi]
      by_cases h8 : i < 8
      · simp [h8, show i < 16 by omega, show ¬ 16 ≤ i by omega, show ¬ 8 ≤ i by omega,
          show i / 8 = 0 by omega, Nat.mod_eq_of_lt h8]
      · by_cases h16 : i < 16
        · simp [h8, h16, show ¬ 16 ≤ i by omega, show 8 ≤ i by omega, show i / 8 = 1 by omega,
            show i % 8 = i - 8 by omega, show i - 8 < 8 by omega, show i < 64 by omega]
        · simp [h8, h16, hi, show 16 ≤ i by omega, show ¬ i - 8 < 8 by omega]
  · have hv : ∀ i, v.toNat.testBit i =
        ((w 1).toNat.testBit i || (!(w 4).toNat.testBit i && (w 2).toNat.testBit i)) := by
      intro i
      show (Core.Distributor.pending _ _ _ _ _ _).toNat.testBit i = _
      unfold Core.Distributor.pending
      simp only [hblock, hb0, decide_false, Bool.false_eq_true, ite_false]
      exact shared i
    refine ⟨lt_of_bits fun i hi => ?_, fun i hi => ?_⟩
    · rw [hv, hz _ i h1 hi, hz _ i h2 hi]; simp
    · rw [hv]
      simp only [Irq.pending, isSgi, irqOf, show (32 * block + i) % 32 = i by omega,
        show ¬ 32 * block + i < 16 by omega, decide_false, Bool.false_eq_true, ite_false]

private theorem access_cases {b : UInt64} {first count : Nat}
    (h : (count == b.toNat && (count == 1 || count == 4 && first % 4 == 0)) = true) :
    (b = 1 ∨ b = 4) ∧ count = b.toNat ∧ first % 32 % 8 + b.toNat ≤ 8 ∧
      first % 32 + b.toNat ≤ 32 := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, h | ⟨h, h4⟩⟩ := h
  · exact ⟨.inl (UInt64.toNat_inj.mp h), rfl, by omega, by omega⟩
  · exact ⟨.inr (UInt64.toNat_inj.mp h), rfl, by omega, by omega⟩

private theorem cpu_toNat {m : Banks} (h : m.Valid) {cpu : Nat} (hc : cpu < m.processors) :
    (UInt64.ofNat cpu).toNat = cpu ∧ (UInt64.ofNat m.processors).toNat = m.processors := by
  have := h.processors
  exact ⟨UInt64.toNat_ofNat_of_lt' (show cpu < 2 ^ 64 by omega),
    UInt64.toNat_ofNat_of_lt' (show m.processors < 2 ^ 64 by omega)⟩

/-- A read of the face's memory is the read of the distributor it stands for. -/
theorem read_eq {m : Banks} (h : m.Valid) {cpu : Nat} (hc : cpu < m.processors) (offset : UInt64)
    {b : UInt64} (hb : b ∈ ([1, 2, 4, 8] : List UInt64)) :
    (m.readAt cpu offset b).toNat = m.distributor.read cpu offset.toNat (widthOf b) := by
  have hd := register_describes offset hb
  obtain ⟨hcpu, hproc⟩ := cpu_toNat h hc
  have hp := h.processors
  have hbl := h.blocks
  unfold Distributor.read Banks.readAt
  generalize Core.Distributor.register offset b = c at *
  generalize Register.ofAccess? offset.toNat (widthOf b) = r at *
  match r, hd with
  | none, hd =>
    simp only [describes, beq_iff_eq] at hd
    subst hd
    simp only
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    split
    · rfl
    · rw [ite_eq_right (by decide)]; rfl
  | some .control, hd =>
    simp only [describes, beq_iff_eq] at hd
    simp only [hd, ite_true, Distributor.readRegister, Banks.distributor]
    cases m.enabled <;> rfl
  | some .type, hd =>
    simp only [describes, beq_iff_eq] at hd
    simp only [hd, Distributor.readRegister, Banks.distributor]
    rw [ite_eq_right (by decide), ite_eq_left trivial]
    have hbn : (UInt64.ofNat m.blocks).toNat = m.blocks :=
      UInt64.toNat_ofNat_of_lt' (show m.blocks < 2 ^ 64 by omega)
    unfold Core.Distributor.type
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.toNat_mod,
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hbn]; exact hbl.1)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hproc]; exact hp.1)),
      hbn, hproc]
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  | some .implementer, hd =>
    simp only [describes, beq_iff_eq] at hd
    simp only [hd, Distributor.readRegister]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left trivial]; rfl
  | some .generate, hd =>
    simp only [describes, beq_iff_eq] at hd
    simp only [hd, Distributor.readRegister]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    split
    · rfl
    · rw [ite_eq_right (by decide)]
      unfold Core.Distributor.read
      simp only [hd]; rfl
  | some (.enable set first), hd =>
    simp only [describes, Bool.and_eq_true, decide_eq_true_eq] at hd
    have n := says_names (word := 0) (place := 0) (by decide) (by decide) hd.2 hd.1
    simp only [n.kind, n.block, n.word, Distributor.readRegister]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    split
    · next hx => exact (readFields_absent _ _ _ _ _ _ (show 32 * m.blocks ≤ first by omega)).symm
    · next hx =>
      rw [ite_eq_right (by decide)]
      unfold Core.Distributor.read
      simp only [n.kind]
      refine readFields_eq h hc (by omega) (by have := n.within; omega) (h.masks _ 0 (by decide)) ?_
      intro i hi
      rw [toNat_mod]
      exact mask_field n.within hi
  | some (.active set first), hd =>
    simp only [describes, Bool.and_eq_true, decide_eq_true_eq] at hd
    have n := says_names (word := 3) (place := 0) (by decide) (by decide) hd.2 hd.1
    simp only [n.kind, n.block, n.word, Distributor.readRegister]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    split
    · next hx => exact (readFields_absent _ _ _ _ _ _ (show 32 * m.blocks ≤ first by omega)).symm
    · next hx =>
      rw [ite_eq_right (by decide)]
      unfold Core.Distributor.read
      simp only [n.kind]
      refine readFields_eq h hc (by omega) (by have := n.within; omega) (h.masks _ 3 (by decide)) ?_
      intro i hi
      rw [toNat_mod]
      exact mask_field n.within hi
  | some (.pending set first), hd =>
    simp only [describes, Bool.and_eq_true, decide_eq_true_eq] at hd
    have n := says_names (word := 1) (place := 0) (by decide) (by decide) hd.2 hd.1
    simp only [n.kind, n.block, Distributor.readRegister]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    split
    · next hx => exact (readFields_absent _ _ _ _ _ _ (show 32 * m.blocks ≤ first by omega)).symm
    · next hx =>
      rw [ite_eq_left trivial]
      obtain ⟨hlt, hbits⟩ := pending_bits h (m.bank cpu (first / 32)) (first / 32) (by omega)
      refine readFields_eq h hc (by omega) (by have := n.within; omega) hlt ?_
      intro i hi
      rw [toNat_mod, lane_one, hbits i hi,
        show 32 * (first / 32) + i = first + i by have := n.within; omega]
  | some (.priority first count), hd =>
    simp only [describes, Bool.and_assoc] at hd
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd
    have n := says_names (set := false) (by omega) (by omega) hd.2.1 hd.1
    obtain ⟨hw, rfl, ha, ha'⟩ := access_cases hd.2.2
    simp only [n.kind, n.block, n.word, Distributor.readRegister]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    split
    · next hx => exact (readFields_absent _ _ _ _ _ _ (show 32 * m.blocks ≤ first by omega)).symm
    · next hx =>
      rw [ite_eq_right (by decide)]
      unfold Core.Distributor.read
      simp only [n.kind, n.bytes]
      obtain ⟨hlt, hf⟩ := bytes_read
        (w := m.word (m.bank cpu (first / 32)) (5 + first % 32 / 8)) hw n.start ha
      refine readFields_eq h hc (by omega) ha' hlt ?_
      intro i hi
      have hs := (irqOf_byte (w := m.word (m.bank cpu (first / 32))) (first := first) (i := i)
        (by omega)).1
      rw [hs, Nat.mod_eq_of_lt (lane_lt _ _ _)]
      exact hf i hi
  | some (.targets first count), hd =>
    simp only [describes, Bool.and_assoc] at hd
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd
    have n := says_names (set := false) (by omega) (by omega) hd.2.1 hd.1
    obtain ⟨hw, rfl, ha, ha'⟩ := access_cases hd.2.2
    simp only [n.kind, n.block, n.word, Distributor.readRegister]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    split
    · next hx => exact (readFields_absent _ _ _ _ _ _ (show 32 * m.blocks ≤ first by omega)).symm
    · next hx =>
      rw [ite_eq_right (by decide)]
      unfold Core.Distributor.read
      simp only [n.kind, n.bytes, beq_toNat _ 1, beq_toNat _ 0, hproc, n.block]
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      by_cases h1 : m.processors = 1
      · have e : ∀ f : Nat → Irq → Nat, m.distributor.readFields cpu 8 first b.toNat
            (fun n i => if m.distributor.processors = 1 then 0 else f n i) = 0 := by
          intro f
          refine (readFields_eq h hc (by omega) ha' (Nat.two_pow_pos _) fun i _ => ?_).symm
          rw [ite_eq_left (show m.distributor.processors = 1 from h1)]
          simp [lane]
        rw [e]
        simp [h1, UInt64.toNat_ofNat]
      by_cases h32 : first < 32
      · have hz : first / 32 = 0 := by omega
        obtain ⟨hlt, hf⟩ := four_read (.ofNat cpu) b (by omega) hw
        simp only [h1, hz, UInt64.toNat_ofNat, Nat.zero_mod, decide_true, decide_false,
          Bool.and_true,
          Bool.and_false, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
        refine readFields_eq h hc (by omega) ha' hlt fun i hi => ?_
        rw [ite_eq_right (show ¬ m.distributor.processors = 1 from h1), ite_eq_left (by omega),
          hf i hi, hcpu,
          Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
      · have hz : ¬ first / 32 = 0 := by omega
        obtain ⟨hlt, hf⟩ := bytes_read
          (w := m.word (m.bank cpu (first / 32)) (9 + first % 32 / 8)) hw n.start ha
        simp only [h1, hz, UInt64.toNat_ofNat, Nat.zero_mod, decide_false,
          Bool.and_false, Bool.false_eq_true, ite_false, beq_self_eq_true, Bool.or_true,
          Bool.true_or,
          ite_true]
        refine readFields_eq h hc (by omega) ha' hlt fun i hi => ?_
        have hs := (irqOf_byte (w := m.word (m.bank cpu (first / 32))) (first := first) (i := i)
          (by omega)).2.1 (by omega)
        rw [ite_eq_right (show ¬ m.distributor.processors = 1 from h1), ite_eq_right (by omega), hs,
          Nat.mod_eq_of_lt (lane_lt _ _ _)]
        exact hf i hi
  | some (.configuration first), hd =>
    simp only [describes] at hd
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
    have n := says_names (set := false) (word := 4) (by omega) (by omega) hd.1.2 hd.1.1
    simp only [n.kind, n.block, n.word, Distributor.readRegister]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    split
    · next hx => exact (readFields_absent _ _ _ _ _ _ (show 32 * m.blocks ≤ first by omega)).symm
    · next hx =>
      rw [ite_eq_right (by decide)]
      unfold Core.Distributor.read
      simp only [n.kind]
      refine readFields_eq h hc (by omega) (by omega) (spread_lt _) fun i hi => ?_
      show lane 2 (spread _).toNat i = _
      rw [spread_testBit _ _ hi, shr_testBit _ (by rw [n.start]; omega), n.start]
      simp only [irqOf, show (first + i) % 32 = first % 32 + i by omega]
      split <;> rfl
  | some (.sgiPending set first count), hd =>
    simp only [describes, Bool.and_assoc] at hd
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd
    have n := says_names (by omega) (by omega) (by omega) hd.1
    obtain ⟨hw, rfl, ha, ha'⟩ := access_cases hd.2.2
    simp only [n.kind, n.block, n.word, Distributor.readRegister]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    split
    · next hx => exact (readFields_absent _ _ _ _ _ _ (show 32 * m.blocks ≤ first by omega)).symm
    · next hx =>
      rw [ite_eq_right (by decide)]
      unfold Core.Distributor.read
      simp only [n.kind, n.bytes]
      obtain ⟨hlt, hf⟩ := bytes_read
        (w := m.word (m.bank cpu (first / 32)) (9 + first % 32 / 8)) hw n.start ha
      refine readFields_eq h hc (by omega) ha' hlt ?_
      intro i hi
      have hs := (irqOf_byte (w := m.word (m.bank cpu (first / 32))) (first := first) (i := i)
        (by omega)).2.2 hd.2.1
      rw [hs, Nat.mod_eq_of_lt (lane_lt _ _ _)]
      exact hf i hi

/-! ## Writing -/

/-- The interrupts a write of kind 4, 5 or 6 names. -/
private theorem named_testBit {block value : UInt64} (six : Bool) {i : Nat} (hi : i < 32) :
    (value &&& ((if six then 0 else Core.Distributor.generated block) ^^^
      (0xffffffff : UInt64))).toNat.testBit i =
      (value.toNat.testBit i && (six || !(decide (block.toNat = 0) && decide (i < 16)))) := by
  rw [UInt64.toNat_and, Nat.testBit_and]
  congr 1
  unfold Core.Distributor.generated
  rw [beq_toNat]
  have k0 : ∀ i : Fin 32, ((0 : UInt64) ^^^ 0xffffffff).toNat.testBit i = true := by decide +kernel
  have k1 : ∀ i : Fin 32, ((0xffff : UInt64) ^^^ 0xffffffff).toNat.testBit i =
    !decide (i.val < 16) := by decide +kernel
  have h0 := k0 ⟨i, hi⟩
  have h1 := k1 ⟨i, hi⟩
  simp only at h0 h1
  cases six
  · by_cases hb : block.toNat = 0
    · simpa [hb] using h1
    · simpa [hb] using h0
  · simpa using h0

private theorem write_mask {c w value p : UInt64} {set : Bool} {i : Nat} (hi : i < 32)
    (hk : part c 0 = 4 ∨ part c 0 = 5 ∨ part c 0 = 6)
    (hs : part c 1 = if set then 1 else 0) :
    (Core.Distributor.write c w value p).toNat.testBit i =
      if value.toNat.testBit i ∧ (part c 0 = 6 ∨ ¬ ((part c 2).toNat = 0 ∧ i < 16)) then set
      else w.toNat.testBit i := by
  have hk' : (part c 0 == 4 || part c 0 == 5 || part c 0 == 6) = true := by
    rcases hk with h | h | h <;> rw [h] <;> rfl
  have hn := named_testBit (block := part c 2) (value := value) (part c 0 == 6) hi
  unfold Core.Distributor.write
  simp only [hk', ite_true]
  generalize value &&& _ = named at *
  have h1 : (part c 1 == 1) = set := by rw [hs]; cases set <;> rfl
  rw [h1]
  have cond : (value.toNat.testBit i ∧ (part c 0 = 6 ∨ ¬ ((part c 2).toNat = 0 ∧ i < 16))) ↔
      named.toNat.testBit i = true := by
    rw [hn]
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
      Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not, not_and]
  simp only [cond]
  cases set
  · rw [ite_eq_right (by decide), clear_testBit]
    cases named.toNat.testBit i <;> simp
  · rw [ite_eq_left rfl, or_testBit]
    cases named.toNat.testBit i <;> simp

private theorem write_same {c w value p : UInt64} (hk : part c 0 = 2 ∨ part c 0 = 3) :
    Core.Distributor.write c w value p = w := by
  unfold Core.Distributor.write
  rcases hk with h | h <;> simp only [h] <;> rfl

/-- A run of bytes put in a word. -/
private theorem shifted_testBit {x s : UInt64} {start count : Nat} (ha : start + count ≤ 8)
    (hc : 0 < count) (hs : s.toNat = 8 * start) (hx : x.toNat < 2 ^ (8 * count)) {j k : Nat}
    (hj : j < 8) (hk : k < 8) :
    (x <<< s).toNat.testBit (8 * j + k) =
      (decide (start ≤ j ∧ j < start + count) && x.toNat.testBit (8 * (j - start) + k)) := by
  rw [shl_testBit _ (by omega), hs]
  by_cases h1 : start ≤ j
  · rw [show 8 * j + k - 8 * start = 8 * (j - start) + k by omega]
    by_cases h2 : j < start + count
    · simp [h1, h2, show 8 * j + k < 64 by omega, show 8 * start ≤ 8 * j + k by omega]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide)
        (show 8 * count ≤ 8 * (j - start) + k by omega)))]
      simp
  · simp [h1, show ¬ 8 * start ≤ 8 * j + k by omega]

/-- Bytes written over a run of a word's bytes. -/
private theorem replaced {w x covered s : UInt64} {start count : Nat} (ha : start + count ≤ 8)
    (hc : 0 < count) (hs : s.toNat = 8 * start) (hx : x.toNat < 2 ^ (8 * count))
    (hm : covered.toNat = 2 ^ (8 * count) - 1) {j : Nat} (hj : j < 8) :
    lane 8 (w &&& ((covered <<< s) ^^^ 0xffffffffffffffff) ||| x <<< s).toNat j =
      if start ≤ j ∧ j < start + count then lane 8 x.toNat (j - start) else lane 8 w.toNat j := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 8
  · have hcov : covered.toNat < 2 ^ (8 * count) := by
      rw [hm]; exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)
    rw [lane_testBit, or_testBit, clear_testBit, shifted_testBit ha hc hs hcov hj hk,
      shifted_testBit ha hc hs hx hj hk, hm, Nat.testBit_two_pow_sub_one]
    by_cases h : start ≤ j ∧ j < start + count
    · rw [ite_eq_left h, lane_testBit]
      simp [h, hk, show 8 * (j - start) + k < 8 * count by omega]
    · rw [ite_eq_right h, lane_testBit]
      simp [h, hk]
  · split <;> simp [lane_testBit, hk]

/-- Bits set in, or cleared from, a run of a word's bytes. -/
private theorem merged {w x s : UInt64} {start count : Nat} (ha : start + count ≤ 8)
    (hc : 0 < count) (hs : s.toNat = 8 * start) (hx : x.toNat < 2 ^ (8 * count)) {j : Nat}
    (hj : j < 8) :
    lane 8 (w ||| x <<< s).toNat j =
        (if start ≤ j ∧ j < start + count then lane 8 w.toNat j ||| lane 8 x.toNat (j - start)
          else lane 8 w.toNat j) ∧
      lane 8 (w &&& ((x <<< s) ^^^ 0xffffffffffffffff)).toNat j =
        (if start ≤ j ∧ j < start + count then
          lane 8 w.toNat j ^^^ (lane 8 w.toNat j &&& lane 8 x.toNat (j - start))
          else lane 8 w.toNat j) := by
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro k <;> by_cases hk : k < 8
  · rw [lane_testBit, or_testBit, shifted_testBit ha hc hs hx hj hk]
    by_cases h : start ≤ j ∧ j < start + count
    · rw [ite_eq_left h, Nat.testBit_or, lane_testBit, lane_testBit]; simp [h, hk]
    · rw [ite_eq_right h, lane_testBit]; simp [h, hk]
  · split <;> simp [lane_testBit, hk]
  · rw [lane_testBit, clear_testBit, shifted_testBit ha hc hs hx hj hk]
    by_cases h : start ≤ j ∧ j < start + count
    · rw [ite_eq_left h, Nat.testBit_xor, Nat.testBit_and, lane_testBit, lane_testBit]
      simp only [h, hk, and_self, decide_true, Bool.true_and]
      cases w.toNat.testBit (8 * j + k) <;> cases x.toNat.testBit (8 * (j - start) + k) <;> rfl
    · rw [ite_eq_right h, lane_testBit]; simp [h, hk]
  · split <;> simp [lane_testBit, hk]

/-- One bit for each processor. -/
theorem everyone_toNat (p : Nat) (hp : p ≤ 8) :
    (everyone (.ofNat p)).toNat = 2 ^ p - 1 := by
  have : ∀ p : Fin 9, (everyone (.ofNat p)).toNat = 2 ^ p.val - 1 := by decide +kernel
  exact this ⟨p, by omega⟩

private theorem four_testBit (p : Nat) (hp : p ≤ 8) {i k : Nat} (hi : i < 4) (hk : k < 8) :
    (four (everyone (.ofNat p))).toNat.testBit (8 * i + k) = decide (k < p) := by
  have : ∀ p : Fin 9, ∀ i : Fin 4, ∀ k : Fin 8,
    (four (everyone (.ofNat p))).toNat.testBit (8 * i.val + k.val) = decide (k.val < p.val) := by
    decide +kernel
  exact this ⟨p, by omega⟩ ⟨i, hi⟩ ⟨k, hk⟩

private theorem span_testBit {b : UInt64} (hb : b = 1 ∨ b = 4) {i k : Nat} (hi : i < b.toNat)
    (hk : k < 8) : (Core.Distributor.span b).toNat.testBit (8 * i + k) = true := by
  rw [span_toNat hb, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (by omega)

private theorem span_bound {b : UInt64} (hb : b = 1 ∨ b = 4) (x y : UInt64) :
    (x &&& Core.Distributor.span b &&& y).toNat < 2 ^ (8 * b.toNat) := by
  rw [UInt64.toNat_and, UInt64.toNat_and, span_toNat hb]
  exact Nat.lt_of_le_of_lt Nat.and_le_left
    (Nat.and_lt_two_pow _ (Nat.sub_lt (Nat.two_pow_pos _) (by decide)))

/-- The bytes written, confined to processors that exist. -/
private theorem real_lane {b : UInt64} (hb : b = 1 ∨ b = 4) (value : UInt64) {p : Nat} (hp : p ≤ 8)
    {i : Nat} (hi : i < b.toNat) :
    lane 8 (value &&& Core.Distributor.span b &&& four (everyone (.ofNat p))).toNat i =
      lane 8 value.toNat i &&& (2 ^ p - 1) := by
  have h4 : i < 4 := by rcases hb with h | h <;> subst h <;> simp at hi <;> omega
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, lane_testBit, lane_testBit, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < 8
  · rw [UInt64.toNat_and, Nat.testBit_and, UInt64.toNat_and, Nat.testBit_and, span_testBit hb hi hk,
      four_testBit p hp h4 hk, Bool.and_true, Bool.and_assoc]
  · simp [hk]

/-- The bytes written, as priorities. -/
private theorem steps_lane {b : UInt64} (hb : b = 1 ∨ b = 4) (value : UInt64)
    {i : Nat} (hi : i < b.toNat) :
    lane 8 (value &&& Core.Distributor.span b &&& 0xf8f8f8f8).toNat i =
      lane 8 value.toNat i / 8 * 8 := by
  have h4 : i < 4 := by rcases hb with h | h <;> subst h <;> simp at hi <;> omega
  apply Nat.eq_of_testBit_eq
  intro k
  rw [show (8 : Nat) = 2 ^ 3 from rfl, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow,
    show (2 : Nat) ^ 3 = 8 from rfl, lane_testBit, lane_testBit]
  by_cases hk : k < 8
  · have : ∀ i : Fin 4, ∀ k : Fin 8, (0xf8f8f8f8 : UInt64).toNat.testBit (8 * i.val + k.val) =
        decide (3 ≤ k.val) := by decide +kernel
    rw [UInt64.toNat_and, Nat.testBit_and, UInt64.toNat_and, Nat.testBit_and, span_testBit hb hi hk,
      this ⟨i, h4⟩ ⟨k, hk⟩]
    by_cases h3 : 3 ≤ k
    · simp [h3, hk]
    · simp [h3]
  · simp only [hk, decide_false, Bool.false_and]
    rw [show decide (k - 3 + 3 < 8) = false from decide_eq_false (by omega)]
    simp

private theorem lane_one_iff (v i : Nat) : lane 1 v i = 1 ↔ v.testBit i = true := by
  rw [lane_one]; cases v.testBit i <;> decide

private theorem isSgi_iff {n first : Nat} (hn : n / 32 = first / 32) :
    (¬ isSgi n = true) ↔ ¬ (first / 32 = 0 ∧ n % 32 < 16) := by
  simp only [isSgi, decide_eq_true_eq]; omega

/-- The senders of a write to `GICD_SGIR`. -/
private theorem recipients_eq {m : Banks} (h : m.Valid) {cpu : Nat} (hc : cpu < m.processors)
    (value : UInt64) :
    (Core.Distributor.recipients value (.ofNat cpu) (.ofNat m.processors)).toNat =
      m.distributor.sgiTargets cpu value.toNat := by
  have hp := h.processors
  have key : ∀ p : Fin 9, ∀ c : Fin 8, c.val < p.val →
      (everyone (.ofNat p) &&& ((1 : UInt64) <<< UInt64.ofNat c ^^^ 0xff)).toNat =
        (2 ^ p.val - 1) ^^^ (2 ^ c.val &&& (2 ^ p.val - 1)) ∧
      ((1 : UInt64) <<< UInt64.ofNat c).toNat = 2 ^ c.val &&& (2 ^ p.val - 1) := by decide +kernel
  obtain ⟨k1, k2⟩ := key ⟨m.processors, by omega⟩ ⟨cpu, by omega⟩ hc
  have hf : (value >>> 24 &&& 3).toNat = lane 2 (value.toNat / 2 ^ 24) 0 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, show (3 : UInt64).toNat = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (24 : UInt64).toNat % 64 = 24 from rfl,
      Nat.shiftRight_eq_div_pow]
    simp only [lane, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  have h0 : (value >>> 16 &&& everyone (.ofNat m.processors)).toNat =
      lane 8 (value.toNat / 2 ^ 16) 0 &&& (2 ^ m.processors - 1) := by
    rw [UInt64.toNat_and, everyone_toNat _ hp.2]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.testBit_and, shr_testBit _ (by decide), lane_testBit,
      Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one,
      show (16 : UInt64).toNat = 16 from rfl]
    by_cases hk : k < m.processors
    · simp [hk, show k < 8 by omega, Nat.add_comm]
    · simp [hk]
  have hlt := lane_lt 2 (value.toNat / 2 ^ 24) 0
  unfold Core.Distributor.recipients Distributor.sgiTargets
  rw [show m.distributor.everyone = 2 ^ m.processors - 1 from rfl]
  simp only [beq_toNat, hf]
  generalize lane 2 (value.toNat / 2 ^ 24) 0 = x at *
  have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
  rcases this with e | e | e | e <;> subst e
  · exact h0
  · exact k1
  · exact k2
  · rfl

/-- The memory after interrupt `n` is sent to those of the first `j` processors
that `targets` names. -/
private noncomputable def sent (m : Banks) (cpu n : Nat) (targets : UInt64) (j : Nat) : Banks where
  word b w :=
    if b < j ∧ w = 9 + n / 8 ∧ targets.toNat.testBit b = true then
      Core.Distributor.put (m.word b w) (.ofNat (8 * (n % 8) + cpu)) 1
    else m.word b w
  enabled := m.enabled
  processors := m.processors
  blocks := m.blocks

private theorem sendTo_word (m : Banks) (cpu n : Nat) (targets : UInt64) :
    m.sendTo cpu n targets = sent m cpu n targets m.processors := by
  have step : ∀ j, (List.range j).foldl (fun m c =>
      if targets.toNat.testBit c then
        m.set c (9 + n / 8)
          (Core.Distributor.put (m.word c (9 + n / 8)) (.ofNat (8 * (n % 8) + cpu)) 1)
      else m) m = sent m cpu n targets j := by
    intro j
    induction j with
    | zero => simp [sent]
    | succ j ih =>
      rw [List.range_succ, List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil, sent, Banks.set]
      by_cases ht : targets.toNat.testBit j = true
      · simp only [ht, ite_true]
        congr 1
        funext b w
        by_cases hb : b = j
        · subst hb
          by_cases hw : w = 9 + n / 8
          · subst hw; simp [ht]
          · simp [hw]
        · simp [hb, show b < j + 1 ↔ b < j by omega]
      · simp only [ht, Bool.false_eq_true, ite_false]
        congr 1
        funext b w
        by_cases hb : b = j
        · subst hb; simp [ht]
        · simp [show b < j + 1 ↔ b < j by omega]
  exact step m.processors

/-- Sending an interrupt does what the specification says. -/
private theorem sendTo_eq {m : Banks} (h : m.Valid) {cpu n : Nat} (hc : cpu < m.processors)
    (hn : n < 16) (targets : UInt64) (ht : targets.toNat < 2 ^ m.processors) :
    (m.sendTo cpu n targets).distributor = m.distributor.send cpu n targets.toNat := by
  have hp := h.processors
  have hbl := h.blocks
  have hi : ∀ k, (UInt64.ofNat (8 * (k % 8) + cpu)).toNat = 8 * (k % 8) + cpu := fun k =>
    UInt64.toNat_ofNat_of_lt' (show 8 * (k % 8) + cpu < 2 ^ 64 by omega)
  have hbit : ∀ b, targets.toNat.testBit b = true → b < m.processors := by
    intro b hb
    apply Decidable.byContradiction
    intro x
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ht (Nat.pow_le_pow_right (by decide)
      (by omega)))] at hb
    cases hb
  rw [sendTo_word]
  unfold Distributor.send Banks.distributor sent
  simp only [Distributor.mk.injEq, true_and]
  funext b k
  by_cases hx : k < 32 * m.blocks ∧ (if k < 32 then b < m.processors else b = 0)
  · rw [ite_eq_left hx]
    show irqOf (fun w => if m.bank b (k / 32) < m.processors ∧ w = 9 + n / 8 ∧
        targets.toNat.testBit (m.bank b (k / 32)) = true then
          Core.Distributor.put (m.word (m.bank b (k / 32)) w) (.ofNat (8 * (n % 8) + cpu)) 1
        else m.word (m.bank b (k / 32)) w) k = _
    rw [ite_eq_left hx]
    by_cases hon : m.bank b (k / 32) < m.processors ∧
        targets.toNat.testBit (m.bank b (k / 32)) = true
    · have hk32 : k < 32 := by
        apply Decidable.byContradiction
        intro h32
        have := hon.1
        unfold Banks.bank at this
        rw [ite_eq_right (by omega)] at this
        omega
      have hbank : m.bank b (k / 32) = b := by
        unfold Banks.bank; rw [ite_eq_left (by omega)]
      rw [hbank] at hon ⊢
      rw [show (fun w => if b < m.processors ∧ w = 9 + n / 8 ∧ targets.toNat.testBit b = true then
          Core.Distributor.put (m.word b w) (.ofNat (8 * (n % 8) + cpu)) 1 else m.word b w) =
        fun w => if w = 9 + n / 8 then
          Core.Distributor.put (m.word b (9 + n / 8)) (.ofNat (8 * (n % 8) + cpu)) 1
          else m.word b w from by
            funext w
            by_cases hw : w = 9 + n / 8
            · subst hw; simp [hon]
            · simp [hw]]
      show changed _ _ _ _ = _
      rw [changed_targets, ite_eq_right (show ¬ (k % 32 / 8 = n / 8 ∧ 32 ≤ k) by omega)]
      have hs : ∀ j < 8, (Core.Distributor.put (m.word b (9 + n / 8))
          (.ofNat (8 * (n % 8) + cpu)) 1).toNat.testBit (8 * (k % 8) + j) =
          ((m.word b (9 + n / 8)).toNat.testBit (8 * (k % 8) + j) ||
            decide (k % 8 = n % 8 ∧ j = cpu)) := by
        intro j hj
        rw [put_testBit _ (by rw [hi]; omega) (.inr rfl), hi]
        by_cases hkj : k % 8 = n % 8 ∧ j = cpu
        · rw [ite_eq_left (by omega)]; simp [hkj]
        · rw [ite_eq_right (by omega)]; simp [hkj]
      by_cases hq : k % 32 / 8 = n / 8 ∧ k < 16
      · have ho : (irqOf (m.word b) k).sources = lane 8 (m.word b (9 + n / 8)).toNat (k % 8) := by
          simp only [irqOf]
          rw [ite_eq_left hq.2, hq.1, show k % 32 % 8 = k % 8 by omega]
        rw [ite_eq_left hq]
        by_cases hkn : k = n
        · rw [ite_eq_left ⟨hkn, hn, hon.2⟩]
          simp only [Irq.mk.injEq, true_and]
          rw [ho]
          apply Nat.eq_of_testBit_eq
          intro j
          rw [Nat.testBit_or, lane_testBit, lane_testBit, Distributor.everyone, Nat.testBit_and,
            Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow,
            show k % 32 % 8 = k % 8 by omega]
          by_cases hj : j < 8
          · rw [hs j hj]
            by_cases hjc : j = cpu
            · subst hjc; simp [hj, hc, hkn]
            · simp [hj, hjc, Ne.symm hjc]
          · simp [hj, show ¬ cpu = j by omega]
        · rw [ite_eq_right (fun x => hkn x.1)]
          have : lane 8 (Core.Distributor.put (m.word b (9 + n / 8))
              (.ofNat (8 * (n % 8) + cpu)) 1).toNat (k % 32 % 8) =
              (irqOf (m.word b) k).sources := by
            rw [ho]
            apply Nat.eq_of_testBit_eq
            intro j
            rw [lane_testBit, lane_testBit, show k % 32 % 8 = k % 8 by omega]
            by_cases hj : j < 8
            · rw [hs j hj]; simp [show ¬ k % 8 = n % 8 by omega]
            · simp [hj]
          rw [this]
      · rw [ite_eq_right hq, ite_eq_right (fun x => hq (by omega))]
    · have hoff : ∀ w, ¬ (m.bank b (k / 32) < m.processors ∧ w = 9 + n / 8 ∧
          targets.toNat.testBit (m.bank b (k / 32)) = true) := fun w x => hon ⟨x.1, x.2.2⟩
      simp only [hoff, ite_false]
      rw [ite_eq_right]
      intro x
      apply hon
      have : m.bank b (k / 32) = b := by
        unfold Banks.bank; rw [ite_eq_left (by omega)]
      rw [this]
      exact ⟨hbit b x.2.2, x.2.2⟩
  · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right]
    intro x
    exact hx ⟨by omega, by rw [ite_eq_left (by omega)]; exact hbit b x.2.2⟩

/-- A write to the face's memory is the write to the distributor it stands
for. -/
theorem write_eq {m : Banks} (h : m.Valid) {cpu : Nat} (hc : cpu < m.processors)
    (offset value : UInt64) {b : UInt64} (hb : b ∈ ([1, 2, 4, 8] : List UInt64)) :
    (m.writeAt cpu offset b value).distributor =
      m.distributor.write cpu offset.toNat (widthOf b) value.toNat := by
  have hd := register_describes offset hb
  obtain ⟨hcpu, hproc⟩ := cpu_toNat h hc
  have hp := h.processors
  have hbl := h.blocks
  unfold Distributor.write Banks.writeAt
  generalize Core.Distributor.register offset b = c at *
  generalize Register.ofAccess? offset.toNat (widthOf b) = r at *
  match r, hd with
  | none, hd =>
    simp only [describes, beq_iff_eq] at hd
    subst hd
    rfl
  | some .control, hd =>
    simp only [describes, beq_iff_eq] at hd
    simp only [hd, Distributor.writeRegister]
    rw [ite_eq_right (by decide), ite_eq_left trivial]
    simp only [Banks.distributor, Banks.bank, beq_toNat, UInt64.toNat_mod]
    rfl
  | some .type, hd =>
    simp only [describes, beq_iff_eq] at hd
    simp only [hd, Distributor.writeRegister]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    split
    · rfl
    · rw [write_same (.inl hd), set_same]
  | some .implementer, hd =>
    simp only [describes, beq_iff_eq] at hd
    simp only [hd, Distributor.writeRegister]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    split
    · rfl
    · rw [write_same (.inr hd), set_same]
  | some .generate, hd =>
    simp only [describes, beq_iff_eq] at hd
    simp only [hd, Distributor.writeRegister]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left trivial]
    have ht := recipients_eq h hc value
    rw [sendTo_eq h hc (Nat.mod_lt _ (by decide)) _ ?_, ht]
    rw [ht]
    have he : m.distributor.everyone < 2 ^ m.processors :=
      Nat.sub_lt (Nat.two_pow_pos _) (by decide)
    unfold Distributor.sgiTargets
    split
    · exact Nat.and_lt_two_pow _ he
    · exact Nat.xor_lt_two_pow he (Nat.and_lt_two_pow _ he)
    · exact Nat.and_lt_two_pow _ he
    · exact Nat.two_pow_pos _
  | some (.enable set first), hd =>
    simp only [describes, Bool.and_eq_true, decide_eq_true_eq] at hd
    have n := says_names (word := 0) (place := 0) (by decide) (by decide) hd.2 hd.1
    have h0 := n.within
    simp only [n.kind, n.block, n.word, Distributor.writeRegister, Register.span]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    split
    · next hx => exact (modify_absent _ _ _ _ _ (show 32 * m.blocks ≤ first by omega)).symm
    · next hx =>
      refine set_modify hc rfl (by omega) _ fun k hk => ?_
      have hw := write_mask (value := value) (p := .ofNat m.processors)
        (w := m.word (m.bank cpu (first / 32)) 0) (Nat.mod_lt k (show 32 > 0 by decide))
        (.inl n.kind) n.set
      rw [ite_eq_left (by omega), show first + (k - first) = k by omega]
      simp only [Register.apply, lane_one_iff, show k - first = k % 32 by omega,
        isSgi_iff hk]
      rw [n.kind, n.block] at hw
      simp only [show ¬ (4 : UInt64) = 6 by decide, false_or] at hw
      rw [changed_mask _ (by decide)]
      simp (decide := true) only [ite_true, ite_false, hw, irqOf]
      split <;> rfl
  | some (.active set first), hd =>
    simp only [describes, Bool.and_eq_true, decide_eq_true_eq] at hd
    have n := says_names (word := 3) (place := 0) (by decide) (by decide) hd.2 hd.1
    have h0 := n.within
    simp only [n.kind, n.block, n.word, Distributor.writeRegister, Register.span]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    split
    · next hx => exact (modify_absent _ _ _ _ _ (show 32 * m.blocks ≤ first by omega)).symm
    · next hx =>
      refine set_modify hc rfl (by omega) _ fun k hk => ?_
      have hw := write_mask (value := value) (p := .ofNat m.processors)
        (w := m.word (m.bank cpu (first / 32)) 3) (Nat.mod_lt k (show 32 > 0 by decide))
        (.inr (.inr n.kind)) n.set
      rw [ite_eq_left (by omega), show first + (k - first) = k by omega]
      simp only [Register.apply, lane_one_iff, show k - first = k % 32 by omega]
      rw [n.kind, n.block] at hw
      simp only [true_or, and_true] at hw
      rw [changed_mask _ (by decide)]
      simp (decide := true) only [ite_true, ite_false, hw, irqOf]
      split <;> rfl
  | some (.pending set first), hd =>
    simp only [describes, Bool.and_eq_true, decide_eq_true_eq] at hd
    have n := says_names (word := 1) (place := 0) (by decide) (by decide) hd.2 hd.1
    have h0 := n.within
    simp only [n.kind, n.block, n.word, Distributor.writeRegister, Register.span]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    split
    · next hx => exact (modify_absent _ _ _ _ _ (show 32 * m.blocks ≤ first by omega)).symm
    · next hx =>
      refine set_modify hc rfl (by omega) _ fun k hk => ?_
      have hw := write_mask (value := value) (p := .ofNat m.processors)
        (w := m.word (m.bank cpu (first / 32)) 1) (Nat.mod_lt k (show 32 > 0 by decide))
        (.inr (.inl n.kind)) n.set
      rw [ite_eq_left (by omega), show first + (k - first) = k by omega]
      simp only [Register.apply, lane_one_iff, show k - first = k % 32 by omega,
        isSgi_iff hk]
      rw [n.kind, n.block] at hw
      simp only [show ¬ (5 : UInt64) = 6 by decide, false_or] at hw
      rw [changed_mask _ (by decide)]
      simp (decide := true) only [ite_true, ite_false, hw, irqOf]
      split <;> rfl
  | some (.priority first count), hd =>
    simp only [describes, Bool.and_assoc] at hd
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd
    have n := says_names (set := false) (by omega) (by omega) hd.2.1 hd.1
    obtain ⟨hw, rfl, ha, ha'⟩ := access_cases hd.2.2
    have h0 : 0 < b.toNat := by rcases hw with h | h <;> subst h <;> decide
    simp only [n.kind, n.block, n.word, Distributor.writeRegister, Register.span]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    split
    · next hx => exact (modify_absent _ _ _ _ _ (show 32 * m.blocks ≤ first by omega)).symm
    · next hx =>
      refine set_modify hc rfl ha' _ fun k hk => ?_
      have hr := fun j (hj : j < 8) => replaced
        (w := m.word (m.bank cpu (first / 32)) (5 + first % 32 / 8))
        (x := value &&& Core.Distributor.span b &&& 0xf8f8f8f8) ha h0
        (shift_toNat n.start) (span_bound hw value _) (span_toNat hw) hj
      unfold Core.Distributor.write
      simp (decide := true) only [n.kind, n.bytes, ite_true, ite_false]
      rw [changed_priority _ (by omega)]
      by_cases hin : first ≤ k ∧ k < first + b.toNat
      · rw [ite_eq_left hin, ite_eq_left (by omega), hr _ (by omega), ite_eq_left (by omega),
          steps_lane hw value (by omega), show k % 32 % 8 - first % 32 % 8 = k - first by omega]
        rfl
      · rw [ite_eq_right hin]
        by_cases hq : k % 32 / 8 = first % 32 / 8
        · rw [ite_eq_left hq, hr _ (by omega), ite_eq_right (by omega), ← hq]; rfl
        · rw [ite_eq_right hq]
  | some (.targets first count), hd =>
    simp only [describes, Bool.and_assoc] at hd
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd
    have n := says_names (set := false) (by omega) (by omega) hd.2.1 hd.1
    obtain ⟨hw, rfl, ha, ha'⟩ := access_cases hd.2.2
    have h0 : 0 < b.toNat := by rcases hw with h | h <;> subst h <;> decide
    simp only [n.kind, n.block, n.word, Distributor.writeRegister, Register.span]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    split
    · next hx => exact (modify_absent _ _ _ _ _ (show 32 * m.blocks ≤ first by omega)).symm
    · next hx =>
      refine set_modify hc rfl ha' _ fun k hk => ?_
      by_cases hon : ¬ first / 32 = 0 ∧ ¬ m.processors = 1
      · have hr := fun j (hj : j < 8) => replaced
          (w := m.word (m.bank cpu (first / 32)) (9 + first % 32 / 8))
          (x := value &&& Core.Distributor.span b &&& four (everyone (.ofNat m.processors))) ha h0
          (shift_toNat n.start) (span_bound hw value _) (span_toNat hw) hj
        unfold Core.Distributor.write
        simp (decide := true) only [n.kind, n.bytes, ite_true, ite_false, bne, beq_toNat _ 0,
          beq_toNat _ 1, hproc, n.block, UInt64.toNat_ofNat, Nat.zero_mod, hon, decide_false,
          Bool.not_false]
        rw [changed_targets]
        by_cases hin : first ≤ k ∧ k < first + b.toNat
        · rw [ite_eq_left hin, ite_eq_left (by omega), hr _ (by omega), ite_eq_left (by omega),
            real_lane hw value hp.2 (by omega), ite_eq_right (show ¬ (k % 32 / 8 = first % 32 / 8 ∧
              k < 16) by omega),
            show k % 32 % 8 - first % 32 % 8 = k - first by omega]
          simp only [Register.apply]
          rw [ite_eq_left ⟨by omega, hon.2⟩]
          rfl
        · rw [ite_eq_right hin,
            ite_eq_right (show ¬ (k % 32 / 8 = first % 32 / 8 ∧ k < 16) by omega)]
          by_cases hq : k % 32 / 8 = first % 32 / 8
          · rw [ite_eq_left (by omega), hr _ (by omega), ite_eq_right (by omega), ← hq]
            simp [irqOf, show ¬ k < 32 by omega]
          · rw [ite_eq_right (by omega)]
      · have hsame : Core.Distributor.write c
            (m.word (m.bank cpu (first / 32)) (9 + first % 32 / 8)) value (.ofNat m.processors) =
            m.word (m.bank cpu (first / 32)) (9 + first % 32 / 8) := by
          unfold Core.Distributor.write
          by_cases hz : first / 32 = 0
          · simp (decide := true) only [n.kind, ite_false, bne, beq_toNat _ 0, n.block, hz,
              UInt64.toNat_ofNat, Nat.zero_mod, decide_true, Bool.not_true, Bool.and_false,
              Bool.false_and, Bool.false_eq_true]
          · have h1 : m.processors = 1 := Decidable.byContradiction fun h1 => hon ⟨hz, h1⟩
            have hproc1 := hproc.trans h1
            simp (decide := true) only [n.kind, ite_false, bne, beq_toNat _ 1, hproc1,
              UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, decide_true, Bool.not_true,
              Bool.and_false, Bool.false_eq_true]
        rw [hsame, changed_same]
        simp only [Register.apply]
        rw [ite_eq_right (show ¬ (32 ≤ first + (k - first) ∧ m.distributor.processors ≠ 1) from
          fun x => hon ⟨by have := x.1; omega, x.2⟩), ite_self]
  | some (.configuration first), hd =>
    simp only [describes] at hd
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
    have n := says_names (set := false) (word := 4) (by omega) (by omega) hd.1.2 hd.1.1
    simp only [n.kind, n.block, n.word, Distributor.writeRegister, Register.span]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    split
    · next hx => exact (modify_absent _ _ _ _ _ (show 32 * m.blocks ≤ first by omega)).symm
    · next hx =>
      refine set_modify hc rfl (by omega) _ fun k hk => ?_
      by_cases hb0 : first / 32 = 0
      · have hsame : Core.Distributor.write c (m.word (m.bank cpu (first / 32)) 4) value
            (.ofNat m.processors) = m.word (m.bank cpu (first / 32)) 4 := by
          unfold Core.Distributor.write
          simp (decide := true) only [n.kind, ite_true, ite_false, beq_toNat _ 0, n.block, hb0]
        rw [hsame, changed_same]
        simp only [Register.apply]
        rw [ite_eq_right (show ¬ 32 ≤ first + (k - first) by omega), ite_self]
      · have hbit : (Core.Distributor.write c (m.word (m.bank cpu (first / 32)) 4) value
            (.ofNat m.processors)).toNat.testBit (k % 32) =
            if first ≤ k ∧ k < first + 16 then value.toNat.testBit (2 * (k - first) + 1)
            else (m.word (m.bank cpu (first / 32)) 4).toNat.testBit (k % 32) := by
          unfold Core.Distributor.write
          simp (decide := true) only [n.kind, ite_true, ite_false, beq_toNat _ 0, n.block, hb0,
            UInt64.toNat_ofNat, Nat.zero_mod, decide_false, Bool.false_eq_true]
          rw [or_testBit, clear_testBit, shl_testBit _ (by rw [n.start]; omega),
            shl_testBit _ (by rw [n.start]; omega), n.start, gather_testBit,
            show (0xffff : UInt64).toNat = 2 ^ 16 - 1 from rfl, Nat.testBit_two_pow_sub_one]
          by_cases hin : first ≤ k ∧ k < first + 16
          · rw [ite_eq_left hin, show k % 32 - first % 32 = k - first by omega]
            simp [show k - first < 16 by omega, show k % 32 < 64 by omega,
              show first % 32 ≤ k % 32 by omega]
          · rw [ite_eq_right hin]
            by_cases hle : first % 32 ≤ k % 32
            · simp [show ¬ k % 32 - first % 32 < 16 by omega]
            · simp [hle]
        rw [changed_mask _ (by decide), hbit]
        by_cases hin : first ≤ k ∧ k < first + 16
        · simp (decide := true) only [hin, and_self, ite_true, ite_false, Register.apply]
          rw [ite_eq_left (show 32 ≤ first + (k - first) by omega)]
          congr 1
          rw [show value.toNat.testBit (2 * (k - first) + 1) =
            (lane 2 value.toNat (k - first)).testBit 1 by rw [lane_testBit]; simp]
          have : ∀ x : Fin 4, x.val.testBit 1 = decide (2 ≤ x.val) := by decide
          exact this ⟨_, lane_lt 2 _ _⟩
        · simp (decide := true) only [hin, ite_true, ite_false]
          rfl
  | some (.sgiPending set first count), hd =>
    simp only [describes, Bool.and_assoc] at hd
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd
    have n := says_names (by omega) (by omega) (by omega) hd.1
    obtain ⟨hw, rfl, ha, ha'⟩ := access_cases hd.2.2
    have h0 : 0 < b.toNat := by rcases hw with h | h <;> subst h <;> decide
    simp only [n.kind, n.block, n.word, Distributor.writeRegister, Register.span]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    split
    · next hx => exact (modify_absent _ _ _ _ _ (show 32 * m.blocks ≤ first by omega)).symm
    · next hx =>
      refine set_modify hc rfl ha' _ fun k hk => ?_
      have hr := fun j (hj : j < 8) => merged
        (w := m.word (m.bank cpu (first / 32)) (9 + first % 32 / 8))
        (x := value &&& Core.Distributor.span b &&& four (everyone (.ofNat m.processors))) ha h0
        (shift_toNat n.start) (span_bound hw value _) hj
      have hv : Core.Distributor.write c (m.word (m.bank cpu (first / 32)) (9 + first % 32 / 8))
            value (.ofNat m.processors) =
          if set then m.word (m.bank cpu (first / 32)) (9 + first % 32 / 8) |||
            (value &&& Core.Distributor.span b &&& four (everyone (.ofNat m.processors))) <<<
              (8 * (part c 4 &&& 7))
          else m.word (m.bank cpu (first / 32)) (9 + first % 32 / 8) &&&
            (((value &&& Core.Distributor.span b &&& four (everyone (.ofNat m.processors))) <<<
              (8 * (part c 4 &&& 7))) ^^^ 0xffffffffffffffff) := by
        unfold Core.Distributor.write
        simp (decide := true) only [n.kind, n.bytes, n.set, ite_false]
        cases set <;> rfl
      rw [hv, changed_targets]
      by_cases hin : first ≤ k ∧ k < first + b.toNat
      · rw [ite_eq_left hin, ite_eq_right (show ¬ (k % 32 / 8 = first % 32 / 8 ∧ 32 ≤ k) by omega),
          ite_eq_left (by omega)]
        have ho : (irqOf (m.word (m.bank cpu (first / 32))) k).sources =
            lane 8 (m.word (m.bank cpu (first / 32)) (9 + first % 32 / 8)).toNat (k % 32 % 8) := by
          simp only [irqOf]
          rw [ite_eq_left (by omega), show k % 32 / 8 = first % 32 / 8 by omega]
        have hreal := real_lane hw value hp.2 (i := k - first) (by omega)
        obtain ⟨hor, hclear⟩ := hr (k % 32 % 8) (by omega)
        rw [ite_eq_left (by omega), show k % 32 % 8 - first % 32 % 8 = k - first by omega, hreal,
          ← ho] at hor hclear
        cases set
        · simp only [Bool.false_eq_true, ite_false, hclear, Register.apply]; rfl
        · simp only [ite_true, hor, Register.apply]; rfl
      · rw [ite_eq_right hin, ite_eq_right (show ¬ (k % 32 / 8 = first % 32 / 8 ∧ 32 ≤ k) by omega)]
        by_cases hq : k % 32 / 8 = first % 32 / 8 ∧ k < 16
        · obtain ⟨hor, hclear⟩ := hr (k % 32 % 8) (by omega)
          rw [ite_eq_right (by omega)] at hor hclear
          rw [ite_eq_left hq]
          have ho : (irqOf (m.word (m.bank cpu (first / 32))) k).sources =
              lane 8 (m.word (m.bank cpu (first / 32)) (9 + first % 32 / 8)).toNat
                (k % 32 % 8) := by
            simp only [irqOf]
            rw [ite_eq_left hq.2, hq.1]
          cases set
          · simp only [Bool.false_eq_true, ite_false, hclear, ← ho]
          · simp only [ite_true, hor, ← ho]
        · rw [ite_eq_right hq]

/-- Sending an interrupt changes no mask. -/
theorem sendTo_valid {m : Banks} (h : m.Valid) (cpu n : Nat) (targets : UInt64) :
    (m.sendTo cpu n targets).Valid := by
  rw [sendTo_word]
  refine ⟨h.processors, h.blocks, fun b w hw => ?_⟩
  simp only [sent]
  rw [ite_eq_right (by omega)]
  exact h.masks b w hw

/-- A write to a mask of 32 bits leaves 32 bits. -/
theorem write_lt {w value p : UInt64} (hw : w.toNat < 2 ^ 32) (offset : UInt64) {b : UInt64}
    (hb : b ∈ ([1, 2, 4, 8] : List UInt64))
    (h5 : (part (Core.Distributor.register offset b) 3).toNat < 5) :
    (Core.Distributor.write (Core.Distributor.register offset b) w value p).toNat < 2 ^ 32 := by
  have hd := register_describes offset hb
  generalize Core.Distributor.register offset b = c at *
  generalize Register.ofAccess? offset.toNat (widthOf b) = r at *
  have hz : ∀ (x : UInt64) i, x.toNat < 2 ^ 32 → 32 ≤ i → x.toNat.testBit i = false :=
    fun x i hx hi =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))
  have mask : part c 0 = 4 ∨ part c 0 = 5 ∨ part c 0 = 6 →
      (Core.Distributor.write c w value p).toNat < 2 ^ 32 := by
    intro hk
    have hk' : (part c 0 == 4 || part c 0 == 5 || part c 0 == 6) = true := by
      rcases hk with h | h | h <;> rw [h] <;> rfl
    have hn : ((if part c 0 == 6 then 0 else Core.Distributor.generated (part c 2)) ^^^
        (0xffffffff : UInt64)).toNat < 2 ^ 32 := by
      unfold Core.Distributor.generated
      split
      · decide
      · split <;> decide
    unfold Core.Distributor.write
    simp only [hk', ite_true]
    apply lt_of_bits
    intro i hi
    split
    · rw [or_testBit, hz w i hw hi, UInt64.toNat_and, Nat.testBit_and, hz _ i hn hi]; simp
    · rw [clear_testBit, hz w i hw hi]; simp
  match r, hd with
  | none, hd =>
    simp only [describes, beq_iff_eq] at hd
    subst hd
    exact hw
  | some .control, hd =>
    simp only [describes, beq_iff_eq] at hd
    unfold Core.Distributor.write
    simp only [hd]; exact hw
  | some .type, hd =>
    simp only [describes, beq_iff_eq] at hd
    rw [write_same (.inl hd)]; exact hw
  | some .implementer, hd =>
    simp only [describes, beq_iff_eq] at hd
    rw [write_same (.inr hd)]; exact hw
  | some .generate, hd =>
    simp only [describes, beq_iff_eq] at hd
    unfold Core.Distributor.write
    simp only [hd]; exact hw
  | some (.enable set first), hd =>
    simp only [describes, Bool.and_eq_true, decide_eq_true_eq] at hd
    exact mask (.inl (says_names (word := 0) (place := 0) (by decide) (by decide) hd.2 hd.1).kind)
  | some (.pending set first), hd =>
    simp only [describes, Bool.and_eq_true, decide_eq_true_eq] at hd
    exact mask
      (.inr (.inl (says_names (word := 1) (place := 0) (by decide) (by decide) hd.2 hd.1).kind))
  | some (.active set first), hd =>
    simp only [describes, Bool.and_eq_true, decide_eq_true_eq] at hd
    exact mask
      (.inr (.inr (says_names (word := 3) (place := 0) (by decide) (by decide) hd.2 hd.1).kind))
  | some (.priority first count), hd =>
    simp only [describes, Bool.and_assoc] at hd
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd
    have := (says_names (set := false) (by omega) (by omega) hd.2.1 hd.1).word
    omega
  | some (.targets first count), hd =>
    simp only [describes, Bool.and_assoc] at hd
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd
    have := (says_names (set := false) (by omega) (by omega) hd.2.1 hd.1).word
    omega
  | some (.sgiPending set first count), hd =>
    simp only [describes, Bool.and_assoc] at hd
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd
    have := (says_names (by omega) (by omega) (by omega) hd.1).word
    omega
  | some (.configuration first), hd =>
    simp only [describes] at hd
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
    have n := says_names (set := false) (word := 4) (by omega) (by omega) hd.1.2 hd.1.1
    unfold Core.Distributor.write
    simp (decide := true) only [n.kind, ite_true, ite_false]
    split
    · exact hw
    · apply lt_of_bits
      intro i hi
      rw [or_testBit, clear_testBit, hz w i hw hi, Bool.false_and, Bool.false_or,
        shl_testBit _ (by rw [n.start]; omega), gather_testBit, n.start,
        show decide (i - first % 32 < 16) = false from decide_eq_false (by omega)]
      simp

end Odo.Refinement.Distributor
