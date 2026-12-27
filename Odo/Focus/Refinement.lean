-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Distributor.Refinement.Bits
import Odo.Focus.Impl
import Odo.Focus.Spec

/-!
# Who hears the keyboard: the core meets its specification

`key_correct` and `mark_keeps` are about one key, and `settle_correct` about the loop that
`rust/odo-core-focus` runs to say in which keys two listeners' beliefs differ.
-/

namespace Odo.Refinement.Focus

open Odo.Spec.Focus
open Odo.Spec.VirtioInput (Event isKey isButton)

/-! ## Bits -/

/-- Bit `i` of a word. -/
noncomputable def has (word : UInt64) (i : Nat) : Bool := word.toNat.testBit i

private theorem low6 (w : UInt64) : (w &&& 63).toNat = w.toNat % 64 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 6

/-- A key's bit. -/
theorem bit_toNat (code : UInt64) : (Core.Focus.bit code).toNat = 2 ^ (code.toNat % 64) := by
  unfold Core.Focus.bit
  have : code.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [UInt64.toNat_shiftLeft, low6, Nat.mod_mod, show (1 : UInt64).toNat = 1 from rfl,
    Nat.one_shiftLeft]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) this)

/-- A mask of one bit asks for that bit. -/
theorem and_eq_zero {word mask : UInt64} {k : Nat} (hm : mask.toNat = 2 ^ k) :
    (word &&& mask == 0) = !has word k := by
  have e : (word &&& mask == 0) = decide ((word &&& mask).toNat = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toNat_inj, decide_eq_true_eq]; rfl
  rw [e, UInt64.toNat_and, hm, has]
  cases h : word.toNat.testBit k
  · simp only [Bool.not_false, decide_eq_true_eq]
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hb : k = b
    · subst hb; rw [h]; rfl
    · simp [hb]
  · simp only [Bool.not_true, decide_eq_false_iff_not]
    intro h0
    have := congrArg (Nat.testBit · k) h0
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, h, Nat.zero_testBit] at this
    cases this

/-- **Refinement**, for a key: what the core says to do. -/
theorem key_correct (code down held told first second : UInt64) :
    (Core.Focus.key code down held told first second).toNat =
      if down = 0 then (has told (code.toNat % 64)).toNat
      else if !exists? code.toNat || has held (code.toNat % 64) then 0
      else if code.toNat = chordKey &&
        ((has first 29 || has second 33) && (has first 56 || has second 36)) then 2 else 1 := by
  unfold Core.Focus.key
  have h1 : (code == 1) = decide (code.toNat = chordKey) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toNat_inj, decide_eq_true_eq]; rfl
  have he : ((code == 0 || decide (248 < code)) && (decide (code < 0x110) || decide (0x112 < code))) =
      !exists? code.toNat := by
    have h0 : (code == 0) = decide (code.toNat = 0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toNat_inj, decide_eq_true_eq]; rfl
    simp only [h0, exists?, isKey, isButton, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  simp only [bne, he, h1, and_eq_zero (bit_toNat code),
    and_eq_zero (k := 29) (mask := 0x20000000) rfl, and_eq_zero (k := 33) (mask := 0x200000000) rfl,
    and_eq_zero (k := 56) (mask := 0x100000000000000) rfl,
    and_eq_zero (k := 36) (mask := 0x1000000000) rfl, Bool.not_not, beq_iff_eq]
  by_cases hd : down = 0
  · simp only [hd, ite_true]; cases has told (code.toNat % 64) <;> rfl
  simp only [hd, ite_false, Bool.and_assoc]
  cases exists? code.toNat
  · rfl
  cases has held (code.toNat % 64)
  · cases decide (code.toNat = chordKey) <;>
      cases ((has first 29 || has second 33) && (has first 56 || has second 36)) <;> rfl
  · rfl

/-- A key's word afterwards. -/
theorem mark_has (code down word : UInt64) (i : Nat) (hi : i < 64) :
    has (Core.Focus.mark code down word) i =
      if i = code.toNat % 64 then down != 0 else has word i := by
  have b : has (Core.Focus.bit code) i = decide (code.toNat % 64 = i) := by
    rw [has, bit_toNat, Nat.testBit_two_pow]
  unfold Core.Focus.mark
  by_cases hd : down = 0
  · have n : has (~~~Core.Focus.bit code) i = !decide (code.toNat % 64 = i) := by
      rw [← b, has, has, UInt64.toNat_not, Nat.sub_right_comm, Nat.sub_sub,
        show UInt64.size = 2 ^ 64 from rfl,
        Nat.testBit_two_pow_sub_succ (Core.Focus.bit code).toNat_lt]
      simp [hi]
    have : has (word &&& ~~~Core.Focus.bit code) i = (has word i && !decide (code.toNat % 64 = i)) := by
      rw [← n]; simp only [has, UInt64.toNat_and, Nat.testBit_and]
    simp only [hd, beq_self_eq_true, ite_true, this, bne_self_eq_false]
    by_cases hc : i = code.toNat % 64
    · simp [hc]
    · simp [hc, Ne.symm hc]
  · have : has (word ||| Core.Focus.bit code) i = (has word i || decide (code.toNat % 64 = i)) := by
      rw [← b]; simp only [has, UInt64.toNat_or, Nat.testBit_or]
    have hd' : (down == 0) = false := by simpa using hd
    simp only [hd', Bool.false_eq_true, ite_false, this, bne, Bool.not_false]
    by_cases hc : i = code.toNat % 64
    · simp [hc]
    · simp [hc, Ne.symm hc]

/-! ## The lowest bit that differs -/

/-- Bits below `n` are 0, and one of the next `k` is not. -/
def Within (w n k : Nat) : Prop := w % 2 ^ n = 0 ∧ w / 2 ^ n % 2 ^ k ≠ 0

/-- One half of the bits is left out. -/
theorem Within.half {w n h : Nat} (i : Within w n (h + h)) :
    Within w (n + if w / 2 ^ n % 2 ^ h = 0 then h else 0) h := by
  obtain ⟨h1, h2⟩ := i
  split
  · rename_i hz
    refine ⟨?_, fun hn => h2 ?_⟩
    · rw [Nat.pow_add, Nat.mod_mul, h1, hz]; rfl
    · rw [Nat.pow_add, ← Nat.div_div_eq_div_mul] at hn
      rw [Nat.pow_add, Nat.mod_mul, hz, hn]; rfl
  · rename_i hz; exact ⟨h1, hz⟩

/-- One step of the core's search. -/
private theorem step {w n mask width : UInt64} {h : Nat} (hs : n.toNat < 64)
    (hn : n.toNat + (h + h) ≤ 64) (hm : mask.toNat = 2 ^ h - 1) (hw : width.toNat = h)
    (i : Within w.toNat n.toNat (h + h)) :
    Within w.toNat (n + Core.Focus.empty (w >>> n) mask width).toNat h ∧
      (n + Core.Focus.empty (w >>> n) mask width).toNat + h ≤ 64 ∧
      n.toNat ≤ (n + Core.Focus.empty (w >>> n) mask width).toNat := by
  have e : ((w >>> n) &&& mask).toNat = w.toNat / 2 ^ n.toNat % 2 ^ h := by
    rw [UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_shiftRight,
      Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow]
  have m : (Core.Focus.empty (w >>> n) mask width).toNat =
      if w.toNat / 2 ^ n.toNat % 2 ^ h = 0 then h else 0 := by
    unfold Core.Focus.empty
    simp only [beq_iff_eq, ← UInt64.toNat_inj, e, UInt64.toNat_zero]
    split
    · exact hw
    · rfl
  have sum : (n + Core.Focus.empty (w >>> n) mask width).toNat =
      n.toNat + if w.toNat / 2 ^ n.toNat % 2 ^ h = 0 then h else 0 := by
    rw [UInt64.toNat_add, m, Nat.mod_eq_of_lt (by split <;> omega)]
  rw [sum]
  exact ⟨i.half, by split <;> omega, by omega⟩

/-- **Refinement**, for a word of keys: the first that is believed other than it is. -/
theorem differs_correct (before now : UInt64) :
    (Core.Focus.differs before now = 128 ∧ before = now) ∨
      ∃ i < 64, (Core.Focus.differs before now).toNat = i + 64 * (has now i).toNat ∧
        has before i ≠ has now i ∧ ∀ j < i, has before j = has now j := by
  unfold Core.Focus.differs
  by_cases h0 : before ^^^ now = 0
  · refine .inl ⟨by simp [h0], ?_⟩
    simpa using h0
  refine .inr ?_
  simp only [beq_iff_eq, h0, ite_false]
  have start : Within (before ^^^ now).toNat (0 : UInt64).toNat (32 + 32) := by
    have := (before ^^^ now).toNat_lt
    refine ⟨Nat.mod_one _, fun h => h0 (UInt64.toNat_inj.mp ?_)⟩
    rw [show (0 : UInt64).toNat = 0 from rfl, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt this] at h
    exact h
  generalize hx : before ^^^ now = x at *
  have shift : x >>> 0 = x := by simp
  obtain ⟨i1, l1, _⟩ := step (by decide) (by decide) (mask := 0xffffffff) (width := 32) (h := 32)
    rfl rfl start
  rw [shift, UInt64.zero_add] at i1 l1
  generalize Core.Focus.empty x 0xffffffff 32 = a at *
  obtain ⟨i2, l2, _⟩ := step (h := 16) (by omega) l1 (mask := 0xffff) (width := 16) rfl rfl i1
  generalize a + Core.Focus.empty (x >>> a) 0xffff 16 = b at *
  obtain ⟨i3, l3, _⟩ := step (h := 8) (by omega) l2 (mask := 0xff) (width := 8) rfl rfl i2
  generalize b + Core.Focus.empty (x >>> b) 0xff 8 = c at *
  obtain ⟨i4, l4, _⟩ := step (h := 4) (by omega) l3 (mask := 0xf) (width := 4) rfl rfl i3
  generalize c + Core.Focus.empty (x >>> c) 0xf 4 = d at *
  obtain ⟨i5, l5, _⟩ := step (h := 2) (by omega) l4 (mask := 3) (width := 2) rfl rfl i4
  generalize d + Core.Focus.empty (x >>> d) 3 2 = e at *
  obtain ⟨⟨i6, i7⟩, l6, _⟩ := step (h := 1) (by omega) l5 (mask := 1) (width := 1) rfl rfl i5
  generalize e + Core.Focus.empty (x >>> e) 1 1 = f at *
  have hf : f.toNat < 64 := by omega
  have xor : ∀ j, x.toNat.testBit j = (has before j ^^ has now j) := fun j => by
    rw [← hx, UInt64.toNat_xor, Nat.testBit_xor]; rfl
  have bit : ((now >>> f) &&& 1).toNat = (has now f.toNat).toNat := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hf, Nat.shiftRight_eq_div_pow,
      show (1 : UInt64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, has,
      Nat.toNat_testBit, Nat.pow_one]
  refine ⟨f.toNat, hf, ?_, ?_, fun j hj => ?_⟩
  · have : (has now f.toNat).toNat ≤ 1 := Bool.toNat_le _
    rw [UInt64.toNat_add, UInt64.toNat_mul, bit]
    show (_ + _ * 64 % _) % _ = _
    omega
  · have h1 : x.toNat.testBit f.toNat = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; omega
    rw [xor] at h1
    intro h2; rw [h2, Bool.xor_self] at h1; cases h1
  · have h1 : x.toNat.testBit j = false := by
      have := Nat.testBit_mod_two_pow x.toNat f.toNat j
      rw [i6, Nat.zero_testBit] at this
      simpa [hj] using this.symm
    rw [xor] at h1
    simpa using h1

/-! ## The loop -/

/-- The words keep what is held: a bit for each of the codes. -/
def Keeps (words : List UInt64) (h : Held) : Prop :=
  words.length = 5 ∧ ∀ code < codes, has (words.getD (code / 64) 0) (code % 64) = h code

/-- What the face says about the word that begins at code `base`, for at most `rounds` rounds. -/
noncomputable def sayWord (base : Nat) (now : UInt64) : (rounds : Nat) → UInt64 → List Event
  | 0, _ => []
  | rounds + 1, before =>
    let found := Core.Focus.differs before now
    if found = 128 then []
    else
      let i := found.toNat % 64
      .key (base + i) (found.toNat / 64 = 1) ::
        sayWord base now rounds (Core.Focus.mark (.ofNat i) (found >>> 6) before)

/-- It says each key of the word that is believed other than it is, once and in order. -/
theorem sayWord_correct (base : Nat) (now : UInt64) (rounds : Nat) :
    ∀ (before : UInt64) (first : Nat), 64 ≤ first + rounds → first ≤ 64 →
      (∀ j < first, has before j = has now j) →
      sayWord base now (rounds + 1) before =
        ((List.range' first (64 - first)).filter fun j => has before j != has now j).map
          fun j => .key (base + j) (has now j) := by
  induction rounds with
  | zero =>
    intro before first h1 h2 h3
    have hf : first = 64 := by omega
    subst hf
    rcases differs_correct before now with ⟨h, _⟩ | ⟨i, hi, _, hne, _⟩
    · simp [sayWord, h]
    · exact absurd (h3 i hi) hne
  | succ rounds ih =>
    intro before first h1 h2 h3
    rcases differs_correct before now with ⟨h, he⟩ | ⟨i, hi, hd, hne, hlt⟩
    · subst he; simp [sayWord, h]
    · have hfi : first ≤ i := Nat.le_of_not_lt fun h => hne (h3 i h)
      have hb : (has now i).toNat ≤ 1 := Bool.toNat_le _
      have h128 : Core.Focus.differs before now ≠ 128 := fun h => by
        rw [h] at hd; have : (128 : UInt64).toNat = 128 := rfl; omega
      have e1 : (Core.Focus.differs before now).toNat % 64 = i := by omega
      have e2 : (Core.Focus.differs before now).toNat / 64 = (has now i).toNat := by omega
      have e3 : decide ((Core.Focus.differs before now).toNat / 64 = 1) = has now i := by
        rw [e2]; cases has now i <;> rfl
      have e4 : (Core.Focus.differs before now >>> 6 != 0) = has now i := by
        have : (Core.Focus.differs before now >>> 6).toNat = (has now i).toNat := by
          rw [← e2, UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ 6
        rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, ← UInt64.toNat_inj, this]
        cases has now i <;> simp
      have marked : ∀ j < 64, has (Core.Focus.mark (.ofNat i)
          (Core.Focus.differs before now >>> 6) before) j =
            if j = i then has now i else has before j := by
        intro j hj
        rw [mark_has _ _ _ _ hj, e4, UInt64.toNat_ofNat', show i % 2 ^ 64 % 64 = i by omega]
      rw [sayWord]
      simp only [h128, ite_false, e1, e3]
      rw [ih _ (i + 1) (by omega) (by omega) fun j hj => by
        rw [marked j (by omega)]
        split
        · rename_i h; rw [h]
        · exact hlt j (by omega)]
      have cut : List.range' first (64 - first) =
          List.range' first (i - first) ++ i :: List.range' (i + 1) (64 - (i + 1)) := by
        rw [← List.range'_succ, show 64 - (i + 1) + 1 = 64 - i by omega,
          show 64 - first = (i - first) + (64 - i) by omega, ← List.range'_append_1,
          Nat.add_sub_cancel' hfi]
      have none' : (List.range' first (i - first)).filter (fun j => has before j != has now j) = [] := by
        rw [List.filter_eq_nil_iff]
        intro j hj
        have := List.mem_range'_1.mp hj
        simp [hlt j (by omega)]
      rw [cut, List.filter_append, none', List.nil_append,
        List.filter_cons_of_pos (by simpa using hne), List.map_cons]
      congr 2
      refine List.filter_congr fun j hj => ?_
      have := List.mem_range'_1.mp hj
      rw [marked j (by omega), ite_eq_right (by omega)]

/-- What the face says to have a listener believe `now`: the words in turn, and a report if there
was anything. -/
noncomputable def say (before now : List UInt64) : List Event :=
  let keys := (List.range 5).flatMap fun i =>
    sayWord (64 * i) (now.getD i 0) 65 (before.getD i 0)
  if keys = [] then [] else keys ++ [.report]

/-- **Refinement**, for the loop: it says what `settle` does. -/
theorem say_correct {before now : List UInt64} {b n : Held} (hb : Keeps before b)
    (hn : Keeps now n) : say before now = settle b n := by
  have word : ∀ i < 5, sayWord (64 * i) (now.getD i 0) 65 (before.getD i 0) =
      ((List.range' (64 * i) 64).filter fun c => b c != n c).map fun c => .key c (n c) := by
    intro i hi
    rw [sayWord_correct _ _ 64 _ 0 (by omega) (by omega) fun _ h => absurd h (Nat.not_lt_zero _)]
    have shift : List.range' (64 * i) 64 = (List.range' 0 64).map (64 * i + ·) := by
      rw [List.map_add_range', Nat.add_zero]
    have at' : ∀ (words : List UInt64) (h : Held), Keeps words h → ∀ j < 64,
        has (words.getD i 0) j = h (64 * i + j) := by
      intro words h hk j hj
      have := hk.2 (64 * i + j) (by unfold codes; omega)
      rwa [show (64 * i + j) / 64 = i by omega, show (64 * i + j) % 64 = j by omega] at this
    rw [shift, List.filter_map, List.map_map]
    have : (List.range' 0 (64 - 0)).filter (fun j => has (before.getD i 0) j != has (now.getD i 0) j) =
        (List.range' 0 64).filter ((fun c => b c != n c) ∘ (64 * i + ·)) := by
      refine List.filter_congr fun j hj => ?_
      have := (List.mem_range'_1.mp hj).2
      simp only [Function.comp, at' _ _ hb j (by omega), at' _ _ hn j (by omega)]
    rw [this]
    refine List.map_congr_left fun j hj => ?_
    have := (List.mem_range'_1.mp (List.mem_filter.mp hj).1).2
    simp only [Function.comp, at' _ _ hn j (by omega)]
  have keys : (List.range 5).flatMap (fun i => sayWord (64 * i) (now.getD i 0) 65 (before.getD i 0)) =
      ((List.range codes).filter fun c => b c != n c).map fun c => .key c (n c) := by
    have all : List.range codes = List.range' (64 * 0) 64 ++ (List.range' (64 * 1) 64 ++
        (List.range' (64 * 2) 64 ++ (List.range' (64 * 3) 64 ++ List.range' (64 * 4) 64))) := by
      decide +kernel
    rw [all]
    simp only [List.filter_append, List.map_append]
    simp only [List.range, List.range.loop, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [word 0 (by decide), word 1 (by decide), word 2 (by decide), word 3 (by decide),
      word 4 (by decide)]
  unfold say settle
  simp only [keys]
  cases (List.range codes).filter fun c => b c != n c <;> simp

/-- A key's words keep it after it goes down or up. -/
theorem Keeps.mark {words : List UInt64} {h : Held} (k : Keeps words h) {code : UInt64}
    (hc : code.toNat < codes) (down : UInt64) :
    Keeps (words.set (code.toNat / 64) (Core.Focus.mark code down
      (words.getD (code.toNat / 64) 0))) (h.with code.toNat (down != 0)) := by
  refine ⟨by rw [List.length_set]; exact k.1, fun c hc' => ?_⟩
  have h5 : code.toNat / 64 < words.length := by rw [k.1]; unfold codes at hc; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, Held.with]
  by_cases hw : code.toNat / 64 = c / 64
  · rw [ite_eq_left hw, ite_eq_left h5, Option.getD_some, mark_has _ _ _ _ (Nat.mod_lt _ (by decide))]
    by_cases he : c = code.toNat
    · rw [ite_eq_left (by rw [he]), ite_eq_left he]
    · rw [ite_eq_right (by omega), ite_eq_right he, hw, ← List.getD_eq_getElem?_getD]
      exact k.2 c hc'
  · rw [ite_eq_right hw, ite_eq_right (by intro e; exact hw (by rw [e])), ← List.getD_eq_getElem?_getD]
    exact k.2 c hc'

end Odo.Refinement.Focus
