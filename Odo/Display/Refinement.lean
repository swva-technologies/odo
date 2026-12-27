-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Display.Impl
import Odo.Display.Spec

/-!
# The display device: the core meets its specification

`command_correct` is about what a command is.  `copy` is the loop that
`rust/odo-core-display` runs over the pieces of a picture's memory, and `copy_correct` says
that it copies the bytes that the specification names, in as many rounds as the part has lines
and the picture has pieces.
-/

namespace Odo.Refinement.Display

open Odo.Spec.Display
open Odo.Spec.VirtioGpu (Command Queue Rectangle Format Refusal headerWords parse word)

/-! ## Words -/

/-- The core's lower half. -/
theorem low_toNat (w : UInt64) : (Core.Display.low w).toNat = w.toNat % 2 ^ 32 := by
  unfold Core.Display.low
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 32

/-- And its upper one. -/
theorem high_toNat (w : UInt64) : (Core.Display.high w).toNat = w.toNat / 2 ^ 32 := by
  unfold Core.Display.high
  rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ _

/-- The core's smaller word. -/
theorem least_toNat (a b : UInt64) : (Core.Display.least a b).toNat = min a.toNat b.toNat := by
  unfold Core.Display.least
  split <;> rename_i h <;> rw [UInt64.lt_iff_toNat_lt] at h <;> omega

/-- The word holds these two numbers. -/
def Holds (w : UInt64) (lower upper : Nat) : Prop := lower < 2 ^ 32 ∧ w.toNat = lower + 2 ^ 32 * upper

/-- The halves of a word that holds two numbers. -/
theorem Holds.halves {w : UInt64} {x y : Nat} (h : Holds w x y) :
    (Core.Display.low w).toNat = x ∧ (Core.Display.high w).toNat = y := by
  rw [low_toNat, high_toNat]; unfold Holds at h; omega

/-! ## What a command is -/

/-- What the face takes from the core's answer: a command, or the number of the answer that
refuses it.  The other words are those after the header. -/
noncomputable def meaning (answer a b c d : UInt64) : Except Nat Command :=
  let low w := (Core.Display.low w).toNat
  let high w := (Core.Display.high w).toNat
  let part : Rectangle := ⟨low a, high a, low b, high b⟩
  match answer.toNat with
  | 0x100 => .ok .screenSize
  | 0x101 => .ok (.create (low a) (if high a = 1 then .transparent else .opaque) (low b) (high b))
  | 0x102 => .ok (.forget (low a))
  | 0x103 => .ok (.show part (high c))
  | 0x203 => .ok .blank
  | 0x104 => .ok (.refresh part (low c))
  | 0x105 => .ok (.copy part c.toNat (low d))
  | 0x106 => .ok (.attach (low a) (high a))
  | 0x107 => .ok (.detach (low a))
  | 0x300 => .ok (.pointer (high a) (low b) (low c) (high c) (low d))
  | 0x301 => .ok (.movePointer (high a) (low b))
  | why => .error why

/-- A queue's number. -/
noncomputable def queueWord : Queue → UInt64
  | .control => 0
  | .cursor => 1

/-- **Refinement**, for a command: the core says what it is, and refuses it with the number of
the answer that it is due. -/
theorem command_correct (queue : Queue) (bytes : List UInt8) (hl : bytes.length < 2 ^ 64)
    {kind a b c d : UInt64} (hk : Holds kind (word bytes 0) (word bytes 1))
    (ha : Holds a (word bytes 6) (word bytes 7)) (hb : Holds b (word bytes 8) (word bytes 9))
    (hc : Holds c (word bytes 10) (word bytes 11)) (hd : Holds d (word bytes 12) (word bytes 13)) :
    meaning (Core.Display.command (queueWord queue) (.ofNat bytes.length) kind a b c d) a b c d =
      (parse queue bytes).mapError (·.code) := by
  obtain ⟨hk0, hk1⟩ := hk.halves
  obtain ⟨ha0, ha1⟩ := ha.halves
  obtain ⟨hb0, hb1⟩ := hb.halves
  obtain ⟨hc0, hc1⟩ := hc.halves
  obtain ⟨hd0, hd1⟩ := hd.halves
  have hc2 := hc.2
  have length : (UInt64.ofNat bytes.length).toNat = bytes.length := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hl
  have eq : ∀ x y : UInt64, (x = y) = (x.toNat = y.toNat) := fun x y => by
    rw [← UInt64.toNat_inj]
  unfold parse
  simp only [headerWords, Nat.reduceAdd, Nat.reduceMul]
  have big : ∀ (code : UInt64), 0x1200 ≤ code.toNat →
      meaning code a b c d = .error code.toNat := by
    intro code h
    unfold meaning
    split <;> first | omega | rfl
  unfold Core.Display.command
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le, length, hk1, UInt64.reduceToNat]
  by_cases h1 : bytes.length < 24
  · simp only [h1, true_or, ite_true, big 0x1200 (by decide)]; rfl
  by_cases h2 : 2 ≤ word bytes 1
  · simp only [h1, h2, or_true, ite_true, ite_false, big 0x1200 (by decide)]; rfl
  simp only [h1, h2, or_self, ite_false]
  unfold meaning at big ⊢
  simp only [ha0, ha1, hb0, hb1, hc0, hc1, hd0, hc2] at big ⊢
  unfold Core.Display.named Core.Display.sized
  simp only [bne_iff_ne, beq_iff_eq, ne_eq, eq, hk0, ha0, ha1, hb0, hb1, hc0, hc1, hd0,
    UInt64.reduceToNat, Bool.or_eq_true]
  generalize word bytes 0 = w0 at *
  simp only [apply_ite UInt64.toNat, hk0, UInt64.reduceToNat]
  clear big hk hk0
  cases queue
  · simp only [queueWord, UInt64.reduceToNat, not_true_eq_false, ite_false, Command.check]
    by_cases c0 : w0 = 0x100
    · subst c0; rfl
    by_cases c1 : w0 = 0x101
    · subst c1
      by_cases l : bytes.length < 40
      · simp only [l, ite_true]; rfl
      by_cases f1 : word bytes 7 = 1
      · by_cases p : word bytes 6 = 0 <;> by_cases z : word bytes 8 = 0 ∨ word bytes 9 = 0 <;>
          simp only [l, f1, p, z, ite_true, ite_false] <;> rfl
      by_cases f2 : word bytes 7 = 2
      · by_cases p : word bytes 6 = 0 <;> by_cases z : word bytes 8 = 0 ∨ word bytes 9 = 0 <;>
          simp only [l, f2, p, z, ite_true, ite_false] <;> rfl
      have f : Format.ofCode? (word bytes 7) = none := by
        unfold Format.ofCode?; split <;> simp_all
      simp only [l, f1, f2, f, not_false_eq_true, and_self, ite_true, ite_false]; rfl
    by_cases c3 : w0 = 0x103
    · subst c3
      by_cases l : bytes.length < 48 <;> by_cases s : word bytes 10 = 0 <;>
        by_cases p : word bytes 11 = 0 <;> by_cases z : word bytes 8 = 0 ∨ word bytes 9 = 0 <;>
        simp only [l, s, p, z, ite_true, ite_false] <;> rfl
    by_cases c4 : w0 = 0x104
    · subst c4
      by_cases l : bytes.length < 48 <;> by_cases p : word bytes 10 = 0 <;>
        by_cases z : word bytes 8 = 0 ∨ word bytes 9 = 0 <;>
        simp only [l, p, z, ite_true, ite_false] <;> rfl
    by_cases c5 : w0 = 0x105
    · subst c5
      by_cases l : bytes.length < 56 <;> by_cases p : word bytes 12 = 0 <;>
        by_cases z : word bytes 8 = 0 ∨ word bytes 9 = 0 <;>
        simp only [l, p, z, ite_true, ite_false] <;> rfl
    by_cases c6 : w0 = 0x106
    · subst c6
      by_cases l : bytes.length < 32 <;> by_cases p : word bytes 6 = 0 <;>
        by_cases z : word bytes 7 = 0 <;> simp only [l, p, z, ite_true, ite_false] <;> rfl
    by_cases c2 : w0 = 0x102 ∨ w0 = 0x107
    · by_cases l : bytes.length < 32 <;> by_cases p : word bytes 6 = 0 <;>
        rcases c2 with c2 | c2 <;> subst c2 <;> simp only [l, p, ite_true, ite_false] <;> rfl
    simp only [c0, c1, c2, c3, c4, c5, c6, ite_false]; split <;> simp_all <;> rfl
  · by_cases c0 : w0 = 0x300 ∨ w0 = 0x301
    · by_cases l : bytes.length < 56 <;> by_cases s : word bytes 6 = 0 <;>
        rcases c0 with c0 | c0 <;> subst c0 <;> simp only [l, s, ite_true, ite_false] <;> rfl
    · have c : ¬ w0 = 0x300 ∧ ¬ w0 = 0x301 := by omega
      simp only [queueWord, UInt64.reduceToNat, c, not_false_eq_true, and_self, true_or, ite_true,
        Nat.one_ne_zero]
      split <;> simp_all <;> rfl

/-- Whether the driver waits to see the command's fence again. -/
theorem fenced_iff (bytes : List UInt8) (hl : bytes.length < 2 ^ 64) {kind : UInt64}
    (hk : Holds kind (word bytes 0) (word bytes 1)) :
    Core.Display.fenced (.ofNat bytes.length) kind = 1 ↔
      4 * headerWords ≤ bytes.length ∧ (word bytes 1).testBit 0 := by
  have length : (UInt64.ofNat bytes.length).toNat = bytes.length := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hl
  have h24 : (UInt64.ofNat bytes.length < 24) = (bytes.length < 24) := by
    rw [UInt64.lt_iff_toNat_lt, length]; rfl
  unfold Core.Display.fenced
  simp only [h24, headerWords, Nat.testBit_zero, decide_eq_true_eq]
  split
  · simp only [← UInt64.toNat_inj, UInt64.reduceToNat]; omega
  · rw [← UInt64.toNat_inj, UInt64.toNat_and, hk.halves.2]
    show _ &&& 1 = 1 ↔ _
    rw [Nat.and_one_is_mod]; omega

/-! ## A picture and a part of it -/

/-- The face's two words for a part, and its picture's size. -/
structure Words (p : Picture) (part : Rectangle) (size corner extent : UInt64) : Prop where
  /-- The picture's size. -/
  size : Holds size p.width p.height
  /-- The part's first pixel. -/
  corner : Holds corner part.x part.y
  /-- Its size. -/
  extent : Holds extent part.width part.height

/-- The core's test of a picture's size. -/
theorem fits_iff {room size : UInt64} {p : Picture} (h : Holds size p.width p.height)
    (hw : 0 < p.width) : Core.Display.fits room size = 1 ↔ p.size ≤ room.toNat := by
  have e : (room >>> 2).toNat = room.toNat / 4 := by
    rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ 2
  have : p.height ≤ room.toNat / 4 / p.width ↔ p.size ≤ room.toNat := by
    rw [Nat.le_div_iff_mul_le hw, Nat.le_div_iff_mul_le (by decide), Picture.size, Picture.line,
      pixel, Nat.mul_comm p.height, Nat.mul_right_comm]
  unfold Core.Display.fits
  rw [← this]
  simp only [UInt64.le_iff_toNat_le, UInt64.toNat_div, e, h.halves.1, h.halves.2]
  split <;> simp_all

/-- The core's test of a part. -/
theorem has_iff {p : Picture} {part : Rectangle} {size corner extent : UInt64}
    (h : Words p part size corner extent) :
    Core.Display.has size corner extent = 1 ↔ p.Has part := by
  obtain ⟨⟨s0, s1⟩, ⟨c0, c1⟩, ⟨e0, e1⟩⟩ := And.intro h.size.halves (And.intro h.corner.halves h.extent.halves)
  have := h.corner.1; have := h.extent.1
  have := h.corner.2; have := h.extent.2
  have := corner.toNat_lt; have := extent.toNat_lt
  unfold Core.Display.has Picture.Has
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_add,
    s0, s1, c0, c1, e0, e1]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  split <;> simp_all

/-- What the core's three numbers for a copy are. -/
structure Plan (p : Picture) (part : Rectangle) (offset : Nat) (target stretch last : UInt64) :
    Prop where
  /-- Where the part begins in the slot. -/
  target : target.toNat = part.y * p.line + part.x * pixel
  /-- How many bytes follow one another: a line, or everything. -/
  stretch : stretch.toNat = part.width * pixel ∨
    (part.width = p.width ∧ stretch.toNat = part.height * p.line)
  /-- Where the part ends in the guest's memory, or 0 if that has not so many bytes. -/
  last : last.toNat = if p.sourceEnd part offset ≤ p.pieces.sum then p.sourceEnd part offset else 0

/-- They are right for a part of a picture that is in its slot. -/
theorem plan {p : Picture} {part : Rectangle} {size corner extent : UInt64}
    (h : Words p part size corner extent) (hp : p.size < 2 ^ 64) (hh : p.Has part)
    (hy : 0 < part.height) (offset total : UInt64) (ht : total.toNat = p.pieces.sum) :
    Plan p part offset.toNat (Core.Display.target size corner) (Core.Display.stretch size extent)
      (Core.Display.last size extent offset total) := by
  obtain ⟨⟨s0, s1⟩, ⟨c0, c1⟩, ⟨e0, e1⟩⟩ := And.intro h.size.halves (And.intro h.corner.halves h.extent.halves)
  obtain ⟨hx, hv⟩ := hh
  have rows : ∀ n, n + 1 ≤ p.height → n * p.width + p.width ≤ p.height * p.width := fun n hn => by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hn
  have area : p.size = p.height * p.width * 4 := by
    rw [Picture.size, Picture.line, pixel, Nat.mul_comm (p.width * 4), Nat.mul_assoc]
  have wide : ∀ n, n * p.line = n * p.width * 4 := fun n => by
    rw [Picture.line, pixel, Nat.mul_assoc]
  have ry := rows part.y (by omega)
  have rh := rows (part.height - 1) (by omega)
  have rt : part.height * p.width ≤ p.height * p.width := Nat.mul_le_mul_right _ (by omega)
  refine ⟨?_, ?_, ?_⟩
  · unfold Core.Display.target
    simp only [UInt64.toNat_mul, UInt64.toNat_add, s0, c0, c1, UInt64.reduceToNat, wide, pixel]
    generalize part.y * p.width = a at *
    omega
  · unfold Core.Display.stretch
    simp only [beq_iff_eq, ← UInt64.toNat_inj, s0, e0]
    split
    · refine .inr ⟨by assumption, ?_⟩
      simp only [UInt64.toNat_mul, s0, e1, UInt64.reduceToNat, wide]
      generalize part.height * p.width = a at *
      omega
    · refine .inl ?_
      simp only [UInt64.toNat_mul, e0, UInt64.reduceToNat, pixel]
      have := h.extent.1; omega
  · have one : (Core.Display.high extent - 1).toNat = part.height - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [e1]; exact hy)), e1]; rfl
    unfold Core.Display.last Picture.sourceEnd
    simp only [wide, pixel, ← ht]
    have bytes : (((Core.Display.high extent - 1) * Core.Display.low size +
        Core.Display.low extent) * 4).toNat =
        (part.height - 1) * p.width * 4 + part.width * 4 := by
      simp only [UInt64.toNat_mul, UInt64.toNat_add, one, s0, e0, UInt64.reduceToNat]
      generalize (part.height - 1) * p.width = a at *
      omega
    generalize ((Core.Display.high extent - 1) * Core.Display.low size +
      Core.Display.low extent) * 4 = need at *
    generalize (part.height - 1) * p.width * 4 = a at *
    have := total.toNat_lt
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le]
    by_cases ho : offset.toNat ≤ total.toNat
    · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr ho), bytes]
      split <;> split <;> first | (rw [UInt64.toNat_add]; omega) | omega | rfl
    · simp only [ho, false_and, ite_false]
      split
      · omega
      · rfl

/-! ## A copy -/

/-- Bytes that are copied at once. -/
structure Run where
  /-- The piece they come from. -/
  piece : Nat
  /-- Where they begin in it. -/
  «from» : UInt64
  /-- Where they go in the slot. -/
  to : UInt64
  /-- How many they are. -/
  length : UInt64

/-- A run's bytes, each by itself. -/
noncomputable def Run.moves (r : Run) : List Move :=
  (List.range r.length.toNat).map fun k => ⟨r.piece, r.from.toNat + k, r.to.toNat + k⟩

/-- The face's loop, for at most `rounds` rounds.  It is at the place `at` of the guest's memory
for the picture, in a stretch that ends at `stretchEnd`, and the next piece is number `i` and
begins at the place `start`.  Each round ends a piece or a stretch. -/
noncomputable def loop (line stretch offset target last : UInt64) :
    (rounds : Nat) → List UInt64 → (i : Nat) → (start at' stretchEnd : UInt64) → List Run
  | 0, _, _, _, _, _ => []
  | _, [], _, _, _, _ => []
  | rounds + 1, length :: rest, i, start, at', stretchEnd =>
    let stop := start + length
    let count := Core.Display.run at' stretchEnd stop
    if count = 0 then loop line stretch offset target last rounds rest (i + 1) stop at' stretchEnd
    else ⟨i, at' - start, at' - offset + target, count⟩ ::
      if at' + count < stretchEnd then
        loop line stretch offset target last rounds rest (i + 1) stop (at' + count) stretchEnd
      else if last ≤ stretchEnd then []
      else loop line stretch offset target last rounds (length :: rest) i start
        (stretchEnd + (line - stretch)) (stretchEnd + line)

/-- The places of the bytes of `more` stretches after one that ends at `stretchEnd`. -/
noncomputable def places (line stretch stretchEnd more : Nat) : List Nat :=
  (List.range more).flatMap fun r => List.range' (stretchEnd + (line - stretch) + r * line) stretch

private theorem filterMap_congr {α β : Type} {f g : α → Option β} {l : List α}
    (h : ∀ a ∈ l, f a = g a) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons, List.filterMap_cons, h a (.head _), ih fun b hb => h b (.tail _ hb)]

private theorem flatMap_congr {α β : Type} {f g : α → List β} {l : List α}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a (.head _), ih fun b hb => h b (.tail _ hb)]

/-- The moves of the bytes at some places, when the next piece is number `i` and begins at
`start`. -/
noncomputable def brought (pieces : List Nat) (i start offset target : Nat) (at' : List Nat) :
    List Move :=
  at'.filterMap fun q => (find pieces (q - start)).map fun f => ⟨i + f.1, f.2, q - offset + target⟩

/-- Places past the first piece are in the others. -/
theorem brought_skip {length : Nat} {rest : List Nat} {i start offset target : Nat}
    {at' : List Nat} (h : ∀ q ∈ at', start + length ≤ q) :
    brought (length :: rest) i start offset target at' =
      brought rest (i + 1) (start + length) offset target at' := by
  unfold brought
  refine filterMap_congr fun q hq => ?_
  have := h q hq
  rw [find, ite_eq_right (by omega), Nat.sub_sub, Option.map_map]
  congr 1
  funext f
  simp only [Function.comp, Move.mk.injEq, and_true]
  omega

/-- Places in the first piece are one run. -/
theorem brought_run {length : Nat} {rest : List Nat} {i start offset target first count : Nat}
    (h1 : start ≤ first) (h2 : first + count ≤ start + length) (h3 : offset ≤ first) :
    brought (length :: rest) i start offset target (List.range' first count) =
      (List.range count).map fun k => ⟨i, first - start + k, first - offset + target + k⟩ := by
  unfold brought
  rw [List.range'_eq_map_range, List.filterMap_map, ← List.filterMap_eq_map]
  refine filterMap_congr fun k hk => ?_
  have := List.mem_range.mp hk
  simp only [Function.comp, find]
  rw [ite_eq_left (by omega)]
  simp only [Option.map_some, Nat.add_zero, Option.some.injEq, Move.mk.injEq, true_and]
  omega

/-- What the loop copies, from any place in a stretch on. -/
theorem loop_correct {line stretch offset target last : UInt64} (hs : 0 < stretch.toNat)
    (rounds : Nat) :
    ∀ (pieces : List UInt64) (i more : Nat) (start at' stretchEnd : UInt64),
      (more = 0 ∨ stretch.toNat ≤ line.toNat) →
      pieces.length + more < rounds →
      start.toNat + (pieces.map UInt64.toNat).sum < 2 ^ 64 →
      last.toNat ≤ start.toNat + (pieces.map UInt64.toNat).sum →
      start.toNat ≤ at'.toNat → at'.toNat < stretchEnd.toNat → offset.toNat ≤ at'.toNat →
      stretchEnd.toNat + more * line.toNat = last.toNat →
      last.toNat - offset.toNat + target.toNat < 2 ^ 64 →
      (loop line stretch offset target last rounds pieces i start at' stretchEnd).flatMap Run.moves =
        brought (pieces.map UInt64.toNat) i start.toNat offset.toNat target.toNat
          (List.range' at'.toNat (stretchEnd.toNat - at'.toNat) ++
            places line.toNat stretch.toNat stretchEnd.toNat more) := by
  induction rounds with
  | zero => intro _ _ _ _ _ _ _ h; omega
  | succ rounds ih =>
    intro pieces i more start at' stretchEnd hl hr ht hlast h1 h2 h3 h4 h5
    have later : ∀ q ∈ places line.toNat stretch.toNat stretchEnd.toNat more,
        stretchEnd.toNat ≤ q := by
      intro q hq
      obtain ⟨r, _, hq⟩ := List.mem_flatMap.mp hq
      have := (List.mem_range'_1.mp hq).1
      omega
    cases pieces with
    | nil => simp only [List.map_nil, List.sum_nil] at hlast; omega
    | cons length rest =>
      simp only [List.map_cons, List.sum_cons, List.length_cons] at ht hlast hr ⊢
      have hstop : (start + length).toNat = start.toNat + length.toNat := by
        rw [UInt64.toNat_add]; omega
      simp only [loop]
      by_cases hc : start.toNat + length.toNat ≤ at'.toNat
      · have c0 : Core.Display.run at' stretchEnd (start + length) = 0 := by
          unfold Core.Display.run
          rw [ite_eq_left (UInt64.le_iff_toNat_le.mpr (by omega))]
        rw [c0, ite_eq_left rfl, ih rest (i + 1) more (start + length) at' stretchEnd hl (by omega)
          (by omega) (by omega) (by omega) h2 h3 h4 h5, hstop, brought_skip]
        intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · have := (List.mem_range'_1.mp hq).1; omega
        · have := later q hq; omega
      · have c1 : (Core.Display.run at' stretchEnd (start + length)).toNat =
            min stretchEnd.toNat (start.toNat + length.toNat) - at'.toNat := by
          unfold Core.Display.run
          rw [ite_eq_right (fun h => hc (by rw [← hstop]; exact UInt64.le_iff_toNat_le.mp h)),
            UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
              rw [least_toNat, hstop]; omega)), least_toNat, hstop]
        generalize Core.Display.run at' stretchEnd (start + length) = count at *
        have c2 : count ≠ 0 := fun h => by
          rw [h] at c1; have : (0 : UInt64).toNat = 0 := rfl; omega
        have hnext : (at' + count).toNat = at'.toNat + count.toNat := by
          rw [UInt64.toNat_add]; have := stretchEnd.toNat_lt; omega
        have hrun : Run.moves ⟨i, at' - start, at' - offset + target, count⟩ =
            brought (length.toNat :: rest.map UInt64.toNat) i start.toNat offset.toNat
              target.toNat (List.range' at'.toNat count.toNat) := by
          rw [brought_run h1 (by omega) h3]
          have e1 : (at' - start).toNat = at'.toNat - start.toNat :=
            UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)
          have e2 : (at' - offset + target).toNat = at'.toNat - offset.toNat + target.toNat := by
            rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h3)]
            omega
          simp only [Run.moves, e1, e2]
        have split : ∀ a b : List Nat, brought (length.toNat :: rest.map UInt64.toNat) i
            start.toNat offset.toNat target.toNat (a ++ b) =
              brought (length.toNat :: rest.map UInt64.toNat) i start.toNat offset.toNat
                target.toNat a ++
              brought (length.toNat :: rest.map UInt64.toNat) i start.toNat offset.toNat
                target.toNat b := fun a b => List.filterMap_append
        have cut : List.range' at'.toNat (stretchEnd.toNat - at'.toNat) =
            List.range' at'.toNat count.toNat ++
              List.range' (at'.toNat + count.toNat) (stretchEnd.toNat - (at'.toNat + count.toNat)) := by
          rw [List.range'_append_1]; congr 1; omega
        rw [ite_eq_right c2, List.flatMap_cons, hrun, cut, List.append_assoc, split]
        congr 1
        by_cases hd : at'.toNat + count.toNat < stretchEnd.toNat
        · rw [ite_eq_left (UInt64.lt_iff_toNat_lt.mpr (by rw [hnext]; exact hd)),
            ih rest (i + 1) more (start + length) (at' + count) stretchEnd hl (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) h4 h5, hstop, hnext, brought_skip]
          intro q hq
          rcases List.mem_append.mp hq with hq | hq
          · have := (List.mem_range'_1.mp hq).1; omega
          · have := later q hq; omega
        · rw [ite_eq_right (fun h => hd (by rw [← hnext]; exact UInt64.lt_iff_toNat_lt.mp h)),
            show stretchEnd.toNat - (at'.toNat + count.toNat) = 0 by omega]
          simp only [List.range'_zero, List.nil_append]
          cases more with
          | zero =>
            rw [ite_eq_left (UInt64.le_iff_toNat_le.mpr (by omega))]
            simp [places, brought]
          | succ more =>
            rw [Nat.succ_mul] at h4
            have hl : stretch.toNat ≤ line.toNat := by omega
            have hgap : (line - stretch).toNat = line.toNat - stretch.toNat :=
              UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hl)
            have hfirst : (stretchEnd + (line - stretch)).toNat =
                stretchEnd.toNat + (line.toNat - stretch.toNat) := by
              rw [UInt64.toNat_add, hgap]; have := last.toNat_lt; omega
            have hend : (stretchEnd + line).toNat = stretchEnd.toNat + line.toNat := by
              rw [UInt64.toNat_add]; have := last.toNat_lt; omega
            rw [ite_eq_right (fun h => by have := UInt64.le_iff_toNat_le.mp h; omega),
              ih (length :: rest) i more start (stretchEnd + (line - stretch)) (stretchEnd + line)
                (.inr hl) (by simp only [List.length_cons]; omega)
                (by simp only [List.map_cons, List.sum_cons]; omega)
                (by simp only [List.map_cons, List.sum_cons]; omega)
                (by omega) (by omega) (by omega) (by omega) h5, hfirst, hend]
            simp only [List.map_cons]
            congr 1
            simp only [places, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
              Nat.zero_mul, Nat.add_zero]
            congr 1
            · congr 1; omega
            · refine flatMap_congr fun r _ => ?_
              rw [Nat.succ_mul]; congr 1; omega

/-- It takes no more rounds than it is given, and copies something in each that it names. -/
theorem loop_length (line stretch offset target last : UInt64) (rounds : Nat) :
    ∀ (pieces : List UInt64) (i : Nat) (start at' stretchEnd : UInt64),
      (loop line stretch offset target last rounds pieces i start at' stretchEnd).length ≤ rounds := by
  induction rounds with
  | zero => intro pieces _ _ _ _; simp [loop]
  | succ rounds ih =>
    intro pieces i start at' stretchEnd
    cases pieces with
    | nil => simp [loop]
    | cons length rest =>
      simp only [loop]
      split
      · exact Nat.le_succ_of_le (ih _ _ _ _ _)
      · rw [List.length_cons]
        split
        · exact Nat.succ_le_succ (ih _ _ _ _ _)
        split
        · exact Nat.succ_le_succ (Nat.zero_le _)
        · exact Nat.succ_le_succ (ih _ _ _ _ _)

/-- Copies a part of a picture as the face does: it asks for the plan, and then runs the loop.
There is nothing if the guest's memory for the picture has not so many bytes. -/
noncomputable def copy (rounds : Nat) (size corner extent offset : UInt64) (pieces : List UInt64) :
    Option (List Run) :=
  let line := Core.Display.low size * 4
  let stretch := Core.Display.stretch size extent
  let last := Core.Display.last size extent offset pieces.sum
  if last = 0 then none
  else some (loop line stretch offset (Core.Display.target size corner) last rounds pieces 0 0
    offset (offset + stretch))

/-- The places of a part's bytes, line by line. -/
private theorem places_rows (line stretch first more : Nat) (h : stretch ≤ line) :
    List.range' first stretch ++ places line stretch (first + stretch) more =
      (List.range (more + 1)).flatMap fun r => List.range' (first + r * line) stretch := by
  simp only [places, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, Nat.zero_mul,
    Nat.add_zero]
  congr 1
  refine flatMap_congr fun r _ => ?_
  rw [Nat.succ_mul]; congr 1; omega

/-- Whole lines follow one another. -/
private theorem places_whole (line first : Nat) : ∀ rows : Nat,
    List.range' first (rows * line) =
      (List.range rows).flatMap fun r => List.range' (first + r * line) line
  | 0 => by simp
  | rows + 1 => by
    rw [List.range_succ, List.flatMap_append, ← places_whole line first rows, Nat.succ_mul,
      ← List.range'_append_1]
    simp

/-- The bytes of a part, by their places. -/
private theorem moves_eq (p : Picture) (part : Rectangle) (offset : Nat) :
    p.moves part offset = brought p.pieces 0 0 offset (part.y * p.line + part.x * pixel)
      ((List.range part.height).flatMap fun r =>
        List.range' (offset + r * p.line) (part.width * pixel)) := by
  unfold Picture.moves brought
  rw [List.filterMap_flatMap]
  refine flatMap_congr fun r _ => ?_
  rw [List.range'_eq_map_range, List.filterMap_map]
  refine filterMap_congr fun i _ => ?_
  simp only [Function.comp, Picture.move?, Nat.sub_zero, Nat.zero_add]
  congr 1
  funext f
  simp only [Move.mk.injEq, true_and, Nat.add_mul]
  omega

private theorem sum_toNat : ∀ (pieces : List UInt64),
    (pieces.map UInt64.toNat).sum < 2 ^ 64 → pieces.sum.toNat = (pieces.map UInt64.toNat).sum
  | [], _ => rfl
  | length :: rest, h => by
    simp only [List.map_cons, List.sum_cons] at h ⊢
    rw [UInt64.toNat_add, sum_toNat rest (by omega)]; omega

/-- **Refinement**, for a copy.  It is refused exactly if the guest's memory for the picture has
not all of the part's bytes, and otherwise copies them, each once and in order.  As many rounds
as the part has lines and the picture has pieces are enough. -/
theorem copy_correct {p : Picture} {part : Rectangle} {size corner extent offset : UInt64}
    {pieces : List UInt64} (h : Words p part size corner extent) (hs : p.size < 2 ^ 64)
    (hh : p.Has part) (hx : 0 < part.width) (hy : 0 < part.height)
    (hp : pieces.map UInt64.toNat = p.pieces) (ht : p.pieces.sum < 2 ^ 64) :
    (copy (part.height + pieces.length) size corner extent offset pieces).map
        (·.flatMap Run.moves) =
      if p.sourceEnd part offset.toNat ≤ p.pieces.sum then some (p.moves part offset.toNat)
      else none := by
  obtain ⟨target, stretch, last⟩ :=
    plan h hs hh hy offset pieces.sum (by rw [sum_toNat _ (by rw [hp]; exact ht), hp])
  have hline : (Core.Display.low size * 4).toNat = p.line := by
    have : p.line ≤ p.size := Nat.le_mul_of_pos_right _ (by have := hh.2; omega)
    rw [UInt64.toNat_mul, h.size.halves.1]
    show p.width * 4 % 2 ^ 64 = p.width * 4
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt this hs)
  unfold copy
  simp only
  generalize Core.Display.low size * 4 = line at *
  generalize Core.Display.stretch size extent = stretch' at *
  generalize Core.Display.target size corner = target' at *
  generalize Core.Display.last size extent offset pieces.sum = last' at *
  by_cases hf : p.sourceEnd part offset.toNat ≤ p.pieces.sum
  · rw [ite_eq_left hf] at last ⊢
    have wide : part.width * pixel ≤ p.line := Nat.mul_le_mul_right _ (by have := hh.1; omega)
    have pos : 0 < part.width * pixel := Nat.mul_pos hx (by decide)
    have some' : last' ≠ 0 := fun c => by
      rw [c] at last; unfold Picture.sourceEnd at last
      have : (0 : UInt64).toNat = 0 := rfl
      omega
    rw [ite_eq_right some', Option.map_some, moves_eq]
    -- What the loop needs, for either length of a stretch.
    have go : ∀ more, 0 < stretch'.toNat → more + 1 ≤ part.height →
        (more = 0 ∨ stretch'.toNat ≤ p.line) →
        offset.toNat + stretch'.toNat + more * p.line = last'.toNat →
        (loop line stretch' offset target' last' (part.height + pieces.length) pieces 0 0
          offset (offset + stretch')).flatMap Run.moves =
        brought p.pieces 0 0 offset.toNat (part.y * p.line + part.x * pixel)
          (List.range' offset.toNat stretch'.toNat ++
            places p.line stretch'.toNat (offset.toNat + stretch'.toNat) more) := by
      intro more h0 hm hl he
      have hsum := last'.toNat_lt
      have hoff : (offset + stretch').toNat = offset.toNat + stretch'.toNat := by
        rw [UInt64.toNat_add]; omega
      have inside : last'.toNat - offset.toNat + target'.toNat ≤ p.size := by
        have e : (part.height - 1) * p.line + part.y * p.line + p.line ≤ p.size := by
          rw [← Nat.add_mul, ← Nat.succ_mul, Picture.size, Nat.mul_comm p.line]
          exact Nat.mul_le_mul_right _ (by have := hh.2; omega)
        have x : part.width * pixel + part.x * pixel ≤ p.line := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by have := hh.1; omega)
        rw [last, target]; unfold Picture.sourceEnd; omega
      have zero : (0 : UInt64).toNat = 0 := rfl
      rw [loop_correct h0 (part.height + pieces.length) pieces 0 more 0 offset (offset + stretch')
        (by rw [hline]; exact hl) (by omega) (by rw [hp, zero]; omega) (by rw [hp, zero]; omega)
        (by rw [zero]; omega) (by omega) (Nat.le_refl _) (by rw [hoff, hline, he])
        (by omega), hp, zero, hoff, hline, target]
      congr 3; omega
    unfold Picture.sourceEnd at last
    rcases stretch with stretch | ⟨full, stretch⟩
    · rw [go (part.height - 1) (by omega) (by omega) (.inr (by omega)) (by omega), stretch,
        places_rows _ _ _ _ wide, Nat.sub_add_cancel hy]
    · have e : part.height * p.line = (part.height - 1) * p.line + p.line := by
        rw [← Nat.succ_mul]; congr 1; omega
      have e' : part.width * pixel = p.line := by rw [full, Picture.line]
      rw [go 0 (by omega) (by omega) (.inl rfl) (by omega), stretch]
      simp only [places, List.range_zero, List.flatMap_nil, List.append_nil]
      rw [places_whole, e']
  · rw [ite_eq_right hf] at last ⊢
    rw [ite_eq_left (UInt64.toNat_inj.mp last)]; rfl

end Odo.Refinement.Display
