-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import LeanGz.Theorems.Bits
import LeanGz.Theorems.Inflate
import Odo.Spec.KernelLoad

/-!
# A kernel's first bytes are enough to place it

`Odo.Spec.KernelLoad.peek` unpacks a file into a small room, where most files do not
fit.  `peek_agrees` says that this refuses no kernel: if the file unpacks into the room
it is given in the end, `peek` gives its first 64 bytes.

The reason is that decoding only adds bytes, and that it adds at most 65,535 at a time.
Until it is that close to the end of its room, it does not depend on the room.
-/

namespace Odo.Refinement.KernelPeek

open LeanGz
open Odo.Spec.KernelLoad

/-- `d` is what decoding gives in a room of `room` bytes, and `e` what it gives in
another, where it was accepted.  They are the same, or `d` stopped near the end of its
room and `e` begins with it. -/
def Near {α : Type} (room : Nat) (d e : Array UInt8 × Except LeanGz.Refusal α) : Prop :=
  d = e ∨ ((∃ why, d.2 = .error why) ∧ room < d.1.size + 65536 ∧ Extends d.1 e.1)

theorem lengthTable_small :
    ∀ e ∈ lengthTable, e.1 + 2 ^ e.2 ≤ 65536 := by decide

theorem takeNumber_lt {n k : Nat} {bits rest : Bits} (h : takeNumber n bits = .ok (k, rest)) :
    k < 2 ^ n := by
  rw [takeNumber_eq] at h
  split at h
  · cases h
  · cases h
    have := numberOf_lt (bits.take n)
    rwa [List.length_take, Nat.min_eq_left (by omega)] at this

theorem readLength_small {symbol n : Nat} {bits rest : Bits}
    (h : readLength symbol bits = .ok (n, rest)) : n < 65536 := by
  unfold readLength readEntry at h
  split at h
  · cases h
  next least width he =>
  have small := lengthTable_small _ (List.mem_of_getElem? he)
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  next v hv =>
  cases h
  have := takeNumber_lt (k := v.1) (rest := v.2) hv
  dsimp only at small
  omega

theorem readItem_small {codes : Codes} {length distance : Nat} {bits rest : Bits}
    (h : readItem codes bits = .ok (.copy length distance, rest)) : length < 65536 := by
  unfold readItem at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  simp only [readCopy, bind, Except.bind] at h
  split at h
  · cases h
  next v hv =>
  split at h
  · cases h
  split at h
  · cases h
  cases h
  exact readLength_small (rest := v.2) hv

theorem takeBytes_length {n : Nat} {l : List UInt8} {bits rest : Bits}
    (h : takeBytes n bits = .ok (l, rest)) : l.length = n := by
  induction n generalizing l bits with
  | zero => cases h; rfl
  | succ n ih =>
    simp only [takeBytes, bind, Except.bind] at h
    split at h
    · cases h
    split at h
    · cases h
    next w hw =>
    cases h
    rw [List.length_cons, ih (l := w.1) hw]

theorem takeStored_small {l : List UInt8} {bits rest : Bits}
    (h : takeStored bits = .ok (l, rest)) : l.length < 65536 := by
  simp only [takeStored, bind, Except.bind] at h
  split at h
  · cases h
  next v hv =>
  split at h
  · cases h
  split at h
  · cases h
  rw [takeBytes_length h]
  exact takeNumber_lt (rest := v.2) hv

theorem readItems_near (codes : Codes) (room other : Nat) (bits : Bits) (out : Array UInt8) :
    ∀ rest, (readItems codes other bits out).2 = .ok rest →
      Near room (readItems codes room bits out) (readItems codes other bits out) := by
  fun_induction readItems codes other bits out with
  | case1 | case3 | case5 | case6 => intro _ h; cases h
  | case2 bits out rest' hr =>
    intro _ _
    rw [readItems_eq, hr]
    exact .inl rfl
  | case4 bits out byte rest' hr hc ih =>
    intro rest h
    rw [readItems_eq (capacity := room), hr]
    dsimp only
    split
    · exact .inr ⟨⟨_, rfl⟩, by dsimp only; omega, (Extends.push _ _).trans (readItems_extends ..)⟩
    · exact ih rest h
  | case7 bits out length distance rest' hr hd hc ih =>
    intro rest h
    have := readItem_small hr
    rw [readItems_eq (capacity := room), hr]
    dsimp only
    rw [ite_eq_right hd]
    split
    · exact .inr ⟨⟨_, rfl⟩, by dsimp only; omega,
        (Extends.copyMatch _ _ _).trans (readItems_extends ..)⟩
    · exact ih rest h

theorem readBlock_near (type room other : Nat) (bits : Bits) (out : Array UInt8) {rest : Bits}
    (h : (readBlock type other bits out).2 = .ok rest) :
    Near room (readBlock type room bits out) (readBlock type other bits out) := by
  unfold readBlock at h ⊢
  split
  · split
    · exact .inl rfl
    next bytes _ hs =>
    have := takeStored_small hs
    simp only [hs] at h
    split at h
    · cases h
    next hc =>
    rw [ite_eq_right hc]
    split
    · exact .inr ⟨⟨_, rfl⟩, by dsimp only; omega, Extends.append _ _⟩
    · exact .inl rfl
  · exact readItems_near _ _ _ _ _ _ h
  · split
    · exact .inl rfl
    next hc =>
    simp only [hc] at h
    exact readItems_near _ _ _ _ _ _ h
  · exact .inl rfl

theorem readBlocks_near (room other : Nat) (bits : Bits) (out : Array UInt8) :
    ∀ rest, (readBlocks other bits out).2 = .ok rest →
      Near room (readBlocks room bits out) (readBlocks other bits out) := by
  -- What is left after a first block that stopped early.
  have stopped : ∀ {last : Bool} {d : Decoded} {final : Decoded}, (∃ why, d.2 = .error why) →
      room < d.1.size + 65536 → Extends d.1 final.1 → Near room (afterBlock room last d) final := by
    intro last d final hw full part
    obtain ⟨out, _ | _⟩ := d
    · exact .inr ⟨⟨_, rfl⟩, full, part⟩
    · obtain ⟨_, hw⟩ := hw; cases hw
  fun_induction readBlocks other bits out with
  | case1 | case2 => intro _ h; cases h
  | case3 bits out header rest' ht out' rest'' hb hl =>
    intro _ _
    have near := readBlock_near (header / 2) room other rest' out (rest := rest'') (by rw [hb])
    rw [readBlocks_eq (capacity := room), ht]
    dsimp only
    rw [hb] at near
    rcases near with e | ⟨hw, full, part⟩
    · rw [e]; exact .inl (by simp [afterBlock, hl])
    · exact stopped hw full part
  | case4 bits out header rest' ht out' rest'' hb hl ih =>
    intro rest h
    have near := readBlock_near (header / 2) room other rest' out (rest := rest'') (by rw [hb])
    rw [readBlocks_eq (capacity := room), ht]
    dsimp only
    rw [hb] at near
    rcases near with e | ⟨hw, full, part⟩
    · rw [e]
      simp only [afterBlock, hl, decide_false, Bool.false_eq_true, ite_false]
      exact ih rest h
    · exact stopped hw full (part.trans (readBlocks_extends ..))

/-- A gzip member that unpacks in one room gives the same in another, or stops there
near the end of the room, with the first of the same bytes. -/
theorem gunzip_near (room other : Nat) (file : List UInt8) {used : Nat}
    (h : (gunzip other file).ending = .ok used) :
    gunzip room file = gunzip other file ∨
      (room < (gunzip room file).bytes.size + 65536 ∧
        Extends (gunzip room file).bytes (gunzip other file).bytes) := by
  unfold gunzip at h ⊢
  split
  · exact .inl rfl
  next start hs =>
  simp only [hs] at h
  have near := readBlocks_near room other (bitsOf (file.drop start)) #[]
  unfold inflate at h ⊢
  dsimp only at h ⊢
  have ended : ∃ rest, (readBlocks other (bitsOf (file.drop start)) #[]).2 = .ok rest := by
    cases he : (readBlocks other (bitsOf (file.drop start)) #[]).2 with
    | error why => rw [he] at h; cases h
    | ok rest => exact ⟨rest, rfl⟩
  obtain ⟨rest, he⟩ := ended
  rcases near rest he with e | ⟨_, full, part⟩
  · rw [e]; exact .inl rfl
  · exact .inr ⟨full, part⟩

/-- Bytes that begin with others have the same first ones. -/
theorem take_of_extends {a b : Array UInt8} (h : Extends a b) {n : Nat} (hn : n ≤ a.size) :
    a.toList.take n = b.toList.take n := by
  have := h.1
  apply List.ext_getElem
  · simp only [List.length_take, Array.length_toList]; omega
  · intro i hi _
    simp only [List.length_take, Array.length_toList] at hi
    have := h.2 i (by omega)
    simp only [Array.getD_eq_getD_getElem?] at this
    rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega)] at this
    simpa using this.symm

/-- **`peek` refuses no kernel, and never gives other bytes than the kernel's.** -/
theorem peek_agrees {room : Nat} {file kernel : List UInt8} (h : unpack room file = .ok kernel)
    (hl : headerBytes ≤ kernel.length) : peek file = .ok (kernel.take headerBytes) := by
  have hk := unpack_ok h
  unfold IsKernelOf at hk
  unfold peek
  split at hk
  · next hz =>
    rw [ite_eq_left hz]
    have near := gunzip_near peekRoom room file (used := file.length) (by rw [hk])
    rw [hk] at near
    dsimp only at near ⊢
    rcases near with e | ⟨full, part⟩
    · rw [e]
      dsimp only
      split
      · rfl
      · next hs =>
        have hs : ¬ headerBytes < kernel.length := hs
        have he : kernel.length = headerBytes := by omega
        rw [ite_eq_left (show kernel.toArray.size = headerBytes from he), ← he, List.take_length]
    · have : headerBytes < (gunzip peekRoom file).bytes.size := by
        unfold headerBytes; unfold peekRoom at full ⊢; omega
      rw [ite_eq_left this, take_of_extends part (Nat.le_of_lt this)]
  · next hz =>
    subst hk
    rw [ite_eq_right hz, ite_eq_right (by omega)]

/-- A kernel's first 64 bytes hold its whole header. -/
theorem headerOf_take (bytes : List UInt8) :
    headerOf (bytes.take headerBytes) = headerOf bytes := by
  have word : ∀ i, i < 8 → wordAt (bytes.take headerBytes) i = wordAt bytes i := by
    intro i hi
    unfold wordAt headerBytes
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  unfold headerOf
  rw [word 1 (by omega), word 2 (by omega), word 7 (by omega)]

/-- Where a kernel goes does not depend on the images' lengths. -/
theorem kernel_same {ram : Odo.Spec.GuestMem.Region} {first : List UInt8}
    {l l' : Spec.KernelImage.Layout} {n i t n' i' t' : Nat} (h : placeFor ram first n i t = .ok l)
    (h' : placeFor ram first n' i' t' = .ok l') : l.kernel = l'.kernel := by
  have offset : ∀ {n i t l}, placeFor ram first n i t = .ok l → l.kernel =
      Spec.KernelImage.roundUp (2 ^ 21) ram.base.toNat - ram.base.toNat +
        (headerOf first).textOffset := by
    intro n i t l h
    unfold placeFor at h
    split at h <;> cases h
    next h =>
    unfold Spec.KernelImage.place at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    next k hk =>
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    cases h
    unfold Spec.KernelImage.placeKernel at hk
    simp only at hk
    split at hk; · cases hk
    split at hk; · cases hk
    split at hk; · cases hk
    split at hk; · cases hk
    cases hk
    rfl
  rw [offset h, offset h']

/-- The kernel's own header never asks for another address than its first bytes did. -/
theorem never_moved (ram : Odo.Spec.GuestMem.Region) (hash : List UInt64) (file : List UInt8)
    (initramfs tree : Nat) : load ram hash file initramfs tree ≠ .error .moved := by
  have placing : ∀ {first n}, placeFor ram first n initramfs tree ≠ .error .moved := by
    intro first n
    unfold placeFor
    split <;> exact fun h => nomatch h
  have peeking : peek file ≠ .error .moved := by
    unfold peek
    dsimp only
    repeat' split
    all_goals exact fun h => nomatch h
  have unpacking : ∀ {room}, unpack room file ≠ .error .moved := by
    intro room
    unfold unpack
    dsimp only
    repeat' split
    all_goals exact fun h => nomatch h
  intro h
  unfold load at h
  split at h
  · cases h
  split at h
  next e he =>
    cases h
    unfold early at he
    split at he
    next hp => cases he; exact peeking hp
    next => exact placing he
  next l he =>
  split at h
  next hu => cases h; exact unpacking hu
  next kernel hu =>
  unfold settle at h
  split at h
  · cases h
  next hlen =>
  split at h
  next hp => cases h; exact placing hp
  next l' hp =>
  split at h
  · cases h
  next hne =>
  unfold early at he
  rw [peek_agrees hu (Nat.le_of_not_lt hlen)] at he
  dsimp only at he
  refine hne (kernel_same (first := kernel) hp (n' := headerBytes) (i' := initramfs)
    (t' := tree) ?_)
  unfold placeFor at he ⊢
  rwa [headerOf_take] at he

end Odo.Refinement.KernelPeek
