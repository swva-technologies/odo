-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import LeanGz.Bits.Theorems
import Odo.KernelImage.Theorems
import Odo.KernelLoad.Refinement

/-!
# A kernel's first bytes are enough to place it

`Odo.Spec.KernelLoad.peek` unpacks a file into a small room, where most files do not
fit.  `peek_agrees` says that this refuses no kernel: if the file unpacks into the room
it is given in the end, `peek` gives its first 64 bytes.

The reason is that decoding only adds bytes, and that it adds at most 65,535 at a time.
Until it is that close to the end of its room, it does not depend on the room.
-/

namespace Odo.Spec.KernelLoad

open Odo.Spec.GuestMem (Region)
open Odo.Spec.KernelImage (Header Layout place)

theorem unpack_ok {room : Nat} {file kernel : List UInt8} (h : unpack room file = .ok kernel) :
    IsKernelOf kernel file room := by
  unfold unpack at h
  unfold IsKernelOf
  split at h
  · next hz =>
    simp only [hz, ite_true]
    generalize LeanGz.gunzip room file = r at h ⊢
    obtain ⟨bytes, ending⟩ := r
    dsimp only at h
    cases ending with
    | error why => cases h
    | ok used =>
      dsimp only at h
      split at h
      · next hu => cases h; subst hu; rfl
      · cases h
  · next hz =>
    split at h
    · cases h
    · cases h; rw [ite_eq_right hz]

/-- **What `load` accepts.**  The file has the manifest's hash.  The kernel is what the
file holds.  It is unpacked to the address the layout gives it, and the layout is what
Linux's boot protocol asks for a kernel with that header and that length. -/
theorem load_sound {ram : Region} (hbase : ram.base.toNat % 4096 = 0) {hash : List UInt64}
    {file : List UInt8} {initramfs tree : Nat} {l : Loaded}
    (h : load ram hash file initramfs tree = .ok l) :
    HasHash file hash ∧ IsKernelOf l.kernel file (ram.size.toNat - l.layout.kernel) ∧
      l.layout.Good ram (headerOf l.kernel) l.kernel.length initramfs tree := by
  unfold load at h
  split at h
  · cases h
  next hh =>
  split at h
  · cases h
  split at h
  · cases h
  next e _ kernel hu =>
  unfold settle placeFor at h
  split at h
  · cases h
  split at h
  · cases h
  next p hp =>
  split at hp <;> cases hp
  next hp =>
  split at h
  · next he =>
    cases h
    exact ⟨Decidable.not_not.mp hh, he ▸ unpack_ok hu, KernelImage.place_good hbase hp⟩
  · cases h

end Odo.Spec.KernelLoad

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

namespace Odo.Refinement.KernelLoad

open Odo.Spec.GuestMem (Region)
open Odo.Spec.KernelImage (Layout)
open Odo.Spec.KernelLoad

/-! ## What the steps leave alone -/

/-- A complete call of the decoder changes nothing outside the room and its work area. -/
theorem decoder_confined {file : List UInt8} (hf : file.length < 2 ^ 61) {room limit : Nat}
    (hr : room < 2 ^ 63) (hl : limit < 2 ^ 64) (before : LeanGz.Memory) :
    let o := LeanGz.gunzipDecoder.call true file room limit before
    (∀ p, room ≤ p → o.after.output p = before.output p) ∧
      ∀ i, 3128 ≤ i → o.after.work i = before.work i := by
  have fits : LeanGz.Fits file room [limit] := ⟨by omega, hr, by simpa using hl⟩
  intro o
  have allowed : ∀ a ∈ o.accesses, ∃ earlier, a.Allowed file.length room 25024 earlier := by
    intro a ha
    obtain ⟨earlier, later, h⟩ := List.append_of_mem ha
    exact ⟨earlier, LeanGz.gunzip_keeps.in_bounds file room [limit] before fits earlier a later
      (by simpa [LeanGz.Decoder.calls, LeanGz.Decoder.goOn] using h)⟩
  obtain ⟨output, work⟩ := LeanGz.gunzip_keeps.changes_are_stores true file room limit before fits
  constructor
  · intro p hp
    refine Decidable.byContradiction fun hne => ?_
    obtain ⟨a, ha, region, store, covers⟩ := output p hne
    obtain ⟨_, allowed⟩ := allowed a ha
    unfold LeanGz.Access.Allowed at allowed
    unfold LeanGz.Access.Covers at covers
    rw [region, store] at allowed
    dsimp only at allowed
    omega
  · intro i hi
    refine Decidable.byContradiction fun hne => ?_
    obtain ⟨a, ha, region, _, p, covers, hp⟩ := work i hne
    obtain ⟨_, allowed⟩ := allowed a ha
    unfold LeanGz.Access.Allowed at allowed
    unfold LeanGz.Access.Covers at covers
    rw [region] at allowed
    dsimp only at allowed
    omega

/-- The work of a complete call. -/
theorem decoder_bounded {file : List UInt8} (hf : file.length < 2 ^ 61) {room limit : Nat}
    (hr : room < 2 ^ 63) (hl : limit < 2 ^ 64) (before : LeanGz.Memory) :
    (LeanGz.gunzipDecoder.call true file room limit before).rounds ≤
      1024 * file.length + 4 * min limit room + 8192 :=
  LeanGz.gunzip_keeps.bounded file room [limit] before ⟨by omega, hr, by simpa using hl⟩
    (limit, _) (by simp [LeanGz.Decoder.calls, LeanGz.Decoder.goOn])

theorem look_confined {file : List UInt8} (hf : file.length < 2 ^ 61) (m : Memory) :
    (look file m).2.1.ram = m.ram ∧ (∀ i, 3128 ≤ i → (look file m).2.1.work i = m.work i) ∧
      ∀ p, peekRoom ≤ p → (look file m).2.1.peek p = m.peek p := by
  unfold look
  split
  · obtain ⟨output, work⟩ := decoder_confined hf (room := peekRoom) (limit := headerBytes)
      (by decide) (by decide) ⟨m.peek, m.work⟩
    exact ⟨rfl, work, output⟩
  · split <;> exact ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem look_bounded {file : List UInt8} (hf : file.length < 2 ^ 61) (m : Memory) :
    (look file m).2.2 ≤ 1024 * file.length + 4 * headerBytes + 8192 := by
  unfold look
  split
  · exact decoder_bounded hf (room := peekRoom) (limit := headerBytes) (by decide) (by decide) _
  · split <;> exact Nat.zero_le _

theorem fill_confined {file : List UInt8} (hf : file.length < 2 ^ 61) {start room : Nat}
    (hr : room < 2 ^ 63) (m : Memory) :
    (∀ p, (fill file start room m).2.1.ram p ≠ m.ram p → start ≤ p ∧ p < start + room) ∧
      (∀ i, 3128 ≤ i → (fill file start room m).2.1.work i = m.work i) ∧
      (fill file start room m).2.1.peek = m.peek := by
  have outside : ∀ {new : Nat → UInt8} {n : Nat},
      (∀ p, n ≤ p → new p = m.ram (start + p)) →
      ∀ p, write m.ram start new p ≠ m.ram p → start ≤ p ∧ p < start + n := by
    intro new n h p hne
    unfold write at hne
    split at hne
    · next hp =>
      refine ⟨hp, Nat.lt_of_not_le fun hn => hne ?_⟩
      rw [h _ (by omega), Nat.add_sub_cancel' hp]
    · exact absurd rfl hne
  unfold fill
  split
  · obtain ⟨output, work⟩ := decoder_confined hf (room := room) (limit := 2 ^ 64 - 1) hr
      (by decide) ⟨fun p => m.ram (start + p), m.work⟩
    exact ⟨outside output, work, rfl⟩
  · split
    · exact ⟨fun _ h => absurd rfl h, fun _ _ => rfl, rfl⟩
    · refine ⟨fun p hp => ?_, fun _ _ => rfl, rfl⟩
      have := outside (n := file.length) (fun q hq => ite_eq_right (Nat.not_lt.mpr hq)) p hp
      omega

theorem fill_frame {file : List UInt8} (hf : file.length < 2 ^ 61) {start room length : Nat}
    (hr : room < 2 ^ 63) (m : Memory) (h : (fill file start room m).1 = .ok length) {p : Nat}
    (hp : start + length ≤ p) : (fill file start room m).2.1.ram p = m.ram p := by
  unfold fill at h ⊢
  split at h
  · next hz =>
    simp only [hz, ite_true]
    have keeps := LeanGz.gunzip_keeps.frame file room [2 ^ 64 - 1]
      ⟨fun p => m.ram (start + p), m.work⟩ ⟨by omega, hr, by simp⟩
    dsimp only at h ⊢
    generalize ho : LeanGz.gunzipDecoder.call true file room (2 ^ 64 - 1)
      ⟨fun p => m.ram (start + p), m.work⟩ = o at h ⊢
    split at h
    · cases h
    · cases h
    next used written answer =>
    split at h <;> cases h
    have := keeps o (by simp [LeanGz.Decoder.calls, LeanGz.Decoder.goOn, ho, answer,
      LeanGz.Answer.isMore]) length (by rw [answer]; rfl) (p - start) (by omega)
    rw [write, ite_eq_left (by omega), this]
    dsimp only
    rw [Nat.add_sub_cancel' (by omega)]
  · next hz =>
    simp only [hz, Bool.false_eq_true, ite_false]
    split at h <;> cases h
    next hr =>
    rw [ite_eq_right hr]
    dsimp only
    rw [write, ite_eq_left (by omega), ite_eq_right (by omega), Nat.add_sub_cancel' (by omega)]

theorem fill_bounded {file : List UInt8} (hf : file.length < 2 ^ 61) {start room : Nat}
    (hr : room < 2 ^ 63) (m : Memory) :
    (fill file start room m).2.2 ≤ 1024 * file.length + 4 * room + 8192 := by
  unfold fill
  split
  · have := decoder_bounded hf (room := room) (limit := 2 ^ 64 - 1) hr (by decide)
      ⟨fun p => m.ram (start + p), m.work⟩
    dsimp only
    omega
  · split <;> exact Nat.zero_le _

/-! ## What the steps give -/

section Run

variable {ram : Region} {hash : List UInt64} {load : Nat → UInt64} {file : List UInt8}
  {initramfs tree : UInt64} {m : Memory}

/-- What an accepted file went through. -/
theorem accepted (real : Real ram) (hload : LeanSha256.Spec.Loads load file) {l : Layout} {length : Nat}
    (h : (run ram hash load file initramfs tree m).answer = .ok (l, length)) :
    let filled := fill file l.kernel (ram.size.toNat - l.kernel) (look file m).2.1
    HasHash file hash ∧ (run ram hash load file initramfs tree m).after = filled.2.1 ∧
      filled.1 = .ok length ∧ ∃ kernel : List UInt8, kernel.length = length ∧
        unpack (ram.size.toNat - l.kernel) file = .ok kernel ∧
        (∀ p, p < length → filled.2.1.ram (l.kernel + p) = kernel.getD p 0) ∧
        placeFor ram kernel length initramfs.toNat tree.toNat = .ok l := by
  rcases run_cases (initramfs := initramfs) (tree := tree) (m := m) (hash := hash) real hload with
    ⟨hh, ho⟩ | ⟨hh, e, he, ho⟩ | ⟨hh, first, he, ho⟩
  · rw [ho] at h; cases h
  · rw [ho] at h; cases h
  · rw [ho] at h ⊢
    dsimp only at h ⊢
    have room : ram.size.toNat - first.kernel < 2 ^ 63 := by have := real.slice; omega
    have filled := fill_eq hh.1 (start := first.kernel) room (look file m).2.1
    split at filled
    · next e hu => rw [filled] at h; cases h
    · next kernel hu =>
      obtain ⟨hlen, short, bytes⟩ := filled
      rw [hlen] at h
      dsimp only at h
      rw [finish_eq real (by omega) initramfs tree bytes] at h
      split at h <;> cases h
      next loaded hs =>
      unfold settle at hs
      split at hs
      · cases hs
      split at hs
      · cases hs
      next placed hp =>
      split at hs <;> cases hs
      next hk =>
      dsimp only
      rw [hk]
      exact ⟨hh, rfl, hlen, kernel, rfl, hu, bytes, hp⟩

/-- **Right bytes, good layout.**  After a file is accepted, it has the manifest's hash, and
RAM from the kernel's address on holds exactly what `LeanGz.gunzip` makes of it, or the
file itself if it is not a gzip member.  The layout is what Linux's boot protocol asks for a
kernel with that header and that length. -/
theorem right_bytes (real : Real ram) (hload : LeanSha256.Spec.Loads load file) {l : Layout} {length : Nat}
    (h : (run ram hash load file initramfs tree m).answer = .ok (l, length)) :
    HasHash file hash ∧ ∃ kernel : List UInt8, kernel.length = length ∧
      IsKernelOf kernel file (ram.size.toNat - l.kernel) ∧
      (∀ p, p < length →
        (run ram hash load file initramfs tree m).after.ram (l.kernel + p) = kernel.getD p 0) ∧
      l.Good ram (headerOf kernel) length initramfs.toNat tree.toNat := by
  obtain ⟨hh, after, _, kernel, hl, hu, bytes, hp⟩ := accepted real hload h
  refine ⟨hh, kernel, hl, unpack_ok hu, by rw [after]; exact bytes, ?_⟩
  unfold placeFor at hp
  split at hp <;> cases hp
  next hp => exact Spec.KernelImage.place_good real.base hp

/-- **Confined.**  Whether the file is accepted or refused, the steps change RAM only from the
address the kernel is unpacked to on, and inside the region.  Before there is such an
address they change none.  Of the rest they change only the decoder's 3128 words and the
room for the first bytes. -/
theorem confined (real : Real ram) (hload : LeanSha256.Spec.Loads load file) :
    let after := (run ram hash load file initramfs tree m).after
    (∀ p, after.ram p ≠ m.ram p → ∃ l, early ram file initramfs.toNat tree.toNat = .ok l ∧
      l.kernel ≤ p ∧ p < ram.size.toNat) ∧
    (∀ i, 3128 ≤ i → after.work i = m.work i) ∧ ∀ p, peekRoom ≤ p → after.peek p = m.peek p := by
  rcases run_cases (initramfs := initramfs) (tree := tree) (m := m) (hash := hash) real hload with
    ⟨hh, h⟩ | ⟨hh, e, he, h⟩ | ⟨hh, l, he, h⟩
  · rw [h]; exact ⟨fun _ h => absurd rfl h, fun _ _ => rfl, fun _ _ => rfl⟩
  · obtain ⟨a, b, c⟩ := look_confined hh.1 m
    rw [h]; exact ⟨fun p hp => absurd (congrFun a p) hp, b, c⟩
  · obtain ⟨a, b, c⟩ := look_confined hh.1 m
    have room : ram.size.toNat - l.kernel < 2 ^ 63 := by have := real.slice; omega
    obtain ⟨a', b', c'⟩ := fill_confined hh.1 (start := l.kernel) room (look file m).2.1
    rw [h]
    refine ⟨fun p hp => ⟨l, he, ?_⟩, fun i hi => (b' i hi).trans (b i hi),
      fun p hp => (congrFun c' p).trans (c p hp)⟩
    have := a' p (by rw [a]; exact hp)
    omega

/-- The address a kernel is unpacked to is the one its layout names. -/
theorem early_kernel {l : Loaded} (h : Spec.KernelLoad.load ram hash file initramfs.toNat
    tree.toNat = .ok l) : ∃ e, early ram file initramfs.toNat tree.toNat = .ok e ∧
      e.kernel = l.layout.kernel := by
  unfold Spec.KernelLoad.load at h
  split at h
  · cases h
  split at h
  · cases h
  next e he =>
  split at h
  · cases h
  unfold settle at h
  split at h
  · cases h
  split at h
  · cases h
  split at h <;> cases h
  next hk => exact ⟨e, he, hk.symm⟩

/-- **Frame.**  After a file is accepted, RAM before the kernel's first byte and past its
last is as it was. -/
theorem frame (real : Real ram) (hload : LeanSha256.Spec.Loads load file) {l : Layout} {length : Nat}
    (h : (run ram hash load file initramfs tree m).answer = .ok (l, length)) {p : Nat}
    (hp : p < l.kernel ∨ l.kernel + length ≤ p) :
    (run ram hash load file initramfs tree m).after.ram p = m.ram p := by
  obtain ⟨hh, after, hf, _⟩ := accepted real hload h
  have room : ram.size.toNat - l.kernel < 2 ^ 63 := by have := real.slice; omega
  have same := (look_confined hh.1 m).1
  rw [after, ← congrFun same p]
  rcases hp with hp | hp
  · refine Decidable.byContradiction fun hne => ?_
    have := (fill_confined hh.1 room _).1 p hne
    omega
  · exact fill_frame hh.1 room _ hf hp

/-- **Bounded.**  Each of the two decodes goes round a bounded number of times: for each byte
of the file, for each byte that may come out, and a fixed number. -/
theorem bounded (real : Real ram) (hload : LeanSha256.Spec.Loads load file) :
    let o := run ram hash load file initramfs tree m
    o.peekRounds ≤ 1024 * file.length + 4 * headerBytes + 8192 ∧
      o.unpackRounds ≤ 1024 * file.length + 4 * ram.size.toNat + 8192 := by
  rcases run_cases (initramfs := initramfs) (tree := tree) (m := m) (hash := hash) real hload with
    ⟨hh, h⟩ | ⟨hh, e, he, h⟩ | ⟨hh, l, he, h⟩
  · rw [h]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · rw [h]; exact ⟨look_bounded hh.1 m, Nat.zero_le _⟩
  · have room : ram.size.toNat - l.kernel < 2 ^ 63 := by have := real.slice; omega
    have := fill_bounded hh.1 (start := l.kernel) room (look file m).2.1
    rw [h]
    refine ⟨look_bounded hh.1 m, ?_⟩
    dsimp only
    omega

end Run

end Odo.Refinement.KernelLoad
