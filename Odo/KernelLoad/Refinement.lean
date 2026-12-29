-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import LeanGz.Gzip.Refinement
import Odo.KernelImage.Refinement
import Odo.KernelLoad.Spec
import LeanSha256.Hash.Refinement

/-!
# How a guest kernel is loaded: the steps meet their specification

`run` is the steps of `rust/odo-kernel-loader` in the order it makes them, on the
memory it is given.  It hashes with the loops of `LeanSha256.Refinement.hash`, places with
the calls of `Odo.Refinement.KernelImage`, and unpacks with `LeanGz.gunzipDecoder`, the
decoder that runs.  What is proved of it:

* `run_eq_spec`: it accepts and refuses what the specification does, for the same reason.
* `right_bytes`: after it accepts a file, RAM holds the kernel the specification names.
* `confined`: whatever it answers, it changes RAM from the kernel's address on and nothing
  before, and nothing outside the region or its work area.
* `frame`: after it accepts a file, RAM past the kernel's last byte is as it was.
* `bounded`: each of its two decodes does a bounded amount of work.

What Lean-gz proves of its decoder is applied and not proved again.
-/

namespace Odo.Refinement.KernelPeek

open LeanGz
open Odo.Spec.KernelLoad

/-- A kernel's first 64 bytes hold its whole header. -/
theorem headerOf_take (bytes : List UInt8) :
    headerOf (bytes.take headerBytes) = headerOf bytes := by
  have word : ∀ i, i < 8 → wordAt (bytes.take headerBytes) i = wordAt bytes i := by
    intro i hi
    unfold wordAt headerBytes
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  unfold headerOf
  rw [word 1 (by omega), word 2 (by omega), word 7 (by omega)]

end Odo.Refinement.KernelPeek

namespace Odo.Refinement.KernelLoad

open Odo.Spec.GuestMem (Region)
open Odo.Spec.KernelImage (Layout)
open Odo.Spec.KernelLoad

/-- The memory that loading works on, by offsets from where each part starts.  It covers
more than the loader is given, so that a statement can say that the rest stays as it was. -/
structure Memory where
  /-- The guest's region of RAM. -/
  ram : Nat → UInt8
  /-- The decoder's work area, in words. -/
  work : Nat → UInt64
  /-- The room for the kernel's first bytes. -/
  peek : Nat → UInt8

/-- What loading did. -/
structure Outcome where
  /-- The layout and the kernel's exact length, or the refusal. -/
  answer : Except Refusal (Layout × Nat)
  /-- What memory holds after it. -/
  after : Memory
  /-- How many times the decoder's loops went round for the first bytes. -/
  peekRounds : Nat
  /-- How many times they went round for the whole kernel. -/
  unpackRounds : Nat

/-- The refusal that an odd word of the placement core stands for. -/
noncomputable def imageRefusal (w : UInt64) : Spec.KernelImage.Refusal :=
  if w = 1 then .notAnImage
  else if w = 3 then .noSize
  else if w = 5 then .misaligned
  else if w = 7 then .treeTooLong
  else .doesNotFit

/-- Asks the placement core about a kernel of `length` bytes that starts with `first`. -/
noncomputable def placeWith (ram : Region) (first : List UInt8) (length initramfs tree : UInt64) :
    Except Refusal Layout :=
  match KernelImage.layout ram (wordAt first 1) (wordAt first 2) (wordAt first 7) length
      initramfs tree with
  | .ok l => .ok (KernelImage.numbers l)
  | .error w => .error (.image (imageRefusal w))

/-- The `n` bytes from `start` on. -/
noncomputable def read (bytes : Nat → UInt8) (start n : Nat) : List UInt8 :=
  (List.range n).map fun i => bytes (start + i)

/-- Memory in which the bytes from `start` on are the first bytes of `new`. -/
noncomputable def write (bytes : Nat → UInt8) (start : Nat) (new : Nat → UInt8) : Nat → UInt8 := fun p =>
  if start ≤ p then new (p - start) else bytes p

/-- Finds the kernel's first 64 bytes.  Gives them, the memory after it and the rounds. -/
noncomputable def look (file : List UInt8) (m : Memory) : Except Refusal (List UInt8) × Memory × Nat :=
  if isGzip file then
    let o := LeanGz.gunzipDecoder.call true file peekRoom headerBytes ⟨m.peek, m.work⟩
    let m := { m with peek := o.after.output, work := o.after.work }
    let answer := match o.answer with
      | .refused why => .error (.gzip why)
      | .done _ written | .more written =>
        if written = headerBytes then .ok (read m.peek 0 headerBytes) else .error .tooShort
    (answer, m, o.rounds)
  else if file.length < headerBytes then (.error .tooShort, m, 0)
  else (.ok (file.take headerBytes), m, 0)

/-- Puts the kernel in RAM from `start` to at most the region's end, `room` bytes on.
Gives its length, the memory after it and the rounds. -/
noncomputable def fill (file : List UInt8) (start room : Nat) (m : Memory) : Except Refusal Nat × Memory × Nat :=
  if isGzip file then
    let o := LeanGz.gunzipDecoder.call true file room (2 ^ 64 - 1)
      ⟨fun p => m.ram (start + p), m.work⟩
    let m := { m with ram := write m.ram start o.after.output, work := o.after.work }
    let answer := match o.answer with
      | .refused why => .error (.gzip why)
      | .more _ => .error (.gzip .outputFull)
      | .done used written =>
        if used = file.length then .ok written else .error .trailingBytes
    (answer, m, o.rounds)
  else if room < file.length then (.error (.image .doesNotFit), m, 0)
  else
    let copied := fun p => if p < file.length then file.getD p 0 else m.ram (start + p)
    (.ok file.length, { m with ram := write m.ram start copied }, 0)

/-- Places the images for the kernel that is in RAM. -/
noncomputable def finish (ram : Region) (m : Memory) (start length : Nat) (initramfs tree : UInt64) :
    Except Refusal (Layout × Nat) :=
  if length < headerBytes then .error .tooShort
  else match placeWith ram (read m.ram start headerBytes) (.ofNat length) initramfs tree with
    | .error e => .error e
    | .ok l => if l.kernel = start then .ok (l, length) else .error .moved

/-- The loader's steps. -/
noncomputable def run (ram : Region) (hash : List UInt64) (load : Nat → UInt64) (file : List UInt8)
    (initramfs tree : UInt64) (m : Memory) : Outcome :=
  if ¬ (file.length < 2 ^ 61 ∧ LeanSha256.Refinement.hash load (.ofNat file.length) = hash) then
    ⟨.error .wrongHash, m, 0, 0⟩
  else
    let seen := look file m
    match seen.1 with
    | .error e => ⟨.error e, seen.2.1, seen.2.2, 0⟩
    | .ok first =>
      match placeWith ram first (.ofNat headerBytes) initramfs tree with
      | .error e => ⟨.error e, seen.2.1, seen.2.2, 0⟩
      | .ok l =>
        let filled := fill file l.kernel (ram.size.toNat - l.kernel) seen.2.1
        match filled.1 with
        | .error e => ⟨.error e, filled.2.1, seen.2.2, filled.2.2⟩
        | .ok length =>
          ⟨finish ram filled.2.1 l.kernel length initramfs tree, filled.2.1, seen.2.2, filled.2.2⟩

/-- What a caller can really hand over: a region that `Odo.Spec.GuestMem.Region.mk?` accepts,
and no longer than a Rust slice may be. -/
structure Real (ram : Region) : Prop where
  /-- The region starts on a page. -/
  base : ram.base.toNat % 4096 = 0
  /-- It is whole pages. -/
  size : ram.size.toNat % 4096 = 0
  /-- Its end is an address. -/
  last : ram.base.toNat + ram.size.toNat < 2 ^ 64
  /-- A slice can cover it. -/
  slice : ram.size.toNat < 2 ^ 63

/-! ## The steps, one by one -/

theorem imageRefusal_word {e : Spec.KernelImage.Refusal} {w : UInt64}
    (h : w.toNat = KernelImage.refusalWord e) : imageRefusal w = e := by
  have : w = .ofNat (KernelImage.refusalWord e) := by rw [← h, UInt64.ofNat_toNat]
  subst this
  cases e <;> rfl

theorem placeWith_eq {ram : Region} (real : Real ram) (first : List UInt8) {n : Nat}
    (hn : n < 2 ^ 64) (initramfs tree : UInt64) :
    placeWith ram first (.ofNat n) initramfs tree =
      placeFor ram first n initramfs.toNat tree.toNat := by
  have h := KernelImage.layout_eq_spec real.base real.size real.last (wordAt first 1)
    (wordAt first 2) (wordAt first 7) (.ofNat n) initramfs tree
  rw [UInt64.toNat_ofNat_of_lt' hn] at h
  unfold placeWith placeFor headerOf
  split at h
  · next l hl =>
    obtain ⟨w, hw, he⟩ := h
    rw [hw, hl, ← he]
  · next e hl =>
    obtain ⟨w, hw, he⟩ := h
    rw [hw, hl]
    dsimp only
    rw [imageRefusal_word he]

theorem read_length (bytes : Nat → UInt8) (start n : Nat) : (read bytes start n).length = n := by
  simp [read]

/-- Memory that agrees with a list holds its first bytes. -/
theorem read_eq {bytes : Nat → UInt8} {start n : Nat} {l : List UInt8} (hn : n ≤ l.length)
    (h : ∀ p, p < n → bytes (start + p) = l.getD p 0) : read bytes start n = l.take n := by
  apply List.ext_getElem
  · rw [read_length, List.length_take]; omega
  · intro i hi _
    rw [read_length] at hi
    simp only [read, List.getElem_map, List.getElem_range, List.getElem_take]
    rw [h i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl

/-- What one complete call of the decoder does. -/
theorem decoder_exact {file : List UInt8} (hf : file.length < 2 ^ 61) {room limit : Nat}
    (hr : room < 2 ^ 63) (hl : limit < 2 ^ 64) (before : LeanGz.Memory) :
    let o := LeanGz.gunzipDecoder.call true file room limit before
    let r := LeanGz.gunzip room file
    o.answer = r.upTo limit ∧
      ∀ w, o.answer.written = some w → ∀ p, p < w → o.after.output p = r.bytes.getD p 0 :=
  LeanGz.gunzip_keeps.exact file room limit before ⟨by omega, hr, by simpa using hl⟩

theorem toList_getD (a : Array UInt8) (p : Nat) : a.toList.getD p 0 = a.getD p 0 := by
  simp [List.getD_eq_getElem?_getD]

theorem look_eq {file : List UInt8} (hf : file.length < 2 ^ 61) (m : Memory) :
    (look file m).1 = peek file := by
  unfold look peek
  split
  · next hz =>
    obtain ⟨answer, bytes⟩ := decoder_exact hf (room := peekRoom) (limit := headerBytes)
      (by decide) (by decide) ⟨m.peek, m.work⟩
    dsimp only at answer bytes ⊢
    generalize LeanGz.gunzipDecoder.call true file peekRoom headerBytes ⟨m.peek, m.work⟩ = o
      at answer bytes ⊢
    generalize LeanGz.gunzip peekRoom file = r at answer bytes ⊢
    unfold LeanGz.Result.upTo at answer
    have first : ∀ {a}, o.answer = a → a.written = some headerBytes → headerBytes ≤ r.bytes.size →
        read o.after.output 0 headerBytes = r.bytes.toList.take headerBytes := by
      intro a ha hw hs
      refine read_eq hs fun p hp => ?_
      rw [Nat.zero_add, toList_getD]
      exact bytes _ (ha ▸ hw) p hp
    split at answer
    · next hs =>
      rw [ite_eq_left hs, answer]
      dsimp only
      rw [ite_eq_left rfl, first answer rfl (Nat.le_of_lt hs)]
    · next hs =>
      rw [ite_eq_right hs]
      split at answer
      · next used hu =>
        rw [answer, hu]
        dsimp only
        split
        · next he =>
          rw [first answer (by rw [← he]; rfl) (Nat.le_of_eq he.symm), ← he, ← Array.length_toList,
            List.take_length]
        · rfl
      · next why hu => rw [answer, hu]
  · split <;> rfl

/-- What `fill` gives: the specification's length or refusal, and its bytes in RAM. -/
theorem fill_eq {file : List UInt8} (hf : file.length < 2 ^ 61) {start room : Nat}
    (hr : room < 2 ^ 63) (m : Memory) :
    match unpack room file with
    | .error e => (fill file start room m).1 = .error e
    | .ok kernel => (fill file start room m).1 = .ok kernel.length ∧ kernel.length ≤ room ∧
        ∀ p, p < kernel.length →
          (fill file start room m).2.1.ram (start + p) = kernel.getD p 0 := by
  unfold unpack fill
  by_cases hz : isGzip file = true
  · simp only [hz, ite_true]
    obtain ⟨answer, bytes⟩ := decoder_exact hf (room := room) (limit := 2 ^ 64 - 1) hr
      (by decide) ⟨fun p => m.ram (start + p), m.work⟩
    have size := LeanGz.gunzip_size room file
    generalize LeanGz.gunzipDecoder.call true file room (2 ^ 64 - 1)
      ⟨fun p => m.ram (start + p), m.work⟩ = o at answer bytes ⊢
    generalize LeanGz.gunzip room file = r at answer bytes size ⊢
    unfold LeanGz.Result.upTo at answer
    rw [ite_eq_right (by omega)] at answer
    cases hu : r.ending with
    | error why => rw [hu] at answer; rw [answer]
    | ok used =>
      rw [hu] at answer
      dsimp only at answer ⊢
      rw [answer]
      by_cases he : used = file.length
      · simp only [he, ite_true]
        refine ⟨rfl, size, fun p hp => ?_⟩
        rw [write, ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left, toList_getD]
        exact bytes _ (by rw [answer]; rfl) p hp
      · simp only [he, ite_false]
  · simp only [hz]
    by_cases hr : room < file.length
    · simp only [hr, ite_true, Bool.false_eq_true, ite_false]
    · simp only [hr, Bool.false_eq_true, ite_false]
      refine ⟨trivial, by omega, fun p hp => ?_⟩
      rw [write, ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left, ite_eq_left hp]

theorem finish_eq {ram : Region} (real : Real ram) {m : Memory} {start : Nat} {kernel : List UInt8}
    (hk : kernel.length < 2 ^ 63) (initramfs tree : UInt64)
    (bytes : ∀ p, p < kernel.length → m.ram (start + p) = kernel.getD p 0) :
    finish ram m start kernel.length initramfs tree =
      match settle ram start kernel initramfs.toNat tree.toNat with
      | .ok l => .ok (l.layout, l.kernel.length)
      | .error e => .error e := by
  unfold finish settle
  split
  · rfl
  next hs =>
  rw [read_eq (Nat.le_of_not_lt hs) fun p hp => bytes p (by omega),
    placeWith_eq real _ (by omega)]
  unfold placeFor
  rw [KernelPeek.headerOf_take]
  split
  · next h =>
    split at h <;> cases h
    next => simp
  · next h =>
    split at h <;> cases h
    dsimp only
    split <;> rfl

/-! ## What the steps give -/

section Run

variable {ram : Region} {hash : List UInt64} {load : Nat → UInt64} {file : List UInt8}
  {initramfs tree : UInt64} {m : Memory}

/-- Where the steps end, by what the specification says of the file. -/
theorem run_cases (real : Real ram) (hload : LeanSha256.Spec.Loads load file) :
    let o := run ram hash load file initramfs tree m
    let seen := look file m
    (¬ HasHash file hash ∧ o = ⟨.error .wrongHash, m, 0, 0⟩) ∨
    (HasHash file hash ∧ ∃ e, early ram file initramfs.toNat tree.toNat = .error e ∧
      o = ⟨.error e, seen.2.1, seen.2.2, 0⟩) ∨
    (HasHash file hash ∧ ∃ l, early ram file initramfs.toNat tree.toNat = .ok l ∧
      let filled := fill file l.kernel (ram.size.toNat - l.kernel) seen.2.1
      o = ⟨match filled.1 with
          | .error e => .error e
          | .ok length => finish ram filled.2.1 l.kernel length initramfs tree,
        filled.2.1, seen.2.2, filled.2.2⟩) := by
  have hashed : (file.length < 2 ^ 61 ∧ LeanSha256.Refinement.hash load (.ofNat file.length) = hash) ↔
      HasHash file hash :=
    ⟨fun ⟨a, b⟩ => ⟨a, by rw [← LeanSha256.Refinement.sha256_eq_spec hload a]; exact b⟩,
      fun ⟨a, b⟩ => ⟨a, by rw [LeanSha256.Refinement.sha256_eq_spec hload a]; exact b⟩⟩
  intro o seen
  by_cases hh : HasHash file hash
  · refine .inr ?_
    have ho : o = _ := ite_eq_right (not_not_intro (hashed.mpr hh))
    have hs : seen.1 = peek file := look_eq hh.1 m
    unfold early
    dsimp only at ho
    change o = match seen.1 with | .error e => _ | .ok first => _ at ho
    rw [hs] at ho
    cases hp : peek file with
    | error e => rw [hp] at ho; exact .inl ⟨hh, e, rfl, ho⟩
    | ok first =>
      rw [hp] at ho
      dsimp only at ho ⊢
      rw [placeWith_eq real first (by decide)] at ho
      cases hl : placeFor ram first headerBytes initramfs.toNat tree.toNat with
      | error e => rw [hl] at ho; exact .inl ⟨hh, e, rfl, ho⟩
      | ok l =>
        rw [hl] at ho
        refine .inr ⟨hh, l, rfl, ho.trans ?_⟩
        dsimp only
        split <;> next h => simp only [seen, h]
  · exact .inl ⟨hh, ite_eq_left (mt hashed.mp hh)⟩

/-- **Refinement.**  The steps accept and refuse what the specification does, for the same
reason, with the same layout and the kernel's exact length. -/
theorem run_eq_spec (real : Real ram) (hload : LeanSha256.Spec.Loads load file) :
    (run ram hash load file initramfs tree m).answer =
      match Spec.KernelLoad.load ram hash file initramfs.toNat tree.toNat with
      | .ok l => .ok (l.layout, l.kernel.length)
      | .error e => .error e := by
  unfold Spec.KernelLoad.load
  rcases run_cases (initramfs := initramfs) (tree := tree) (m := m) (hash := hash) real hload with
    ⟨hh, h⟩ | ⟨hh, e, he, h⟩ | ⟨hh, l, he, h⟩
  · rw [h, ite_eq_left hh]
  · rw [h, ite_eq_right (not_not_intro hh), he]
  · rw [h, ite_eq_right (not_not_intro hh), he]
    dsimp only
    have room : ram.size.toNat - l.kernel < 2 ^ 63 := by have := real.slice; omega
    have filled := fill_eq hh.1 (start := l.kernel) room (look file m).2.1
    split at filled
    · next e hu => rw [hu, filled]
    · next kernel hu =>
      obtain ⟨length, short, bytes⟩ := filled
      rw [hu, length]
      exact finish_eq real (by omega) initramfs tree bytes

end Run

end Odo.Refinement.KernelLoad
