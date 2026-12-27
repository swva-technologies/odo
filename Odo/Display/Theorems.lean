-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Display.Refinement
import Odo.VirtioGpu.Theorems

/-!
# The display device: theorems

`copy_in_bounds` says that whatever a guest asks for, what is copied comes from the memory that
it attached to the picture and goes to that picture's bytes in the picture's own slot.
`copy_bounded` and `copy_rounds` bound the work by the size of a slot, and `create_iff` says
that nothing but a machine's own pictures keeps it from making another.
-/

namespace Odo.Spec.Display

open Odo.Spec.VirtioGpu (Command Queue Rectangle Format)

/-! ## The guest's memory -/

/-- A byte that is found is in its piece, after those of the pieces before it. -/
theorem find_some {pieces : List Nat} {i k j : Nat} (h : find pieces i = some (k, j)) :
    ∃ length, pieces[k]? = some length ∧ j < length ∧ (pieces.take k).sum + j = i := by
  induction pieces generalizing i k with
  | nil => cases h
  | cons length rest ih =>
    simp only [find] at h
    split at h
    · cases h; exact ⟨length, by simp, by assumption, by simp⟩
    · obtain ⟨⟨k', j'⟩, h', e⟩ := Option.map_eq_some_iff.mp h
      cases e
      obtain ⟨n, h1, h2, h3⟩ := ih h'
      exact ⟨n, by simpa using h1, h2, by simp only [List.take_succ_cons, List.sum_cons]; omega⟩

/-- Every byte below the pieces' sum is found. -/
theorem find_isSome {pieces : List Nat} {i : Nat} (h : i < pieces.sum) :
    ∃ f, find pieces i = some f := by
  induction pieces generalizing i with
  | nil => simp at h
  | cons length rest ih =>
    simp only [find]
    split
    · exact ⟨_, rfl⟩
    · rw [List.sum_cons] at h
      obtain ⟨f, hf⟩ := ih (i := i - length) (by omega)
      exact ⟨(f.1 + 1, f.2), by rw [hf]; rfl⟩

/-! ## A copy -/

/-- A row of a part is within the picture. -/
private theorem row_le {p : Picture} {part : Rectangle} (h : p.Has part) {row i : Nat}
    (hr : row < part.height) (hi : i < part.width * pixel) :
    (part.y + row) * p.line + part.x * pixel + i < p.size := by
  have e : (part.y + row) * p.line + p.line ≤ p.size := by
    rw [← Nat.succ_mul, Picture.size, Nat.mul_comm p.line]
    exact Nat.mul_le_mul_right _ (by have := h.2; omega)
  have x : part.x * pixel + part.width * pixel ≤ p.line := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ h.1
  omega

/-- What is copied for a part is its bytes: row by row, each from its place in the guest's memory
for the picture to its place in the slot. -/
theorem mem_moves {p : Picture} {part : Rectangle} {offset : Nat} {m : Move} :
    m ∈ p.moves part offset ↔ ∃ row < part.height, ∃ i < part.width * pixel,
      p.move? (offset + row * p.line + i) ((part.y + row) * p.line + part.x * pixel + i) =
        some m := by
  simp only [Picture.moves, List.mem_flatMap, List.mem_filterMap, List.mem_range]

/-- Where a byte that is copied comes from, and that it stays within the picture. -/
theorem move_in_bounds {p : Picture} {part : Rectangle} {offset : Nat} {m : Move}
    (h : p.Has part) (hm : m ∈ p.moves part offset) :
    (∃ length, p.pieces[m.piece]? = some length ∧ m.from < length) ∧ m.to < p.size := by
  obtain ⟨row, hr, i, hi, e⟩ := mem_moves.mp hm
  obtain ⟨⟨k, j⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨n, h1, h2, _⟩ := find_some hf
  exact ⟨⟨n, h1, h2⟩, row_le h hr hi⟩

private theorem length_filterMap {α β : Type} {f : α → Option β} : ∀ {l : List α},
    (∀ a ∈ l, ∃ b, f a = some b) → (l.filterMap f).length = l.length
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a (.head _)
    rw [List.filterMap_cons_some hb, List.length_cons, List.length_cons,
      length_filterMap fun c hc => h c (.tail _ hc)]

/-- No byte of a part is left out: if the guest's memory for the picture has all of them, as many
are copied as the part has. -/
theorem length_moves {p : Picture} {part : Rectangle} {offset : Nat}
    (h : p.sourceEnd part offset ≤ p.pieces.sum) :
    (p.moves part offset).length = part.height * (part.width * pixel) := by
  have rows : ∀ l : List Nat, (∀ row ∈ l, row < part.height) →
      (l.flatMap fun row => (List.range (part.width * pixel)).filterMap fun i =>
        p.move? (offset + row * p.line + i)
          ((part.y + row) * p.line + part.x * pixel + i)).length =
        l.length * (part.width * pixel) := by
    intro l
    induction l with
    | nil => simp
    | cons row l ih =>
      intro hl
      rw [List.flatMap_cons, List.length_append, ih fun r hr => hl r (.tail _ hr),
        List.length_cons, Nat.succ_mul, Nat.add_comm, length_filterMap, List.length_range]
      intro i hi
      have hr := hl row (.head _)
      have := List.mem_range.mp hi
      have hm : row * p.line ≤ (part.height - 1) * p.line := Nat.mul_le_mul_right _ (by omega)
      unfold Picture.sourceEnd at h
      obtain ⟨f, hf⟩ := find_isSome (pieces := p.pieces) (i := offset + row * p.line + i) (by omega)
      exact ⟨_, by rw [Picture.move?, hf]; rfl⟩
  exact (rows (List.range part.height) fun _ => List.mem_range.mp).trans (by rw [List.length_range])

/-- A part of a picture has no more bytes than the picture. -/
theorem part_le {p : Picture} {part : Rectangle} (h : p.Has part) :
    part.height * (part.width * pixel) ≤ p.size := by
  rw [Picture.size, Nat.mul_comm p.line]
  exact Nat.mul_le_mul (by have := h.2; omega)
    (Nat.mul_le_mul_right _ (by have := h.1; omega))

/-! ## The device -/

/-- The picture with a number is in the slot that is found for it. -/
theorem picture?_some {d : Device} {number slot : Nat} {p : Picture}
    (h : d.picture? number = some (slot, p)) :
    d.slots[slot]? = some (some p) ∧ p.number = number := by
  simp only [Device.picture?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨s, h1, q, h2, r, h3, rfl, rfl⟩ := h
  subst h3
  refine ⟨h2, ?_⟩
  obtain ⟨hs, hn, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h1
  rw [List.getElem?_eq_getElem hs, Option.some.injEq] at h2
  simpa [h2] using hn

/-- There is no picture with a number that is not found. -/
theorem picture?_none {d : Device} {number : Nat} (h : d.picture? number = none) :
    ∀ p, some p ∈ d.slots → p.number ≠ number := by
  intro p hp hn
  unfold Device.picture? Device.slot? at h
  cases hs : d.slots.findIdx? (fun s => s.any (·.number == number)) with
  | none =>
    have := List.findIdx?_eq_none_iff.mp hs _ hp
    simp [hn] at this
  | some s =>
    obtain ⟨hl, hq, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hs
    cases e : d.slots[s] with
    | none => simp [e] at hq
    | some q => simp [hs, List.getElem?_eq_getElem hl, e] at h

/-- A device begins well. -/
theorem kept_new (limits : Limits) : (Device.new limits).Kept where
  slots := by simp [Device.new]
  fits p h := by simp [Device.new, List.mem_replicate] at h
  pieces p h := by simp [Device.new, List.mem_replicate] at h
  once i j p q h := by
    have := List.mem_of_getElem? h
    simp [Device.new, List.mem_replicate] at this
  shown s h := by simp [Device.new] at h
  image i h := by simp [Device.new] at h

/-- A picture in one slot is changed, and keeps its number and its size. -/
private theorem Device.Kept.change {d : Device} (k : d.Kept) {slot : Nat} {p : Picture}
    (hs : d.slots[slot]? = some (some p)) (pieces : List Nat)
    (hp : pieces.length ≤ d.limits.pieces) :
    Device.Kept { d with slots := d.slots.set slot (some { p with pieces }) } := by
  have hl : slot < d.slots.length := (List.getElem?_eq_some_iff.mp hs).1
  -- Each picture afterwards was there before, but for its pieces.
  have was : ∀ (i : Nat) (q : Picture),
      (d.slots.set slot (some { p with pieces }))[i]? = some (some q) →
      ∃ q', d.slots[i]? = some (some q') ∧ q'.number = q.number ∧ q'.size = q.size ∧
        q.pieces.length ≤ d.limits.pieces := by
    intro i q h
    rw [List.getElem?_set] at h
    split at h
    · rename_i e; subst e
      cases h; exact ⟨p, hs, rfl, rfl, hp⟩
    · exact ⟨q, h, rfl, rfl, k.pieces q (List.mem_of_getElem? h)⟩
  have still : ∀ (i : Nat) (q : Picture), d.slots[i]? = some (some q) →
      ∃ q', (d.slots.set slot (some { p with pieces }))[i]? = some (some q') ∧
        q'.width = q.width ∧ q'.height = q.height := by
    intro i q h
    rw [List.getElem?_set]
    split
    · rename_i e; subst e
      rw [hs] at h; cases h
      exact ⟨{ p with pieces }, rfl, rfl, rfl⟩
    · exact ⟨q, h, rfl, rfl⟩
  refine ⟨by simp [k.slots], fun q h => ?_, fun q h => ?_, fun i j a b ha hb e => ?_,
    fun s h => ?_, fun i h => ?_⟩
  · obtain ⟨i, h⟩ := List.mem_iff_getElem?.mp h
    obtain ⟨q', h1, _, h3, _⟩ := was i q h
    rw [← h3]; exact k.fits q' (List.mem_of_getElem? h1)
  · obtain ⟨i, h⟩ := List.mem_iff_getElem?.mp h
    exact (was i q h).elim fun _ h => h.2.2.2
  · obtain ⟨a', a1, a2, _⟩ := was i a ha
    obtain ⟨b', b1, b2, _⟩ := was j b hb
    exact k.once i j a' b' a1 b1 (by omega)
  · obtain ⟨q, h1, h2⟩ := k.shown s h
    obtain ⟨q', h3, h4, h5⟩ := still _ q h1
    exact ⟨q', h3, by unfold Picture.Has at *; rw [h4, h5]; exact h2⟩
  · obtain ⟨q, h1⟩ := k.image i h
    obtain ⟨q', h3, _⟩ := still _ q h1
    exact ⟨q', h3⟩

/-- A slot is emptied. -/
private theorem Device.Kept.forget {d : Device} (k : d.Kept) (slot : Nat) :
    (d.forget slot).Kept := by
  have was : ∀ (i : Nat) (q : Picture), (d.slots.set slot none)[i]? = some (some q) →
      d.slots[i]? = some (some q) := by
    intro i q h
    rw [List.getElem?_set] at h
    split at h
    · split at h <;> simp at h
    · exact h
  have still : ∀ (i : Nat) (q : Picture), i ≠ slot → d.slots[i]? = some (some q) →
      (d.slots.set slot none)[i]? = some (some q) := by
    intro i q hi h
    rw [List.getElem?_set_ne (Ne.symm hi)]; exact h
  refine ⟨by simp [Device.forget, k.slots], fun q h => ?_, fun q h => ?_,
    fun i j a b ha hb e => ?_, fun s h => ?_, fun i h => ?_⟩
  · obtain ⟨i, h⟩ := List.mem_iff_getElem?.mp h
    exact k.fits q (List.mem_of_getElem? (was i q h))
  · obtain ⟨i, h⟩ := List.mem_iff_getElem?.mp h
    exact k.pieces q (List.mem_of_getElem? (was i q h))
  · exact k.once i j a b (was i a ha) (was j b hb) e
  · obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.mp h
    obtain ⟨q, h3, h4⟩ := k.shown s h1
    exact ⟨q, still _ q (by simpa using h2) h3, h4⟩
  · obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.mp h
    obtain ⟨q, h3⟩ := k.image i h1
    exact ⟨q, still _ q (by simpa using h2) h3⟩

/-- A picture that fits is put in an empty slot. -/
private theorem Device.Kept.add {d : Device} (k : d.Kept) {slot : Nat} {p : Picture}
    (hs : d.slots[slot]? = some none) (hn : ∀ q, some q ∈ d.slots → q.number ≠ p.number)
    (hf : p.size ≤ d.limits.room) (hp : p.pieces = []) :
    Device.Kept { d with slots := d.slots.set slot (some p) } := by
  have was : ∀ (i : Nat) (q : Picture), (d.slots.set slot (some p))[i]? = some (some q) →
      (i = slot ∧ q = p) ∨ d.slots[i]? = some (some q) := by
    intro i q h
    rw [List.getElem?_set] at h
    split at h
    · split at h
      · cases h; exact .inl ⟨by omega, rfl⟩
      · cases h
    · exact .inr h
  have still : ∀ (i : Nat) (q : Picture), d.slots[i]? = some (some q) →
      (d.slots.set slot (some p))[i]? = some (some q) := by
    intro i q h
    rw [List.getElem?_set_ne (fun e => by rw [← e, hs] at h; cases h)]; exact h
  refine ⟨by simp [k.slots], fun q h => ?_, fun q h => ?_, fun i j a b ha hb e => ?_,
    fun s h => ?_, fun i h => ?_⟩
  · obtain ⟨i, h⟩ := List.mem_iff_getElem?.mp h
    rcases was i q h with ⟨_, rfl⟩ | h
    · exact hf
    · exact k.fits q (List.mem_of_getElem? h)
  · obtain ⟨i, h⟩ := List.mem_iff_getElem?.mp h
    rcases was i q h with ⟨_, rfl⟩ | h
    · rw [hp]; exact Nat.zero_le _
    · exact k.pieces q (List.mem_of_getElem? h)
  · rcases was i a ha with ⟨h1, h2⟩ | h1 <;> rcases was j b hb with ⟨h3, h4⟩ | h3
    · omega
    · subst h2; exact absurd e.symm (hn b (List.mem_of_getElem? h3))
    · subst h4; exact absurd e (hn a (List.mem_of_getElem? h1))
    · exact k.once i j a b h1 h3 e
  · obtain ⟨q, h1, h2⟩ := k.shown s h
    exact ⟨q, still _ q h1, h2⟩
  · obtain ⟨q, h1⟩ := k.image i h
    exact ⟨q, still _ q h1⟩

/-- The first empty slot is one. -/
private theorem empty_slot {slots : List (Option Picture)} {slot : Nat}
    (h : slots.findIdx? (·.isNone) = some slot) : slots[slot]? = some none := by
  obtain ⟨hs, hn, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  rw [List.getElem?_eq_getElem hs]
  simpa using hn

/-- Every command leaves the device well.  `pieces`, if there are any, are as many as the guest
said. -/
theorem Device.Kept.run {d : Device} (k : d.Kept) (c : Command) (pieces : Option (List Nat))
    (hp : ∀ number count l, c = .attach number count → pieces = some l → l.length = count) :
    (d.run c pieces).device.Kept := by
  have same : ∀ (pointer : Pointer) (_ : ∀ i, pointer.image = some i →
      ∃ p, d.slots[i.1]? = some (some p)), Device.Kept { d with pointer } :=
    fun _ h => ⟨k.slots, k.fits, k.pieces, k.once, k.shown, h⟩
  cases c with
  | screenSize => exact k
  | create number format width height =>
    simp only [Device.run, Device.create]
    split
    · exact k
    rename_i h1
    split
    · exact k
    rename_i h2
    split
    · exact k
    · rename_i slot h3
      refine k.add (empty_slot h3) ?_ (by omega) rfl
      exact picture?_none (by simpa using h1)
  | forget number =>
    simp only [Device.run]; split
    · exact k
    · exact k.forget _
  | «show» part number =>
    simp only [Device.run]; split
    · exact k
    rename_i slot p h
    split
    · rename_i hh
      refine ⟨k.slots, k.fits, k.pieces, k.once, fun s hs => ?_, k.image⟩
      cases hs; exact ⟨p, (picture?_some h).1, hh⟩
    · exact k
  | blank => exact ⟨k.slots, k.fits, k.pieces, k.once, fun _ h => (by cases h), k.image⟩
  | refresh part number =>
    simp only [Device.run]; split
    · exact k
    split <;> exact k
  | copy part offset number =>
    simp only [Device.run]; split
    · exact k
    split <;> exact k
  | attach number count =>
    simp only [Device.run]; split
    · exact k
    rename_i slot p h
    simp only [Device.attach]
    split
    · exact k
    split
    · exact k
    split
    · exact k
    · refine k.change (picture?_some h).1 _ ?_
      rename_i l
      rw [hp number count l rfl rfl]; omega
  | detach number =>
    simp only [Device.run]; split
    · exact k
    · rename_i h; exact k.change (picture?_some h).1 [] (Nat.zero_le _)
  | pointer x y number hotX hotY =>
    simp only [Device.run]; split
    · exact same _ fun _ h => by cases h
    split
    · exact k
    · rename_i h
      exact same _ fun i hi => by cases hi; exact ⟨_, (picture?_some h).1⟩
  | movePointer x y => exact same _ k.image

/-- So does every command as it came. -/
theorem Device.Kept.take {d : Device} (k : d.Kept) (queue : Queue) (bytes : List UInt8)
    (pieces : Option (List Nat)) (hp : ∀ number count l,
      VirtioGpu.parse queue bytes = .ok (.attach number count) → pieces = some l → l.length = count) :
    (d.take queue bytes pieces).device.Kept := by
  unfold Device.take
  split
  · exact k
  · rename_i c h
    exact k.run c pieces fun number count l e => hp number count l (e ▸ h)

/-- What is copied, for any command as it came, stays in bounds: each byte comes from a piece of
memory that the guest attached to a picture, and goes to one of that picture's bytes, in the
picture's own slot. -/
theorem copy_in_bounds {d : Device} (k : d.Kept) {queue : Queue} {bytes : List UInt8}
    {pieces : Option (List Nat)} {slot : Nat} {moves : List Move}
    (h : (d.take queue bytes pieces).copied = some (slot, moves)) :
    slot < d.limits.slots ∧ ∃ p, d.slots[slot]? = some (some p) ∧ p.size ≤ d.limits.room ∧
      moves.length ≤ p.size ∧
      ∀ m ∈ moves, (∃ length, p.pieces[m.piece]? = some length ∧ m.from < length) ∧
        m.to < p.size := by
  unfold Device.take at h
  split at h
  · cases h
  rename_i c _
  cases c <;> simp only [Device.run, Device.create, Device.attach] at h
  case copy part offset number =>
    split at h
    · cases h
    rename_i s p hp
    split at h
    · rename_i hc
      cases h
      have hs := (picture?_some hp).1
      refine ⟨by rw [← k.slots]; exact (List.getElem?_eq_some_iff.mp hs).1, p, hs,
        k.fits p (List.mem_of_getElem? hs), ?_, fun m hm => move_in_bounds hc.1 hm⟩
      rw [length_moves hc.2]; exact part_le hc.1
    · cases h
  all_goals (repeat' split at h) <;> cases h

/-- A copy changes the bytes of one slot and nothing else of the device. -/
theorem copy_changes_nothing {d : Device} {queue : Queue} {bytes : List UInt8}
    {pieces : Option (List Nat)} (h : (d.take queue bytes pieces).copied ≠ none) :
    (d.take queue bytes pieces).device = d := by
  unfold Device.take at h ⊢
  split at h
  · rfl
  rename_i c _
  cases c <;> simp only [Device.run, Device.create, Device.attach] at h ⊢
  all_goals (repeat' split at h) <;> first | (exact absurd rfl h) | simp_all

/-- No command changes what the device was given, so none gives a guest more slots or larger
ones. -/
theorem limits_stay (d : Device) (c : Command) (pieces : Option (List Nat)) :
    (d.run c pieces).device.limits = d.limits := by
  cases c <;> simp only [Device.run, Device.create, Device.attach] <;> (repeat' split) <;> rfl

/-- What keeps a guest from making a picture: it has one with that number, the picture is
larger than a slot, or its own pictures take every slot it was given. -/
theorem create_iff {d : Device} (number : Nat) (format : Format) (width height : Nat)
    (pieces : Option (List Nat)) :
    (d.run (.create number format width height) pieces).answer = .done ↔
      (∀ p, some p ∈ d.slots → p.number ≠ number) ∧ width * pixel * height ≤ d.limits.room ∧
        none ∈ d.slots := by
  have number' : (d.picture? number).isSome = false ↔ ∀ p, some p ∈ d.slots → p.number ≠ number := by
    constructor
    · intro h; exact picture?_none (by simpa using h)
    · intro h
      cases e : d.picture? number with
      | none => rfl
      | some f => exact absurd (picture?_some e).2 (h _ (List.mem_of_getElem? (picture?_some e).1))
  have empty : d.slots.findIdx? (·.isNone) = none ↔ none ∉ d.slots := by
    rw [List.findIdx?_eq_none_iff]
    constructor
    · intro h hn; simpa using h _ hn
    · intro h s hs
      cases s with
      | none => exact absurd hs h
      | some => rfl
  rw [← number']
  simp only [Device.run, Device.create, Picture.size, Picture.line]
  by_cases h1 : (d.picture? number).isSome
  · simp [h1]
  by_cases h2 : d.limits.room < width * pixel * height
  · simp [h1, h2]; omega
  cases e : d.slots.findIdx? (·.isNone) with
  | none => simp [h1, h2, empty.mp e]
  | some slot =>
    have : none ∈ d.slots := List.mem_of_getElem? (empty_slot e)
    simp [h1, h2, this]; omega

end Odo.Spec.Display

namespace Odo.Refinement.Display

open Odo.Spec.Display

/-- A copy takes at most as many runs as it was given rounds, whatever the guest wrote: one for
each line of the part and each piece of the picture's memory, which are bounded by the slot. -/
theorem copy_rounds {rounds : Nat} {size corner extent offset : UInt64} {pieces : List UInt64}
    {runs : List Run} (h : copy rounds size corner extent offset pieces = some runs) :
    runs.length ≤ rounds := by
  unfold copy at h
  simp only at h
  split at h
  · cases h
  · cases h; exact loop_length _ _ _ _ _ _ _ _ _ _ _

end Odo.Refinement.Display
