-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Extent.Refinement
import Odo.Manifest.Theorems
import Odo.VirtioDevice.Theorems

/-!
# A disk that several machines share: theorems
-/

namespace Odo.Spec.Extent

/-! ## One disk -/

/-- A disk has the sectors below its capacity. -/
theorem find_isSome (extents : List Extent) (sector : Nat) :
    (find extents sector).isSome ↔ sector < capacity extents := by
  induction extents generalizing sector with
  | nil => simp [find, capacity]
  | cons e rest ih =>
    have sum : capacity (e :: rest) = e.count + capacity rest := by simp [capacity]
    unfold find
    split
    · simp only [Option.isSome_some, true_iff]; omega
    · rw [ih, sum]; omega

/-- What is found is one of the extents, and has so many sectors. -/
theorem find_mem {extents : List Extent} {sector : Nat} {e : Extent} {n : Nat}
    (h : find extents sector = some (e, n)) : e ∈ extents ∧ n < e.count := by
  induction extents generalizing sector with
  | nil => cases h
  | cons x rest ih =>
    unfold find at h
    split at h
    · cases h; exact ⟨.head _, ‹_›⟩
    · exact ⟨.tail _ (ih h).1, (ih h).2⟩

/-- Two sectors of a disk are of two extents, or two of one. -/
theorem find_ne {extents : List Extent} (h : extents.Pairwise Extent.Apart) {a b : Nat}
    (hab : a ≠ b) {x y : Extent} {p q : Nat} (ha : find extents a = some (x, p))
    (hb : find extents b = some (y, q)) : x.Apart y ∨ (x = y ∧ p ≠ q) := by
  induction extents generalizing a b with
  | nil => cases ha
  | cons e rest ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    unfold find at ha hb
    split at ha <;> split at hb
    · cases ha; cases hb; exact .inr ⟨rfl, hab⟩
    · cases ha; exact .inl (h1 y (find_mem hb).1)
    · cases hb
      refine .inl fun place => ?_
      have := h1 x (find_mem ha).1 place
      grind
    · exact ih h2 (by omega) ha hb

/-- **A disk has the sectors below its capacity** and no others. -/
theorem locate_isSome (changed : Bool) (extents : List Extent) (sector : Nat) :
    (locate false changed extents sector).isSome ↔ sector < capacity extents := by
  rw [← find_isSome]
  unfold locate
  cases find extents sector with
  | none => rfl
  | some x => obtain ⟨⟨f, c, a⟩, n⟩ := x; cases a <;> simp [Extent.place]

/-- What is read is in the extent or in its changes. -/
theorem place_read {e : Extent} {changed : Bool} {n place : Nat} (hn : n < e.count)
    (h : e.place false changed n = some place) : e.Has place ∨ e.Writes place := by
  obtain ⟨f, c, a⟩ := e
  cases a <;> cases changed <;>
    simp [Extent.place, Extent.Has, Extent.Writes] at * <;> omega

/-- What is written is where the extent says. -/
theorem place_write {e : Extent} {changed : Bool} {n place : Nat} (hn : n < e.count)
    (h : e.place true changed n = some place) : e.Writes place := by
  obtain ⟨f, c, a⟩ := e
  cases a <;> simp [Extent.place, Extent.Has, Extent.Writes] at * <;> omega

/-- **What is read is in an extent or in its changes.** -/
theorem locate_in {extents : List Extent} {changed : Bool} {sector place : Nat}
    (h : locate false changed extents sector = some place) :
    ∃ e ∈ extents, e.Has place ∨ e.Writes place := by
  unfold locate at h
  obtain ⟨⟨e, n⟩, he, hp⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨e, (find_mem he).1, place_read (find_mem he).2 hp⟩

/-- **What is written is where an extent says.** -/
theorem locate_write {extents : List Extent} {changed : Bool} {sector place : Nat}
    (h : locate true changed extents sector = some place) : ∃ e ∈ extents, e.Writes place := by
  unfold locate at h
  obtain ⟨⟨e, n⟩, he, hp⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨e, (find_mem he).1, place_write (find_mem he).2 hp⟩

/-- **A sector that is written is where no other sector of the disk is.** -/
theorem locate_inj {extents : List Extent} (h : extents.Pairwise Extent.Apart)
    (hk : ∀ e ∈ extents, e.Kept) {a b place : Nat} {changed other : Bool} (hab : a ≠ b)
    (ha : locate true changed extents a = some place) :
    locate false other extents b ≠ some place := by
  intro hb
  unfold locate at ha hb
  obtain ⟨⟨x, p⟩, hx, ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨⟨y, q⟩, hy, hb⟩ := Option.bind_eq_some_iff.mp hb
  rcases find_ne h hab hx hy with hd | ⟨rfl, hne⟩
  · have hw := ((hd place).1 (place_write (find_mem hx).2 ha))
    exact (place_read (find_mem hy).2 hb).elim hw.1 hw.2
  · have hw := place_write (find_mem hx).2 ha
    have hn := (find_mem hy).2
    have keep := hk x (find_mem hx).1
    obtain ⟨f, c, access⟩ := x
    cases access with
    | written => simp [Extent.place] at ha hb; omega
    | readOnly => cases ha
    | fresh changes =>
      cases other with
      | true => simp [Extent.place] at ha hb; omega
      | false =>
        refine keep (by simp) place hw ?_
        dsimp only at hn
        simp [Extent.place, Extent.Has] at hb ⊢; omega

/-- What was changed is found where it was written. -/
theorem locate_changed {extents : List Extent} {sector place : Nat}
    (h : locate true false extents sector = some place) :
    locate false true extents sector = some place := by
  unfold locate at *
  obtain ⟨⟨⟨f, c, a⟩, n⟩, he, hp⟩ := Option.bind_eq_some_iff.mp h
  rw [he]
  cases a <;> simp_all [Extent.place]

/-- What cannot be written is found where it was, changed or not. -/
theorem locate_unwritten {extents : List Extent} {sector : Nat}
    (h : locate true false extents sector = none) (a b : Bool) :
    locate false a extents sector = locate false b extents sector := by
  unfold locate at *
  cases he : find extents sector with
  | none => rfl
  | some x =>
    obtain ⟨⟨f, c, access⟩, n⟩ := x
    rw [he] at h
    cases access <;> simp_all [Extent.place]

/-- **It is a disk**: a sector holds what was last written there, and writing one leaves the others
as they were.  A write to a sector that is only read changes nothing. -/
theorem fetch_store {α : Type} {extents : List Extent} (h : extents.Pairwise Extent.Apart)
    (hk : ∀ e ∈ extents, e.Kept) (content : Content α) (changed : Nat → Bool) (a b : Nat)
    (value : α) :
    fetch extents (store extents content a value) (also changed a) b =
      if a = b ∧ (locate true false extents a).isSome then some value
      else fetch extents content changed b := by
  unfold fetch store also
  cases ha : locate true false extents a with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, and_false, ite_false]
    by_cases hab : b = a
    · subst hab; rw [locate_unwritten ha (b == b || changed b) (changed b)]
    · rw [show (b == a || changed b) = changed b by simp [hab]]
  | some place =>
    by_cases hab : a = b
    · subst hab; simp [locate_changed ha]
    · have hb : (b == a || changed b) = changed b := by simp [Ne.symm hab]
      rw [hb]
      cases hl : locate false (changed b) extents b with
      | none => simp [hab]
      | some other =>
        have : other ≠ place := by rintro rfl; exact locate_inj h hk hab ha hl
        simp [hab, this]

/-- Writes to one disk do not change a sector of the real one that no extent of it writes. -/
theorem store_elsewhere {α : Type} {mine : List Extent} {place : Nat}
    (h : ∀ a ∈ mine, ¬ a.Writes place) (content : Content α) (sector : Nat) (value : α) :
    store mine content sector value place = content place := by
  unfold store
  cases ha : locate true false mine sector with
  | none => rfl
  | some other =>
    obtain ⟨a, ma, pa⟩ := locate_write ha
    have : place ≠ other := by rintro rfl; exact h a ma pa
    simp [this]

/-- Being apart has no order. -/
theorem Extent.Apart.symm {a b : Extent} (h : a.Apart b) : b.Apart a := by
  intro place; have := h place; grind

/-! ## The disks of a system -/

open Odo.Spec.Manifest (Manifest)

/-- What a row says is written is what its extent does. -/
theorem writes_iff (e : Manifest.Extent) (place : Nat) :
    (ofRow e).Writes place ↔ e.written.1 ≤ place ∧ place < e.written.2 := by
  unfold ofRow Manifest.Extent.written Extent.Writes Extent.Has Manifest.Extent.endSector
  by_cases h0 : e.access = 0
  · simp [h0]
  · by_cases h2 : e.access = 2
    · simp [h2]
    · simp [h0, h2]

/-- A row has the sectors that its extent does. -/
theorem has_iff (e : Manifest.Extent) (place : Nat) :
    (ofRow e).Has place ↔ e.first.toNat ≤ place ∧ place < e.endSector := Iff.rfl

/-- Two rows of one disk that are apart are two extents that are. -/
theorem apart_ofRow {a b : Manifest.Extent} (h : a.Apart b) (hd : a.disk = b.disk) :
    (ofRow a).Apart (ofRow b) := by
  obtain ⟨h1, h2, h3⟩ := h hd
  intro place
  simp only [writes_iff, has_iff]
  unfold Manifest.Disjoint at h1 h2 h3
  simp only at h1 h2 h3
  omega

/-- A row whose changes are kept elsewhere is such an extent. -/
theorem kept_ofRow {e : Manifest.Extent} (h : e.Kept) : (ofRow e).Kept := by
  intro ha place hw
  by_cases h2 : e.access = 2
  · have := h h2
    rw [writes_iff] at hw; rw [has_iff]
    unfold Manifest.Disjoint at this; simp only at this; omega
  · by_cases h0 : e.access = 0
    · simp [ofRow, h0] at ha
    · simp [ofRow, h0, h2, Extent.Writes] at hw

/-- An extent of a machine's disk is a row that names the two. -/
theorem mem_ofManifest {m : Manifest} {i : Nat} {use : UInt64} {e : Extent}
    (h : e ∈ ofManifest m i use) :
    ∃ row ∈ m.extents, row.machine.toNat = i ∧ row.use = use ∧ ofRow row = e := by
  obtain ⟨row, hr, rfl⟩ := List.mem_map.mp h
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hr
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  exact ⟨row, h1, h2.1, h2.2, rfl⟩

/-- Two rows of one disk are apart, unless they are the same. -/
theorem rows_apart {m : Manifest} (w : m.WellFormed) {a b : Manifest.Extent}
    (ha : a ∈ m.extents) (hb : b ∈ m.extents) (hm : a ≠ b) (hd : a.disk = b.disk) :
    (ofRow a).Apart (ofRow b) := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hb
  have hne : i ≠ j := by rintro rfl; rw [hi] at hj; cases hj; simp at hm
  rcases Manifest.pairwise_ne w.extentsApart hi hj hne with h | h
  · exact apart_ofRow h hd
  · exact Extent.Apart.symm (apart_ofRow h hd.symm)

/-- **The extents of a machine's disk are apart**, so it is one (`fetch_store`). -/
theorem own_apart {m : Manifest} (w : m.WellFormed) (i : Nat) (use : UInt64) :
    (ofManifest m i use).Pairwise Extent.Apart := by
  unfold ofManifest Manifest.Manifest.extentsOf
  rw [List.pairwise_map]
  have both := (List.pairwise_and_iff.mpr ⟨w.oneDisk, w.extentsApart⟩).filter
    (fun e : Manifest.Extent => e.machine.toNat == i && e.use == use)
  refine both.imp_of_mem fun {a b} ha hb h => apart_ofRow h.2 ?_
  have h1 := (List.mem_filter.mp ha).2
  have h2 := (List.mem_filter.mp hb).2
  simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
  exact h.1 (UInt64.toNat_inj.mp (h1.1.trans h2.1.symm)) (h1.2.trans h2.2.symm)

/-- What a machine changes is kept outside the extents that it changes. -/
theorem own_kept {m : Manifest} (w : m.WellFormed) (i : Nat) (use : UInt64) :
    ∀ e ∈ ofManifest m i use, e.Kept := by
  intro e he
  obtain ⟨row, hr, _, _, rfl⟩ := mem_ofManifest he
  obtain ⟨_, _, _, _, _, _, _, hk, _⟩ := w.extents row hr
  exact kept_ofRow hk

/-- **No request leaves its machine's extents.**  Whatever a guest puts in a request, each sector of
the real disk that is read or written for it is in an extent that the manifest gives that machine
for that disk or in the changes of one, and is one that the real disk has.  None is written that is
only read. -/
theorem clientSector_in_extent {m : Manifest} (w : m.WellFormed) (i : Nat) (use : UInt64)
    {bytes : List UInt8} {readable writable first length : Nat}
    (h : VirtioDevice.blockAction (capacity (ofManifest m i use)) bytes readable writable =
        .read first length ∨
      VirtioDevice.blockAction (capacity (ofManifest m i use)) bytes readable writable =
        .write first length) {n : Nat} (hn : n < length / 512) (changed : Bool) :
    (locate false changed (ofManifest m i use) (first + n)).isSome ∧
      ∀ write place, locate write changed (ofManifest m i use) (first + n) = some place →
        ∃ row ∈ m.extents, row.machine.toNat = i ∧ row.use = use ∧
          ((ofRow row).Writes place ∨ write = false ∧ (ofRow row).Has place) ∧
          ∃ d, m.disks[row.disk.toNat]? = some d ∧ place < d.sectors.toNat := by
  have hc := VirtioDevice.action_in_capacity h
  refine ⟨(locate_isSome changed (ofManifest m i use) (first + n)).mpr (by omega), ?_⟩
  intro write place hp
  have : ∃ e ∈ ofManifest m i use, e.Writes place ∨ write = false ∧ e.Has place := by
    cases write with
    | true => obtain ⟨e, he, hw⟩ := locate_write hp; exact ⟨e, he, .inl hw⟩
    | false =>
      obtain ⟨e, he, hw⟩ := locate_in hp
      exact ⟨e, he, hw.elim (fun h => .inr ⟨rfl, h⟩) .inl⟩
  obtain ⟨e, he, has⟩ := this
  obtain ⟨row, hr, hi, hu, rfl⟩ := mem_ofManifest he
  obtain ⟨_, _, _, d, hd, hw, _⟩ := w.extents row hr
  refine ⟨row, hr, hi, hu, has, d, hd, ?_⟩
  rcases has with has | ⟨_, has⟩
  · exact Nat.lt_of_lt_of_le ((writes_iff row place).mp has).2 hw.2.2
  · exact Nat.lt_of_lt_of_le has.2 hw.2.1

/-- The real disk that a disk of machine `i` has extents of. -/
noncomputable def diskOf (m : Manifest) (i : Nat) (use : UInt64) : Option UInt64 :=
  (m.extentsOf i use).head?.map (·.disk)

/-- Every extent of a machine's disk is of its one real disk. -/
theorem disk_eq {m : Manifest} (w : m.WellFormed) {row : Manifest.Extent}
    (h : row ∈ m.extents) : diskOf m row.machine.toNat row.use = some row.disk := by
  have hr : row ∈ m.extentsOf row.machine.toNat row.use := List.mem_filter.mpr ⟨h, by simp⟩
  unfold diskOf
  cases e : m.extentsOf row.machine.toNat row.use with
  | nil => rw [e] at hr; cases hr
  | cons a rest =>
    have ha : a ∈ m.extentsOf row.machine.toNat row.use := e ▸ List.mem_cons_self
    obtain ⟨ha, hm⟩ := List.mem_filter.mp ha
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    have hs := hm.2
    have hm : a.machine = row.machine := UInt64.toNat_inj.mp hm.1
    obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
    obtain ⟨j, hj⟩ := List.getElem?_of_mem h
    simp only [List.head?_cons, Option.map_some, Option.some.injEq]
    by_cases hne : i = j
    · subst hne; rw [hi] at hj; cases hj; rfl
    · rcases Manifest.pairwise_ne w.oneDisk hi hj hne with h | h
      · exact h hm hs
      · exact (h hm.symm hs.symm).symm

/-- A machine writes no sector that a row of another has, or a row of its other disk, or a row that is
not written. -/
theorem not_writes {m : Manifest} (w : m.WellFormed) {i : Nat} {use : UInt64}
    {row : Manifest.Extent} (hr : row ∈ m.extents) (hd : diskOf m i use = some row.disk)
    (ho : (row.machine.toNat ≠ i ∨ row.use ≠ use) ∨ row.access ≠ 0) {place : Nat}
    (hp : (ofRow row).Has place) : ∀ e ∈ ofManifest m i use, ¬ e.Writes place := by
  intro e he hw
  obtain ⟨x, hx, hi, hu, rfl⟩ := mem_ofManifest he
  by_cases e : x = row
  · subst e
    have ho := ho.resolve_left (fun h => h.elim (· hi) (· hu))
    obtain ⟨_, _, _, _, _, _, _, hk, _⟩ := w.extents x hx
    refine kept_ofRow hk ?_ place hw hp
    unfold ofRow
    simp only [ho, ite_false]
    split <;> simp
  · rw [← hi, ← hu, disk_eq w hx] at hd
    exact ((rows_apart w hx hr e (Option.some.inj hd) place).1 hw).1 hp

/-- **No disk is changed by another**: whatever is written to other disks that have a part of the same
real one, in any order, and however often the other machines start, a machine reads what it did
before.  The others are those of other machines, and its own other one. -/
theorem others_keep {α : Type} {m : Manifest} (w : m.WellFormed) {j : Nat} {other : UInt64}
    (s : State α) (events : List (Event α)) (hs : ∀ i, .start i ∈ events → i ≠ j)
    (h : ∀ i use a value, .write i use a value ∈ events →
      (i ≠ j ∨ use ≠ other) ∧ diskOf m i use = diskOf m j other) (sector : Nat) :
    read m (run m s events) j other sector = read m s j other sector := by
  induction events generalizing s with
  | nil => rfl
  | cons x events ih =>
    show read m (run m (step m s x) events) j other sector = _
    rw [ih _ (fun i hi => hs i (.tail _ hi)) fun i u a v hy => h i u a v (.tail _ hy)]
    cases x with
    | start i => simp [read, step, Ne.symm (hs i (.head _))]
    | write i use a value =>
      obtain ⟨hne, hd⟩ := h i use a value (.head _)
      have hn : ¬ (j = i ∧ other = use) := fun e => hne.elim (· e.1.symm) (· e.2.symm)
      simp only [read, step, hn, ite_false]
      unfold fetch
      cases hl : locate false (s.changed j other sector) (ofManifest m j other) sector with
      | none => rfl
      | some place =>
        obtain ⟨e, he, hp⟩ := locate_in hl
        obtain ⟨row, hr, hj, hu, rfl⟩ := mem_ofManifest he
        have hd' : diskOf m i use = some row.disk := by rw [hd, ← hj, ← hu]; exact disk_eq w hr
        have hne' : row.machine.toNat ≠ i ∨ row.use ≠ use := by
          rw [hj, hu]; exact hne.imp Ne.symm Ne.symm
        refine congrArg some (store_elsewhere (fun e he hw => ?_) s.content a value)
        rcases hp with hp | hp
        · exact not_writes w hr hd' (.inl hne') hp e he hw
        · obtain ⟨y, hy, hi, hv, rfl⟩ := mem_ofManifest he
          have e : y ≠ row := by rintro rfl; exact hne'.elim (· hi) (· hv)
          rw [← hi, ← hv, disk_eq w hy] at hd'
          exact ((rows_apart w hy hr e (Option.some.inj hd') place).1 hw).2 hp

/-- **A machine reads what it wrote**, and one sector's write leaves the others as they were. -/
theorem read_write {α : Type} {m : Manifest} (w : m.WellFormed) (s : State α) (i : Nat)
    (use : UInt64) (a b : Nat) (value : α) :
    read m (step m s (.write i use a value)) i use b =
      if a = b ∧ (locate true false (ofManifest m i use) a).isSome then some value
      else read m s i use b := by
  simp only [read, step, and_self, ite_true]
  exact fetch_store (own_apart w i use) (own_kept w i use) s.content (s.changed i use) a b value

/-- **A system that is shared stays what it is**: whatever the machines of a disk do, each sector of
an extent that is not written holds what it held before. -/
theorem shared_keeps {α : Type} {m : Manifest} (w : m.WellFormed) {row : Manifest.Extent}
    (hr : row ∈ m.extents) (ho : row.access ≠ 0) {place : Nat} (hp : (ofRow row).Has place)
    (s : State α) (events : List (Event α))
    (hd : ∀ i use a value, .write i use a value ∈ events → diskOf m i use = some row.disk) :
    (run m s events).content place = s.content place := by
  induction events generalizing s with
  | nil => rfl
  | cons x events ih =>
    show (run m (step m s x) events).content place = _
    rw [ih _ fun i u a v hy => hd i u a v (.tail _ hy)]
    cases x with
    | start i => rfl
    | write i use a value =>
      exact store_elsewhere (not_writes w hr (hd _ _ _ _ (.head _)) (.inr ho) hp) s.content a value

/-- **Every start is from the system**: whatever the machines of a disk did, this one in its earlier
lives too, a machine that starts finds in each sector that it shares what was there at first. -/
theorem start_fresh {α : Type} {m : Manifest} (w : m.WellFormed) {i sector n : Nat} {use : UInt64}
    {e : Extent} (hf : find (ofManifest m i use) sector = some (e, n)) (ho : e.access ≠ .written)
    (s : State α) (events : List (Event α))
    (hd : ∀ j other a value, .write j other a value ∈ events →
      diskOf m j other = diskOf m i use) :
    read m (step m (run m s events) (.start i)) i use sector = some (s.content (e.first + n)) := by
  obtain ⟨he, hn⟩ := find_mem hf
  obtain ⟨row, hr, hi, hu, rfl⟩ := mem_ofManifest he
  have h0 : row.access ≠ 0 := by intro h; simp [ofRow, h] at ho
  have hl : locate false false (ofManifest m i use) sector = some ((ofRow row).first + n) := by
    unfold locate
    rw [hf]
    simp only [Option.bind_some, Extent.place]
    split <;> simp
  simp only [read, step, ite_true, fetch, hl, Option.map_some]
  refine congrArg some (shared_keeps w hr h0 ⟨Nat.le_add_right _ _, by omega⟩ s events ?_)
  intro j other a value hx
  rw [hd j other a value hx, ← hi, ← hu]; exact disk_eq w hr

end Odo.Spec.Extent
