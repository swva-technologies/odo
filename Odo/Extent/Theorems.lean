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

/-- **A disk has the sectors below its capacity** and no others. -/
theorem locate_isSome (extents : List Extent) (sector : Nat) :
    (locate extents sector).isSome ↔ sector < capacity extents := by
  induction extents generalizing sector with
  | nil => simp [locate, capacity]
  | cons e rest ih =>
    have sum : capacity (e :: rest) = e.count + capacity rest := by simp [capacity]
    unfold locate
    split
    · simp only [Option.isSome_some, true_iff]; omega
    · rw [ih, sum]; omega

/-- **What is found is in an extent.** -/
theorem locate_in {extents : List Extent} {sector place : Nat}
    (h : locate extents sector = some place) : ∃ e ∈ extents, e.Has place := by
  induction extents generalizing sector with
  | nil => cases h
  | cons e rest ih =>
    unfold locate at h
    split at h
    · cases h
      exact ⟨e, .head _, Nat.le_add_right _ _, by omega⟩
    · obtain ⟨x, hx, hp⟩ := ih h
      exact ⟨x, .tail _ hx, hp⟩

/-- Extents that are apart have no sector in common. -/
theorem Extent.Apart.not_both {a b : Extent} (h : a.Apart b) {place : Nat} :
    ¬ (a.Has place ∧ b.Has place) := by
  unfold Extent.Apart at h; unfold Extent.Has; omega

/-- **Two sectors of a disk are two sectors of the real one**, if its extents are apart. -/
theorem locate_inj {extents : List Extent} (h : extents.Pairwise Extent.Apart) {a b place : Nat}
    (ha : locate extents a = some place) (hb : locate extents b = some place) : a = b := by
  induction extents generalizing a b with
  | nil => cases ha
  | cons e rest ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    have later : ∀ x, x < e.count → locate rest (a - e.count) = some (e.first + x) ∨
        locate rest (b - e.count) = some (e.first + x) → False := by
      rintro x hx (h | h) <;>
      · obtain ⟨y, hy, hp⟩ := locate_in h
        exact (h1 y hy).not_both ⟨⟨Nat.le_add_right _ _, by omega⟩, hp⟩
    unfold locate at ha hb
    split at ha <;> split at hb
    · cases ha; simp only [Option.some.injEq] at hb; omega
    · cases ha; exact (later _ ‹_› (.inr hb)).elim
    · cases hb; exact (later _ ‹_› (.inl ha)).elim
    · have := ih h2 ha hb; omega

/-- **It is a disk**: a sector holds what was last written there, and writing one leaves the others
as they were. -/
theorem fetch_store {α : Type} {extents : List Extent} (h : extents.Pairwise Extent.Apart)
    (content : Content α) (a b : Nat) (value : α) :
    fetch extents (store extents content a value) b =
      if a = b ∧ b < capacity extents then some value else fetch extents content b := by
  unfold fetch store
  cases ha : locate extents a with
  | none =>
    have : ¬ (a = b ∧ b < capacity extents) := by
      rintro ⟨rfl, hc⟩
      rw [← locate_isSome, ha] at hc; cases hc
    rw [ite_eq_right this]
  | some place =>
    cases hb : locate extents b with
    | none =>
      have : ¬ b < capacity extents := by rw [← locate_isSome, hb]; decide
      simp [this]
    | some other =>
      have hc : b < capacity extents := by rw [← locate_isSome, hb]; rfl
      by_cases e : other = place
      · subst e
        simp [locate_inj h ha hb, hc]
      · have : a ≠ b := by rintro rfl; rw [ha] at hb; cases hb; exact e rfl
        simp [e, this]

/-- Writes to one disk do not change what another holds, if no extent of one has a sector of the
other's. -/
theorem fetch_storeAll_other {α : Type} {mine others : List Extent}
    (h : ∀ a ∈ mine, ∀ b ∈ others, a.Apart b) (content : Content α) (writes : List (Nat × α))
    (sector : Nat) :
    fetch others (storeAll mine content writes) sector = fetch others content sector := by
  induction writes generalizing content with
  | nil => rfl
  | cons w writes ih =>
    show fetch others (storeAll mine (store mine content w.1 w.2) writes) sector = _
    rw [ih]
    unfold fetch store
    cases ha : locate mine w.1 with
    | none => rfl
    | some place =>
      cases hb : locate others sector with
      | none => rfl
      | some other =>
        obtain ⟨a, ma, pa⟩ := locate_in ha
        obtain ⟨b, mb, pb⟩ := locate_in hb
        have : other ≠ place := by rintro rfl; exact (h a ma b mb).not_both ⟨pa, pb⟩
        simp [this]

/-! ## The disks of a system -/

open Odo.Spec.Manifest (Manifest)

/-- An extent of a machine is a row that names it. -/
theorem mem_ofManifest {m : Manifest} {i : Nat} {e : Extent} (h : e ∈ ofManifest m i) :
    ∃ row ∈ m.extents, row.machine.toNat = i ∧ ofRow row = e := by
  obtain ⟨row, hr, rfl⟩ := List.mem_map.mp h
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hr
  exact ⟨row, h1, by simpa using h2, rfl⟩

/-- Two rows for two machines, which are of one disk, are apart. -/
theorem rows_apart {m : Manifest} (w : m.WellFormed) {a b : Manifest.Extent}
    (ha : a ∈ m.extents) (hb : b ∈ m.extents) (hm : a.machine ≠ b.machine) (hd : a.disk = b.disk) :
    (ofRow a).Apart (ofRow b) := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hb
  have hne : i ≠ j := by rintro rfl; rw [hi] at hj; cases hj; exact hm rfl
  rcases Manifest.pairwise_ne w.extentsApart hi hj hne with h | h
  · exact h hd
  · exact (h hd.symm).symm

/-- **A machine's extents are apart**, so its disk is one (`fetch_store`). -/
theorem own_apart {m : Manifest} (w : m.WellFormed) (i : Nat) :
    (ofManifest m i).Pairwise Extent.Apart := by
  unfold ofManifest Manifest.Manifest.extentsOf
  rw [List.pairwise_map]
  have both := (List.pairwise_and_iff.mpr ⟨w.oneDisk, w.extentsApart⟩).filter
    (fun e : Manifest.Extent => e.machine.toNat == i)
  refine both.imp_of_mem fun {a b} ha hb h => h.2 (h.1 ?_)
  have h1 : a.machine.toNat = i := by simpa using (List.mem_filter.mp ha).2
  have h2 : b.machine.toNat = i := by simpa using (List.mem_filter.mp hb).2
  exact UInt64.toNat_inj.mp (h1.trans h2.symm)

/-- **No request leaves its machine's extents.**  Whatever a guest puts in a request, each sector of
the real disk that is read or written for it is in an extent that the manifest gives that machine,
and is one that the real disk has. -/
theorem clientSector_in_extent {m : Manifest} (w : m.WellFormed) (i : Nat) {bytes : List UInt8}
    {readable writable first length : Nat}
    (h : VirtioDevice.blockAction (capacity (ofManifest m i)) bytes readable writable =
        .read first length ∨
      VirtioDevice.blockAction (capacity (ofManifest m i)) bytes readable writable =
        .write first length) {n : Nat} (hn : n < length / 512) :
    ∃ place, locate (ofManifest m i) (first + n) = some place ∧
      ∃ row ∈ m.extents, row.machine.toNat = i ∧ (ofRow row).Has place ∧
        ∃ d, m.disks[row.disk.toNat]? = some d ∧ place < d.sectors.toNat := by
  have hc := VirtioDevice.action_in_capacity h
  have := (locate_isSome (ofManifest m i) (first + n)).mpr (by omega)
  obtain ⟨place, hp⟩ := Option.isSome_iff_exists.mp this
  obtain ⟨e, he, has⟩ := locate_in hp
  obtain ⟨row, hr, hi, rfl⟩ := mem_ofManifest he
  obtain ⟨_, d, hd, hw, _⟩ := w.extents row hr
  exact ⟨place, hp, row, hr, hi, has, d, hd, Nat.lt_of_lt_of_le has.2 hw.2⟩

/-- The disk that machine `i` has extents of. -/
noncomputable def diskOf (m : Manifest) (i : Nat) : Option UInt64 := (m.extentsOf i).head?.map (·.disk)

/-- Every extent of a machine is of its one disk. -/
theorem disk_eq {m : Manifest} (w : m.WellFormed) {row : Manifest.Extent}
    (h : row ∈ m.extents) : diskOf m row.machine.toNat = some row.disk := by
  have hr : row ∈ m.extentsOf row.machine.toNat := List.mem_filter.mpr ⟨h, by simp⟩
  unfold diskOf
  cases e : m.extentsOf row.machine.toNat with
  | nil => rw [e] at hr; cases hr
  | cons a rest =>
    have ha : a ∈ m.extentsOf row.machine.toNat := e ▸ List.mem_cons_self
    obtain ⟨ha, hm⟩ := List.mem_filter.mp ha
    have hm : a.machine = row.machine := UInt64.toNat_inj.mp (by simpa using hm)
    obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
    obtain ⟨j, hj⟩ := List.getElem?_of_mem h
    simp only [List.head?_cons, Option.map_some, Option.some.injEq]
    by_cases hne : i = j
    · subst hne; rw [hi] at hj; cases hj; rfl
    · rcases Manifest.pairwise_ne w.oneDisk hi hj hne with h | h
      · exact h hm
      · exact (h hm.symm).symm

/-- **Nobody's disk is changed by another**: whatever machine `i` writes, and however often, every
other machine that has a part of the same disk reads what it did before. -/
theorem others_keep {α : Type} {m : Manifest} (w : m.WellFormed) {i j : Nat} (hij : i ≠ j)
    (hd : diskOf m i = diskOf m j) (content : Content α) (writes : List (Nat × α))
    (sector : Nat) :
    fetch (ofManifest m j) (storeAll (ofManifest m i) content writes) sector =
      fetch (ofManifest m j) content sector := by
  refine fetch_storeAll_other (fun a ha b hb => ?_) content writes sector
  obtain ⟨x, hx, rfl, rfl⟩ := mem_ofManifest ha
  obtain ⟨y, hy, rfl, rfl⟩ := mem_ofManifest hb
  rw [disk_eq w hx, disk_eq w hy] at hd
  exact rows_apart w hx hy (fun h => hij (congrArg _ h)) (Option.some.inj hd)

end Odo.Spec.Extent
