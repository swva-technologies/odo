-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.GuestMem.Theorems
import Odo.MemoryMap.Refinement

/-!
# The guest's address map: theorems
-/

namespace Odo.Spec.MemoryMap

open Odo.Spec.Decode (Width)
open Odo.Spec.GuestMem

/-- The empty map is well formed. -/
theorem wellFormed_nil : WellFormed [] := ⟨by simp, List.Pairwise.nil⟩

/-- Adding a region keeps the map well formed. -/
theorem add_wellFormed {m m' : Map} {use : Use} {base : Ipa} {size : UInt64}
    (wf : WellFormed m) (h : add m use base size = .ok m') : WellFormed m' := by
  unfold add at h
  split at h
  · cases h
  · rename_i r hr
    split at h
    · cases h
    · rename_i rs hins
      cases h
      have hrs : rs = m.map (·.region) ++ [r] := by
        unfold GuestMem.insert at hins
        split at hins <;> cases hins
        rfl
      obtain ⟨hb, hs, _, _, _, hend⟩ := Region.mk?_ok hr
      refine ⟨?_, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with he | he
        · exact wf.inRange e he
        · cases List.mem_singleton.mp he
          simpa only [Region.endAddr, hb, hs] using hend
      · have := insert_preserves_disjoint wf.disjoint hins
        simpa only [hrs, List.map_append, List.map_cons, List.map_nil] using this

/-- The empty map is ordered. -/
theorem ordered_nil : Ordered [] := ⟨by simp, List.Pairwise.nil⟩

/-- No region of an ordered map ends above its limit. -/
theorem Ordered.le_limit {m : Map} (o : Ordered m) {e : Entry} (he : e ∈ m) :
    e.region.endAddr ≤ limit m := by
  rcases List.eq_nil_or_concat m with rfl | ⟨init, last, rfl⟩
  · cases he
  · have h := (List.pairwise_append.mp (by simpa using o.ascending)).2.2
    simp only [limit, List.concat_eq_append, List.getLast?_concat]
    rcases List.mem_append.mp (List.concat_eq_append ▸ he) with hi | hl
    · have := h e hi last (by simp)
      simp only [Region.endAddr] at this ⊢
      omega
    · cases List.mem_singleton.mp hl; exact Nat.le_refl _

/-- Appending a region keeps the map ordered. -/
theorem append_ordered {m m' : Map} {use : Use} {base : Ipa} {size : UInt64}
    (o : Ordered m) (h : append m use base size = .ok m') : Ordered m' := by
  unfold append at h
  split at h
  · cases h
  · rename_i r hr
    split at h
    · cases h
    · rename_i hl
      cases h
      obtain ⟨hb, hs, _, _, ha, hend⟩ := Region.mk?_ok hr
      refine ⟨?_, List.pairwise_append.mpr ⟨o.ascending, List.pairwise_singleton _ _, ?_⟩⟩
      · intro e he
        rcases List.mem_append.mp he with he | he
        · exact o.regions e he
        · cases List.mem_singleton.mp he
          exact ⟨by simpa only [Region.endAddr, hb, hs] using hend, by simpa only [hs] using ha⟩
      · intro e he x hx
        cases List.mem_singleton.mp hx
        exact Nat.le_trans (o.le_limit he) (Nat.le_of_not_lt hl)

/-- What `append` adds, `add` adds. -/
theorem append_eq_add {m m' : Map} {use : Use} {base : Ipa} {size : UInt64}
    (o : Ordered m) (h : append m use base size = .ok m') : add m use base size = .ok m' := by
  unfold append at h
  unfold add
  split at h
  · cases h
  · rename_i r hr
    split at h
    · cases h
    · rename_i hl
      cases h
      have hno : (m.map (·.region)).any (·.overlaps r) = false := by
        simp only [List.any_eq_false, List.mem_map, forall_exists_index, and_imp]
        rintro x e he rfl
        have := o.le_limit he
        simp only [Region.overlaps, Bool.and_eq_true, decide_eq_true_eq]
        omega
      simp [GuestMem.insert, hno]

/-- An accepted access lies wholly in one region, its use allows it, and no sum
the resolution forms reaches 2^64. -/
theorem resolve_in_bounds {m : Map} (wf : WellFormed m) {a : Ipa} {width : Width}
    {write : Bool} {p : Place} (h : resolve m a width write = .ok p) :
    ∃ e, m[p.index]? = some e ∧ e.region.base.toNat + p.offset = a.toNat ∧
      p.offset + width.bytes ≤ e.region.size.toNat ∧ a.toNat + width.bytes < wordLimit ∧
      (write = true → e.use ≠ .rom) := by
  unfold resolve at h
  split at h
  · cases h
  · rename_i q e hl
    obtain ⟨he, hoff, hle⟩ := locate_in_bounds hl
    have hr := wf.inRange e (List.mem_of_getElem? he)
    simp only [Region.endAddr] at hr
    have hq : q = p ∧ (write = true → e.use ≠ .rom) := by
      split at h
      · rename_i hu; cases h; exact ⟨rfl, fun _ => by simp [hu]⟩
      · split at h
        · cases h
        · rename_i hw; cases h; exact ⟨rfl, fun hw' => absurd hw' hw⟩
      · rename_i hu
        split at h
        · cases h; exact ⟨rfl, fun _ => by simp [hu]⟩
        · cases h
    obtain ⟨rfl, hw⟩ := hq
    exact ⟨e, he, hoff, hle, by omega, hw⟩

end Odo.Spec.MemoryMap

namespace Odo.Refinement.MemoryMap

open Odo.Spec.Decode (Width)
open Odo.Spec.GuestMem
open Odo.Spec.MemoryMap

/-- An access the linked core accepts lies wholly in the region it names, and
that region's use allows it. -/
theorem access_in_bounds {table : List Line} (o : Ordered (mapOf table))
    (hcap : table.length < 65536) {address : UInt64} {width : Width} {write : Bool} {p : Place}
    (h : ask table address (fun l =>
      Core.MemoryMap.access address l.base l.size l.use (accessWord width write)) = .ok p) :
    ∃ l, table[p.index]? = some l ∧ l.base.toNat + p.offset = address.toNat ∧
      p.offset + width.bytes ≤ l.size.toNat ∧ (write = true → useOf l.use ≠ .rom) := by
  rw [access_eq_spec o hcap] at h
  obtain ⟨e, he, h1, h2, _, h3⟩ := resolve_in_bounds o.wellFormed h
  obtain ⟨l, hl, rfl⟩ : ∃ l, table[p.index]? = some l ∧ l.entry = e := by simpa using he
  exact ⟨l, hl, h1, h2, h3⟩

/-- A buffer the linked core accepts lies wholly in one region of RAM. -/
theorem buffer_in_bounds {table : List Line} (o : Ordered (mapOf table))
    (hcap : table.length < 65536) {address length : UInt64} {p : Place}
    (h : ask table address (fun l =>
      Core.MemoryMap.buffer address l.base l.size l.use length) = .ok p) :
    ∃ l, table[p.index]? = some l ∧ useOf l.use = .ram ∧
      l.base.toNat + p.offset = address.toNat ∧ p.offset + length.toNat ≤ l.size.toNat := by
  rw [buffer_eq_spec o hcap] at h
  obtain ⟨e, he, hu, h1, h2, _⟩ := resolveRam_in_bounds o.wellFormed h
  obtain ⟨l, hl, rfl⟩ : ∃ l, table[p.index]? = some l ∧ l.entry = e := by simpa using he
  exact ⟨l, hl, hu, h1, h2⟩

end Odo.Refinement.MemoryMap
