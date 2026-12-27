-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Decode.Spec
import Odo.GuestMem.Refinement
import Odo.GuestMem.Theorems

/-!
# The guest's address map: specification

`Odo.Spec.GuestMem` says what a region is and keeps regions disjoint.  Here
each region also has a use, and an access is resolved to the one region that
holds all of it, or refused.

Two questions are asked of the map.  `resolve` answers an access the guest's
instruction made: up to eight bytes, in a direction.  `resolveRam` answers a
buffer the guest named, of any length, which must be RAM.  Both are `locate`
and then a check of the use, so both inherit `locate_in_bounds`.

The arithmetic is on numbers, not machine words, so it cannot wrap; every sum
it forms is proved below 2^64 as well, so a core may form it in a machine word.
-/

namespace Odo.Spec.MemoryMap

open Odo.Spec.Decode (Width)
open Odo.Spec.GuestMem

/-- What a region of the guest's address space is for. -/
inductive Use where
  /-- RAM the guest reads and writes. -/
  | ram
  /-- Memory the guest may only read. -/
  | rom
  /-- The registers of the emulated device with this index. -/
  | device (index : Nat)
  deriving DecidableEq, Repr

/-- One region and its use. -/
structure Entry where
  /-- Where it is. -/
  region : Region
  /-- What it is for. -/
  use : Use
  deriving DecidableEq, Repr

/-- A guest's address map. -/
abbrev Map := List Entry

/-- What the map keeps: every region ends below 2^64, and no two overlap. -/
structure WellFormed (m : Map) : Prop where
  /-- No region reaches the end of the address space. -/
  inRange : ∀ e ∈ m, e.region.endAddr < wordLimit
  /-- Regions are pairwise disjoint. -/
  disjoint : Disjoint (m.map (·.region))

/-- Adds a region, refused as `Region.mk?` and `GuestMem.insert` refuse it. -/
def add (m : Map) (use : Use) (base : Ipa) (size : UInt64) : Except OdoError Map :=
  match Region.mk? base size with
  | .error e => .error e
  | .ok r =>
    match GuestMem.insert (m.map (·.region)) r with
    | .error e => .error e
    | .ok _ => .ok (m ++ [⟨r, use⟩])

/-- The end of the map's last region; 0 if it has none. -/
def limit (m : Map) : Nat :=
  match m.getLast? with
  | none => 0
  | some e => e.region.endAddr

/-- Adds a region above every one present, so that the map stays sorted and can
be searched by halves.  It adds what `add` adds (`append_eq_add`) and refuses
more: a region below the last one. -/
def append (m : Map) (use : Use) (base : Ipa) (size : UInt64) : Except OdoError Map :=
  match Region.mk? base size with
  | .error e => .error e
  | .ok r => if r.base.toNat < limit m then .error .overlap else .ok (m ++ [⟨r, use⟩])

/-- What `append` keeps. -/
structure Ordered (m : Map) : Prop where
  /-- Every region ends inside the address space and is a whole number of
  pages. -/
  regions : ∀ e ∈ m, e.region.endAddr < wordLimit ∧ e.region.size.toNat % pageSize = 0
  /-- Each region ends before any later one begins. -/
  ascending : m.Pairwise fun a b => a.region.endAddr ≤ b.region.base.toNat

/-- Where an access fell. -/
structure Place where
  /-- The position of its region in the map. -/
  index : Nat
  /-- Its distance from the region's base. -/
  offset : Nat
  deriving DecidableEq, Repr

/-- Why an access was refused. -/
inductive Refusal where
  /-- No region holds its first byte. -/
  | unmapped
  /-- It starts in a region and runs past that region's end. -/
  | straddles
  /-- The region's use does not allow it. -/
  | notAllowed
  /-- An access to a device register that is not aligned to its own width. -/
  | misaligned
  deriving DecidableEq, Repr

/-- The region holding all of `[a, a + length)`, and that region's entry. -/
def locate (m : Map) (a : Ipa) (length : Nat) : Except Refusal (Place × Entry) :=
  match m.findIdx? (·.region.contains a) with
  | none => .error .unmapped
  | some i =>
    match m[i]? with
    | none => .error .unmapped
    | some e =>
      if a.toNat + length ≤ e.region.endAddr then .ok (⟨i, a.toNat - e.region.base.toNat⟩, e)
      else .error .straddles

/-- Resolves an access the guest's instruction made. -/
def resolve (m : Map) (a : Ipa) (width : Width) (write : Bool) : Except Refusal Place :=
  match locate m a width.bytes with
  | .error e => .error e
  | .ok (p, e) =>
    match e.use with
    | .ram => .ok p
    | .rom => if write then .error .notAllowed else .ok p
    | .device _ => if p.offset % width.bytes = 0 then .ok p else .error .misaligned

/-- Resolves a buffer the guest named, which must lie in one region of RAM. -/
def resolveRam (m : Map) (a : Ipa) (length : Nat) : Except Refusal Place :=
  match locate m a length with
  | .error e => .error e
  | .ok (p, e) => if e.use = .ram then .ok p else .error .notAllowed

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

/-- An ordered map is well formed. -/
theorem Ordered.wellFormed {m : Map} (o : Ordered m) : WellFormed m := by
  refine ⟨fun e he => (o.regions e he).1, ?_⟩
  unfold Disjoint
  rw [List.pairwise_map]
  refine o.ascending.imp ?_
  intro a b h
  simp only [Region.overlaps, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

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

/-- What a located range satisfies: it is in the map's entry, at the stated
offset, wholly inside. -/
theorem locate_in_bounds {m : Map} {a : Ipa} {length : Nat} {p : Place} {e : Entry}
    (h : locate m a length = .ok (p, e)) :
    m[p.index]? = some e ∧ e.region.base.toNat + p.offset = a.toNat ∧
      p.offset + length ≤ e.region.size.toNat := by
  unfold locate at h
  split at h
  · cases h
  · rename_i i hi
    split at h
    · cases h
    · rename_i e' he
      split at h
      · rename_i hle
        cases h
        obtain ⟨hlt, hc, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
        have heq : m[i] = e := by
          rw [List.getElem?_eq_getElem hlt] at he; exact Option.some.inj he
        simp only [heq, Region.contains, Region.endAddr, Bool.and_eq_true,
          decide_eq_true_eq] at hc
        simp only [Region.endAddr] at hle
        exact ⟨he, by simp only; omega, by simp only; omega⟩
      · cases h

/-- In a well-formed map, a range that lies in one entry is located there: the
map refuses nothing it holds, and which entry it answers is not a matter of
order. -/
theorem locate_complete {m : Map} (wf : WellFormed m) {i : Nat} {e : Entry} {a : Ipa}
    {length : Nat} (he : m[i]? = some e) (hbase : e.region.base.toNat ≤ a.toNat)
    (hlt : a.toNat < e.region.endAddr) (hend : a.toNat + length ≤ e.region.endAddr) :
    locate m a length = .ok (⟨i, a.toNat - e.region.base.toNat⟩, e) := by
  have hc : e.region.contains a = true := by simp [Region.contains, hbase, hlt]
  obtain ⟨hi, hei⟩ := List.getElem?_eq_some_iff.mp he
  have hfind : m.findIdx? (·.region.contains a) = some i := by
    cases hf : m.findIdx? (·.region.contains a) with
    | none =>
      have := List.findIdx?_eq_none_iff.mp hf e (List.mem_of_getElem? he)
      rw [hc] at this; cases this
    | some j =>
      obtain ⟨hj, hcj, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
      have hj' : (m.map (·.region))[j]? = some m[j].region := by simp [hj]
      have hi' : (m.map (·.region))[i]? = some e.region := by simp [he]
      unfold Region.contains Region.endAddr at hcj
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcj
      rw [wf.disjoint.address_unique hj' hi' hcj ⟨hbase, hlt⟩]
  unfold locate
  simp only [hfind, he, ite_eq_left hend]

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

/-- An accepted buffer lies wholly in one region of RAM, and its end is below
2^64. -/
theorem resolveRam_in_bounds {m : Map} (wf : WellFormed m) {a : Ipa} {length : Nat}
    {p : Place} (h : resolveRam m a length = .ok p) :
    ∃ e, m[p.index]? = some e ∧ e.use = .ram ∧ e.region.base.toNat + p.offset = a.toNat ∧
      p.offset + length ≤ e.region.size.toNat ∧ a.toNat + length < wordLimit := by
  unfold resolveRam at h
  split at h
  · cases h
  · rename_i q e hl
    obtain ⟨he, hoff, hle⟩ := locate_in_bounds hl
    have hr := wf.inRange e (List.mem_of_getElem? he)
    simp only [Region.endAddr] at hr
    split at h
    · rename_i hu; cases h; exact ⟨e, he, hu, hoff, hle, by omega⟩
    · cases h

end Odo.Spec.MemoryMap
