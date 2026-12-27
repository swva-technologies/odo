-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.GuestMem.Refinement
import Odo.MemoryMap.Impl
import Odo.MemoryMap.Spec

/-!
# The guest's address map: the core meets its specification

`append_eq_spec` covers building a table a line at a time.  `find` is the loop
a caller runs to search one, and `find_eq` says where it ends, within 16 probes
for any table of fewer than 2^16 lines.  `access_eq_spec` and `buffer_eq_spec`
join the search to the core's last step: together they answer as `resolve` and
`resolveRam` do on every ordered map.  `access_in_bounds` and
`buffer_in_bounds` carry the specification's bounds to those answers.
-/

namespace Odo.Spec.MemoryMap

open Odo.Spec.Decode (Width)
open Odo.Spec.GuestMem

/-- An ordered map is well formed. -/
theorem Ordered.wellFormed {m : Map} (o : Ordered m) : WellFormed m := by
  refine ⟨fun e he => (o.regions e he).1, ?_⟩
  unfold Disjoint
  rw [List.pairwise_map]
  refine o.ascending.imp ?_
  intro a b h
  simp only [Region.overlaps, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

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

namespace Odo.Refinement.MemoryMap

open Odo.Spec.Decode (Width)
open Odo.Spec.GuestMem
open Odo.Spec.MemoryMap

/-- A line of the caller's table: the words it passes to the core. -/
structure Line where
  /-- The region's base. -/
  base : UInt64
  /-- The region's length. -/
  size : UInt64
  /-- The word for its use. -/
  use : UInt64

/-- The use a word stands for. -/
noncomputable def useOf (w : UInt64) : Use :=
  if w = 0 then .ram else if w = 1 then .rom else .device (w.toNat - 2)

/-- The region a line describes. -/
noncomputable def Line.entry (l : Line) : Entry := ⟨⟨⟨l.base⟩, l.size⟩, useOf l.use⟩

/-- **Refinement**, for building the table: the new end, or the refusal's
code. -/
theorem append_eq_spec (m : Map) (use : Use) (limit base size : UInt64)
    (hl : limit.toNat = Spec.MemoryMap.limit m) :
    match append m use ⟨base⟩ size with
    | .ok m' => pageSize ≤ (Core.MemoryMap.append limit base size).toNat ∧
        (Core.MemoryMap.append limit base size).toNat = Spec.MemoryMap.limit m'
    | .error e => (Core.MemoryMap.append limit base size).toNat = e.code.toNat := by
  have hb := base.toNat_lt
  have hs := size.toNat_lt
  have hsum : (base + size).toNat = (base.toNat + size.toNat) % 2 ^ 64 := UInt64.toNat_add ..
  have h0 : size = 0 ↔ size.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
  have hp : ∀ w : UInt64, w % 0x1000 = 0 ↔ w.toNat % 4096 = 0 := by
    intro w; rw [← UInt64.toNat_inj, UInt64.toNat_mod]; rfl
  unfold append Region.mk? Core.MemoryMap.append
  simp only [beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq, hp, UInt64.lt_iff_toNat_lt, hsum, hl,
    pageSize, wordLimit, Ipa.toNat]
  by_cases h1 : size = 0
  · simp [h1, OdoError.code]
  have h1' : size.toNat ≠ 0 := fun h => h1 (h0.mpr h)
  simp only [h1, ite_false]
  by_cases h2 : ¬base.toNat % 4096 = 0 ∨ ¬size.toNat % 4096 = 0
  · simp [h2, OdoError.code]
  simp only [h2, ite_false]
  by_cases h3 : base.toNat + size.toNat ≥ 2 ^ 64
  · have : (base.toNat + size.toNat) % 2 ^ 64 < base.toNat := by omega
    simp [h3, this, OdoError.code]
  have h3' : ¬(base.toNat + size.toNat) % 2 ^ 64 < base.toNat := by omega
  simp only [h3, h3', ite_false]
  by_cases h4 : base.toNat < Spec.MemoryMap.limit m
  · simp [h4, OdoError.code]
  simp only [h4, ite_false, hsum]
  refine ⟨by omega, ?_⟩
  simp only [Spec.MemoryMap.limit, List.getLast?_concat, Region.endAddr, Ipa.toNat]
  omega

/-- The loop a caller runs from `Core.MemoryMap.search`, for at most the given
number of probes. -/
noncomputable def find (table : List Line) (address : UInt64) : Nat → UInt64 → UInt64
  | 0, s => s
  | n + 1, s =>
    if s / 0x1000000000000 = 0 then s
    else match table[(s / 0x100000000 % 0x10000).toNat]? with
      | none => s
      | some l => find table address n (Core.MemoryMap.narrow s l.base address)

/-- What a search's word holds. -/
theorem state_fields {low high : UInt64} (h : low.toNat < high.toNat)
    (hh : high.toNat < 65536) :
    let s := Core.MemoryMap.state low high
    s / 0x1000000000000 ≠ 0 ∧ (s % 0x10000).toNat = low.toNat ∧
      (s / 0x10000 % 0x10000).toNat = high.toNat ∧
      (s / 0x100000000 % 0x10000).toNat = (low.toNat + high.toNat) / 2 := by
  have hs : (Core.MemoryMap.state low high).toNat =
      2 ^ 48 + (low.toNat + high.toNat) / 2 * 2 ^ 32 + high.toNat * 2 ^ 16 + low.toNat := by
    unfold Core.MemoryMap.state
    rw [ite_eq_left (UInt64.lt_iff_toNat_lt.mpr h)]
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod]
    omega
  simp only [ne_eq, ← UInt64.toNat_inj, UInt64.toNat_div, UInt64.toNat_mod, hs, UInt64.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod]
  have hm : (low.toNat + high.toNat) / 2 < 65536 := by omega
  generalize (low.toNat + high.toNat) / 2 = m at hm
  have h1 : (281474976710656 + m * 4294967296 + high.toNat * 65536 + low.toNat) / 65536 =
      4294967296 + m * 65536 + high.toNat := by omega
  have h2 : (281474976710656 + m * 4294967296 + high.toNat * 65536 + low.toNat) / 4294967296 =
      65536 + m := by omega
  rw [h1, h2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Where a search ends: at the number of lines whose base is at or below the
address, when bases ascend. -/
theorem find_state {table : List Line} {address : UInt64}
    (asc : List.Pairwise (fun a b : Line => a.base.toNat ≤ b.base.toNat) table) (n : Nat) :
    ∀ low high : UInt64, low.toNat ≤ high.toNat → high.toNat ≤ table.length →
      table.length < 65536 → high.toNat - low.toNat < 2 ^ n →
      (∀ i l, table[i]? = some l → i < low.toNat → l.base.toNat ≤ address.toNat) →
      (∀ i l, table[i]? = some l → high.toNat ≤ i → address.toNat < l.base.toNat) →
      let r := (find table address n (Core.MemoryMap.state low high)).toNat
      r ≤ table.length ∧ (∀ i l, table[i]? = some l → i < r → l.base.toNat ≤ address.toNat) ∧
        ∀ i l, table[i]? = some l → r ≤ i → address.toNat < l.base.toNat := by
  have hasc : ∀ {i j : Nat} {a b : Line}, table[i]? = some a → table[j]? = some b → i ≤ j →
      a.base.toNat ≤ b.base.toNat := by
    intro i j a b ha hb hij
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
    rcases Nat.lt_or_eq_of_le hij with h | h
    · exact List.pairwise_iff_getElem.mp asc i j hi hj h
    · subst h; exact Nat.le_refl _
  induction n with
  | zero =>
    intro low high hle hlen hcap hn hb ha
    have he : low.toNat = high.toNat := by omega
    have hs : Core.MemoryMap.state low high = low := by
      unfold Core.MemoryMap.state
      rw [ite_eq_right (by rw [UInt64.lt_iff_toNat_lt]; omega)]
    simp only [find, hs]
    exact ⟨by omega, hb, by rw [he]; exact ha⟩
  | succ n ih =>
    intro low high hle hlen hcap hn hb ha
    by_cases hlt : low.toNat < high.toNat
    · obtain ⟨h1, h2, h3, h4⟩ := state_fields hlt (by omega)
      have hp : (low.toNat + high.toNat) / 2 < table.length := by omega
      simp only [find, h1, ite_false, h4, List.getElem?_eq_getElem hp]
      have hg := List.getElem?_eq_getElem hp
      unfold Core.MemoryMap.narrow
      simp only [UInt64.le_iff_toNat_le]
      split
      · rename_i hbase
        have hp1 : ((Core.MemoryMap.state low high) / 0x100000000 % 0x10000 + 1).toNat =
            (low.toNat + high.toNat) / 2 + 1 := by
          rw [UInt64.toNat_add, h4]
          have : (1 : UInt64).toNat = 1 := rfl
          omega
        refine ih _ _ (by omega) (by omega) hcap (by omega) ?_ (by rw [h3]; exact ha)
        intro i l hi hil
        exact Nat.le_trans (hasc hi hg (by omega)) hbase
      · rename_i hbase
        refine ih _ _ (by omega) (by omega) hcap (by omega) (by rw [h2]; exact hb) ?_
        intro i l hi hil
        have := hasc hg hi (by omega)
        omega
    · have he : low.toNat = high.toNat := by omega
      have hs : Core.MemoryMap.state low high = low := by
        unfold Core.MemoryMap.state
        rw [ite_eq_right (by rw [UInt64.lt_iff_toNat_lt]; exact hlt)]
      have hz : low / 0x1000000000000 = 0 := by
        rw [← UInt64.toNat_inj, UInt64.toNat_div]
        exact Nat.div_eq_of_lt (Nat.lt_trans (by omega : low.toNat < 65536) (by decide))
      simp only [find, hs, hz, ite_true]
      exact ⟨by omega, hb, by rw [he]; exact ha⟩

/-- The table the lines make. -/
noncomputable abbrev mapOf (table : List Line) : Map := table.map Line.entry

/-- A search takes at most 16 probes and splits the table at the address. -/
theorem find_eq {table : List Line} (o : Ordered (mapOf table)) (hcap : table.length < 65536)
    (address : UInt64) :
    let r := (find table address 16 (Core.MemoryMap.search (UInt64.ofNat table.length))).toNat
    r ≤ table.length ∧ (∀ i l, table[i]? = some l → i < r → l.base.toNat ≤ address.toNat) ∧
      ∀ i l, table[i]? = some l → r ≤ i → address.toNat < l.base.toNat := by
  have hc : (UInt64.ofNat table.length).toNat = table.length :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hcap (by decide))
  refine find_state ?_ 16 0 _ (Nat.zero_le _) (by omega) hcap (by rw [hc]; exact hcap)
    (fun i l _ h => absurd h (Nat.not_lt_zero i)) ?_
  · refine (List.pairwise_map.mp o.ascending).imp ?_
    intro a b h
    simp only [Line.entry, Region.endAddr, Ipa.toNat] at h
    omega
  · intro i l hi h
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hi
    omega

/-- Reads an answer about the region at `index`. -/
noncomputable def unpack (index : Nat) (w : UInt64) : Except Refusal Place :=
  if w = 0xffffffffffffffff then .error .unmapped
  else if w = 0xfffffffffffffffe then .error .straddles
  else if w = 0xfffffffffffffffd then .error .notAllowed
  else if w = 0xfffffffffffffffc then .error .misaligned
  else .ok ⟨index, w.toNat⟩

/-- What a caller does with a table: search it, then ask the core about the one
region that can hold the address, the last to begin at or below it. -/
noncomputable def ask (table : List Line) (address : UInt64) (question : Line → UInt64) :
    Except Refusal Place :=
  match (find table address 16
      (Core.MemoryMap.search (UInt64.ofNat table.length))).toNat with
  | 0 => .error .unmapped
  | i + 1 =>
    match table[i]? with
    | none => .error .unmapped
    | some l => unpack i (question l)

/-- `within`, read as the specification's `locate` in one region. -/
theorem within_eq (l : Line) (address length : UInt64)
    (hr : l.base.toNat + l.size.toNat < wordLimit) (hp : l.size.toNat % pageSize = 0) :
    let w := Core.MemoryMap.within address l.base l.size length
    if l.entry.region.contains ⟨address⟩ then
      if address.toNat + length.toNat ≤ l.entry.region.endAddr then
        w.toNat = address.toNat - l.base.toNat ∧ w.toNat < 2 ^ 64 - 4096
      else w = 0xfffffffffffffffe
    else w = 0xffffffffffffffff := by
  have ha := address.toNat_lt
  simp only [wordLimit, pageSize] at hr hp
  unfold Core.MemoryMap.within Line.entry Region.contains Region.endAddr Ipa.toNat
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le]
  by_cases h1 : address.toNat < l.base.toNat
  · have : ¬(l.base.toNat ≤ address.toNat ∧ address.toNat < l.base.toNat + l.size.toNat) := by omega
    simp only [this, h1, true_or, ite_true, ite_false]
  have hs : (address - l.base).toNat = address.toNat - l.base.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  simp only [hs, h1, false_or]
  by_cases h2 : l.size.toNat ≤ address.toNat - l.base.toNat
  · have : ¬(l.base.toNat ≤ address.toNat ∧ address.toNat < l.base.toNat + l.size.toNat) := by omega
    simp only [this, h2, ite_true, ite_false]
  have hs2 : (l.size - (address - l.base)).toNat =
      l.size.toNat - (address.toNat - l.base.toNat) := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hs]
  have hin : l.base.toNat ≤ address.toNat ∧ address.toNat < l.base.toNat + l.size.toNat := by omega
  simp only [hin, h2, hs2, and_self, ite_true, ite_false]
  by_cases h3 : address.toNat + length.toNat ≤ l.base.toNat + l.size.toNat
  · have : ¬l.size.toNat - (address.toNat - l.base.toNat) < length.toNat := by omega
    simp only [h3, this, ite_true, ite_false, hs, true_and]
    omega
  · have : l.size.toNat - (address.toNat - l.base.toNat) < length.toNat := by omega
    simp only [h3, this, ite_true, ite_false]

/-- An answer that is an offset is read as one. -/
theorem unpack_offset (i : Nat) {w : UInt64} (h : w.toNat < 2 ^ 64 - 4096) :
    unpack i w = .ok ⟨i, w.toNat⟩ := by
  have hn : ∀ x : UInt64, 2 ^ 64 - 4096 ≤ x.toNat → w ≠ x := by
    intro x hx he; subst he; omega
  unfold unpack
  rw [ite_eq_right (hn _ (by decide)), ite_eq_right (hn _ (by decide)),
    ite_eq_right (hn _ (by decide)),
    ite_eq_right (hn _ (by decide))]

/-- Nor is it taken for a refusal. -/
theorem offset_not_refused {w : UInt64} (h : w.toNat < 2 ^ 64 - 4096) :
    ¬(0xfffffffffffffffe : UInt64) ≤ w := by
  rw [UInt64.le_iff_toNat_le]
  have : (0xfffffffffffffffe : UInt64).toNat = 2 ^ 64 - 2 := rfl
  omega

/-- What the search and `within` come to: the specification's `locate`, then the
question's own test of the use. -/
theorem ask_eq {table : List Line} (o : Ordered (mapOf table)) (hcap : table.length < 65536)
    (address length : UInt64) (question : Line → UInt64)
    (check : Place → Use → Except Refusal Place)
    (hq : ∀ i l, table[i]? = some l →
      let w := Core.MemoryMap.within address l.base l.size length
      (0xfffffffffffffffe ≤ w → question l = w) ∧
        (w.toNat < 2 ^ 64 - 4096 → unpack i (question l) = check ⟨i, w.toNat⟩ (useOf l.use))) :
    ask table address question =
      match locate (mapOf table) ⟨address⟩ length.toNat with
      | .error e => .error e
      | .ok (p, e) => check p e.use := by
  obtain ⟨hlen, hbelow, habove⟩ := find_eq o hcap address
  have hget : ∀ {j : Nat} {e : Entry}, (mapOf table)[j]? = some e →
      ∃ l, table[j]? = some l ∧ l.entry = e := by
    intro j e h; simpa [mapOf] using h
  have hnone : (∀ e ∈ mapOf table, e.region.contains ⟨address⟩ = false) →
      locate (mapOf table) ⟨address⟩ length.toNat = .error .unmapped := by
    intro h
    unfold locate
    rw [List.findIdx?_eq_none_iff.mpr h]
  unfold ask
  generalize (find table address 16
    (Core.MemoryMap.search (UInt64.ofNat table.length))).toNat = r at hlen hbelow habove
  cases r with
  | zero =>
    rw [hnone]
    intro e he
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
    obtain ⟨l, hl, rfl⟩ := hget hj
    have := habove j l hl (Nat.zero_le _)
    unfold Line.entry Region.contains Ipa.toNat
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  | succ i =>
    have hi : i < table.length := by omega
    have hg := List.getElem?_eq_getElem hi
    simp only [hg]
    generalize table[i] = l at hg
    have hme : (mapOf table)[i]? = some l.entry := by simp [mapOf, hg]
    have hreg := o.regions _ (List.mem_of_getElem? hme)
    have hbase := hbelow i l hg (Nat.lt_succ_self i)
    have hw := within_eq l address length hreg.1 hreg.2
    have hql := hq i l hg
    simp only at hw hql ⊢
    generalize Core.MemoryMap.within address l.base l.size length = w at hw hql
    split at hw
    · rename_i hc
      have hc' := hc
      simp only [Region.contains, Bool.and_eq_true, decide_eq_true_eq] at hc'
      split at hw
      · rename_i hend
        rw [locate_complete o.wellFormed hme hc'.1 hc'.2 hend, hql.2 hw.2]
        simp only [hw.1, Line.entry, Ipa.toNat]
      · rename_i hend
        subst hw
        have hloc : locate (mapOf table) ⟨address⟩ length.toNat = .error .straddles := by
          have h0 := locate_complete (length := 0) o.wellFormed hme hc'.1 hc'.2
            (Nat.le_of_lt hc'.2)
          unfold locate at h0 ⊢
          split at h0
          · cases h0
          · rename_i k _
            split at h0
            · cases h0
            · split at h0
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h0
                rw [h0.2]
                exact ite_eq_right hend
              · cases h0
        rw [hloc, hql.1 (by decide)]
        rfl
    · rename_i hc
      subst hw
      rw [hnone, hql.1 (by decide)]
      · rfl
      · intro e he
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
        obtain ⟨x, hx, rfl⟩ := hget hj
        rcases Nat.lt_trichotomy j i with h | h | h
        · obtain ⟨h1, h1'⟩ := List.getElem?_eq_some_iff.mp hj
          obtain ⟨h2, h2'⟩ := List.getElem?_eq_some_iff.mp hme
          have := List.pairwise_iff_getElem.mp o.ascending j i h1 h2 h
          rw [h1', h2'] at this
          unfold Line.entry Region.endAddr Ipa.toNat at this
          unfold Line.entry Region.contains Region.endAddr Ipa.toNat
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at this ⊢
          omega
        · subst h
          rw [hg] at hx
          cases hx
          simpa using hc
        · have := habove j x hx h
          unfold Line.entry Region.contains Ipa.toNat
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          omega

/-- The word an access's width and direction are passed as. -/
noncomputable def accessWord (width : Width) (write : Bool) : UInt64 :=
  (match width with | .byte => 0 | .half => 1 | .word => 2 | .double => 3) +
    if write then 4 else 0

/-- **Refinement**, for an access an instruction made. -/
theorem access_eq_spec {table : List Line} (o : Ordered (mapOf table))
    (hcap : table.length < 65536) (address : UInt64) (width : Width) (write : Bool) :
    ask table address (fun l =>
        Core.MemoryMap.access address l.base l.size l.use (accessWord width write)) =
      resolve (mapOf table) ⟨address⟩ width write := by
  have hlen : ((1 : UInt64) <<< (accessWord width write &&& 3)).toNat = width.bytes := by
    cases width <;> cases write <;> rfl
  have hdir : (accessWord width write &&& 4 == 0) = !write := by
    cases width <;> cases write <;> rfl
  rw [ask_eq o hcap address ((1 : UInt64) <<< (accessWord width write &&& 3)) _
    (fun p u => match u with
      | .ram => .ok p
      | .rom => if write then .error .notAllowed else .ok p
      | .device _ => if p.offset % width.bytes = 0 then .ok p else .error .misaligned),
    hlen]
  · rfl
  · intro i l _
    unfold Core.MemoryMap.access
    simp only [hdir]
    generalize Core.MemoryMap.within address l.base l.size _ = w
    refine ⟨fun h => by simp [h], fun h => ?_⟩
    have hmod : (w % (1 : UInt64) <<< (accessWord width write &&& 3) == 0) =
        decide (w.toNat % width.bytes = 0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt64.toNat_inj, UInt64.toNat_mod,
        hlen]
      rfl
    rw [hmod]
    simp only [offset_not_refused h, decide_false, Bool.false_or, useOf, beq_iff_eq]
    by_cases h0 : l.use = 0
    · simp only [h0, ite_true, unpack_offset i h]
    by_cases h1 : l.use = 1
    · simp only [h1, ite_true]
      cases write
      · exact unpack_offset i h
      · rfl
    simp only [h0, h1, ite_false, decide_eq_true_eq]
    split
    · exact unpack_offset i h
    · rfl

/-- **Refinement**, for a buffer the guest named. -/
theorem buffer_eq_spec {table : List Line} (o : Ordered (mapOf table))
    (hcap : table.length < 65536) (address length : UInt64) :
    ask table address (fun l => Core.MemoryMap.buffer address l.base l.size l.use length) =
      resolveRam (mapOf table) ⟨address⟩ length.toNat := by
  rw [ask_eq o hcap address length _
    (fun p u => if u = .ram then .ok p else .error .notAllowed)]
  · rfl
  · intro i l _
    unfold Core.MemoryMap.buffer
    simp only
    generalize Core.MemoryMap.within address l.base l.size length = w
    refine ⟨fun h => by simp [h], fun h => ?_⟩
    simp only [offset_not_refused h, decide_false, Bool.false_or, useOf, beq_iff_eq]
    by_cases h0 : l.use = 0
    · simp only [h0, ite_true, unpack_offset i h]
    have hu : (if l.use = 1 then Use.rom else .device (l.use.toNat - 2)) ≠ .ram := by
      split <;> simp
    simp only [h0, ite_false, hu]
    rfl

end Odo.Refinement.MemoryMap
