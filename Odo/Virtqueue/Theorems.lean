-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Virtqueue.Refinement

/-!
# The split virtqueue: theorems
-/

namespace Odo.Spec.Virtqueue

open Odo.Spec.MemoryMap

/-! ## What holds -/

/-- Numbers below `n` with none repeated are at most `n` many. -/
theorem nodup_length_le : ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n
  | 0, l, _, h => by
    cases l with
    | nil => exact Nat.le_refl 0
    | cons x _ => exact absurd (h x List.mem_cons_self) (Nat.not_lt_zero x)
  | n + 1, l, hd, h => by
    have ih := nodup_length_le n (l.erase n) (hd.erase n) fun x hx => by
      have := h x (List.mem_of_mem_erase hx)
      have hne : x ≠ n := fun he => hd.not_mem_erase (he ▸ hx)
      omega
    rw [List.length_erase] at ih
    split at ih <;> omega

/-- **What an accepted chain is, against any memory.**  Its entries are in the
table and none repeats, so it is acyclic and no longer than the queue; every
buffer lies in one region of RAM; the readable buffers come first; and it is
not empty. -/
theorem walk_sound {m : Map} (wf : WellFormed m) {size : Nat} {reads : Reads} {head : Nat}
    {chain : List Buffer} (h : walk m size reads head = .ok chain) :
    chain.length ≤ size ∧ (chain.map (·.entry)).Nodup ∧ (∀ b ∈ chain, b.entry < size) ∧
      (∀ b ∈ chain, ∃ e, m[b.place.index]? = some e ∧ e.use = .ram ∧
        b.place.offset + b.length ≤ e.region.size.toNat) ∧
      chain.Pairwise (fun earlier later => earlier.writable = true → later.writable = true) ∧
      total chain.reverse ≤ 2 ^ 32 := by
  have hs := walkFrom_sound wf (size + 1) [] head
    ⟨by simp, List.nodup_nil, by simp, List.Pairwise.nil, Nat.zero_le _⟩ h
  have hd : (chain.map (·.entry)).Nodup := by
    have := hs.distinct
    rw [List.map_reverse] at this
    exact (List.pairwise_reverse.mp this).imp Ne.symm
  have ht : ∀ b ∈ chain, b.entry < size := fun b hb => hs.inTable b (List.mem_reverse.mpr hb)
  refine ⟨?_, hd, ht, fun b hb => hs.inRam b (List.mem_reverse.mpr hb),
    List.pairwise_reverse.mp hs.ordered, hs.bounded⟩
  have := nodup_length_le size (chain.map (·.entry)) hd fun x hx => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact ht b hb
  rwa [List.length_map] at this

/-- A walk depends on at most `size + 1` reads, one for each position: memory
that answers those alike gives the same result, so nothing is fetched twice. -/
theorem walkFrom_single_fetch {m : Map} {size : Nat} {reads reads' : Reads} :
    ∀ (fuel : Nat) (sofar : List Buffer) (entry : Nat),
      (∀ k i, sofar.length ≤ k → k < sofar.length + fuel → reads k i = reads' k i) →
        walkFrom m size reads fuel sofar entry = walkFrom m size reads' fuel sofar entry
  | 0, _, _, _ => rfl
  | fuel + 1, sofar, entry, h => by
    unfold walkFrom
    simp only [h sofar.length entry (Nat.le_refl _) (by omega)]
    split
    · rfl
    · split
      · refine walkFrom_single_fetch fuel _ _ fun k i hk hk' => h k i ?_ ?_ <;>
          simp only [List.length_cons] at hk hk' <;> omega
      · rfl

/-- A chain that is taken starts at an entry of the table, and is what `walk` accepts. -/
theorem take_walks {m : Map} {p p' : Position} {published : UInt16} {heads : Nat → UInt16}
    {reads : Reads} {c : Chain} (h : take m p published heads reads = .ok (some c, p')) :
    walk m p.size reads c.head = .ok c.buffers ∧ p' = { p with taken := p.taken + 1 } := by
  unfold take at h
  split at h
  · cases h
  · cases h
  · simp only at h
    split at h
    · cases h
    · rename_i hw
      cases h
      exact ⟨hw, rfl⟩

/-- `crosses` is right: with `event` the `k`-th index from `old`, a move of
fewer than 2^16 notifies exactly when it passes that index. -/
theorem crosses_iff (old event : UInt16) (moved : Nat) (h : moved < 2 ^ 16) :
    crosses event old (old + UInt16.ofNat moved) = true ↔ (event - old).toNat < moved := by
  have ho := old.toNat_lt
  have he := event.toNat_lt
  simp only [crosses, decide_eq_true_eq, UInt16.lt_iff_toNat_lt, UInt16.toNat_sub, UInt16.toNat_add,
    UInt16.toNat_ofNat', UInt16.toNat_one]
  omega

/-- **An interrupt is sent exactly when one is due**: when the chain whose index the
driver named is among those given back since this was last asked, however many they are. -/
theorem signal_iff (p : Position) (event : UInt16) :
    (signal p (.index event)).1 = true ↔
      ∃ k < p.owed, p.returned - .ofNat p.owed + .ofNat k = event := by
  simp only [signal, decide_eq_true_eq]
  generalize p.returned - .ofNat p.owed = old
  constructor
  · intro h
    refine ⟨_, h, ?_⟩
    rw [UInt16.ofNat_toNat, UInt16.add_comm, UInt16.sub_add_cancel]
  · rintro ⟨k, hk, rfl⟩
    refine Nat.lt_of_le_of_lt ?_ hk
    rw [UInt16.add_comm, UInt16.add_sub_cancel, UInt16.toNat_ofNat']
    exact Nat.mod_le _ _

/-- For fewer than 2^16 chains that is the test the virtio standard gives. -/
theorem signal_eq_crosses (p : Position) (event : UInt16) (h : p.owed < 2 ^ 16) :
    (signal p (.index event)).1 = crosses event (p.returned - .ofNat p.owed) p.returned := by
  rw [Bool.eq_iff_iff]
  have := crosses_iff (p.returned - .ofNat p.owed) event p.owed h
  rw [UInt16.sub_add_cancel] at this
  rw [this, signal, decide_eq_true_eq]

/-- **A device that sleeps is woken.**  It wrote `listen` and then saw that no chain
waits.  The driver, which last asked when its index was `old`, publishes `more` chains:
its own test says to tell the device. -/
theorem listen_hears (p : Position) {old : UInt16} {before more : Nat}
    (hold : old + .ofNat before = p.taken) (hmore : 0 < more) (h : before + more < 2 ^ 16) :
    crosses (listen p) old (p.taken + .ofNat more) = true := by
  have := crosses_iff old (listen p) (before + more) h
  rw [UInt16.ofNat_add, ← UInt16.add_assoc, hold] at this
  rw [this, listen, ← hold, UInt16.add_comm, UInt16.add_sub_cancel, UInt16.toNat_ofNat']
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

end Odo.Spec.Virtqueue

namespace Odo.Refinement.Virtqueue

open Odo.Spec.Virtqueue
open Odo.Spec.MemoryMap (Ordered resolveRam)
open Odo.Refinement.MemoryMap (Line mapOf ask buffer_eq_spec)
open Odo.Refinement.Distributor (shl_testBit shr_testBit)

/-! ## Bounded work -/

private theorem walkFrom_bounded (table : List Line) {count : Nat} {size : UInt64}
    (hs : size.toNat ≤ 64 * count) (words : Words) :
    ∀ (fuel : Nat) {seen : List UInt64} {walk : UInt64} {sofar : List Buffer} (entry : UInt64),
      Marks count seen sofar → (sofar.map (·.entry)).Nodup →
      (∀ b ∈ sofar, b.entry < size.toNat) →
      let r := walkFrom table size words fuel seen walk sofar entry
      r.2 ≤ size.toNat ∧ ∀ chain, r.1 = .ok chain → r.2 = chain.length
  | fuel, seen, walk, sofar, entry, h, hd, ht => by
    have hlen : ∀ l : List Buffer, (l.map (·.entry)).Nodup → (∀ b ∈ l, b.entry < size.toNat) →
        l.length ≤ size.toNat := by
      intro l hd ht
      rw [← List.length_map (f := (·.entry))]
      refine nodup_length_le size.toNat _ hd fun x hx => ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      exact ht b hb
    cases fuel with
    | zero => exact ⟨hlen sofar hd ht, fun _ h => nomatch h⟩
    | succ fuel =>
      simp only [walkFrom, admit_eq h hs]
      by_cases h1 : size.toNat ≤ entry.toNat
      · simp only [h1, ite_true]
        exact ⟨hlen sofar hd ht, fun _ h => nomatch h⟩
      by_cases h2 : sofar.any (·.entry == entry.toNat)
      · simp only [h1, h2, ite_true, ite_false]
        exact ⟨hlen sofar hd ht, fun _ h => nomatch h⟩
      simp only [h1, h2, ite_false, Bool.false_eq_true,
        ite_eq_right (show ¬(0 : UInt64) = 1 by decide),
          ite_eq_right (show ¬(0 : UInt64) = 2 by decide)]
      -- One more entry that no other buffer has.
      have more : ∀ b : Buffer, b.entry = entry.toNat →
          ((b :: sofar).map (·.entry)).Nodup ∧ ∀ x ∈ b :: sofar, x.entry < size.toNat := by
        intro b hb
        simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and] at h2
        refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hd⟩, fun x hx => ?_⟩
        · obtain ⟨x, hx, he⟩ := List.mem_map.mp hm
          exact h2 x hx (he.trans hb)
        · rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · exact ht x hx
      have hone : sofar.length + 1 ≤ size.toNat := by
        obtain ⟨a, b⟩ := more ⟨entry.toNat, ⟨0, 0⟩, 0, false⟩ rfl
        exact hlen _ a b
      split
      · exact ⟨hone, fun _ h => nomatch h⟩
      · split
        · exact ⟨hone, fun _ h => nomatch h⟩
        · split
          · refine ⟨hone, fun chain hc => ?_⟩
            cases hc
            simp
          · refine walkFrom_bounded table hs words fuel _ (mark_eq h (by omega) rfl) ?_ ?_
            · exact (more _ rfl).1
            · exact (more _ rfl).2

/-- **A walk's work is bounded by the queue's size**, whatever the guest does: it reads
at most as many descriptors as the queue has, and one for each buffer it accepts. -/
theorem walk_bounded (table : List Line) {count : Nat} {size : UInt64}
    (hs : size.toNat ≤ 64 * count) (words : Words) (head : UInt64) :
    (walk table count size words head).2 ≤ size.toNat ∧
      ∀ chain, (walk table count size words head).1 = .ok chain →
        (walk table count size words head).2 = chain.length :=
  walkFrom_bounded table hs words _ head (marks_nil count) List.nodup_nil (by simp)

end Odo.Refinement.Virtqueue
