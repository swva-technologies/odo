-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/
import Odo.Manifest.Theorems
import Odo.Socket.Refinement
import Odo.Socket.Spec
import Odo.VirtioDevice.Theorems

/-!
# Sockets between machines: theorems

A packet reaches only a machine that the manifest permits, under its sender's own number, and its
data arrives whole and in order.  A connection that is not permitted is refused.
-/

namespace Odo.Spec.Socket

open Odo.Refinement.Socket (number_below)
open Odo.Spec.VirtioDevice

/-! ## Who gets what -/

/-- What an accepted header says, by its bytes. -/
private theorem parsed {own : Nat} {bytes : List UInt8} {p : SocketHeader}
    (h : parseSocket own bytes = .ok p) :
    socketHeader ≤ bytes.length ∧ number bytes 28 2 = 1 ∧ number bytes 0 8 = own ∧
      p.destination = number bytes 8 8 ∧ p.length = number bytes 24 4 ∧
      SocketOperation.ofCode? (number bytes 30 2) (number bytes 32 4) = some p.operation := by
  unfold parseSocket at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i h1 h2 h3
  split at h
  · cases h
  · rename_i o ho
    cases h
    exact ⟨Nat.le_of_not_lt h1, Decidable.not_not.mp h2, Decidable.not_not.mp h3, rfl, rfl, ho⟩

/-- What a packet that is passed on says: it is its sender's, and names its receiver. -/
theorem pass_sound {reach : Nat → Bool} {own readable writable receiver : Nat} {bytes : List UInt8}
    (h : action reach own bytes readable writable = .pass receiver) :
    reach receiver = true ∧ number bytes 0 8 = address own ∧
      number bytes 8 8 = address receiver ∧ number bytes 24 4 ≤ readable - socketHeader ∧
      (number bytes 24 4 ≠ 0 → number bytes 30 2 = 5) := by
  unfold action at h
  split at h
  · cases h
  split at h
  · cases h
  · cases h
  · cases h
  · rename_i p hp
    obtain ⟨-, -, hs, hd, hl, ho⟩ := parsed hp
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · rename_i h1 h2 h3
      cases h
      refine ⟨h3.2, hs, ?_, ?_, fun hz => ?_⟩
      · unfold address; omega
      · rw [← hl]; exact Nat.le_of_not_lt h1
      · rw [hl] at h2
        have hop : p.operation = .data := Decidable.byContradiction fun e => h2 ⟨e, hz⟩
        rw [hop] at ho
        revert ho
        generalize number bytes 30 2 = code
        unfold SocketOperation.ofCode?
        split <;> simp
    · split at h <;> cases h

/-- **Sockets add no flow**: whoever gets something because of a packet is a machine that its sender
reaches, or the sender itself. -/
theorem delivered_respects_reach {reach : Nat → Bool}
    {own readable writable piece receiver : Nat} {bytes header : List UInt8}
    (h : delivered reach own bytes readable writable piece = some (receiver, header)) :
    reach receiver = true ∨ receiver = own := by
  unfold delivered at h
  split at h
  · rename_i ha
    cases h
    exact .inl (pass_sound ha).1
  · cases h; exact .inr rfl
  · cases h
  · cases h

/-- The two addresses at the front of a header. -/
private theorem addresses {a b : Nat} (rest : List UInt8) (ha : a < 256 ^ 8) (hb : b < 256 ^ 8) :
    number (encode 8 a ++ (encode 8 b ++ rest)) 0 8 = a ∧
      number (encode 8 a ++ (encode 8 b ++ rest)) 8 8 = b := by
  have h1 := number_encode 8 a [] (encode 8 b ++ rest) ha
  have h2 := number_encode 8 b (encode 8 a) rest hb
  rw [encode_length, List.append_assoc] at h2
  exact ⟨by simpa using h1, h2⟩

/-- **No machine speaks as another**: what another machine gets says that it is from whoever sent it.
Whatever anyone gets is a whole header and names the one that gets it. -/
theorem source_is_the_senders {reach : Nat → Bool}
    {own readable writable piece receiver : Nat} {bytes header : List UInt8} (ho : own < 2 ^ 32)
    (h : delivered reach own bytes readable writable piece = some (receiver, header)) :
    header.length = socketHeader ∧ number header 8 8 = address receiver ∧
      (receiver ≠ own → number header 0 8 = address own) := by
  have low := fun start => number_below bytes start 8
  have hown : address own < 256 ^ 8 := by unfold address; omega
  unfold delivered at h
  split at h
  · rename_i ha
    cases h
    obtain ⟨-, hs, hd, -⟩ := pass_sound ha
    refine ⟨by simp only [passed, List.length_append, encode_length]; rfl, ?_⟩
    have := addresses (a := number bytes 0 8) (b := number bytes 8 8) (encode 8 (number bytes 16 8) ++
      (encode 4 piece ++ (encode 2 (number bytes 28 2) ++ (encode 2 (number bytes 30 2) ++
        (encode 4 (if number bytes 30 2 = 4 then number bytes 32 4 % 4 else 0) ++
          (encode 4 (number bytes 36 4) ++ encode 4 (number bytes 40 4))))))) (low 0) (low 8)
    simp only [passed, List.append_assoc]
    exact ⟨this.2.trans hd, fun _ => this.1.trans hs⟩
  · cases h
    refine ⟨by simp only [answered, List.length_append, encode_length]; rfl, ?_,
      fun e => absurd rfl e⟩
    simp only [answered, List.append_assoc]
    exact (addresses _ (low 8) hown).2
  · cases h
  · cases h

/-- **What the manifest does not permit is refused at once**: a request for a connection to a machine
that its sender does not reach is answered with a reset, and nobody else hears of it. -/
theorem refused_at_once {reach : Nat → Bool} {own readable piece : Nat} {bytes : List UInt8}
    {p : SocketHeader} (hp : parseSocket (address own) bytes = .ok p) (hr : p.operation = .request)
    (hl : p.length = 0) (h : 3 ≤ p.destination → reach (p.destination - 3) = false) :
    delivered reach own bytes readable 0 piece = some (own, answered own bytes) := by
  have hn : ¬(3 ≤ p.destination ∧ reach (p.destination - 3) = true) := by
    rintro ⟨h1, h2⟩; rw [h h1] at h2; cases h2
  have : action reach own bytes readable 0 = .reset := by
    unfold action
    rw [ite_eq_right (by decide), hp]
    simp [hl, hr, hn]
  rw [delivered, this]

/-- No reset is answered with a reset, so none follows another for ever. -/
theorem reset_unanswered {reach : Nat → Bool} {own readable writable : Nat} {bytes : List UInt8}
    (ht : number bytes 28 2 = 1) (h : number bytes 30 2 = 3) :
    action reach own bytes readable writable ≠ .reset := by
  unfold action
  split
  · simp
  split
  · simp
  · rename_i hp
    unfold parseSocket at hp
    split at hp
    · cases hp
    · rw [ite_eq_right (not_not_intro ht)] at hp
      split at hp
      · cases hp
      · split at hp <;> cases hp
  · simp
  · rename_i p hp
    have ho := (parsed hp).2.2.2.2.2
    rw [h] at ho
    have ho : p.operation = .reset := (Option.some.inj ho).symm
    simp only [ho]
    split
    · simp
    split
    · simp
    split <;> simp

/-! ## The data -/

/-- The pieces that a receiver has got are the start of the data. -/
theorem carry_prefix (data : List UInt8) (rooms : List Nat) :
    (carry data rooms).flatten <+: data := by
  induction rooms generalizing data with
  | nil => exact List.nil_prefix
  | cons room rest ih =>
    unfold carry
    split
    · exact List.nil_prefix
    · rename_i n _
      split
      · rw [List.flatten_cons, List.flatten_nil, List.append_nil]; exact List.take_prefix _ _
      · obtain ⟨more, hm⟩ := ih (data.drop n)
        exact ⟨more, by rw [List.flatten_cons, List.append_assoc, hm, List.take_append_drop]⟩

/-- **The data arrives whole, in order and once**, after at most as many chains with room for some of
it as it has bytes, and after one if it has none. -/
theorem carry_whole (data : List UInt8) (rooms : List Nat) (h : ∀ r ∈ rooms, socketHeader < r)
    (enough : data.length ≤ rooms.length) (some : rooms ≠ []) :
    (carry data rooms).flatten = data := by
  induction rooms generalizing data with
  | nil => exact absurd rfl some
  | cons room rest ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    have hp : piece data.length room = .some (min data.length (room - socketHeader)) := by
      unfold piece
      rw [ite_eq_right]
      omega
    unfold carry
    rw [hp]
    simp only
    split
    · rename_i hn
      rw [List.flatten_cons, List.flatten_nil, List.append_nil, List.take_of_length_le hn]
    · rename_i hn
      have hs : (data.drop (min data.length (room - socketHeader))).length ≤ rest.length := by
        rw [List.length_drop]
        simp only [List.length_cons] at enough
        omega
      have hr : rest ≠ [] := by
        rintro rfl
        rw [List.length_drop] at hs
        simp only [List.length_nil] at hs
        omega
      rw [List.flatten_cons, ih _ h2 hs hr, List.take_append_drop]

/-! ## With a manifest -/

open Odo.Spec.Manifest (Manifest Machine flowsTo)

/-- A flow that the manifest declares is one that the labels permit. -/
private theorem flows_labels {m : Manifest} (w : m.WellFormed) {a b : Machine}
    (h : flows m a b = true) :
    ∃ c d, m.domains[(m.domainOf a.monitor.toNat).toNat]? = some c ∧
      m.domains[(m.domainOf b.monitor.toNat).toNat]? = some d ∧ flowsTo c.label d.label = true := by
  unfold flows at h
  generalize (m.domainOf b.monitor.toNat).toNat = j at h ⊢
  cases hc : m.domains[(m.domainOf a.monitor.toNat).toNat]? with
  | none => simp [hc] at h
  | some c =>
    simp only [hc, Option.map_some, Option.getD_some] at h
    have mc := List.mem_of_getElem? hc
    have small : j < m.domains.length := by
      have := (w.labels c mc).2
      refine Nat.lt_of_not_le fun hl => ?_
      have := Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) hl)
      have := Nat.testBit_lt_two_pow this
      simp [Odo.Spec.Manifest.Domain.reaches, this] at h
    have hd := List.getElem?_eq_getElem small
    exact ⟨c, _, rfl, hd, (w.flows c mc _ _ hd).mp h⟩

/-- **Sockets only join machines that may tell each other anything**: if one reaches another in a system
with a well-formed manifest, both have a socket device, and the labels let information flow both ways. -/
theorem reach_respects_labels {m : Manifest} (w : m.WellFormed) {i j : Nat}
    (h : reachOf m i j = true) :
    i ≠ j ∧ ∃ a b c d, m.machines[i]? = some a ∧ m.machines[j]? = some b ∧
      a.sockets = true ∧ b.sockets = true ∧
      m.domains[(m.domainOf a.monitor.toNat).toNat]? = some c ∧
      m.domains[(m.domainOf b.monitor.toNat).toNat]? = some d ∧
      flowsTo c.label d.label = true ∧ flowsTo d.label c.label = true := by
  unfold reachOf at h
  split at h
  · rename_i a b ha hb
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    obtain ⟨⟨⟨⟨hn, h1⟩, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨c, d, hc, hd, h5⟩ := flows_labels w h3
    obtain ⟨d', c', hd', hc', h6⟩ := flows_labels w h4
    rw [hc] at hc'; rw [hd] at hd'
    cases hc'; cases hd'
    exact ⟨hn, a, b, c, d, ha, hb, h1, h2, hc, hd, h5, h6⟩
  · cases h

/-- Whoever reaches a machine is reached by it, so a stream has both its ways. -/
theorem reach_both (m : Manifest) (i j : Nat) : reachOf m i j = reachOf m j i := by
  unfold reachOf
  cases m.machines[i]? <;> cases m.machines[j]? <;> simp only
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, bne_iff_ne]
  constructor <;> rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ <;>
    exact ⟨⟨⟨⟨h1.symm, h3⟩, h2⟩, h5⟩, h4⟩

/-- No two machines have the same number. -/
theorem address_injective {i j : Nat} (h : address i = address j) : i = j :=
  Nat.add_right_cancel h

end Odo.Spec.Socket
