-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Manifest.Theorems
import Odo.Switch.Refinement

/-!
# The switch between machines: theorems

`forward_respects_flows` is about one frame, and `heard_from_flows_only` about any run of them:
what waits at a port is what it would be if nobody had sent anything but those from whom frames
may flow there.
-/

namespace Odo.Spec.Switch

/-! ## One frame -/

/-- The ports that a frame goes out at are those it is delivered to. -/
theorem mem_receivers {s : Switch} {i j destination source : Nat} :
    j ∈ s.receivers i destination source ↔ s.delivers i j destination source = true := by
  unfold Switch.receivers
  rw [List.mem_filter, List.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  unfold Switch.delivers at h
  cases ha : s.addresses[j]? with
  | none => simp [ha] at h
  | some a => exact (List.getElem?_eq_some_iff.mp ha).1

/-- **A frame follows the flows**: it goes out only where frames may flow from the port that it
came in at, and not at that port itself. -/
theorem forward_respects_flows {s : Switch} {i j destination source : Nat}
    (h : j ∈ s.receivers i destination source) : s.flows i j = true ∧ j ≠ i := by
  have h := mem_receivers.mp h
  simp only [Switch.delivers, Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨h.1.1.2, fun e => h.1.1.1 e.symm⟩

/-- **Nobody speaks under another's name**: a frame that arrives anywhere has the address of the
port it came in at. -/
theorem source_is_the_senders {s : Switch} {i j destination source : Nat}
    (h : j ∈ s.receivers i destination source) : s.addresses[i]? = some source := by
  have h := mem_receivers.mp h
  simp only [Switch.delivers, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

/-- A frame for one machine reaches no other. -/
theorem only_the_addressee {s : Switch} {i j destination source : Nat}
    (single : isGroup destination = false) (h : j ∈ s.receivers i destination source) :
    s.addresses[j]? = some destination := by
  have h := mem_receivers.mp h
  cases ha : s.addresses[j]? <;> simp_all [Switch.delivers]

/-- So it reaches at most one. -/
theorem at_most_one {s : Switch} (v : s.Valid) {i destination source : Nat}
    (single : isGroup destination = false) {j k : Nat}
    (hj : j ∈ s.receivers i destination source) (hk : k ∈ s.receivers i destination source) :
    j = k := by
  have aj := only_the_addressee single hj
  have ak := only_the_addressee single hk
  obtain ⟨lj, ej⟩ := List.getElem?_eq_some_iff.mp aj
  exact (List.Nodup.getElem?_inj lj v.distinct).mp (aj.trans ak.symm)

/-- **What is permitted works**: an honest frame reaches the port that has its destination, and
one for a group reaches every port, wherever frames may flow. -/
theorem reaches {s : Switch} {i j destination source address : Nat} (other : i ≠ j)
    (flow : s.flows i j = true) (honest : s.addresses[i]? = some source)
    (there : s.addresses[j]? = some address)
    (meant : isGroup destination = true ∨ destination = address) :
    j ∈ s.receivers i destination source := by
  rw [mem_receivers]
  simp only [Switch.delivers, there, honest, flow, Bool.and_eq_true, bne_iff_ne, ne_eq, other,
    not_false_eq_true, beq_self_eq_true, Bool.or_eq_true, beq_iff_eq, and_self, true_and]
  exact meant

/-! ## Many -/

/-- One step that does not concern a port changes nothing there. -/
theorem unconcerned {s : Switch} {room j : Nat} {step : Step} (h : s.concerns j step = false)
    (waiting : Waiting) : s.after room waiting step j = waiting j := by
  cases step with
  | send i frame =>
    have : s.delivers i j frame.destination frame.source = false := by
      simp [Switch.delivers, show s.flows i j = false from h]
    simp [Switch.after, this]
  | take i =>
    have : i ≠ j := by simpa [Switch.concerns] using h
    simp [Switch.after, this]

/-- What a step does at a port depends only on what waits there. -/
theorem after_congr {s : Switch} {room j : Nat} {a b : Waiting} (h : a j = b j) (step : Step) :
    s.after room a step j = s.after room b step j := by
  cases step <;> simp [Switch.after, h]

private theorem run_congr {s : Switch} {room j : Nat} (steps : List Step) {a b : Waiting}
    (h : a j = b j) : s.run room a steps j = s.run room b (steps.filter (s.concerns j)) j := by
  induction steps generalizing a b with
  | nil => exact h
  | cons step steps ih =>
    cases hc : s.concerns j step with
    | true =>
      rw [List.filter_cons_of_pos hc]
      exact ih (after_congr h step)
    | false =>
      rw [List.filter_cons_of_neg (by simp [hc])]
      exact ih ((unconcerned hc a).trans h)

/-- **A port hears only those who may reach it**: whatever happens at the switch, what waits at
a port is what it would be if only the steps that concern it had happened.  Neither what others
send nor whether they take what waits for them changes it. -/
theorem heard_from_flows_only (s : Switch) (room j : Nat) (waiting : Waiting)
    (steps : List Step) :
    s.run room waiting steps j = s.run room waiting (steps.filter (s.concerns j)) j :=
  run_congr steps rfl

/-- **Nothing grows**: at no port do more frames wait than it has room for. -/
theorem waiting_bounded {s : Switch} {room : Nat} {waiting : Waiting}
    (h : ∀ j, (waiting j).length ≤ room) (steps : List Step) (j : Nat) :
    (s.run room waiting steps j).length ≤ room := by
  induction steps generalizing waiting with
  | nil => exact h j
  | cons step steps ih =>
    refine ih fun j => ?_
    have := h j
    cases step <;> simp only [Switch.after] <;> split <;> simp <;> omega

/-- Every frame that waits at a port, and did not before, was sent from where frames may flow
to it, under the address of whoever sent it. -/
theorem heard_was_sent {s : Switch} {room : Nat} {waiting : Waiting} {steps : List Step}
    {j : Nat} {frame : Frame} (h : frame ∈ s.run room waiting steps j) :
    frame ∈ waiting j ∨ ∃ i, .send i frame ∈ steps ∧ s.flows i j = true ∧
      s.addresses[i]? = some frame.source := by
  induction steps generalizing waiting with
  | nil => exact .inl h
  | cons step steps ih =>
    rcases ih h with h | ⟨i, hi, rest⟩
    · cases step with
      | send i sent =>
        simp only [Switch.after] at h
        split at h
        · rename_i hd
          rcases List.mem_append.mp h with h | h
          · exact .inl h
          · cases List.mem_singleton.mp h
            have hr := mem_receivers.mpr hd.1
            exact .inr ⟨i, .head _, (forward_respects_flows hr).1, source_is_the_senders hr⟩
        · exact .inl h
      | take i =>
        simp only [Switch.after] at h
        split at h
        · exact .inl (List.mem_of_mem_drop h)
        · exact .inl h
    · exact .inr ⟨i, .tail _ hi, rest⟩

/-! ## With a manifest -/

open Odo.Spec.Manifest (Manifest flowsTo)

/-- **The switch adds no flow**: on one built from a well-formed manifest, a frame goes only
where the labels let information flow. -/
theorem forward_respects_labels {m : Manifest} (w : m.WellFormed) {ports : List Port}
    {i j destination source : Nat}
    (h : j ∈ (ofDomains m.domains ports).receivers i destination source) :
    ∃ a b c d, ports[i]? = some a ∧ ports[j]? = some b ∧ m.domains[a.domain]? = some c ∧
      m.domains[b.domain]? = some d ∧ flowsTo c.label d.label = true := by
  have hf := (forward_respects_flows h).1
  simp only [ofDomains] at hf
  split at hf
  · rename_i a b ha hb
    cases hc : m.domains[a.domain]? with
    | none => simp [hc] at hf
    | some c =>
      simp only [hc, Option.map_some, Option.getD_some] at hf
      have mc := List.mem_of_getElem? hc
      have small : b.domain < m.domains.length := by
        have := (w.labels c mc).2
        refine Nat.lt_of_not_le fun hl => ?_
        have := Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) hl)
        have := Nat.testBit_lt_two_pow this
        simp [Odo.Spec.Manifest.Domain.reaches, this] at hf
      have hd := List.getElem?_eq_getElem small
      exact ⟨a, b, c, _, ha, hb, hc, hd, (w.flows c mc _ _ hd).mp hf⟩
  · cases hf

/-- **A well-formed manifest gives a switch that is one**: every address is a machine's own, and
no two machines have the same. -/
theorem ofManifest_valid {m : Manifest} (w : m.WellFormed) : (ofManifest m).Valid := by
  constructor
  · intro a ha
    simp only [ofManifest, ofDomains, portsOf, List.mem_map, List.mem_filterMap] at ha
    obtain ⟨p, ⟨k, hk, hp⟩, rfl⟩ := ha
    split at hp
    · cases hp
    · cases hp
      have := (w.machines k hk).2.2.2.2
      simp [isGroup, this]
  · simp only [ofManifest, ofDomains, portsOf, List.Nodup, List.pairwise_map,
      List.pairwise_filterMap]
    refine w.addressesOnce.imp fun {a b} h p hp q hq => ?_
    split at hp <;> split at hq <;> cases hp <;> cases hq
    next ha _ => exact fun e => h ha (UInt64.toNat_inj.mp e)

end Odo.Spec.Switch
