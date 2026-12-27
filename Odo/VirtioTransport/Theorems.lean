-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.VirtioTransport.Refinement

/-!
# The virtio-mmio transport: theorems
-/

namespace Odo.Spec.VirtioTransport

open Odo.Spec.Decode (Width)
open Odo.Spec.GuestMem (Region)
open Odo.Spec.MemoryMap

/-! ## What holds -/

/-- A write to the status register resets, stays, or takes the one next step:
no value takes a step out of order. -/
theorem writeStatus_in_order (d : Device) (s : State) (value : Nat) :
    (writeStatus d s value).1.phase = .reset ∨ (writeStatus d s value).1.phase = s.phase ∨
      s.phase.next = some (writeStatus d s value).1.phase := by
  unfold writeStatus
  split
  · exact .inl rfl
  · split
    · exact .inr (.inl rfl)
    · split
      · exact .inr (.inl rfl)
      · split
        · rename_i p hp
          split
          · unfold advance
            split
            · split
              · exact .inr (.inr hp)
              · exact .inr (.inl rfl)
            · exact .inr (.inr hp)
            · exact .inr (.inr hp)
          · exact .inr (.inl rfl)
        · exact .inr (.inl rfl)

/-- The state after reset is well formed. -/
theorem reset_wellFormed (m : Map) (d : Device) (generation : Nat) (releasing : Bool := false) :
    WellFormed m d (State.reset d generation releasing) := by
  have off : ∀ q ∈ (State.reset d generation releasing).queues, q.ready = false := by
    intro q hq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
    rfl
  exact ⟨(fun h => nomatch h), fun _ => off, fun i q hq hr =>
    absurd ((off q (List.mem_of_getElem? hq)).symm.trans hr) (by decide), fun _ => rfl⟩

/-- Writing the selected queue's description keeps the state well formed,
because the queue stays off. -/
theorem setQueue_wellFormed {m : Map} {d : Device} {s : State} (wf : WellFormed m d s)
    {f : Queue → Queue} (hf : ∀ q, (f q).ready = q.ready) : WellFormed m d (setQueue s f) := by
  unfold setQueue
  split
  · exact wf
  · rename_i q hq
    split
    · rename_i h
      have hoff : (f q).ready = false := (hf q).trans h.2
      refine ⟨wf.features, fun he => ?_, fun i q' hi hr => ?_, wf.waits⟩
      · rw [h.1] at he; cases he
      · rw [List.getElem?_set] at hi
        split at hi
        · split at hi
          · cases hi; rw [hoff] at hr; cases hr
          · cases hi
        · exact wf.queues i q' hi hr
    · exact wf

/-- Turning a queue off keeps the state well formed. -/
theorem off_wellFormed {m : Map} {d : Device} {s : State} (wf : WellFormed m d s) (i : Nat)
    (q : Queue) :
    WellFormed m d { s with queues := s.queues.set i { q with ready := false } } := by
  refine ⟨wf.features, fun he q' hq' => ?_, fun j q' hj hr => ?_, wf.waits⟩
  · rcases List.mem_or_eq_of_mem_set hq' with h | rfl
    · exact wf.early he q' h
    · rfl
  · rw [List.getElem?_set] at hj
    split at hj
    · split at hj
      · cases hj; cases hr
      · cases hj
    · exact wf.queues j q' hj hr

/-- Enabling a queue checks it. -/
theorem setReady_wellFormed {m : Map} {d : Device} {s : State} (wf : WellFormed m d s)
    (on : Bool) : WellFormed m d (setReady m d s on) := by
  unfold setReady
  split
  · rename_i q limit hq hl
    have hvalid : ∀ b, { q with ready := b }.valid m limit = q.valid m limit := fun _ => rfl
    split
    · split
      · rename_i h
        refine ⟨wf.features, fun he => ?_, fun i q' hi hr => ?_, wf.waits⟩
        · rw [h.1] at he; cases he
        · rw [List.getElem?_set] at hi
          split at hi
          · rename_i heq
            split at hi
            · cases hi
              exact ⟨limit, heq ▸ hl, (hvalid true).trans h.2⟩
            · cases hi
          · exact wf.queues i q' hi hr
      · exact wf
    · split
      · exact wf
      · exact off_wellFormed wf _ q
  · exact wf

/-- So does what the device says of its queues. -/
theorem released_wellFormed {m : Map} {d : Device} {s : State} (wf : WellFormed m d s) :
    WellFormed m d s.released := ⟨wf.features, wf.early, wf.queues, (fun h => nomatch h)⟩

/-- And of one of them. -/
theorem stopped_wellFormed {m : Map} {d : Device} {s : State} (wf : WellFormed m d s)
    (queue : Nat) : WellFormed m d (s.stopped queue) := by
  unfold State.stopped
  split
  · exact wf
  · rename_i q _
    split
    · exact off_wellFormed wf queue q
    · exact wf

/-- So does a write to the status register. -/
theorem writeStatus_wellFormed {m : Map} {d : Device} {s : State} (wf : WellFormed m d s)
    (value : Nat) : WellFormed m d (writeStatus d s value).1 := by
  unfold writeStatus
  split
  · exact reset_wellFormed m d s.generation _
  · split
    · exact ⟨wf.features, wf.early, wf.queues, wf.waits⟩
    · split
      · exact wf
      · rename_i hstuck
        have hw : ∀ {p : Phase}, s.releasing = true → p = .reset := fun h => by
          simp [h] at hstuck
        split
        · rename_i p hp
          split
          · unfold advance
            split
            · split
              · rename_i ha
                exact ⟨fun _ => ha, (fun h => nomatch h), wf.queues, hw⟩
              · exact wf
            · have hs : s.phase = .agreed := by
                revert hp; cases s.phase <;> simp [Phase.next]
              exact ⟨fun _ => wf.features (by rw [hs]; rfl), (fun h => nomatch h), wf.queues, hw⟩
            · rename_i hna hnl
              have hs : s.phase.pastAgreement = false := by
                revert hp hna hnl; cases s.phase <;> simp [Phase.next, Phase.pastAgreement] <;>
                  (intro h; subst h; simp)
              have hp' : p.pastAgreement = false := by
                revert hna hnl; cases p <;> simp [Phase.pastAgreement]
              exact ⟨fun h => absurd (hp'.symm.trans h) (by decide), fun _ => wf.early hs,
                wf.queues, hw⟩
          · exact wf
        · exact wf

/-- No write a driver makes, to any register with any value, breaks the state. -/
theorem write_wellFormed {m : Map} {d : Device} {s : State} (wf : WellFormed m d s)
    (offset : Nat) (width : Width) (value : Nat) :
    WellFormed m d (write m d s offset width value).1 := by
  unfold write
  split
  · exact wf
  · split <;> first
      | exact wf
      | exact ⟨wf.features, wf.early, wf.queues, wf.waits⟩
      | exact writeStatus_wellFormed wf value
      | exact setReady_wellFormed wf _
      | exact setQueue_wellFormed wf fun _ => rfl
      | skip
    · split
      · rename_i h
        refine ⟨fun hp => ?_, wf.early, wf.queues, wf.waits⟩
        simp only [h.1] at hp; cases hp
      · exact wf
    · split
      · split <;> exact wf
      · exact wf

/-- The device hears of a queue only while it runs and the queue is enabled. -/
theorem notify_only_live {m : Map} {d : Device} {s : State} {offset : Nat} {width : Width}
    {value i : Nat} (h : (write m d s offset width value).2 = .notify i) :
    s.phase = .live ∧ ∃ q, s.queues[i]? = some q ∧ q.ready = true := by
  unfold write at h
  split at h
  · cases h
  · split at h <;> try (first | cases h; done)
    · split at h <;> cases h
    · simp only [readyEffect] at h
      repeat' split at h
      all_goals cases h
    · split at h
      · rename_i q hq
        split at h
        · rename_i hc
          cases h
          exact ⟨hc.1, q, hq, hc.2.2⟩
        · cases h
      · cases h
    · unfold writeStatus advance State.resetEffect at h
      repeat' split at h
      all_goals cases h

/-- Every area of a queue that a confined device can use lies in its pool. -/
theorem valid_in_pool {guest : Map} {pool : Region} (hp : pool.endAddr < wordLimit)
    {limit : Nat} {q : Queue} (h : q.valid (reach guest (some pool)) limit = true) :
    ∀ a ∈ q.areas, a.1 % a.2.1 = 0 ∧ pool.base.toNat ≤ a.1 ∧
      a.1 + a.2.2 ≤ pool.endAddr := by
  intro (base, align, length) ha
  have wf : MemoryMap.WellFormed (reach guest (some pool)) :=
    ⟨by simpa [reach] using hp, List.pairwise_singleton _ _⟩
  simp only [Queue.valid, Bool.and_eq_true, List.all_eq_true] at h
  have hr := h.2 _ ha
  simp only [inRam, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
  obtain ⟨⟨hal, hlt⟩, hr⟩ := hr
  cases hx : resolveRam (reach guest (some pool)) ⟨UInt64.ofNat base⟩ length with
  | error r => rw [hx] at hr; cases hr
  | ok p =>
    obtain ⟨e, he, _, hoff, hle, _⟩ := resolveRam_in_bounds wf hx
    obtain rfl : e = ⟨pool, .ram⟩ := by
      have := List.mem_of_getElem? he
      simpa [reach] using this
    have hb : (⟨UInt64.ofNat base⟩ : Ipa).toNat = base := UInt64.toNat_ofNat_of_lt' hlt
    rw [hb] at hoff
    simp only at hoff hle
    exact ⟨hal, by simp only; omega, by simp only [Region.endAddr]; omega⟩

/-! ## What the device holds -/

/-- No write hides a queue that the device holds. -/
theorem write_shows {m : Map} {d : Device} {s : State} {held : Held} (h : Shows s held)
    (offset : Nat) (width : Width) (value : Nat) :
    let r := write m d s offset width value
    Shows r.1 (held.told r.1 r.2) := by
  have keep : ∀ s' : State, s'.releasing = s.releasing → s'.phase = s.phase →
      (s.phase = .live → s'.queues = s.queues) → Shows s' held := by
    intro s' h1 h2 h3 i hi
    rcases h i hi with hr | ⟨hp, hq⟩
    · exact .inl (h1.trans hr)
    · exact .inr ⟨h2.trans hp, by rw [h3 hp]; exact hq⟩
  have quiet : ∀ f, Shows (setQueue s f) held := by
    intro f
    unfold setQueue
    split
    · exact h
    · split
      · rename_i hc
        exact keep _ rfl rfl fun hp => absurd (hc.1.symm.trans hp) (by decide)
      · exact h
  unfold write
  split
  · exact h
  · split <;> first
      | exact h
      | exact quiet _
      | exact keep _ rfl rfl fun _ => rfl
      | skip
    · split
      · exact keep _ rfl rfl fun _ => rfl
      · exact h
    · have hs : Shows (setReady m d s (value % 2 == 1)) held := by
        unfold setReady
        split
        · split
          · split
            · rename_i hc
              exact keep _ rfl rfl fun hp => absurd (hc.1.symm.trans hp) (by decide)
            · exact h
          · split
            · exact h
            · rename_i hn
              exact keep _ rfl rfl fun hp => absurd hp hn
        · exact h
      simp only [readyEffect]
      split
      · split <;> exact hs
      · exact hs
    · split
      · split <;> exact h
      · exact h
    · unfold writeStatus
      split
      · have hr : Shows (State.reset d s.generation (s.releasing || s.phase == .live)) held := by
          intro i hi
          rcases h i hi with hr | ⟨hp, _⟩
          · exact .inl (by simp [State.reset, hr])
          · exact .inl (by simp [State.reset, hp])
        unfold State.resetEffect
        split
        · exact hr
        · split <;> exact hr
      · split
        · exact keep _ rfl rfl fun _ => rfl
        · split
          · exact h
          · rename_i hstuck
            have hoff : s.releasing = false := by
              cases hr : s.releasing
              · rfl
              · simp [hr] at hstuck
            split
            · rename_i p hp
              have hne : s.phase ≠ .live := by rintro hl; rw [hl] at hp; cases hp
              have none_held : ∀ i, held i = true → False := fun i hi =>
                (h i hi).elim (fun hr => by rw [hoff] at hr; cases hr) fun hl => hne hl.1
              split
              · unfold advance
                split
                · split <;> exact fun i hi => (none_held i hi).elim
                · intro r i hi
                  refine .inr ⟨rfl, ?_⟩
                  simp only [Held.told, r] at hi
                  cases hq : s.queues[i]? with
                  | none => rw [hq] at hi; cases hi
                  | some q => rw [hq] at hi; exact ⟨q, rfl, hi⟩
                · exact fun i hi => (none_held i hi).elim
              · exact h
            · exact h

/-- What the device says leaves nothing hidden, if it says so only once it is true. -/
theorem released_shows (s : State) : Shows s.released fun _ => false := by
  intro _ h; cases h

/-- And of one queue. -/
theorem stopped_shows {s : State} {held : Held} (h : Shows s held) (queue : Nat) :
    Shows (s.stopped queue) (held.without queue) := by
  intro i hi
  simp only [Held.without, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
  unfold State.stopped
  split
  · exact h i hi.1
  · split
    · rcases h i hi.1 with hr | ⟨hp, hq⟩
      · exact .inl hr
      · exact .inr ⟨hp, by simpa only [List.getElem?_set_ne (Ne.symm hi.2)] using hq⟩
    · exact h i hi.1

/-- **A finished reset is finished.**  If the status register reads 0, the device holds no
queue, so its driver may use the memory again. -/
theorem zero_is_let_go {s : State} {held : Held} (h : Shows s held) (hz : s.status = 0) (i : Nat) :
    held i = false := by
  cases hi : held i
  · rfl
  · rcases h i hi with hr | ⟨hp, _⟩
    · simp [State.status, hr] at hz
    · simp [State.status, hp, Phase.bits] at hz

/-- And so for one queue, once `QueueReady` reads 0 and no reset waits. -/
theorem off_is_let_go {s : State} {held : Held} (h : Shows s held) (hr : s.releasing = false)
    {i : Nat} {q : Queue} (hq : s.queues[i]? = some q) (hoff : q.ready = false) :
    held i = false := by
  cases hi : held i
  · rfl
  · rcases h i hi with hr' | ⟨_, q', hq', hon⟩
    · rw [hr] at hr'; cases hr'
    · rw [hq] at hq'; cases hq'; rw [hoff] at hon; cases hon

end Odo.Spec.VirtioTransport

namespace Odo.Refinement.VirtioTransport

open Odo.Spec.VirtioTransport
open Odo.Spec.Decode (Width)
open Odo.Spec.MemoryMap (Ordered resolveRam)
open Odo.Refinement.MemoryMap (Line mapOf ask buffer_eq_spec)

/-! ## Runs -/

/-- Every state that a run reaches is well formed. -/
theorem run_wellFormed (table : List Line) (f : Fixed) (events : List Event) : ∀ {s : State},
    WellFormed (mapOf table) f.device s →
      WellFormed (mapOf table) f.device (specRun table f s events).1 := by
  induction events with
  | nil => exact id
  | cons e events ih =>
    intro s wf
    refine ih ?_
    cases e with
    | write offset width value => exact write_wellFormed wf offset.toNat width value.toNat
    | usedBuffer | configurationChanged | broken =>
      exact ⟨wf.features, wf.early, wf.queues, wf.waits⟩
    | released => exact released_wellFormed wf
    | stopped queue => exact stopped_wellFormed wf queue

/-- **A device is only told of queues it can use.**  After any run, the words of a queue
that the linked core calls enabled are those of a queue that the specification calls
valid: its size is within its limit, and its three areas lie in the guest's RAM. -/
theorem enabled_is_valid {table : List Line} (o : Ordered (mapOf table))
    (hcap : table.length < 65536) (f : Fixed) (events : List Event) {i : Nat} {w : Slot}
    (hw : ((Words.new f).run table f events).1.queues[i]? = some w)
    (hr : 0x100000000 ≤ w.shape) :
    ∃ q limit, w = slotOf q ∧ f.limits[i]? = some limit ∧
      q.valid (mapOf table) limit.toNat = true := by
  obtain ⟨hn, h⟩ := new_eq f
  have wf := run_wellFormed table f events (reset_wellFormed (mapOf table) f.device 0)
  obtain ⟨he, h⟩ := run_eq o hcap events h
  rw [hn, he, wordsOf, List.getElem?_map] at hw
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hw
  have hf := h.queues q (List.mem_of_getElem? hq)
  obtain ⟨limit, hl, hv⟩ := wf.queues i q hq ((ready_iff hf).mp hr)
  rw [Fixed.device, List.getElem?_map] at hl
  obtain ⟨limit, hi, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact ⟨q, limit, rfl, hi, hv⟩

/-! ## A confined device -/

/-- The face's words for a device confined to a pool: it sets the feature's bit in what
is offered and in what is required. -/
noncomputable def Fixed.confined (f : Fixed) : Fixed :=
  { f with offered := f.offered ||| 0x200000000, required := f.required ||| 0x200000000 }

/-- They describe the specification's confined device. -/
theorem confined_device (f : Fixed) : f.confined.device = f.device.confined := by
  simp only [Fixed.confined, Fixed.device, Device.confined, accessPlatform, UInt64.toNat_or]
  rfl

/-- The table that the face checks a confined device's queues against: its pool. -/
noncomputable def poolTable (base size : UInt64) : List Line := [⟨base, size, 0⟩]

/-- **A confined device keeps to its pool.**  After any run, each area of a queue that the
linked core calls enabled is aligned and lies in the pool, whatever else the guest's
memory holds. -/
theorem confined_in_pool {pool : Spec.GuestMem.Region} (hp : pool.endAddr < 2 ^ 64)
    (hs : pool.size.toNat % pageSize = 0) (f : Fixed) (events : List Event)
    {i : Nat} {w : Slot}
    (hw : ((Words.new f.confined).run (poolTable pool.base.val pool.size) f.confined
      events).1.queues[i]? = some w)
    (hr : 0x100000000 ≤ w.shape) :
    ∃ q, w = slotOf q ∧ ∀ a ∈ q.areas, a.1 % a.2.1 = 0 ∧ pool.base.toNat ≤ a.1 ∧
      a.1 + a.2.2 ≤ pool.endAddr := by
  have hm : mapOf (poolTable pool.base.val pool.size) = reach [] (some pool) := rfl
  have o : Ordered (mapOf (poolTable pool.base.val pool.size)) := by
    rw [hm]
    exact ⟨by simpa [reach] using ⟨hp, hs⟩, List.pairwise_singleton _ _⟩
  obtain ⟨q, limit, he, _, hv⟩ := enabled_is_valid o (by simp [poolTable]) f.confined events hw hr
  rw [hm] at hv
  exact ⟨q, he, valid_in_pool hp hv⟩

/-! ## Letting go -/

/-- What the device holds after an event, in the state that follows.  It says that it has
let go only once it has. -/
noncomputable def heldStep (held : Held) (e : Event) (s : State) (effect : Effect) : Held :=
  match e with
  | .released => fun _ => false
  | .stopped queue => held.without queue
  | _ => held.told s effect

/-- What it holds after a run that starts in `s`. -/
noncomputable def heldRun (table : List Line) (f : Fixed) : State → Held → List Event → Held
  | _, held, [] => held
  | s, held, e :: events =>
    let (s, effect) := specStep table f s e
    heldRun table f s (heldStep held e s effect) events

/-- After any run the registers own up to every queue that the device holds. -/
theorem run_shows (table : List Line) (f : Fixed) (events : List Event) : ∀ {s : State}
    {held : Held}, Shows s held →
      Shows (specRun table f s events).1 (heldRun table f s held events) := by
  induction events with
  | nil => exact id
  | cons e events ih =>
    intro s held h
    refine ih ?_
    cases e with
    | write offset width value => exact write_shows h offset.toNat width value.toNat
    | usedBuffer | configurationChanged | broken => exact h
    | released => exact released_shows s
    | stopped queue => exact stopped_shows h queue

/-- **A reset is finished when the device has let go.**  After any run from a new device, if
the linked core reads the status register as 0 then the device holds none of the queues it
was ever told of, and the guest may use their memory again. -/
theorem zero_after_run {table : List Line} (o : Ordered (mapOf table))
    (hcap : table.length < 65536) (f : Fixed) (events : List Event)
    (hz : ((Words.new f).run table f events).1.read f 0x70 .word = 0) (i : Nat) :
    heldRun table f (State.reset f.device 0) (fun _ => false) events i = false := by
  have h := (transport_eq_spec o hcap f events).2.1 0x70 .word
  rw [hz] at h
  have start : Shows (State.reset f.device 0) fun _ => false := by intro _ h; cases h
  exact zero_is_let_go (run_shows table f events start) h.symm i

end Odo.Refinement.VirtioTransport
