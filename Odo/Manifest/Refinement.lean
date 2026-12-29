-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Manifest.Impl
import Odo.Manifest.Spec

/-!
# The manifest: the validator meets its specification

One theorem per kind of row says that the core's function answers as the
specification's step does.  `validate` is the loop that `rust/odo-core-manifest`
runs over them, and `validate_eq_spec` says that it answers as
`Odo.Spec.Manifest.read` does on every sequence of words.
-/

namespace Odo.Spec.Manifest

/-! ## The checks accept exactly the well-formed manifests -/

/-- `need` accepts what satisfies the condition and the rest. -/
theorem need_eq_ok {p : Prop} [Decidable p] {r : Refusal} {rest : Except Refusal Nat} {n : Nat} :
    need p r rest = .ok n ↔ p ∧ rest = .ok n := by
  unfold need; split <;> simp_all

/-- A sequence of checks passes when each does. -/
theorem bind_eq_ok {α β : Type} {x : Except Refusal α} {f : α → Except Refusal β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

/-- Nothing is given out at first. -/
theorem kept_zero : Kept 0 := ⟨by decide, fun c _ => by simp [usedOn]⟩

/-- What one core is given is added to that core alone. -/
theorem Kept.add {used core share : Nat} (h : Kept used) (hc : core < 4)
    (hs : usedOn used core + share ≤ 1000) :
    Kept (used + share * 65536 ^ core) ∧ ∀ c < 4,
      usedOn (used + share * 65536 ^ core) c = usedOn used c + if core = c then share else 0 := by
  obtain ⟨h64, hk⟩ := h
  have k0 := hk 0 (by decide)
  have k1 := hk 1 (by decide)
  have k2 := hk 2 (by decide)
  have k3 := hk 3 (by decide)
  unfold usedOn at *
  have key : ∀ c < 4, (used + share * 65536 ^ core) / 65536 ^ c % 65536 =
      used / 65536 ^ c % 65536 + if core = c then share else 0 := by
    intro c hc'
    have h1 : core = 0 ∨ core = 1 ∨ core = 2 ∨ core = 3 := by omega
    have h2 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reducePow, Nat.reduceEqDiff, ite_true, ite_false] at * <;> omega
  refine ⟨⟨?_, fun c hc' => ?_⟩, key⟩
  · have h1 : core = 0 ∨ core = 1 ∨ core = 2 ∨ core = 3 := by omega
    rcases h1 with rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow] at * <;> omega
  · show (used + share * 65536 ^ core) / 65536 ^ c % 65536 ≤ 1000
    rw [key c hc']
    split
    · next e => subst e; exact hs
    · exact hk c hc'

/-- What `run` accepts. -/
theorem run_eq_ok {used n : Nat} {r : Run} :
    run used r = .ok n ↔ (r.Placed ∧ r.Budgeted) ∧ usedOn used r.core.toNat + r.share ≤ 1000 ∧
      n = used + r.share * 65536 ^ r.core.toNat := by
  simp only [run, need_eq_ok, Except.ok.injEq]; grind

/-- The pairs are every domain with every domain at its position. -/
theorem forall_pairs {m : Manifest} {P : Domain × Domain × Nat → Prop} :
    (∀ x ∈ m.pairs, P x) ↔
      ∀ a ∈ m.domains, ∀ (j : Nat) (b : Domain), m.domains[j]? = some b → P (a, b, j) := by
  simp only [Manifest.pairs, List.mem_flatMap, List.mem_map, Prod.exists,
    List.mem_zipIdx_iff_getElem?]
  constructor
  · intro h a ha j b hb; exact h _ ⟨a, ha, b, j, hb, rfl⟩
  · rintro h _ ⟨a, ha, b, j, hb, rfl⟩; exact h a ha j b hb

end Odo.Spec.Manifest

namespace Odo.Refinement.Manifest

open Odo.Spec.Manifest

/-- The core's word `w` says what the specification does: the same number, or
the same refusal. -/
def Agrees (w : UInt64) : Except Refusal Nat → Prop
  | .ok n => w.toNat = n ∧ n < 2 ^ 63
  | .error r => w.toNat = 2 ^ 63 + r.code

/-- A condition of the core and the specification's. -/
theorem need_agrees {c : Bool} {p : Prop} [Decidable p] {r : Refusal} {code w : UInt64}
    {x : Except Refusal Nat} (hc : c = true ↔ p) (hr : code.toNat = r.code)
    (h : p → Agrees w x) : Agrees (Core.Manifest.need c code w) (need p r x) := by
  have hl : r.code < 100 := by cases r <;> decide
  unfold Core.Manifest.need need
  by_cases hp : p
  · simp [hc.mpr hp, hp, h hp]
  · have : c = false := by simpa [← hc] using hp
    simp only [this, hp, ite_false, Bool.false_eq_true, Agrees, Core.Manifest.refuse,
      UInt64.toNat_add, hr]
    show (9223372036854775808 + r.code) % 18446744073709551616 = _
    omega

/-- Closes the goal that the core's number is the specification's. -/
macro "agree" : tactic => `(tactic| first
  | rfl
  | (simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      Bool.not_eq_true', decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
      ← UInt64.toNat_inj, UInt64.toNat_ofNat, UInt64.reduceToNat, *] <;> omega))

/-- **Refinement**, for a domain. -/
theorem domain_agrees (m : Manifest) (n c : UInt64) (d : Domain)
    (hn : n.toNat = m.domains.length) (hl : n.toNat ≤ 32) :
    Agrees (Core.Manifest.domain n d.label d.reach) (m.domain c.toNat d) := by
  refine need_agrees (by agree) rfl fun _ => need_agrees ?_ rfl fun _ => ⟨rfl, by decide⟩
  rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt (by omega),
    Nat.shiftRight_eq_div_pow, hn]
  show _ / _ = 0 ↔ _
  rw [Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]

/-- The core's test of a declared flow is the specification's. -/
theorem reaches_eq (d : Domain) (j : UInt64) (hj : j.toNat < 64) :
    ((d.reach >>> j) &&& 1 == 1) = d.reaches j.toNat := by
  rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_and,
    UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hj]
  show _ &&& 1 = 1 ↔ _
  rw [Nat.and_one_is_mod, Domain.reaches, Nat.testBit_eq_decide_div_mod_eq,
    Nat.shiftRight_eq_div_pow, decide_eq_true_eq]

/-- **Refinement**, for a pair of domains. -/
theorem flow_agrees (a b : Domain) (c j : UInt64) (hj : j.toNat < 64) :
    Agrees (Core.Manifest.flow a.label a.reach j b.label) (flow c.toNat (a, b, j.toNat)) := by
  unfold Core.Manifest.flow
  simp only [reaches_eq a j hj]
  exact need_agrees (by simp [Core.Manifest.flowsTo, flowsTo]; grind) rfl fun _ =>
    need_agrees (by simp [Core.Manifest.flowsTo, flowsTo]; grind) rfl fun _ => ⟨rfl, by decide⟩

/-- One more than a small word. -/
theorem succ_toNat {a : UInt64} (h : a.toNat < 2 ^ 32) : (a + 1).toNat = a.toNat + 1 := by
  rw [UInt64.toNat_add]; show (_ + 1) % _ = _; omega

/-- **Refinement**, for an image. -/
theorem image_agrees (c : UInt64) (i : Image) :
    Agrees (Core.Manifest.image c i.item) (image c.toNat i) :=
  need_agrees (by agree) rfl fun h => ⟨succ_toNat (by omega), by omega⟩

/-- The core's quotient is the specification's share. -/
theorem share_toNat {r : Run} (h : r.Budgeted) :
    ((r.budget * 1000 + r.period - 1) / r.period).toNat = r.share := by
  obtain ⟨h1, h2, h3⟩ := h
  have a : (r.budget * 1000).toNat = r.budget.toNat * 1000 := by
    rw [UInt64.toNat_mul]; show _ * 1000 % _ = _; omega
  have b : (r.budget * 1000 + r.period).toNat = r.budget.toNat * 1000 + r.period.toNat := by
    rw [UInt64.toNat_add, a]; omega
  rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
    rw [b]; show 1 ≤ _; omega)), b]
  unfold Run.share
  rw [ite_eq_right (by omega)]
  rfl

/-- What is given out leaves room for a refusal. -/
theorem kept_lt {used : Nat} (h : Kept used) : used < 2 ^ 63 := by
  have h3 := h.2 3 (by decide)
  have := h.1
  unfold usedOn at h3
  omega

/-- The core finds what one core was given, and adds to it. -/
theorem used_agrees {c core s : UInt64} (hk : Kept c.toNat) (hc : core.toNat < 4)
    (hs : s.toNat ≤ 2 ^ 11) :
    ((c >>> (core * 16)) &&& 0xffff).toNat = usedOn c.toNat core.toNat ∧
      (c + s <<< (core * 16)).toNat = c.toNat + s.toNat * 65536 ^ core.toNat := by
  have h3 := hk.2 3 (by decide)
  have h1 := hk.1
  unfold usedOn at *
  have : core = 0 ∨ core = 1 ∨ core = 2 ∨ core = 3 := by
    simp only [← UInt64.toNat_inj, UInt64.reduceToNat]; omega
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_add, UInt64.toNat_shiftLeft,
    show (0xffff : UInt64).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  rcases this with rfl | rfl | rfl | rfl <;>
    simp only [UInt64.reduceMul, UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow,
      true_and] at * <;> omega

/-- **Refinement**, for what something is given to run with. -/
theorem run_agrees (c : UInt64) (hk : Kept c.toNat) (r : Run) :
    Agrees (Core.Manifest.run c r.core r.priority r.budget r.period) (run c.toNat r) := by
  refine need_agrees (by unfold Run.Placed; agree) rfl fun hp =>
    need_agrees (by unfold Run.Budgeted; agree) rfl fun h => ?_
  have hs := share_toNat h
  have hle : r.share ≤ 1000 := by
    obtain ⟨h1, h2, h3⟩ := h
    unfold Run.share
    rw [ite_eq_right (by omega)]
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  obtain ⟨u1, u2⟩ := used_agrees (s := (r.budget * 1000 + r.period - 1) / r.period) hk hp.1
    (by omega)
  rw [hs] at u2
  refine need_agrees ?_ rfl fun h' => ⟨u2, ?_⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    generalize (c >>> (r.core * 16)) &&& 0xffff = before at u1 ⊢
    rw [← u1]
    constructor
    · rintro ⟨h1, h2⟩
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h1, hs] at h2
      rw [UInt64.le_iff_toNat_le] at h1
      change _ ≤ 1000 at h1; change _ ≤ 1000 - _ at h2; omega
    · intro h'
      have h1 : before ≤ 1000 := UInt64.le_iff_toNat_le.mpr (by show _ ≤ 1000; omega)
      refine ⟨h1, ?_⟩
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h1, hs]
      show _ ≤ 1000 - _; omega
  · exact kept_lt (hk.add hp.1 h').1

/-- **Refinement**, for a program. -/
theorem program_agrees (m : Manifest) (c nd ni : UInt64) (hk : Kept c.toNat) (p : Program)
    (hd : nd.toNat = m.domains.length) (hi : ni.toNat = m.images.length) :
    Agrees (Core.Manifest.program c nd ni p.domain p.image p.run.core p.run.priority
      p.run.budget p.run.period) (m.program c.toNat p) :=
  need_agrees (by agree) rfl fun _ => need_agrees (by agree) rfl fun _ => run_agrees c hk p.run

/-- An address's lowest bit is clear when its number is even. -/
theorem even_iff (a : UInt64) : a &&& 1 = 0 ↔ a.toNat % 2 = 0 := by
  rw [← UInt64.toNat_inj, UInt64.toNat_and]
  exact iff_of_eq (congrArg (· = 0) (Nat.and_one_is_mod _))

/-- **Refinement**, for a machine. -/
theorem machine_agrees (m : Manifest) (c np ni : UInt64) (k : Machine)
    (hp : np.toNat = m.programs.length) (hi : ni.toNat = m.images.length)
    (hl : np.toNat ≤ 256) :
    Agrees (Core.Manifest.machine c np ni k.monitor k.image k.initramfs k.commandLine k.flags
      k.address) (m.machine c.toNat k) :=
  need_agrees (by agree) rfl fun _ => need_agrees (by agree) rfl fun _ =>
    need_agrees (by agree) rfl fun _ => need_agrees (by agree) rfl fun _ =>
      need_agrees (by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, even_iff,
          UInt64.lt_iff_toNat_lt]
        exact Iff.rfl) rfl fun _ => ⟨succ_toNat (by omega), by omega⟩

/-- **Refinement**, for a virtual CPU. -/
theorem vcpu_agrees (m : Manifest) (c nk : UInt64) (hc : Kept c.toNat) (v : Vcpu)
    (hk : nk.toNat = m.machines.length) :
    Agrees (Core.Manifest.vcpu c nk v.machine v.run.core v.run.priority v.run.budget
      v.run.period) (m.vcpu c.toNat v) :=
  need_agrees (by agree) rfl fun _ => run_agrees c hc v.run

/-- **Refinement**, for an owner. -/
theorem owned_agrees (m : Manifest) (np nk g o w : UInt64) (x : Except Refusal Nat)
    (hp : np.toNat = m.programs.length) (hk : nk.toNat = m.machines.length)
    (h : m.Owned g o → Agrees w x) :
    Agrees (Core.Manifest.owned np nk g o w) (m.owned g o x) :=
  need_agrees (by agree) rfl fun h1 => need_agrees (by simp [UInt64.lt_iff_toNat_lt, hp]; grind) rfl
    fun h2 => need_agrees (by simp [UInt64.lt_iff_toNat_lt, hk]; grind) rfl fun h3 =>
      h ⟨h1, h2, h3⟩

/-- A word's low twelve bits are clear when it is a whole number of pages. -/
theorem page_iff (a : UInt64) : a &&& 0xfff = 0 ↔ a.toNat % pageSize = 0 := by
  rw [← UInt64.toNat_inj, UInt64.toNat_and]
  exact iff_of_eq (congrArg (· = 0) (Nat.and_two_pow_sub_one_eq_mod _ 12))

/-- **Refinement**, for a region. -/
theorem region_agrees (m : Manifest) (c np nk : UInt64) (r : Region)
    (hp : np.toNat = m.programs.length) (hk : nk.toNat = m.machines.length) :
    Agrees (Core.Manifest.region c np nk r.base r.length r.use r.guest r.owner)
      (m.region c.toNat r) := by
  refine need_agrees (by agree) rfl fun _ => owned_agrees m _ _ _ _ _ _ hp hk fun _ =>
    need_agrees ?_ rfl fun h => ?_
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, page_iff, Region.Shaped,
      Region.endOffset, UInt64.lt_iff_toNat_lt]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h4] at h5
      rw [UInt64.le_iff_toNat_le] at h4
      change _ ≤ 1099511627776 at h4; change _ ≤ 1099511627776 - _ at h5
      exact ⟨h1, h2, h3, by omega⟩
    · rintro ⟨h1, h2, h3, h4⟩
      have h5 : r.length ≤ 0x10000000000 :=
        UInt64.le_iff_toNat_le.mpr (by show _ ≤ 1099511627776; omega)
      refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, ?_⟩
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h5]
      show _ ≤ 1099511627776 - _; omega
  · have := h.2.2.2
    unfold Region.endOffset at this
    exact need_agrees (by agree) rfl fun _ => need_agrees (by simp; grind) rfl fun _ =>
      ⟨by rw [UInt64.toNat_add]; unfold Region.endOffset; omega, by unfold Region.endOffset; omega⟩

/-- The flags of the machine that owns a region, or 0. -/
noncomputable def flagsOf (m : Manifest) (r : Region) : UInt64 :=
  if r.guest = 1 then ((m.machines[r.owner.toNat]?).map (·.flags)).getD 0 else 0

/-- The core's test of whether a region may be shared is the specification's. -/
theorem shareable_iff (m : Manifest) (r : Region) :
    (r.use == 1 || (r.use == 0 && r.guest == 1 && flagsOf m r &&& 2 == 2)) = true ↔
      m.Shareable r := by
  unfold flagsOf Manifest.Shareable Machine.exposed
  cases h : m.machines[r.owner.toNat]? with
  | none => simp
  | some k => simp; grind

/-- **Refinement**, for a share. -/
theorem share_agrees (m : Manifest) (c np nr : UInt64) (s : Share) (r : Region)
    (hp : np.toNat = m.programs.length) (hr : nr.toNat = m.regions.length)
    (hlp : np.toNat ≤ 256) (hlr : nr.toNat ≤ 256)
    (hs : ∀ r', m.regions[s.region.toNat]? = some r' → r = r') :
    Agrees (Core.Manifest.share c np nr s.region s.program s.write r.use r.guest (flagsOf m r)
      (m.labelOf (m.keeper r.guest r.owner)) (m.labelOf s.program.toNat))
      (m.share c.toNat s) := by
  refine need_agrees (by agree) rfl fun h1 => need_agrees (by agree) rfl fun _ => ?_
  cases h : m.regions[s.region.toNat]? with
  | none =>
    have : ¬ s.region < nr := by
      rw [UInt64.lt_iff_toNat_lt, hr]; simpa using h
    simp only [Core.Manifest.need, this, decide_false, Bool.false_eq_true, ite_false]
    exact rfl
  | some r' =>
    cases hs r' h
    have h2 : s.region.toNat < nr.toNat := by
      rw [hr]; exact (List.getElem?_eq_some_iff.mp h).1
    have hk : (s.region * 256 + s.program).toNat = s.key := by
      rw [UInt64.toNat_add, UInt64.toNat_mul]; unfold Share.key
      show (_ * 256 % _ + _) % _ = _; omega
    have hb : s.key < 2 ^ 32 := by unfold Share.key; omega
    simp only [Core.Manifest.need, UInt64.lt_iff_toNat_lt, h2, decide_true, ite_true]
    refine need_agrees (by rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, hk]) rfl fun _ =>
      need_agrees (shareable_iff m r) rfl fun _ => need_agrees ?_ rfl fun _ =>
        ⟨by rw [succ_toNat (by omega), hk], by omega⟩
    simp [Core.Manifest.flowsTo, flowsTo, Share.Permitted]; grind

/-- **Refinement**, for an interrupt. -/
theorem interrupt_agrees (m : Manifest) (c np nk : UInt64) (i : Interrupt)
    (hp : np.toNat = m.programs.length) (hk : nk.toNat = m.machines.length) :
    Agrees (Core.Manifest.interrupt c np nk i.number i.guest i.owner) (m.interrupt c.toNat i) :=
  need_agrees (by agree) rfl fun h => need_agrees (by agree) rfl fun _ =>
    owned_agrees m _ _ _ _ _ _ hp hk fun _ => ⟨succ_toNat (by omega), by omega⟩

/-- **Refinement**, for a channel. -/
theorem channel_agrees (m : Manifest) (c np : UInt64) (x : Channel)
    (hp : np.toNat = m.programs.length) (hl : np.toNat ≤ 256) :
    Agrees (Core.Manifest.channel c np x.source x.target x.signal (m.labelOf x.source.toNat)
      (m.labelOf x.target.toNat)) (m.channel c.toNat x) := by
  refine need_agrees (by agree) rfl fun h1 => need_agrees (by agree) rfl fun h2 =>
    need_agrees (by simp) rfl fun _ => ?_
  have hk : ((x.source * 256 + x.target) * 2 + x.signal).toNat = x.key := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_add, UInt64.toNat_mul]
    unfold Channel.key
    show (((_ * 256 % _ + _) % _) * 2 % _ + _) % _ = _; omega
  have hb : x.key < 2 ^ 32 := by unfold Channel.key; omega
  refine need_agrees (by rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, hk]) rfl fun _ =>
    need_agrees ?_ rfl fun _ => ⟨by rw [succ_toNat (by omega), hk], by omega⟩
  unfold Channel.Permitted
  by_cases h : x.signal = 1 <;> simp [h, Core.Manifest.flowsTo, flowsTo]

/-- **Refinement**, for the desktop. -/
theorem desktop_agrees (m : Manifest) (c np : UInt64) (d : Desktop)
    (hp : np.toNat = m.programs.length) :
    Agrees (Core.Manifest.desktop np d.screen d.input) (m.desktop c.toNat d) :=
  need_agrees (by agree) rfl fun _ => need_agrees (by simp) rfl fun _ => ⟨rfl, by decide⟩

/-- The core's test of a character is the specification's. -/
theorem readable_iff (c : UInt64) : Core.Manifest.readable c = true ↔ Readable c.toNat := by
  simp only [Core.Manifest.readable, Readable, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, or_assoc]
  exact Iff.rfl

/-- The core's test of one place in half a name. -/
theorem character_iff (half after : UInt64) (k : Nat) (hk : k < 8) :
    Core.Manifest.character half after (UInt64.ofNat (8 * k)) = true ↔
      Readable (half.toNat / 256 ^ k % 256) ∨ half.toNat / 256 ^ k = 0 ∧ after.toNat = 0 := by
  have hs : (half >>> UInt64.ofNat (8 * k)).toNat = half.toNat / 256 ^ k := by
    rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow,
      show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul]
    congr 2; omega
  have hb : ((half >>> UInt64.ofNat (8 * k)) &&& 0xff).toNat = half.toNat / 256 ^ k % 256 := by
    rw [UInt64.toNat_and, hs]; exact Nat.and_two_pow_sub_one_eq_mod _ 8
  simp only [Core.Manifest.character, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    readable_iff, hb, ← UInt64.toNat_inj, hs]
  exact Iff.rfl

/-- The core's test of half a name. -/
theorem characters_iff (half after : UInt64) :
    Core.Manifest.characters half after = true ↔ ∀ k < 8,
      Readable (half.toNat / 256 ^ k % 256) ∨ half.toNat / 256 ^ k = 0 ∧ after.toNat = 0 := by
  have h : Core.Manifest.characters half after = true ↔
      ∀ k < 8, Core.Manifest.character half after (UInt64.ofNat (8 * k)) = true := by
    simp [Core.Manifest.characters, Nat.forall_lt_succ_right, UInt64.ofNat, and_assoc]
  rw [h]
  exact forall_congr' fun k => forall_congr' fun hk => character_iff half after k hk

/-- A number of two halves, from place `k` of the low half on. -/
theorem low_half (a b k : Nat) (ha : a < 2 ^ 64) (hk : k < 8) :
    (a + 2 ^ 64 * b) / 256 ^ k % 256 = a / 256 ^ k % 256 ∧
      ((a + 2 ^ 64 * b) / 256 ^ k = 0 ↔ a / 256 ^ k = 0 ∧ b = 0) := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.reducePow] at * <;> omega

/-- The same number, from place `k` of the high half on. -/
theorem high_half (a b k : Nat) (ha : a < 2 ^ 64) :
    (a + 2 ^ 64 * b) / 256 ^ (8 + k) = b / 256 ^ k := by
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
  congr 1
  simp only [Nat.reducePow] at *; omega

/-- The core's test of a name is the specification's. -/
theorem named_iff (w : Window) :
    (w.name0 != 0 && Core.Manifest.characters w.name0 w.name1 &&
      Core.Manifest.characters w.name1 0) = true ↔ w.Named := by
  have ha := w.name0.toNat_lt
  simp only [Bool.and_eq_true, bne_iff_ne, characters_iff, Window.Named, Window.nameNumber, ne_eq,
    ← UInt64.toNat_inj]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    refine ⟨fun h => h0 (by show _ = 0; omega), fun k hk => ?_⟩
    by_cases h : k < 8
    · obtain ⟨e1, e2⟩ := low_half _ w.name1.toNat k ha h
      rw [e1, e2]; exact h1 k h
    · obtain ⟨j, rfl⟩ : ∃ j, k = 8 + j := ⟨k - 8, by omega⟩
      rw [high_half _ _ _ ha]
      exact (h2 j (by omega)).imp_right (·.1)
  · rintro ⟨h0, h1⟩
    have low : ∀ k < 8, _ := fun k hk => by
      have := h1 k (by omega)
      rwa [(low_half _ w.name1.toNat k ha hk).1, (low_half _ w.name1.toNat k ha hk).2] at this
    refine ⟨⟨fun h => ?_, low⟩, fun k hk => ?_⟩
    · have h : w.name0.toNat = 0 := h
      have := low 0 (by decide)
      rw [h] at this
      simp [Readable] at this
      omega
    · have := h1 (8 + k) (by omega)
      rw [high_half _ _ _ ha] at this
      exact this.imp_right (⟨·, rfl⟩)

/-- **Refinement**, for a window. -/
theorem window_agrees (m : Manifest) (c nk nd : UInt64) (w : Window)
    (hk : nk.toNat = m.machines.length) (hl : nk.toNat ≤ 32)
    (hd : nd.toNat = m.desktops.length) :
    Agrees (Core.Manifest.window c nk nd w.machine w.name0 w.name1 w.color w.hears
      (m.labelOf (m.keeper 1 w.machine)) (m.labelOf m.desk.screen.toNat)
      (m.labelOf m.desk.input.toNat)) (m.window c.toNat w) := by
  refine need_agrees (by agree) rfl fun _ => need_agrees (by agree) rfl fun _ =>
    need_agrees ?_ rfl fun _ => need_agrees (named_iff w) rfl fun _ =>
      need_agrees (by agree) rfl fun _ => need_agrees ?_ rfl fun _ =>
        ⟨succ_toNat (by omega), by omega⟩
  · rw [bne_iff_ne, ne_eq, ← UInt64.toNat_inj, hd, ne_eq, ← List.length_eq_zero_iff]
    exact Iff.rfl
  · simp [Core.Manifest.flowsTo, flowsTo, Window.Permitted]; grind

/-- The core's room for the pictures is the specification's. -/
theorem room_toNat {w : Window} (h : w.Sized) :
    (((w.width * w.height * 4 + 0xfff) >>> 12 <<< 12) * w.slots).toNat =
      w.slotLength * w.slots.toNat := by
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, _, h3⟩ := h
  have hm : w.width.toNat * w.height.toNat ≤ 4096 * 4096 := Nat.mul_le_mul h1 h2
  have e1 : (w.width * w.height).toNat = w.width.toNat * w.height.toNat := by
    rw [UInt64.toNat_mul]; omega
  have e2 : (w.width * w.height * 4 + 0xfff).toNat =
      w.width.toNat * w.height.toNat * 4 + 4095 := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, e1]
    show (_ * 4 % _ + 4095) % _ = _; omega
  have e3 : ((w.width * w.height * 4 + 0xfff) >>> 12 <<< 12).toNat = w.slotLength := by
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, e2]
    show (_ >>> 12) <<< 12 % _ = _
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    unfold Window.slotLength pageSize; omega
  have hs : w.slotLength ≤ 2 ^ 27 := by unfold Window.slotLength pageSize; omega
  have := Nat.mul_le_mul hs h3
  rw [UInt64.toNat_mul, e3]; omega

/-- **Refinement**, for a window's pictures. -/
theorem pictures_agrees (m : Manifest) (c nr : UInt64) (w : Window) (r : Region)
    (hr : nr.toNat = m.regions.length)
    (hs : ∀ r', m.regions[w.pictures.toNat]? = some r' → r = r') :
    Agrees (Core.Manifest.pictures nr w.pictures w.width w.height w.slots r.use r.guest r.length
      (m.domainOf r.owner.toNat) (m.domainOf (m.keeper 1 w.machine))) (m.pictures c.toNat w) := by
  unfold Manifest.pictures
  cases h : m.regions[w.pictures.toNat]? with
  | none =>
    have : ¬ w.pictures < nr := by
      rw [UInt64.lt_iff_toNat_lt, hr]; simpa using h
    simp only [Core.Manifest.pictures, Core.Manifest.need, this, decide_false,
      Bool.false_eq_true, ite_false]
    exact rfl
  | some r' =>
    cases hs r' h
    have h2 : w.pictures < nr := by
      rw [UInt64.lt_iff_toNat_lt, hr]; exact (List.getElem?_eq_some_iff.mp h).1
    unfold Core.Manifest.pictures
    rw [Core.Manifest.need, decide_eq_true h2, ite_eq_left rfl]
    exact need_agrees (by simp [Manifest.Pictures, and_assoc]) rfl fun _ =>
      need_agrees (by unfold Window.Sized; agree) rfl fun h =>
        need_agrees (by rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, room_toNat h]) rfl
          fun _ => ⟨rfl, by decide⟩

/-- **Refinement**, for two windows. -/
theorem alike_agrees (c : UInt64) (x : Window × Window) :
    Agrees (Core.Manifest.alike x.1.name0 x.1.name1 x.1.color x.1.pictures x.2.name0 x.2.name1
      x.2.color x.2.pictures) (alike c.toNat x) :=
  need_agrees (by simp [Alike]; grind) rfl fun _ => ⟨rfl, by decide⟩

/-- **Refinement**, for two machines' addresses. -/
theorem apart_agrees (c : UInt64) (x : Machine × Machine) :
    Agrees (Core.Manifest.apart x.1.address x.2.address) (apart c.toNat x) :=
  need_agrees (by simp; grind) rfl fun _ => ⟨rfl, by decide⟩

/-- **Refinement**, for a disk. -/
theorem disk_agrees (m : Manifest) (c np : UInt64) (d : Disk)
    (hp : np.toNat = m.programs.length) :
    Agrees (Core.Manifest.disk np d.server d.sectors) (m.disk c.toNat d) :=
  need_agrees (by agree) rfl fun _ => need_agrees (by unfold mostSectors; agree) rfl fun _ =>
    ⟨rfl, by decide⟩

/-- Two ranges of words are disjoint when the core says so. -/
theorem disjoint_iff {a a' b b' : UInt64} {p q : Nat × Nat} (h1 : a.toNat = p.1)
    (h2 : a'.toNat = p.2) (h3 : b.toNat = q.1) (h4 : b'.toNat = q.2) :
    Core.Manifest.disjoint a a' b b' = true ↔ Disjoint p q := by
  simp only [Core.Manifest.disjoint, Bool.or_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
    h1, h2, h3, h4, Disjoint]

/-- **Refinement**, for an extent. -/
theorem extent_agrees (m : Manifest) (c nk nd : UInt64) (e : Extent) (d : Disk)
    (hk : nk.toNat = m.machines.length) (hd : nd.toNat = m.disks.length)
    (hs : ∀ d', m.disks[e.disk.toNat]? = some d' → d = d') :
    Agrees (Core.Manifest.extent nk nd e.machine e.disk e.first e.count e.use e.access
      e.changes d.sectors
      (m.labelOf d.server.toNat) (m.labelOf (m.keeper 1 e.machine))) (m.extent c.toNat e) := by
  refine need_agrees (by agree) rfl fun _ => need_agrees (by agree) rfl fun _ =>
    need_agrees ?_ rfl fun _ => ?_
  · unfold Extent.Roomy variablesSectors
    simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, UInt64.le_iff_toNat_le,
      UInt64.reduceToNat]
    grind
  cases h : m.disks[e.disk.toNat]? with
  | none =>
    have : ¬ e.disk < nd := by
      rw [UInt64.lt_iff_toNat_lt, hd]; simpa using h
    simp only [Core.Manifest.need, this, decide_false, Bool.false_eq_true, ite_false]
    exact rfl
  | some d' =>
    cases hs d' h
    have h2 : e.disk < nd := by
      rw [UInt64.lt_iff_toNat_lt, hd]; exact (List.getElem?_eq_some_iff.mp h).1
    rw [Core.Manifest.need, decide_eq_true h2, ite_eq_left rfl]
    refine need_agrees ?_ rfl fun hm => need_agrees ?_ rfl fun hw => need_agrees ?_ rfl fun _ =>
      need_agrees ?_ rfl fun _ => ⟨rfl, by decide⟩
    · simp only [Extent.Meant, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
        UInt64.le_iff_toNat_le]
      refine and_congr Iff.rfl ?_
      by_cases h : e.access = 2 <;> simp [h]
    · have hz := hm.2
      simp only [Bool.and_eq_true, decide_eq_true_eq, Extent.Within, Extent.written,
        Extent.endSector]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h2] at h3 h4
        rw [UInt64.le_iff_toNat_le] at h2
        exact ⟨UInt64.lt_iff_toNat_lt.mp h1, by omega, by
          split <;> (try split) <;> dsimp only <;> omega⟩
      · rintro ⟨h1, h2, h4⟩
        have h3 : e.count ≤ d.sectors := UInt64.le_iff_toNat_le.mpr (by omega)
        refine ⟨⟨⟨UInt64.lt_iff_toNat_lt.mpr h1, h3⟩, ?_⟩, ?_⟩ <;>
          rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h3]
        · omega
        · by_cases ha : e.access = 2
          · simp [ha] at h4; omega
          · rw [hz ha]; simp
    · unfold Extent.Kept
      by_cases ha : e.access = 2
      · have h1 := d.sectors.toNat_lt
        have h2 := hw.2.1
        have h3 := hw.2.2
        have e1 : (e.first + e.count).toNat = e.endSector := by
          rw [UInt64.toNat_add]; unfold Extent.endSector at *; omega
        have e2 : (e.changes + e.count).toNat = e.written.2 := by
          rw [UInt64.toNat_add]; simp [Extent.written, ha] at *; omega
        have e3 : e.changes.toNat = e.written.1 := by simp [Extent.written, ha]
        simp only [ha, bne_self_eq_false, Bool.false_or, forall_const]
        exact disjoint_iff (p := e.written) (q := (e.first.toNat, e.endSector)) e3 e2 rfl e1
      · simp [ha]
    · simp [Core.Manifest.flowsTo, flowsTo, Served]

/-- The words of what is written for an extent. -/
theorem written_words {e : Extent} (h : e.endSector < 2 ^ 64) (hw : e.written.2 < 2 ^ 64) :
    (Core.Manifest.writtenFrom e.first e.access e.changes).toNat = e.written.1 ∧
      (Core.Manifest.writtenTo e.first e.count e.access e.changes).toNat = e.written.2 := by
  unfold Core.Manifest.writtenFrom Core.Manifest.writtenTo
  unfold Extent.written at *
  unfold Extent.endSector at *
  by_cases h0 : e.access = 0
  · simp only [h0, beq_self_eq_true, ite_true, UInt64.toNat_add, true_and]; omega
  · by_cases h2 : e.access = 2
    · simp only [h2] at hw ⊢
      simp only [show ((2 : UInt64) = 0) = False by decide, ite_false, ite_true] at hw
      simp only [show ((2 : UInt64) == 0) = false by decide, beq_self_eq_true, ite_true,
        show ((2 : UInt64) = 0) = False by decide, ite_false, Bool.false_eq_true,
        UInt64.toNat_add, true_and]
      omega
    · simp [h0, h2]

/-- **Refinement**, for two extents of which all that they read and write ends before 2^64. -/
theorem separate_agrees (c : UInt64) (x : Extent × Extent)
    (h1 : x.1.endSector < 2 ^ 64 ∧ x.1.written.2 < 2 ^ 64)
    (h2 : x.2.endSector < 2 ^ 64 ∧ x.2.written.2 < 2 ^ 64) :
    Agrees (Core.Manifest.separate x.1.machine x.1.disk x.1.first x.1.count x.1.use x.1.access
      x.1.changes x.2.machine x.2.disk x.2.first x.2.count x.2.use x.2.access x.2.changes)
      (separate c.toNat x) := by
  have e1 : (x.1.first + x.1.count).toNat = x.1.endSector := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h1.1
  have e2 : (x.2.first + x.2.count).toNat = x.2.endSector := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h2.1
  obtain ⟨a1, a2⟩ := written_words h1.1 h1.2
  obtain ⟨b1, b2⟩ := written_words h2.1 h2.2
  refine need_agrees (by simp; grind) rfl fun _ => need_agrees ?_ rfl fun _ => ⟨rfl, by decide⟩
  have d1 := disjoint_iff (p := x.1.written) (q := (x.2.first.toNat, x.2.endSector)) a1 a2 rfl e2
  have d2 := disjoint_iff (p := x.1.written) (q := x.2.written) a1 a2 b1 b2
  have d3 := disjoint_iff (p := x.2.written) (q := (x.1.first.toNat, x.1.endSector)) b1 b2 rfl e1
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, d1, d2, d3, Extent.Apart]
  grind

/-- What each step of a pass that succeeds makes sure of holds of every row. -/
theorem fold_each {α : Type} {s : Nat → α → Except Refusal Nat} {P : α → Prop}
    (each : ∀ c x n, s c x = .ok n → P x) {xs : List α} {c n : Nat}
    (h : xs.foldlM s c = .ok n) : ∀ x ∈ xs, P x := by
  induction xs generalizing c with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldlM_cons, bind_eq_ok] at h
    obtain ⟨a, h1, h2⟩ := h
    exact List.forall_mem_cons.mpr ⟨each _ _ _ h1, ih h2⟩

/-- Both of a pair are in the list. -/
theorem mem_laterPairs {α : Type} {xs : List α} {x : α × α} (h : x ∈ laterPairs xs) :
    x.1 ∈ xs ∧ x.2 ∈ xs := by
  induction xs with
  | nil => simp [laterPairs] at h
  | cons a xs ih =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
      exact ⟨.head _, .tail _ hb⟩
    · exact ⟨.tail _ (ih h).1, .tail _ (ih h).2⟩

/-- An extent of a disk that passed ends before 2^64, and so does what is written for it. -/
theorem extent_end {m : Manifest} {a b : Nat} (hd : m.disks.foldlM m.disk 0 = .ok a)
    (he : m.extents.foldlM m.extent 0 = .ok b) {e : Extent} (h : e ∈ m.extents) :
    e.endSector < 2 ^ 64 ∧ e.written.2 < 2 ^ 64 := by
  have h1 := fold_each (P := fun d : Disk => d.sectors.toNat ≤ mostSectors)
    (by intro c x n h; simp only [Manifest.disk, need_eq_ok] at h; exact h.2.1.2) hd
  have h2 := fold_each (P := fun e : Extent => ∃ d ∈ m.disks, e.endSector ≤ d.sectors.toNat ∧
      e.written.2 ≤ d.sectors.toNat)
    (by
      intro c x n h
      simp only [Manifest.extent, need_eq_ok] at h
      replace h := h.2.2.2
      split at h
      · cases h
      · next d hx =>
        simp only [need_eq_ok] at h
        exact ⟨d, List.mem_of_getElem? hx, h.2.1.2⟩) he
  obtain ⟨d, hm, hl⟩ := h2 e h
  have := h1 d hm
  unfold mostSectors at this; omega

/-- **Refinement**, for whether a machine has extents. -/
theorem stored_agrees (m : Manifest) (c : UInt64) (x : Machine × Nat)
    (h : ∀ use, (m.extentsOf x.2 use).length < 2 ^ 64) :
    Agrees (Core.Manifest.stored x.1.flags (UInt64.ofNat (m.extentsOf x.2 0).length)
      (UInt64.ofNat (m.extentsOf x.2 1).length)) (m.stored c.toNat x) := by
  have some : ∀ (b : Bool) (use : UInt64),
      (b == decide (0 < UInt64.ofNat (m.extentsOf x.2 use).length)) = true ↔
        (b = true ↔ 0 < (m.extentsOf x.2 use).length) := fun b use => by
    rw [beq_iff_eq, Bool.eq_iff_iff, decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (h use)]
    exact Iff.rfl
  exact need_agrees (some x.1.disk 0) rfl fun _ => need_agrees (some x.1.variables 1) rfl fun _ =>
    ⟨rfl, by decide⟩

/-- **Refinement**, for a virtual CPU that is counted. -/
theorem tally_agrees (c i : UInt64) (v : Vcpu) (hc : c.toNat ≤ mostProcessors) :
    Agrees (Core.Manifest.tally c i v.machine) (tally i.toNat c.toNat v) := by
  unfold mostProcessors at hc
  unfold Core.Manifest.tally tally
  by_cases h : v.machine = i
  · subst h
    rw [ite_eq_left (beq_self_eq_true _), ite_eq_left rfl]
    exact need_agrees (by unfold mostProcessors; agree) rfl fun _ =>
      ⟨succ_toNat (by omega), by omega⟩
  · rw [ite_eq_right (by simpa using h), ite_eq_right (by simpa [UInt64.toNat_inj] using h)]
    exact ⟨rfl, by omega⟩

/-- **Refinement**, for the number of virtual CPUs. -/
theorem processors_agrees (c : UInt64) :
    Agrees (Core.Manifest.processors c) (need (0 < c.toNat) .processors (.ok 0)) :=
  need_agrees (by agree) rfl fun _ => ⟨rfl, by decide⟩

/-- A word's low 21 bits are clear when it is a whole number of blocks. -/
theorem block_iff (a : UInt64) : a &&& 0x1fffff = 0 ↔ a.toNat % 0x200000 = 0 := by
  rw [← UInt64.toNat_inj, UInt64.toNat_and]
  exact iff_of_eq (congrArg (· = 0) (Nat.and_two_pow_sub_one_eq_mod _ 21))

private theorem without_iff {b : Bool} {place o l : UInt64}
    (sum : (o + l).toNat = o.toNat + l.toNat) :
    Core.Manifest.without b place o l = true ↔
      (b = true → Without place.toNat o.toNat l.toNat) := by
  unfold Core.Manifest.without Without
  rw [← sum, ← UInt64.lt_iff_toNat_lt, ← UInt64.le_iff_toNat_le]
  cases b <;> simp

/-- **Refinement**, for a region of a machine's RAM. -/
theorem piece_agrees (k : Machine) (c i p : UInt64) (r : Region) (hc : c.toNat ≤ mostRam) :
    Agrees (Core.Manifest.piece c i k.flags k.address p r.length r.use r.guest r.owner)
      (piece k i.toNat p c.toNat r) := by
  have hm : mostRam = 548682072064 := rfl
  rw [hm] at hc
  unfold Core.Manifest.piece piece
  by_cases h : r.IsRamOf i.toNat
  · rw [ite_eq_left h, ite_eq_left (by
      obtain ⟨h1, h2, h3⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
      exact ⟨⟨h1, UInt64.toNat_inj.mp h2⟩, h3⟩)]
    refine need_agrees ?_ rfl fun hs => ?_
    · rw [hm]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h1] at h2
        rw [UInt64.le_iff_toNat_le] at h1
        change _ ≤ 548682072064 at h1; change _ ≤ 548682072064 - _ at h2; omega
      · intro h1
        have h2 : r.length ≤ 0x7fc0000000 :=
          UInt64.le_iff_toNat_le.mpr (by show _ ≤ 548682072064; omega)
        refine ⟨h2, ?_⟩
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h2]
        show _ ≤ 548682072064 - _; omega
    · rw [hm] at hs
      have sum : (c + r.length).toNat = c.toNat + r.length.toNat := by
        rw [UInt64.toNat_add]; omega
      refine need_agrees ?_ rfl fun _ => need_agrees ?_ rfl fun _ => ⟨sum, by omega⟩
      · unfold Machine.Pool
        rw [show Core.Manifest.common k.flags = k.common from rfl,
          show Core.Manifest.served k.flags k.address = k.served from rfl,
          show Core.Manifest.variables k.flags = k.variables from rfl]
        unfold Machine.VariablesPool Machine.CommonPool Machine.commonPlace
          Core.Manifest.commonPlace
        rw [show Core.Manifest.variables k.flags = k.variables from rfl]
        cases k.common <;> cases k.variables <;>
          simp only [Bool.false_eq_true, ite_true, ite_false, Bool.or_eq_true, Bool.and_eq_true,
            bne_iff_ne, beq_iff_eq, ne_eq, block_iff] <;>
          simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le, Machine.OwnPool,
            Machine.disk, Machine.network, Machine.terminal, Machine.entropy,
            Machine.sockets, Odo.Spec.Board.socketPoolSize, Odo.Spec.Board.socketPlace,
            Odo.Spec.Board.poolSize, Odo.Spec.Board.networkPoolSize,
            Odo.Spec.Board.terminalPoolSize, Odo.Spec.Board.entropyPoolSize,
            Odo.Spec.Board.terminalPlace, Odo.Spec.Board.entropyPlace,
            Odo.Spec.Board.windowPlace, Odo.Spec.Board.variablesPlace,
            Odo.Spec.Board.variablesPoolSize, Odo.Spec.Board.mostCommon, bne_iff_ne, ne_eq,
            beq_iff_eq, ← UInt64.toNat_inj, UInt64.reduceToNat] <;>
          grind
      · unfold Machine.Private
        rw [show Core.Manifest.common k.flags = k.common from rfl]
        unfold Machine.commonPlace Core.Manifest.commonPlace
        rw [show Core.Manifest.variables k.flags = k.variables from rfl]
        cases k.common <;> cases k.variables <;>
          simp only [Bool.false_eq_true, ite_true, ite_false, Bool.or_eq_true, Bool.and_eq_true,
            bne_iff_ne, beq_iff_eq, ne_eq, decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
            without_iff sum, Machine.disk, Machine.network, Machine.terminal, Machine.entropy,
            Machine.sockets, Odo.Spec.Board.socketPoolSize, Odo.Spec.Board.socketPlace,
            Odo.Spec.Board.poolSize, Odo.Spec.Board.networkPoolSize,
            Odo.Spec.Board.terminalPoolSize, Odo.Spec.Board.entropyPoolSize,
            Odo.Spec.Board.terminalPlace, Odo.Spec.Board.entropyPlace,
            Odo.Spec.Board.windowPlace, Odo.Spec.Board.variablesPlace,
            Odo.Spec.Board.variablesPoolSize, ← UInt64.toNat_inj, UInt64.reduceToNat] <;>
          grind
  · rw [ite_eq_right h, ite_eq_right (by
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
      rintro ⟨⟨h1, h2⟩, h3⟩
      exact h ⟨h1, congrArg _ h2, h3⟩)]
    exact ⟨rfl, by omega⟩

/-- **Refinement**, for the size of a machine's RAM. -/
theorem enough_agrees (k : Machine) (s p : UInt64) :
    Agrees (Core.Manifest.enough s k.flags k.address p)
      (need (k.Enough p s.toNat) .ramSize (.ok 0)) := by
  refine need_agrees ?_ rfl fun _ => ⟨rfl, by decide⟩
  rw [show Core.Manifest.common k.flags = k.common from rfl,
    show Core.Manifest.served k.flags k.address = k.served from rfl]
  unfold Machine.Enough Machine.commonPlace Core.Manifest.commonPlace
  rw [show Core.Manifest.variables k.flags = k.variables from rfl]
  cases k.common <;> cases k.variables <;>
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, ne_eq, decide_eq_true_eq,
    UInt64.lt_iff_toNat_lt, Odo.Spec.Board.windowPlace, Odo.Spec.Board.variablesPlace,
    Odo.Spec.Board.variablesPoolSize, ite_true, ite_false, Bool.false_eq_true,
    Odo.Spec.Board.socketPlace, Odo.Spec.Board.socketPoolSize,
    Odo.Spec.Board.entropyPlace, Odo.Spec.Board.terminalPlace, Odo.Spec.Board.poolSize,
    Odo.Spec.Board.networkPoolSize, Odo.Spec.Board.terminalPoolSize,
    Odo.Spec.Board.entropyPoolSize, ← UInt64.toNat_inj, UInt64.reduceToNat] <;>
  grind

/-! ## The loops -/

/-- Goes on unless the answer so far is a refusal. -/
noncomputable def andThen (w : UInt64) (next : UInt64 → UInt64) : UInt64 :=
  if w < 0x8000000000000000 then next w else w

/-- Runs a step over rows, each starting from what the one before it left. -/
noncomputable def pass {α : Type} (step : UInt64 → α → UInt64) : UInt64 → List α → UInt64
  | c, [] => c
  | c, x :: xs => andThen (step c x) fun n => pass step n xs

/-- One machine as its guest finds it.  `n` is the machine's number. -/
noncomputable def guest (m : Manifest) (k : Machine) (n : UInt64) : UInt64 :=
  let pictures := m.picturesOf n.toNat
  andThen (pass (fun c v => Core.Manifest.tally c n v.machine) 0 m.vcpus) fun count =>
  andThen (Core.Manifest.processors count) fun _ =>
  andThen (pass (fun c r => Core.Manifest.piece c n k.flags k.address pictures r.length r.use
    r.guest r.owner) 0 m.regions) fun size =>
  Core.Manifest.enough size k.flags k.address pictures

/-- The validator.  `rust/odo-core-manifest` runs the same loops, and reads each
row's words as `Odo.Spec.Manifest.table` does. -/
noncomputable def validate (words : List UInt64) : UInt64 :=
  let length := UInt64.ofNat words.length
  let count := fun t => wordAt words (t + 1)
  let m := tables words
  andThen (Core.Manifest.begin (wordAt words 0) length) fun first =>
  andThen (pass (fun a t => Core.Manifest.table (UInt64.ofNat t) a (count t) length) first
    (List.range 13)) fun _ =>
  andThen (pass (fun _ d => Core.Manifest.domain (count 0) d.label d.reach) 0 m.domains) fun _ =>
  andThen (pass (fun _ x => Core.Manifest.flow x.1.label x.1.reach (UInt64.ofNat x.2.2)
    x.2.1.label) 0 m.pairs) fun _ =>
  andThen (pass (fun c i => Core.Manifest.image c i.item) 0 m.images) fun _ =>
  andThen (pass (fun c p => Core.Manifest.program c (count 0) (count 1) p.domain p.image
    p.run.core p.run.priority p.run.budget p.run.period) 0 m.programs) fun used =>
  andThen (pass (fun c k => Core.Manifest.machine c (count 2) (count 1) k.monitor k.image
    k.initramfs k.commandLine k.flags k.address) 0 m.machines) fun _ =>
  andThen (pass (fun c v => Core.Manifest.vcpu c (count 3) v.machine v.run.core v.run.priority
    v.run.budget v.run.period) used m.vcpus) fun used =>
  andThen (pass (fun c r => Core.Manifest.region c (count 2) (count 3) r.base r.length r.use
    r.guest r.owner) 0 m.regions) fun _ =>
  andThen (pass (fun c s =>
    let r := (m.regions[s.region.toNat]?).getD ⟨0, 0, 0, 0, 0⟩
    Core.Manifest.share c (count 2) (count 5) s.region s.program s.write r.use r.guest
      (flagsOf m r) (m.labelOf (m.keeper r.guest r.owner)) (m.labelOf s.program.toNat))
    0 m.shares) fun _ =>
  andThen (pass (fun c i => Core.Manifest.interrupt c (count 2) (count 3) i.number i.guest
    i.owner) 0 m.interrupts) fun _ =>
  andThen (pass (fun c x => Core.Manifest.channel c (count 2) x.source x.target x.signal
    (m.labelOf x.source.toNat) (m.labelOf x.target.toNat)) 0 m.channels) fun _ =>
  andThen (pass (fun _ d => Core.Manifest.desktop (count 2) d.screen d.input) 0 m.desktops)
    fun _ =>
  andThen (pass (fun c w => Core.Manifest.window c (count 3) (count 9) w.machine w.name0 w.name1
    w.color w.hears (m.labelOf (m.keeper 1 w.machine)) (m.labelOf m.desk.screen.toNat)
    (m.labelOf m.desk.input.toNat)) 0 m.windows) fun _ =>
  andThen (pass (fun _ w =>
    let r := (m.regions[w.pictures.toNat]?).getD ⟨0, 0, 0, 0, 0⟩
    Core.Manifest.pictures (count 5) w.pictures w.width w.height w.slots r.use r.guest r.length
      (m.domainOf r.owner.toNat) (m.domainOf (m.keeper 1 w.machine))) 0 m.windows) fun _ =>
  andThen (pass (fun _ x => Core.Manifest.alike x.1.name0 x.1.name1 x.1.color x.1.pictures
    x.2.name0 x.2.name1 x.2.color x.2.pictures) 0 (laterPairs m.windows)) fun _ =>
  andThen (pass (fun _ x => Core.Manifest.apart x.1.address x.2.address) 0
    (laterPairs m.machines)) fun _ =>
  andThen (pass (fun _ x => guest m x.1 (UInt64.ofNat x.2)) 0 m.machines.zipIdx) fun _ =>
  andThen (pass (fun _ d => Core.Manifest.disk (count 2) d.server d.sectors) 0 m.disks) fun _ =>
  andThen (pass (fun _ e =>
    let d := (m.disks[e.disk.toNat]?).getD ⟨0, 0⟩
    Core.Manifest.extent (count 3) (count 11) e.machine e.disk e.first e.count e.use e.access
      e.changes d.sectors (m.labelOf d.server.toNat) (m.labelOf (m.keeper 1 e.machine))) 0
      m.extents) fun _ =>
  andThen (pass (fun _ x => Core.Manifest.separate x.1.machine x.1.disk x.1.first x.1.count
    x.1.use x.1.access x.1.changes x.2.machine x.2.disk x.2.first x.2.count x.2.use x.2.access
    x.2.changes) 0 (laterPairs m.extents)) fun _ =>
  andThen (pass (fun _ x => Core.Manifest.stored x.1.flags
    (UInt64.ofNat (m.extentsOf x.2 0).length) (UInt64.ofNat (m.extentsOf x.2 1).length)) 0
    m.machines.zipIdx) fun _ => used

/-- Going on agrees with going on. -/
theorem andThen_agrees {w : UInt64} {x : Except Refusal Nat} {f : UInt64 → UInt64}
    {g : Nat → Except Refusal Nat} (h : Agrees w x)
    (hf : w.toNat < 2 ^ 63 → x = .ok w.toNat → Agrees (f w) (g w.toNat)) :
    Agrees (andThen w f) (x >>= g) := by
  unfold andThen
  cases x with
  | ok n =>
    obtain ⟨rfl, hn⟩ := h
    rw [ite_eq_left (UInt64.lt_iff_toNat_lt.mpr hn)]
    exact hf hn rfl
  | error r =>
    have hw : w.toNat = 2 ^ 63 + r.code := h
    rw [ite_eq_right (by rw [UInt64.lt_iff_toNat_lt, hw]; show ¬ _ < 2 ^ 63; omega)]
    exact h

/-- A pass agrees when each step does from what the steps before it can leave. -/
theorem pass_agrees_from {α : Type} {step : UInt64 → α → UInt64}
    {s : Nat → α → Except Refusal Nat} {I : Nat → Prop} (hI : ∀ n, I n → n < 2 ^ 63)
    (keep : ∀ c x n, I c → s c x = .ok n → I n) (xs : List α) (c : UInt64) (hc : I c.toNat)
    (h : ∀ c, I c.toNat → ∀ x ∈ xs, Agrees (step c x) (s c.toNat x)) :
    Agrees (pass step c xs) (xs.foldlM s c.toNat) := by
  induction xs generalizing c with
  | nil => exact ⟨rfl, hI _ hc⟩
  | cons x xs ih =>
    exact andThen_agrees (h c hc x (.head _)) fun _ e => ih _ (keep _ _ _ hc e)
      fun c hc y hy => h c hc y (.tail _ hy)

/-- A pass agrees when each step does. -/
theorem pass_agrees {α : Type} {step : UInt64 → α → UInt64} {s : Nat → α → Except Refusal Nat}
    (xs : List α) (c : UInt64) (hc : c.toNat < 2 ^ 63)
    (h : ∀ c, ∀ x ∈ xs, Agrees (step c x) (s c.toNat x)) :
    Agrees (pass step c xs) (xs.foldlM s c.toNat) := by
  induction xs generalizing c with
  | nil => exact ⟨rfl, hc⟩
  | cons x xs ih =>
    exact andThen_agrees (h c x (.head _)) fun hn _ => ih _ hn fun c y hy => h c y (.tail _ hy)

/-- What the steps of a pass keep, the pass keeps. -/
theorem fold_keeps {α : Type} {s : Nat → α → Except Refusal Nat} {I : Nat → Prop}
    (keep : ∀ c x n, I c → s c x = .ok n → I n) (xs : List α) (c n : Nat) (hc : I c)
    (h : xs.foldlM s c = .ok n) : I n := by
  induction xs generalizing c with
  | nil => cases h; exact hc
  | cons x xs ih =>
    rw [List.foldlM_cons, bind_eq_ok] at h
    obtain ⟨a, h1, h2⟩ := h
    exact ih a (keep _ _ _ hc h1) h2

/-- Giving out a budget keeps every core within its time. -/
theorem run_keeps {c n : Nat} {r : Run} (hc : Kept c) (h : run c r = .ok n) : Kept n := by
  obtain ⟨⟨hp, _⟩, hs, rfl⟩ := run_eq_ok.mp h
  exact (hc.add hp.1 hs).1

/-- So does a program. -/
theorem program_keeps (m : Manifest) (c : Nat) (p : Program) (n : Nat) (hc : Kept c)
    (h : m.program c p = .ok n) : Kept n := by
  simp only [Manifest.program, need_eq_ok] at h
  exact run_keeps hc h.2.2

/-- And a virtual CPU. -/
theorem vcpu_keeps (m : Manifest) (c : Nat) (v : Vcpu) (n : Nat) (hc : Kept c)
    (h : m.vcpu c v = .ok n) : Kept n := by
  simp only [Manifest.vcpu, need_eq_ok] at h
  exact run_keeps hc h.2

/-- Counting keeps the count within what a monitor can keep. -/
theorem tally_keeps (i c : Nat) (v : Vcpu) (n : Nat) (hc : c ≤ mostProcessors)
    (h : tally i c v = .ok n) : n ≤ mostProcessors := by
  unfold tally at h
  split at h
  · simp only [need_eq_ok, Except.ok.injEq] at h; omega
  · cases h; exact hc

/-- Putting RAM together keeps it within a guest's addresses. -/
theorem piece_keeps (k : Machine) (i : Nat) (p : UInt64) (c : Nat) (r : Region) (n : Nat)
    (hc : c ≤ mostRam) (h : piece k i p c r = .ok n) : n ≤ mostRam := by
  unfold piece at h
  split at h
  · simp only [need_eq_ok, Except.ok.injEq] at h; omega
  · cases h; exact hc

/-- **Refinement**, for a machine as its guest finds it. -/
theorem guest_agrees (m : Manifest) (c : Nat) (k : Machine) (n : UInt64) :
    Agrees (guest m k n) (m.guest c (k, n.toNat)) := by
  unfold Refinement.Manifest.guest Spec.Manifest.Manifest.guest
  refine andThen_agrees (pass_agrees_from (I := (· ≤ mostProcessors))
    (fun n h => by unfold mostProcessors at h; omega) (tally_keeps _) _ 0 (Nat.zero_le _)
    fun c hc v _ => tally_agrees c n v hc) fun _ _ => ?_
  refine andThen_agrees (processors_agrees _) fun _ _ => ?_
  refine andThen_agrees (pass_agrees_from (I := (· ≤ mostRam))
    (fun n h => by have : mostRam = 548682072064 := rfl; omega) (piece_keeps _ _ _) _ 0
    (Nat.zero_le _) fun c hc r _ => piece_agrees k c n _ r hc) fun _ _ => ?_
  exact enough_agrees k _ _

/-- The last word a table may end at, if it is within its limit. -/
theorem width_mul_le {t n : Nat} (ht : t < 13) (h : n ≤ limits.getD t 0) :
    widths.getD t 0 * n ≤ 1280 := by
  have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨
    t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;>
    simp [widths, limits] at * <;> omega

/-- Two choices with equivalent conditions and equal answers. -/
theorem ite_of_iff {p q : Prop} [Decidable p] [Decidable q] {a b c : UInt64} (h : p ↔ q)
    (hab : a = b) : (if p then a else c) = if q then b else c := by
  subst hab
  by_cases hq : q
  · rw [ite_eq_left hq, ite_eq_left (h.mpr hq)]
  · rw [ite_eq_right hq, ite_eq_right (fun hp => hq (h.mp hp))]

/-- What the core asks of one table. -/
theorem table_eq {t : Nat} (ht : t < 13) (a n l : UInt64) :
    Core.Manifest.table (UInt64.ofNat t) a n l =
      if n.toNat ≤ limits.getD t 0 ∧ l.toNat < 2 ^ 32 ∧ a.toNat ≤ l.toNat ∧
          a.toNat + widths.getD t 0 * n.toNat ≤ l.toNat ∧
          (t = 12 → a.toNat + widths.getD t 0 * n.toNat = l.toNat) then
        UInt64.ofNat (a.toNat + widths.getD t 0 * n.toNat)
      else 0x8000000000000001 := by
  have hw : (Core.Manifest.width (UInt64.ofNat t)).toNat = widths.getD t 0 ∧
      (Core.Manifest.limit (UInt64.ofNat t)).toNat = limits.getD t 0 ∧
      UInt64.ofNat t < 13 ∧ (UInt64.ofNat t ≠ 12 ↔ t ≠ 12) := by
    have : ∀ t : Fin 13, (Core.Manifest.width (UInt64.ofNat t)).toNat = widths.getD t 0 ∧
      (Core.Manifest.limit (UInt64.ofNat t)).toNat = limits.getD t 0 ∧
      UInt64.ofNat t < 13 ∧ (UInt64.ofNat t ≠ 12 ↔ t.val ≠ 12) := by decide
    exact this ⟨t, ht⟩
  obtain ⟨w1, w2, w3, w4⟩ := hw
  by_cases hn : n.toNat ≤ limits.getD t 0 ∧ a.toNat ≤ l.toNat
  · have hm := width_mul_le ht hn.1
    have hp : (Core.Manifest.width (UInt64.ofNat t) * n).toNat = widths.getD t 0 * n.toNat := by
      rw [UInt64.toNat_mul, w1]; omega
    have hs := UInt64.toNat_sub_of_le l a (UInt64.le_iff_toNat_le.mpr hn.2)
    have hl := l.toNat_lt
    unfold Core.Manifest.table Core.Manifest.need
    refine ite_of_iff ?_ ?_
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq,
        w3, w4, true_and, UInt64.le_iff_toNat_le, w2, hp, hs,
        ← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt]
      show (((_ ∧ _ < 4294967296) ∧ _) ∧ _) ∧ _ ↔ _
      omega
    · rw [← UInt64.toNat_inj, UInt64.toNat_add, hp, UInt64.toNat_ofNat']
  · rw [ite_eq_right (by omega)]
    unfold Core.Manifest.table Core.Manifest.need
    refine ite_eq_right ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, w2]
    omega

/-- A table starts no earlier than the one before it. -/
theorem start_mono (words : List UInt64) {s t : Nat} (h : s ≤ t) :
    start words s ≤ start words t := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- From table `s` on, no table is too long and the last one ends the manifest. -/
def Fits (words : List UInt64) (s : Nat) : Prop :=
  (∀ t < 13, s ≤ t → rowCount words t ≤ limits.getD t 0) ∧ start words 13 = words.length

/-- The loop over the tables, from table `s` on: it ends at the manifest's end or
refuses the layout. -/
theorem places_eq (words : List UInt64) (hl : words.length < 2 ^ 32) (k s : Nat) (a : UInt64)
    (hs : s + k = 13) (hk : 0 < k) (ha : a.toNat = start words s) :
    let w := pass (fun a t => Core.Manifest.table (UInt64.ofNat t) a (wordAt words (t + 1))
        (UInt64.ofNat words.length)) a (List.range' s k)
    (Fits words s → w = UInt64.ofNat words.length) ∧
      (¬ Fits words s → w = 0x8000000000000001) := by
  have hlen : (UInt64.ofNat words.length).toNat = words.length := by
    rw [UInt64.toNat_ofNat']; omega
  induction k generalizing s a with
  | zero => omega
  | succ k ih =>
    rw [List.range'_succ]
    simp only [pass]
    rw [table_eq (by omega), hlen, ha]
    have hr : (wordAt words (s + 1)).toNat = rowCount words s := rfl
    have hst : start words s + widths.getD s 0 * rowCount words s = start words (s + 1) := rfl
    rw [hr, hst]
    have h9 := start_mono words (show s + 1 ≤ 13 by omega)
    have h0 := start_mono words (show s ≤ s + 1 by omega)
    by_cases hc : rowCount words s ≤ limits.getD s 0 ∧ start words (s + 1) ≤ words.length ∧
        (s = 12 → start words (s + 1) = words.length)
    · obtain ⟨c1, c2, c3⟩ := hc
      rw [ite_eq_left ⟨c1, hl, by omega, c2, c3⟩]
      have hn : (UInt64.ofNat (start words (s + 1))).toNat = start words (s + 1) := by
        rw [UInt64.toNat_ofNat']; omega
      unfold andThen
      rw [ite_eq_left (by rw [UInt64.lt_iff_toNat_lt, hn]; show _ < 9223372036854775808; omega)]
      cases k with
      | zero =>
        have h8 : s = 12 := by omega
        subst h8
        refine ⟨fun _ => by simp [pass, c3 rfl], fun h => absurd ⟨fun t h1 h2 => ?_, c3 rfl⟩ h⟩
        have : t = 12 := by omega
        subst this; exact c1
      | succ k =>
        have hf : Fits words s ↔ Fits words (s + 1) := by
          refine and_congr_left fun _ => ⟨fun h t h1 h2 => h t h1 (by omega), fun h t h1 h2 => ?_⟩
          rcases Nat.eq_or_lt_of_le h2 with rfl | h3
          · exact c1
          · exact h t h1 h3
        rw [hf]
        exact ih (s + 1) _ (by omega) (by omega) hn
    · rw [ite_eq_right (by rintro ⟨h1, _, _, h4, h5⟩; exact hc ⟨h1, h4, h5⟩)]
      refine ⟨fun ⟨h1, h2⟩ => absurd ⟨h1 s (by omega) (Nat.le_refl _), by omega, ?_⟩ hc,
        fun _ => rfl⟩
      rintro rfl; exact h2

/-- A manifest that is laid out is short. -/
theorem LaidOut.length_lt {words : List UInt64} (h : LaidOut words) :
    words.length < 2 ^ 32 := by
  obtain ⟨_, h1, h2⟩ := h
  have : ∀ t ≤ 13, start words t ≤ 14 + 1280 * t := by
    intro t ht
    induction t with
    | zero => exact Nat.le_refl _
    | succ t ih =>
      have := ih (by omega)
      have := width_mul_le (by omega) (h1 t (by omega))
      simp only [start]; omega
  have := this 13 (Nat.le_refl _)
  omega

/-- **The validator is the specification**: on every sequence of words it gives
the budgets or the refusal that `Odo.Spec.Manifest` gives. -/
theorem validate_eq_spec (words : List UInt64) (hw : words.length < 2 ^ 64) :
    Agrees (validate words)
      (if LaidOut words then (tables words).check else .error .layout) := by
  have hlen : (UInt64.ofNat words.length).toNat = words.length := by
    rw [UInt64.toNat_ofNat']; omega
  by_cases h : LaidOut words
  · rw [ite_eq_left h]
    have hs := LaidOut.length_lt h
    obtain ⟨h0, h1, h2⟩ := h
    have h14 : 14 ≤ words.length := h2 ▸ start_mono words (Nat.zero_le 13)
    have hp := (places_eq words hs 13 0 14 rfl (by decide) rfl).1 ⟨fun t ht _ => h1 t ht, h2⟩
    rw [← List.range_eq_range'] at hp
    have hb : Core.Manifest.begin (wordAt words 0) (UInt64.ofNat words.length) = 14 := by
      unfold Core.Manifest.begin Core.Manifest.need
      refine ite_eq_left ?_
      rw [h0, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, hlen]
      exact ⟨rfl, h14⟩
    unfold validate
    simp only [hb]
    rw [andThen, ite_eq_left (by decide), hp, andThen,
      ite_eq_left (by rw [UInt64.lt_iff_toNat_lt, hlen]; show _ < 9223372036854775808; omega)]
    have c0 : (wordAt words 1).toNat ≤ 32 := h1 0 (by decide)
    have c2 : (wordAt words 3).toNat ≤ 64 := h1 2 (by decide)
    have c2' : (wordAt words 3).toNat ≤ 256 := by omega
    have c5 : (wordAt words 6).toNat ≤ 256 := h1 5 (by decide)
    have n0 : (wordAt words 1).toNat = (tables words).domains.length := by
      simp [tables, table, rowCount]
    have n1 : (wordAt words 2).toNat = (tables words).images.length := by
      simp [tables, table, rowCount]
    have n2 : (wordAt words 3).toNat = (tables words).programs.length := by
      simp [tables, table, rowCount]
    have n3 : (wordAt words 4).toNat = (tables words).machines.length := by
      simp [tables, table, rowCount]
    have n5 : (wordAt words 6).toNat = (tables words).regions.length := by
      simp [tables, table, rowCount]
    have n9 : (wordAt words 10).toNat = (tables words).desktops.length := by
      simp [tables, table, rowCount]
    have n11 : (wordAt words 12).toNat = (tables words).disks.length := by
      simp [tables, table, rowCount]
    have n12 : (wordAt words 13).toNat = (tables words).extents.length := by
      simp [tables, table, rowCount]
    have c12 : (wordAt words 13).toNat ≤ 128 := h1 12 (by decide)
    have c3 : (wordAt words 4).toNat ≤ 32 := h1 3 (by decide)
    generalize tables words = m at *
    unfold Manifest.check
    have z : (0 : UInt64).toNat < 2 ^ 63 := by decide
    refine andThen_agrees (pass_agrees _ 0 z fun c d _ => domain_agrees m _ c d n0 c0) fun _ _ => ?_
    refine andThen_agrees (pass_agrees _ 0 z fun c x hx => ?_) fun _ _ => ?_
    · have hj : x.2.2 < m.domains.length := by
        have := (forall_pairs (m := m) (P := fun x => x.2.2 < m.domains.length)).mpr
          (fun a _ j b hb => (List.getElem?_eq_some_iff.mp hb).1)
        exact this x hx
      have hn : (UInt64.ofNat x.2.2).toNat = x.2.2 := by rw [UInt64.toNat_ofNat']; omega
      have := flow_agrees x.1 x.2.1 c (UInt64.ofNat x.2.2) (by omega)
      rwa [hn] at this
    refine andThen_agrees (pass_agrees _ 0 z fun c i _ => image_agrees c i) fun _ _ => ?_
    refine andThen_agrees (pass_agrees_from (fun _ => kept_lt) (program_keeps m) _ 0 kept_zero
      fun c hc p _ => program_agrees m c _ _ hc p n0 n1) fun _ hu => ?_
    have hu := fold_keeps (program_keeps m) _ _ _ kept_zero hu
    refine andThen_agrees (pass_agrees _ 0 z fun c k _ =>
      machine_agrees m c _ _ k n2 n1 c2') fun _ _ => ?_
    refine andThen_agrees (pass_agrees_from (fun _ => kept_lt) (vcpu_keeps m) _ _ hu
      fun c hc v _ => vcpu_agrees m c _ hc v n3) fun hv _ => ?_
    refine andThen_agrees (pass_agrees _ 0 z fun c r _ => region_agrees m c _ _ r n2 n3)
      fun _ _ => ?_
    refine andThen_agrees (pass_agrees _ 0 z fun c s _ => share_agrees m c _ _ s _ n2 n5
      c2' c5 (by intro r' hr'; simp [hr'])) fun _ _ => ?_
    refine andThen_agrees (pass_agrees _ 0 z fun c i _ => interrupt_agrees m c _ _ i n2 n3)
      fun _ _ => ?_
    refine andThen_agrees (pass_agrees _ 0 z fun c x _ => channel_agrees m c _ x n2 c2')
      fun _ _ => ?_
    refine andThen_agrees (pass_agrees _ 0 z fun c d _ => desktop_agrees m c _ d n2) fun _ _ => ?_
    refine andThen_agrees (pass_agrees _ 0 z fun c w _ => window_agrees m c _ _ w n3 c3 n9)
      fun _ _ => ?_
    refine andThen_agrees (pass_agrees _ 0 z fun c w _ => pictures_agrees m c _ w _ n5
      (by intro r' hr'; simp [hr'])) fun _ _ => ?_
    refine andThen_agrees (pass_agrees _ 0 z fun c x _ => alike_agrees c x) fun _ _ => ?_
    refine andThen_agrees (pass_agrees _ 0 z fun c x _ => apart_agrees c x) fun _ _ => ?_
    refine andThen_agrees (pass_agrees _ 0 z fun c x hx => ?_) fun _ _ => ?_
    · have hj := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hx)).1
      have := guest_agrees m c.toNat x.1 (UInt64.ofNat x.2)
      rwa [show (UInt64.ofNat x.2).toNat = x.2 by rw [UInt64.toNat_ofNat']; omega] at this
    refine andThen_agrees (pass_agrees _ 0 z fun c d _ => disk_agrees m c _ d n2) fun _ hd => ?_
    refine andThen_agrees (pass_agrees _ 0 z fun c e _ => extent_agrees m c _ _ e _ n3 n11
      (by intro d' hd'; simp [hd'])) fun _ he => ?_
    refine andThen_agrees (pass_agrees _ 0 z fun c x hx => separate_agrees c x
      (extent_end hd he (mem_laterPairs hx).1) (extent_end hd he (mem_laterPairs hx).2)) fun _ _ => ?_
    refine andThen_agrees (pass_agrees _ 0 z fun c x _ => stored_agrees m c x fun use => ?_)
      fun _ _ => ?_
    · have := List.length_filter_le
        (fun e : Extent => e.machine.toNat == x.2 && e.use == use) m.extents
      unfold Manifest.extentsOf; omega
    exact ⟨rfl, hv⟩
  · rw [ite_eq_right h]
    suffices validate words = 0x8000000000000001 by rw [this]; exact rfl
    have fail : ∀ f, andThen 0x8000000000000001 f = 0x8000000000000001 := fun _ => rfl
    unfold validate
    by_cases hb : wordAt words 0 = magic ∧ 14 ≤ words.length
    · have hb' : Core.Manifest.begin (wordAt words 0) (UInt64.ofNat words.length) = 14 := by
        unfold Core.Manifest.begin Core.Manifest.need
        refine ite_eq_left ?_
        rw [hb.1, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, hlen]
        exact ⟨rfl, hb.2⟩
      simp only [hb']
      rw [andThen, ite_eq_left (by decide)]
      by_cases hs : words.length < 2 ^ 32
      · have hp := (places_eq words hs 13 0 14 rfl (by decide) rfl).2
          fun hc => h ⟨hb.1, fun t ht => hc.1 t ht (Nat.zero_le _), hc.2⟩
        rw [← List.range_eq_range'] at hp
        rw [hp, fail]
      · have : pass (fun a t => Core.Manifest.table (UInt64.ofNat t) a (wordAt words (t + 1))
            (UInt64.ofNat words.length)) 14 (List.range 13) = 0x8000000000000001 := by
          rw [List.range_eq_range', List.range'_succ]
          simp only [pass]
          rw [table_eq (by decide), hlen, ite_eq_right (by omega), fail]
        rw [this, fail]
    · have : Core.Manifest.begin (wordAt words 0) (UInt64.ofNat words.length) =
          0x8000000000000001 := by
        unfold Core.Manifest.begin Core.Manifest.need
        refine ite_eq_right ?_
        rw [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, hlen, beq_iff_eq]
        exact hb
      simp only [this]
      exact fail _

end Odo.Refinement.Manifest
