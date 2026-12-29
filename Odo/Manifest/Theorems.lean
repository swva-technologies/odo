-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Manifest.Refinement

/-!
# The manifest: theorems
-/

namespace Odo.Spec.Manifest

/-! ## The checks accept exactly the well-formed manifests -/

/-- A pass that leaves nothing to the next row accepts every row by itself. -/
theorem pass_each {α : Type} {step : Nat → α → Except Refusal Nat} {P : α → Prop}
    (hs : ∀ c x n, step c x = .ok n ↔ P x ∧ n = 0) (xs : List α) (c : Nat) :
    (∃ n, xs.foldlM step c = .ok n) ↔ ∀ x ∈ xs, P x := by
  induction xs generalizing c with
  | nil => simp [pure, Except.pure]
  | cons x xs ih =>
    simp only [List.foldlM_cons, bind_eq_ok, hs, List.forall_mem_cons, ← ih 0]
    constructor
    · rintro ⟨n, a, ⟨hp, rfl⟩, h⟩; exact ⟨hp, n, h⟩
    · rintro ⟨hp, n, h⟩; exact ⟨n, 0, ⟨hp, rfl⟩, h⟩

/-- A pass that leaves a bound to the next row accepts rows in order. -/
theorem pass_ordered {α : Type} {step : Nat → α → Except Refusal Nat} {P : α → Prop}
    {first last : α → Nat} (hs : ∀ c x n, step c x = .ok n ↔ P x ∧ c ≤ first x ∧ n = last x)
    (hl : ∀ x, P x → first x ≤ last x) (xs : List α) (c : Nat) :
    (∃ n, xs.foldlM step c = .ok n) ↔
      (∀ x ∈ xs, P x ∧ c ≤ first x) ∧ xs.Pairwise fun a b => last a ≤ first b := by
  induction xs generalizing c with
  | nil => simp [pure, Except.pure]
  | cons x xs ih =>
    simp only [List.foldlM_cons, bind_eq_ok, hs, List.forall_mem_cons, List.pairwise_cons]
    constructor
    · rintro ⟨n, a, ⟨hp, hc, rfl⟩, h⟩
      obtain ⟨h1, h2⟩ := (ih _).mp ⟨n, h⟩
      have := hl x hp
      exact ⟨⟨⟨hp, hc⟩, fun y hy => ⟨(h1 y hy).1, by have := (h1 y hy).2; omega⟩⟩,
        fun y hy => (h1 y hy).2, h2⟩
    · rintro ⟨⟨⟨hp, hc⟩, h1⟩, h2, h3⟩
      obtain ⟨n, h⟩ := (ih (last x)).mpr ⟨fun y hy => ⟨(h1 y hy).1, h2 y hy⟩, h3⟩
      exact ⟨n, last x, ⟨hp, hc, rfl⟩, h⟩

/-- A pass that gives out budgets accepts rows when each core's fit in it, and
leaves what every core has given out. -/
theorem pass_cores {α : Type} {step : Nat → α → Except Refusal Nat} {P : α → Prop}
    {core : α → UInt64} {cost : α → Nat} (hp : ∀ x, P x → (core x).toNat < 4)
    (hs : ∀ u x n, step u x = .ok n ↔ P x ∧ usedOn u (core x).toNat + cost x ≤ 1000 ∧
      n = u + cost x * 65536 ^ (core x).toNat)
    (xs : List α) (u : Nat) (hu : Kept u) :
    (∀ n, xs.foldlM step u = .ok n → (∀ x ∈ xs, P x) ∧ Kept n ∧ ∀ c : UInt64, c.toNat < 4 →
      usedOn n c.toNat = usedOn u c.toNat + ((xs.filter (core · == c)).map cost).sum) ∧
    ((∀ x ∈ xs, P x) → (∀ c : UInt64, c.toNat < 4 →
      usedOn u c.toNat + ((xs.filter (core · == c)).map cost).sum ≤ 1000) →
        ∃ n, xs.foldlM step u = .ok n) := by
  induction xs generalizing u with
  | nil =>
    refine ⟨fun n h => ?_, fun _ _ => ⟨u, rfl⟩⟩
    cases h
    exact ⟨by simp, hu, by simp⟩
  | cons x xs ih =>
    have sum : ∀ c : UInt64, (((x :: xs).filter (core · == c)).map cost).sum =
        (if (core x).toNat = c.toNat then cost x else 0) +
          ((xs.filter (core · == c)).map cost).sum := by
      intro c
      rw [List.filter_cons]
      by_cases h : core x = c
      · simp [h]
      · simp [h, UInt64.toNat_inj]
    simp only [List.foldlM_cons, bind_eq_ok, hs, List.forall_mem_cons, sum]
    constructor
    · rintro n ⟨a, ⟨px, hx, rfl⟩, h⟩
      obtain ⟨ka, ha⟩ := hu.add (hp x px) hx
      obtain ⟨h1, h2, h3⟩ := (ih _ ka).1 n h
      exact ⟨⟨px, h1⟩, h2, fun c hc => by rw [h3 c hc, ha _ hc]; omega⟩
    · rintro ⟨px, h1⟩ h2
      have hx : usedOn u (core x).toNat + cost x ≤ 1000 := by
        have := h2 (core x) (hp x px)
        rw [ite_eq_left rfl] at this; omega
      obtain ⟨ka, ha⟩ := hu.add (hp x px) hx
      obtain ⟨n, h⟩ := (ih _ ka).2 h1 fun c hc => by
        have := h2 c hc
        rw [ha _ hc]; omega
      exact ⟨n, _, ⟨px, hx, rfl⟩, h⟩

/-- A core that no row names is given nothing. -/
theorem sum_other {α : Type} {core : α → UInt64} (cost : α → Nat) {xs : List α}
    (h : ∀ x ∈ xs, (core x).toNat < 4) {c : UInt64} (hc : ¬ c.toNat < 4) :
    ((xs.filter (core · == c)).map cost).sum = 0 := by
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  · intro x hx e
    exact hc (beq_iff_eq.mp e ▸ h x hx)

/-- What holds of every row and every later one. -/
theorem forall_laterPairs {α : Type} {P : α × α → Prop} (xs : List α) :
    (∀ x ∈ laterPairs xs, P x) ↔ xs.Pairwise fun a b => P (a, b) := by
  induction xs with
  | nil => simp [laterPairs]
  | cons x xs ih =>
    simp only [laterPairs, List.mem_append, List.mem_map, List.pairwise_cons, ← ih]
    constructor
    · exact fun h => ⟨fun y hy => h _ (.inl ⟨y, hy, rfl⟩), fun y hy => h y (.inr hy)⟩
    · rintro ⟨h1, h2⟩ y (⟨z, hz, rfl⟩ | hy)
      · exact h1 z hz
      · exact h2 y hy

/-- What `owned` accepts. -/
theorem owned_eq_ok {m : Manifest} {g o : UInt64} {rest : Except Refusal Nat} {n : Nat} :
    m.owned g o rest = .ok n ↔ m.Owned g o ∧ rest = .ok n := by
  simp [Manifest.owned, Manifest.Owned, need_eq_ok, and_assoc]

/-- Counting gives the number of the machine's virtual CPUs, if they are not too many. -/
theorem tally_fold (i : Nat) (vs : List Vcpu) (c n : Nat) (hc : c ≤ mostProcessors) :
    vs.foldlM (tally i) c = .ok n ↔
      n = c + (vs.filter (·.machine.toNat == i)).length ∧ n ≤ mostProcessors := by
  induction vs generalizing c with
  | nil => simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, List.filter_nil,
      List.length_nil]; omega
  | cons v vs ih =>
    rw [List.foldlM_cons, bind_eq_ok]
    by_cases h : v.machine.toNat = i
    · simp only [tally, h, ite_true, need_eq_ok, Except.ok.injEq, List.filter_cons,
        beq_self_eq_true, List.length_cons]
      constructor
      · rintro ⟨a, ⟨h1, rfl⟩, h2⟩
        have := (ih _ (by omega)).mp h2; omega
      · rintro ⟨h1, h2⟩
        exact ⟨c + 1, ⟨by omega, rfl⟩, (ih _ (by omega)).mpr (by omega)⟩
    · have hb : (v.machine.toNat == i) = false := by simpa using h
      simp only [tally, h, ite_false, Except.ok.injEq, List.filter_cons, hb,
        Bool.false_eq_true, exists_eq_left']
      exact ih c hc

/-- What holds at each place of a list that begins with a row. -/
theorem forall_places_cons {Q : Nat → Region → Prop} (a : Region) (l : List Region) (c : Nat) :
    (∀ before r after, a :: l = before ++ r :: after → Q (c + lengthOf before) r) ↔
      Q c a ∧ ∀ before r after, l = before ++ r :: after →
        Q (c + a.length.toNat + lengthOf before) r := by
  constructor
  · refine fun h => ⟨h [] a l rfl, fun b r t e => ?_⟩
    have := h (a :: b) r t (by rw [e]; rfl)
    simpa [lengthOf, Nat.add_assoc] using this
  · rintro ⟨h1, h2⟩ b r t e
    cases b with
    | nil => obtain ⟨rfl, _⟩ := List.cons.inj e; exact h1
    | cons x b =>
      obtain ⟨rfl, e'⟩ := List.cons.inj e
      simpa [lengthOf, Nat.add_assoc] using h2 b r t e'

/-- What a machine's RAM asks of each region of it, `offset` bytes from its start. -/
def Fitting (k : Machine) (pictures : UInt64) (offset : Nat) (r : Region) : Prop :=
  (r.use = 1 → k.Pool pictures offset r.length.toNat) ∧
    (r.use = 0 → k.Private pictures offset r.length.toNat)

/-- Putting RAM together gives its size, if every region is where it may be. -/
theorem piece_fold (k : Machine) (i : Nat) (p : UInt64) (rs : List Region) (c n : Nat)
    (hc : c ≤ mostRam) :
    let own := rs.filter fun r => decide (r.IsRamOf i)
    rs.foldlM (piece k i p) c = .ok n ↔ n = c + lengthOf own ∧ n ≤ mostRam ∧
      ∀ before r after, own = before ++ r :: after → Fitting k p (c + lengthOf before) r := by
  induction rs generalizing c with
  | nil => simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, List.filter_nil,
      lengthOf, List.map_nil, List.sum_nil, List.nil_eq, List.append_eq_nil_iff, reduceCtorEq,
      and_false, false_implies, implies_true, and_true]; omega
  | cons r rs ih =>
    rw [List.foldlM_cons, bind_eq_ok]
    by_cases h : r.IsRamOf i
    · simp only [piece, h, ite_true, need_eq_ok, Except.ok.injEq, List.filter_cons,
        decide_true]
      rw [forall_places_cons (Q := Fitting k p)]
      have sum : ∀ l, lengthOf (r :: l) = r.length.toNat + lengthOf l := fun l => by
        simp [lengthOf]
      rw [sum]
      constructor
      · rintro ⟨a, ⟨h1, h2, h3, rfl⟩, h4⟩
        obtain ⟨g1, g2, g3⟩ := (ih _ h1).mp h4
        exact ⟨by omega, g2, ⟨h2, h3⟩, g3⟩
      · rintro ⟨h1, h2, ⟨h3, h4⟩, h5⟩
        exact ⟨_, ⟨by omega, h3, h4, rfl⟩, (ih _ (by omega)).mpr ⟨by omega, h2, h5⟩⟩
    · simp only [piece, h, ite_false, Except.ok.injEq, List.filter_cons, decide_false,
        Bool.false_eq_true, exists_eq_left']
      exact ih c hc

/-- What a machine is checked for as its guest finds it. -/
theorem guest_eq_ok (m : Manifest) (c : Nat) (x : Machine × Nat) (n : Nat) :
    m.guest c x = .ok n ↔ ((0 < m.processorsOf x.2 ∧ m.processorsOf x.2 ≤ mostProcessors) ∧
      m.RamFits x.2 x.1) ∧ n = 0 := by
  simp only [Manifest.guest, bind_eq_ok, need_eq_ok, Except.ok.injEq,
    tally_fold _ _ _ _ (Nat.zero_le _), piece_fold _ _ _ _ _ _ (Nat.zero_le _), Nat.zero_add]
  unfold Manifest.processorsOf Manifest.RamFits Manifest.ramOf Fitting
  constructor
  · rintro ⟨_, ⟨rfl, h2⟩, _, ⟨h3, _⟩, _, ⟨rfl, h5, h6⟩, h7, h8⟩
    exact ⟨⟨⟨h3, h2⟩, h5, h7, h6⟩, h8.symm⟩
  · rintro ⟨⟨⟨h3, h2⟩, h5, h7, h6⟩, h8⟩
    exact ⟨_, ⟨rfl, h2⟩, _, ⟨h3, rfl⟩, _, ⟨rfl, h5, h6⟩, h7, h8.symm⟩

/-- **The checks are exact**: a manifest passes them if and only if it is well
formed. -/
theorem check_iff (m : Manifest) : (∃ n, m.check = .ok n) ↔ m.WellFormed := by
  have h1 := pass_each (step := m.domain)
    (P := fun d => d.label.toNat < 4 ∧ d.reach.toNat < 2 ^ m.domains.length)
    (by intro c x n; simp only [Manifest.domain, need_eq_ok, Except.ok.injEq]; grind) m.domains 0
  have h2 := pass_each (step := flow)
    (P := fun x => x.1.reaches x.2.2 = true ↔ flowsTo x.1.label x.2.1.label = true)
    (by intro c x n; simp only [flow, need_eq_ok, Except.ok.injEq]; grind)
    m.pairs 0
  rw [forall_pairs] at h2
  have h3 := pass_ordered (step := image) (P := fun i => i.item.toNat < 256)
    (first := fun i => i.item.toNat) (last := fun i => i.item.toNat + 1)
    (by intro c x n; simp only [image, need_eq_ok, Except.ok.injEq]; grind)
    (by intros; exact Nat.le_succ _) m.images 0
  have h4 := pass_cores (step := m.program)
    (P := fun p => p.domain.toNat < m.domains.length ∧ p.image.toNat < m.images.length ∧
      p.run.Placed ∧ p.run.Budgeted) (core := (·.run.core)) (cost := (·.run.share))
    (fun _ h => h.2.2.1.1)
    (by intro c x n; simp [Manifest.program, need_eq_ok, run_eq_ok, and_assoc]) m.programs 0
    kept_zero
  have h5 := pass_ordered (step := m.machine)
    (P := fun k => k.monitor.toNat < m.programs.length ∧
      (k.image.toNat < m.images.length ∧ k.initramfs.toNat ≤ m.images.length ∧
        k.commandLine.toNat ≤ m.images.length) ∧ k.flags.toNat < 2048 ∧
      k.address.toNat < 2 ^ 48 ∧ k.address.toNat % 2 = 0)
    (first := fun k => k.monitor.toNat) (last := fun k => k.monitor.toNat + 1)
    (by intro c x n; simp only [Manifest.machine, need_eq_ok, Except.ok.injEq]; grind)
    (by intros; exact Nat.le_succ _) m.machines 0
  have h6 := pass_cores (step := m.vcpu)
    (P := fun v => v.machine.toNat < m.machines.length ∧ v.run.Placed ∧ v.run.Budgeted)
    (core := (·.run.core)) (cost := (·.run.share)) (fun _ h => h.2.1.1)
    (by intro c x n; simp [Manifest.vcpu, need_eq_ok, run_eq_ok, and_assoc]) m.vcpus
  have zero : ∀ c, usedOn 0 c = 0 := by intro c; simp [usedOn]
  have h7 := pass_ordered (step := m.region)
    (P := fun r => (r.use.toNat < 4 ∧ m.Owned r.guest r.owner ∧ r.Shaped) ∧
      (r.use = 3 → r.guest = 0))
    (first := fun r => r.base.toNat) (last := Region.endOffset)
    (by intro c x n; simp only [Manifest.region, need_eq_ok, owned_eq_ok, Except.ok.injEq]; grind)
    (fun r _ => Nat.le_add_right r.base.toNat r.length.toNat) m.regions 0
  have h8 := pass_ordered (step := m.share)
    (P := fun s => s.program.toNat < m.programs.length ∧ s.write.toNat < 2 ∧
      ∃ r, m.regions[s.region.toNat]? = some r ∧ m.Shareable r ∧
        s.Permitted (m.labelOf (m.keeper r.guest r.owner)) (m.labelOf s.program.toNat))
    (first := Share.key) (last := fun s => s.key + 1)
    (by
      intro c x n
      cases h : m.regions[x.region.toNat]? with
      | none => simp [Manifest.share, need_eq_ok, h]
      | some r =>
        simp only [Manifest.share, need_eq_ok, h, Except.ok.injEq, Option.some.injEq,
          exists_eq_left']
        grind)
    (by intros; exact Nat.le_succ _) m.shares 0
  have h9 := pass_ordered (step := m.interrupt)
    (P := fun i => 32 ≤ i.number.toNat ∧ i.number.toNat < 512 ∧ m.Owned i.guest i.owner)
    (first := fun i => i.number.toNat) (last := fun i => i.number.toNat + 1)
    (by intro c x n; simp only [Manifest.interrupt, need_eq_ok, owned_eq_ok,
      Except.ok.injEq]; grind)
    (by intros; exact Nat.le_succ _) m.interrupts 0
  have h10 := pass_ordered (step := m.channel)
    (P := fun c => c.source.toNat < m.programs.length ∧ c.target.toNat < m.programs.length ∧
      c.signal.toNat < 2 ∧ c.source ≠ c.target ∧
      c.Permitted (m.labelOf c.source.toNat) (m.labelOf c.target.toNat))
    (first := Channel.key) (last := fun c => c.key + 1)
    (by intro c x n; simp only [Manifest.channel, need_eq_ok, Except.ok.injEq]; grind)
    (by intros; exact Nat.le_succ _) m.channels 0
  have h11 := pass_each (step := m.desktop)
    (P := fun d => d.screen.toNat < m.programs.length ∧ d.input.toNat < m.programs.length ∧
      d.screen ≠ d.input)
    (by intro c x n; simp only [Manifest.desktop, need_eq_ok, Except.ok.injEq]; grind)
    m.desktops 0
  have h12 := pass_ordered (step := m.window)
    (P := fun w => w.machine.toNat < m.machines.length ∧ m.desktops ≠ [] ∧ w.Named ∧
      w.color.toNat < 2 ^ 24 ∧ w.hears.toNat < 2 ∧
      w.Permitted (m.labelOf (m.keeper 1 w.machine)) (m.labelOf m.desk.screen.toNat)
        (m.labelOf m.desk.input.toNat))
    (first := fun w => w.machine.toNat) (last := fun w => w.machine.toNat + 1)
    (by intro c x n; simp only [Manifest.window, need_eq_ok, Except.ok.injEq]; grind)
    (by intros; exact Nat.le_succ _) m.windows 0
  have h13 := pass_each (step := m.pictures)
    (P := fun w => ∃ r, m.regions[w.pictures.toNat]? = some r ∧ m.Pictures w r ∧ w.Sized ∧
      w.slotLength * w.slots.toNat ≤ r.length.toNat)
    (by
      intro c x n
      cases h : m.regions[x.pictures.toNat]? with
      | none => simp [Manifest.pictures, h]
      | some r =>
        simp only [Manifest.pictures, need_eq_ok, h, Except.ok.injEq, Option.some.injEq,
          exists_eq_left']
        grind) m.windows 0
  have h14 := pass_each (step := alike) (P := fun x => ¬ Alike x.1 x.2)
    (by intro c x n; simp only [alike, need_eq_ok, Except.ok.injEq]; grind)
    (laterPairs m.windows) 0
  rw [forall_laterPairs] at h14
  have h15 := pass_each (step := apart)
    (P := fun x => x.1.address ≠ 0 → x.1.address ≠ x.2.address)
    (by intro c x n; simp only [apart, need_eq_ok, Except.ok.injEq]; grind)
    (laterPairs m.machines) 0
  rw [forall_laterPairs] at h15
  have h16 := pass_each (guest_eq_ok m) m.machines.zipIdx 0
  simp only [Prod.forall, List.mem_zipIdx_iff_getElem?] at h16
  have h17 := pass_each (step := m.disk)
    (P := fun d => d.server.toNat < m.programs.length ∧ 0 < d.sectors.toNat ∧
      d.sectors.toNat ≤ mostSectors)
    (by intro c x n; simp only [Manifest.disk, need_eq_ok, Except.ok.injEq]; grind) m.disks 0
  have h18 := pass_each (step := m.extent)
    (P := fun e => e.machine.toNat < m.machines.length ∧ e.use.toNat < 2 ∧ e.Roomy ∧
      ∃ d, m.disks[e.disk.toNat]? = some d ∧ e.Within d.sectors.toNat ∧
        e.access.toNat ≤ 1 ∧
        Served (m.labelOf (m.keeper 1 e.machine)) (m.labelOf d.server.toNat))
    (by
      intro c x n
      cases h : m.disks[x.disk.toNat]? with
      | none => simp [Manifest.extent, need_eq_ok, h]
      | some d =>
        simp only [Manifest.extent, need_eq_ok, h, Except.ok.injEq, Option.some.injEq,
          exists_eq_left']
        grind) m.extents 0
  have h19 := pass_each (step := separate)
    (P := fun x => (x.1.machine = x.2.machine → x.1.use = x.2.use → x.1.disk = x.2.disk) ∧ x.1.Apart x.2)
    (by intro c x n; simp only [separate, need_eq_ok, Except.ok.injEq]; grind)
    (laterPairs m.extents) 0
  rw [forall_laterPairs, List.pairwise_and_iff] at h19
  have h20 := pass_each (step := m.stored)
    (P := fun x => (x.1.disk = true ↔ 0 < (m.extentsOf x.2 0).length) ∧
      (x.1.variables = true ↔ 0 < (m.extentsOf x.2 1).length))
    (by intro c x n; simp only [Manifest.stored, need_eq_ok, Except.ok.injEq]; grind)
    m.machines.zipIdx 0
  simp only [Prod.forall, List.mem_zipIdx_iff_getElem?] at h20
  simp only [Nat.zero_le, and_true, Nat.succ_le_iff] at h3 h5 h7 h8 h9 h10 h12
  unfold Manifest.check
  simp only [bind_eq_ok]
  constructor
  · rintro ⟨n, _, c1, _, c2, _, c3, u, c4, _, c5, v, c6, _, c7, _, c8, _, c9, _, c10, _, c11, _, c12, _,
      c13, _, c14, _, c15, _, c16, _, c17, _, c18, _, c19, _, c20, _⟩
    obtain ⟨p1, p2, p3⟩ := h4.1 u c4
    obtain ⟨q1, q2, q3⟩ := (h6 u p2).1 v c6
    have fits : ∀ core : UInt64,
        ((m.programs.filter (·.run.core == core)).map (·.run.share)).sum +
          ((m.vcpus.filter (·.run.core == core)).map (·.run.share)).sum ≤ 1000 := by
      intro c
      by_cases hc : c.toNat < 4
      · have e1 := p3 c hc
        have e2 := q3 c hc
        have e3 := q2.2 _ hc
        rw [zero] at e1; omega
      · rw [sum_other _ (fun p hp => (p1 p hp).2.2.1.1) hc,
          sum_other _ (fun v hv => (q1 v hv).2.1.1) hc]
        decide
    obtain ⟨i1, i2⟩ := h3.mp ⟨_, c3⟩
    obtain ⟨k1, k2⟩ := h5.mp ⟨_, c5⟩
    obtain ⟨r1, r2⟩ := h7.mp ⟨_, c7⟩
    obtain ⟨s1, s2⟩ := h8.mp ⟨_, c8⟩
    obtain ⟨t1, t2⟩ := h9.mp ⟨_, c9⟩
    obtain ⟨e1, e2⟩ := h10.mp ⟨_, c10⟩
    exact ⟨h1.mp ⟨_, c1⟩, h2.mp ⟨_, c2⟩, i1, i2, p1, k1, k2, q1, fits,
      fun r hr => (r1 r hr).1, fun r hr => (r1 r hr).2, r2, s1, s2, t1, t2, e1, e2,
      h11.mp ⟨_, c11⟩, (h12.mp ⟨_, c12⟩).1, (h12.mp ⟨_, c12⟩).2, h13.mp ⟨_, c13⟩,
      h14.mp ⟨_, c14⟩, h15.mp ⟨_, c15⟩, fun i k h => (h16.mp ⟨_, c16⟩ k i h).1,
      fun i k h => (h16.mp ⟨_, c16⟩ k i h).2, h17.mp ⟨_, c17⟩, h18.mp ⟨_, c18⟩,
      (h19.mp ⟨_, c19⟩).1, (h19.mp ⟨_, c19⟩).2, fun i k h => h20.mp ⟨_, c20⟩ k i h⟩
  · intro w
    obtain ⟨_, c1⟩ := h1.mpr w.labels
    obtain ⟨_, c2⟩ := h2.mpr w.flows
    obtain ⟨_, c3⟩ := h3.mpr ⟨w.items, w.itemsOnce⟩
    have ha := w.admitted
    obtain ⟨u, c4⟩ := h4.2 w.programs fun c _ => by have := ha c; rw [zero]; omega
    obtain ⟨_, p2, p3⟩ := h4.1 u c4
    obtain ⟨_, c5⟩ := h5.mpr ⟨w.machines, w.monitorsOnce⟩
    obtain ⟨_, c6⟩ := (h6 u p2).2 w.vcpus fun c hc => by
      have := ha c
      rw [p3 c hc, zero]; omega
    obtain ⟨_, c7⟩ := h7.mpr ⟨fun r hr => ⟨w.regions r hr, w.busMasters r hr⟩, w.disjoint⟩
    obtain ⟨_, c8⟩ := h8.mpr ⟨w.shares, w.sharesOnce⟩
    obtain ⟨_, c9⟩ := h9.mpr ⟨w.interrupts, w.interruptsOnce⟩
    obtain ⟨_, c10⟩ := h10.mpr ⟨w.channels, w.channelsOnce⟩
    obtain ⟨_, c11⟩ := h11.mpr w.desktops
    obtain ⟨_, c12⟩ := h12.mpr ⟨w.windows, w.windowsOnce⟩
    obtain ⟨_, c13⟩ := h13.mpr w.pictures
    obtain ⟨_, c14⟩ := h14.mpr w.windowsApart
    obtain ⟨_, c15⟩ := h15.mpr w.addressesOnce
    obtain ⟨_, c16⟩ := h16.mpr fun k i h => ⟨w.processors i k h, w.ram i k h⟩
    obtain ⟨_, c17⟩ := h17.mpr w.disks
    obtain ⟨_, c18⟩ := h18.mpr w.extents
    obtain ⟨_, c19⟩ := h19.mpr ⟨w.oneDisk, w.extentsApart⟩
    obtain ⟨_, c20⟩ := h20.mpr fun k i h => w.stored i k h
    exact ⟨_, _, c1, _, c2, _, c3, _, c4, _, c5, _, c6, _, c7, _, c8, _, c9, _, c10,
      _, c11, _, c12, _, c13, _, c14, _, c15, _, c16, _, c17, _, c18, _, c19, _, c20, rfl⟩

noncomputable instance (m : Manifest) : Decidable m.WellFormed :=
  match h : m.check with
  | .ok n => .isTrue ((check_iff m).mp ⟨n, h⟩)
  | .error _ => .isFalse fun w => by
      obtain ⟨n, hn⟩ := (check_iff m).mpr w
      rw [h] at hn; cases hn

/-- **Reading is exact**: `read` accepts words exactly when they are laid out as
a manifest is and the manifest is well formed. -/
theorem read_iff (words : List UInt64) (m : Manifest) :
    read words = .ok m ↔ LaidOut words ∧ tables words = m ∧ m.WellFormed := by
  unfold read
  split
  · rename_i hl
    cases h : (tables words).check with
    | ok n =>
      have := (check_iff _).mp ⟨n, h⟩
      simp only [Except.map, Except.ok.injEq, hl, true_and]
      exact ⟨fun e => ⟨e, e ▸ this⟩, fun e => e.1⟩
    | error r =>
      have : ¬ (tables words).WellFormed := fun w => by
        obtain ⟨n, hn⟩ := (check_iff _).mpr w
        rw [h] at hn; cases hn
      simp only [Except.map, reduceCtorEq, hl, true_and, false_iff]
      rintro ⟨rfl, w⟩; exact this w
  · simp_all

/-! ## What a well-formed manifest gives -/

/-- Information flows from a label to itself. -/
theorem flowsTo_refl (a : UInt64) : flowsTo a a = true := by simp [flowsTo]

/-- A flow and the next one make a flow. -/
theorem flowsTo_trans {a b c : UInt64} (h : flowsTo a b = true) (k : flowsTo b c = true) :
    flowsTo a c = true := by
  simp only [flowsTo, beq_iff_eq] at *
  rw [← h, UInt64.and_assoc, k]

/-- In increasing order, rows at different positions are related one way or the
other. -/
theorem pairwise_ne {α : Type} {R : α → α → Prop} {xs : List α} (h : xs.Pairwise R) {i j : Nat}
    {a b : α} (ha : xs[i]? = some a) (hb : xs[j]? = some b) (hne : i ≠ j) : R a b ∨ R b a := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  have := List.pairwise_iff_getElem.mp h
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact .inl (this i j hi hj hlt)
  · exact .inr (this j i hj hi hlt)

/-- **Disjoint regions**: an address is in at most one region, so memory has one
owner. -/
theorem Manifest.WellFormed.region_unique {m : Manifest} (w : m.WellFormed) {i j : Nat}
    {a b : Region} (ha : m.regions[i]? = some a) (hb : m.regions[j]? = some b) {x : Nat}
    (hxa : a.base.toNat ≤ x ∧ x < a.endOffset) (hxb : b.base.toNat ≤ x ∧ x < b.endOffset) :
    i = j := by
  refine Decidable.byContradiction fun hne => ?_
  rcases pairwise_ne w.disjoint ha hb hne with h | h <;> omega

/-- An interrupt has one owner. -/
theorem Manifest.WellFormed.interrupt_unique {m : Manifest} (w : m.WellFormed) {i j : Nat}
    {a b : Interrupt} (ha : m.interrupts[i]? = some a) (hb : m.interrupts[j]? = some b)
    (h : a.number = b.number) : i = j := by
  refine Decidable.byContradiction fun hne => ?_
  rcases pairwise_ne w.interruptsOnce ha hb hne with h' | h' <;> simp [h] at h'

/-- A program monitors at most one machine. -/
theorem Manifest.WellFormed.monitor_unique {m : Manifest} (w : m.WellFormed) {i j : Nat}
    {a b : Machine} (ha : m.machines[i]? = some a) (hb : m.machines[j]? = some b)
    (h : a.monitor = b.monitor) : i = j := by
  refine Decidable.byContradiction fun hne => ?_
  rcases pairwise_ne w.monitorsOnce ha hb hne with h' | h' <;> simp [h] at h'

/-- A machine has at most one window. -/
theorem Manifest.WellFormed.window_unique {m : Manifest} (w : m.WellFormed) {i j : Nat}
    {a b : Window} (ha : m.windows[i]? = some a) (hb : m.windows[j]? = some b)
    (h : a.machine = b.machine) : i = j := by
  refine Decidable.byContradiction fun hne => ?_
  rcases pairwise_ne w.windowsOnce ha hb hne with h' | h' <;> simp [h] at h'

/-- Two numbers that show the same characters are the same, if each is zero from its
first unreadable place on. -/
theorem shown_inj (n x y : Nat) (hx : x < 256 ^ n) (hy : y < 256 ^ n)
    (gx : ∀ k < n, Readable (x / 256 ^ k % 256) ∨ x / 256 ^ k = 0)
    (gy : ∀ k < n, Readable (y / 256 ^ k % 256) ∨ y / 256 ^ k = 0)
    (h : (bytesOf n x).takeWhile (· ≠ 0) = (bytesOf n y).takeWhile (· ≠ 0)) : x = y := by
  induction n generalizing x y with
  | zero => simp at hx hy; omega
  | succ n ih =>
    have start : ∀ z, (∀ k < n + 1, Readable (z / 256 ^ k % 256) ∨ z / 256 ^ k = 0) →
        z % 256 = 0 → z = 0 := by
      intro z hz h0
      rcases hz 0 (by omega) with h1 | h1
      · simp [h0, Readable] at h1
      · simpa using h1
    have tail : ∀ z, (∀ k < n + 1, Readable (z / 256 ^ k % 256) ∨ z / 256 ^ k = 0) →
        ∀ k < n, Readable (z / 256 / 256 ^ k % 256) ∨ z / 256 / 256 ^ k = 0 := by
      intro z hz k hk
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
      exact hz (k + 1) (by omega)
    rw [Nat.pow_succ] at hx hy
    simp only [bytesOf, List.takeWhile_cons, ne_eq, decide_not, Bool.not_eq_true',
      decide_eq_false_iff_not] at h
    by_cases h0 : x % 256 = 0 <;> by_cases h1 : y % 256 = 0 <;> simp [h0, h1] at h
    · rw [start x gx h0, start y gy h1]
    · have := ih (x / 256) (y / 256) (by omega) (by omega) (tail x gx) (tail y gy)
        (by simpa using h.2)
      omega

/-- **What is seen tells the windows apart**: two windows whose frames show the same
characters in the same color are one. -/
theorem Manifest.WellFormed.look_unique {m : Manifest} (w : m.WellFormed) {i j : Nat}
    {a b : Window} (ha : m.windows[i]? = some a) (hb : m.windows[j]? = some b)
    (hn : a.name = b.name) (hc : a.color = b.color) : i = j := by
  have bound : ∀ v : Window, v.nameNumber < 256 ^ 16 := fun v => by
    have h0 := v.name0.toNat_lt
    have h1 := v.name1.toNat_lt
    unfold Window.nameNumber
    simp only [Nat.reducePow] at *; omega
  have e := shown_inj 16 _ _ (bound a) (bound b)
    (w.windows a (List.mem_of_getElem? ha)).2.2.1.2
    (w.windows b (List.mem_of_getElem? hb)).2.2.1.2 hn
  have e0 := a.name0.toNat_lt
  have e1 := b.name0.toNat_lt
  unfold Window.nameNumber at e
  have same : a.name0 = b.name0 ∧ a.name1 = b.name1 := by
    rw [← UInt64.toNat_inj, ← UInt64.toNat_inj]; omega
  refine Decidable.byContradiction fun hne => ?_
  rcases pairwise_ne w.windowsApart ha hb hne with h | h <;>
    exact h (.inl (by simp [same, hc]))

/-- **A window's pictures are its own**: they are in one region of whole slots, which a
program of the machine's domain holds and no other window has. -/
theorem Manifest.WellFormed.pictures_own {m : Manifest} (w : m.WellFormed) {i : Nat}
    {a : Window} (ha : m.windows[i]? = some a) :
    (∃ r, m.regions[a.pictures.toNat]? = some r ∧
      m.domainOf (m.keeper r.guest r.owner) = m.domainOf (m.keeper 1 a.machine) ∧
      a.slotLength * a.slots.toNat ≤ r.length.toNat) ∧
    ∀ (j : Nat) (b : Window), m.windows[j]? = some b → a.pictures = b.pictures → i = j := by
  refine ⟨?_, fun j b hb h => Decidable.byContradiction fun hne => ?_⟩
  · obtain ⟨r, h1, ⟨_, h2, h3⟩, _, h4⟩ := w.pictures a (List.mem_of_getElem? ha)
    exact ⟨r, h1, by simpa [Manifest.keeper, h2] using h3, h4⟩
  · rcases pairwise_ne w.windowsApart ha hb hne with h' | h'
    · exact h' (.inr h)
    · exact h' (.inr h.symm)

/-- **A machine's RAM has no hole**: each byte of it is in one region, and those before that
one say where it is. -/
theorem ram_covered (regions : List Region) {x : Nat} (hx : x < lengthOf regions) :
    ∃ before r after, regions = before ++ r :: after ∧ lengthOf before ≤ x ∧
      x < lengthOf before + r.length.toNat := by
  induction regions generalizing x with
  | nil => simp [lengthOf] at hx
  | cons a l ih =>
    have sum : ∀ l, lengthOf (a :: l) = a.length.toNat + lengthOf l := fun l => by
      simp [lengthOf]
    rw [sum] at hx
    by_cases h : x < a.length.toNat
    · exact ⟨[], a, l, rfl, Nat.zero_le _, by simpa [lengthOf] using h⟩
    · obtain ⟨b, r, t, rfl, h1, h2⟩ := ih (x := x - a.length.toNat) (by omega)
      exact ⟨a :: b, r, t, rfl, by rw [sum]; omega, by rw [sum]; omega⟩

/-- **Only pools may be shared**: a byte of a machine's RAM that is in a region marked
shareable is in a pool that the machine is to have. -/
theorem Manifest.WellFormed.shared_is_pool {m : Manifest} (w : m.WellFormed) {i : Nat}
    {k : Machine} (hk : m.machines[i]? = some k) {before after : List Region} {r : Region}
    (h : m.ramOf i = before ++ r :: after) (hr : r.use = 1) :
    k.Pool (m.picturesOf i) (lengthOf before) r.length.toNat :=
  ((w.ram i k hk).2.2 before r after h).1 hr

/-- A region of a machine's RAM is one of the two kinds of memory. -/
private theorem ram_use {m : Manifest} {i : Nat} {r : Region} (h : r ∈ m.ramOf i) :
    r.use = 0 ∨ r.use = 1 := by
  have own : r.IsRamOf i := by simpa [Manifest.ramOf] using (List.mem_filter.mp h).2
  have := own.2.2
  rw [← UInt64.toNat_inj, ← UInt64.toNat_inj]
  show _ = 0 ∨ _ = 1; omega

/-- What the RAM of a machine asks of the region that a place of it is in. -/
private theorem region_at {m : Manifest} (w : m.WellFormed) {i : Nat} {k : Machine}
    (hk : m.machines[i]? = some k) {x : Nat} (hx : x < lengthOf (m.ramOf i)) :
    ∃ b r t, m.ramOf i = b ++ r :: t ∧ lengthOf b ≤ x ∧ x < lengthOf b + r.length.toNat ∧
      ((r.use = 1 ∧ k.Pool (m.picturesOf i) (lengthOf b) r.length.toNat) ∨
        (r.use = 0 ∧ k.Private (m.picturesOf i) (lengthOf b) r.length.toNat)) := by
  obtain ⟨b, r, t, e, h4, h5⟩ := ram_covered (m.ramOf i) hx
  obtain ⟨h6, h7⟩ := (w.ram i k hk).2.2 b r t e
  refine ⟨b, r, t, e, h4, h5, ?_⟩
  rcases ram_use (e ▸ List.mem_append_right _ (.head _) : r ∈ m.ramOf i) with hu | hu
  · exact .inr ⟨hu, h7 hu⟩
  · exact .inl ⟨hu, h6 hu⟩

/-- **The variables have a pool of their own**: where it is to begin, a region begins that may be
shared and is as large as it. -/
theorem Manifest.WellFormed.variables_there {m : Manifest} (w : m.WellFormed) {i : Nat}
    {k : Machine} (hk : m.machines[i]? = some k) (hv : k.variables = true) :
    ∃ before r after, m.ramOf i = before ++ r :: after ∧
      lengthOf before = (if k.common then 0 else Board.variablesPlace) ∧ r.use = 1 ∧
      r.length.toNat = Board.variablesPoolSize := by
  obtain ⟨_, ⟨h1, h2, h3⟩, _⟩ := w.ram i k hk
  have there : (if k.common then 0 else Board.variablesPlace) < lengthOf (m.ramOf i) := by
    split
    · exact h1
    · have := h3 (by simp_all) (.inr (.inr hv))
      unfold Board.windowPlace at this; omega
  obtain ⟨b, r, t, e, h4, h5, ⟨hu, hp⟩ | ⟨hu, hp⟩⟩ := region_at w hk there
  · refine ⟨b, r, t, e, ?_⟩
    unfold Machine.Pool Machine.VariablesPool at hp
    rcases hp with ⟨g1, _, g2⟩ | hp
    · exact ⟨g1, hu, g2⟩
    · exfalso
      cases hc : k.common <;> rw [hc] at hp h4 h5
      · simp only [Bool.false_eq_true, ite_false, Machine.OwnPool, Board.variablesPlace,
          Board.windowPlace, Board.variablesPoolSize, Board.socketPlace, Board.socketPoolSize,
          Board.entropyPlace, Board.terminalPlace, Board.poolSize, Board.networkPoolSize,
          Board.terminalPoolSize, Board.entropyPoolSize] at hp h4 h5
        omega
      · simp only [ite_true, Machine.CommonPool, Machine.commonPlace, hv,
          Board.variablesPoolSize] at hp h4
        omega
  · exfalso
    unfold Machine.Private at hp
    cases hc : k.common <;> rw [hc] at hp h4 h5
    · simp only [Bool.false_eq_true, ite_false] at hp h4 h5
      have := hp.2.2.2.2.2.1 hv
      unfold Without at this; omega
    · simp only [ite_true] at hp h4
      omega

/-- **A common pool is the start of RAM**, but for the pool of the firmware's variables: a region
begins where it is to be, what is before that is the variables' pool, and no region after it may be
shared.  Such a machine has no window. -/
theorem Manifest.WellFormed.common_there {m : Manifest} (w : m.WellFormed) {i : Nat}
    {k : Machine} (hk : m.machines[i]? = some k) (hc : k.common = true) :
    ∃ before r after, m.ramOf i = before ++ r :: after ∧ lengthOf before = k.commonPlace ∧
      r.use = 1 ∧ k.served = true ∧ m.picturesOf i = 0 ∧ r.length.toNat ≤ Board.mostCommon ∧
      (∀ x ∈ before, k.VariablesPool 0 x.length.toNat) ∧ ∀ x ∈ after, x.use = 0 := by
  obtain ⟨_, ⟨_, h2, _⟩, h3⟩ := w.ram i k hk
  have pos : ∀ r ∈ m.ramOf i, 0 < r.length.toNat := fun r hr =>
    (w.regions r (List.mem_filter.mp hr).1).2.2.2.2.1
  obtain ⟨b, r, t, e, h4, h5, ⟨hu, hp⟩ | ⟨hu, hp⟩⟩ := region_at w hk (h2 hc)
  · unfold Machine.Pool at hp
    rw [ite_eq_left hc] at hp
    have hp : k.CommonPool (m.picturesOf i) (lengthOf b) r.length.toNat := by
      refine hp.resolve_left fun hp => ?_
      unfold Machine.VariablesPool at hp
      unfold Machine.commonPlace at h5
      rw [hp.2.1, ite_eq_left rfl] at h5
      rw [hc, ite_eq_left rfl] at hp
      omega
    refine ⟨b, r, t, e, hp.1, hu, hp.2.1, hp.2.2.1, hp.2.2.2, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨b1, b2, rfl⟩ := List.append_of_mem hx
      have mem : x ∈ m.ramOf i := e ▸ List.mem_append_left _ hx
      have hx0 := pos x mem
      have small : lengthOf b1 < k.commonPlace := by
        rw [← hp.1]; simp only [lengthOf, List.map_append, List.map_cons, List.sum_append,
          List.sum_cons]; omega
      obtain ⟨g1, g2⟩ := h3 b1 x (b2 ++ r :: t) (by rw [e]; simp)
      rcases ram_use mem with hu | hu
      · have := g2 hu
        unfold Machine.Private at this
        rw [ite_eq_left hc] at this
        omega
      · have := g1 hu
        unfold Machine.Pool at this
        rw [ite_eq_left hc] at this
        rcases this with this | this
        · have h0 := this.1
          rw [hc, ite_eq_left rfl] at h0
          rwa [h0] at this
        · have := this.1; omega
    · obtain ⟨b1, b2, rfl⟩ := List.append_of_mem hx
      have mem : x ∈ m.ramOf i := e ▸ List.mem_append_right _ (.tail _ hx)
      refine (ram_use mem).resolve_right fun hu => ?_
      have hr := pos r (e ▸ List.mem_append_right _ (.head _))
      have big : k.commonPlace < lengthOf (b ++ r :: b1) := by
        rw [← hp.1]; simp only [lengthOf, List.map_append, List.map_cons, List.sum_append,
          List.sum_cons]; omega
      have := (h3 (b ++ r :: b1) x b2 (by rw [e]; simp)).1 hu
      unfold Machine.Pool at this
      rw [ite_eq_left hc] at this
      rcases this with this | this
      · have := this.1
        rw [hc, ite_eq_left rfl] at this
        omega
      · have := this.1; omega
  · unfold Machine.Private at hp
    rw [ite_eq_left hc] at hp
    omega

/-- **Every device has its pool**, if they have none in common: where the pool of a device that a
machine has is to begin, a region begins that may be shared and is that pool. -/
theorem Manifest.WellFormed.pool_there {m : Manifest} (w : m.WellFormed) {i : Nat}
    {k : Machine} (hk : m.machines[i]? = some k) (hc : k.common = false) {x : Nat}
    (hx : (x = 0 ∧ k.disk = true) ∨ (x = Board.poolSize ∧ k.network = true) ∨
      (x = Board.terminalPlace ∧ k.terminal = true) ∨ (x = Board.entropyPlace ∧ k.entropy = true) ∨
      (x = Board.socketPlace ∧ k.sockets = true) ∨
      (x = Board.windowPlace ∧ m.picturesOf i ≠ 0)) :
    ∃ before r after, m.ramOf i = before ++ r :: after ∧ lengthOf before = x ∧ r.use = 1 ∧
      k.OwnPool (m.picturesOf i) x r.length.toNat := by
  have big := (w.ram i k hk).2.1.2.2 hc (by unfold Machine.served; grind)
  have places : x = 0 ∨ x = 0x800000 ∨ x = 0xa00000 ∨ x = 0xc00000 ∨ x = 0xe00000 ∨
      x = 0x1200000 := by
    simp only [Board.windowPlace, Board.variablesPlace, Board.variablesPoolSize,
      Board.socketPlace, Board.socketPoolSize, Board.entropyPlace, Board.terminalPlace,
      Board.poolSize, Board.networkPoolSize, Board.terminalPoolSize, Board.entropyPoolSize] at hx
    omega
  have window : Board.windowPlace = 0x1200000 := rfl
  have kept : Board.variablesPlace = 0x1000000 ∧ Board.variablesPoolSize = 0x200000 := ⟨rfl, rfl⟩
  obtain ⟨b, r, t, e, h4, h5, ⟨hu, hp⟩ | ⟨hu, hp⟩⟩ := region_at w hk (x := x) (by omega)
  · unfold Machine.Pool Machine.VariablesPool at hp
    rw [hc, ite_eq_right (by decide), ite_eq_right (by decide)] at hp
    have hp := hp.resolve_left (by omega)
    have : lengthOf b = x := by
      unfold Machine.OwnPool at hp
      simp only [Board.windowPlace, Board.variablesPlace, Board.variablesPoolSize,
        Board.socketPlace, Board.socketPoolSize, Board.entropyPlace, Board.terminalPlace,
        Board.poolSize, Board.networkPoolSize, Board.terminalPoolSize,
        Board.entropyPoolSize] at hp
      omega
    exact ⟨b, r, t, e, this, hu, this ▸ hp⟩
  · unfold Machine.Private at hp
    rw [hc, ite_eq_right (by decide)] at hp
    obtain ⟨g1, g2, g3, g4, g5, _, g6⟩ := hp
    exfalso
    have not : ¬ Without x (lengthOf b) r.length.toNat := by unfold Without; omega
    rcases hx with ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨rfl, hd⟩ | ⟨rfl, hd⟩
    · have := g1 hd; omega
    · exact not (g2 hd)
    · exact not (g3 hd)
    · exact not (g4 hd)
    · exact not (g5 hd)
    · exact not (g6 hd)

/-- How a program comes to hold a region: it keeps it, or it has a share. -/
theorem region_mem_policyOf {m : Manifest} {p i : Nat} {write : Bool}
    (h : .region i write ∈ policyOf m p) :
    (∃ r, m.regions[i]? = some r ∧ m.keeper r.guest r.owner = p) ∨
      ∃ s ∈ m.shares, s.region.toNat = i ∧ s.program.toNat = p ∧ (s.write == 1) = write := by
  simp only [policyOf, List.mem_append, List.mem_filterMap, Prod.exists,
    List.mem_zipIdx_iff_getElem?] at h
  grind

/-- **Memory follows the flows**: if one program may write a region another
holds, information may flow from the first to the second. -/
theorem Manifest.WellFormed.region_flow {m : Manifest} (w : m.WellFormed) {p q i : Nat}
    {write : Bool} (hp : .region i write ∈ policyOf m p) (hq : .region i true ∈ policyOf m q) :
    flowsTo (m.labelOf q) (m.labelOf p) = true := by
  have reads : ∀ {p write}, .region i write ∈ policyOf m p → ∀ r, m.regions[i]? = some r →
      flowsTo (m.labelOf (m.keeper r.guest r.owner)) (m.labelOf p) = true := by
    intro p write h r hr
    rcases region_mem_policyOf h with ⟨r', hr', rfl⟩ | ⟨s, hs, rfl, rfl, _⟩
    · cases hr.symm.trans hr'; exact flowsTo_refl _
    · obtain ⟨_, _, r', hr', _, hf, _⟩ := w.shares s hs
      cases hr.symm.trans hr'; exact hf
  rcases region_mem_policyOf hq with ⟨r, hr, rfl⟩ | ⟨s, hs, rfl, rfl, hw⟩
  · exact reads hp r hr
  · obtain ⟨_, _, r, hr, _, _, hf⟩ := w.shares s hs
    exact flowsTo_trans (hf (by simpa using hw)) (reads hp r hr)

/-- **Channels follow the flows**: a signal goes only where information may, and
the two ends of a call have one label. -/
theorem Manifest.WellFormed.channel_flow {m : Manifest} (w : m.WellFormed) {p q : Nat} :
    (.signal q ∈ policyOf m p → flowsTo (m.labelOf p) (m.labelOf q) = true) ∧
      (.call q ∈ policyOf m p → m.labelOf p = m.labelOf q) := by
  have key : ∀ c ∈ m.channels, c.Permitted (m.labelOf c.source.toNat) (m.labelOf c.target.toNat) :=
    fun c hc => (w.channels c hc).2.2.2.2
  simp only [policyOf, List.mem_append, List.mem_filterMap]
  unfold Channel.Permitted at key
  grind

/-- **Two domains that declare no flow have none**: a program of the first can
write nothing a program of the second holds, and cannot signal, call or answer
it. -/
theorem Manifest.WellFormed.undeclared {m : Manifest} (w : m.WellFormed) {p q : Nat}
    {a b : Program} (ha : m.programs[p]? = some a) (hb : m.programs[q]? = some b) {d : Domain}
    (hd : m.domains[a.domain.toNat]? = some d) (h : d.reaches b.domain.toNat = false) :
    (∀ i write, .region i true ∈ policyOf m p → .region i write ∉ policyOf m q) ∧
      .signal q ∉ policyOf m p ∧ .call q ∉ policyOf m p ∧ .call p ∉ policyOf m q := by
  have hq := (w.programs b (List.mem_of_getElem? hb)).1
  have hf := w.flows d (List.mem_of_getElem? hd) _ _ (List.getElem?_eq_getElem hq)
  have hn : flowsTo (m.labelOf p) (m.labelOf q) = false := by
    simp only [Manifest.labelOf, ha, hb, hd, List.getElem?_eq_getElem hq]
    simp_all
  refine ⟨fun i write h1 h2 => ?_, fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · simp [w.region_flow h2 h1] at hn
  · simp [w.channel_flow.1 h1] at hn
  · simp [w.channel_flow.2 h1, flowsTo_refl] at hn
  · simp [w.channel_flow.2 h1, flowsTo_refl] at hn

end Odo.Spec.Manifest

namespace Odo.Refinement.Manifest

open Odo.Spec.Manifest

/-! ## The loops -/

/-- **The validator accepts exactly the well-formed manifests.** -/
theorem validate_iff_wellFormed (words : List UInt64) (hw : words.length < 2 ^ 64) :
    (validate words).toNat < 2 ^ 63 ↔ LaidOut words ∧ (tables words).WellFormed := by
  have h := validate_eq_spec words hw
  split at h
  · rename_i hl
    rw [← check_iff]
    cases hc : (tables words).check with
    | ok n => rw [hc] at h; obtain ⟨h1, h2⟩ := h; simp [hl, h1, h2]
    | error r =>
      rw [hc] at h
      have h' : (validate words).toNat = 2 ^ 63 + r.code := h
      simp [h']
  · rename_i hl
    have h' : (validate words).toNat = 2 ^ 63 + Refusal.layout.code := h
    simp [h', hl]

end Odo.Refinement.Manifest
