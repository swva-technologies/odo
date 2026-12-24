-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.Manifest
import SeLe4n.Kernel.InformationFlow.Policy
import SeLe4n.Kernel.SchedContext.Budget
import SeLe4n.Kernel.Scheduler.RunQueue
import SeLe4n.Kernel.Concurrency.Types

/-!
# The manifest's limits are the kernel's

`Odo.Spec.Manifest` does not import seLe4n, so it states the kernel's rules
itself: when information may flow, what a budget costs, and which cores and
priorities there are.  These theorems say that they are seLe4n's own.
-/

namespace Odo.System

open Odo.Spec.Manifest

/-- The kernel's label for a domain's: bit 0 is confidentiality, bit 1 is
integrity. -/
def securityLabel (label : UInt64) : SeLe4n.Kernel.SecurityLabel where
  confidentiality := if label &&& 1 = 1 then .high else .low
  integrity := if label &&& 2 = 2 then .trusted else .untrusted

/-- A manifest's flows are the kernel's. -/
theorem flowsTo_eq_kernel (a b : UInt64) (ha : a.toNat < 4) (hb : b.toNat < 4) :
    flowsTo a b = SeLe4n.Kernel.securityFlowsTo (securityLabel a) (securityLabel b) := by
  have h : ∀ a b : Fin 4, flowsTo (.ofNat a) (.ofNat b) =
      SeLe4n.Kernel.securityFlowsTo (securityLabel (.ofNat a)) (securityLabel (.ofNat b)) := by
    decide
  simpa using h ⟨a.toNat, ha⟩ ⟨b.toNat, hb⟩

/-- **At most two domains can be apart.**  Of any three of the kernel's labels,
two have a flow between them (the plan's X10). -/
theorem no_three_apart (a b c : SeLe4n.Kernel.SecurityLabel) :
    ¬ ((¬ SeLe4n.Kernel.securityFlowsTo a b ∧ ¬ SeLe4n.Kernel.securityFlowsTo b a) ∧
      (¬ SeLe4n.Kernel.securityFlowsTo b c ∧ ¬ SeLe4n.Kernel.securityFlowsTo c b) ∧
      (¬ SeLe4n.Kernel.securityFlowsTo a c ∧ ¬ SeLe4n.Kernel.securityFlowsTo c a)) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> decide

/-- What a manifest counts for a scheduling context is what the kernel counts
when it admits one with that budget and period. -/
theorem share_eq_kernel (r : Run) (sc : SeLe4n.Kernel.SchedContext)
    (hb : sc.budget.val = r.budget.toNat) (hp : sc.period.val = r.period.toNat) :
    sc.utilizationPerMille = r.share := by
  simp only [SeLe4n.Kernel.SchedContext.utilizationPerMille, SeLe4n.Kernel.SchedContext.bandwidth,
    SeLe4n.Kernel.Bandwidth.utilization, Run.share, hb, hp]
  by_cases h : r.period.toNat = 0
  · simp [h]
  · rw [if_pos (by omega), if_neg h]

/-- The kernel has the cores and priorities a manifest may name. -/
theorem placed_iff_kernel (r : Run) :
    r.Placed ↔ r.core.toNat < SeLe4n.Kernel.Concurrency.numCores ∧
      r.priority.toNat < SeLe4n.Kernel.RunQueue.numPriorities := Iff.rfl

end Odo.System
