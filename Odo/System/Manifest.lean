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
import SeLe4n.Kernel.SchedContext.Operations
import SeLe4n.Kernel.Concurrency.Types

/-!
# The manifest's limits are the kernel's

`Odo.Spec.Manifest` does not import seLe4n, so it states the kernel's rules
itself: when information may flow, which budgets there may be, and which cores and
priorities.  These theorems say that they are seLe4n's own.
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

/-- The kernel takes every budget and period a manifest may ask for.  It checks
each scheduling context alone, so that they fit in the machine together is the
manifest's own rule. -/
theorem budgeted_admitted {r : Run} (h : r.Budgeted) :
    SeLe4n.Kernel.SchedContextOps.validateSchedContextParams r.budget r.period = .ok () := by
  obtain ⟨h1, h2, h3⟩ := h
  have most : SeLe4n.Kernel.configureMaxPeriod.toNat = 2 ^ 61 - 1 := rfl
  have zero : (0 : UInt64).toNat = 0 := rfl
  unfold SeLe4n.Kernel.SchedContextOps.validateSchedContextParams
  rw [ite_eq_right, ite_eq_right, ite_eq_right] <;>
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, gt_iff_lt,
      UInt64.lt_iff_toNat_lt] <;> omega

/-- The kernel has the cores and priorities a manifest may name. -/
theorem placed_iff_kernel (r : Run) :
    r.Placed ↔ r.core.toNat < SeLe4n.Kernel.Concurrency.numCores ∧
      r.priority.toNat < SeLe4n.numPriorities := Iff.rfl

end Odo.System
