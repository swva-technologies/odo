-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.Decode
import Odo.Spec.Lanes

/-!
# Trapped system registers: specification

What the monitor answers when a guest's access to a system register, or a
system instruction, exits (`Odo.Spec.Exit`, kind `systemRegister`).  Which ones
do is the kernel's fixed trap configuration (seLe4n's
`HYPERVISOR_SUPPORT_PLAN.md`, VZ4.4).

`rules` lists every encoding that has an answer; anything else is undefined,
and the guest takes the exception the processor would have raised.  That
covers the performance monitors, the activity monitors, statistical profiling,
trace, the ordering regions and implementation-defined registers, all of which
the identification registers hide.

`fields` lists what an identification register shows.  A field that is not
listed reads zero, so a feature nobody decided about is hidden, not shown.

Choices:

* AArch32 is hidden from a guest's programs, so the AArch32 identification
  registers read zero.  The hardware cannot stop a program using it.
* The debug registers read zero and ignore writes.  The architecture has no
  way to say there are none, so the smallest number is shown.  A guest's `BRK`
  needs none of them (decision D22).
* Cache maintenance by set and way is ignored.  It cannot be made to mean
  anything on a shared cache, and arm64 Linux does not rely on it.
-/

namespace Odo.Spec.SystemRegister

open Odo.Spec.Decode (field flag)
open Odo.Spec.Lanes

/-- The five numbers that name a system register or instruction. -/
structure Encoding where
  /-- `op0`, 0 to 3. -/
  op0 : Nat
  /-- `op1`, 0 to 7. -/
  op1 : Nat
  /-- `CRn`, 0 to 15. -/
  crn : Nat
  /-- `CRm`, 0 to 15. -/
  crm : Nat
  /-- `op2`, 0 to 7. -/
  op2 : Nat
  deriving DecidableEq, Repr

/-- A trapped access. -/
structure Access where
  /-- What it names. -/
  encoding : Encoding
  /-- The general-purpose register transferred; 31 is the zero register. -/
  register : Nat
  /-- Whether it reads the system register. -/
  read : Bool
  deriving DecidableEq, Repr

/-- The access a syndrome of class `0x18` describes. -/
def Access.ofSyndrome (esr : UInt64) : Access where
  encoding :=
    { op0 := field esr 20 2
      op1 := field esr 14 3
      crn := field esr 10 4
      crm := field esr 1 4
      op2 := field esr 17 3 }
  register := field esr 5 5
  read := flag esr 0

/-- A register of the physical timer. -/
inductive TimerRegister where
  /-- `CNTPCT_EL0`, the count. -/
  | count
  /-- `CNTP_TVAL_EL0`. -/
  | remaining
  /-- `CNTP_CTL_EL0`. -/
  | control
  /-- `CNTP_CVAL_EL0`. -/
  | compare
  deriving DecidableEq, Repr

/-- How an encoding is answered. -/
inductive Class where
  /-- An identification register: the hardware's value through `view`. -/
  | identification
  /-- Reads zero, ignores writes. -/
  | zero
  /-- The emulated physical timer (`Odo.Spec.Timer`). -/
  | timer (register : TimerRegister)
  /-- Undefined to the guest. -/
  | undefined
  deriving DecidableEq, Repr

/-- The directions a rule allows; the other is undefined. -/
inductive Direction where
  /-- Reads only. -/
  | read
  /-- Writes only. -/
  | write
  /-- Both. -/
  | both
  deriving DecidableEq, Repr

/-- Whether a direction is allowed. -/
def Direction.allows : Direction → (read : Bool) → Bool
  | .read, r => r
  | .write, r => !r
  | .both, _ => true

/-- A box of encodings, each number between two bounds, and their answer. -/
structure Rule where
  /-- The least of each number. -/
  low : Encoding
  /-- The greatest of each number. -/
  high : Encoding
  /-- The directions that have an answer. -/
  direction : Direction
  /-- The answer. -/
  answer : Class
  deriving DecidableEq, Repr

/-- Whether a rule covers an encoding. -/
def Rule.covers (r : Rule) (e : Encoding) : Bool :=
  decide (r.low.op0 ≤ e.op0 ∧ e.op0 ≤ r.high.op0 ∧ r.low.op1 ≤ e.op1 ∧ e.op1 ≤ r.high.op1 ∧
    r.low.crn ≤ e.crn ∧ e.crn ≤ r.high.crn ∧ r.low.crm ≤ e.crm ∧ e.crm ≤ r.high.crm ∧
    r.low.op2 ≤ e.op2 ∧ e.op2 ≤ r.high.op2)

/-- A rule for one encoding. -/
def one (op0 op1 crn crm op2 : Nat) (direction : Direction) (answer : Class) : Rule :=
  ⟨⟨op0, op1, crn, crm, op2⟩, ⟨op0, op1, crn, crm, op2⟩, direction, answer⟩

/-- Every encoding with an answer. -/
def rules : List Rule := [
  -- The identification registers `HCR_EL2.TID3` traps.
  ⟨⟨3, 0, 0, 1, 0⟩, ⟨3, 0, 0, 7, 7⟩, .read, .identification⟩,
  -- `ACTLR_EL1`.
  one 3 0 1 0 1 .both .zero,
  -- `DC ISW`, `DC CSW`, `DC CISW`.
  one 1 0 7 6 2 .write .zero,
  one 1 0 7 10 2 .write .zero,
  one 1 0 7 14 2 .write .zero,
  -- `DBGBVR`, `DBGBCR`, `DBGWVR`, `DBGWCR`, all sixteen of each.
  ⟨⟨2, 0, 0, 0, 4⟩, ⟨2, 0, 0, 15, 7⟩, .both, .zero⟩,
  -- `MDCCINT_EL1`, `MDSCR_EL1`.
  one 2 0 0 2 0 .both .zero,
  one 2 0 0 2 2 .both .zero,
  -- `OSDTRRX_EL1`, `OSDTRTX_EL1`, `OSECCR_EL1`.
  one 2 0 0 0 2 .both .zero,
  one 2 0 0 3 2 .both .zero,
  one 2 0 0 6 2 .both .zero,
  -- `MDRAR_EL1`, `OSLAR_EL1`, `OSLSR_EL1`, `OSDLR_EL1`, `DBGPRCR_EL1`.
  one 2 0 1 0 0 .read .zero,
  one 2 0 1 0 4 .write .zero,
  one 2 0 1 1 4 .read .zero,
  one 2 0 1 3 4 .both .zero,
  one 2 0 1 4 4 .both .zero,
  -- `DBGCLAIMSET_EL1`, `DBGCLAIMCLR_EL1`, `DBGAUTHSTATUS_EL1`.
  one 2 0 7 8 6 .both .zero,
  one 2 0 7 9 6 .both .zero,
  one 2 0 7 14 6 .read .zero,
  -- `MDCCSR_EL0`, `DBGDTR_EL0`, `DBGDTRRX_EL0` with `DBGDTRTX_EL0`.
  one 2 3 0 1 0 .read .zero,
  one 2 3 0 4 0 .both .zero,
  one 2 3 0 5 0 .both .zero,
  -- The physical counter and timer.
  one 3 3 14 0 1 .read (.timer .count),
  one 3 3 14 2 0 .both (.timer .remaining),
  one 3 3 14 2 1 .both (.timer .control),
  one 3 3 14 2 2 .both (.timer .compare)]

/-- The class of an access. -/
def classify (e : Encoding) (read : Bool) : Class :=
  match rules.find? (·.covers e) with
  | some r => if r.direction.allows read then r.answer else .undefined
  | none => .undefined

/-- What an identification register shows in one four-bit field. -/
inductive Shown where
  /-- The hardware's value. -/
  | hardware
  /-- This value, whatever the hardware's. -/
  | fixed (value : Nat)
  deriving DecidableEq, Repr

/-- An identification register: its `CRm` and `op2`. -/
abbrev IdRegister := Nat × Nat

/-- `ID_AA64PFR0_EL1`. -/
def pfr0 : IdRegister := (4, 0)
/-- `ID_AA64PFR1_EL1`. -/
def pfr1 : IdRegister := (4, 1)
/-- `ID_AA64DFR0_EL1`. -/
def dfr0 : IdRegister := (5, 0)
/-- `ID_AA64ISAR0_EL1`. -/
def isar0 : IdRegister := (6, 0)
/-- `ID_AA64ISAR1_EL1`. -/
def isar1 : IdRegister := (6, 1)
/-- `ID_AA64MMFR0_EL1`. -/
def mmfr0 : IdRegister := (7, 0)
/-- `ID_AA64MMFR1_EL1`. -/
def mmfr1 : IdRegister := (7, 1)
/-- `ID_AA64MMFR2_EL1`. -/
def mmfr2 : IdRegister := (7, 2)

/-- Every field that does not read zero, by its register and its position
counted in fields from the lowest. -/
def fields : List (IdRegister × Nat × Shown) := [
  -- AArch64 alone, at EL0 and EL1.
  (pfr0, 0, .fixed 1), (pfr0, 1, .fixed 1),
  -- Floating point, SIMD, data-independent timing, and the two fields that say
  -- which speculation attacks the processor resists.
  (pfr0, 4, .hardware), (pfr0, 5, .hardware), (pfr0, 12, .hardware),
  (pfr0, 14, .hardware), (pfr0, 15, .hardware),
  -- Speculative store bypass control.
  (pfr1, 1, .hardware),
  -- The Armv8.0 debug architecture, with the fewest breakpoints, watchpoints
  -- and context comparators it can state.
  (dfr0, 0, .fixed 6), (dfr0, 3, .fixed 1), (dfr0, 5, .fixed 1),
  -- `AES`, `SHA1`, `SHA2`, `CRC32`, `Atomic`, `RDM`, `DP`.
  (isar0, 1, .hardware), (isar0, 2, .hardware), (isar0, 3, .hardware), (isar0, 4, .hardware),
  (isar0, 5, .hardware), (isar0, 7, .hardware), (isar0, 11, .hardware),
  -- `DPB`, `LRCPC`.
  (isar1, 0, .hardware), (isar1, 5, .hardware),
  -- `PARange`, `ASIDBits`, `BigEnd`, `BigEndEL0`, `TGran16`, `TGran64`, `TGran4`.
  (mmfr0, 0, .hardware), (mmfr0, 1, .hardware), (mmfr0, 2, .hardware), (mmfr0, 4, .hardware),
  (mmfr0, 5, .hardware), (mmfr0, 6, .hardware), (mmfr0, 7, .hardware),
  -- `HAFDBS`, `HPDS`, `PAN`.
  (mmfr1, 0, .hardware), (mmfr1, 3, .hardware), (mmfr1, 5, .hardware),
  -- `CnP`, `UAO`, `VARange`.
  (mmfr2, 0, .hardware), (mmfr2, 1, .hardware), (mmfr2, 4, .hardware)]

/-- What a field shows; zero if it is not listed. -/
def shown (r : IdRegister) (i : Nat) : Shown :=
  match fields.find? fun f => f.1 == r && f.2.1 == i with
  | some f => f.2.2
  | none => .fixed 0

/-- The value the guest reads, given the hardware's. -/
def view (r : IdRegister) (hardware : Nat) : Nat :=
  pack 4 16 fun i =>
    match shown r i with
    | .hardware => lane 4 hardware i
    | .fixed v => v

/-- The features the Cortex-A76 has, or a later core may have, that a guest must
not find: a name, and the field that would show it. -/
def hidden : List (String × IdRegister × Nat) := [
  ("EL2", pfr0, 2), ("EL3", pfr0, 3), ("GIC system registers", pfr0, 6), ("RAS", pfr0, 7),
  ("SVE", pfr0, 8), ("secure EL2", pfr0, 9), ("MPAM", pfr0, 10), ("activity monitors", pfr0, 11),
  ("realms", pfr0, 13), ("branch targets", pfr1, 0), ("memory tagging", pfr1, 2),
  ("SME", pfr1, 6), ("trace", dfr0, 1), ("performance monitors", dfr0, 2),
  ("statistical profiling", dfr0, 8), ("trace filter", dfr0, 10), ("trace buffer", dfr0, 11),
  ("branch records", dfr0, 13), ("random numbers", isar0, 15),
  ("address authentication, QARMA", isar1, 1), ("address authentication", isar1, 2),
  ("generic authentication, QARMA", isar1, 6), ("generic authentication", isar1, 7),
  ("secure memory", mmfr0, 3), ("fine-grained traps", mmfr0, 14),
  ("enhanced counter", mmfr0, 15), ("VMID size", mmfr1, 1), ("host extensions", mmfr1, 2),
  ("ordering regions", mmfr1, 4), ("stage 2 execute-never", mmfr1, 7),
  ("extended hypervisor configuration", mmfr1, 10), ("implicit error barrier", mmfr2, 3),
  ("nested virtualisation", mmfr2, 6), ("stage 2 forced write-back", mmfr2, 10)]

/-- Whether two boxes share no encoding: some number's ranges do not meet. -/
def Rule.apart (r s : Rule) : Bool :=
  decide (r.high.op0 < s.low.op0 ∨ s.high.op0 < r.low.op0 ∨ r.high.op1 < s.low.op1 ∨
    s.high.op1 < r.low.op1 ∨ r.high.crn < s.low.crn ∨ s.high.crn < r.low.crn ∨
    r.high.crm < s.low.crm ∨ s.high.crm < r.low.crm ∨ r.high.op2 < s.low.op2 ∨
    s.high.op2 < r.low.op2)

/-- No two rules overlap. -/
theorem rules_apart : rules.Pairwise fun r s => r.apart s = true := by decide

/-- An encoding is covered by at most one rule, so its class does not depend on
the order they are written in. -/
theorem rule_unique {e : Encoding} {i j : Nat} (hi : i < rules.length) (hj : j < rules.length)
    (ci : rules[i].covers e = true) (cj : rules[j].covers e = true) : i = j := by
  have clash : ∀ r s : Rule, r.apart s = true → r.covers e = true → s.covers e = true → False := by
    intro r s ha hr hs
    simp only [Rule.apart, Rule.covers, decide_eq_true_eq] at ha hr hs
    omega
  have hp := List.pairwise_iff_getElem.mp rules_apart
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (clash _ _ (hp i j hi hj h) ci cj).elim
  · exact h
  · exact (clash _ _ (hp j i hj hi h) cj ci).elim

/-- A field reads what `shown` says, for every hardware value. -/
theorem view_field (r : IdRegister) (hardware : Nat) {i : Nat} (h : i < 16) :
    lane 4 (view r hardware) i =
      match shown r i with
      | .hardware => lane 4 hardware i
      | .fixed v => v % 16 := by
  rw [view, lane_pack 4 16 i _ h]
  cases shown r i with
  | hardware => exact Nat.mod_eq_of_lt (lane_lt 4 hardware i)
  | fixed v => rfl

/-- Every hidden feature reads as absent, whatever the hardware has. -/
theorem hidden_absent : ∀ f ∈ hidden, ∀ hardware, lane 4 (view f.2.1 hardware) f.2.2 = 0 := by
  have table : ∀ f ∈ hidden, f.2.2 < 16 ∧ shown f.2.1 f.2.2 = .fixed 0 := by decide
  intro f hf hardware
  obtain ⟨hi, hs⟩ := table f hf
  rw [view_field f.2.1 hardware hi, hs]

/-- So does an identification register with no listed field. -/
theorem view_unlisted {r : IdRegister} (h : ∀ f ∈ fields, f.1 ≠ r) (hardware : Nat) :
    view r hardware = 0 := by
  have hs : ∀ i, shown r i = .fixed 0 := by
    intro i
    have : fields.find? (fun f => f.1 == r && f.2.1 == i) = none :=
      List.find?_eq_none.mpr fun f hf => by simp [h f hf]
    simp only [shown, this]
  simp only [view, hs]
  decide

end Odo.Spec.SystemRegister
