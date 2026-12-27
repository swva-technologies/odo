-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Decode.Refinement
import Odo.Exit.Spec

/-!
# Guest exits: the core meets its specification

`exit_eq_spec` says that the word the core answers with, read by `unpack`, is
the specification's kind, handler and advance for every syndrome.
-/

namespace Odo.Refinement.Exit

open Odo.Spec.Decode (field flag field_lt)
open Odo.Spec.Exit

/-- The kind a number stands for (bits 3:0 of the answer). -/
noncomputable def kindOfCode : Nat → Kind
  | 0 => .wait
  | 1 => .fpAccess
  | 2 => .systemError
  | 3 => .debug
  | 4 => .instructionAbort
  | 5 => .hypervisorCall
  | 8 => .secureMonitorCall
  | 9 => .systemRegister
  | 10 => .legacyRegister
  | 11 => .dataAbort
  | _ => .unknown

/-- Reads the core's answer word, by the layout `Odo.Core.Decode` states. -/
noncomputable def unpack (w : UInt64) : Kind × Handler × Nat :=
  (kindOfCode (field w 0 4), if flag w 4 then .monitor else .kernel, field w 8 3)

/-- The answer, over every class, both kinds of VM and both lengths. -/
theorem answer_table : ∀ (c : Fin 64) (debugged long : Bool),
    let k := match Kind.ofClass c with
      | .debug => if debugged then .debug else .unknown
      | k => k
    unpack (Core.Decode.answer (UInt64.ofNat c) debugged long) =
      (k, k.handler, if (Kind.ofClass c).stepsOver then (if long then 4 else 2) else 0) := by
  decide +kernel

/-- The core's shift and mask is the specification's field. -/
theorem class_eq (esr : UInt64) :
    (esr >>> 26) &&& 0x3f = UInt64.ofNat (field esr 26 6) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (field_lt esr 26 6) (by decide))]
  simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, field]
  exact (Nat.and_two_pow_sub_one_eq_mod _ 6).trans (by rw [Nat.shiftRight_eq_div_pow]; rfl)

/-- The core's test of bit 25 is the specification's flag. -/
theorem long_eq (esr : UInt64) : (esr &&& 0x2000000 != 0) = flag esr 25 := by
  rw [Decode.flag_eq_testBit, Bool.eq_iff_iff, bne_iff_ne, ne_eq, ← UInt64.toNat_inj,
    UInt64.toNat_and]
  change ¬ esr.toNat &&& 2 ^ 25 = 0 ↔ _
  rw [Decode.and_bit_eq_zero_iff, Bool.not_eq_false]

/-- **Refinement.**  The core says of every exit what the specification does. -/
theorem exit_eq_spec (esr debugged : UInt64) :
    unpack (Core.Decode.exit esr debugged) =
      (kindOf (debugged != 0) esr, (kindOf (debugged != 0) esr).handler, advance esr) := by
  unfold Core.Decode.exit
  rw [class_eq, long_eq]
  exact answer_table ⟨field esr 26 6, field_lt esr 26 6⟩ _ _

end Odo.Refinement.Exit
