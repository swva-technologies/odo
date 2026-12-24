-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo

/-!
# Worked examples of the guest architecture

Answers worked out from the published encodings, checked against the
specifications by evaluating them.  A theorem says that a specification is
consistent; these say that it is the architecture's.
-/

open Odo Odo.Spec

-- A trapped `SMC` leaves the program counter on itself, an `HVC` does not.
example : Exit.kindOf 0x5e000000 = .secureMonitorCall ∧ Exit.advance 0x5e000000 = 4 := by decide
example : Exit.kindOf 0x5a000000 = .hypervisorCall ∧ Exit.advance 0x5a000000 = 0 := by decide
-- `BRK` is the guest kernel's to handle.
example : Exit.kindOf 0xf2000800 = .debug ∧ Exit.advance 0xf2000800 = 0 := by decide

/-- 64 KiB of RAM at 1 GiB, and one page of device registers below it. -/
def board : MemoryMap.Map :=
  [⟨⟨⟨0x40000000⟩, 0x10000⟩, .ram⟩, ⟨⟨⟨0x08000000⟩, 0x1000⟩, .device 0⟩]

example : (MemoryMap.add [] .ram ⟨0x40000000⟩ 0x10000).toOption.bind
    (fun m => (MemoryMap.add m (.device 0) ⟨0x08000000⟩ 0x1000).toOption) = some board := by decide
example : (MemoryMap.resolve board ⟨0x08000104⟩ .word true).toOption = some ⟨1, 0x104⟩ := by decide
example : MemoryMap.resolve board ⟨0x08000102⟩ .word true matches .error .misaligned := by decide
example : MemoryMap.resolve board ⟨0x4000fffc⟩ .double false matches .error .straddles := by decide
example : MemoryMap.resolve board ⟨0x40010000⟩ .byte false matches .error .unmapped := by decide
example : MemoryMap.resolveRam board ⟨0x08000000⟩ 4 matches .error .notAllowed := by decide

-- A compare value 100 ticks ahead is 100 ticks away; one in the past is now.
example : Timer.Timer.delay ⟨true, false, 1100⟩ 1000 = some 100 := by decide
example : Timer.Timer.delay ⟨true, false, 900⟩ 1000 = some 0 := by decide
example : Timer.Timer.delay ⟨true, true, 900⟩ 1000 = none := by decide
-- `TVAL` is signed: writing all ones sets the compare value one tick back.
example : (Timer.Timer.reset.writeRemaining 1000 0xffffffff).compare = 999 := by decide
example : Timer.Timer.readControl ⟨true, false, 900⟩ 1000 = 5 := by decide

/-- Two processors, the first running. -/
def two : Power.State := [.on, .off]

-- `CPU_ON` in its 64-bit form starts processor 1, and is refused while it starts.
example : Power.step board two 0 ⟨0xc4000003, 1, 0x40000000, 7⟩ =
    ([.on, .pending], .start 1 0x40000000 7) := by decide
example : (Power.step board [.on, .pending] 0 ⟨0xc4000003, 1, 0x40000000, 7⟩).2 =
    .answer (-5) := by decide
example : (Power.step board two 0 ⟨0xc4000003, 0, 0x40000000, 7⟩).2 = .answer (-4) := by decide
example : (Power.step board two 0 ⟨0xc4000003, 2, 0x40000000, 7⟩).2 = .answer (-2) := by decide
example : (Power.step board two 0 ⟨0xc4000003, 1, 0x08000000, 7⟩).2 = .answer (-9) := by decide
-- The 32-bit form ignores the high half of its arguments.
example : (Power.step board two 0 ⟨0x84000004, 0xffffffff00000001, 0, 0⟩).2 =
    .answer 1 := by decide
-- `PSCI_VERSION` is 1.1; `SYSTEM_SUSPEND` is optional and absent.
example : (Power.step board two 0 ⟨0x84000000, 0, 0, 0⟩).2 = .answer 0x10001 := by decide
example : (Power.step board two 0 ⟨0x8400000a, 0xc400000e, 0, 0⟩).2 = .answer (-1) := by decide
