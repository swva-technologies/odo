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

/-- A distributor for two processors and 64 interrupts, switched on, with shared
interrupt 40 enabled at priority 0xa0 and aimed at processor 1. -/
def wired : Distributor.Distributor :=
  ((((Distributor.Distributor.reset 2 64).write 0 0x000 .word 1).write 0 0x104 .word 0x100).write
    0 0x428 .byte 0xa7).write 0 0x828 .byte 0xfe

-- 64 interrupts and two processors; a priority keeps five bits, a target must exist.
example : wired.read 0 0x004 .word = 0x21 := by decide
example : wired.read 0 0x428 .word = 0xa0 := by decide
example : wired.read 0 0x828 .byte = 2 := by decide
-- SGIs read as enabled and edge-triggered; each processor's private targets are itself.
example : wired.read 1 0x100 .word = 0xffff ∧ wired.read 1 0xc00 .word = 0xaaaaaaaa := by decide
example : wired.read 1 0x800 .word = 0x02020202 := by decide
-- The group registers, a halfword and an odd offset are reserved.
example : wired.read 0 0x080 .word = 0 ∧ wired.read 0 0x100 .half = 0 ∧
    wired.read 0 0x102 .word = 0 := by decide

-- A level-sensitive line offers its interrupt to processor 1 alone, once.
example : Delivery.select (wired.setLine 0 40 true) 1 [] = some 40 := by decide
example : Delivery.select (wired.setLine 0 40 true) 0 [] = none := by decide
example : Delivery.select (wired.setLine 0 40 true) 1 [⟨40, 0, 0xa0, .pending⟩] = none := by decide
-- When the line drops, an unacknowledged offer is taken back.
example : Delivery.stale ((wired.setLine 0 40 true).setLine 0 40 false) 1
    ⟨40, 0, 0xa0, .pending⟩ = true := by decide
-- Processor 0 sends SGI 3 to all but itself; processor 1 learns who sent it.
example : let s := wired.write 0 0xf00 .word 0x01000003
    Delivery.select s 1 [] = some 3 ∧ Delivery.select s 0 [] = none ∧
      s.read 1 0xf20 .word = 0x01000000 := by decide

-- `MRS X3, ID_AA64MMFR0_EL1`, `MSR CNTP_CTL_EL0, X0` and a read of `PMCR_EL0`.
example : SystemRegister.Access.ofSyndrome 0x6230006f = ⟨⟨3, 0, 0, 7, 0⟩, 3, true⟩ := by decide
example : SystemRegister.classify ⟨3, 0, 0, 7, 0⟩ true = .identification := by decide
example : SystemRegister.classify ⟨3, 0, 0, 7, 0⟩ false = .undefined := by decide
example : SystemRegister.classify ⟨3, 3, 14, 2, 1⟩ false = .timer .control := by decide
example : SystemRegister.classify ⟨3, 3, 9, 12, 0⟩ true = .undefined := by decide
-- A register whose every field reads all ones shows a guest these alone.
example : SystemRegister.view SystemRegister.pfr0 0xffffffffffffffff = 0xff0f000000ff0011 := by
  decide
example : SystemRegister.view SystemRegister.dfr0 0xffffffffffffffff = 0x101006 := by decide
