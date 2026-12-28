-- SPDX-License-Identifier: MIT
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
example : Exit.kindOf false 0x5e000000 = .secureMonitorCall ∧ Exit.advance 0x5e000000 = 4 := by decide
example : Exit.kindOf false 0x5a000000 = .hypervisorCall ∧ Exit.advance 0x5a000000 = 0 := by decide
-- `BRK` leaves the guest only in a debugged VM, and is never stepped over.
example : Exit.kindOf true 0xf2000800 = .debug ∧ Exit.kindOf false 0xf2000800 = .unknown ∧
    Exit.advance 0xf2000800 = 0 := by decide

-- A program's `BRK #1` (`EL0t`, `Z` and `C` set, `SCTLR_EL1.SPAN` clear) enters
-- the kernel with everything masked and `PAN` set, and keeps its syndrome.
example : Exception.status 0x60000000 0 = 0x604003c5 ∧
    Exception.vector 0x60000000 0xffff800080010800 = 0xffff800080010c00 := by decide
example : (Exception.syndrome .debug 0xf2000001 (.ofStatus 0x60000000)).value = 0xf2000001 := by
  decide
-- A step of the kernel's own code (`EL1h`) is of the same level: class `0x33`.
example : (Exception.syndrome .debug 0xca000022 (.ofStatus 5)).value = 0xce000022 ∧
    Exception.vector 5 0x8000 = 0x8200 := by decide
-- A refused store by the kernel is an external abort, class `0x25`, with `WnR`.
example : (Exception.syndrome .abort 0x93810046 (.ofStatus 5)).value = 0x96000050 ∧
    Exception.reportsAddress .abort 0x93810046 = true := by decide
-- A program's jump to nothing is one too, class `0x20`.
example : (Exception.syndrome .abort 0x82000006 (.ofStatus 0)).value = 0x82000010 := by decide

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

-- A kernel of 32 MiB and a byte that wants 512 KiB below it, in RAM that begins
-- 1 MiB above a 2 MiB boundary: it goes to the next boundary, and the initial file
-- system and the device tree each to the page after what comes before.
example : KernelImage.place ⟨⟨0x40100000⟩, 0x10000000⟩ ⟨0x644d5241, 0x80000, 0x2000001⟩
    0x1ff0000 0x123456 0x4000 matches .ok ⟨0x180000, 0x2181000, 0x22a5000⟩ := by decide
-- The magic number is `ARM` and `0x64`, read as a little-endian word.
example : ['A'.toNat, 'R'.toNat, 'M'.toNat, 0x64].foldr (fun b n => b + 256 * n) 0 =
    0x644d5241 := by decide

-- A device tree is big-endian; its header begins with 0xd00dfeed and its length.
example : (DeviceTree.write [] [] (.mk [] [] [])).flatMap DeviceTree.bytes =
    [0xd0, 0x0d, 0xfe, 0xed, 0, 0, 0, 72, 0, 0, 0, 56, 0, 0, 0, 72, 0, 0, 0, 40, 0, 0, 0, 17,
      0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16] ++ List.replicate 16 0 ++
      [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 9] := by decide +kernel
-- Memory that it reserves comes before the zeros.
example : (DeviceTree.write [⟨0x40000000, 0x2300000⟩] [] (.mk [] [] [])).drop 10 =
    [0, 0x40000000, 0, 0x2300000, 0, 0, 0, 0, 1, 0, 2, 9] := by decide +kernel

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
-- Processor 0 sends SGI 3 to all but itself; processor 1 learns who sent it, once it has
-- received it.
example : let sent := wired.write 0 0xf00 .word 0x01000003
    let s := sent.received 1
    Delivery.select sent 1 [] = none ∧ Delivery.select s 1 [] = some 3 ∧ Delivery.select s 0 [] = none ∧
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

/-- A block device with one queue of up to 256 entries, offering `VERSION_1` and
`FLUSH`. -/
def disk : VirtioTransport.Device := ⟨2, 0x4f444f, 0x100000200, 0x100000000, [256]⟩

/-- Applies word writes, in order, to a device just reset. -/
def drive (writes : List (Nat × Nat)) : VirtioTransport.State :=
  writes.foldl (fun s w => (VirtioTransport.write board disk s w.1 .word w.2).1)
    (VirtioTransport.State.reset disk 0)

/-- What Linux writes to bring a device up as far as agreeing `VERSION_1`. -/
def agree : List (Nat × Nat) :=
  [(0x070, 0), (0x070, 1), (0x070, 3), (0x024, 1), (0x020, 1), (0x024, 0), (0x020, 0), (0x070, 11)]

/-- And to set up a queue of 128 at the start of RAM. -/
def queue : List (Nat × Nat) :=
  [(0x030, 0), (0x038, 128), (0x080, 0x40000000), (0x084, 0), (0x090, 0x40000800), (0x094, 0),
    (0x0a0, 0x40001000), (0x0a4, 0), (0x044, 1)]

example : (drive agree).status = 11 := by decide
example : (drive (agree ++ queue ++ [(0x070, 15)])).status = 15 := by decide
example : (VirtioTransport.write board disk (drive (agree ++ queue ++ [(0x070, 15)])) 0x050 .word
    0).2 = .notify 0 := by decide
-- Resetting it while it runs waits for the device, which is told once.
example : let live := drive (agree ++ queue ++ [(0x070, 15)])
    let write := fun s offset value => VirtioTransport.write board disk s offset .word value
    let (s, effect) := write live 0x070 0
    effect = .release ∧ s.status = 64 ∧ (write s 0x070 0).2 = .wait ∧
      (write s 0x070 1).1.status = 64 ∧ s.released.status = 0 := by decide
-- Skipping a step, or taking a feature that is not offered, does not advance.
example : (drive [(0x070, 1), (0x070, 11)]).status = 1 := by decide
example : (drive [(0x070, 1), (0x070, 3), (0x024, 1), (0x020, 3), (0x070, 11)]).status = 3 := by
  decide
-- A queue outside RAM, or whose size is not a power of two, stays off.
example : ((drive (agree ++ queue)).queues.map (·.ready)) = [true] := by decide
example : ((drive (agree ++ [(0x038, 100), (0x080, 0x40000000), (0x090, 0x40000800),
    (0x0a0, 0x40001000), (0x044, 1)])).queues.map (·.ready)) = [false] := by decide
example : ((drive (agree ++ [(0x038, 128), (0x080, 0x08000000), (0x090, 0x40000800),
    (0x0a0, 0x40001000), (0x044, 1)])).queues.map (·.ready)) = [false] := by decide

/-- A block read as a driver lays it out: header, data, status byte. -/
def request (_ entry : Nat) : Virtqueue.Descriptor :=
  match entry with
  | 5 => ⟨0x40002000, 16, 1, 6⟩
  | 6 => ⟨0x40003000, 4096, 3, 7⟩
  | _ => ⟨0x40002010, 1, 2, 0⟩

example : (Virtqueue.walk board 8 request 5).toOption = some
    [⟨5, ⟨0, 0x2000⟩, 16, false⟩, ⟨6, ⟨0, 0x3000⟩, 4096, true⟩, ⟨7, ⟨0, 0x2010⟩, 1,
      true⟩] := by decide
-- A chain that names itself, a head outside the table, a buffer past RAM.
example : Virtqueue.walk board 8 (fun _ _ => ⟨0x40002000, 16, 1, 5⟩) 5 matches .error .cycle := by
  decide
example : Virtqueue.walk board 8 request 8 matches .error .entryOutOfRange := by decide
example : Virtqueue.walk board 8 (fun _ _ => ⟨0x4000fff0, 17, 0, 0⟩) 0 matches
    .error .outOfBounds := by decide
-- The guest changes the entry between reads; what was read is what is judged.
example : Virtqueue.walk board 8 (fun k _ => ⟨0x40002000, 16, if k = 0 then 3 else 0, 1⟩) 0 matches
    .error .order := by decide
-- The indices wrap at 2^16.
example : Virtqueue.waiting 8 2 0xffff = some 3 ∧ Virtqueue.waiting 8 9 0 = none := by decide
example : Virtqueue.crosses 0xffff 0xfffe 1 = true ∧ Virtqueue.crosses 1 0xfffe 1 = false := by
  decide

example : VirtioDevice.parseBlock [1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0] matches
    .ok (.write 512) := by decide
example : (VirtioDevice.readConfiguration (VirtioDevice.blockConfiguration ⟨2048, 0, 0, 512⟩) 20
    .word) = 512 := by decide
example : (VirtioDevice.networkConfiguration [2, 0, 0, 0, 0, 1] true 1500).length = 12 := by decide

-- `RESOURCE_CREATE_2D` as Linux writes it: picture 1, 1024 by 768, blue first and no fourth byte.
example : VirtioGpu.parse .control [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 4, 0, 0, 0, 3, 0, 0] matches
    .ok (.create 1 .opaque 1024 768) := by decide
-- `GET_DISPLAY_INFO` is no command for the pointer's queue, nor is `CTX_CREATE` for any.
example : VirtioGpu.parse .control (VirtioGpu.bytesOf [0x100, 0, 0, 0, 0, 0]) matches
    .ok .screenSize := by decide
example : VirtioGpu.parse .cursor (VirtioGpu.bytesOf [0x100, 0, 0, 0, 0, 0]) matches
    .error .unknown := by decide
example : VirtioGpu.parse .control (VirtioGpu.bytesOf [0x200, 0, 0, 0, 0, 0]) matches
    .error .unknown := by decide
-- An answer with the fence 7: `RESP_OK_NODATA`, the flag, the number.
example : (VirtioGpu.Answer.done.bytes (some 7)) =
    [0, 0x11, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

-- `KEY_A` goes down; the wheel turns one step towards the user; the two `EV_REL` codes.
example : (VirtioInput.Event.key 30 true).bytes = [1, 0, 30, 0, 1, 0, 0, 0] := by decide
example : (VirtioInput.Event.wheel false (-1)).bytes = [2, 0, 8, 0, 0xff, 0xff, 0xff, 0xff] := by
  decide
example : VirtioInput.Kind.pointer.answer 0x11 2 = [0x40, 1] := by decide
-- A keyboard has no buttons, and a pointer no keys.
example : VirtioInput.parse .keyboard [1, 0, 0x10, 1, 1, 0, 0, 0] matches .error .notItsOwn := by
  decide
example : VirtioInput.parse .pointer [1, 0, 30, 0, 1, 0, 0, 0] matches .error .notItsOwn := by
  decide
