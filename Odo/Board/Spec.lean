-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.DeviceTree.Spec

/-!
# The guest's board: specification

A guest runs on a small fixed board that no hardware has (decision D15), and
learns what is on it from its device tree alone.  `tree` is that device tree, for
a guest with so many processors and so much RAM:

| Node | Says |
|---|---|
| `chosen` | where the initial file system is, and the kernel's command line |
| `memory@40000000` | the RAM, one region from 1 GiB |
| `cpus` | the processors, numbered from 0 as their `MPIDR_EL1` numbers them |
| `psci` | that power calls are `HVC`s |
| `interrupt-controller@8000000` | a `GICv2`: the distributor, and the processor's own half |
| `timer` | the interrupts of the generic timer |
| `serial@9000000` | the development console, if the guest has one |
| `reserved-memory` | the disk's pool, if the guest has a disk |
| `virtio_mmio@a000000` | the disk, if the guest has one |

The names and values are the Devicetree Specification's and those of Linux's
bindings.  The other virtio devices join the tree with the code that emulates them: a
guest is never told of a device that is not there.

What serves the disk sees none of the guest's RAM but the pool (decision D10).  The
pool is the RAM's first 8 MiB, and the guest's driver copies through it what it reads
and writes.  Nothing that the guest starts from is there.

The timer's binding wants four interrupts, in a fixed order.  The guest has the
second and the third, of the physical and the virtual timer.  The first and the
last belong to exception levels it does not have.
-/

namespace Odo.Spec.Board

open Odo.Spec.DeviceTree

/-- Where a guest's RAM begins. -/
def ramBase : Nat := 0x40000000

/-- The size of the disk's pool, which begins where RAM does. -/
def poolSize : Nat := 0x800000

/-- What differs between guests. -/
structure Guest where
  /-- How many processors it has. -/
  processors : Nat
  /-- The size of its RAM in bytes. -/
  ramSize : UInt64
  /-- The first address of its initial file system. -/
  initramfsStart : UInt64
  /-- The address after its last.  The same address if there is none. -/
  initramfsEnd : UInt64
  /-- The kernel's command line. -/
  commandLine : List UInt8
  /-- Whether it has the development console. -/
  console : Bool
  /-- Whether it has a disk. -/
  disk : Bool
  deriving DecidableEq, Repr

/-- What the board can be. -/
structure Guest.Valid (g : Guest) : Prop where
  /-- The interrupt controller serves eight processors. -/
  processors : 1 ≤ g.processors ∧ g.processors ≤ 8
  /-- RAM is whole pages and ends within the 39 bits of a guest's addresses. -/
  ram : 0 < g.ramSize.toNat ∧ g.ramSize.toNat % 4096 = 0 ∧ ramBase + g.ramSize.toNat ≤ 2 ^ 39
  /-- The initial file system is in RAM. -/
  initramfs : ramBase ≤ g.initramfsStart.toNat ∧
    g.initramfsStart.toNat ≤ g.initramfsEnd.toNat ∧
    g.initramfsEnd.toNat ≤ ramBase + g.ramSize.toNat
  /-- The disk's pool is in RAM, and the initial file system is not in the pool. -/
  pool : g.disk → ramBase + poolSize ≤ g.initramfsStart.toNat
  /-- An arm64 kernel keeps 2048 bytes of command line, one of them its end. -/
  commandLine : g.commandLine.length < 2048
  /-- The command line has no zero, which would end it early. -/
  text : (0 : UInt8) ∉ g.commandLine

instance (g : Guest) : Decidable g.Valid :=
  decidable_of_iff ((1 ≤ g.processors ∧ g.processors ≤ 8) ∧
      (0 < g.ramSize.toNat ∧ g.ramSize.toNat % 4096 = 0 ∧ ramBase + g.ramSize.toNat ≤ 2 ^ 39) ∧
      (ramBase ≤ g.initramfsStart.toNat ∧ g.initramfsStart.toNat ≤ g.initramfsEnd.toNat ∧
        g.initramfsEnd.toNat ≤ ramBase + g.ramSize.toNat) ∧
      (g.disk → ramBase + poolSize ≤ g.initramfsStart.toNat) ∧
      g.commandLine.length < 2048 ∧ (0 : UInt8) ∉ g.commandLine)
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩,
      fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

/-! ## Values -/

/-- A text's bytes. -/
def text (s : String) : List UInt8 := s.toList.map fun c => .ofNat c.toNat

/-- A property that holds texts, each ended by a zero. -/
def texts (name : String) (values : List String) : Property :=
  ⟨text name, values.flatMap fun s => text s ++ [0]⟩

/-- A property that holds 32-bit numbers. -/
def cells (name : String) (values : List UInt32) : Property :=
  ⟨text name, values.flatMap bytes⟩

/-- A 64-bit number as two 32-bit ones, the high half first. -/
def halves (x : UInt64) : List UInt32 := [(x >>> 32).toUInt32, x.toUInt32]

/-! ## The nodes -/

/-- What the kernel is given to start with. -/
def chosen (g : Guest) : Node :=
  .mk (text "chosen") [
    cells "linux,initrd-start" (halves g.initramfsStart),
    cells "linux,initrd-end" (halves g.initramfsEnd),
    ⟨text "bootargs", g.commandLine ++ [0]⟩] []

/-- The RAM. -/
def memory (g : Guest) : Node :=
  .mk (text "memory@40000000") [
    texts "device_type" ["memory"],
    cells "reg" (halves (.ofNat ramBase) ++ halves g.ramSize)] []

/-- Processor `i`. -/
def processor (i : Nat) : Node :=
  .mk (text "cpu@" ++ [.ofNat (48 + i)]) [
    texts "device_type" ["cpu"],
    texts "compatible" ["arm,cortex-a76"],
    cells "reg" [.ofNat i],
    texts "enable-method" ["psci"]] []

/-- The processors. -/
def processors (n : Nat) : Node :=
  .mk (text "cpus") [
    cells "#address-cells" [1],
    cells "#size-cells" [0]] ((List.range n).map processor)

/-- The power calls. -/
def psci : Node :=
  .mk (text "psci") [
    texts "compatible" ["arm,psci-1.0", "arm,psci-0.2"],
    texts "method" ["hvc"]] []

/-- What the tree calls the interrupt controller. -/
def controllerHandle : UInt32 := 1

/-- The interrupt controller. -/
def controller : Node :=
  .mk (text "interrupt-controller@8000000") [
    texts "compatible" ["arm,gic-400"],
    cells "#interrupt-cells" [3],
    cells "interrupt-controller" [],
    cells "reg" (halves 0x08000000 ++ halves 0x1000 ++ halves 0x08010000 ++ halves 0x2000),
    cells "phandle" [controllerHandle]] []

/-- One of each processor's own interrupts, by its number after the 16 that
processors send each other: level-sensitive, active high, for every processor. -/
def ownInterrupt (n : UInt32) : List UInt32 := [1, n, 0xff04]

/-- The generic timer: it goes on while a processor waits. -/
def timer : Node :=
  .mk (text "timer") [
    texts "compatible" ["arm,armv8-timer"],
    cells "interrupts" ([13, 14, 11, 10].flatMap ownInterrupt),
    cells "always-on" []] []

/-- The development console.  The binding wants an interrupt.  The console only
transmits, so it never raises it. -/
def console : Node :=
  .mk (text "serial@9000000") [
    texts "compatible" ["arm,pl011", "arm,primecell"],
    cells "reg" (halves 0x09000000 ++ halves 0x1000),
    cells "interrupts" [0, 0, 4]] []

/-- What the tree calls the disk's pool. -/
def poolHandle : UInt32 := 2

/-- The RAM that the guest's kernel keeps for the disk. -/
def reserved : Node :=
  .mk (text "reserved-memory") [
    cells "#address-cells" [2],
    cells "#size-cells" [2],
    cells "ranges" []] [
    .mk (text "restricted-dma-pool@40000000") [
      texts "compatible" ["restricted-dma-pool"],
      cells "reg" (halves (.ofNat ramBase) ++ halves (.ofNat poolSize)),
      cells "phandle" [poolHandle]] []]

/-- The disk: its registers, its interrupt, which is level-sensitive and active high, and
the pool.  What serves it reads and writes the pool as the guest's processors do. -/
def disk : Node :=
  .mk (text "virtio_mmio@a000000") [
    texts "compatible" ["virtio,mmio"],
    cells "reg" (halves 0x0a000000 ++ halves 0x1000),
    cells "interrupts" [0, 1, 4],
    cells "dma-coherent" [],
    cells "memory-region" [poolHandle]] []

/-- The guest's device tree. -/
def tree (g : Guest) : Node :=
  .mk [] [
    cells "#address-cells" [2],
    cells "#size-cells" [2],
    texts "compatible" ["odo,virtual-board"],
    texts "model" ["Odo virtual board"],
    cells "interrupt-parent" [controllerHandle]]
    ([chosen g, memory g, processors g.processors, psci, controller, timer] ++
      (if g.console then [console] else []) ++ if g.disk then [reserved, disk] else [])

/-- The device tree as the guest finds it in memory. -/
def blob (g : Guest) : List UInt8 := (write (tree g)).flatMap bytes

end Odo.Spec.Board
