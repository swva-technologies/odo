-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.DeviceTree
import Odo.Spec.KernelImage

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

The names and values are the Devicetree Specification's and those of Linux's
bindings.  The interrupt controller, the timer and the virtio devices join the
tree with the code that emulates them: a guest is never told of a device that is
not there.
-/

namespace Odo.Spec.Board

open Odo.Spec.DeviceTree

/-- Where a guest's RAM begins. -/
def ramBase : Nat := 0x40000000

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
  deriving DecidableEq, Repr

/-- What the board can be. -/
structure Guest.Valid (g : Guest) : Prop where
  /-- The interrupt controller serves eight processors. -/
  processors : 1 ≤ g.processors ∧ g.processors ≤ 8
  /-- RAM is whole pages and ends within the 40 bits of a guest's addresses. -/
  ram : 0 < g.ramSize.toNat ∧ g.ramSize.toNat % 4096 = 0 ∧ ramBase + g.ramSize.toNat ≤ 2 ^ 40
  /-- The initial file system is in RAM. -/
  initramfs : ramBase ≤ g.initramfsStart.toNat ∧
    g.initramfsStart.toNat ≤ g.initramfsEnd.toNat ∧
    g.initramfsEnd.toNat ≤ ramBase + g.ramSize.toNat
  /-- An arm64 kernel keeps 2048 bytes of command line, one of them its end. -/
  commandLine : g.commandLine.length < 2048
  /-- The command line has no zero, which would end it early. -/
  text : (0 : UInt8) ∉ g.commandLine

instance (g : Guest) : Decidable g.Valid :=
  decidable_of_iff ((1 ≤ g.processors ∧ g.processors ≤ 8) ∧
      (0 < g.ramSize.toNat ∧ g.ramSize.toNat % 4096 = 0 ∧ ramBase + g.ramSize.toNat ≤ 2 ^ 40) ∧
      (ramBase ≤ g.initramfsStart.toNat ∧ g.initramfsStart.toNat ≤ g.initramfsEnd.toNat ∧
        g.initramfsEnd.toNat ≤ ramBase + g.ramSize.toNat) ∧
      g.commandLine.length < 2048 ∧ (0 : UInt8) ∉ g.commandLine)
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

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

/-- The guest's device tree. -/
def tree (g : Guest) : Node :=
  .mk [] [
    cells "#address-cells" [2],
    cells "#size-cells" [2],
    texts "compatible" ["odo,virtual-board"],
    texts "model" ["Odo virtual board"]]
    [chosen g, memory g, processors g.processors, psci]

/-- The device tree as the guest finds it in memory. -/
def blob (g : Guest) : List UInt8 := (write (tree g)).flatMap bytes

end Odo.Spec.Board
