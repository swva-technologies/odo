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
| `apb-clock`, `rtc@9010000` | the clock that tells what time it is, and the one that it runs on |
| `watchdog@9020000` | what the guest has to pet once it asked for that |
| `serial@9000000` | the development console, if the guest has one |
| `reserved-memory` | the pools of the devices and the window, if the guest has them |
| `dma-bus` | what the devices reach, if the guest has a common pool |
| `virtio_mmio@a000000` | the disk, if the guest has one |
| `virtio_mmio@a001000` | the screen, if the guest has a window |
| `virtio_mmio@a002000`, `virtio_mmio@a003000` | the keyboard and the pointer, if it hears them |
| `virtio_mmio@a004000` | the network device, if the guest has one |
| `virtio_mmio@a005000` | the console that it is typed to at, if the guest has one |
| `virtio_mmio@a006000` | the source of random numbers, if the guest has one |
| `virtio_mmio@a007000` | the sockets to other guests, if the guest has them |
| `virtio_mmio@a010000` | the disk for its firmware's variables, if the guest has one |

The names and values are the Devicetree Specification's and those of Linux's
bindings.  The other virtio devices join the tree with the code that emulates them: a
guest is never told of a device that is not there.

What serves the disk sees none of the guest's RAM but the disk's pool (decision D10).  The
pool is the RAM's first 8 MiB, and the guest's driver copies through it what it reads
and writes.  What serves the network device sees only the 2 MiB after those, what serves the console
the next 2 MiB, what gives random numbers the next, what carries packets between guests the next,
and what serves the disk for variables the next, and
what serves the screen, the keyboard and the pointer only the window's pool, which begins
where those end.  Each pool is where it is also if there is no other.  A guest keeps whole
pictures in the window's, so its size is the guest's own.  Nothing that the guest starts from is
in a pool.

Not every kernel knows such pools (decision D27).  A guest whose kernel does not has one **common
pool** in their place: the first part of its RAM, of a size of its own, which is all that what
serves any of its devices sees.  Its tree says so in four ways, with nothing that a kernel must
have been built for.  `dma-bus` says that a device on it reaches the common pool alone, and each
device names that node as its way to memory, so the kernel copies through a buffer there.  The
tree's reservation block names the pool, so that the firmware gives none of it to a program and
the kernel is not placed in it.  A kernel drops that reservation if firmware started it, and would
otherwise keep to it, so a guest with a common pool is one that starts with firmware.  And the RAM
that the kernel sets aside for large buffers is asked for outside the pool, which it would fill.

A guest may have a second disk, on which its firmware keeps the variables of UEFI over a restart.
Only the firmware uses it, also while the kernel runs, so its node is `reserved` and a kernel leaves it
alone.  It has a pool of its own in every guest, since a common pool is the kernel's by then.  In a
guest with a common pool this one is the first 2 MiB of RAM, and the common pool begins after it.  A
kernel maps the pool and the registers for the firmware in pages of up to 64 KiB, so nothing else is in
the same 64 KiB as either.  The firmware asks for no interrupt; the node names one because its binding
wants it.

A guest with a console is told in `chosen` that it is where to write.  A distribution that
was made for no board in particular looks there.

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

/-- The size of the network device's pool, which begins where the disk's ends. -/
def networkPoolSize : Nat := 0x200000

/-- The size of the console's pool, which begins where the network device's ends. -/
def terminalPoolSize : Nat := 0x200000

/-- The size of the pool for random numbers, which begins where the console's ends. -/
def entropyPoolSize : Nat := 0x200000

/-- The size of the sockets' pool, which begins where the one for random numbers ends. -/
def socketPoolSize : Nat := 0x200000

/-- How far the console's pool is from where RAM begins. -/
def terminalPlace : Nat := poolSize + networkPoolSize

/-- How far the pool for random numbers is from there. -/
def entropyPlace : Nat := terminalPlace + terminalPoolSize

/-- How far the sockets' pool is from there. -/
def socketPlace : Nat := entropyPlace + entropyPoolSize

/-- The size of the pool for variables, which begins where the sockets' ends. -/
def variablesPoolSize : Nat := 0x200000

/-- How far the pool for variables is from there, in a guest without a common pool. -/
def variablesPlace : Nat := socketPlace + socketPoolSize

/-- How far the window's pool is from there. -/
def windowPlace : Nat := variablesPlace + variablesPoolSize

/-- The most that a common pool can have. -/
def mostCommon : Nat := 0x40000000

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
  /-- Whether it has a network device. -/
  network : Bool
  /-- Whether it has a console that it is typed to at. -/
  terminal : Bool
  /-- Whether it has a source of random numbers. -/
  entropy : Bool
  /-- Whether it has sockets to other guests. -/
  socket : Bool
  /-- The size of its window's pool in bytes.  0 if it has no window. -/
  window : UInt64
  /-- Whether it hears the keyboard and the pointer. -/
  hears : Bool
  /-- The size of the pool that its devices have in common in bytes.  0 if each has its own. -/
  common : UInt64
  /-- Whether it has a disk for its firmware's variables. -/
  variables : Bool
  deriving DecidableEq, Repr

/-- Whether it has a window. -/
def Guest.shown (g : Guest) : Bool := g.window != 0

/-- Whether its kernel has a virtio device beside those of its window. -/
def Guest.served (g : Guest) : Bool :=
  g.disk || g.network || g.terminal || g.entropy || g.socket

/-- Whether it has any pool. -/
def Guest.pooled (g : Guest) : Bool := g.served || g.shown || g.variables

/-- Where a common pool begins: after the pool for variables, if there is one. -/
def Guest.commonStart (g : Guest) : UInt64 :=
  if g.variables then .ofNat (ramBase + variablesPoolSize) else .ofNat ramBase

/-- Where its pools end.  Without any, that is where its RAM begins. -/
def Guest.poolsEnd (g : Guest) : Nat :=
  if g.common ≠ 0 then g.commonStart.toNat + g.common.toNat
  else if g.pooled then ramBase + windowPlace + g.window.toNat else ramBase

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
  /-- The pools are in RAM, and the initial file system is in none of them. -/
  pools : g.poolsEnd ≤ g.initramfsStart.toNat
  /-- The window's pool is whole blocks of 2 MiB, and at most 1 GiB. -/
  window : g.window.toNat % 0x200000 = 0 ∧ g.window.toNat ≤ 0x40000000
  /-- Only a guest with a window hears. -/
  hears : g.hears → g.shown
  /-- A common pool is whole pages, and at most 1 GiB. -/
  common : g.common.toNat % 4096 = 0 ∧ g.common.toNat ≤ mostCommon
  /-- Only a guest with a device and without a window has a common pool. -/
  sharers : g.common ≠ 0 → g.served ∧ g.window = 0
  /-- An arm64 kernel keeps 2048 bytes of command line, one of them its end. -/
  commandLine : g.commandLine.length < 2048
  /-- The command line has no zero, which would end it early. -/
  text : (0 : UInt8) ∉ g.commandLine

instance (g : Guest) : Decidable g.Valid :=
  decidable_of_iff ((1 ≤ g.processors ∧ g.processors ≤ 8) ∧
      (0 < g.ramSize.toNat ∧ g.ramSize.toNat % 4096 = 0 ∧ ramBase + g.ramSize.toNat ≤ 2 ^ 39) ∧
      (ramBase ≤ g.initramfsStart.toNat ∧ g.initramfsStart.toNat ≤ g.initramfsEnd.toNat ∧
        g.initramfsEnd.toNat ≤ ramBase + g.ramSize.toNat) ∧
      g.poolsEnd ≤ g.initramfsStart.toNat ∧
      (g.window.toNat % 0x200000 = 0 ∧ g.window.toNat ≤ 0x40000000) ∧ (g.hears → g.shown) ∧
      (g.common.toNat % 4096 = 0 ∧ g.common.toNat ≤ mostCommon) ∧
      (g.common ≠ 0 → g.served ∧ g.window = 0) ∧
      g.commandLine.length < 2048 ∧ (0 : UInt8) ∉ g.commandLine)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩,
      fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩⟩

/-! ## Values -/

/-- A text's bytes. -/
def text (s : String) : List UInt8 := s.toList.map fun c => .ofNat c.toNat

/-- A property that holds texts, each ended by a zero. -/
def texts (name : String) (values : List String) : Property :=
  ⟨text name, values.flatMap fun s => text s ++ [0]⟩

/-- A property that holds 32-bit numbers. -/
def cells (name : String) (values : List UInt32) : Property :=
  ⟨text name, values.flatMap bytes⟩

/-! ## The nodes -/

/-- What the kernel is given to start with. -/
def chosen (g : Guest) : Node :=
  .mk (text "chosen") ([
    cells "linux,initrd-start" (halves g.initramfsStart),
    cells "linux,initrd-end" (halves g.initramfsEnd),
    ⟨text "bootargs", g.commandLine ++ [0]⟩] ++
    if g.console then [texts "stdout-path" ["/serial@9000000"]] else []) []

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

/-- What the tree calls the clock that the next two run on. -/
def clockHandle : UInt32 := 5

/-- The clock that the bindings of the console and the real-time clock want: 24 MHz, and always
on.  Linux will not use the console without one.  Nothing depends on how fast it is, since the
console has no line whose speed a guest could set, and the other counts seconds. -/
def clock : Node :=
  .mk (text "apb-clock") [
    texts "compatible" ["fixed-clock"],
    cells "#clock-cells" [0],
    cells "clock-frequency" [24000000],
    cells "phandle" [clockHandle]] []

/-- The real-time clock.  It has no alarm, so it names no interrupt. -/
def rtc : Node :=
  .mk (text "rtc@9010000") [
    texts "compatible" ["arm,pl031", "arm,primecell"],
    cells "reg" (halves 0x09010000 ++ halves 0x1000),
    cells "clocks" [clockHandle],
    texts "clock-names" ["apb_pclk"]] []

/-- The watchdog: its registers to set it, those to pet it, and its interrupt, which is
level-sensitive and active high.  It says nothing until the guest switches it on. -/
def watchdog : Node :=
  .mk (text "watchdog@9020000") [
    texts "compatible" ["arm,sbsa-gwdt"],
    cells "reg" (halves 0x09020000 ++ halves 0x1000 ++ halves 0x09021000 ++ halves 0x1000),
    cells "interrupts" [0, 9, 4]] []

/-- The development console.  The binding wants an interrupt.  The console only
transmits, so it never raises it. -/
def console : Node :=
  .mk (text "serial@9000000") [
    texts "compatible" ["arm,pl011", "arm,primecell"],
    cells "reg" (halves 0x09000000 ++ halves 0x1000),
    cells "interrupts" [0, 0, 4],
    cells "clocks" [clockHandle, clockHandle],
    texts "clock-names" ["uartclk", "apb_pclk"]] []

/-- What the tree calls the disk's pool. -/
def diskPool : UInt32 := 2

/-- What the tree calls the window's pool. -/
def windowPool : UInt32 := 3

/-- What the tree calls the network device's pool. -/
def networkPool : UInt32 := 4

/-- What the tree calls the console's pool. -/
def terminalPool : UInt32 := 7

/-- What the tree calls the pool for random numbers. -/
def entropyPool : UInt32 := 8

/-- What the tree calls the sockets' pool. -/
def socketPool : UInt32 := 9

/-- What the tree calls the pool for variables. -/
def variablesPool : UInt32 := 10

/-- RAM that the guest's kernel keeps for devices: what the node's name says after the `@`,
where it is, its size, and what the tree calls it. -/
def pool (address : String) (start size : UInt64) (handle : UInt32) : Node :=
  .mk (text ("restricted-dma-pool@" ++ address)) [
    texts "compatible" ["restricted-dma-pool"],
    cells "reg" (halves start ++ halves size),
    cells "phandle" [handle]] []

/-- The pools of the devices that a guest has. -/
def pools (g : Guest) : List Node :=
  (if g.disk then [pool "40000000" (.ofNat ramBase) (.ofNat poolSize) diskPool] else []) ++
    (if g.network then
      [pool "40800000" (.ofNat (ramBase + poolSize)) (.ofNat networkPoolSize) networkPool]
    else []) ++
    (if g.terminal then
      [pool "40a00000" (.ofNat (ramBase + terminalPlace)) (.ofNat terminalPoolSize) terminalPool]
    else []) ++
    (if g.entropy then
      [pool "40c00000" (.ofNat (ramBase + entropyPlace)) (.ofNat entropyPoolSize) entropyPool]
    else []) ++
    (if g.socket then
      [pool "40e00000" (.ofNat (ramBase + socketPlace)) (.ofNat socketPoolSize) socketPool]
    else []) ++
    if g.shown then
      [pool "41200000" (.ofNat (ramBase + windowPlace)) g.window windowPool]
    else []

/-- The pool of the disk for variables. -/
def keptPool (g : Guest) : Node :=
  if g.common = 0 then
    pool "41000000" (.ofNat (ramBase + variablesPlace)) (.ofNat variablesPoolSize) variablesPool
  else pool "40000000" (.ofNat ramBase) (.ofNat variablesPoolSize) variablesPool

/-- The RAM that Linux keeps for large buffers, if the guest has a common pool: 32 MiB,
anywhere beyond that. -/
def contiguous (g : Guest) : Node :=
  .mk (text "linux,cma") [
    texts "compatible" ["shared-dma-pool"],
    cells "reusable" [],
    cells "linux,cma-default" [],
    cells "size" (halves 0x2000000),
    cells "alignment" (halves 0x400000),
    cells "alloc-ranges" (halves (g.commonStart + g.common) ++
      halves (.ofNat ramBase + g.ramSize - (g.commonStart + g.common)))] []

/-- The RAM that the guest's kernel keeps for the devices it has. -/
def reserved (g : Guest) : Node :=
  .mk (text "reserved-memory") [
    cells "#address-cells" [2],
    cells "#size-cells" [2],
    cells "ranges" []]
    ((if g.common = 0 then pools g else [contiguous g]) ++
      if g.variables then [keptPool g] else [])

/-- What the tree calls the devices' way to a common pool. -/
def busHandle : UInt32 := 6

/-- The devices' way to a common pool: they reach that and nothing else. -/
def bus (g : Guest) : Node :=
  .mk (text "dma-bus") [
    texts "compatible" ["simple-bus"],
    cells "#address-cells" [2],
    cells "#size-cells" [2],
    cells "ranges" [],
    cells "dma-ranges"
      (halves g.commonStart ++ halves g.commonStart ++ halves g.common),
    cells "#interconnect-cells" [0],
    cells "phandle" [busHandle]] []

/-- What a device says of the RAM it reaches: its own pool, or the common one. -/
def reach (g : Guest) (handle : UInt32) : List Property :=
  if g.common = 0 then [cells "memory-region" [handle]]
  else [cells "interconnects" [busHandle], texts "interconnect-names" ["dma-mem"]]

/-- A virtio device: what its name says after the `@`, where its registers are, its
interrupt, which is level-sensitive and active high, and the RAM it reaches.  What serves it
reads and writes that as the guest's processors do. -/
def virtio (g : Guest) (address : String) (registers : UInt64) (interrupt handle : UInt32) :
    Node :=
  .mk (text ("virtio_mmio@" ++ address)) ([
    texts "compatible" ["virtio,mmio"],
    cells "reg" (halves registers ++ halves 0x1000),
    cells "interrupts" [0, interrupt, 4],
    cells "dma-coherent" []] ++ reach g handle) []

/-- The disk. -/
def disk (g : Guest) : Node := virtio g "a000000" 0x0a000000 1 diskPool

/-- The screen that a guest draws its window on. -/
def screen (g : Guest) : Node := virtio g "a001000" 0x0a001000 2 windowPool

/-- The keyboard. -/
def keyboard (g : Guest) : Node := virtio g "a002000" 0x0a002000 3 windowPool

/-- The pointer. -/
def pointer (g : Guest) : Node := virtio g "a003000" 0x0a003000 4 windowPool

/-- The network device. -/
def network (g : Guest) : Node := virtio g "a004000" 0x0a004000 5 networkPool

/-- The console that the guest is typed to at. -/
def terminal (g : Guest) : Node := virtio g "a005000" 0x0a005000 6 terminalPool

/-- The source of random numbers. -/
def entropy (g : Guest) : Node := virtio g "a006000" 0x0a006000 7 entropyPool

/-- The sockets to other guests. -/
def socket (g : Guest) : Node := virtio g "a007000" 0x0a007000 8 socketPool

/-- The disk for the firmware's variables, which a kernel leaves alone. -/
def variables : Node :=
  .mk (text "virtio_mmio@a010000") [
    texts "compatible" ["virtio,mmio"],
    cells "reg" (halves 0x0a010000 ++ halves 0x1000),
    cells "interrupts" [0, 10, 4],
    cells "dma-coherent" [],
    cells "memory-region" [variablesPool],
    texts "status" ["reserved"]] []

/-- The guest's device tree. -/
def tree (g : Guest) : Node :=
  .mk [] [
    cells "#address-cells" [2],
    cells "#size-cells" [2],
    texts "compatible" ["odo,virtual-board"],
    texts "model" ["Odo virtual board"],
    cells "interrupt-parent" [controllerHandle]]
    ([chosen g, memory g, processors g.processors, psci, controller, timer, clock,
        rtc, watchdog] ++
      (if g.console then [console] else []) ++ (if g.pooled then [reserved g] else []) ++
      (if g.common = 0 then [] else [bus g]) ++
      (if g.disk then [disk g] else []) ++ (if g.shown then [screen g] else []) ++
      (if g.hears then [keyboard g, pointer g] else []) ++
      (if g.network then [network g] else []) ++ (if g.terminal then [terminal g] else []) ++
      (if g.entropy then [entropy g] else []) ++ (if g.socket then [socket g] else []) ++
      if g.variables then [variables] else [])

/-- What the guest's firmware is to give to no program. -/
def reservations (g : Guest) : List Reservation :=
  if g.common = 0 then [] else [⟨g.commonStart, g.common⟩]

/-- The names of every guest's properties.  A guest's tree holds all of them, whichever
devices it has, so that each is at one place. -/
def names : List (List UInt8) :=
  ["#address-cells", "#size-cells", "compatible", "model", "interrupt-parent", "linux,initrd-start",
    "linux,initrd-end", "bootargs", "device_type", "reg", "enable-method", "method",
    "#interrupt-cells", "interrupt-controller", "phandle", "interrupts", "always-on", "ranges",
    "dma-coherent", "memory-region", "stdout-path", "#clock-cells", "clock-frequency", "clocks",
    "clock-names", "dma-ranges", "#interconnect-cells", "interconnects", "interconnect-names",
    "reusable", "linux,cma-default", "size", "alignment", "alloc-ranges",
    "status"].map text

/-- The device tree as the guest finds it in memory. -/
def blob (g : Guest) : List UInt8 := (write (reservations g) names (tree g)).flatMap bytes

end Odo.Spec.Board
