-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Board.Spec
import Odo.Prelude

/-!
# The manifest: specification

The manifest names everything in a system and who may use it: the programs, the
virtual machines, the memory, devices and interrupts each one has, the
channels between them, who may use the screen and the keyboard, and which sectors of which
disk each machine has.  The
initialiser reads it from the boot bundle and hands out exactly the authority it
describes.

It is a sequence of 64-bit little-endian words.  Fourteen words start it: the magic
number `ODOMNFT7` and the number of rows in each table.  The tables follow in
the same order, with nothing between them or after them.

| Table | Words of a row |
|---|---|
| domains | label, reach |
| images | bundle item, four words of SHA-256 |
| programs | domain, image, core, priority, budget, period |
| machines | monitor, image, initial file system, command line, flags, address |
| vcpus | machine, core, priority, budget, period |
| regions | base, length, use, guest, owner |
| shares | region, program, write |
| interrupts | number, guest, owner |
| channels | from, to, signal |
| desktops | screen, input |
| windows | machine, pictures, two words of name, color, width, height, slots, hears |
| disks | server, sectors |
| extents | machine, disk, first, count, use, access, changes |

A row names another by its position in that row's table.  `guest` is 1 if the
owner is a machine and 0 if it is a program.  A machine's initial file system and its
kernel's command line are images too: 0 is none, and `n + 1` is image `n`.

`check` refuses a manifest with the first `Refusal` it finds, and `check_iff`
proves that it accepts exactly the manifests that are `WellFormed`.

Choices:

* **Flows are declared and must be the labels' own.**  A domain lists the
  domains its information may reach.  The kernel enforces labels, not the list,
  so a list that differs from what the labels permit is refused.  Two domains
  that declare no flow between them therefore have none.  With the kernel's
  four labels at most two domains can be apart in both directions, and a
  manifest that asks for a third is refused as `undeclaredFlow`.
* **The budgets of each core fit in that core.**  The kernel checks each budget
  alone and leaves the sum to whoever hands them out.
* **Guest memory belongs to one machine** (decision D5), because a region has
  one owner and only programs can be given a share.  A program other than the
  machine's monitor sees guest memory only if the region is marked shareable,
  or the machine is `exposed` (decision D10).
* **A device that masters the bus is never a machine's** (decision D12).  The
  manifest says which devices do; that it says so truthfully is not checked.
* **A machine's RAM is its regions of memory, one after another** in the order of their
  addresses, from where a guest's RAM begins.  So the manifest gives no guest address, and
  RAM has no hole.  What others may share of it is only the pools of the devices that it
  has, each a region of its own exactly where `Odo.Spec.Board` puts it, and every device
  has its pool.
* **A machine whose kernel knows no such pools says so** (decision D27), and has one common pool
  in their place: its first region.  How large that is is the manifest's choice.  A machine with
  a window cannot have one.
* **A machine's network address is Odo's choice** and no other machine's.  Address 0 is no
  network device.  Where its frames may go is not said here but follows from the domains'
  flows, by `Odo.Spec.Switch.ofManifest`.
* **There is one screen and one seat or neither** (decision D28).  The desktop's
  row names the program that draws the screen, which sees every picture, and the
  one that hears the keyboard and the pointer, which sees every key.  They are two
  programs, so that neither sees both.
* **A window's pictures are its machine's side to write.**  They are in a region
  that a program of the machine's domain holds, and the screen's program is given a
  share of it to read.  So a machine whose label lets nothing come back from the
  screen can have a window, and nobody but the machine pays for its pictures.
* **Two windows never look alike**: no two have one name and one color, and a name
  has only letters, digits and hyphens, which all can be seen.
* **A machine's disk is parts of a real one.**  A row of `disks` names the program that serves
  a disk and says how many sectors of 512 bytes it has.  Each row of `extents` gives a machine
  some of them, and its own disk is its extents one after another, in the order of their rows.
  So a disk that has grown full can be made longer, wherever there is room.  `Odo.Spec.Extent`
  proves that no machine reads or changes what is another's.
* **A system that several machines start from is stored once.**  `access` is 0 if the machine may
  write in the extent and 1 if it only reads.  With 2 it finds there what others only read too, and
  what it writes goes to as many sectors of the same disk from `changes` on, which are its own.  It
  reads its changes until it starts again, and then finds what was there at first.  No sector that
  can be written is in anything else, so nobody can change what several read.
* **A machine's firmware may have a disk of its own**, for the variables of UEFI, which it is to
  find again after a restart.  It is made of extents like the other, and `use` says which of the
  two an extent is of.  Each of its extents has at least 1 MiB, which is all that the firmware uses.
* **What serves a disk sees all that is on it**, so information may flow both ways between it and
  each machine that has a part.  With the kernel's labels those machines and the server then
  have one label; machines that must be apart need a disk, and a server, each.
* **Tables are in increasing order** where a repeated row would be a conflict,
  so one pass finds an overlap or a second owner.
-/

namespace Odo.Spec.Manifest

/-- Why a manifest is refused. -/
inductive Refusal where
  /-- The words are not a manifest, or are not all there. -/
  | layout
  /-- A label the kernel does not have. -/
  | label
  /-- A domain declares a flow its label forbids. -/
  | forbiddenFlow
  /-- A domain's label permits a flow it does not declare. -/
  | undeclaredFlow
  /-- An image is not an item of a bundle, or is listed out of order. -/
  | imageItem
  /-- A row names a domain that is not there. -/
  | noSuchDomain
  /-- A row names an image that is not there. -/
  | noSuchImage
  /-- A row names a program that is not there. -/
  | noSuchProgram
  /-- A row names a machine that is not there. -/
  | noSuchMachine
  /-- A row names a region that is not there. -/
  | noSuchRegion
  /-- A core or a priority the kernel does not have. -/
  | placement
  /-- A budget that is empty, exceeds its period, or has too long a period. -/
  | budget
  /-- The budgets of one core exceed it. -/
  | overcommitted
  /-- Two machines have one monitor, or machines are out of order. -/
  | monitorShared
  /-- A field holds a value that has no meaning. -/
  | field
  /-- A region is empty, not made of whole pages, or outside physical memory. -/
  | regionShape
  /-- Regions overlap or are out of order. -/
  | regionOverlap
  /-- A device that masters the bus is given to a machine. -/
  | busMaster
  /-- A share, a channel or a machine's window is repeated or out of order. -/
  | repeated
  /-- A region that is not shareable is shared. -/
  | notShareable
  /-- A share carries information where no flow is declared. -/
  | shareAgainstFlow
  /-- An interrupt that is not a peripheral's. -/
  | interruptNumber
  /-- An interrupt has two owners, or interrupts are out of order. -/
  | interruptShared
  /-- A channel from a program to itself. -/
  | channelToItself
  /-- A channel carries information where no flow is declared. -/
  | channelAgainstFlow
  /-- One program is to draw the screen and to hear the keyboard. -/
  | oneService
  /-- A window, and no desktop. -/
  | noDesktop
  /-- A window's name is empty, or has a character that is no letter, digit or
  hyphen. -/
  | windowName
  /-- A window's pictures would reach the screen, or keys a machine, where no flow
  is declared. -/
  | windowAgainstFlow
  /-- A window's pictures are not in a shareable region that a program of the
  machine's domain holds. -/
  | pictureRegion
  /-- A window's width, height or number of slots is 0 or too large. -/
  | windowSize
  /-- A window's slots do not fit in the region for its pictures. -/
  | pictureRoom
  /-- Two windows have one name and color, or one region for their pictures. -/
  | windowsAlike
  /-- A machine's network address is a group's, or has more than 48 bits. -/
  | address
  /-- Two machines have one network address. -/
  | addressShared
  /-- A machine has no virtual CPU, or more than its monitor can keep. -/
  | processors
  /-- Memory of a machine that may be shared is not the pool of a device it has. -/
  | pool
  /-- Memory of a machine that may not be shared is where the pool of a device it has
  is to be. -/
  | poolMissing
  /-- A machine has no RAM, too little for the devices it has, or more than a guest's
  addresses reach. -/
  | ramSize
  /-- A row names a disk that is not there. -/
  | noSuchDisk
  /-- A disk has no sectors, or more than any has. -/
  | diskSize
  /-- An extent is empty or goes past the end of its disk. -/
  | extentRange
  /-- A disk's server sees what a machine writes, or the machine what the server does, where
  no flow is declared. -/
  | diskAgainstFlow
  /-- One disk of a machine has extents of two. -/
  | twoDisks
  /-- A sector is in two extents or in one and its changes, and can be written. -/
  | sectorsShared
  /-- A machine that has a disk has no extent, or one that has none has an extent. -/
  | diskMissing
  /-- An extent of a disk for variables has less than 1 MiB. -/
  | variablesSize
  deriving DecidableEq, Repr

/-- The number that stands for a refusal, never 0. -/
def Refusal.code (r : Refusal) : Nat := r.ctorIdx + 1

/-- A set of programs with one security label. -/
structure Domain where
  /-- Bit 0: confidential.  Bit 1: trusted. -/
  label : UInt64
  /-- Bit `j` says that information may flow to domain `j`. -/
  reach : UInt64
  deriving DecidableEq, Repr

/-- Whether the kernel lets information flow from one label to another. -/
def flowsTo (a b : UInt64) : Bool := a &&& b == a

/-- Whether the domain declares a flow to domain `j`. -/
def Domain.reaches (d : Domain) (j : Nat) : Bool := d.reach.toNat.testBit j

/-- An image and the SHA-256 it must have. -/
structure Image where
  /-- Its position in the boot bundle. -/
  item : UInt64
  /-- Bytes 0 to 7 of the hash. -/
  hash0 : UInt64
  /-- Bytes 8 to 15. -/
  hash1 : UInt64
  /-- Bytes 16 to 23. -/
  hash2 : UInt64
  /-- Bytes 24 to 31. -/
  hash3 : UInt64
  deriving DecidableEq, Repr

/-- Where and how much something runs. -/
structure Run where
  /-- The core. -/
  core : UInt64
  /-- The priority. -/
  priority : UInt64
  /-- The ticks it may run in each period. -/
  budget : UInt64
  /-- The period, in ticks. -/
  period : UInt64
  deriving DecidableEq, Repr

/-- One of Odo's own programs. -/
structure Program where
  /-- Its domain. -/
  domain : UInt64
  /-- Its image. -/
  image : UInt64
  /-- Where and how much it runs. -/
  run : Run
  deriving DecidableEq, Repr

/-- A virtual machine. -/
structure Machine where
  /-- The program that monitors it, whose domain is the machine's. -/
  monitor : UInt64
  /-- The image its first virtual CPU starts from. -/
  image : UInt64
  /-- The image of its initial file system, from 1 on, or 0 for none. -/
  initramfs : UInt64
  /-- The image that holds its kernel's command line, from 1 on, or 0 for none. -/
  commandLine : UInt64
  /-- Bit 0: debugged from outside (decision D22).  Bit 1: exposed, so that all
  its memory may be shared (decision D10).  Bit 2: it has the development console.
  Bit 3: it ends when it accesses an address where nothing is, and does not take an
  abort.  Bit 4: it has a disk.  Bit 5: its devices have one pool in common.  Bit 6: it
  has a console that it is typed to at.  Bit 7: it has a source of random numbers.  Bit 8:
  it has sockets to other machines.  Bit 9: it is started again when it ends by itself, unless
  it switched itself off.  Bit 10: it has a disk for its firmware's variables. -/
  flags : UInt64
  /-- The address of its network device, the first byte on the wire lowest, or 0 if it
  has none. -/
  address : UInt64
  deriving DecidableEq, Repr

/-- Whether all the machine's memory may be shared. -/
def Machine.exposed (k : Machine) : Bool := k.flags &&& 2 == 2

/-- Whether the machine is debugged from outside. -/
def Machine.debugged (k : Machine) : Bool := k.flags &&& 1 == 1

/-- Whether the machine has the development console. -/
def Machine.console (k : Machine) : Bool := k.flags &&& 4 == 4

/-- Whether the machine ends when it accesses an address where nothing is. -/
def Machine.ends (k : Machine) : Bool := k.flags &&& 8 == 8

/-- Whether the machine has a disk. -/
def Machine.disk (k : Machine) : Bool := k.flags &&& 16 == 16

/-- Whether the machine's devices have one pool in common. -/
def Machine.common (k : Machine) : Bool := k.flags &&& 32 == 32

/-- Whether the machine has a console that it is typed to at. -/
def Machine.terminal (k : Machine) : Bool := k.flags &&& 64 == 64

/-- Whether the machine has a source of random numbers. -/
def Machine.entropy (k : Machine) : Bool := k.flags &&& 128 == 128

/-- Whether the machine has sockets to other machines. -/
def Machine.sockets (k : Machine) : Bool := k.flags &&& 256 == 256

/-- Whether the machine is started again when it asks for that, hangs or breaks. -/
def Machine.restarts (k : Machine) : Bool := k.flags &&& 512 == 512

/-- Whether the machine has a disk for its firmware's variables. -/
def Machine.variables (k : Machine) : Bool := k.flags &&& 1024 == 1024

/-- Whether the machine has a network device. -/
def Machine.network (k : Machine) : Bool := k.address != 0

/-- Whether the machine's kernel has a virtio device beside those of its window. -/
def Machine.served (k : Machine) : Bool :=
  k.disk || k.network || k.terminal || k.entropy || k.sockets

/-- A virtual CPU. -/
structure Vcpu where
  /-- Its machine. -/
  machine : UInt64
  /-- Where and how much it runs. -/
  run : Run
  deriving DecidableEq, Repr

/-- A range of physical addresses with one owner. -/
structure Region where
  /-- Its first byte. -/
  base : UInt64
  /-- Its length in bytes. -/
  length : UInt64
  /-- 0: memory.  1: memory that may be shared.  2: a device's registers.  3: the
  registers of a device that masters the bus. -/
  use : UInt64
  /-- Whether the owner is a machine. -/
  guest : UInt64
  /-- The owner. -/
  owner : UInt64
  deriving DecidableEq, Repr

/-- One past the region's last byte. -/
def Region.endOffset (r : Region) : Nat := r.base.toNat + r.length.toNat

/-- A program's use of a region it does not own. -/
structure Share where
  /-- The region. -/
  region : UInt64
  /-- The program. -/
  program : UInt64
  /-- Whether the program may write. -/
  write : UInt64
  deriving DecidableEq, Repr

/-- An interrupt and its one owner. -/
structure Interrupt where
  /-- Its number at the interrupt controller. -/
  number : UInt64
  /-- Whether the owner is a machine. -/
  guest : UInt64
  /-- The owner. -/
  owner : UInt64
  deriving DecidableEq, Repr

/-- A way for one program to reach another. -/
structure Channel where
  /-- The program that calls or signals. -/
  source : UInt64
  /-- The program that is called or signalled. -/
  target : UInt64
  /-- 0: calls, which are answered.  1: signals, which are not. -/
  signal : UInt64
  deriving DecidableEq, Repr

/-- The one screen and the one seat. -/
structure Desktop where
  /-- The program that draws the screen. -/
  screen : UInt64
  /-- The program that hears the keyboard and the pointer. -/
  input : UInt64
  deriving DecidableEq, Repr

/-- A machine's window. -/
structure Window where
  /-- The machine. -/
  machine : UInt64
  /-- The region its pictures are in. -/
  pictures : UInt64
  /-- The first 8 characters of its name, the first in the lowest byte. -/
  name0 : UInt64
  /-- The next 8.  A shorter name ends in zeros. -/
  name1 : UInt64
  /-- The color of its frame: blue in bits 0 to 7, then green, then red. -/
  color : UInt64
  /-- The most pixels a line of it may have. -/
  width : UInt64
  /-- The most lines it may have. -/
  height : UInt64
  /-- How many pictures the region has room for. -/
  slots : UInt64
  /-- Whether the machine may hear the keyboard and the pointer. -/
  hears : UInt64
  deriving DecidableEq, Repr

/-- A disk. -/
structure Disk where
  /-- The program that serves it. -/
  server : UInt64
  /-- How many sectors of 512 bytes it has. -/
  sectors : UInt64
  deriving DecidableEq, Repr

/-- Sectors of a disk that a machine has. -/
structure Extent where
  /-- The machine. -/
  machine : UInt64
  /-- The disk. -/
  disk : UInt64
  /-- The first of them. -/
  first : UInt64
  /-- How many there are. -/
  count : UInt64
  /-- 0: they are of the machine's disk.  1: of the one for its firmware's variables. -/
  use : UInt64
  /-- 0 if the machine may write there, 1 if it only reads, 2 if what it writes goes elsewhere
  until it starts again. -/
  access : UInt64
  /-- The first of the sectors that this goes to, or 0. -/
  changes : UInt64
  deriving DecidableEq, Repr

/-- One past the extent's last sector. -/
def Extent.endSector (e : Extent) : Nat := e.first.toNat + e.count.toNat

/-- The sectors that are written if the machine writes in the extent: the first, and one past the
last. -/
def Extent.written (e : Extent) : Nat × Nat :=
  if e.access = 0 then (e.first.toNat, e.endSector)
  else if e.access = 2 then (e.changes.toNat, e.changes.toNat + e.count.toNat) else (0, 0)

/-- A system. -/
structure Manifest where
  /-- The domains. -/
  domains : List Domain
  /-- The images. -/
  images : List Image
  /-- The programs. -/
  programs : List Program
  /-- The virtual machines. -/
  machines : List Machine
  /-- The virtual CPUs of every machine. -/
  vcpus : List Vcpu
  /-- The memory and the devices. -/
  regions : List Region
  /-- Who else may use a region. -/
  shares : List Share
  /-- The interrupts. -/
  interrupts : List Interrupt
  /-- The channels. -/
  channels : List Channel
  /-- The desktop, if there is one. -/
  desktops : List Desktop
  /-- The windows on its screen. -/
  windows : List Window
  /-- The disks. -/
  disks : List Disk
  /-- Whose their sectors are. -/
  extents : List Extent
  deriving DecidableEq, Repr

/-! ## Layout -/

/-- The number that starts a manifest: `ODOMNFT7`. -/
def magic : UInt64 := 0x3754464e4d4f444f

/-- The words in a row of each table. -/
def widths : List Nat := [2, 5, 6, 6, 5, 5, 3, 3, 3, 2, 9, 2, 7]

/-- The most rows each table may have. -/
def limits : List Nat := [32, 64, 64, 32, 128, 256, 256, 256, 256, 1, 32, 8, 128]

/-- The words before the first table. -/
def headerLength : Nat := 14

/-- Word `i` of a manifest, or 0 past its end. -/
def wordAt (words : List UInt64) (i : Nat) : UInt64 := words.getD i 0

/-- The number of rows in table `t`. -/
def rowCount (words : List UInt64) (t : Nat) : Nat := (wordAt words (t + 1)).toNat

/-- The word table `t` starts at; for `t = 13`, one past the last word. -/
def start (words : List UInt64) : Nat → Nat
  | 0 => headerLength
  | t + 1 => start words t + widths.getD t 0 * rowCount words t

/-- The rows of table `t`, each made by `row` from its words. -/
def table {α : Type} (words : List UInt64) (t : Nat) (row : (Nat → UInt64) → α) : List α :=
  (List.range (rowCount words t)).map fun i =>
    row fun k => wordAt words (start words t + widths.getD t 0 * i + k)

/-- Whether the words are laid out as a manifest is. -/
def LaidOut (words : List UInt64) : Prop :=
  wordAt words 0 = magic ∧ (∀ t < 13, rowCount words t ≤ limits.getD t 0) ∧
    start words 13 = words.length

instance (words : List UInt64) : Decidable (LaidOut words) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The tables the words hold. -/
def tables (words : List UInt64) : Manifest where
  domains := table words 0 fun w => ⟨w 0, w 1⟩
  images := table words 1 fun w => ⟨w 0, w 1, w 2, w 3, w 4⟩
  programs := table words 2 fun w => ⟨w 0, w 1, ⟨w 2, w 3, w 4, w 5⟩⟩
  machines := table words 3 fun w => ⟨w 0, w 1, w 2, w 3, w 4, w 5⟩
  vcpus := table words 4 fun w => ⟨w 0, ⟨w 1, w 2, w 3, w 4⟩⟩
  regions := table words 5 fun w => ⟨w 0, w 1, w 2, w 3, w 4⟩
  shares := table words 6 fun w => ⟨w 0, w 1, w 2⟩
  interrupts := table words 7 fun w => ⟨w 0, w 1, w 2⟩
  channels := table words 8 fun w => ⟨w 0, w 1, w 2⟩
  desktops := table words 9 fun w => ⟨w 0, w 1⟩
  windows := table words 10 fun w => ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8⟩
  disks := table words 11 fun w => ⟨w 0, w 1⟩
  extents := table words 12 fun w => ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6⟩

/-! ## Rows

Each table is checked in one pass.  A step takes what the rows before it left
(the lowest number the next row may use, or the budget already given out), and
gives what it leaves in turn.
-/

/-- `rest`, if `p` holds. -/
@[macro_inline] def need (p : Prop) [Decidable p] (r : Refusal) (rest : Except Refusal Nat) :
    Except Refusal Nat :=
  if p then rest else .error r

/-- The label of program `p`, or 0 if there is none. -/
def Manifest.labelOf (m : Manifest) (p : Nat) : UInt64 :=
  match m.programs[p]? with
  | none => 0
  | some q => match m.domains[q.domain.toNat]? with
    | none => 0
    | some d => d.label

/-- The program that answers for an owner: a machine's monitor, or the program
itself. -/
def Manifest.keeper (m : Manifest) (guest owner : UInt64) : Nat :=
  if guest = 1 then
    match m.machines[owner.toNat]? with
    | none => 0
    | some k => k.monitor.toNat
  else owner.toNat

/-- The domain of program `p`, or 0 if there is no such program. -/
def Manifest.domainOf (m : Manifest) (p : Nat) : UInt64 :=
  match m.programs[p]? with
  | none => 0
  | some q => q.domain

/-- The desktop, or programs 0 if there is none. -/
def Manifest.desk (m : Manifest) : Desktop := m.desktops.head?.getD ⟨0, 0⟩

/-- The share of one core's time in thousandths, rounded up. -/
def Run.share (r : Run) : Nat :=
  if r.period.toNat = 0 then 0
  else (r.budget.toNat * 1000 + r.period.toNat - 1) / r.period.toNat

/-- The kernel has the core and the priority. -/
def Run.Placed (r : Run) : Prop := r.core.toNat < 4 ∧ r.priority.toNat < 256

/-- The budget is not empty and fits its period, which is short enough that the
kernel can count it. -/
def Run.Budgeted (r : Run) : Prop :=
  0 < r.budget.toNat ∧ r.budget.toNat ≤ r.period.toNat ∧ r.period.toNat ≤ 2 ^ 54

/-- Whole pages of physical memory, and not none. -/
def Region.Shaped (r : Region) : Prop :=
  r.base.toNat % pageSize = 0 ∧ r.length.toNat % pageSize = 0 ∧ 0 < r.length.toNat ∧
    r.endOffset ≤ 2 ^ 40

/-- The region may be shared: it is marked so, or it is memory of an exposed
machine. -/
def Manifest.Shareable (m : Manifest) (r : Region) : Prop :=
  r.use = 1 ∨ r.use = 0 ∧ r.guest = 1 ∧
    ∃ k, m.machines[r.owner.toNat]? = some k ∧ k.exposed = true

/-- The share carries information only where the labels let it flow. -/
def Share.Permitted (s : Share) (owner user : UInt64) : Prop :=
  flowsTo owner user = true ∧ (s.write = 1 → flowsTo user owner = true)

/-- The channel carries information only where the labels let it flow.  A call
is answered, and the kernel delivers one only between equal labels. -/
def Channel.Permitted (c : Channel) (source target : UInt64) : Prop :=
  if c.signal = 1 then flowsTo source target = true else source = target

/-- The number a share is ordered by. -/
def Share.key (s : Share) : Nat := s.region.toNat * 256 + s.program.toNat

/-- The number a channel is ordered by. -/
def Channel.key (c : Channel) : Nat :=
  (c.source.toNat * 256 + c.target.toNat) * 2 + c.signal.toNat

/-- The characters a name may have, by their ASCII codes: letters, digits and the
hyphen. -/
def Readable (c : Nat) : Prop :=
  48 ≤ c ∧ c ≤ 57 ∨ 65 ≤ c ∧ c ≤ 90 ∨ 97 ≤ c ∧ c ≤ 122 ∨ c = 45

instance (c : Nat) : Decidable (Readable c) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

/-- The name as one number of 16 bytes. -/
def Window.nameNumber (w : Window) : Nat := w.name0.toNat + 2 ^ 64 * w.name1.toNat

/-- The `n` lowest bytes of a number, the lowest first. -/
def bytesOf : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => x % 256 :: bytesOf n (x / 256)

/-- The name as it is shown: the characters before the first zero. -/
def Window.name (w : Window) : List Nat := (bytesOf 16 w.nameNumber).takeWhile (· ≠ 0)

/-- The window has a name: at least one character, each a readable one, and zeros
from the first zero on. -/
def Window.Named (w : Window) : Prop :=
  w.nameNumber ≠ 0 ∧
    ∀ k < 16, Readable (w.nameNumber / 256 ^ k % 256) ∨ w.nameNumber / 256 ^ k = 0

/-- What the window shows reaches the screen, and the keys reach the machine if it
hears them, only where the labels let information flow. -/
def Window.Permitted (w : Window) (machine screen input : UInt64) : Prop :=
  flowsTo machine screen = true ∧ (w.hears = 1 → flowsTo input machine = true)

/-- The size is one that a screen can have. -/
def Window.Sized (w : Window) : Prop :=
  (0 < w.width.toNat ∧ w.width.toNat ≤ 4096) ∧ (0 < w.height.toNat ∧ w.height.toNat ≤ 4096) ∧
    0 < w.slots.toNat ∧ w.slots.toNat ≤ 16

/-- The bytes of one slot: the largest picture, four bytes for each pixel, in whole
pages. -/
def Window.slotLength (w : Window) : Nat :=
  (w.width.toNat * w.height.toNat * 4 + (pageSize - 1)) / pageSize * pageSize

/-- The windows cannot be told apart, or would show the same pictures. -/
def Alike (a b : Window) : Prop :=
  (a.name0 = b.name0 ∧ a.name1 = b.name1 ∧ a.color = b.color) ∨ a.pictures = b.pictures

instance (w : Window) : Decidable w.Named := inferInstanceAs (Decidable (_ ∧ _))

instance (w : Window) (a b c : UInt64) : Decidable (w.Permitted a b c) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (w : Window) : Decidable w.Sized :=
  inferInstanceAs (Decidable ((_ ∧ _) ∧ (_ ∧ _) ∧ _ ∧ _))

instance (a b : Window) : Decidable (Alike a b) := inferInstanceAs (Decidable ((_ ∧ _ ∧ _) ∨ _))

instance (r : Run) : Decidable r.Placed := inferInstanceAs (Decidable (_ ∧ _))

instance (r : Run) : Decidable r.Budgeted := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance (r : Region) : Decidable r.Shaped := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

instance (s : Share) (a b : UInt64) : Decidable (s.Permitted a b) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (c : Channel) (a b : UInt64) : Decidable (c.Permitted a b) :=
  by unfold Channel.Permitted; infer_instance

instance (m : Manifest) (r : Region) : Decidable (m.Shareable r) :=
  match h : m.machines[r.owner.toNat]? with
  | none => decidable_of_iff (r.use = 1) (by simp [Manifest.Shareable, h])
  | some k => decidable_of_iff (r.use = 1 ∨ r.use = 0 ∧ r.guest = 1 ∧ k.exposed = true)
      (by simp [Manifest.Shareable, h])

/-- One domain. -/
def Manifest.domain (m : Manifest) (_ : Nat) (d : Domain) : Except Refusal Nat :=
  need (d.label.toNat < 4) .label <|
  need (d.reach.toNat < 2 ^ m.domains.length) .noSuchDomain <| .ok 0

/-- One domain against another, which is domain `b.2`. -/
def flow (_ : Nat) (x : Domain × Domain × Nat) : Except Refusal Nat :=
  need (x.1.reaches x.2.2 = true → flowsTo x.1.label x.2.1.label = true) .forbiddenFlow <|
  need (flowsTo x.1.label x.2.1.label = true → x.1.reaches x.2.2 = true) .undeclaredFlow <| .ok 0

/-- Every domain with every domain and its position. -/
def Manifest.pairs (m : Manifest) : List (Domain × Domain × Nat) :=
  m.domains.flatMap fun a => m.domains.zipIdx.map fun b => (a, b)

/-- One image. -/
def image (lowest : Nat) (i : Image) : Except Refusal Nat :=
  need (i.item.toNat < 256 ∧ lowest ≤ i.item.toNat) .imageItem <| .ok (i.item.toNat + 1)

/-- The thousandths of a core given out, in `used`, which has 16 bits for each. -/
def usedOn (used core : Nat) : Nat := used / 65536 ^ core % 65536

/-- What something is given to run with, after what `used` says of every core. -/
def run (used : Nat) (r : Run) : Except Refusal Nat :=
  need r.Placed .placement <| need r.Budgeted .budget <|
  need (usedOn used r.core.toNat + r.share ≤ 1000) .overcommitted <|
  .ok (used + r.share * 65536 ^ r.core.toNat)

/-- One program. -/
def Manifest.program (m : Manifest) (used : Nat) (p : Program) : Except Refusal Nat :=
  need (p.domain.toNat < m.domains.length) .noSuchDomain <|
  need (p.image.toNat < m.images.length) .noSuchImage <| run used p.run

/-- One machine. -/
def Manifest.machine (m : Manifest) (lowest : Nat) (k : Machine) : Except Refusal Nat :=
  need (k.monitor.toNat < m.programs.length) .noSuchProgram <|
  need (lowest ≤ k.monitor.toNat) .monitorShared <|
  need (k.image.toNat < m.images.length ∧ k.initramfs.toNat ≤ m.images.length ∧
    k.commandLine.toNat ≤ m.images.length) .noSuchImage <|
  need (k.flags.toNat < 2048) .field <|
  need (k.address.toNat < 2 ^ 48 ∧ k.address.toNat % 2 = 0) .address <|
  .ok (k.monitor.toNat + 1)

/-- One virtual CPU. -/
def Manifest.vcpu (m : Manifest) (used : Nat) (v : Vcpu) : Except Refusal Nat :=
  need (v.machine.toNat < m.machines.length) .noSuchMachine <| run used v.run

/-- The owner is there. -/
def Manifest.Owned (m : Manifest) (guest owner : UInt64) : Prop :=
  guest.toNat < 2 ∧ (guest = 0 → owner.toNat < m.programs.length) ∧
    (guest = 1 → owner.toNat < m.machines.length)

/-- An owner, then the rest of its row. -/
def Manifest.owned (m : Manifest) (guest owner : UInt64) (rest : Except Refusal Nat) :
    Except Refusal Nat :=
  need (guest.toNat < 2) .field <|
  need (guest = 0 → owner.toNat < m.programs.length) .noSuchProgram <|
  need (guest = 1 → owner.toNat < m.machines.length) .noSuchMachine rest

/-- One region. -/
def Manifest.region (m : Manifest) (lowest : Nat) (r : Region) : Except Refusal Nat :=
  need (r.use.toNat < 4) .field <| m.owned r.guest r.owner <|
  need r.Shaped .regionShape <| need (lowest ≤ r.base.toNat) .regionOverlap <|
  need (r.use = 3 → r.guest = 0) .busMaster <| .ok r.endOffset

/-- One share. -/
def Manifest.share (m : Manifest) (lowest : Nat) (s : Share) : Except Refusal Nat :=
  need (s.program.toNat < m.programs.length) .noSuchProgram <|
  need (s.write.toNat < 2) .field <|
  match m.regions[s.region.toNat]? with
  | none => .error .noSuchRegion
  | some r =>
    need (lowest ≤ s.key) .repeated <| need (m.Shareable r) .notShareable <|
    need (s.Permitted (m.labelOf (m.keeper r.guest r.owner)) (m.labelOf s.program.toNat))
      .shareAgainstFlow <| .ok (s.key + 1)

/-- One interrupt. -/
def Manifest.interrupt (m : Manifest) (lowest : Nat) (i : Interrupt) : Except Refusal Nat :=
  need (32 ≤ i.number.toNat ∧ i.number.toNat < 512) .interruptNumber <|
  need (lowest ≤ i.number.toNat) .interruptShared <|
  m.owned i.guest i.owner <| .ok (i.number.toNat + 1)

/-- One channel. -/
def Manifest.channel (m : Manifest) (lowest : Nat) (c : Channel) : Except Refusal Nat :=
  need (c.source.toNat < m.programs.length ∧ c.target.toNat < m.programs.length)
    .noSuchProgram <|
  need (c.signal.toNat < 2) .field <| need (c.source ≠ c.target) .channelToItself <|
  need (lowest ≤ c.key) .repeated <|
  need (c.Permitted (m.labelOf c.source.toNat) (m.labelOf c.target.toNat))
    .channelAgainstFlow <| .ok (c.key + 1)

/-- The desktop. -/
def Manifest.desktop (m : Manifest) (_ : Nat) (d : Desktop) : Except Refusal Nat :=
  need (d.screen.toNat < m.programs.length ∧ d.input.toNat < m.programs.length)
    .noSuchProgram <|
  need (d.screen ≠ d.input) .oneService <| .ok 0

/-- One window: whose it is, and how it looks. -/
def Manifest.window (m : Manifest) (lowest : Nat) (w : Window) : Except Refusal Nat :=
  need (w.machine.toNat < m.machines.length) .noSuchMachine <|
  need (lowest ≤ w.machine.toNat) .repeated <|
  need (m.desktops ≠ []) .noDesktop <| need w.Named .windowName <|
  need (w.color.toNat < 2 ^ 24 ∧ w.hears.toNat < 2) .field <|
  need (w.Permitted (m.labelOf (m.keeper 1 w.machine)) (m.labelOf m.desk.screen.toNat)
    (m.labelOf m.desk.input.toNat)) .windowAgainstFlow <| .ok (w.machine.toNat + 1)

/-- The region is for pictures of this window: it may be shared, and a program of
the machine's domain holds it. -/
def Manifest.Pictures (m : Manifest) (w : Window) (r : Region) : Prop :=
  r.use = 1 ∧ r.guest = 0 ∧
    m.domainOf r.owner.toNat = m.domainOf (m.keeper 1 w.machine)

instance (m : Manifest) (w : Window) (r : Region) : Decidable (m.Pictures w r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The pictures of one window. -/
def Manifest.pictures (m : Manifest) (_ : Nat) (w : Window) : Except Refusal Nat :=
  match m.regions[w.pictures.toNat]? with
  | none => .error .noSuchRegion
  | some r =>
    need (m.Pictures w r) .pictureRegion <| need w.Sized .windowSize <|
    need (w.slotLength * w.slots.toNat ≤ r.length.toNat) .pictureRoom <| .ok 0

/-- One window against a later one. -/
def alike (_ : Nat) (x : Window × Window) : Except Refusal Nat :=
  need (¬ Alike x.1 x.2) .windowsAlike <| .ok 0

/-- Every row with every later one. -/
def laterPairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (x, ·) ++ laterPairs xs

/-- One machine against a later one. -/
def apart (_ : Nat) (x : Machine × Machine) : Except Refusal Nat :=
  need (x.1.address ≠ 0 → x.1.address ≠ x.2.address) .addressShared <| .ok 0

/-- The most sectors of a disk, whose bytes are then fewer than 2^64. -/
def mostSectors : Nat := 2 ^ 54

/-- One disk. -/
def Manifest.disk (m : Manifest) (_ : Nat) (d : Disk) : Except Refusal Nat :=
  need (d.server.toNat < m.programs.length) .noSuchProgram <|
  need (0 < d.sectors.toNat ∧ d.sectors.toNat ≤ mostSectors) .diskSize <| .ok 0

/-- The extent is some sectors of a disk that has so many, and so is what is written. -/
def Extent.Within (e : Extent) (sectors : Nat) : Prop :=
  0 < e.count.toNat ∧ e.endSector ≤ sectors ∧ e.written.2 ≤ sectors

/-- What the extent says of writing has a meaning. -/
def Extent.Meant (e : Extent) : Prop := e.access.toNat ≤ 2 ∧ (e.access ≠ 2 → e.changes = 0)

/-- No sector is in both ranges, of which each is its first and one past its last. -/
def Disjoint (a b : Nat × Nat) : Prop := a.2 ≤ b.1 ∨ b.2 ≤ a.1

/-- What is written elsewhere does not change the extent. -/
def Extent.Kept (e : Extent) : Prop :=
  e.access = 2 → Disjoint e.written (e.first.toNat, e.endSector)

/-- The fewest sectors of an extent for variables: 1 MiB. -/
def variablesSectors : Nat := 2048

/-- The extent says which disk of its machine it is of, and has room for variables if it is of
theirs. -/
def Extent.Roomy (e : Extent) : Prop := e.use = 1 → variablesSectors ≤ e.count.toNat

/-- Information may flow both ways between a machine and what serves its disk. -/
def Served (machine server : UInt64) : Prop :=
  flowsTo machine server = true ∧ flowsTo server machine = true

instance (e : Extent) (n : Nat) : Decidable (e.Within n) := inferInstanceAs (Decidable (_ ∧ _))

instance (e : Extent) : Decidable e.Meant := inferInstanceAs (Decidable (_ ∧ _))

instance (a b : Nat × Nat) : Decidable (Disjoint a b) := inferInstanceAs (Decidable (_ ∨ _))

instance (e : Extent) : Decidable e.Kept := inferInstanceAs (Decidable (_ → _))

instance (e : Extent) : Decidable e.Roomy := inferInstanceAs (Decidable (_ → _))

instance (a b : UInt64) : Decidable (Served a b) := inferInstanceAs (Decidable (_ ∧ _))

/-- One extent. -/
def Manifest.extent (m : Manifest) (_ : Nat) (e : Extent) : Except Refusal Nat :=
  need (e.machine.toNat < m.machines.length) .noSuchMachine <|
  need (e.use.toNat < 2) .field <| need e.Roomy .variablesSize <|
  match m.disks[e.disk.toNat]? with
  | none => .error .noSuchDisk
  | some d =>
    need e.Meant .field <|
    need (e.Within d.sectors.toNat) .extentRange <|
    need e.Kept .sectorsShared <|
    need (Served (m.labelOf (m.keeper 1 e.machine)) (m.labelOf d.server.toNat))
      .diskAgainstFlow <| .ok 0

/-- No sector that is written for one of them is read or written for the other. -/
def Extent.Apart (a b : Extent) : Prop :=
  a.disk = b.disk → Disjoint a.written (b.first.toNat, b.endSector) ∧
    Disjoint a.written b.written ∧ Disjoint b.written (a.first.toNat, a.endSector)

instance (a b : Extent) : Decidable (a.Apart b) := inferInstanceAs (Decidable (_ → _))

/-- One extent against a later one. -/
def separate (_ : Nat) (x : Extent × Extent) : Except Refusal Nat :=
  need (x.1.machine = x.2.machine → x.1.use = x.2.use → x.1.disk = x.2.disk) .twoDisks <|
  need (x.1.Apart x.2) .sectorsShared <| .ok 0

/-- The extents of machine `i` for its disk if `use` is 0, and for its firmware's variables if it is
1, in their order. -/
def Manifest.extentsOf (m : Manifest) (i : Nat) (use : UInt64) : List Extent :=
  m.extents.filter fun e => e.machine.toNat == i && e.use == use

/-- One machine has a disk if and only if it has an extent for it, and so with the disk for
variables. -/
def Manifest.stored (m : Manifest) (_ : Nat) (x : Machine × Nat) : Except Refusal Nat :=
  need (x.1.disk = true ↔ 0 < (m.extentsOf x.2 0).length) .diskMissing <|
  need (x.1.variables = true ↔ 0 < (m.extentsOf x.2 1).length) .diskMissing <| .ok 0

/-- The most virtual CPUs of a machine. -/
def mostProcessors : Nat := 4

/-- One virtual CPU, when those of machine `i` are counted. -/
def tally (i count : Nat) (v : Vcpu) : Except Refusal Nat :=
  if v.machine.toNat = i then need (count < mostProcessors) .processors <| .ok (count + 1)
  else .ok count

/-- The length of the region that holds the pictures of machine `i`'s window, or 0 if it
has no window. -/
def Manifest.picturesOf (m : Manifest) (i : Nat) : UInt64 :=
  match m.windows.find? (·.machine.toNat == i) with
  | none => 0
  | some w => match m.regions[w.pictures.toNat]? with
    | none => 0
    | some r => r.length

/-- The most RAM of a machine: a guest's addresses have 39 bits. -/
def mostRam : Nat := 2 ^ 39 - Board.ramBase

/-- The region is part of machine `i`'s RAM. -/
def Region.IsRamOf (r : Region) (i : Nat) : Prop :=
  r.guest = 1 ∧ r.owner.toNat = i ∧ r.use.toNat < 2

/-- How far a common pool is from where RAM begins: it is after the pool for variables, if the
machine has one. -/
def Machine.commonPlace (k : Machine) : Nat := if k.variables then Board.variablesPoolSize else 0

/-- So many bytes, `offset` bytes from where RAM begins, are the pool that the devices of a
machine have in common.  It has some, and no window. -/
def Machine.CommonPool (k : Machine) (pictures : UInt64) (offset length : Nat) : Prop :=
  offset = k.commonPlace ∧ k.served = true ∧ pictures = 0 ∧ length ≤ Board.mostCommon

/-- They are the pool of one device that the machine has.  That of its window has room for every
picture that is kept of it. -/
def Machine.OwnPool (k : Machine) (pictures : UInt64) (offset length : Nat) : Prop :=
  (offset = 0 ∧ k.disk = true ∧ length = Board.poolSize) ∨
  (offset = Board.poolSize ∧ k.network = true ∧ length = Board.networkPoolSize) ∨
  (offset = Board.terminalPlace ∧ k.terminal = true ∧ length = Board.terminalPoolSize) ∨
  (offset = Board.entropyPlace ∧ k.entropy = true ∧ length = Board.entropyPoolSize) ∨
  (offset = Board.socketPlace ∧ k.sockets = true ∧ length = Board.socketPoolSize) ∨
  (offset = Board.windowPlace ∧ pictures ≠ 0 ∧
    pictures.toNat ≤ length ∧ length % 0x200000 = 0 ∧ length ≤ 0x40000000)

/-- They are the pool of the disk for the firmware's variables, which no other device ever shares. -/
def Machine.VariablesPool (k : Machine) (offset length : Nat) : Prop :=
  offset = (if k.common then 0 else Board.variablesPlace) ∧ k.variables = true ∧
    length = Board.variablesPoolSize

/-- They are a pool that the machine is to have. -/
def Machine.Pool (k : Machine) (pictures : UInt64) (offset length : Nat) : Prop :=
  k.VariablesPool offset length ∨
  if k.common then k.CommonPool pictures offset length else k.OwnPool pictures offset length

/-- Nothing begins at `place` in the `length` bytes from `offset` on. -/
def Without (place offset length : Nat) : Prop := place < offset ∨ offset + length ≤ place

/-- No pool that the machine is to have begins in these bytes. -/
def Machine.Private (k : Machine) (pictures : UInt64) (offset length : Nat) : Prop :=
  if k.common then k.commonPlace < offset
  else (k.disk = true → 0 < offset) ∧
    (k.network = true → Without Board.poolSize offset length) ∧
    (k.terminal = true → Without Board.terminalPlace offset length) ∧
    (k.entropy = true → Without Board.entropyPlace offset length) ∧
    (k.sockets = true → Without Board.socketPlace offset length) ∧
    (k.variables = true → Without Board.variablesPlace offset length) ∧
    (pictures ≠ 0 → Without Board.windowPlace offset length)

/-- So many bytes are enough RAM: some, and more than what comes before the last pool. -/
def Machine.Enough (k : Machine) (pictures : UInt64) (size : Nat) : Prop :=
  0 < size ∧ (k.common = true → k.commonPlace < size) ∧
    (k.common = false → k.served = true ∨ pictures ≠ 0 ∨ k.variables = true →
      Board.windowPlace < size)

instance (r : Region) (i : Nat) : Decidable (r.IsRamOf i) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance (k : Machine) (p : UInt64) (o l : Nat) : Decidable (k.CommonPool p o l) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

instance (k : Machine) (o l : Nat) : Decidable (k.VariablesPool o l) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance (k : Machine) (p : UInt64) (o l : Nat) : Decidable (k.OwnPool p o l) :=
  inferInstanceAs (Decidable ((_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _) ∨
    (_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _ ∧ _ ∧ _)))

instance (place o l : Nat) : Decidable (Without place o l) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance (k : Machine) (p : UInt64) (o l : Nat) : Decidable (k.Pool p o l) := by
  unfold Machine.Pool; infer_instance

instance (k : Machine) (p : UInt64) (o l : Nat) : Decidable (k.Private p o l) := by
  unfold Machine.Private; infer_instance

instance (k : Machine) (p : UInt64) (s : Nat) : Decidable (k.Enough p s) :=
  inferInstanceAs (Decidable (_ ∧ (_ → _) ∧ (_ → _ → _)))

/-- One region, when the RAM of machine `i` is put together.  `offset` is what there is of
it already. -/
def piece (k : Machine) (i : Nat) (pictures : UInt64) (offset : Nat) (r : Region) :
    Except Refusal Nat :=
  if r.IsRamOf i then
    need (offset + r.length.toNat ≤ mostRam) .ramSize <|
    need (r.use = 1 → k.Pool pictures offset r.length.toNat) .pool <|
    need (r.use = 0 → k.Private pictures offset r.length.toNat) .poolMissing <|
    .ok (offset + r.length.toNat)
  else .ok offset

/-- One machine as its guest finds it: its virtual CPUs and its RAM. -/
def Manifest.guest (m : Manifest) (_ : Nat) (x : Machine × Nat) : Except Refusal Nat := do
  let count ← m.vcpus.foldlM (tally x.2) 0
  let _ ← need (0 < count) .processors <| .ok 0
  let size ← m.regions.foldlM (piece x.1 x.2 (m.picturesOf x.2)) 0
  need (x.1.Enough (m.picturesOf x.2) size) .ramSize <| .ok 0

/-- Checks every table in turn.  The answer is the first refusal, or the budget
given out. -/
def Manifest.check (m : Manifest) : Except Refusal Nat := do
  let _ ← m.domains.foldlM m.domain 0
  let _ ← m.pairs.foldlM flow 0
  let _ ← m.images.foldlM image 0
  let used ← m.programs.foldlM m.program 0
  let _ ← m.machines.foldlM m.machine 0
  let used ← m.vcpus.foldlM m.vcpu used
  let _ ← m.regions.foldlM m.region 0
  let _ ← m.shares.foldlM m.share 0
  let _ ← m.interrupts.foldlM m.interrupt 0
  let _ ← m.channels.foldlM m.channel 0
  let _ ← m.desktops.foldlM m.desktop 0
  let _ ← m.windows.foldlM m.window 0
  let _ ← m.windows.foldlM m.pictures 0
  let _ ← (laterPairs m.windows).foldlM alike 0
  let _ ← (laterPairs m.machines).foldlM apart 0
  let _ ← m.machines.zipIdx.foldlM m.guest 0
  let _ ← m.disks.foldlM m.disk 0
  let _ ← m.extents.foldlM m.extent 0
  let _ ← (laterPairs m.extents).foldlM separate 0
  let _ ← m.machines.zipIdx.foldlM m.stored 0
  return used

/-- Reads a manifest, or refuses it. -/
def read (words : List UInt64) : Except Refusal Manifest :=
  if LaidOut words then (tables words).check.map fun _ => tables words
  else .error .layout

/-! ## Which manifests are well formed -/

/-- The regions that are machine `i`'s RAM, in their order. -/
def Manifest.ramOf (m : Manifest) (i : Nat) : List Region :=
  m.regions.filter fun r => decide (r.IsRamOf i)

/-- How many bytes some regions have. -/
def lengthOf (regions : List Region) : Nat := (regions.map (·.length.toNat)).sum

/-- How many virtual CPUs machine `i` has. -/
def Manifest.processorsOf (m : Manifest) (i : Nat) : Nat :=
  (m.vcpus.filter (·.machine.toNat == i)).length

/-- Machine `i`'s RAM is what its guest is to find: enough and not too much, each region
that may be shared is the pool of a device it has, and no pool begins in another. -/
def Manifest.RamFits (m : Manifest) (i : Nat) (k : Machine) : Prop :=
  lengthOf (m.ramOf i) ≤ mostRam ∧ k.Enough (m.picturesOf i) (lengthOf (m.ramOf i)) ∧
    ∀ before r after, m.ramOf i = before ++ r :: after →
      (r.use = 1 → k.Pool (m.picturesOf i) (lengthOf before) r.length.toNat) ∧
      (r.use = 0 → k.Private (m.picturesOf i) (lengthOf before) r.length.toNat)

/-- Everything a manifest must be. -/
structure Manifest.WellFormed (m : Manifest) : Prop where
  /-- The kernel has every label, and no domain reaches one that is not there. -/
  labels : ∀ d ∈ m.domains, d.label.toNat < 4 ∧ d.reach.toNat < 2 ^ m.domains.length
  /-- The declared flows are the ones the labels permit. -/
  flows : ∀ a ∈ m.domains, ∀ (j : Nat) (b : Domain), m.domains[j]? = some b →
    (a.reaches j = true ↔ flowsTo a.label b.label = true)
  /-- Every image is an item of a bundle. -/
  items : ∀ i ∈ m.images, i.item.toNat < 256
  /-- No item is listed twice. -/
  itemsOnce : m.images.Pairwise fun a b => a.item.toNat < b.item.toNat
  /-- Every program has a domain and an image, and can run. -/
  programs : ∀ p ∈ m.programs, p.domain.toNat < m.domains.length ∧
    p.image.toNat < m.images.length ∧ p.run.Placed ∧ p.run.Budgeted
  /-- Every machine has a monitor and images, and a network address that is no group's. -/
  machines : ∀ k ∈ m.machines, k.monitor.toNat < m.programs.length ∧
    (k.image.toNat < m.images.length ∧ k.initramfs.toNat ≤ m.images.length ∧
      k.commandLine.toNat ≤ m.images.length) ∧ k.flags.toNat < 2048 ∧
    k.address.toNat < 2 ^ 48 ∧ k.address.toNat % 2 = 0
  /-- No program monitors two machines. -/
  monitorsOnce : m.machines.Pairwise fun a b => a.monitor.toNat < b.monitor.toNat
  /-- Every virtual CPU has a machine and can run. -/
  vcpus : ∀ v ∈ m.vcpus, v.machine.toNat < m.machines.length ∧ v.run.Placed ∧ v.run.Budgeted
  /-- Each core's budgets fit in it. -/
  admitted : ∀ core : UInt64,
    ((m.programs.filter (·.run.core == core)).map (·.run.share)).sum +
      ((m.vcpus.filter (·.run.core == core)).map (·.run.share)).sum ≤ 1000
  /-- Every region has an owner and is made of pages. -/
  regions : ∀ r ∈ m.regions, r.use.toNat < 4 ∧ m.Owned r.guest r.owner ∧ r.Shaped
  /-- No machine is given a device that masters the bus. -/
  busMasters : ∀ r ∈ m.regions, r.use = 3 → r.guest = 0
  /-- Each region ends before the next one starts. -/
  disjoint : m.regions.Pairwise fun a b => a.endOffset ≤ b.base.toNat
  /-- Every share is of a shareable region, and carries information only where a
  flow is permitted. -/
  shares : ∀ s ∈ m.shares, s.program.toNat < m.programs.length ∧ s.write.toNat < 2 ∧
    ∃ r, m.regions[s.region.toNat]? = some r ∧ m.Shareable r ∧
      s.Permitted (m.labelOf (m.keeper r.guest r.owner)) (m.labelOf s.program.toNat)
  /-- No share is repeated. -/
  sharesOnce : m.shares.Pairwise fun a b => a.key < b.key
  /-- Every interrupt is a peripheral's and has an owner. -/
  interrupts : ∀ i ∈ m.interrupts, 32 ≤ i.number.toNat ∧ i.number.toNat < 512 ∧
    m.Owned i.guest i.owner
  /-- No interrupt has two owners. -/
  interruptsOnce : m.interrupts.Pairwise fun a b => a.number.toNat < b.number.toNat
  /-- Every channel joins two programs, and carries information only where a flow
  is permitted. -/
  channels : ∀ c ∈ m.channels, c.source.toNat < m.programs.length ∧
    c.target.toNat < m.programs.length ∧ c.signal.toNat < 2 ∧ c.source ≠ c.target ∧
    c.Permitted (m.labelOf c.source.toNat) (m.labelOf c.target.toNat)
  /-- No channel is repeated. -/
  channelsOnce : m.channels.Pairwise fun a b => a.key < b.key
  /-- The screen and the seat are two programs' work. -/
  desktops : ∀ d ∈ m.desktops, d.screen.toNat < m.programs.length ∧
    d.input.toNat < m.programs.length ∧ d.screen ≠ d.input
  /-- Every window is a machine's and has a name and a color, there is a screen for
  it, and it carries information only where a flow is permitted. -/
  windows : ∀ w ∈ m.windows, w.machine.toNat < m.machines.length ∧ m.desktops ≠ [] ∧
    w.Named ∧ w.color.toNat < 2 ^ 24 ∧ w.hears.toNat < 2 ∧
    w.Permitted (m.labelOf (m.keeper 1 w.machine)) (m.labelOf m.desk.screen.toNat)
      (m.labelOf m.desk.input.toNat)
  /-- No machine has two windows. -/
  windowsOnce : m.windows.Pairwise fun a b => a.machine.toNat < b.machine.toNat
  /-- Every window's pictures fit in a region of the machine's own side. -/
  pictures : ∀ w ∈ m.windows, ∃ r, m.regions[w.pictures.toNat]? = some r ∧ m.Pictures w r ∧
    w.Sized ∧ w.slotLength * w.slots.toNat ≤ r.length.toNat
  /-- No two windows look alike or show the same pictures. -/
  windowsApart : m.windows.Pairwise fun a b => ¬ Alike a b
  /-- No two machines have one network address. -/
  addressesOnce : m.machines.Pairwise fun a b => a.address ≠ 0 → a.address ≠ b.address
  /-- Every machine has a virtual CPU, and not too many. -/
  processors : ∀ (i : Nat) (k : Machine), m.machines[i]? = some k →
    0 < m.processorsOf i ∧ m.processorsOf i ≤ mostProcessors
  /-- Every machine's RAM is what its guest is to find. -/
  ram : ∀ (i : Nat) (k : Machine), m.machines[i]? = some k → m.RamFits i k
  /-- Every disk has a server and sectors. -/
  disks : ∀ d ∈ m.disks, d.server.toNat < m.programs.length ∧
    0 < d.sectors.toNat ∧ d.sectors.toNat ≤ mostSectors
  /-- Every extent is a machine's and some sectors of a disk, those for variables are enough, and information may flow both ways
  between the machine and the disk's server. -/
  extents : ∀ e ∈ m.extents, e.machine.toNat < m.machines.length ∧ e.use.toNat < 2 ∧ e.Roomy ∧
    ∃ d, m.disks[e.disk.toNat]? = some d ∧ e.Within d.sectors.toNat ∧ e.Meant ∧ e.Kept ∧
      Served (m.labelOf (m.keeper 1 e.machine)) (m.labelOf d.server.toNat)
  /-- No disk of a machine has extents of two. -/
  oneDisk : m.extents.Pairwise fun a b => a.machine = b.machine → a.use = b.use → a.disk = b.disk
  /-- No sector that is written for one extent is in another or written for it. -/
  extentsApart : m.extents.Pairwise Extent.Apart
  /-- The machines that have a disk are those that have an extent for it, and so with the disk for
  variables. -/
  stored : ∀ (i : Nat) (k : Machine), m.machines[i]? = some k →
    (k.disk = true ↔ 0 < (m.extentsOf i 0).length) ∧
      (k.variables = true ↔ 0 < (m.extentsOf i 1).length)

/-! ## The checks accept exactly the well-formed manifests -/

/-- No core of `used` has more than its time, and there are only four. -/
def Kept (used : Nat) : Prop :=
  used < 2 ^ 64 ∧ ∀ core < 4, usedOn used core ≤ 1000

/-! ## What a well-formed manifest gives -/

/-- Something a program may do. -/
inductive Authority where
  /-- Read a region, and write it if `write`. -/
  | region (index : Nat) (write : Bool)
  /-- Take an interrupt. -/
  | interrupt (number : Nat)
  /-- Run a machine's virtual CPUs. -/
  | machine (index : Nat)
  /-- Call a program and wait for its answer. -/
  | call (target : Nat)
  /-- Take calls from a program, and answer them. -/
  | answer (source : Nat)
  /-- Signal a program. -/
  | signal (target : Nat)
  /-- Take signals from a program. -/
  | await (source : Nat)
  deriving DecidableEq, Repr

/-- **The policy**: the authority the manifest gives program `p`, and all of it.
A machine's memory, devices and interrupts are its monitor's to hand on. -/
def policyOf (m : Manifest) (p : Nat) : List Authority :=
  (m.regions.zipIdx.filterMap fun (r, i) =>
    if m.keeper r.guest r.owner = p then some (.region i true) else none) ++
  (m.shares.filterMap fun s =>
    if s.program.toNat = p then some (.region s.region.toNat (s.write == 1)) else none) ++
  (m.interrupts.filterMap fun i =>
    if m.keeper i.guest i.owner = p then some (.interrupt i.number.toNat) else none) ++
  (m.machines.zipIdx.filterMap fun (k, i) =>
    if k.monitor.toNat = p then some (.machine i) else none) ++
  (m.channels.filterMap fun c =>
    if c.source.toNat = p then
      some (if c.signal = 1 then .signal c.target.toNat else .call c.target.toNat)
    else none) ++
  (m.channels.filterMap fun c =>
    if c.target.toNat = p then
      some (if c.signal = 1 then .await c.source.toNat else .answer c.source.toNat)
    else none)

end Odo.Spec.Manifest
