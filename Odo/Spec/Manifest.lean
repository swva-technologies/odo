-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Prelude

/-!
# The manifest: specification

The manifest names everything in a system and who may use it: the programs, the
virtual machines, the memory, devices and interrupts each one has, and the
channels between them.  The initialiser reads it from the boot bundle and hands
out exactly the authority it describes.

It is a sequence of 64-bit little-endian words.  Ten words start it: the magic
number `ODOMNFT1` and the number of rows in each table.  The tables follow in
the same order, with nothing between them or after them.

| Table | Words of a row |
|---|---|
| domains | label, reach |
| images | bundle item, four words of SHA-256 |
| programs | domain, image, core, priority, budget, period |
| machines | monitor, image, flags |
| vcpus | machine, core, priority, budget, period |
| regions | base, length, use, guest, owner |
| shares | region, program, write |
| interrupts | number, guest, owner |
| channels | from, to, signal |

A row names another by its position in that row's table.  `guest` is 1 if the
owner is a machine and 0 if it is a program.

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
  /-- A share, or a channel, is repeated or out of order. -/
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
  /-- Bit 0: debugged from outside (decision D22).  Bit 1: exposed, so that all
  its memory may be shared (decision D10). -/
  flags : UInt64
  deriving DecidableEq, Repr

/-- Whether all the machine's memory may be shared. -/
def Machine.exposed (k : Machine) : Bool := k.flags &&& 2 == 2

/-- Whether the machine is debugged from outside. -/
def Machine.debugged (k : Machine) : Bool := k.flags &&& 1 == 1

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
  deriving DecidableEq, Repr

/-! ## Layout -/

/-- The number that starts a manifest: `ODOMNFT1`. -/
def magic : UInt64 := 0x3154464e4d4f444f

/-- The words in a row of each table. -/
def widths : List Nat := [2, 5, 6, 3, 5, 5, 3, 3, 3]

/-- The most rows each table may have. -/
def limits : List Nat := [32, 64, 64, 32, 128, 256, 256, 256, 256]

/-- The words before the first table. -/
def headerLength : Nat := 10

/-- Word `i` of a manifest, or 0 past its end. -/
def wordAt (words : List UInt64) (i : Nat) : UInt64 := words.getD i 0

/-- The number of rows in table `t`. -/
def rowCount (words : List UInt64) (t : Nat) : Nat := (wordAt words (t + 1)).toNat

/-- The word table `t` starts at; for `t = 9`, one past the last word. -/
def start (words : List UInt64) : Nat → Nat
  | 0 => headerLength
  | t + 1 => start words t + widths.getD t 0 * rowCount words t

/-- The rows of table `t`, each made by `row` from its words. -/
def table {α : Type} (words : List UInt64) (t : Nat) (row : (Nat → UInt64) → α) : List α :=
  (List.range (rowCount words t)).map fun i =>
    row fun k => wordAt words (start words t + widths.getD t 0 * i + k)

/-- Whether the words are laid out as a manifest is. -/
def LaidOut (words : List UInt64) : Prop :=
  wordAt words 0 = magic ∧ (∀ t < 9, rowCount words t ≤ limits.getD t 0) ∧
    start words 9 = words.length

instance (words : List UInt64) : Decidable (LaidOut words) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The tables the words hold. -/
def tables (words : List UInt64) : Manifest where
  domains := table words 0 fun w => ⟨w 0, w 1⟩
  images := table words 1 fun w => ⟨w 0, w 1, w 2, w 3, w 4⟩
  programs := table words 2 fun w => ⟨w 0, w 1, ⟨w 2, w 3, w 4, w 5⟩⟩
  machines := table words 3 fun w => ⟨w 0, w 1, w 2⟩
  vcpus := table words 4 fun w => ⟨w 0, ⟨w 1, w 2, w 3, w 4⟩⟩
  regions := table words 5 fun w => ⟨w 0, w 1, w 2, w 3, w 4⟩
  shares := table words 6 fun w => ⟨w 0, w 1, w 2⟩
  interrupts := table words 7 fun w => ⟨w 0, w 1, w 2⟩
  channels := table words 8 fun w => ⟨w 0, w 1, w 2⟩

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
  need (k.image.toNat < m.images.length) .noSuchImage <|
  need (k.flags.toNat < 4) .field <| .ok (k.monitor.toNat + 1)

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
  return used

/-- Reads a manifest, or refuses it. -/
def read (words : List UInt64) : Except Refusal Manifest :=
  if LaidOut words then (tables words).check.map fun _ => tables words
  else .error .layout

/-! ## Which manifests are well formed -/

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
  /-- Every machine has a monitor and an image. -/
  machines : ∀ k ∈ m.machines, k.monitor.toNat < m.programs.length ∧
    k.image.toNat < m.images.length ∧ k.flags.toNat < 4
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

/-! ## The checks accept exactly the well-formed manifests -/

/-- `need` accepts what satisfies the condition and the rest. -/
theorem need_eq_ok {p : Prop} [Decidable p] {r : Refusal} {rest : Except Refusal Nat} {n : Nat} :
    need p r rest = .ok n ↔ p ∧ rest = .ok n := by
  unfold need; split <;> simp_all

/-- A sequence of checks passes when each does. -/
theorem bind_eq_ok {α β : Type} {x : Except Refusal α} {f : α → Except Refusal β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

/-- A pass that leaves nothing to the next row accepts every row by itself. -/
theorem pass_each {α : Type} {step : Nat → α → Except Refusal Nat} {P : α → Prop}
    (hs : ∀ c x n, step c x = .ok n ↔ P x ∧ n = 0) (xs : List α) (c : Nat) :
    (∃ n, xs.foldlM step c = .ok n) ↔ ∀ x ∈ xs, P x := by
  induction xs generalizing c with
  | nil => simp [pure, Except.pure]
  | cons x xs ih =>
    simp only [List.foldlM_cons, bind_eq_ok, hs, List.forall_mem_cons, ← ih 0]
    constructor
    · rintro ⟨n, a, ⟨hp, rfl⟩, h⟩; exact ⟨hp, n, h⟩
    · rintro ⟨hp, n, h⟩; exact ⟨n, 0, ⟨hp, rfl⟩, h⟩

/-- A pass that leaves a bound to the next row accepts rows in order. -/
theorem pass_ordered {α : Type} {step : Nat → α → Except Refusal Nat} {P : α → Prop}
    {first last : α → Nat} (hs : ∀ c x n, step c x = .ok n ↔ P x ∧ c ≤ first x ∧ n = last x)
    (hl : ∀ x, P x → first x ≤ last x) (xs : List α) (c : Nat) :
    (∃ n, xs.foldlM step c = .ok n) ↔
      (∀ x ∈ xs, P x ∧ c ≤ first x) ∧ xs.Pairwise fun a b => last a ≤ first b := by
  induction xs generalizing c with
  | nil => simp [pure, Except.pure]
  | cons x xs ih =>
    simp only [List.foldlM_cons, bind_eq_ok, hs, List.forall_mem_cons, List.pairwise_cons]
    constructor
    · rintro ⟨n, a, ⟨hp, hc, rfl⟩, h⟩
      obtain ⟨h1, h2⟩ := (ih _).mp ⟨n, h⟩
      have := hl x hp
      exact ⟨⟨⟨hp, hc⟩, fun y hy => ⟨(h1 y hy).1, by have := (h1 y hy).2; omega⟩⟩,
        fun y hy => (h1 y hy).2, h2⟩
    · rintro ⟨⟨⟨hp, hc⟩, h1⟩, h2, h3⟩
      obtain ⟨n, h⟩ := (ih (last x)).mpr ⟨fun y hy => ⟨(h1 y hy).1, h2 y hy⟩, h3⟩
      exact ⟨n, last x, ⟨hp, hc, rfl⟩, h⟩

/-- No core of `used` has more than its time, and there are only four. -/
def Kept (used : Nat) : Prop :=
  used < 2 ^ 64 ∧ ∀ core < 4, usedOn used core ≤ 1000

/-- Nothing is given out at first. -/
theorem kept_zero : Kept 0 := ⟨by decide, fun c _ => by simp [usedOn]⟩

/-- What one core is given is added to that core alone. -/
theorem Kept.add {used core share : Nat} (h : Kept used) (hc : core < 4)
    (hs : usedOn used core + share ≤ 1000) :
    Kept (used + share * 65536 ^ core) ∧ ∀ c < 4,
      usedOn (used + share * 65536 ^ core) c = usedOn used c + if core = c then share else 0 := by
  obtain ⟨h64, hk⟩ := h
  have k0 := hk 0 (by decide)
  have k1 := hk 1 (by decide)
  have k2 := hk 2 (by decide)
  have k3 := hk 3 (by decide)
  unfold usedOn at *
  have key : ∀ c < 4, (used + share * 65536 ^ core) / 65536 ^ c % 65536 =
      used / 65536 ^ c % 65536 + if core = c then share else 0 := by
    intro c hc'
    have h1 : core = 0 ∨ core = 1 ∨ core = 2 ∨ core = 3 := by omega
    have h2 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reducePow, Nat.reduceEqDiff, ite_true, ite_false] at * <;> omega
  refine ⟨⟨?_, fun c hc' => ?_⟩, key⟩
  · have h1 : core = 0 ∨ core = 1 ∨ core = 2 ∨ core = 3 := by omega
    rcases h1 with rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow] at * <;> omega
  · show (used + share * 65536 ^ core) / 65536 ^ c % 65536 ≤ 1000
    rw [key c hc']
    split
    · next e => subst e; exact hs
    · exact hk c hc'

/-- A pass that gives out budgets accepts rows when each core's fit in it, and
leaves what every core has given out. -/
theorem pass_cores {α : Type} {step : Nat → α → Except Refusal Nat} {P : α → Prop}
    {core : α → UInt64} {cost : α → Nat} (hp : ∀ x, P x → (core x).toNat < 4)
    (hs : ∀ u x n, step u x = .ok n ↔ P x ∧ usedOn u (core x).toNat + cost x ≤ 1000 ∧
      n = u + cost x * 65536 ^ (core x).toNat)
    (xs : List α) (u : Nat) (hu : Kept u) :
    (∀ n, xs.foldlM step u = .ok n → (∀ x ∈ xs, P x) ∧ Kept n ∧ ∀ c : UInt64, c.toNat < 4 →
      usedOn n c.toNat = usedOn u c.toNat + ((xs.filter (core · == c)).map cost).sum) ∧
    ((∀ x ∈ xs, P x) → (∀ c : UInt64, c.toNat < 4 →
      usedOn u c.toNat + ((xs.filter (core · == c)).map cost).sum ≤ 1000) →
        ∃ n, xs.foldlM step u = .ok n) := by
  induction xs generalizing u with
  | nil =>
    refine ⟨fun n h => ?_, fun _ _ => ⟨u, rfl⟩⟩
    cases h
    exact ⟨by simp, hu, by simp⟩
  | cons x xs ih =>
    have sum : ∀ c : UInt64, (((x :: xs).filter (core · == c)).map cost).sum =
        (if (core x).toNat = c.toNat then cost x else 0) +
          ((xs.filter (core · == c)).map cost).sum := by
      intro c
      rw [List.filter_cons]
      by_cases h : core x = c
      · simp [h]
      · simp [h, UInt64.toNat_inj]
    simp only [List.foldlM_cons, bind_eq_ok, hs, List.forall_mem_cons, sum]
    constructor
    · rintro n ⟨a, ⟨px, hx, rfl⟩, h⟩
      obtain ⟨ka, ha⟩ := hu.add (hp x px) hx
      obtain ⟨h1, h2, h3⟩ := (ih _ ka).1 n h
      exact ⟨⟨px, h1⟩, h2, fun c hc => by rw [h3 c hc, ha _ hc]; omega⟩
    · rintro ⟨px, h1⟩ h2
      have hx : usedOn u (core x).toNat + cost x ≤ 1000 := by
        have := h2 (core x) (hp x px)
        rw [ite_eq_left rfl] at this; omega
      obtain ⟨ka, ha⟩ := hu.add (hp x px) hx
      obtain ⟨n, h⟩ := (ih _ ka).2 h1 fun c hc => by
        have := h2 c hc
        rw [ha _ hc]; omega
      exact ⟨n, _, ⟨px, hx, rfl⟩, h⟩

/-- A core that no row names is given nothing. -/
theorem sum_other {α : Type} {core : α → UInt64} (cost : α → Nat) {xs : List α}
    (h : ∀ x ∈ xs, (core x).toNat < 4) {c : UInt64} (hc : ¬ c.toNat < 4) :
    ((xs.filter (core · == c)).map cost).sum = 0 := by
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  · intro x hx e
    exact hc (beq_iff_eq.mp e ▸ h x hx)

/-- What `run` accepts. -/
theorem run_eq_ok {used n : Nat} {r : Run} :
    run used r = .ok n ↔ (r.Placed ∧ r.Budgeted) ∧ usedOn used r.core.toNat + r.share ≤ 1000 ∧
      n = used + r.share * 65536 ^ r.core.toNat := by
  simp only [run, need_eq_ok, Except.ok.injEq]; grind

/-- What `owned` accepts. -/
theorem owned_eq_ok {m : Manifest} {g o : UInt64} {rest : Except Refusal Nat} {n : Nat} :
    m.owned g o rest = .ok n ↔ m.Owned g o ∧ rest = .ok n := by
  simp [Manifest.owned, Manifest.Owned, need_eq_ok, and_assoc]

/-- The pairs are every domain with every domain at its position. -/
theorem forall_pairs {m : Manifest} {P : Domain × Domain × Nat → Prop} :
    (∀ x ∈ m.pairs, P x) ↔
      ∀ a ∈ m.domains, ∀ (j : Nat) (b : Domain), m.domains[j]? = some b → P (a, b, j) := by
  simp only [Manifest.pairs, List.mem_flatMap, List.mem_map, Prod.exists,
    List.mem_zipIdx_iff_getElem?]
  constructor
  · intro h a ha j b hb; exact h _ ⟨a, ha, b, j, hb, rfl⟩
  · rintro h _ ⟨a, ha, b, j, hb, rfl⟩; exact h a ha j b hb

/-- **The checks are exact**: a manifest passes them if and only if it is well
formed. -/
theorem check_iff (m : Manifest) : (∃ n, m.check = .ok n) ↔ m.WellFormed := by
  have h1 := pass_each (step := m.domain)
    (P := fun d => d.label.toNat < 4 ∧ d.reach.toNat < 2 ^ m.domains.length)
    (by intro c x n; simp only [Manifest.domain, need_eq_ok, Except.ok.injEq]; grind) m.domains 0
  have h2 := pass_each (step := flow)
    (P := fun x => x.1.reaches x.2.2 = true ↔ flowsTo x.1.label x.2.1.label = true)
    (by intro c x n; simp only [flow, need_eq_ok, Except.ok.injEq]; grind)
    m.pairs 0
  rw [forall_pairs] at h2
  have h3 := pass_ordered (step := image) (P := fun i => i.item.toNat < 256)
    (first := fun i => i.item.toNat) (last := fun i => i.item.toNat + 1)
    (by intro c x n; simp only [image, need_eq_ok, Except.ok.injEq]; grind)
    (by intros; exact Nat.le_succ _) m.images 0
  have h4 := pass_cores (step := m.program)
    (P := fun p => p.domain.toNat < m.domains.length ∧ p.image.toNat < m.images.length ∧
      p.run.Placed ∧ p.run.Budgeted) (core := (·.run.core)) (cost := (·.run.share))
    (fun _ h => h.2.2.1.1)
    (by intro c x n; simp [Manifest.program, need_eq_ok, run_eq_ok, and_assoc]) m.programs 0
    kept_zero
  have h5 := pass_ordered (step := m.machine)
    (P := fun k => k.monitor.toNat < m.programs.length ∧ k.image.toNat < m.images.length ∧
      k.flags.toNat < 4)
    (first := fun k => k.monitor.toNat) (last := fun k => k.monitor.toNat + 1)
    (by intro c x n; simp only [Manifest.machine, need_eq_ok, Except.ok.injEq]; grind)
    (by intros; exact Nat.le_succ _) m.machines 0
  have h6 := pass_cores (step := m.vcpu)
    (P := fun v => v.machine.toNat < m.machines.length ∧ v.run.Placed ∧ v.run.Budgeted)
    (core := (·.run.core)) (cost := (·.run.share)) (fun _ h => h.2.1.1)
    (by intro c x n; simp [Manifest.vcpu, need_eq_ok, run_eq_ok, and_assoc]) m.vcpus
  have zero : ∀ c, usedOn 0 c = 0 := by intro c; simp [usedOn]
  have h7 := pass_ordered (step := m.region)
    (P := fun r => (r.use.toNat < 4 ∧ m.Owned r.guest r.owner ∧ r.Shaped) ∧
      (r.use = 3 → r.guest = 0))
    (first := fun r => r.base.toNat) (last := Region.endOffset)
    (by intro c x n; simp only [Manifest.region, need_eq_ok, owned_eq_ok, Except.ok.injEq]; grind)
    (fun r _ => Nat.le_add_right r.base.toNat r.length.toNat) m.regions 0
  have h8 := pass_ordered (step := m.share)
    (P := fun s => s.program.toNat < m.programs.length ∧ s.write.toNat < 2 ∧
      ∃ r, m.regions[s.region.toNat]? = some r ∧ m.Shareable r ∧
        s.Permitted (m.labelOf (m.keeper r.guest r.owner)) (m.labelOf s.program.toNat))
    (first := Share.key) (last := fun s => s.key + 1)
    (by
      intro c x n
      cases h : m.regions[x.region.toNat]? with
      | none => simp [Manifest.share, need_eq_ok, h]
      | some r =>
        simp only [Manifest.share, need_eq_ok, h, Except.ok.injEq, Option.some.injEq,
          exists_eq_left']
        grind)
    (by intros; exact Nat.le_succ _) m.shares 0
  have h9 := pass_ordered (step := m.interrupt)
    (P := fun i => 32 ≤ i.number.toNat ∧ i.number.toNat < 512 ∧ m.Owned i.guest i.owner)
    (first := fun i => i.number.toNat) (last := fun i => i.number.toNat + 1)
    (by intro c x n; simp only [Manifest.interrupt, need_eq_ok, owned_eq_ok,
      Except.ok.injEq]; grind)
    (by intros; exact Nat.le_succ _) m.interrupts 0
  have h10 := pass_ordered (step := m.channel)
    (P := fun c => c.source.toNat < m.programs.length ∧ c.target.toNat < m.programs.length ∧
      c.signal.toNat < 2 ∧ c.source ≠ c.target ∧
      c.Permitted (m.labelOf c.source.toNat) (m.labelOf c.target.toNat))
    (first := Channel.key) (last := fun c => c.key + 1)
    (by intro c x n; simp only [Manifest.channel, need_eq_ok, Except.ok.injEq]; grind)
    (by intros; exact Nat.le_succ _) m.channels 0
  simp only [Nat.zero_le, and_true, Nat.succ_le_iff] at h3 h5 h7 h8 h9 h10
  unfold Manifest.check
  simp only [bind_eq_ok]
  constructor
  · rintro ⟨n, _, c1, _, c2, _, c3, u, c4, _, c5, v, c6, _, c7, _, c8, _, c9, _, c10, _⟩
    obtain ⟨p1, p2, p3⟩ := h4.1 u c4
    obtain ⟨q1, q2, q3⟩ := (h6 u p2).1 v c6
    have fits : ∀ core : UInt64,
        ((m.programs.filter (·.run.core == core)).map (·.run.share)).sum +
          ((m.vcpus.filter (·.run.core == core)).map (·.run.share)).sum ≤ 1000 := by
      intro c
      by_cases hc : c.toNat < 4
      · have e1 := p3 c hc
        have e2 := q3 c hc
        have e3 := q2.2 _ hc
        rw [zero] at e1; omega
      · rw [sum_other _ (fun p hp => (p1 p hp).2.2.1.1) hc,
          sum_other _ (fun v hv => (q1 v hv).2.1.1) hc]
        decide
    obtain ⟨i1, i2⟩ := h3.mp ⟨_, c3⟩
    obtain ⟨k1, k2⟩ := h5.mp ⟨_, c5⟩
    obtain ⟨r1, r2⟩ := h7.mp ⟨_, c7⟩
    obtain ⟨s1, s2⟩ := h8.mp ⟨_, c8⟩
    obtain ⟨t1, t2⟩ := h9.mp ⟨_, c9⟩
    obtain ⟨e1, e2⟩ := h10.mp ⟨_, c10⟩
    exact ⟨h1.mp ⟨_, c1⟩, h2.mp ⟨_, c2⟩, i1, i2, p1, k1, k2, q1, fits,
      fun r hr => (r1 r hr).1, fun r hr => (r1 r hr).2, r2, s1, s2, t1, t2, e1, e2⟩
  · intro w
    obtain ⟨_, c1⟩ := h1.mpr w.labels
    obtain ⟨_, c2⟩ := h2.mpr w.flows
    obtain ⟨_, c3⟩ := h3.mpr ⟨w.items, w.itemsOnce⟩
    have ha := w.admitted
    obtain ⟨u, c4⟩ := h4.2 w.programs fun c _ => by have := ha c; rw [zero]; omega
    obtain ⟨_, p2, p3⟩ := h4.1 u c4
    obtain ⟨_, c5⟩ := h5.mpr ⟨w.machines, w.monitorsOnce⟩
    obtain ⟨_, c6⟩ := (h6 u p2).2 w.vcpus fun c hc => by
      have := ha c
      rw [p3 c hc, zero]; omega
    obtain ⟨_, c7⟩ := h7.mpr ⟨fun r hr => ⟨w.regions r hr, w.busMasters r hr⟩, w.disjoint⟩
    obtain ⟨_, c8⟩ := h8.mpr ⟨w.shares, w.sharesOnce⟩
    obtain ⟨_, c9⟩ := h9.mpr ⟨w.interrupts, w.interruptsOnce⟩
    obtain ⟨_, c10⟩ := h10.mpr ⟨w.channels, w.channelsOnce⟩
    exact ⟨_, _, c1, _, c2, _, c3, _, c4, _, c5, _, c6, _, c7, _, c8, _, c9, _, c10, rfl⟩

instance (m : Manifest) : Decidable m.WellFormed :=
  match h : m.check with
  | .ok n => .isTrue ((check_iff m).mp ⟨n, h⟩)
  | .error _ => .isFalse fun w => by
      obtain ⟨n, hn⟩ := (check_iff m).mpr w
      rw [h] at hn; cases hn

/-- **Reading is exact**: `read` accepts words exactly when they are laid out as
a manifest is and the manifest is well formed. -/
theorem read_iff (words : List UInt64) (m : Manifest) :
    read words = .ok m ↔ LaidOut words ∧ tables words = m ∧ m.WellFormed := by
  unfold read
  split
  · rename_i hl
    cases h : (tables words).check with
    | ok n =>
      have := (check_iff _).mp ⟨n, h⟩
      simp only [Except.map, Except.ok.injEq, hl, true_and]
      exact ⟨fun e => ⟨e, e ▸ this⟩, fun e => e.1⟩
    | error r =>
      have : ¬ (tables words).WellFormed := fun w => by
        obtain ⟨n, hn⟩ := (check_iff _).mpr w
        rw [h] at hn; cases hn
      simp only [Except.map, reduceCtorEq, hl, true_and, false_iff]
      rintro ⟨rfl, w⟩; exact this w
  · simp_all

/-! ## What a well-formed manifest gives -/

/-- Information flows from a label to itself. -/
theorem flowsTo_refl (a : UInt64) : flowsTo a a = true := by simp [flowsTo]

/-- A flow and the next one make a flow. -/
theorem flowsTo_trans {a b c : UInt64} (h : flowsTo a b = true) (k : flowsTo b c = true) :
    flowsTo a c = true := by
  simp only [flowsTo, beq_iff_eq] at *
  rw [← h, UInt64.and_assoc, k]

/-- In increasing order, rows at different positions are related one way or the
other. -/
theorem pairwise_ne {α : Type} {R : α → α → Prop} {xs : List α} (h : xs.Pairwise R) {i j : Nat}
    {a b : α} (ha : xs[i]? = some a) (hb : xs[j]? = some b) (hne : i ≠ j) : R a b ∨ R b a := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  have := List.pairwise_iff_getElem.mp h
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact .inl (this i j hi hj hlt)
  · exact .inr (this j i hj hi hlt)

/-- **Disjoint regions**: an address is in at most one region, so memory has one
owner. -/
theorem Manifest.WellFormed.region_unique {m : Manifest} (w : m.WellFormed) {i j : Nat}
    {a b : Region} (ha : m.regions[i]? = some a) (hb : m.regions[j]? = some b) {x : Nat}
    (hxa : a.base.toNat ≤ x ∧ x < a.endOffset) (hxb : b.base.toNat ≤ x ∧ x < b.endOffset) :
    i = j := by
  refine Decidable.byContradiction fun hne => ?_
  rcases pairwise_ne w.disjoint ha hb hne with h | h <;> omega

/-- An interrupt has one owner. -/
theorem Manifest.WellFormed.interrupt_unique {m : Manifest} (w : m.WellFormed) {i j : Nat}
    {a b : Interrupt} (ha : m.interrupts[i]? = some a) (hb : m.interrupts[j]? = some b)
    (h : a.number = b.number) : i = j := by
  refine Decidable.byContradiction fun hne => ?_
  rcases pairwise_ne w.interruptsOnce ha hb hne with h' | h' <;> simp [h] at h'

/-- A program monitors at most one machine. -/
theorem Manifest.WellFormed.monitor_unique {m : Manifest} (w : m.WellFormed) {i j : Nat}
    {a b : Machine} (ha : m.machines[i]? = some a) (hb : m.machines[j]? = some b)
    (h : a.monitor = b.monitor) : i = j := by
  refine Decidable.byContradiction fun hne => ?_
  rcases pairwise_ne w.monitorsOnce ha hb hne with h' | h' <;> simp [h] at h'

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

/-- How a program comes to hold a region: it keeps it, or it has a share. -/
theorem region_mem_policyOf {m : Manifest} {p i : Nat} {write : Bool}
    (h : .region i write ∈ policyOf m p) :
    (∃ r, m.regions[i]? = some r ∧ m.keeper r.guest r.owner = p) ∨
      ∃ s ∈ m.shares, s.region.toNat = i ∧ s.program.toNat = p ∧ (s.write == 1) = write := by
  simp only [policyOf, List.mem_append, List.mem_filterMap, Prod.exists,
    List.mem_zipIdx_iff_getElem?] at h
  grind

/-- **Memory follows the flows**: if one program may write a region another
holds, information may flow from the first to the second. -/
theorem Manifest.WellFormed.region_flow {m : Manifest} (w : m.WellFormed) {p q i : Nat}
    {write : Bool} (hp : .region i write ∈ policyOf m p) (hq : .region i true ∈ policyOf m q) :
    flowsTo (m.labelOf q) (m.labelOf p) = true := by
  have reads : ∀ {p write}, .region i write ∈ policyOf m p → ∀ r, m.regions[i]? = some r →
      flowsTo (m.labelOf (m.keeper r.guest r.owner)) (m.labelOf p) = true := by
    intro p write h r hr
    rcases region_mem_policyOf h with ⟨r', hr', rfl⟩ | ⟨s, hs, rfl, rfl, _⟩
    · cases hr.symm.trans hr'; exact flowsTo_refl _
    · obtain ⟨_, _, r', hr', _, hf, _⟩ := w.shares s hs
      cases hr.symm.trans hr'; exact hf
  rcases region_mem_policyOf hq with ⟨r, hr, rfl⟩ | ⟨s, hs, rfl, rfl, hw⟩
  · exact reads hp r hr
  · obtain ⟨_, _, r, hr, _, _, hf⟩ := w.shares s hs
    exact flowsTo_trans (hf (by simpa using hw)) (reads hp r hr)

/-- **Channels follow the flows**: a signal goes only where information may, and
the two ends of a call have one label. -/
theorem Manifest.WellFormed.channel_flow {m : Manifest} (w : m.WellFormed) {p q : Nat} :
    (.signal q ∈ policyOf m p → flowsTo (m.labelOf p) (m.labelOf q) = true) ∧
      (.call q ∈ policyOf m p → m.labelOf p = m.labelOf q) := by
  have key : ∀ c ∈ m.channels, c.Permitted (m.labelOf c.source.toNat) (m.labelOf c.target.toNat) :=
    fun c hc => (w.channels c hc).2.2.2.2
  simp only [policyOf, List.mem_append, List.mem_filterMap]
  unfold Channel.Permitted at key
  grind

/-- **Two domains that declare no flow have none**: a program of the first can
write nothing a program of the second holds, and cannot signal, call or answer
it. -/
theorem Manifest.WellFormed.undeclared {m : Manifest} (w : m.WellFormed) {p q : Nat}
    {a b : Program} (ha : m.programs[p]? = some a) (hb : m.programs[q]? = some b) {d : Domain}
    (hd : m.domains[a.domain.toNat]? = some d) (h : d.reaches b.domain.toNat = false) :
    (∀ i write, .region i true ∈ policyOf m p → .region i write ∉ policyOf m q) ∧
      .signal q ∉ policyOf m p ∧ .call q ∉ policyOf m p ∧ .call p ∉ policyOf m q := by
  have hq := (w.programs b (List.mem_of_getElem? hb)).1
  have hf := w.flows d (List.mem_of_getElem? hd) _ _ (List.getElem?_eq_getElem hq)
  have hn : flowsTo (m.labelOf p) (m.labelOf q) = false := by
    simp only [Manifest.labelOf, ha, hb, hd, List.getElem?_eq_getElem hq]
    simp_all
  refine ⟨fun i write h1 h2 => ?_, fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · simp [w.region_flow h2 h1] at hn
  · simp [w.channel_flow.1 h1] at hn
  · simp [w.channel_flow.2 h1, flowsTo_refl] at hn
  · simp [w.channel_flow.2 h1, flowsTo_refl] at hn

end Odo.Spec.Manifest
