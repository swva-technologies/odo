-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Std.Data.HashMap
import Odo.Console.Spec
import Odo.Exception.Spec
import Odo.Exit.Spec
import Odo.Extent.Spec
import Odo.GuestPlan.Spec
import Odo.Power.Spec
import Odo.VirtioDevice.Spec
import Odo.VirtioGpu.Spec
import Odo.VirtioInput.Spec
import Odo.VirtioTransport.Spec
import Odo.Virtqueue.Spec

/-!
# What became of a hostile guest

Reads what `rust/odo-bench/src/trace.rs` wrote while a guest attacked the monitor and its devices, and asks the
specifications whether each answer is what it is to be.  It imports no core, and knows of the code that
ran only what is in the record.

    hostile-judge MANIFEST RECORD

The guest's memory is hostile, so nothing is assumed of it: what a device read is in the record, and is
judged as what that read returned.

**Judged in full:** every exit for an abort, a power call or an undefined instruction; the registers and
the configuration of every virtio device; what each device is told; how every device takes chains from
its queues, gives them back and signals; every request to both disks, with the sectors that it touched and what
was in them; and every frame.

**Judged in part:** for the screen, the keyboard, the pointer, the console, the random numbers and the sockets, that the
device reads and writes nothing but the buffers of the chains that it holds, and says rightly how much it wrote.

**Only counted:** the interrupt controller, the clock, the watchdog and the system registers.
-/

open Std (HashMap)
open Odo.Spec
open Odo.Spec.Decode (Width field)
open Odo.Spec.MemoryMap (Map Entry Use resolve)

namespace HostileJudge

/-! ## The record -/

/-- One record: its kind, device and queue, its words, and the bytes at its end. -/
structure Note where
  /-- What it is about. -/
  kind : Nat
  /-- The device's place, or 255. -/
  device : Nat
  /-- The queue. -/
  queue : Nat
  /-- Its words. -/
  words : Array UInt64
  /-- Its bytes. -/
  bytes : ByteArray

/-- Word `i` of some bytes. -/
def wordOf (bytes : ByteArray) (i : Nat) : UInt64 :=
  (List.range 8).foldr (fun j sum => sum <<< 8 ||| (bytes.get! (8 * i + j)).toUInt64) 0

/-- Whether records of a kind end with bytes. -/
def hasBytes (kind : Nat) : Bool := decide (30 ≤ kind ∧ kind ≤ 34)

/-- How many words come before those. -/
def before (kind : Nat) : Nat := if kind = 34 then 0 else 1

/-! ## The guest's devices -/

instance : Inhabited VirtioTransport.Device := ⟨⟨0, 0, 0, 0, []⟩⟩
instance : Inhabited VirtioTransport.State := ⟨.reset default 0⟩
instance : Inhabited Virtqueue.Position := ⟨⟨0, 0, 0, 0⟩⟩

/-- What a virtio device of the monitor is to be. -/
structure Fixed where
  /-- Its name in a report. -/
  name : String
  /-- Where its registers are. -/
  registers : Nat
  /-- Its pool: the first byte from where RAM begins, and the size. -/
  pool : Nat × Nat
  /-- What its transport tells the driver. -/
  device : VirtioTransport.Device
  deriving Inhabited

/-- What each side names the index it waits for with. -/
def eventIndex : Nat := 2 ^ 29

/-- A device with these numbers, which is confined to its pool. -/
def fixed (name : String) (registers : Nat) (pool : Nat × Nat) (id features : Nat) (limits : List Nat) :
    Fixed where
  name; registers; pool
  device := VirtioTransport.Device.confined
    { id, vendor := 0x6f644f, offered := 2 ^ 32 + eventIndex + features, required := 2 ^ 32, limits }

/-- The devices, in the monitor's order. -/
def devices (window : Nat) : Array Fixed :=
  let disk := 2 ^ 1 + 2 ^ 2 + 2 ^ 6 + 2 ^ 9
  let shown := (Board.windowPlace, window)
  #[fixed "disk" 0x0a000000 (0, Board.poolSize) 2 disk [64, 0, 0],
    fixed "screen" 0x0a001000 shown 16 0 [64, 64, 0],
    fixed "keyboard" 0x0a002000 shown 18 0 [64, 64, 0],
    fixed "pointer" 0x0a003000 shown 18 0 [64, 64, 0],
    fixed "network" 0x0a004000 (Board.poolSize, Board.networkPoolSize) 1 (2 ^ 3 + 2 ^ 5 + 2 ^ 16) [64, 64, 0],
    fixed "terminal" 0x0a005000 (Board.terminalPlace, Board.terminalPoolSize) 3 1 [64, 64, 0],
    fixed "entropy" 0x0a006000 (Board.entropyPlace, Board.entropyPoolSize) 4 0 [64, 0, 0],
    fixed "sockets" 0x0a007000 (Board.socketPlace, Board.socketPoolSize) 19 0 [64, 64, 64],
    fixed "variables" 0x0a010000 (Board.variablesPlace, Board.variablesPoolSize) 2 disk [64, 0, 0]]

/-- A pool as a map. -/
def Fixed.map (f : Fixed) : Map :=
  VirtioTransport.reach [] (some ⟨⟨.ofNat (Board.ramBase + f.pool.1)⟩, .ofNat f.pool.2⟩)

/-- The devices that are no virtio devices: their names and where they are. -/
def others : Array (String × Nat × Nat) :=
  #[("interrupt controller", 0x08000000, 0x1000), ("development console", 0x09000000, 0x1000),
    ("clock", 0x09010000, 0x1000), ("watchdog", 0x09020000, 0x2000)]

/-- The guest's address space, with a number for each device: first the virtio devices. -/
def addressSpace (ram window : Nat) : Map :=
  let entry (use : Use) (base size : Nat) : Entry := ⟨⟨⟨.ofNat base⟩, .ofNat size⟩, use⟩
  let numbered := (devices window).mapIdx fun i d => entry (.device i) d.registers 0x1000
  let more := others.mapIdx fun i (_, base, size) => entry (.device (numbered.size + i)) base size
  (numbered ++ more).toList ++ [entry .ram Board.ramBase ram]

/-! ## What is known of the guest -/

/-- How far a device is with the next chain of a queue. -/
inductive Walk where
  /-- It did not look. -/
  | idle
  /-- It looked, and this was published. -/
  | looked (published : UInt16)
  /-- It walks from this head: what the reads returned and the buffers so far, the latest first,
  and the entry that is next. -/
  | walking (published head : UInt16) (reads : List Virtqueue.Descriptor)
      (sofar : List Virtqueue.Buffer) (next : Nat)
  /-- It has a chain. -/
  | holds (chain : Virtqueue.Chain)
  /-- It wrote the element of the used ring that gives it back, and the index is this. -/
  | returned (index : UInt16)
  deriving Inhabited

/-- What a device did for the chain that it has. -/
structure Done where
  /-- What it read of the chain's buffers: where, and what. -/
  reads : Array (Nat × ByteArray) := #[]
  /-- What it wrote. -/
  writes : Array (Nat × ByteArray) := #[]
  /-- The sectors that it read of the real disk. -/
  fetched : Array (Nat × ByteArray) := #[]
  /-- Those that it wrote. -/
  stored : Array (Nat × ByteArray) := #[]
  /-- The frames that left. -/
  frames : Array ByteArray := #[]
  deriving Inhabited

/-- One queue of a running device. -/
structure Ring where
  /-- How far the device is in it. -/
  position : Virtqueue.Position
  /-- And with the next chain. -/
  walk : Walk := .idle
  /-- What it did for the present one. -/
  done : Done := {}
  deriving Inhabited

/-- A device. -/
structure Working where
  /-- Its registers. -/
  state : VirtioTransport.State
  /-- The queues, from its start to when it lets go of them. -/
  rings : Array (Option Ring) := #[]
  /-- Whether the driver took the feature `eventIndex`. -/
  named : Bool := false
  /-- How often it is to interrupt the driver, once for each queue that asked for that. -/
  owes : Nat := 0
  /-- Why it is to say that the driver is broken. -/
  mustBreak : Option String := none
  /-- What the driver asked an input device about. -/
  question : VirtioInput.Question := ⟨0, 0⟩
  /-- Which sectors of its disk the guest changed. -/
  changed : HashMap Nat Unit := {}
  deriving Inhabited

/-- What the monitor is to do before it answers. -/
inductive Expected where
  /-- Start the device. -/
  | start (device : Nat) (features : Nat) (queues : List VirtioTransport.Queue)
  /-- Tell it of buffers in a queue. -/
  | notify (device queue : Nat)
  /-- Have it let go. -/
  | release (device : Nat)
  /-- Print a byte. -/
  | print (byte : Nat)
  deriving Repr, BEq

/-- What the judge knows. -/
structure Judge where
  /-- The manifest. -/
  manifest : Manifest.Manifest
  /-- The guest's plan. -/
  plan : GuestPlan.Plan
  /-- Its address space. -/
  space : Map
  /-- Its devices, as they are to be. -/
  fixed : Array Fixed
  /-- And as they are. -/
  devices : Array Working := #[]
  /-- The power state of its processors. -/
  power : Power.State := []
  /-- What the sectors hold that it wrote. -/
  sectors : HashMap Nat ByteArray := {}
  /-- What the monitor is to do before it answers, and the answers that are right then. -/
  expected : List Expected := []
  /-- The answer to the present exit, if it is judged. -/
  reply : Option (List (List Nat)) := none
  /-- Whether the guest runs. -/
  begun : Bool := false
  /-- How often each thing was seen. -/
  counts : HashMap String Nat := {}
  /-- What was wrong, the latest first. -/
  wrong : List String := []
  /-- The number of the present record. -/
  now : Nat := 0

/-- Judging. -/
abbrev Judging := StateM Judge

/-- Counts one more of something. -/
def seen (what : String) : Judging Unit :=
  modify fun j => { j with counts := j.counts.insert what (j.counts.getD what 0 + 1) }

/-- Something was not what it is to be. -/
def wrong (what : String) : Judging Unit :=
  modify fun j => { j with wrong := s!"record {j.now}: {what}" :: j.wrong }

/-- Says so unless it holds. -/
def check (holds : Bool) (what : Unit → String) : Judging Unit :=
  unless holds do wrong (what ())

/-- Changes what is known of a device. -/
def update (device : Nat) (f : Working → Working) : Judging Unit :=
  modify fun j => { j with devices := j.devices.modify device f }

/-- Changes a ring. -/
def updateRing (device queue : Nat) (f : Ring → Ring) : Judging Unit :=
  update device fun w => { w with rings := w.rings.modify queue (·.map f) }

/-- A device's name. -/
def nameOf (device : Nat) : Judging String := return ((← get).fixed.getD device default).name

/-! ## The buffers of a chain -/

/-- The buffers of a chain that the device writes, or the others: where in the pool, and how long. -/
def side (chain : Virtqueue.Chain) (writable : Bool) : List (Nat × Nat) :=
  (chain.buffers.filter (·.writable == writable)).map fun b => (b.place.offset, b.length)

/-- How many bytes those have. -/
def lengthOf (buffers : List (Nat × Nat)) : Nat := (buffers.map (·.2)).sum

/-- The pieces of the pool that are `count` bytes of a run of buffers from byte `start` on. -/
def pieces : List (Nat × Nat) → (start count : Nat) → List (Nat × Nat)
  | [], _, _ => []
  | (at', length) :: rest, start, count =>
    if length ≤ start then pieces rest (start - length) count
    else
      let here := min count (length - start)
      if here = 0 then []
      else (at' + start, here) :: pieces rest 0 (count - here)

/-- The same bytes in as few pieces as there can be. -/
def merged : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | p :: rest =>
    match merged rest with
    | (at', length) :: more =>
      if p.1 + p.2 = at' then (p.1, p.2 + length) :: more else p :: (at', length) :: more
    | [] => if p.2 = 0 then [] else [p]

/-- The pieces of what was read or written, and all the bytes. -/
def together (accesses : Array (Nat × ByteArray)) : List (Nat × Nat) × ByteArray :=
  (merged (accesses.toList.map fun (at', bytes) => (at', bytes.size)),
    accesses.foldl (fun all (_, bytes) => all ++ bytes) .empty)

/-- Some bytes as the specifications have them. -/
def bytesOf (bytes : ByteArray) (start count : Nat) : List UInt8 :=
  (bytes.extract start (start + count)).toList

/-! ## The disks -/

/-- What a sector of the bench's disk holds at first. -/
def untouched (sector : Nat) : ByteArray :=
  let word i := UInt64.ofNat (sector * 64 + i) * 0x9e3779b97f4a7c15
  ⟨Array.ofFn (n := 512) fun i => (word (i / 8) >>> UInt64.ofNat (8 * (i % 8))).toUInt8⟩

/-- A request to a disk, and what the device did for it. -/
def judgeDisk (device : Nat) (chain : Virtqueue.Chain) (done : Done) (back : Option Nat) :
    Judging Unit := do
  let j ← get
  let name ← nameOf device
  let extents := Extent.ofManifest j.manifest 0 (if device = 0 then 0 else 1)
  let [readable, writable] := [false, true].map (side chain ·) | return
  let (readFrom, read) := together done.reads
  let (writtenTo, written) := together done.writes
  let header := min (lengthOf readable) 16
  let action := VirtioDevice.blockAction (Extent.capacity extents) (bytesOf read 0 header)
    (lengthOf readable) (lengthOf writable)
  -- What it is to have done: how many bytes it read and the sectors it touched, what it wrote, and how
  -- that ended.
  let mut taken := header
  let mut fetched : Array Nat := #[]
  let mut stored : Array Nat := #[]
  let mut data := ByteArray.empty
  let mut status := VirtioDevice.BlockStatus.done
  let asked := max (lengthOf readable - 16) (lengthOf writable - 1)
  if asked = VirtioDevice.longestTransfer then seen s!"disks: the longest request"
  if asked > VirtioDevice.longestTransfer then
    seen s!"disks: a longer request"
    check (done.fetched.isEmpty && done.stored.isEmpty)
      fun _ => s!"disks: moved sectors for a longer request than any may be"
  match action with
  | .refuse =>
    seen s!"{name}: request refused"
    update device fun w => { w with mustBreak := some "a request without room" }
    check back.isNone fun _ => s!"{name}: gave back a request that has no room"
    check (done.writes.isEmpty && done.fetched.isEmpty && done.stored.isEmpty)
      fun _ => s!"{name}: did something for a request that has no room"
    return
  | .read sector length =>
    let changed := (j.devices.getD device default).changed
    for i in [0:length / 512] do
      match Extent.locate false (changed.contains (sector + i)) extents (sector + i) with
      | none => status := .failed; break
      | some place =>
        fetched := fetched.push place
        data := data ++ j.sectors.getD place (untouched place)
  | .write sector length =>
    for i in [0:length / 512] do
      taken := taken + 512
      match Extent.locate true false extents (sector + i) with
      | none => status := .failed; break
      | some place =>
        let content := read.extract (16 + 512 * i) (528 + 512 * i)
        stored := stored.push place
        modify fun j => { j with sectors := j.sectors.insert place content }
        update device fun w => { w with changed := w.changed.insert (sector + i) () }
        check (done.stored[i]?.any fun (_, bytes) => bytes == content)
          fun _ => s!"{name}: sector {place} is not what the guest gave"
  | .flush => pure ()
  | .name => data := written.extract 0 VirtioDevice.blockName
  | .answer how => status := how
  seen s!"{name}: {match action with
    | .read .. => "read" | .write .. => "write" | .flush => "flush" | .name => "name" | _ => "no such request"
    }, {match status with | .done => "done" | .failed => "failed" | .unsupported => "unsupported"}"
  let room := lengthOf writable - 1
  check (readFrom == merged (pieces readable 0 taken))
    fun _ => s!"{name}: read {readFrom.take 4} of {readable.take 4}, and not {taken} bytes"
  check (done.fetched.map (·.1) == fetched && done.stored.map (·.1) == stored)
    fun _ => s!"{name}: other sectors than its own: {done.fetched.size} read from {done.fetched[0]?.map (·.1)}, {
      done.stored.size} written from {done.stored[0]?.map (·.1)}, and not {fetched.size} from {fetched[0]?}, {
      stored.size} from {stored[0]?}"
  check (writtenTo == merged (pieces writable 0 data.size ++ pieces writable room 1))
    fun _ => s!"{name}: wrote {writtenTo.take 4} of {writable.take 4}, and not {data.size} bytes and a status"
  check (written == data.push status.code)
    fun _ => s!"{name}: wrote something else than it is to, or status {written.toList.getLast?.getD 0}"
  check (back == some (if data.size = room then room + 1 else 0))
    fun _ => s!"{name}: says {back.getD 0} bytes and wrote {data.size} of {room}"

/-! ## The network -/

/-- What a guest sent or received, and what the device did for it. -/
def judgeNetwork (device queue : Nat) (chain : Virtqueue.Chain) (done : Done) (back : Option Nat) :
    Judging Unit := do
  let [readable, writable] := [false, true].map (side chain ·) | return
  let (readFrom, read) := together done.reads
  let (writtenTo, written) := together done.writes
  if queue = 0 then
    let address := ((← get).manifest.machines[0]?.map (·.address.toNat)).getD 0
    if written.isEmpty then
      seen "network: frame lost"
      check (back == some 0) fun _ => s!"network: says {back} bytes and wrote none"
    else
      seen "network: frame received"
      let to := VirtioDevice.number (bytesOf written 12 6) 0 6
      check (bytesOf written 0 12 == VirtioDevice.networkReceived)
        fun _ => "network: not the header of a frame that is received"
      check (to % 2 == 1 || to == address) fun _ => s!"network: a frame for {to}"
      check (writtenTo == merged (pieces writable 0 written.size) && back == some written.size)
        fun _ => s!"network: says {back} bytes, and wrote {writtenTo} of {writable}"
    return
  -- It passes over the last four bytes of the header, which mean nothing.
  let header := min (lengthOf readable) VirtioDevice.networkHeader
  let looked := min (lengthOf readable) 8
  let bytes := bytesOf read 0 looked ++ List.replicate (header - looked) 0
  match VirtioDevice.networkAction bytes (lengthOf readable) (lengthOf writable) with
  | .refuse =>
    seen "network: packet refused"
    update device fun w => { w with mustBreak := some "a packet that is none" }
    check (back.isNone && done.frames.isEmpty) fun _ => "network: took a packet that is none"
  | .drop =>
    seen "network: packet dropped"
    check (back == some 0 && done.frames.isEmpty) fun _ => "network: sent what is no frame"
  | .send length =>
    seen "network: frame sent"
    check (readFrom == merged (pieces readable 0 looked ++ pieces readable header length))
      fun _ => s!"network: read {readFrom} of {readable}"
    check (back == some 0 && done.frames == #[read.extract looked read.size])
      fun _ => "network: another frame left than the guest sent"

/-! ## Rings -/

/-- The device looked at what it holds, or gave it back with this many bytes written. -/
def judgeChain (device queue : Nat) (chain : Virtqueue.Chain) (done : Done) (back : Option Nat) :
    Judging Unit := do
  if device = 0 || device = 8 then judgeDisk device chain done back
  else if device = 4 then judgeNetwork device queue chain done back
  else match back with
    | none => update device fun w => { w with mustBreak := w.mustBreak <|> some "a request" }
    | some back => do
      let (writtenTo, _) := together done.writes
      seen s!"{← nameOf device}: chain done in queue {queue}"
      check (writtenTo == merged (pieces (side chain true) 0 back))
        fun _ => s!"device {device}: says {back} bytes and wrote {writtenTo} of {side chain true}"

/-- The device read something of a queue, or wrote to one. -/
def judgeRing (note : Note) : Judging Unit := do
  let { device, queue, words, .. } := note
  let name ← nameOf device
  let j ← get
  let some working := j.devices[device]? | wrong s!"no device {device}"
  let some (some ring) := working.rings[queue]?
    | wrong s!"{name}: used queue {queue}, which it does not have"
  let some fixed := j.fixed[device]? | return
  let p := ring.position
  let value : UInt16 := (words.back?.getD 0).toUInt16
  let walk (walk : Walk) : Judging Unit := updateRing device queue fun r => { r with walk }
  let refuse (why : String) : Judging Unit := do
    seen s!"{name}: refused, {why}"
    walk .idle
    update device fun w => { w with mustBreak := some why }
  check working.mustBreak.isNone fun _ => s!"{name}: goes on after {working.mustBreak}"
  -- The entry that a walk reads next, if there is one.
  let goTo (published head : UInt16) (reads : List Virtqueue.Descriptor) (sofar : List Virtqueue.Buffer)
      (next : Nat) : Judging Unit := do
    if next < p.size then walk (.walking published head reads sofar next)
    else refuse (reprStr Virtqueue.Refusal.entryOutOfRange)
  match note.kind, ring.walk with
  | 20, .idle | 20, .looked _ =>
    match Virtqueue.waiting p.size value p.taken with
    | none => refuse (reprStr Virtqueue.Refusal.overrun)
    | some 0 => walk .idle
    | some _ => walk (.looked value)
  | 21, .looked published =>
    check (words[0]?.map (·.toNat) == some (Virtqueue.slot p.size p.taken))
      fun _ => s!"{name}: place {words[0]?} of the available ring"
    goTo published value [] [] value.toNat
  | 22, .walking published head reads sofar next =>
    let [entry, address, detail] := words.toList | wrong "not a descriptor"
    let d : Virtqueue.Descriptor :=
      ⟨address, detail.toUInt32, (detail >>> 32).toUInt16, (detail >>> 48).toUInt16⟩
    let reads := reads ++ [d]
    check (entry.toNat == next) fun _ => s!"{name}: read entry {entry}, and not {next}"
    match Virtqueue.accept fixed.map p.size sofar next d with
    | .error why => refuse (reprStr why)
    | .ok b =>
      let sofar := b :: sofar
      if d.goesOn then
        -- One that is named again is refused, and need not be read for that.
        if sofar.any (·.entry == d.next.toNat) then refuse (reprStr Virtqueue.Refusal.cycle)
        else goTo published head reads sofar d.next.toNat
      else
        -- The specification says the same of all of the walk at once.
        match Virtqueue.take fixed.map p published (fun _ => head) fun k _ => reads.getD k d with
        | .ok (some chain, position) =>
          seen s!"{name}: chain taken from queue {queue}"
          updateRing device queue fun r => { r with walk := .holds chain, position, done := {} }
        | _ => wrong s!"{name}: the walk and its steps differ"
  | 23, .holds chain =>
    let [place, element] := words.toList | wrong "not an element"
    let written := (element >>> 32).toUInt32
    let (expected, position) := Virtqueue.give p chain.head written
    check (place.toNat == expected.place && element.toNat == expected.element)
      fun _ => s!"{name}: gave back {element} at {place}, and not {reprStr expected}"
    judgeChain device queue chain ring.done (some written.toNat)
    updateRing device queue fun r => { r with walk := .returned expected.index, position }
  | 24, .returned index =>
    check (value == index) fun _ => s!"{name}: published {value}, and not {index}"
    walk .idle
  -- A device may keep a chain that it cannot fill yet, and tell of others.
  | 25, .idle | 25, .looked _ | 25, .holds _ =>
    check (words[0]? == some working.named.toUInt64) fun _ => s!"{name}: looked for another wish"
    let wish := if working.named then Virtqueue.Wish.index value else .flags value
    let (told, position) := Virtqueue.signal p wish
    updateRing device queue fun r => { r with position }
    if told then update device fun w => { w with owes := w.owes + 1 }
  | 26, .idle | 26, .looked _ =>
    check (working.named && value == Virtqueue.listen p)
      fun _ => s!"{name}: waits for {value}, and not {Virtqueue.listen p}"
    walk .idle
  | kind, _ => wrong s!"{name}: out of order in queue {queue}: {kind}"

/-- The device read bytes of its pool, or wrote some. -/
def judgeAccess (note : Note) : Judging Unit := do
  let { device, words, bytes, .. } := note
  let name ← nameOf device
  let start := (words[0]?.getD 0).toNat
  let write := note.kind = 31
  -- The sockets' queues are served together, and only the first is written to.
  let queue := if device = 7 then if write then 0 else 1 else note.queue
  let rings := ((← get).devices.getD device default).rings
  let some (some ring) := rings[queue]? | wrong s!"{name}: used its pool, and has no queue {queue}"
  let .holds chain := ring.walk | wrong s!"{name}: used its pool, and has no chain"
  check ((side chain write).any fun (at', length) =>
      decide (at' ≤ start ∧ start + bytes.size ≤ at' + length))
    fun _ => s!"{name}: used {bytes.size} bytes at {start}, outside {side chain write}"
  updateRing device queue fun r => { r with done :=
    if write then { r.done with writes := r.done.writes.push (start, bytes) }
    else { r.done with reads := r.done.reads.push (start, bytes) } }

/-- The device read or wrote a sector of the real disk, or sent a frame. -/
def judgeOutside (note : Note) : Judging Unit := do
  let sector := (note.words[0]?.getD 0).toNat
  if note.kind = 32 then
    let expected := (← get).sectors.getD sector (untouched sector)
    check (note.bytes == expected) fun _ => s!"sector {sector} changed"
  let queue := if note.kind = 34 then 1 else 0
  updateRing note.device queue fun r => { r with done :=
    match note.kind with
    | 32 => { r.done with fetched := r.done.fetched.push (sector, note.bytes) }
    | 33 => { r.done with stored := r.done.stored.push (sector, note.bytes) }
    | _ => { r.done with frames := r.done.frames.push note.bytes } }

/-! ## What the monitor and a device tell each other -/

/-- What comes next of what is expected. -/
def happens (what : Expected) : Judging Unit := do
  match (← get).expected with
  | next :: rest =>
    check (next == what) fun _ => s!"{reprStr what}, and not {reprStr next}"
    modify fun j => { j with expected := rest }
  | [] => wrong s!"{reprStr what}, and nothing was expected"

/-- A device starts, is told of something, or lets go; or it tells the monitor. -/
def judgeTold (note : Note) : Judging Unit := do
  let { device, queue, words, .. } := note
  let name ← nameOf device
  match note.kind with
  | 10 =>
    let number i := (words[i]?.getD 0).toNat
    let queues := (List.range 3).map fun q =>
      let first := 1 + 4 * q
      ({ size := number first, descriptors := number (first + 1), available := number (first + 2),
         used := number (first + 3), ready := number first != 0 } : VirtioTransport.Queue)
    happens (.start device (number 0) queues)
    seen s!"{name}: started"
    let rings := queues.toArray.map fun q => if q.ready then some { position := ⟨q.size, 0, 0, 0⟩ } else none
    -- A disk without its one queue does not start.  Nothing ever comes to the sockets' third.
    update device fun w => { w with rings, named := (number 0).testBit 29, owes := 0, mustBreak := none }
  | 11 => happens (.notify device queue)
  | 12 =>
    happens (.release device)
    update device fun w => { w with rings := #[], owes := 0, mustBreak := none }
  | 13 =>
    let owes := ((← get).devices.getD device default).owes
    check (owes != 0) fun _ => s!"{name}: interrupts the driver, which did not ask for that"
    update device fun w => { w with owes := owes - 1, state := w.state.usedBuffer }
  | _ =>
    let working := (← get).devices.getD device default
    -- What it has is no request then.
    for (ring, queue) in working.rings.zipIdx do
      if let some { walk := .holds chain, done, .. } := ring then judgeChain device queue chain done none
    let why := ((← get).devices.getD device default).mustBreak
    if device = 7 && why.isNone then seen s!"{name}: says that the driver is broken, not judged"
    else check why.isSome fun _ => s!"{name}: says that the driver is broken, and it is not"
    update device fun w => { w with rings := #[], owes := 0, mustBreak := none, state := w.state.broken }

/-- Nothing is left to be said by a device whose turn is over. -/
def judgeTurn : Judging Unit := do
  for (w, device) in (← get).devices.zipIdx do
    -- The sockets are served while other guests run, and their driver is told later.
    unless device = 7 do
      let name ← nameOf device
      check (w.owes == 0) fun _ => s!"{name}: does not interrupt the driver"
      check w.mustBreak.isNone fun _ => s!"{name}: does not say that the driver is broken: {w.mustBreak}"
      update device fun w => { w with owes := 0, mustBreak := none }

/-! ## Exits -/

/-- What a device's configuration holds. -/
def configuration (j : Judge) (device : Nat) : List UInt8 :=
  let disk (use : UInt64) := VirtioDevice.blockConfiguration
    ⟨Extent.capacity (Extent.ofManifest j.manifest 0 use), VirtioDevice.longestBuffer,
      VirtioDevice.mostBuffers, 512⟩
  let question := (j.devices.getD device default).question
  match device with
  | 0 => disk 0
  | 1 => VirtioGpu.configuration false
  | 2 => VirtioInput.configuration .keyboard question
  | 3 => VirtioInput.configuration .pointer question
  | 4 => VirtioDevice.networkConfiguration (VirtioDevice.encode 6 j.plan.address.toNat) true 1500
  | 5 => VirtioDevice.consoleConfiguration 80 24
  | 7 => VirtioDevice.socketConfiguration 3
  | 8 => disk 1
  | _ => []

/-- An access to a virtio device: what a load gives, if it is one. -/
def judgeRegister (device offset : Nat) (width : Width) (write : Bool) (operand : Nat) :
    Judging (Option Nat) := do
  let j ← get
  let fixed := j.fixed.getD device default
  let state := (j.devices.getD device default).state
  seen s!"{fixed.name}: register {if write then "written" else "read"}"
  if 0x100 ≤ offset then
    if !write then
      return some (VirtioDevice.readConfiguration (configuration j device) (offset - 0x100) width)
    if device = 2 || device = 3 then
      update device fun w => { w with question := w.question.write (offset - 0x100) width.bytes operand }
    return none
  if !write then return some (VirtioTransport.read fixed.device state offset width)
  let (state, effect) := VirtioTransport.write fixed.map fixed.device state offset width operand
  let expect (what : List Expected) (state : VirtioTransport.State) : Judging Unit := do
    modify fun j => { j with expected := what }
    update device fun w => { w with state }
  match effect with
  | .none | .reset => expect [] state
  | .start =>
    let queues := state.queues.map fun q => if q.ready then q else .reset
    expect (if queues.any (·.ready) then [.start device state.taken queues] else []) state
  | .notify queue => expect [.notify device queue] state
  | .stop queue => expect [.release device] (state.stopped queue)
  | .release | .wait => expect [.release device] state.released
  return none

/-- The answer that hands the guest an exception. -/
def exception (reason : Exception.Reason) (words : Array UInt64) : List Nat :=
  let word i := words.getD i 0
  let (pc, status, far, table, control) := (word 8, word 9, word 10, word 11, word 12)
  let esr := words.getD 1 0
  let reports := Exception.reportsAddress reason esr
  [5, Exception.vector status table, Exception.status status control, pc.toNat, status.toNat,
    (Exception.syndrome reason esr (.ofStatus status)).value, reports.toNat,
    if reports then far.toNat else 0]

/-- The guest left, and which answers are right. -/
def judgeExit (words : Array UInt64) : Judging Unit := do
  judgeTurn
  let j ← get
  let word i := words.getD i 0
  let (processor, esr, operand) := ((word 0).toNat, word 1, word 3)
  let answers (what : String) (answers : List (List Nat)) : Judging Unit := do
    seen s!"exit: {what}"
    modify fun j => { j with reply := some answers }
  let later (what : String) : Judging Unit := do
    seen s!"exit: {what}, not judged"
    modify fun j => { j with reply := none }
  modify fun j => { j with expected := [] }
  let refused := [exception .abort words]
  match Exit.kindOf false esr with
  | .dataAbort =>
    let some abort := Decode.decode esr | wrong "a data abort that is none"
    let some access := abort.access | answers "access that no device takes" refused
    if abort.onGuestWalk || abort.cacheMaintenance then
      return ← answers "access that no device takes" refused
    match resolve j.space ⟨word 2⟩ access.width abort.write with
    | .error _ => answers "access to nothing" refused
    | .ok place =>
      let advance := Exit.advance esr
      -- A load gives this, and a store nothing.
      let gives (value : Option Nat) : List (List Nat) :=
        [match value with
          | some value => [0, 1, (access.loaded (.ofNat value)).toNat, advance]
          | none => [0, 0, 0, advance]]
      if place.index < j.fixed.size then
        let value ← judgeRegister place.index place.offset access.width abort.write operand.toNat
        answers "device register" (gives value)
      else if place.index = j.fixed.size + 1 then
        if abort.write then
          let printed := (Console.write place.offset operand.toNat).toList.map Expected.print
          modify fun j => { j with expected := printed }
          answers "development console" (gives none)
        else answers "development console" (gives (some (Console.read place.offset)))
      else later ((others.getD (place.index - j.fixed.size) default).1)
  | .instructionAbort => answers "fetch from nothing" refused
  | .hypervisorCall =>
    let (power, outcome) := Power.step j.space j.power processor ⟨word 4, word 5, word 6, word 7⟩
    modify fun j => { j with power }
    answers "power call" [match outcome with
      | .answer value => [1, value.toNat]
      | .start target entry context => [3, target, entry.toNat, context.toNat]
      | .suspend => [2]
      | .stop => if power.all (· == .off) then [6] else [4]
      | .shutdown | .reset => [6]]
  | .secureMonitorCall | .legacyRegister | .unknown => answers "undefined" [exception .undefined words]
  | .systemRegister => later "system register"
  | kind => wrong s!"left by {reprStr kind}"

/-- The monitor answered. -/
def judgeReply (words : Array UInt64) : Judging Unit := do
  let j ← get
  check j.expected.isEmpty fun _ => s!"did not happen: {reprStr j.expected}"
  if let some answers := j.reply then
    let answer := words.toList.map (·.toNat)
    check (answers.contains answer) fun _ => s!"answered {answer}, and not {answers}"
  modify fun j => { j with expected := [], reply := none }

/-- A record. -/
def judge (note : Note) : Judging Unit := do
  modify fun j => { j with now := j.now + 1 }
  if note.kind = 1 then
    modify fun j => { j with
      begun := true
      devices := j.fixed.map fun f => { state := .reset f.device 0 }
      power := (List.range j.plan.processors).map fun i => if i = 0 then .pending else .off }
  -- What a guest left behind is taken from it before it begins.
  else if !(← get).begun then return
  else match note.kind with
    | 2 => judgeExit note.words
    | 3 => judgeReply note.words
    | 4 => happens (.print (note.words.getD 0 0).toNat)
    | 5 => modify fun j => { j with power := Power.arrived j.power (note.words.getD 0 0).toNat }
    | 10 | 11 | 12 | 13 | 14 => judgeTold note
    | 30 | 31 => judgeAccess note
    | 32 | 33 | 34 => judgeOutside note
    | _ => judgeRing note

/-- Reads the next record: it, and where the one after it is. -/
def next (bytes : ByteArray) (start : Nat) : Note × Nat :=
  let first := wordOf bytes start
  let kind := field first 0 8
  let count := field first 32 32
  let words := if hasBytes kind then before kind else count
  let size := if hasBytes kind then (wordOf bytes (start + 1 + words)).toNat else 0
  let content := 8 * (start + 2 + words)
  ({ kind
     device := field first 8 8
     queue := field first 16 8
     words := (Array.range words).map fun i => wordOf bytes (start + 1 + i)
     bytes := bytes.extract content (content + size) }, start + 1 + count)

/-- What a record of an attack must have, or it attacked nothing. -/
def needed : List String :=
  ["disk: read, done", "disk: write, done", "disk: write, failed", "disks: the longest request",
    "disks: a longer request", "variables: read, done",
    "variables: write, done", "network: frame sent", "network: frame received", "network: packet refused",
    "screen: chain done in queue 0", "keyboard: chain done in queue 1", "pointer: chain done in queue 1",
    "terminal: chain done in queue 0", "terminal: chain done in queue 1", "entropy: chain done in queue 0",
    "sockets: chain done in queue 0", "sockets: chain done in queue 1", "exit: power call", "exit: undefined",
    "exit: access to nothing", "exit: fetch from nothing"]

/-- Reads a manifest and a record, and says what was wrong. -/
def main (arguments : List String) : IO UInt32 := do
  let [manifest, record] := arguments
    | IO.eprintln "hostile-judge MANIFEST RECORD"; return 2
  let words ← IO.FS.readBinFile manifest
  let .ok manifest := Manifest.read ((List.range (words.size / 8)).map (wordOf words))
    | IO.eprintln "the manifest is refused"; return 1
  let some plan := GuestPlan.plan manifest 0
    | IO.eprintln "the manifest has no guest"; return 1
  let bytes ← IO.FS.readBinFile record
  let mut judged : Judge :=
    { manifest, plan, space := addressSpace plan.ramSize plan.window, fixed := devices plan.window }
  let mut place := 0
  while place < bytes.size / 8 do
    let (note, after) := next bytes place
    judged := (judge note judged).2
    place := after
    if judged.wrong.length ≥ 20 then break
  for (what, count) in judged.counts.toList.mergeSort fun a b => a.1 ≤ b.1 do
    IO.println s!"judge: {count} {what}"
  let missing := needed.filter fun what => !judged.counts.contains what
  for what in judged.wrong.reverse do IO.println s!"judge: WRONG: {what}"
  for what in missing do IO.println s!"judge: NEVER: {what}"
  IO.println s!"judge: {judged.now} records, {judged.wrong.length} of them wrong"
  return if judged.wrong.isEmpty && missing.isEmpty then 0 else 1

end HostileJudge

/-- The program. -/
def main (arguments : List String) : IO UInt32 := HostileJudge.main arguments
