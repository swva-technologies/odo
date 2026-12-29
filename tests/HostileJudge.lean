-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Std.Data.HashMap
import Odo.Clock.Spec
import Odo.Console.Spec
import Odo.Delivery.Spec
import Odo.Display.Spec
import Odo.Distributor.Spec
import Odo.Exception.Spec
import Odo.Exit.Spec
import Odo.Extent.Spec
import Odo.Focus.Spec
import Odo.GuestPlan.Spec
import Odo.Power.Spec
import Odo.Socket.Spec
import Odo.SystemRegister.Spec
import Odo.Timer.Spec
import Odo.VirtioDevice.Spec
import Odo.VirtioGpu.Spec
import Odo.VirtioInput.Spec
import Odo.VirtioTransport.Spec
import Odo.Virtqueue.Spec
import Odo.Watchdog.Spec

/-!
# What became of a hostile guest

Reads what `rust/odo-bench/src/trace.rs` wrote while a guest attacked the monitor and its devices, and asks the
specifications whether each answer is what it is to be.  It imports no core, and knows of the code that
ran only what is in the record.

    hostile-judge MANIFEST RECORD

The guest's memory is hostile, so nothing is assumed of it: what a device read is in the record, and is
judged as what that read returned.

**Judged in full:** the answer to every exit; the interrupts that each processor is offered, those that are
taken back, when a processor is to have its turn, and which others are; the registers and
the configuration of every virtio device; what each device is told; how every device takes chains from
its queues, gives them back and signals; every request to both disks, with the sectors that it touched and what
was in them; every frame; every request to the screen, with its answer, each byte that is copied and what is shown then; each event that the
keyboard and the pointer tell of; what goes in and out by the console; the random numbers, of which each comes
once and no more than the guest's share; and every packet of the sockets, both ways.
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
def hasBytes (kind : Nat) : Bool := decide (30 ≤ kind ∧ kind ≤ 36)

/-- How many words come before those. -/
def before (kind : Nat) : Nat := if 34 ≤ kind then 0 else 1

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
  /-- Its interrupt. -/
  interrupt : Nat
  /-- What its transport tells the driver. -/
  device : VirtioTransport.Device
  deriving Inhabited

/-- What each side names the index it waits for with. -/
def eventIndex : Nat := 2 ^ 29

/-- A device with these numbers, which is confined to its pool. -/
def fixed (name : String) (registers : Nat) (pool : Nat × Nat) (interrupt id features : Nat)
    (limits : List Nat) : Fixed where
  name; registers; pool; interrupt
  device := VirtioTransport.Device.confined
    { id, vendor := 0x6f644f, offered := 2 ^ 32 + eventIndex + features, required := 2 ^ 32, limits }

/-- The devices, in the monitor's order. -/
def devices (window : Nat) : Array Fixed :=
  let disk := 2 ^ 1 + 2 ^ 2 + 2 ^ 6 + 2 ^ 9
  let shown := (Board.windowPlace, window)
  #[fixed "disk" 0x0a000000 (0, Board.poolSize) 33 2 disk [64, 0, 0],
    fixed "screen" 0x0a001000 shown 34 16 0 [64, 64, 0],
    fixed "keyboard" 0x0a002000 shown 35 18 0 [64, 64, 0],
    fixed "pointer" 0x0a003000 shown 36 18 0 [64, 64, 0],
    fixed "network" 0x0a004000 (Board.poolSize, Board.networkPoolSize) 37 1 (2 ^ 3 + 2 ^ 5 + 2 ^ 16)
      [64, 64, 0],
    fixed "terminal" 0x0a005000 (Board.terminalPlace, Board.terminalPoolSize) 38 3 1 [64, 64, 0],
    fixed "entropy" 0x0a006000 (Board.entropyPlace, Board.entropyPoolSize) 39 4 0 [64, 0, 0],
    fixed "sockets" 0x0a007000 (Board.socketPlace, Board.socketPoolSize) 40 19 0 [64, 64, 64],
    fixed "variables" 0x0a010000 (Board.variablesPlace, Board.variablesPoolSize) 42 2 disk [64, 0, 0]]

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
  /-- What of it left by the console. -/
  said : ByteArray := .empty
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

/-- The turn of a processor, which the monitor is having. -/
structure Turn where
  /-- What the system counts. -/
  count : Nat
  /-- Whether the line of its virtual timer is up. -/
  timer : Bool

/-- What the monitor is to ask of a processor before it does anything else: how far the guest is with each
interrupt that it holds. -/
structure Asking where
  /-- The processor. -/
  processor : Nat
  /-- The interrupts that it did not ask about yet. -/
  left : List Nat

/-- What the guest has that is no virtio device. -/
structure Machine where
  /-- What the system counted when the guest counted 0. -/
  start : Nat := 0
  /-- And when the guest began. -/
  began : Nat := 0
  /-- The physical timer of each processor. -/
  timers : Array Timer.Timer := #[]
  /-- The distributor. -/
  distributor : Distributor.Distributor := .reset 1 64
  /-- What each processor holds. -/
  held : Array (List Delivery.Held) := #[]
  /-- What the monitor is to ask first. -/
  asking : Option Asking := none
  /-- The turn that it is having. -/
  turn : Option Turn := none
  /-- How many seconds the guest is ahead of the host. -/
  ahead : Nat := 0
  /-- The watchdog. -/
  watchdog : Watchdog.State := .new

/-- What the keyboard or the pointer has for its guest.  It keeps 64 events for one that does not take them.
Once there is no room for one, the guest is told later what became of it all. -/
structure Heard where
  /-- What waits, the first first. -/
  waiting : List VirtioInput.Event := []
  /-- The keys that are held, and those that the guest was told are, by their codes. -/
  held : List Nat := []
  /-- The same as far as the guest will know once it has what waits. -/
  told : List Nat := []
  /-- Where the pointer is: across and down. -/
  place : List VirtioInput.Event := []
  /-- Something was lost. -/
  lost : Bool := false
  /-- The last event that waits, or was told, is no report. -/
  isOpen : Bool := false
  deriving BEq

/-- A packet of the guest beside this one. -/
structure Packet where
  /-- Its header. -/
  header : List UInt8
  /-- How much of its data this guest does not have yet. -/
  left : Nat
  /-- Where in the pool the next of its bytes is.  That guest has each packet in one buffer. -/
  next : Nat
  /-- What was read of that and is on its way. -/
  data : ByteArray := .empty
  /-- It was answered. -/
  answered : Bool := false

/-- What goes from one guest's sockets to the other's. -/
structure Between where
  /-- What the guest beside this one sends now. -/
  comes : Option Packet := none
  /-- What it was given of the packet that this guest sends now. -/
  got : Array ByteArray := #[]
  /-- That packet was answered. -/
  answered : Bool := false

/-- What the devices have for the guest, or of it. -/
structure Held where
  /-- What the keyboard has, and then the pointer.  When somebody looked last is not known each time, so there may
  be more than one that it can be. -/
  heard : Array (List Heard) := #[[{}], [{}]]
  /-- What was typed and the guest does not have. -/
  typed : ByteArray := .empty
  /-- The random numbers that it is to have next. -/
  numbers : ByteArray := .empty
  /-- How many it got in all. -/
  taken : Nat := 0
  /-- How many ticks a second has. -/
  second : Nat := 1
  /-- The screen. -/
  display : Display.Device := .new ⟨4, 0x300000, 256, 0, 0⟩
  /-- Where in the pool the pieces of the picture in each slot are. -/
  pieces : Array (List Nat) := .replicate 4 []
  /-- What was copied for the present request: the slot, from where, to where and how much. -/
  copies : Array (Nat × Nat × Nat × Nat) := #[]
  /-- The packets. -/
  between : Between := {}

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
  /-- The answers to the present exit that are right. -/
  reply : List (List Nat) := []
  /-- Or the exit, if what is right depends on what the monitor asks before it answers. -/
  asks : Option (Array UInt64) := none
  /-- What it was told then: the kind of the record, and its words. -/
  told : Option (Nat × List Nat) := none
  /-- What the devices have. -/
  holding : Held := {}
  /-- The processor whose turn it is, or was last. -/
  having : Nat := 0
  /-- What the guest has beside its virtio devices. -/
  machine : Machine := {}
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

/-! ## What the other devices have for the guest -/

/-- Changes what is known of what the devices have. -/
def hold (f : Held → Held) : Judging Unit := modify fun j => { j with holding := f j.holding }

/-- The first bytes of what waits are what the guest is given.  Then they wait no more. -/
def passes (waiting got : ByteArray) : Option ByteArray :=
  if got.size ≤ waiting.size && waiting.extract 0 got.size == got then
    some (waiting.extract got.size waiting.size)
  else none

/-- The keys that are down after an event. -/
def after (keys : List Nat) : VirtioInput.Event → List Nat
  | .key code true => (code :: keys.erase code).mergeSort
  | .key code false => keys.erase code
  | _ => keys

/-- One more event waits, if there is room. -/
def Heard.say (h : Heard) (e : VirtioInput.Event) : Heard :=
  if h.waiting.length < 64 then
    { h with waiting := h.waiting ++ [e], told := after h.told e, isOpen := e != .report }
  else { h with lost := true }

/-- Somebody did something. -/
def Heard.hear (h : Heard) (kind : VirtioInput.Kind) (e : VirtioInput.Event) : Heard :=
  if !kind.says e then h
  else
    let h := { h with held := after h.held e }
    if e == .report && !h.isOpen && !h.lost then h else
    let others := h.place.filter (·.code != e.code)
    -- The place across is always said first, whichever was heard first.
    let h := match e with
      | .across _ => { h with place := e :: others }
      | .downwards _ => { h with place := others ++ [e] }
      | _ => h
    if h.lost then h else h.say e

/-- The device looks for something to tell.  After a loss, and once nothing waits any more, that is whatever has the
guest believe what holds now. -/
def Heard.settle (h : Heard) : Heard :=
  if !h.lost || !h.waiting.isEmpty then h
  else
    let next (h : Heard) (e : VirtioInput.Event) := if h.lost then h else h.say e
    let changes := Focus.settle (h.told.contains ·) (h.held.contains ·)
    let h := (h.place ++ changes).foldl next { h with lost := false }
    if h.isOpen then next h .report else h

/-- The device, the keyboard or the pointer, looks. -/
def judgeLook (device : Nat) : Judging Unit := do
  if ((← get).holding.heard.getD (device - 2) []).any fun h =>
      h.lost && h.waiting.isEmpty && !h.settle.waiting.isEmpty then
    seen "input: tells what became of what was lost"
  hold fun h => { h with heard := h.heard.modify (device - 2) fun all => (all.map (·.settle)).eraseDups }

/-- The keyboard or the pointer told the guest of an event. -/
def judgeTell (device : Nat) (bytes : List UInt8) : Judging Unit := do
  let all := (← get).holding.heard.getD (device - 2) []
  let right := all.filterMap fun h => match h.waiting with
    | e :: rest => if e.bytes == bytes then some { h with waiting := rest } else none
    | [] => none
  check (!right.isEmpty) fun _ =>
    s!"{device}: told of {bytes}, and not of {reprStr (all.map (·.waiting.head?))}"
  -- Whether it has looked for more after that is not known.
  hold fun h => { h with heard := h.heard.set! (device - 2) (right ++ right.map (·.settle)).eraseDups }

/-- Something came from outside: from the one who types or points, or from where random numbers are made. -/
def judgeCame (device : Nat) (bytes : ByteArray) : Judging Unit := do
  match device with
  | 5 => hold fun h => { h with typed := h.typed ++ bytes }
  | 6 => hold fun h => { h with numbers := h.numbers ++ bytes }
  | _ =>
    let kind := if device = 2 then VirtioInput.Kind.keyboard else .pointer
    let e := (VirtioInput.parse .keyboard bytes.toList).toOption <|>
      (VirtioInput.parse .pointer bytes.toList).toOption
    let some e := e | wrong s!"no event: {bytes.toList}"
    hold fun h => { h with
      heard := h.heard.modify (device - 2) fun all => (all.map (·.hear kind e)).eraseDups }

/-- The driver starts a device, which forgets what it had for the last one. -/
def judgeStart (device : Nat) : Judging Unit := do
  let j ← get
  match device with
  | 1 =>
    let some window := j.manifest.windows[0]? | wrong "no window"
    let limits := ⟨window.slots.toNat, 0x300000, 256, window.width.toNat, window.height.toNat⟩
    hold fun h => { h with display := .new limits, pieces := .replicate 4 [], copies := #[] }
  | 2 | 3 => hold fun h => { h with heard := h.heard.modify (device - 2) fun all =>
      (all.map fun h => { h with waiting := [], told := [], isOpen := false, lost := true }).eraseDups }
  | _ => return

/-- A device lets go of what its driver gave it. -/
def judgeLetGo (device : Nat) : Judging Unit :=
  match device with
  | 1 => hold fun h => { h with display := .new h.display.limits }
  | 5 => hold fun h => { h with typed := .empty }
  | 7 => hold fun h => { h with between := { h.between with got := #[], answered := false } }
  | _ => return

/-! ## The screen -/

/-- What is on the screen is what was asked for. -/
def judgeShown (said : List Nat) : Judging Unit := do
  let display := (← get).holding.display
  let right : List Nat := match display.shown with
    | none => []
    | some { slot, part } =>
      let width := ((display.slots[slot]?.getD none).map (·.width)).getD 0
      [slot, width] ++ part.words
  if said != [] then seen "screen: shows something"
  check (said == right) fun _ => s!"screen: shows {said}, and not {right}"

/-- The screen did a request and answered it. -/
def judgeScreen (queue : Nat) (chain : Virtqueue.Chain) (done : Done) : Judging Unit := do
  let j ← get
  let { display, pieces, copies, .. } := j.holding
  let (readFrom, request) := together done.reads
  check (readFrom == merged (HostileJudge.pieces (side chain false) 0 request.size))
    fun _ => s!"screen: read {readFrom} of {side chain false}"
  let bytes := request.toList
  let from' := if queue = 0 then VirtioGpu.Queue.control else .cursor
  let command := VirtioGpu.parse from' bytes
  -- The pieces of memory that a request to attach some lists after its two numbers.
  let places : Option (List MemoryMap.Place × List Nat) := match command with
    | .ok (.attach _ count) =>
      if display.limits.pieces < count then none
      else do
        let listed ← (List.range count).mapM fun i => do
          let entry := bytesOf request (32 + 16 * i) 16
          guard (entry.length = 16)
          let length := VirtioDevice.number entry 8 4
          let place := MemoryMap.resolveRam (j.fixed.getD 1 default).map
            ⟨.ofNat (VirtioDevice.number entry 0 8)⟩ length
          return (← place.toOption, length)
        return listed.unzip
    | _ => none
  let outcome := display.take from' bytes (places.map (·.2))
  let answer := outcome.answer.bytes (VirtioGpu.fence? bytes)
  let (_, written) := together done.writes
  let room := lengthOf (side chain true)
  seen s!"screen: {match outcome.answer with
    | .done => "done"
    | .screenSize .. => "said its size"
    | .refused _ => "refused"
    | .noRoom => "no room"}"
  check (written.toList == answer.take room)
    fun _ => s!"screen: answered {written.toList}, and not {answer.take room}"
  -- Byte for byte: where each came from in the pool, and where it is in the slot.
  match outcome.copied with
  | none => check copies.isEmpty fun _ => "screen: copied what it is not to"
  | some (slot, moves) =>
    seen "screen: copied"
    let starts := (pieces.getD slot []).toArray
    let mut left := moves
    let mut right := true
    for (to, source, place, length) in copies do
      right := right && to == slot
      for i in [0:length] do
        match left with
        | move :: rest =>
          right := right && starts.getD move.piece 0 + move.from == source + i && move.to == place + i
          left := rest
        | [] => right := false
    check (right && left.isEmpty) fun _ => s!"screen: copied {copies}, for {bytes}"
  let attached := match command, outcome.answer, places with
    | .ok (.attach number _), .done, some (listed, _) =>
      (display.slot? number).map fun slot => (slot, listed.map (·.offset))
    | _, _, _ => none
  hold fun h => { h with
    display := outcome.device, copies := #[]
    pieces := match attached with
      | some (slot, offsets) => h.pieces.set! slot offsets
      | none => h.pieces }

/-! ## The sockets -/

/-- Who reaches whom. -/
def reaches (own other : Nat) : Judging Bool := return Socket.reachOf (← get).manifest own other

/-- What the relay is to do with a packet of one of the two guests. -/
def relayed (own : Nat) (header : List UInt8) (readable writable : Nat) : Judging Socket.Action := do
  let other ← reaches own (1 - own)
  return Socket.action (fun machine => machine == 1 - own && other) own header readable writable

/-- The header of the packet that this guest sends, if one is on its way, and the chain that it is in. -/
def sending : Judging (Option (List UInt8 × Virtqueue.Chain × Done)) := do
  let rings := ((← get).devices.getD 7 default).rings
  let some (some ring) := rings[1]? | return none
  let .holds chain := ring.walk | return none
  let done := ring.done
  if done.reads.isEmpty && lengthOf (side chain false) != 0 then return none
  return some (bytesOf (together done.reads).2 0 44, chain, done)

/-- The sockets of the guest beside this one read something, were given something, or are done with a packet. -/
def judgeBeside (note : Note) : Judging Unit := do
  let { between, .. } := (← get).holding
  let now (between : Between) : Judging Unit := hold fun h => { h with between }
  let start := (note.words[0]?.getD 0).toNat
  match note.kind, between.comes with
  | 30, none =>
    let header := note.bytes.toList
    check (header.length == 44) fun _ => "sockets: the guest beside sends no header"
    now { between with comes := some {
      header, left := VirtioDevice.number header 24 4, next := start + note.bytes.size } }
  | 30, some packet =>
    check (start == packet.next) fun _ => s!"sockets: read from {start}, and not from {packet.next}"
    now { between with comes := some { packet with
      data := packet.data ++ note.bytes, next := start + note.bytes.size } }
  | 31, comes =>
    if let some packet := comes then
      if note.bytes.toList == Socket.answered 1 packet.header then
        seen "sockets: the guest beside is answered"
        return ← now { between with comes := some { packet with answered := true } }
    now { between with got := between.got.push note.bytes }
  | 23, some packet =>
    if note.queue = 1 then
      let action ← relayed 1 packet.header (44 + VirtioDevice.number packet.header 24 4) 0
      check (packet.answered || packet.left == 0 || action == .drop)
        fun _ => "sockets: lost a packet of the guest beside"
      now { between with comes := none }
  | 12, _ => now { between with comes := none }
  | _, _ => return

/-- This guest was given a packet, or a piece of one. -/
def judgeReceived (chain : Virtqueue.Chain) (done : Done) : Judging Unit := do
  let (_, written) := together done.writes
  let header := bytesOf written 0 44
  let room := lengthOf (side chain true)
  let { between, .. } := (← get).holding
  if let some (own, sent, _) ← sending then
    if written.toList == Socket.answered 0 own then
      let action ← relayed 0 own (lengthOf (side sent false)) (lengthOf (side sent true))
      -- One that may be passed on is answered if nobody took it for too long.
      check (action == .reset || action == .pass 1) fun _ => s!"sockets: answered, and not {reprStr action}"
      seen "sockets: packet answered"
      return ← hold fun h => { h with between := { between with answered := true } }
  let some packet := between.comes | wrong "sockets: a packet from nobody"
  let action ← relayed 1 packet.header (44 + VirtioDevice.number packet.header 24 4) 0
  check (action == .pass 0) fun _ => s!"sockets: passed on, and not {reprStr action}"
  let count := (Socket.piece packet.left room).getD 0
  check ((Socket.piece packet.left room).isSome && header == Socket.passed packet.header count &&
      packet.data.size == count && written.extract 44 written.size == packet.data)
    fun _ => s!"sockets: received {written.size} bytes with {header}, and not {count} more of {packet.header}"
  seen "sockets: packet received"
  hold fun h => { h with between := { between with
    comes := some { packet with left := packet.left - count, data := .empty } } }

/-- A packet that this guest sent was dealt with. -/
def judgeSent (chain : Virtqueue.Chain) (done : Done) : Judging Unit := do
  let j ← get
  let { got, answered, .. } := j.holding.between
  let (readFrom, sent) := together done.reads
  check (readFrom == merged (pieces (side chain false) 0 sent.size))
    fun _ => s!"sockets: read {readFrom} of {side chain false}"
  let header := bytesOf sent 0 44
  let action ← relayed 0 header (lengthOf (side chain false)) (lengthOf (side chain true))
  let hears := (((j.devices.getD 7 default).rings[0]?).getD none).isSome
  -- What the other guest was given of it: each piece has a header of its own.
  let mut data := ByteArray.empty
  let mut right := true
  let all := got.foldl (· ++ ·) .empty
  let mut place := 0
  while place < all.size do
    let piece := bytesOf all place 44
    let count := VirtioDevice.number piece 24 4
    right := right && piece == Socket.passed header count
    data := data ++ all.extract (place + 44) (place + 44 + count)
    place := place + 44 + count
  let whole := data.size == VirtioDevice.number header 24 4 && !got.isEmpty
  right := right && data == sent.extract 44 (44 + data.size)
  match action with
  | .refuse => wrong "sockets: took a packet that breaks a rule"
  | .drop =>
    seen "sockets: packet dropped"
    check (got.isEmpty && !answered) fun _ => "sockets: did something with a packet that is to be forgotten"
  | .reset =>
    check (got.isEmpty && (answered || !hears))
      fun _ => "sockets: did not answer a packet that is not to pass"
  | .pass _ =>
    check right fun _ => s!"sockets: passed on something else than {header}"
    if whole then seen "sockets: packet passed on"
    check (whole != answered || !hears) fun _ => s!"sockets: lost a packet, {header}"
  hold fun h => { h with between := { h.between with got := #[], answered := false } }

/-! ## Chains -/

/-- Why a device is not to do what a chain asks for, if it is not. -/
def unfit (device queue : Nat) (chain : Virtqueue.Chain) (done : Done) : Judging (Option String) := do
  let readable := lengthOf (side chain false)
  let writable := lengthOf (side chain true)
  let says (unfit : Bool) (why : String) : Option String := if unfit then some why else none
  match device, queue with
  | 2, 0 | 3, 0 => return says (writable < VirtioInput.eventSize) "no room for an event"
  | 5, 0 | 6, 0 => return says (readable != 0 || writable == 0) "no room, or something to read"
  | 5, 1 => return says (writable != 0) "room in what the guest writes"
  | 7, 0 =>
    let left := ((← get).holding.between.comes.map (·.left)).getD 0
    -- An answer to this guest's own packet has no data, whatever else waits.  `judgeReceived` tells the two apart.
    let short := writable == 44 && left != 0 && done.writes.isEmpty
    return says (readable != 0 || writable < 44 || short) "no room for a packet"
  | 7, 1 =>
    let action ← relayed 0 (bytesOf (together done.reads).2 0 44) readable writable
    return says (action == .refuse) "a packet that breaks a rule"
  | _, _ => return none

/-- The device looked at what it holds, or gave it back with this many bytes written. -/
def judgeChain (device queue : Nat) (chain : Virtqueue.Chain) (done : Done) (back : Option Nat) :
    Judging Unit := do
  if device = 0 || device = 8 then return ← judgeDisk device chain done back
  if device = 4 then return ← judgeNetwork device queue chain done back
  let why ← unfit device queue chain done
  let some back := back
    | if let some why := why then seen s!"{← nameOf device}: refused, {why}"
      return ← update device fun w => { w with mustBreak := w.mustBreak <|> why }
  let (writtenTo, written) := together done.writes
  seen s!"{← nameOf device}: chain done in queue {queue}"
  check why.isNone fun _ => s!"device {device}: did a request with {why}"
  check (writtenTo == merged (pieces (side chain true) 0 back))
    fun _ => s!"device {device}: says {back} bytes and wrote {writtenTo} of {side chain true}"
  match device, queue with
  | 1, _ => judgeScreen queue chain done
  | 2, 0 | 3, 0 => judgeTell device written.toList
  | 5, 0 =>
    let typed := (← get).holding.typed
    check (back == min typed.size (lengthOf (side chain true)))
      fun _ => s!"terminal: gave {back} bytes of {typed.size}"
    match passes typed written with
    | some typed => hold fun h => { h with typed }
    | none => wrong "terminal: gave what was not typed"
  | 5, 1 =>
    let length := min 4096 (lengthOf (side chain false))
    let (readFrom, text) := together done.reads
    check (readFrom == merged (pieces (side chain false) 0 length) && text == done.said)
      fun _ => s!"terminal: read {readFrom} of {side chain false}, and {done.said.size} bytes left"
  | 6, 0 => check (back == lengthOf (side chain true)) fun _ => "entropy: gave a buffer back that is not full"
  | 7, 0 => judgeReceived chain done
  | 7, 1 => judgeSent chain done
  | _, _ => return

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
  if device = 6 && note.kind = 31 then
    match passes (← get).holding.numbers bytes with
    | some numbers => hold fun h => { h with numbers, taken := h.taken + bytes.size }
    | none => wrong "entropy: gave other numbers than the next"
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

/-- The device read or wrote a sector of the real disk, or sent a frame or a text. -/
def judgeOutside (note : Note) : Judging Unit := do
  let sector := (note.words[0]?.getD 0).toNat
  if note.kind = 32 then
    let expected := (← get).sectors.getD sector (untouched sector)
    check (note.bytes == expected) fun _ => s!"sector {sector} changed"
  let queue := if 34 ≤ note.kind then 1 else 0
  updateRing note.device queue fun r => { r with done :=
    match note.kind with
    | 32 => { r.done with fetched := r.done.fetched.push (sector, note.bytes) }
    | 33 => { r.done with stored := r.done.stored.push (sector, note.bytes) }
    | 34 => { r.done with frames := r.done.frames.push note.bytes }
    | _ => { r.done with said := r.done.said ++ note.bytes } }

/-! ## What the monitor and a device tell each other -/

/-- What comes next of what is expected. -/
def happens (what : Expected) : Judging Unit := do
  match (← get).expected with
  | next :: rest =>
    check (next == what) fun _ => s!"{reprStr what}, and not {reprStr next}"
    modify fun j => { j with expected := rest }
  | [] => wrong s!"{reprStr what}, and nothing was expected"

/-- A device does no more with what it holds.  If that is no request, its driver is broken. -/
def judgeHeld (device : Nat) : Judging Unit := do
  for (ring, queue) in ((← get).devices.getD device default).rings.zipIdx do
    if let some { walk := .holds chain, done, .. } := ring then judgeChain device queue chain done none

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
    judgeStart device
    seen s!"{name}: started"
    let rings := queues.toArray.map fun q => if q.ready then some { position := ⟨q.size, 0, 0, 0⟩ } else none
    -- A disk without its one queue does not start.  Nothing ever comes to the sockets' third.
    update device fun w => { w with rings, named := (number 0).testBit 29, owes := 0, mustBreak := none }
  | 11 => happens (.notify device queue)
  | 12 =>
    happens (.release device)
    judgeLetGo device
    update device fun w => { w with rings := #[], owes := 0, mustBreak := none }
  | 13 =>
    let owes := ((← get).devices.getD device default).owes
    check (owes != 0) fun _ => s!"{name}: interrupts the driver, which did not ask for that"
    update device fun w => { w with owes := owes - 1, state := w.state.usedBuffer }
  | _ =>
    judgeHeld device
    let why := ((← get).devices.getD device default).mustBreak
    check why.isSome fun _ => s!"{name}: says that the driver is broken, and it is not"
    judgeLetGo device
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

/-! ## Interrupts -/

/-- Changes what is known of the machine. -/
def change (f : Machine → Machine) : Judging Unit := modify fun j => { j with machine := f j.machine }

/-- These interrupts: each processor's own, and then the shared ones. -/
@[noinline] def tabled (s : Distributor.Distributor) (all : Array Distributor.Irq) : Distributor.Distributor :=
  { s with irq := fun b n =>
      if n < 32 then if b < s.processors then all.getD (32 * b + n) (.reset n) else .reset n
      else if b = 0 then all.getD (32 * (s.processors - 1) + n) (.reset n) else .reset n }

/-- The same distributor, whose state is worked out.  Otherwise each look at it would do again all that was ever
done to it. -/
def workedOut (s : Distributor.Distributor) : Distributor.Distributor :=
  tabled s <| (Array.range (32 * (s.processors - 1) + s.lines)).map fun i =>
    if i < 32 * s.processors then s.irq (i / 32) (i % 32) else s.irq 0 (i - 32 * (s.processors - 1))

/-- Changes the distributor. -/
def distribute (f : Distributor.Distributor → Distributor.Distributor) : Judging Unit :=
  change fun m => { m with distributor := workedOut (f m.distributor) }

/-- What the guest counts when the system counts this. -/
def Machine.count (m : Machine) (system : Nat) : Nat := system - m.start

/-- What a processor holds. -/
def Machine.holds (m : Machine) (processor : Nat) : List Delivery.Held := m.held.getD processor []

/-- The shared interrupts that the other processors hold. -/
def Machine.others (m : Machine) (processor : Nat) : List Delivery.Held :=
  (((List.range m.held.size).filter (· != processor)).flatMap m.holds).filter (32 ≤ ·.number)

/-- What a processor is to be offered next, if it holds what it does.  A shared interrupt that another one holds
is not. -/
def Machine.next (m : Machine) (processor : Nat) : Option Nat :=
  Delivery.select m.distributor processor (m.holds processor ++ m.others processor)

/-- How many interrupts a processor can hold. -/
def most : Nat := 4

/-- Those that it holds and did not acknowledge. -/
def Machine.waiting (m : Machine) (processor : Nat) : List Delivery.Held :=
  (m.holds processor).filter (·.progress == .pending)

/-- Whether an interrupt that is waiting is less urgent than `n`. -/
def Machine.givesWay (m : Machine) (processor n : Nat) (h : Delivery.Held) : Bool :=
  decide ((m.distributor.get processor n).priority < h.priority)

/-- What is wrong with what a processor holds: something that it is not to be offered any more, or
nothing of something that it is. -/
def Machine.amiss (m : Machine) (processor : Nat) : Option String :=
  let waiting := m.waiting processor
  match waiting.find? (Delivery.stale m.distributor processor) with
  | some h => some s!"still offered {h.number}"
  | none =>
    match m.next processor with
    | none => none
    | some n =>
      if (m.holds processor).length < most || waiting.any (m.givesWay processor n) then
        some s!"not offered {n}"
      else none

/-- The monitor begins to ask what a processor did with its interrupts. -/
def ask (processor : Nat) (turn : Option Turn) : Judging Unit := do
  check (← get).machine.asking.isNone fun _ => "did not ask about every interrupt"
  change fun m => { m with
    asking := some ⟨processor, (m.holds processor).map (·.number)⟩, turn }

/-- It has asked about each: what was sent to the processor arrives, and in its turn each line is what it is
now. -/
def asked : Judging Unit := do
  let j ← get
  let some { processor, left := [] } := j.machine.asking | return
  change fun m => { m with asking := none }
  if let some turn := j.machine.turn then
    let count := j.machine.count turn.count
    let watchdog := Watchdog.pass j.machine.watchdog count
    change fun m => { m with watchdog }
    -- A guest that ends is offered nothing more.
    if watchdog.hung then return
    let physical := (j.machine.timers.getD processor .reset).line (.ofNat count)
    let lines := [(27, turn.timer), (30, physical), (41, watchdog.warns)] ++
      (j.fixed.zip j.devices).toList.map fun (f, w) => (f.interrupt, w.state.line)
    distribute fun d => lines.foldl (fun d (n, level) => d.setLine processor n level) (d.received processor)
  else distribute (·.received processor)

/-- How far the guest is with an interrupt. -/
def judgeProgress (number progress : Nat) : Judging Unit := do
  let m := (← get).machine
  let some { processor, left } := m.asking | wrong s!"asked about interrupt {number}"
  check (left.contains number) fun _ => s!"asked about interrupt {number}, and not one of {left}"
  let some held := (m.holds processor).find? (·.number == number) | return
  if progress != 0 && held.progress == .pending then
    seen "interrupts: acknowledged"
    distribute (·.acknowledged processor number held.source)
  if progress == 2 then
    seen "interrupts: done"
    distribute (·.deactivated processor number)
  let kept := (m.holds processor).filterMap fun h =>
    if h.number != number then some h
    else if progress == 2 then none
    else some { h with progress := if progress == 0 then h.progress else .active }
  change fun m => { m with
    held := m.held.set! processor kept, asking := some ⟨processor, left.erase number⟩ }

/-- The monitor offers an interrupt, or takes one back. -/
def judgeOffer (processor : Nat) (note : Note) : Judging Unit := do
  let m := (← get).machine
  check (m.asking.isNone && m.turn.isSome) fun _ => "offers before it asked"
  let held := m.holds processor
  let number := (note.words[0]?.getD 0).toNat
  if note.kind = 19 then
    let got := note.words.toList.map (·.toNat)
    let right := (m.next processor).map (Delivery.offer m.distributor processor)
    check (held.length < most) fun _ => "offers too many"
    check (right.map (fun h => [h.number, h.source, h.priority]) == some got)
      fun _ => s!"offers {got}, and not {reprStr right}"
    seen "interrupts: offered"
    if number = 30 then seen "interrupts: offered, the physical timer's"
    if number = 41 then seen "interrupts: offered, the watchdog's"
    let some offer := right | return
    change fun m => { m with held := m.held.set! processor (offer :: held) }
  else
    let some h := (m.waiting processor).find? (·.number == number)
      | wrong s!"takes back {number}, which does not wait"
    if Delivery.stale m.distributor processor h then seen "interrupts: taken back"
    else
      seen "interrupts: made way for another"
      check (held.length == most && (m.waiting processor).all (·.priority ≤ h.priority) &&
          (m.next processor).any (m.givesWay processor · h))
        fun _ => s!"takes back {number}, which still stands"
    change fun m => { m with held := m.held.set! processor (held.filter (·.number != number)) }

/-- The turn is over. -/
def judgeEnd (processor : Nat) (said : List Nat) : Judging Unit := do
  let m := (← get).machine
  let some turn := m.turn | wrong "no turn ends"
  check m.asking.isNone fun _ => "did not ask about every interrupt"
  if m.watchdog.hung then check (said == [1, 0, 0]) fun _ => "a guest that hangs goes on"
  else
    if let some why := m.amiss processor then wrong s!"processor {processor}: {why}"
    if (m.others processor).any (Delivery.eligible m.distributor processor (m.holds processor) ·.number) then
      seen "interrupts: waits until another processor lets go"
    let count := m.count turn.count
    let timer := m.timers.getD processor .reset
    let physical := if timer.line (.ofNat count) then none else timer.delay (.ofNat count)
    -- The watchdog is quiet for so many ticks, and says something in the one after them.
    let watchdog := (Watchdog.quiet m.watchdog count).map (· + 1)
    let delay := (physical.toList ++ watchdog.toList).min?
    check (said == [0, delay.isSome.toNat, delay.getD 0])
      fun _ => s!"the turn is to end: {said}, and not {delay}"
  change fun m => { m with turn := none }

/-- Whether another processor is to have its turn. -/
def judgeDue (processor : Nat) (said : Bool) : Judging Unit := do
  let m := (← get).machine
  let sent := (List.range 16).any fun n => (m.distributor.get processor n).sent != 0
  let due := sent || (m.amiss processor).isSome
  if due then seen "interrupts: another processor is due"
  check (said == due) fun _ => s!"processor {processor} is due: {said}, and not {due}"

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

/-- The answers to an access to the devices that are no virtio devices.  The first is the
interrupt controller, the third the clock and the fourth the watchdog. -/
def judgeOther (which offset processor : Nat) (width : Width) (write : Bool) (operand : Nat)
    (gives : Option Nat → List (List Nat)) : Judging (List (List Nat)) := do
  let { told, machine := m, .. } ← get
  match which, told with
  | 0, _ =>
    if write then
      distribute (·.write processor offset width operand)
      return gives none
    return gives (some (m.distributor.read processor offset width))
  | 2, some (16, [now]) =>
    if write then
      if offset = Clock.load then seen "clock: set"
      change fun m => { m with ahead := Clock.write offset operand now m.ahead }
      return gives none
    return gives (some (Clock.read offset now m.ahead))
  | 3, some (15, [now]) =>
    let now := m.count now
    if (Watchdog.pass m.watchdog now).hung then return [[6]]
    if write then
      change fun m => { m with watchdog := Watchdog.write m.watchdog offset operand now }
      return gives none
    return gives (some (Watchdog.read m.watchdog offset now))
  | _, _ =>
    wrong "did not ask what the time is"
    return []

/-- The answers to an access to a system register. -/
def judgeSystemRegister (words : Array UInt64) (gives : Option Nat → List (List Nat)) :
    Judging (List (List Nat)) := do
  let word i := words.getD i 0
  let processor := (word 0).toNat
  let access := SystemRegister.Access.ofSyndrome (word 1)
  let { told, machine := m, .. } ← get
  let answer (value : Nat) := gives (if access.read then some value else none)
  let timer := m.timers.getD processor .reset
  let class' := SystemRegister.classify access.encoding access.read
  seen s!"system register: {match class' with
    | .identification => "identification"
    | .zero => "zero"
    | .timer _ => "timer"
    | .undefined => "undefined"}"
  match class', told with
  | .undefined, _ => return [exception .undefined words]
  | .zero, _ => return answer 0
  | .identification, some (17, [crm, op2, value]) =>
    check (crm == access.encoding.crm && op2 == access.encoding.op2)
      fun _ => s!"looked at another register, {crm} and {op2}"
    return answer (SystemRegister.view (access.encoding.crm, access.encoding.op2) value)
  | .timer register, some (15, [now]) =>
    let count := Timer.count (.ofNat now) (.ofNat m.start)
    if access.read then
      return answer <| UInt64.toNat <| match register with
        | .count => count
        | .remaining => timer.readRemaining count
        | .control => timer.readControl count
        | .compare => timer.compare
    let timer := match register with
      | .count => timer
      | .remaining => timer.writeRemaining count (word 3)
      | .control => timer.writeControl (word 3)
      | .compare => { timer with compare := word 3 }
    change fun m => { m with timers := m.timers.set! processor timer }
    return answer 0
  | _, _ =>
    wrong "did not ask for what the answer depends on"
    return []

/-- The guest left, and which answers are right. -/
def judgeExit (words : Array UInt64) : Judging Unit := do
  judgeTurn
  let j ← get
  let word i := words.getD i 0
  let (processor, esr, operand) := ((word 0).toNat, word 1, word 3)
  let answers (what : String) (answers : List (List Nat)) : Judging Unit := do
    seen s!"exit: {what}"
    modify fun j => { j with reply := answers }
  let later (what : String) : Judging Unit := do
    seen s!"exit: {what}"
    modify fun j => { j with asks := some words }
  modify fun j => { j with expected := [], reply := [], asks := none, told := none }
  ask processor none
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
    if outcome == .stop then
      change fun m => { m with timers := m.timers.set! processor .reset }
    answers "power call" [match outcome with
      | .answer value => [1, value.toNat]
      | .start target entry context => [3, target, entry.toNat, context.toNat]
      | .suspend => [2]
      | .stop => if power.all (· == .off) then [6] else [4]
      | .shutdown | .reset => [6]]
  | .secureMonitorCall | .legacyRegister | .unknown => answers "undefined" [exception .undefined words]
  | .systemRegister => later "system register"
  | kind => wrong s!"left by {reprStr kind}"

/-- The answers to an exit that depend on what the monitor asked. -/
def judgeAsked (words : Array UInt64) : Judging (List (List Nat)) := do
  let j ← get
  let word i := words.getD i 0
  let gives (loaded : UInt64 → UInt64) (value : Option Nat) : List (List Nat) :=
    [[0, value.isSome.toNat, value.elim 0 fun value => (loaded (.ofNat value)).toNat, Exit.advance (word 1)]]
  if Exit.kindOf false (word 1) == .systemRegister then judgeSystemRegister words (gives id)
  else if let some { access := some access, write, .. } := Decode.decode (word 1) then
    match resolve j.space ⟨word 2⟩ access.width write with
    | .ok place =>
      judgeOther (place.index - j.fixed.size) place.offset (word 0).toNat access.width write (word 3).toNat
        (gives access.loaded)
    | .error _ => return []
  else return []

/-- The monitor answered. -/
def judgeReply (words : Array UInt64) : Judging Unit := do
  let j ← get
  check j.expected.isEmpty fun _ => s!"did not happen: {reprStr j.expected}"
  check j.machine.asking.isNone fun _ => "answered before it asked about every interrupt"
  let answers ← match j.asks with
    | some words => judgeAsked words
    | none => pure j.reply
  let answer := words.toList.map (·.toNat)
  check (answers.contains answer) fun _ => s!"answered {answer}, and not {answers}"
  modify fun j => { j with expected := [], reply := [], asks := none, told := none }

/-- No more random numbers than the guest may have by now: so many a second, and as many at first. -/
def judgeShare (count : Nat) : Judging Unit := do
  let j ← get
  let taken := j.holding.taken
  let most := 4096 + (count - j.machine.began) / (j.holding.second / 4096)
  check (taken ≤ most) fun _ => s!"entropy: gave {taken} bytes, and not {most}"

/-- The monitor's dealings with a processor in its turn. -/
def judgeSettle (note : Note) : Judging Unit := do
  let said := note.words.toList.map (·.toNat)
  match note.kind, said with
  | 7, [processor, count, timer] =>
    judgeTurn
    modify fun j => { j with having := processor }
    judgeShare count
    ask processor (some ⟨count, timer = 1⟩)
  | 8, _ => judgeEnd (← get).having said
  | 9, [processor, due] => judgeDue processor (due = 1)
  | 18, [number, progress] => judgeProgress number progress
  | _, _ => judgeOffer (← get).having note

/-- A record. -/
def judge (note : Note) : Judging Unit := do
  modify fun j => { j with now := j.now + 1 }
  if note.kind = 1 then
    modify fun j => { j with
      begun := true
      devices := j.fixed.map fun f => { state := .reset f.device 0 }
      power := (List.range j.plan.processors).map fun i => if i = 0 then .pending else .off
      machine := {
        start := (note.words.getD 0 0).toNat
        began := (note.words.getD 0 0).toNat
        timers := .replicate j.plan.processors .reset
        distributor := .reset j.plan.processors 64
        held := .replicate j.plan.processors [] }
      holding := { second := (note.words.getD 1 0).toNat } }
  -- What a guest left behind is taken from it before it begins.
  else if !(← get).begun then return
  else if note.device = 9 then
    -- Buffers that this guest gave for a packet are done with by the time that the packet ends.  If they are not, they
    -- were refused.  The bench says so only after the turn, when it is no longer known what the packet was.
    if note.kind != 30 then judgeHeld 7
    judgeBeside note
  else match note.kind with
    | 2 => judgeExit note.words
    | 3 => judgeReply note.words
    | 4 => happens (.print (note.words.getD 0 0).toNat)
    | 5 => modify fun j => { j with power := Power.arrived j.power (note.words.getD 0 0).toNat }
    | 6 => change fun m => { m with start := (note.words.getD 0 0).toNat }
    | 7 | 8 | 9 | 18 | 19 | 27 => judgeSettle note
    | 10 | 11 | 12 | 13 | 14 => judgeTold note
    | 15 | 16 | 17 => modify fun j => { j with told := some (note.kind, note.words.toList.map (·.toNat)) }
    | 30 | 31 => judgeAccess note
    | 28 => judgeLook note.device
    | 29 =>
      let [slot, source, place, length] := note.words.toList.map (·.toNat) | wrong "not a copy"
      hold fun h => { h with copies := h.copies.push (slot, source, place, length) }
    | 32 | 33 | 34 | 35 => judgeOutside note
    | 36 => judgeCame note.device note.bytes
    | 37 => judgeShown (note.words.toList.map (·.toNat))
    | _ => judgeRing note
  asked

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
    "keyboard: chain done in queue 0",
    "pointer: chain done in queue 0", "input: tells what became of what was lost", "screen: done",
    "screen: refused", "screen: said its size", "screen: copied", "screen: shows something",
    "sockets: packet passed on", "sockets: packet received", "sockets: packet answered",
    "sockets: packet dropped",
    "exit: access to nothing", "exit: fetch from nothing", "exit: clock", "exit: watchdog",
    "exit: interrupt controller", "system register: identification", "system register: zero",
    "system register: timer", "system register: undefined", "interrupts: offered",
    "interrupts: offered, the physical timer's", "interrupts: offered, the watchdog's", "clock: set",
    "interrupts: acknowledged", "interrupts: done", "interrupts: taken back",
    "interrupts: made way for another", "interrupts: waits until another processor lets go",
    "interrupts: another processor is due"]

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
