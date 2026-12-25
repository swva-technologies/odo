-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.MemoryMap

/-!
# The split virtqueue: specification

How a device takes buffers from a queue and gives them back (Virtual I/O
Device 1.2, section 2.7).  The queue is three areas of the guest's memory: a
table of 16-byte descriptors, the available ring and the used ring.

**The memory is hostile.**  Another processor of the guest can rewrite any of it
between two reads.  So a walk is given a `Reads`: whatever the `k`-th
descriptor read returned.  Nothing relates one read to the next, or a read to
an earlier one of the same descriptor.  The theorems hold for every `Reads`,
and so for every way the guest can interfere.  They also say what a walk may
rely on: each descriptor is read once, and what is checked is what is used.

**A chain** is accepted only if its descriptors are different entries of the
table, so it is acyclic and no longer than the queue; each buffer lies in one
region of RAM; the buffers the device writes follow all those it reads; and
they come to at most 2^32 bytes.  Indirect descriptors are a feature this
device does not offer, so one is refused.

A refusal is a broken driver: the device stops and asks to be reset.
-/

namespace Odo.Spec.Virtqueue

open Odo.Spec.MemoryMap

/-- A descriptor as it was read. -/
structure Descriptor where
  /-- The buffer's guest-physical address. -/
  address : UInt64
  /-- Its length in bytes. -/
  length : UInt32
  /-- `VIRTQ_DESC_F_NEXT` (1), `WRITE` (2) and `INDIRECT` (4). -/
  flags : UInt16
  /-- The next descriptor, if `NEXT` is set. -/
  next : UInt16
  deriving DecidableEq, Repr

/-- The chain goes on. -/
def Descriptor.goesOn (d : Descriptor) : Bool := d.flags &&& 1 != 0
/-- The device writes the buffer, and does not read it. -/
def Descriptor.writable (d : Descriptor) : Bool := d.flags &&& 2 != 0
/-- The buffer holds descriptors. -/
def Descriptor.indirect (d : Descriptor) : Bool := d.flags &&& 4 != 0

/-- What memory answered: `reads k i` is what the `k`-th descriptor read of a
walk returned, when it asked for entry `i`. -/
abbrev Reads := Nat → Nat → Descriptor

/-- One accepted buffer. -/
structure Buffer where
  /-- The table entry it came from. -/
  entry : Nat
  /-- Where it is in the guest's map. -/
  place : Place
  /-- Its length in bytes. -/
  length : Nat
  /-- Whether the device writes it. -/
  writable : Bool
  deriving DecidableEq, Repr

/-- Why a chain was refused. -/
inductive Refusal where
  /-- An entry number is not below the queue's size. -/
  | entryOutOfRange
  /-- An entry was named twice. -/
  | cycle
  /-- A descriptor is indirect. -/
  | indirect
  /-- A buffer the device reads follows one it writes. -/
  | order
  /-- A buffer is not in one region of RAM. -/
  | outOfBounds
  /-- The buffers come to more than 2^32 bytes. -/
  | tooLong
  /-- The driver published more chains than the queue holds. -/
  | overrun
  deriving DecidableEq, Repr

/-- The bytes in a chain. -/
def total : List Buffer → Nat
  | [] => 0
  | b :: rest => b.length + total rest

/-- Checks one descriptor against the buffers accepted before it, the latest
first. -/
def accept (m : Map) (size : Nat) (sofar : List Buffer) (entry : Nat) (d : Descriptor) :
    Except Refusal Buffer :=
  if size ≤ entry then .error .entryOutOfRange
  else if sofar.any (·.entry == entry) then .error .cycle
  else if d.indirect then .error .indirect
  else if !d.writable && sofar.any (·.writable) then .error .order
  else if 2 ^ 32 < d.length.toNat + total sofar then .error .tooLong
  else match resolveRam m ⟨d.address⟩ d.length.toNat with
    | .error _ => .error .outOfBounds
    | .ok p => .ok ⟨entry, p, d.length.toNat, d.writable⟩

/-- Walks a chain from `entry`.  `sofar` holds what was accepted, the latest
first, and its length is the number of reads made.  `fuel` bounds the steps. -/
def walkFrom (m : Map) (size : Nat) (reads : Reads) :
    (fuel : Nat) → (sofar : List Buffer) → (entry : Nat) → Except Refusal (List Buffer)
  | 0, _, _ => .error .cycle
  | fuel + 1, sofar, entry =>
    let d := reads sofar.length entry
    match accept m size sofar entry d with
    | .error e => .error e
    | .ok b =>
      if d.goesOn then walkFrom m size reads fuel (b :: sofar) d.next.toNat
      else .ok (b :: sofar).reverse

/-- Walks the chain that starts at `head`, in a queue of `size` entries.  It
takes at most `size + 1` steps, a number the guest does not choose per
request. -/
def walk (m : Map) (size : Nat) (reads : Reads) (head : Nat) : Except Refusal (List Buffer) :=
  walkFrom m size reads (size + 1) [] head

/-! ## The rings -/

/-- How many chains wait, from the index the driver published and the device's
own, both counting modulo 2^16.  `none` if there are more than the queue
holds, which a correct driver never causes. -/
def waiting (size : Nat) (published own : UInt16) : Option Nat :=
  let n := (published - own).toNat
  if n ≤ size then some n else none

/-- The ring position an index means. -/
def slot (size : Nat) (index : UInt16) : Nat := index.toNat % size

/-- Whether to notify the other side, which asked to hear when index `event` is
passed (`VIRTIO_F_EVENT_IDX`): the index moved from `old` to `new`. -/
def crosses (event old new : UInt16) : Bool := decide (new - event - 1 < new - old)

/-- How far a device has got in a queue of `size` entries. -/
structure Position where
  /-- The queue's size. -/
  size : Nat
  /-- How many chains it took, modulo 2^16. -/
  taken : UInt16
  /-- How many it gave back, modulo 2^16. -/
  returned : UInt16
  /-- How many of those it gave back since it last asked whether to interrupt. -/
  owed : Nat
  deriving DecidableEq, Repr

/-- A chain and the entry it starts at. -/
structure Chain where
  /-- The first entry, by which the driver knows the chain. -/
  head : Nat
  /-- Its buffers in order. -/
  buffers : List Buffer
  deriving DecidableEq, Repr

/-- Takes the next chain, if one waits.  `published` is what the driver's index read
as, and `heads` what each place of the available ring did; only one is read. -/
def take (m : Map) (p : Position) (published : UInt16) (heads : Nat → UInt16) (reads : Reads) :
    Except Refusal (Option Chain × Position) :=
  match waiting p.size published p.taken with
  | none => .error .overrun
  | some 0 => .ok (none, p)
  | some _ =>
    let head := (heads (slot p.size p.taken)).toNat
    match walk m p.size reads head with
    | .error e => .error e
    | .ok buffers => .ok (some ⟨head, buffers⟩, { p with taken := p.taken + 1 })

/-- What giving a chain back writes to the used ring: first the element, then the
index, which tells the driver that the element is there. -/
structure Return where
  /-- The place in the ring. -/
  place : Nat
  /-- The chain's first entry, and the number of bytes the device wrote above it. -/
  element : Nat
  /-- The index that covers it. -/
  index : UInt16
  deriving DecidableEq, Repr

/-- Gives back the chain that started at `head`, after writing `written` bytes to it. -/
def give (p : Position) (head : Nat) (written : UInt32) : Return × Position :=
  (⟨slot p.size p.returned, head + 2 ^ 32 * written.toNat, p.returned + 1⟩,
    { p with returned := p.returned + 1, owed := p.owed + 1 })

/-! ## Who is told, and when

Each side can say when it wants to hear from the other.  With `VIRTIO_F_EVENT_IDX` it
names the index whose passing it waits for.  Without it, a driver can only say that it
wants no interrupts at all, and it always tells the device. -/

/-- What a driver asks of the device, as it was read. -/
inductive Wish where
  /-- `VIRTIO_F_EVENT_IDX` was agreed: the driver's `used_event`. -/
  | index (event : UInt16)
  /-- It was not: the available ring's flags, of which bit 0 is
  `VIRTQ_AVAIL_F_NO_INTERRUPT`. -/
  | flags (word : UInt16)
  deriving DecidableEq, Repr

/-- Whether to interrupt the driver for the chains given back since this was last asked. -/
def signal (p : Position) (wish : Wish) : Bool × Position :=
  (match wish with
    | .index event => decide ((event - (p.returned - .ofNat p.owed)).toNat < p.owed)
    | .flags word => decide (0 < p.owed) && word &&& 1 == 0,
    { p with owed := 0 })

/-- What a device writes as `avail_event` before it sleeps: it waits for the chain that it
would take next. -/
def listen (p : Position) : UInt16 := p.taken

/-! ## What holds -/

/-- What every accepted chain satisfies, the latest buffer first. -/
structure Sound (m : Map) (size : Nat) (chain : List Buffer) : Prop where
  /-- Every entry is in the table. -/
  inTable : ∀ b ∈ chain, b.entry < size
  /-- No entry appears twice. -/
  distinct : (chain.map (·.entry)).Nodup
  /-- Every buffer lies in one region of RAM. -/
  inRam : ∀ b ∈ chain, ∃ e, m[b.place.index]? = some e ∧ e.use = .ram ∧
    b.place.offset + b.length ≤ e.region.size.toNat
  /-- After a buffer the device writes come only more of the same. -/
  ordered : chain.Pairwise fun later earlier => earlier.writable = true → later.writable = true
  /-- They come to at most 2^32 bytes. -/
  bounded : total chain ≤ 2 ^ 32

/-- One accepted descriptor extends a sound chain to a sound chain. -/
theorem accept_sound {m : Map} (wf : WellFormed m) {size : Nat} {sofar : List Buffer}
    {entry : Nat} {d : Descriptor} {b : Buffer} (hs : Sound m size sofar)
    (h : accept m size sofar entry d = .ok b) : Sound m size (b :: sofar) := by
  unfold accept at h
  split at h
  · cases h
  rename_i hentry
  split at h
  · cases h
  rename_i hcycle
  split at h
  · cases h
  split at h
  · cases h
  rename_i horder
  split at h
  · cases h
  rename_i hlong
  split at h
  · cases h
  rename_i p hp
  cases h
  obtain ⟨e, he, hu, _, hle, _⟩ := resolveRam_in_bounds wf hp
  simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and] at hcycle
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, not_and, not_exists] at horder
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.lt_of_not_le hentry
    · exact hs.inTable x hx
  · refine List.nodup_cons.mpr ⟨fun hmem => ?_, hs.distinct⟩
    obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hmem
    exact hcycle x hx hxe
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨e, he, hu, hle⟩
    · exact hs.inRam x hx
  · refine List.pairwise_cons.mpr ⟨fun x hx hw => ?_, hs.ordered⟩
    refine Decidable.byContradiction fun hn => ?_
    exact horder (Bool.eq_false_iff.mpr hn) x hx hw
  · exact Nat.le_of_not_lt hlong

/-- An accepted chain is sound, whatever the reads returned. -/
theorem walkFrom_sound {m : Map} (wf : WellFormed m) {size : Nat} {reads : Reads} :
    ∀ (fuel : Nat) (sofar : List Buffer) (entry : Nat) {chain : List Buffer},
      Sound m size sofar → walkFrom m size reads fuel sofar entry = .ok chain →
        Sound m size chain.reverse
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, sofar, entry, chain, hs, h => by
    unfold walkFrom at h
    simp only at h
    split at h
    · cases h
    · rename_i b hb
      have hs' := accept_sound wf hs hb
      split at h
      · exact walkFrom_sound wf fuel (b :: sofar) _ hs' h
      · cases h
        rwa [List.reverse_reverse]

/-- Numbers below `n` with none repeated are at most `n` many. -/
theorem nodup_length_le : ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n
  | 0, l, _, h => by
    cases l with
    | nil => exact Nat.le_refl 0
    | cons x _ => exact absurd (h x List.mem_cons_self) (Nat.not_lt_zero x)
  | n + 1, l, hd, h => by
    have ih := nodup_length_le n (l.erase n) (hd.erase n) fun x hx => by
      have := h x (List.mem_of_mem_erase hx)
      have hne : x ≠ n := fun he => hd.not_mem_erase (he ▸ hx)
      omega
    rw [List.length_erase] at ih
    split at ih <;> omega

/-- **What an accepted chain is, against any memory.**  Its entries are in the
table and none repeats, so it is acyclic and no longer than the queue; every
buffer lies in one region of RAM; the readable buffers come first; and it is
not empty. -/
theorem walk_sound {m : Map} (wf : WellFormed m) {size : Nat} {reads : Reads} {head : Nat}
    {chain : List Buffer} (h : walk m size reads head = .ok chain) :
    chain.length ≤ size ∧ (chain.map (·.entry)).Nodup ∧ (∀ b ∈ chain, b.entry < size) ∧
      (∀ b ∈ chain, ∃ e, m[b.place.index]? = some e ∧ e.use = .ram ∧
        b.place.offset + b.length ≤ e.region.size.toNat) ∧
      chain.Pairwise (fun earlier later => earlier.writable = true → later.writable = true) ∧
      total chain.reverse ≤ 2 ^ 32 := by
  have hs := walkFrom_sound wf (size + 1) [] head
    ⟨by simp, List.nodup_nil, by simp, List.Pairwise.nil, Nat.zero_le _⟩ h
  have hd : (chain.map (·.entry)).Nodup := by
    have := hs.distinct
    rw [List.map_reverse] at this
    exact (List.pairwise_reverse.mp this).imp Ne.symm
  have ht : ∀ b ∈ chain, b.entry < size := fun b hb => hs.inTable b (List.mem_reverse.mpr hb)
  refine ⟨?_, hd, ht, fun b hb => hs.inRam b (List.mem_reverse.mpr hb),
    List.pairwise_reverse.mp hs.ordered, hs.bounded⟩
  have := nodup_length_le size (chain.map (·.entry)) hd fun x hx => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact ht b hb
  rwa [List.length_map] at this

/-- A walk depends on at most `size + 1` reads, one for each position: memory
that answers those alike gives the same result, so nothing is fetched twice. -/
theorem walkFrom_single_fetch {m : Map} {size : Nat} {reads reads' : Reads} :
    ∀ (fuel : Nat) (sofar : List Buffer) (entry : Nat),
      (∀ k i, sofar.length ≤ k → k < sofar.length + fuel → reads k i = reads' k i) →
        walkFrom m size reads fuel sofar entry = walkFrom m size reads' fuel sofar entry
  | 0, _, _, _ => rfl
  | fuel + 1, sofar, entry, h => by
    unfold walkFrom
    simp only [h sofar.length entry (Nat.le_refl _) (by omega)]
    split
    · rfl
    · split
      · refine walkFrom_single_fetch fuel _ _ fun k i hk hk' => h k i ?_ ?_ <;>
          simp only [List.length_cons] at hk hk' <;> omega
      · rfl

/-- A chain that is taken starts at an entry of the table, and is what `walk` accepts. -/
theorem take_walks {m : Map} {p p' : Position} {published : UInt16} {heads : Nat → UInt16}
    {reads : Reads} {c : Chain} (h : take m p published heads reads = .ok (some c, p')) :
    walk m p.size reads c.head = .ok c.buffers ∧ p' = { p with taken := p.taken + 1 } := by
  unfold take at h
  split at h
  · cases h
  · cases h
  · simp only at h
    split at h
    · cases h
    · rename_i hw
      cases h
      exact ⟨hw, rfl⟩

/-- `crosses` is right: with `event` the `k`-th index from `old`, a move of
fewer than 2^16 notifies exactly when it passes that index. -/
theorem crosses_iff (old event : UInt16) (moved : Nat) (h : moved < 2 ^ 16) :
    crosses event old (old + UInt16.ofNat moved) = true ↔ (event - old).toNat < moved := by
  have ho := old.toNat_lt
  have he := event.toNat_lt
  simp only [crosses, decide_eq_true_eq, UInt16.lt_iff_toNat_lt, UInt16.toNat_sub, UInt16.toNat_add,
    UInt16.toNat_ofNat', UInt16.toNat_one]
  omega

/-- **An interrupt is sent exactly when one is due**: when the chain whose index the
driver named is among those given back since this was last asked, however many they are. -/
theorem signal_iff (p : Position) (event : UInt16) :
    (signal p (.index event)).1 = true ↔
      ∃ k < p.owed, p.returned - .ofNat p.owed + .ofNat k = event := by
  simp only [signal, decide_eq_true_eq]
  generalize p.returned - .ofNat p.owed = old
  constructor
  · intro h
    refine ⟨_, h, ?_⟩
    rw [UInt16.ofNat_toNat, UInt16.add_comm, UInt16.sub_add_cancel]
  · rintro ⟨k, hk, rfl⟩
    refine Nat.lt_of_le_of_lt ?_ hk
    rw [UInt16.add_comm, UInt16.add_sub_cancel, UInt16.toNat_ofNat']
    exact Nat.mod_le _ _

/-- For fewer than 2^16 chains that is the test the virtio standard gives. -/
theorem signal_eq_crosses (p : Position) (event : UInt16) (h : p.owed < 2 ^ 16) :
    (signal p (.index event)).1 = crosses event (p.returned - .ofNat p.owed) p.returned := by
  rw [Bool.eq_iff_iff]
  have := crosses_iff (p.returned - .ofNat p.owed) event p.owed h
  rw [UInt16.sub_add_cancel] at this
  rw [this, signal, decide_eq_true_eq]

/-- **A device that sleeps is woken.**  It wrote `listen` and then saw that no chain
waits.  The driver, which last asked when its index was `old`, publishes `more` chains:
its own test says to tell the device. -/
theorem listen_hears (p : Position) {old : UInt16} {before more : Nat}
    (hold : old + .ofNat before = p.taken) (hmore : 0 < more) (h : before + more < 2 ^ 16) :
    crosses (listen p) old (p.taken + .ofNat more) = true := by
  have := crosses_iff old (listen p) (before + more) h
  rw [UInt16.ofNat_add, ← UInt16.add_assoc, hold] at this
  rw [this, listen, ← hold, UInt16.add_comm, UInt16.add_sub_cancel, UInt16.toNat_ofNat']
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

end Odo.Spec.Virtqueue
