-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Spec.Decode

/-!
# Virtio device formats: specification

What each device type puts in its configuration space, and what the headers of
its requests say (Virtual I/O Device 1.2, sections 5.1 to 5.4 and 5.10).
Every number is little-endian.

A header is parsed from a list of bytes, which is the copy the device took of
the guest's buffer.  Each parser is total: a header that is too short, or that
asks for something no offered feature allows, has a defined refusal.

| Device | Identifier | Configuration | Request header |
|---|---|---|---|
| network | 1 | address, status, queue pairs, MTU | 12 bytes, no offload allowed |
| block | 2 | capacity, limits, block size | 16 bytes: type, sector |
| console | 3 | columns, rows | none |
| entropy | 4 | none | none |
| socket | 19 | the guest's address | 44 bytes |
-/

namespace Odo.Spec.VirtioDevice

open Odo.Spec.Decode (Width)

/-- The little-endian number in `count` bytes from `at`; bytes past the end are
zero. -/
def number (bytes : List UInt8) (start : Nat) : (count : Nat) → Nat
  | 0 => 0
  | count + 1 => (bytes[start]?.getD 0).toNat + 256 * number bytes (start + 1) count

/-- A number as `count` little-endian bytes. -/
def encode : (count : Nat) → Nat → List UInt8
  | 0, _ => []
  | count + 1, v => UInt8.ofNat v :: encode count (v / 256)

/-- A read of a configuration space; bytes past its end are zero. -/
def readConfiguration (space : List UInt8) (offset : Nat) (width : Width) : Nat :=
  number space offset width.bytes

/-- Why a request header was refused. -/
inductive Refusal where
  /-- There are fewer bytes than the header has. -/
  | short
  /-- It uses a feature that was not offered. -/
  | notOffered
  /-- It names an operation or a type that does not exist. -/
  | unknown
  deriving DecidableEq, Repr

/-! ## Console -/

/-- The console's configuration: the window's size, one port, and the emergency
write register, which is not offered. -/
def consoleConfiguration (columns rows : Nat) : List UInt8 :=
  encode 2 columns ++ encode 2 rows ++ encode 4 1 ++ encode 4 0

/-! ## Block -/

/-- What a block device tells the driver. -/
structure BlockLimits where
  /-- Its size in 512-byte sectors. -/
  capacity : Nat
  /-- The longest buffer in a request. -/
  bufferLimit : Nat
  /-- The most buffers in a request. -/
  bufferCount : Nat
  /-- The size of a block in bytes. -/
  blockSize : Nat
  deriving DecidableEq, Repr

/-- The block device's configuration, to the end of `blk_size`.  The geometry is
not offered. -/
def blockConfiguration (l : BlockLimits) : List UInt8 :=
  encode 8 l.capacity ++ encode 4 l.bufferLimit ++ encode 4 l.bufferCount ++ encode 4 0 ++
    encode 4 l.blockSize

/-- What a block request asks for. -/
inductive BlockRequest where
  /-- Read from this sector. -/
  | read (sector : Nat)
  /-- Write from this sector. -/
  | write (sector : Nat)
  /-- Make earlier writes durable. -/
  | flush
  /-- Read the device's 20-byte name. -/
  | name
  /-- A type the device answers with `unsupported`. -/
  | unsupported
  deriving DecidableEq, Repr

/-- The bytes in a block request's header. -/
def blockHeader : Nat := 16

/-- Parses a block request's header: the type, a reserved word, the sector. -/
def parseBlock (bytes : List UInt8) : Except Refusal BlockRequest :=
  if bytes.length < blockHeader then .error .short
  else
    let sector := number bytes 8 8
    match number bytes 0 4 with
    | 0 => .ok (.read sector)
    | 1 => .ok (.write sector)
    | 4 => .ok .flush
    | 8 => .ok .name
    | _ => .ok .unsupported

/-- How a block request ended: the byte that follows its data. -/
inductive BlockStatus where
  /-- It was done. -/
  | done
  /-- It failed. -/
  | failed
  /-- The device does not do such requests. -/
  | unsupported
  deriving DecidableEq, Repr

/-- A status as its byte. -/
def BlockStatus.code : BlockStatus → UInt8
  | .done => 0
  | .failed => 1
  | .unsupported => 2

/-- Whether a transfer of `length` bytes from `sector` is one the device can
make: whole sectors, all of them within its capacity. -/
def transferOk (capacity sector length : Nat) : Bool :=
  length % 512 == 0 && decide (sector + length / 512 ≤ capacity)

/-! ## Network -/

/-- The network device's configuration: its address, whether the link is up, one
pair of queues, and the largest packet. -/
def networkConfiguration (address : List UInt8) (up : Bool) (mtu : Nat) : List UInt8 :=
  (address ++ List.replicate 6 0).take 6 ++ encode 2 up.toNat ++ encode 2 1 ++ encode 2 mtu

/-- The bytes in a network header. -/
def networkHeader : Nat := 12

/-- Checks the header of a packet the guest sends.  No offload is offered, so its
flags and its segmentation type must be zero; the rest has no meaning then. -/
def parseNetwork (bytes : List UInt8) : Except Refusal Unit :=
  if bytes.length < networkHeader then .error .short
  else if number bytes 0 1 = 0 ∧ number bytes 1 1 = 0 then .ok ()
  else .error .notOffered

/-- The header of a packet the guest receives: no offload, in one buffer. -/
def networkReceived : List UInt8 := encode 10 0 ++ encode 2 1

/-! ## Socket -/

/-- The socket device's configuration: the guest's address. -/
def socketConfiguration (guest : Nat) : List UInt8 := encode 8 guest

/-- What a socket packet does. -/
inductive SocketOperation where
  /-- Ask for a connection. -/
  | request
  /-- Accept one. -/
  | response
  /-- Refuse or end one. -/
  | reset
  /-- Stop sending, receiving or both. -/
  | shutdown (receive send : Bool)
  /-- Carry data. -/
  | data
  /-- Say how much may be sent. -/
  | credit
  /-- Ask how much may be sent. -/
  | creditRequest
  deriving DecidableEq, Repr

/-- A socket packet's header. -/
structure SocketHeader where
  /-- The sender's address. -/
  source : Nat
  /-- The receiver's address. -/
  destination : Nat
  /-- The sender's port. -/
  sourcePort : Nat
  /-- The receiver's port. -/
  destinationPort : Nat
  /-- How many bytes of data follow. -/
  length : Nat
  /-- What it does. -/
  operation : SocketOperation
  /-- The size of the sender's receive buffer. -/
  buffer : Nat
  /-- How many bytes the sender has taken from it in all. -/
  taken : Nat
  deriving DecidableEq, Repr

/-- The bytes in a socket header. -/
def socketHeader : Nat := 44

/-- An operation code, with the flags `SHUTDOWN` uses. -/
def SocketOperation.ofCode? (code flags : Nat) : Option SocketOperation :=
  match code with
  | 1 => some .request
  | 2 => some .response
  | 3 => some .reset
  | 4 => some (.shutdown (flags.testBit 0) (flags.testBit 1))
  | 5 => some .data
  | 6 => some .credit
  | 7 => some .creditRequest
  | _ => none

/-- Parses a socket header.  Only streams (type 1) are offered.  The sender's
address must be the guest's own, so a guest cannot speak for another. -/
def parseSocket (guest : Nat) (bytes : List UInt8) : Except Refusal SocketHeader :=
  if bytes.length < socketHeader then .error .short
  else if number bytes 28 2 ≠ 1 then .error .notOffered
  else if number bytes 0 8 ≠ guest then .error .unknown
  else match SocketOperation.ofCode? (number bytes 30 2) (number bytes 32 4) with
    | none => .error .unknown
    | some operation => .ok {
        source := number bytes 0 8
        destination := number bytes 8 8
        sourcePort := number bytes 16 4
        destinationPort := number bytes 20 4
        length := number bytes 24 4
        operation := operation
        buffer := number bytes 36 4
        taken := number bytes 40 4 }

/-! ## What holds -/

/-- A number of `count` bytes is below 256^count. -/
theorem number_lt (bytes : List UInt8) : ∀ (count start : Nat),
    number bytes start count < 256 ^ count
  | 0, _ => Nat.one_pos
  | count + 1, start => by
    have ih := number_lt bytes count (start + 1)
    have hb := (bytes[start]?.getD 0).toNat_lt
    simp only [number, Nat.pow_succ]
    omega

/-- An encoded number has as many bytes as asked for. -/
theorem encode_length : ∀ (count v : Nat), (encode count v).length = count
  | 0, _ => rfl
  | count + 1, v => by simp only [encode, List.length_cons, encode_length count]

/-- A number put in a configuration space reads back, at whatever offset it was
put and whatever surrounds it. -/
theorem number_encode : ∀ (count v : Nat) (before after : List UInt8), v < 256 ^ count →
    number (before ++ encode count v ++ after) before.length count = v
  | 0, v, _, _, h => (Nat.lt_one_iff.mp h).symm
  | count + 1, v, before, after, h => by
    have ih := number_encode count (v / 256) (before ++ [UInt8.ofNat v]) after
      (Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at h; exact h))
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
      List.append_assoc, List.cons_append, List.nil_append] at ih
    simp only [number, encode, List.append_assoc, List.cons_append, ih]
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    simp only [List.getElem?_cons_zero, Option.getD_some, UInt8.toNat_ofNat']
    omega

/-- A block header parses exactly when it is long enough: no request type is
left without an answer. -/
theorem parseBlock_total (bytes : List UInt8) :
    (∃ r, parseBlock bytes = .ok r) ↔ blockHeader ≤ bytes.length := by
  unfold parseBlock
  split
  · rename_i h
    exact ⟨fun ⟨_, hr⟩ => (nomatch hr), fun hl => absurd h (Nat.not_lt.mpr hl)⟩
  · rename_i h
    refine ⟨fun _ => Nat.le_of_not_lt h, fun _ => ?_⟩
    simp only
    split <;> exact ⟨_, rfl⟩

/-- An allowed transfer stays inside the device. -/
theorem transfer_in_capacity {capacity sector length : Nat}
    (h : transferOk capacity sector length = true) :
    512 * sector + length ≤ 512 * capacity := by
  simp only [transferOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  omega

/-- An accepted packet comes from the guest that sent it, and its length is a
32-bit number. -/
theorem parseSocket_sound {guest : Nat} {bytes : List UInt8} {p : SocketHeader}
    (h : parseSocket guest bytes = .ok p) : p.source = guest ∧ p.length < 2 ^ 32 := by
  unfold parseSocket at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hg
  split at h
  · cases h
  · cases h
    exact ⟨Decidable.not_not.mp hg, number_lt bytes 4 24⟩

end Odo.Spec.VirtioDevice
