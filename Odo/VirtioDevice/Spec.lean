-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Decode.Spec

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

/-- The longest buffer that a device tells its driver to put in a request. -/
def longestBuffer : Nat := 65536

/-- The most buffers of data that it tells it to put in one: a queue of 64 entries has room for them,
the header and the status. -/
def mostBuffers : Nat := 62

/-- The most bytes that one request moves.  A driver that keeps to what the device told it never asks for
more.  The buffers of a chain may all be the same memory, so nothing else limits what a small guest asks
for at once. -/
def longestTransfer : Nat := mostBuffers * longestBuffer

/-- Whether a transfer of `length` bytes from `sector` is one the device can
make: whole sectors, no more than one request moves, and all of them within its capacity. -/
def transferOk (capacity sector length : Nat) : Bool :=
  length % 512 == 0 && decide (length ≤ longestTransfer) &&
    decide (sector + length / 512 ≤ capacity)

/-- What a block device does with one request. -/
inductive BlockAction where
  /-- Nothing: the driver gave no room for a header or for a status, so it is broken. -/
  | refuse
  /-- Put this many bytes from this sector in the buffers it writes. -/
  | read (sector length : Nat)
  /-- Put this many bytes of the buffers it reads, after the header, at this sector. -/
  | write (sector length : Nat)
  /-- Make earlier writes durable. -/
  | flush
  /-- Put its name in the buffers it writes. -/
  | name
  /-- Only say how the request ended. -/
  | answer (status : BlockStatus)
  deriving DecidableEq, Repr

/-- The bytes in a block device's name. -/
def blockName : Nat := 20

/-- What a device of `capacity` sectors does with a chain of buffers.  `bytes` is its copy of
the header, from the first of the `readable` bytes that it may read.  The last of the
`writable` bytes that it may write is for the status.  How the bytes are split over buffers
means nothing. -/
def blockAction (capacity : Nat) (bytes : List UInt8) (readable writable : Nat) : BlockAction :=
  if writable = 0 then .refuse
  else match parseBlock bytes with
    | .error _ => .refuse
    | .ok (.read sector) =>
      if transferOk capacity sector (writable - 1) then .read sector (writable - 1)
      else .answer .failed
    | .ok (.write sector) =>
      if transferOk capacity sector (readable - blockHeader) then
        .write sector (readable - blockHeader)
      else .answer .failed
    | .ok .flush => .flush
    | .ok .name => if writable - 1 = blockName then .name else .answer .failed
    | .ok .unsupported => .answer .unsupported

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

/-- The shortest frame that a device takes, which is only the two addresses and the type, and the
longest: 1500 bytes after those and the mark of a virtual network. -/
def shortestFrame : Nat := 14

/-- The longest. -/
def longestFrame : Nat := 1518

/-- What a network device does with a chain of buffers that its driver sends. -/
inductive NetworkAction where
  /-- Nothing: there is no header, it uses what was not offered, or the driver gave a buffer to
  write.  So the driver is broken. -/
  | refuse
  /-- Give the chain back, and forget what is in it: no frame has that length. -/
  | drop
  /-- Take the frame of this many bytes that follows the header. -/
  | send (length : Nat)
  deriving DecidableEq, Repr

/-- What a device does with a chain that its driver sends.  `bytes` is its copy of the header,
from the first of the `readable` bytes. -/
def networkAction (bytes : List UInt8) (readable writable : Nat) : NetworkAction :=
  match parseNetwork bytes with
  | .error _ => .refuse
  | .ok () =>
    let length := readable - networkHeader
    if writable ≠ 0 then .refuse
    else if shortestFrame ≤ length ∧ length ≤ longestFrame then .send length
    else .drop

/-- Whether a frame and its header fit in a chain that the driver gave to receive one.  A device
offers no way to split a frame over several. -/
def networkFits (writable length : Nat) : Bool := decide (networkHeader + length ≤ writable)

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

end Odo.Spec.VirtioDevice
