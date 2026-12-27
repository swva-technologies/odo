-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# The virtio-mmio transport: the core

The code that runs.  A device's state is four words, and four for each queue:

| Place | Word | Low half | High half |
|---|---|---|---|
| 0 | `status` | the status register in bits 7:0, but bit 5 is set, and bit 6 not, while a reset waits for the device; `InterruptStatus` in 9:8 | |
| 1 | `halves` | which half of the offered features is read | which of the taken is written |
| 2 | `turn` | the selected queue | the configuration's generation |
| 3 | `taken` | the features taken | |
| 4 | `shape` | the queue's size | 1 if it is enabled |
| 5, 6, 7 | the descriptor table, the available ring, the used ring | | |

`Odo.Refinement.VirtioTransport` states the calls that the Rust face makes and proves
that they do what `Odo.Spec.VirtioTransport` says.
-/

namespace Odo.Core.VirtioTransport

/-- What a write of `width` bytes to a register concerns: the place of the one word
that `write` replaces, or 8 for the status register, 9 to enable a queue, 10 to notify
one and 11 for nothing. -/
@[export odo_core_transport_place]
def place (offset width : UInt64) : UInt64 :=
  if width != 4 then 11
  else if offset == 0x50 then 10
  else if offset == 0x64 then 0
  else if offset == 0x70 then 8
  else if offset == 0x14 || offset == 0x24 then 1
  else if offset == 0x30 then 2
  else if offset == 0x20 then 3
  else if offset == 0x38 then 4
  else if offset == 0x44 then 9
  else if offset == 0x80 || offset == 0x84 then 5
  else if offset == 0x90 || offset == 0x94 then 6
  else if offset == 0xa0 || offset == 0xa4 then 7
  else 11

/-- `old` with its low half replaced. -/
@[inline] def low (old value : UInt64) : UInt64 :=
  old / 0x100000000 * 0x100000000 + value % 0x100000000

/-- `old` with its high half replaced. -/
@[inline] def high (old value : UInt64) : UInt64 :=
  old % 0x100000000 + value * 0x100000000

/-- The word at a register's place after a write to it, for places 0 to 7.  `shape` is
the selected queue's. -/
@[export odo_core_transport_write]
def write (offset value old status halves shape : UInt64) : UInt64 :=
  if offset == 0x64 then old ^^^ (old &&& (value &&& 3) <<< 8)
  else if offset == 0x14 || offset == 0x30 then low old value
  else if offset == 0x24 then high old value
  else if offset == 0x20 then
    if status &&& 15 != 3 then old
    else if halves / 0x100000000 == 0 then low old value
    else if halves / 0x100000000 == 1 then high old value
    else old
  else if status &&& 15 != 11 || 0x100000000 ≤ shape then old
  else if offset &&& 4 == 0 then low old value
  else high old value

/-- The status word after a write to the status register, with a number above bit 16: 0 if
the device is told nothing, 1 if it was reset, 2 if it may start, 3 if it was reset while
it ran and must let go of its queues, and 4 if it was reset and is letting go already. -/
@[export odo_core_transport_status]
def status (status value offered required taken : UInt64) : UInt64 :=
  let phase := status &&& 15
  let bits := value &&& 0xbf
  if value &&& 0xff == 0 then
    if status &&& 0x20 != 0 then 0x40020 else if phase == 15 then 0x30020 else 0x10000
  else if bits == phase + 128 then status ||| 128
  else if status &&& 0xe0 != 0 then status
  else if phase == 11 then if bits == 15 then status + 0x20004 else status
  else if phase == 3 then
    if bits == 11 && (taken &&& offered == taken && required &&& taken == required &&
        taken &&& 0x100000000 != 0) then status + 8
    else status
  else if phase != 15 && bits == 2 * phase + 1 then status + phase + 1
  else status

/-- The length of a queue's descriptor table (`which` 0), available ring (1) or used
ring (2), or 0 if the queue's size or the address is not one the device can use. -/
@[export odo_core_transport_area]
def area (which address shape limit : UInt64) : UInt64 :=
  let size := shape % 0x100000000
  if size == 0 || limit < size || size &&& (size - 1) != 0 then 0
  else if which == 0 then if address % 16 == 0 then 16 * size else 0
  else if which == 1 then if address % 2 == 0 then 6 + 2 * size else 0
  else if address % 4 == 0 then 6 + 8 * size
  else 0

/-- A queue's shape after a write to `QueueReady`.  `usable` is 1 if the device can use
all three of its areas.  A running device's queue stays enabled until `stopped`. -/
@[export odo_core_transport_enable]
def enable (status value shape usable : UInt64) : UInt64 :=
  if value &&& 1 == 0 then if status &&& 15 == 15 then shape else shape % 0x100000000
  else if status &&& 15 == 11 && usable == 1 then shape % 0x100000000 + 0x100000000
  else shape

/-- Whether a write to `QueueReady` asks the device to let go of the queue, 1 or 0. -/
@[export odo_core_transport_stops]
def stops (status value shape : UInt64) : UInt64 :=
  if value &&& 1 == 0 && status &&& 15 == 15 && 0x100000000 ≤ shape then 1 else 0

/-- A queue's shape once the device has let go of it. -/
@[export odo_core_transport_stopped]
def stopped (status shape : UInt64) : UInt64 :=
  if status &&& 15 == 15 then shape % 0x100000000 else shape

/-- Whether the device hears of a queue that the driver notifies, 1 or 0. -/
@[export odo_core_transport_hears]
def hears (status shape : UInt64) : UInt64 :=
  if status &&& 0x4f == 15 && 0x100000000 ≤ shape then 1 else 0

/-- The status word after the device used a buffer (`cause` 0), changed its
configuration (1), cannot go on (2) or has let go of every queue (3). -/
@[export odo_core_transport_signal]
def signal (status cause : UInt64) : UInt64 :=
  if cause == 0 then status ||| 0x100
  else if cause == 1 then status ||| 0x200
  else if cause == 2 then
    if status &&& 15 == 15 then status ||| 0x240 else status ||| 0x40
  else status &&& 0xffffffffffffffdf

/-- The `turn` word with the next generation. -/
@[export odo_core_transport_renew]
def renew (turn : UInt64) : UInt64 := turn + 0x100000000

/-- The `turn` word after a reset: the generation goes on. -/
@[export odo_core_transport_reset]
def reset (turn : UInt64) : UInt64 := turn / 0x100000000 * 0x100000000

/-- Whether the interrupt line is up, 1 or 0. -/
@[export odo_core_transport_line]
def line (status : UInt64) : UInt64 := if 0x100 ≤ status then 1 else 0

/-- Reads a register.  `identity` is the device's kind, with its vendor in the high
half; `limit` and `shape` are the selected queue's, or 0 if there is none. -/
@[export odo_core_transport_read]
def read (offset width status halves turn identity offered limit shape : UInt64) : UInt64 :=
  if width != 4 then 0
  else if offset == 0x60 then status / 0x100
  else if offset == 0x70 then
    if status &&& 0x20 == 0 then status % 0x100 else (status ||| 0x40) &&& 0xdf
  else if offset == 0xfc then turn / 0x100000000
  else if offset == 0x00 then 0x74726976
  else if offset == 0x04 then 2
  else if offset == 0x08 then identity % 0x100000000
  else if offset == 0x0c then identity / 0x100000000
  else if offset == 0x10 then
    if halves % 0x100000000 == 0 then offered % 0x100000000
    else if halves % 0x100000000 == 1 then offered / 0x100000000
    else 0
  else if offset == 0x34 then limit
  else if offset == 0x44 then shape / 0x100000000
  else if offset == 0xb0 || offset == 0xb4 || offset == 0xb8 || offset == 0xbc then 0xffffffff
  else 0

end Odo.Core.VirtioTransport
