-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Prelude

/-!
# Virtio device formats: the core

The code that runs.  `Odo.Refinement.VirtioDevice` proves that it answers as
`Odo.Spec.VirtioDevice` does.
-/

namespace Odo.Core.VirtioDevice

/-- What a guest reads from a device's configuration space, which is given as the 8 bytes that
the aligned access of `size` bytes at `offset` falls in. -/
@[export odo_core_device_configuration]
def configuration (offset size word : UInt64) : UInt64 :=
  let field := word >>> ((offset &&& 7) * 8)
  if size == 1 then field &&& 0xff
  else if size == 2 then field &&& 0xffff
  else if size == 4 then field &&& 0xffffffff
  else field

/-- Whether whole sectors, `length` bytes from `sector`, are no more than one request moves, which is 62
buffers of 64 KiB, and all below `capacity`. -/
@[inline] def fits (capacity sector length : UInt64) : Bool :=
  length &&& 511 == 0 && length ≤ 4063232 && length >>> 9 ≤ capacity && sector ≤ capacity - (length >>> 9)

/-- What a block device does with a request.  `kind` and `sector` are the header's two words,
which mean nothing if `readable` is less than 16.

The answer is 0 to refuse it, 1 to read, 2 to write, 3 to flush, 4 to give the name, 5 to say
that it failed and 6 that there is no such request. -/
@[export odo_core_device_block]
def block (capacity kind sector readable writable : UInt64) : UInt64 :=
  if writable == 0 || readable < 16 then 0
  else
    let kind := kind &&& 0xffffffff
    if kind == 0 then if fits capacity sector (writable - 1) then 1 else 5
    else if kind == 1 then if fits capacity sector (readable - 16) then 2 else 5
    else if kind == 4 then 3
    else if kind == 8 then if writable == 21 then 4 else 5
    else 6

/-- What a network device does with a chain that its driver sends.  `header` is the header's
first 8 bytes, which mean nothing if `readable` is less than 12.

The answer is 0 to refuse it, 1 to drop what is in it, and else the frame's length. -/
@[export odo_core_device_network_send]
def networkSend (header readable writable : UInt64) : UInt64 :=
  if readable < 12 || header &&& 0xffff != 0 || writable != 0 then 0
  else if 14 ≤ readable - 12 && readable - 12 ≤ 1518 then readable - 12
  else 1

/-- 1 if a frame and its header fit in a chain that the driver gave to receive one. -/
@[export odo_core_device_network_fits]
def networkFits (writable length : UInt64) : UInt64 :=
  if 12 ≤ writable && length ≤ writable - 12 then 1 else 0

end Odo.Core.VirtioDevice
