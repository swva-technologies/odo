-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/
/-!
# Sockets between machines: the core

The code that runs.  A packet's header is 44 bytes, which come as five words of 8 bytes and one of 4.
`Odo.Refinement.Socket` proves that it does as `Odo.Spec.Socket` says.
-/

namespace Odo.Core.Socket

/-- What to do with a packet from machine `own`.  Bit `j` of `reach` says that it reaches machine
`j`.  The header's words 0, 1 and 3 mean nothing if `readable` is less than 44.

The answer is 0 to refuse it, 1 to drop it, 2 to answer it with a reset, and 3 more than its
receiver to pass it on. -/
@[export odo_core_socket_judge]
def judge (own reach source destination kind readable writable : UInt64) : UInt64 :=
  if writable != 0 || readable < 44 then 0
  else if (kind >>> 32) &&& 0xffff != 1 then 2
  else if source != own + 3 || kind >>> 48 == 0 || decide ((7 : UInt64) < kind >>> 48) then 1
  else if readable - 44 < kind &&& 0xffffffff then 0
  else if kind >>> 48 != 5 && kind &&& 0xffffffff != 0 then 1
  else if 3 ≤ destination && destination - 3 < 64 && (reach >>> (destination - 3)) &&& 1 == 1 then
    destination
  else if kind >>> 48 == 3 then 1
  else 2

/-- Word `k` of the header that a receiver gets with `piece` bytes of data, or if `reset` is 1 of the
reset that machine `own` gets, by the six words of the header that `own` sent. -/
@[export odo_core_socket_word]
def word (k own reset piece source destination ports kind flags taken : UInt64) : UInt64 :=
  if reset == 1 then
    if k == 0 then destination
    else if k == 1 then own + 3
    else if k == 2 then (ports >>> 32) ||| (ports <<< 32)
    else if k == 3 then ((kind >>> 32) &&& 0xffff ||| 0x30000) <<< 32
    else 0
  else if k == 0 then source
  else if k == 1 then destination
  else if k == 2 then ports
  else if k == 3 then piece ||| ((kind >>> 32) <<< 32)
  else if k == 4 then (if kind >>> 48 == 4 then flags &&& 3 else 0) ||| ((flags >>> 32) <<< 32)
  else taken

/-- 1 more than the number of bytes, of the `left` ones, that go after the header in a chain with this
much room, or 0 if the receiver's driver is broken. -/
@[export odo_core_socket_piece]
def piece (left writable : UInt64) : UInt64 :=
  if writable < 44 || (left != 0 && writable == 44) then 0
  else if left ≤ writable - 44 then left + 1
  else writable - 43

end Odo.Core.Socket
