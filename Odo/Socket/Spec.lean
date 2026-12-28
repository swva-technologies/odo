-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/
import Odo.Manifest.Spec
import Odo.VirtioDevice.Spec

/-!
# Sockets between machines: specification

A machine with a socket device opens streams to other machines, by a number that each of them
has.  What its driver sends is packets, each with a header and maybe data
(`Odo.Spec.VirtioDevice.SocketHeader`).  The relay looks at each and does what `action` says:

* It passes a packet on only where `reach` permits it, which `reachOf` takes from the manifest:
  both machines have a socket device, and information may flow both ways between their domains,
  because each end of a stream tells the other what it has taken.
* It passes on nothing that says it is from another machine than its sender.
* It answers any other packet with a reset, so a connection that may not be is refused at
  once and does not wait.  It answers no reset, so no two of these follow each other for ever.

**The relay keeps no data.**  It moves a packet from the sender's buffers to the receiver's, in as many
pieces as those need (`carry`), and takes the next packet of that sender after that.  So nothing is lost if a
receiver is slow, and the sender waits.  A stream's two ends count what is under way, and the relay
passes their counts on.

A machine's number is 3 more than its place in the manifest, because the standard keeps those below.  So
no two have the same, and there is none to choose.
-/

namespace Odo.Spec.Socket

open Odo.Spec.VirtioDevice

/-- The number by which others name the machine at this place in the manifest. -/
def address (machine : Nat) : Nat := machine + 3

/-- What the relay does with a packet. -/
inductive Action where
  /-- Nothing: there is no header, the driver gave a buffer to write, or the packet has less data than
  it says.  So the driver is broken. -/
  | refuse
  /-- Forget it: it says that another sent it, or makes no sense. -/
  | drop
  /-- Tell its sender that there is no such connection. -/
  | reset
  /-- Pass it on to this machine. -/
  | pass (receiver : Nat)
  deriving DecidableEq, Repr

/-- What it does with a packet from machine `own`, which reaches the machines that `reach` says.
`bytes` is the relay's copy of the header, from the first of the `readable` bytes. -/
def action (reach : Nat → Bool) (own : Nat) (bytes : List UInt8) (readable writable : Nat) :
    Action :=
  if writable ≠ 0 then .refuse
  else match parseSocket (address own) bytes with
    | .error .short => .refuse
    | .error .notOffered => .reset
    | .error .unknown => .drop
    | .ok p =>
      if readable - socketHeader < p.length then .refuse
      else if p.operation ≠ .data ∧ p.length ≠ 0 then .drop
      else if 3 ≤ p.destination ∧ reach (p.destination - 3) = true then .pass (p.destination - 3)
      else if p.operation = .reset then .drop
      else .reset

/-- The header of a piece of a packet, with this much of its data.  Only a packet that stops a
stream has flags, and only the two that the standard gives it. -/
def passed (bytes : List UInt8) (piece : Nat) : List UInt8 :=
  encode 8 (number bytes 0 8) ++ encode 8 (number bytes 8 8) ++ encode 8 (number bytes 16 8) ++
    encode 4 piece ++ encode 2 (number bytes 28 2) ++ encode 2 (number bytes 30 2) ++
    encode 4 (if number bytes 30 2 = 4 then number bytes 32 4 % 4 else 0) ++
    encode 4 (number bytes 36 4) ++ encode 4 (number bytes 40 4)

/-- The reset that answers a packet of machine `own`: it comes from where the packet was to go. -/
def answered (own : Nat) (bytes : List UInt8) : List UInt8 :=
  encode 8 (number bytes 8 8) ++ encode 8 (address own) ++ encode 4 (number bytes 20 4) ++
    encode 4 (number bytes 16 4) ++ encode 4 0 ++ encode 2 (number bytes 28 2) ++ encode 2 3 ++
    encode 4 0 ++ encode 4 0 ++ encode 4 0

/-- Who gets something because of a packet, and with which header.  Its data comes in pieces. -/
def delivered (reach : Nat → Bool) (own : Nat) (bytes : List UInt8) (readable writable piece : Nat) :
    Option (Nat × List UInt8) :=
  match action reach own bytes readable writable with
  | .pass receiver => some (receiver, passed bytes piece)
  | .reset => some (own, answered own bytes)
  | .refuse | .drop => none

/-! ## The data -/

/-- How much of the data that is left goes in a chain of buffers with this much room, or `none` if
the header does not fit, or no data does and there is some: then the receiver's driver is broken. -/
def piece (left writable : Nat) : Option Nat :=
  if writable < socketHeader ∨ (left ≠ 0 ∧ writable = socketHeader) then none
  else some (min left (writable - socketHeader))

/-- The pieces of a packet's data that a receiver gets in chains with this much room, one after the
other. -/
def carry (data : List UInt8) : List Nat → List (List UInt8)
  | [] => []
  | writable :: rest =>
    match piece data.length writable with
    | none => []
    | some n => data.take n :: if data.length ≤ n then [] else carry (data.drop n) rest

/-! ## Who reaches whom -/

/-- Whether the manifest lets information flow from the domain of one machine to that of another. -/
def flows (m : Manifest.Manifest) (a b : Manifest.Machine) : Bool :=
  (m.domains[(m.domainOf a.monitor.toNat).toNat]?.map
    (·.reaches (m.domainOf b.monitor.toNat).toNat)).getD false

/-- **Who reaches whom in a system**: another machine, if both have a socket device and the manifest
lets information flow both ways. -/
def reachOf (m : Manifest.Manifest) (i j : Nat) : Bool :=
  match m.machines[i]?, m.machines[j]? with
  | some a, some b => i != j && a.sockets && b.sockets && flows m a b && flows m b a
  | _, _ => false

end Odo.Spec.Socket
