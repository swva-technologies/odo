-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Manifest.Spec

/-!
# The switch between machines: specification

A switch has a port for each machine on it.  Every port has one address, which Odo chose, and
for each other port it is fixed whether frames may flow there.  A frame that comes in at a
port goes to every port that `delivers` names:

* only along a flow, and never back to where it came from;
* only if its source is the address of the port it came in at, so no machine speaks under
  another's name;
* to the port that has the destination, or to every one if the destination is a group.

**The table is fixed.**  A switch that learned who is where would keep, for each address that
a machine makes up, one more entry, and what one machine sends would change where another's
frames go.  This one learns nothing: it has one address for each port, so its table cannot
grow, and no port's frames depend on what another sent.

Each port keeps the frames that wait for its machine, and no more than it has room for.  A frame
that finds no room is lost, and the sender is not told: so a machine that takes nothing holds up
nobody, and nobody learns that it does.

An address is a number of 48 bits, whose lowest byte is the first on the wire.  So bit 0 says
whether it is a group's.
-/

namespace Odo.Spec.Switch

/-- What is fixed about a switch. -/
structure Switch where
  /-- Each port's address. -/
  addresses : List Nat
  /-- Whether frames may flow from one port to another. -/
  flows : Nat → Nat → Bool

/-- Whether an address is a group's, everybody's included. -/
def isGroup (address : Nat) : Bool := address % 2 == 1

/-- What a switch must be: its ports' addresses are machines' own, and no two have the same. -/
structure Switch.Valid (s : Switch) : Prop where
  /-- None is a group's. -/
  own : ∀ a ∈ s.addresses, isGroup a = false
  /-- No two ports have the same. -/
  distinct : s.addresses.Nodup

/-- A frame: where it goes and where it says it comes from, which are its first 12 bytes, and
what follows them. -/
structure Frame where
  /-- Where it goes. -/
  destination : Nat
  /-- Where it says it comes from. -/
  source : Nat
  /-- The rest. -/
  rest : List UInt8
  deriving DecidableEq, Repr

/-- Whether a frame that comes in at port `i` with these addresses goes out at port `j`. -/
def Switch.delivers (s : Switch) (i j destination source : Nat) : Bool :=
  i != j && s.flows i j && s.addresses[i]? == some source &&
    match s.addresses[j]? with
    | none => false
    | some address => isGroup destination || destination == address

/-- The ports that it goes out at. -/
def Switch.receivers (s : Switch) (i destination source : Nat) : List Nat :=
  (List.range s.addresses.length).filter fun j => s.delivers i j destination source

/-! ## The switch at work -/

/-- What can happen. -/
inductive Step where
  /-- A frame comes in at a port. -/
  | send (port : Nat) (frame : Frame)
  /-- The machine at a port takes the frame that has waited there longest. -/
  | take (port : Nat)
  deriving DecidableEq, Repr

/-- The frames that wait at each port, the oldest first. -/
abbrev Waiting := Nat → List Frame

/-- What waits after a step, if each port has room for so many frames. -/
def Switch.after (s : Switch) (room : Nat) (waiting : Waiting) : Step → Waiting
  | .send i frame => fun j =>
    if s.delivers i j frame.destination frame.source ∧ (waiting j).length < room then
      waiting j ++ [frame]
    else waiting j
  | .take i => fun j => if i = j then (waiting j).drop 1 else waiting j

/-- What waits after several, one after the other. -/
def Switch.run (s : Switch) (room : Nat) (waiting : Waiting) (steps : List Step) : Waiting :=
  steps.foldl (s.after room) waiting

/-- Whether a port may notice a step: the machine there takes a frame, or one comes in from
where frames may flow to it. -/
def Switch.concerns (s : Switch) (j : Nat) : Step → Bool
  | .send i _ => s.flows i j
  | .take i => i == j

/-! ## The switch that a manifest permits -/

/-- A machine's port: its address, and the number of the machine's domain in the manifest. -/
structure Port where
  /-- The address. -/
  address : Nat
  /-- The domain. -/
  domain : Nat
  deriving DecidableEq, Repr

/-- The switch whose frames flow wherever the manifest declares a flow between the domains, and
nowhere else. -/
def ofDomains (domains : List Manifest.Domain) (ports : List Port) : Switch where
  addresses := ports.map (·.address)
  flows i j :=
    match ports[i]?, ports[j]? with
    | some a, some b => (domains[a.domain]?.map fun d => d.reaches b.domain).getD false
    | _, _ => false

/-- The ports of the machines that have a network device, in the manifest's order. -/
def portsOf (m : Manifest.Manifest) : List Port :=
  m.machines.filterMap fun k =>
    if k.address = 0 then none
    else some ⟨k.address.toNat, (m.domainOf k.monitor.toNat).toNat⟩

/-- **The switch of a system**: its machines' addresses are the manifest's, and frames flow
where it declares that information may. -/
def ofManifest (m : Manifest.Manifest) : Switch := ofDomains m.domains (portsOf m)

end Odo.Spec.Switch
