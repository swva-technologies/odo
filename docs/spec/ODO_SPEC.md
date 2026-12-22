# Odo specification

**Version:** `0.1.1`

This document states what Odo is and the properties it is built to have.
The Lean modules named here are the authoritative form of each statement;
this text introduces them.

## 1. Role

Odo is a virtual machine monitor that runs as an unprivileged userspace
component of the seLe4n microkernel.  One Odo instance manages one guest.
The kernel owns the hardware virtualization state (stage-2 translation,
vCPU register state, virtual interrupts) and exposes it through capabilities;
Odo holds those capabilities and handles the guest exits the kernel delivers
to it as faults and IPC.

```
 guest (EL1/EL0)      guest (EL1/EL0)
      | exits               | exits
 +----v-----+          +----v-----+
 | Odo  #1  |          | Odo  #2  |      seLe4n userspace, one monitor per VM
 +----+-----+          +----+-----+
      | capabilities only   |
 +----v---------------------v-----+
 |           seLe4n               |      kernel (proved in Lean)
 +--------------------------------+
           Raspberry Pi 5
```

A compromised monitor holds only its own guest's capabilities, so it cannot
reach another guest or the kernel.  Isolation between guests is a kernel
property; Odo's proofs make the monitor *correct*, so that a guest cannot
subvert its own monitor into misusing the authority it holds.

## 2. Components

| Component | Rust | Lean | Status |
|---|---|---|---|
| Typed identifiers, errors | `odo-types` | `Odo.Prelude` | present |
| Guest-physical memory map | `odo-core-guestmem` | `Odo.{Spec,Extracted,Refinement}.GuestMem` | present |
| VM authority on seLe4n | — | `Odo.System` | shape only |
| Runtime (entry, panic, kernel ABI) | `odo-rt` | — | present |
| Monitor | `odo-vmm` | — | skeleton |

Instruction decode, the virtual GIC, virtqueues, device backends and the
system manifest are planned as further proved cores; the schedule is the
WS-VM plan in `docs/planning/`.

## 3. Guest-physical memory map

A guest's RAM is a list of regions `[base, base + size)` in intermediate
physical address space, each non-empty, aligned to 4 KiB and ending below
2^64 (`Region.mk?`, which checks emptiness, then alignment, then overflow).
Addresses are typed (`Ipa`), as in Rust, and lengths are 64-bit words.
Regions are pairwise disjoint (`Disjoint`), so an address lies in at most one
(`Disjoint.address_unique`); `insert` appends a region only if
it overlaps none present, and `insert_preserves_disjoint` proves the
invariant is kept.  The Rust map has a fixed capacity and reports the new
region's index; `Odo.Refinement.GuestMem.insert_refines` proves that a
successful Rust insert is a successful specified insert at that index.

## 4. Assurance

- Lean: no `sorry`; no axioms beyond `propext`, `Classical.choice`,
  `Quot.sound` (`tests/AxiomAudit.lean`).
- Lean: specifications do not import the code they specify, and only
  `Odo.System` reaches the kernel (`tests/ModuleAudit.lean`); every theorem a
  public claim cites is restated in `tests/TheoremSurface.lean`.
- Rust: `unsafe` only in `odo-rt`; no third-party crates; no allocation;
  overflow checks in release builds.
- Code and model are run against the same fixtures
  (`tests/fixtures/*_conformance.txt`).

Claims and their evidence are indexed in `docs/CLAIM_EVIDENCE_INDEX.md`.
