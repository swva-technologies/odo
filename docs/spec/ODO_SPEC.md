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
| Guest-physical memory map | — | `Odo.Spec.GuestMem` | specification |
| VM authority on seLe4n | — | `Odo.System` | shape only |
| Runtime (entry, panic, kernel ABI) | `odo-rt` | — | planned, VM10 |
| Monitor | `odo-vmm` | — | planned, VM12 |

Every component that decides on guest-controlled input is a **proved core**,
written in Lean and linked into the Rust components: a specification
(`Odo/Spec/`), the core itself (`Odo/Core/`), a proof that it meets the
specification (`Odo/Refinement/`) and a thin safe Rust face
(`rust/odo-core-*`).  VM2 builds and measures the first one.

Exit decode, the virtual GIC, virtqueues, device backends and the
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
invariant is kept.  The core that implements the map, with its fixed capacity,
is written once VM2 has settled how cores are built.

## 4. Assurance

- Lean: no `sorry`; no axioms beyond `propext`, `Classical.choice`,
  `Quot.sound` (`tests/AxiomAudit.lean`).
- Lean: specifications do not import the code they specify, and only
  `Odo.System` reaches the kernel (`tests/ModuleAudit.lean`); every theorem a
  public claim cites is restated in `tests/TheoremSurface.lean`.
- Rust: no `unsafe` (the runtime crate will be the one exception); no
  third-party crates; no allocation in any crate today, and none on a guest exit or an
  I/O path by design (D18); overflow checks in release builds.

Claims and their evidence are indexed in `docs/CLAIM_EVIDENCE_INDEX.md`.
