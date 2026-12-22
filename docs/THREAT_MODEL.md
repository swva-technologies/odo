# Threat model

## Assets

1. Each guest's memory, register state and device state.
2. The monitor's own integrity and availability.
3. Isolation between guests, and between guests and other seLe4n components.

## Adversaries

Each is answered by a theorem of the WS-VM plan (§5.2, T1 to T8) or by a gate.
A theorem not yet proved is a gap, and names the phase that closes it; until
the kernel can run a guest (`REGISTERED_DEBT.md`, *Kernel virtualization
support*) no isolation claim is made.

| Adversary | Controls | Answered by | Today |
|---|---|---|---|
| **A malicious guest** (the primary one) | All its EL1/EL0 software: every exit reason, faulting address, instruction encoding, MMIO value, virtqueue descriptor and interrupt pattern.  It may try to escape, read another guest's data, or exhaust the monitor | T3 (cores refine their specifications and stay in bounds), T4 (work bounded by configuration), T2 (a guest step is confined) | Guest memory map only (`Disjoint.address_unique`, `insert_refines`).  T3 and T4 close per core in VM11 to VM16, T2 in VM9 |
| **A compromised monitor** | Every capability of its one VM | T5 (authority confined to the manifest's row), T6 (VM isolation) | Gap: VM11 (T5), VM20 (T6) |
| **A compromised backend or driver** | Its device, and one channel per client VM | D10 (it sees only a restricted pool), T5; for a bus-mastering device, D12 | Gap: VM11, VM15; D12 waits for the hardware experiment VM4.9 |
| **A hostile peer VM** | Itself, and any channel the manifest declares | T2, T6, and T7 for time | Gap: VM9, VM20.  Cache timing between domains stays a documented channel (*Side channels between guests*) |
| **A malformed manifest** | Every byte the validator reads | The validator accepts exactly the well-formed manifests and is total on arbitrary bytes (VM11.3) | Gap: VM11.  Today the layout is a constant (*Guest layout from the manifest*) |
| **A supply-chain attacker** | Upstream packages, actions and downloads | D17's gate; pins by commit and SHA-256 | `check_dependency_policy.py`; `setup_env.sh` checks each archive's hash before using it; CI actions pinned by SHA |

Out of scope: physical access to the board, its firmware and signed boot, and
faults in the hardware itself.

## Trust assumptions

- The seLe4n kernel enforces capability isolation and correctly implements
  the virtualization interface Odo uses (a proved kernel; see
  `docs/REGISTERED_DEBT.md`, "Kernel virtualization support").
- The hardware (Cortex-A76, GIC-400) behaves as architected; side channels
  are registered (*Side channels between guests*), not excluded by proof.
- The Lean 4.28.0 kernel checker and the pinned Rust 1.94.1 compiler are
  correct.

## Design responses

| Threat | Response |
|---|---|
| Guest-controlled input reaches a parser | Every parser is a proved core: `no_std`, `forbid(unsafe_code)`, no panics, explicit errors, refined against a Lean spec |
| Memory corruption in the monitor | Safe Rust everywhere but `odo-rt`; overflow checks on in release; no allocator |
| Guest RAM aliasing (one IPA, two frames; two guests, one frame) | Disjoint region map (`insert_preserves_disjoint`, `Disjoint.address_unique`); frame ownership by kernel capability |
| A compromised monitor | One monitor per guest, holding only that guest's capabilities |
| Resource exhaustion by a guest | Fixed capacities (const generics) and explicit `CapacityExhausted` errors; scheduling budgets are the kernel's |
| Supply chain | No third-party crates or Lean packages (gated); seLe4n pinned by commit; CI actions pinned by SHA; toolchain archives pinned by SHA-256 |
| Spec/code drift (false assurance) | Shared conformance fixtures executed by both Rust and the Lean model; axiom audit |
