# Threat model

## Assets

1. Each guest's memory, register state and device state.
2. The monitor's own integrity and availability.
3. Isolation between guests, and between guests and other seLe4n components.

## Adversaries

- **A malicious guest** (the primary adversary): full control of its own
  EL1/EL0 software, so it controls every exit reason, faulting address,
  instruction encoding, MMIO value, virtqueue descriptor and interrupt
  pattern Odo sees.  It may try to escape, read another guest's data, or
  exhaust the monitor.
- **A compromised peer component** (another monitor, a driver): holds only
  the capabilities it was given.
- **A supply-chain attacker**: targets dependencies and the build.

## Trust assumptions

- The seLe4n kernel enforces capability isolation and correctly implements
  the virtualization interface Odo uses (a proved kernel; see
  `docs/REGISTERED_DEBT.md`, "Kernel virtualization support").
- The hardware (Cortex-A76, GIC-400) behaves as architected; side channels
  are out of scope until a workstream registers them.
- The Lean 4.28.0 kernel checker and the pinned Rust 1.94.1 compiler are
  correct.

## Design responses

| Threat | Response |
|---|---|
| Guest-controlled input reaches a parser | Every parser is a proved core: `no_std`, `forbid(unsafe_code)`, no panics, explicit errors, refined against a Lean spec |
| Memory corruption in the monitor | Safe Rust everywhere but `odo-rt`; overflow checks on in release; no allocator |
| Guest RAM aliasing (one IPA, two frames; two guests, one frame) | Disjoint region map (`insert_preserves_disjoint`); frame ownership by kernel capability |
| A compromised monitor | One monitor per guest, holding only that guest's capabilities |
| Resource exhaustion by a guest | Fixed capacities (const generics) and explicit `CapacityExhausted` errors; scheduling budgets are the kernel's |
| Supply chain | No third-party crates or Lean packages (gated); seLe4n pinned by commit; CI actions pinned by SHA; installers pinned by SHA-256 |
| Spec/code drift (false assurance) | Shared conformance fixtures executed by both Rust and the Lean model; axiom audit |
