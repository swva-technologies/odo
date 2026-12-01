# Changelog

One entry per PR, newest first.  Every PR bumps the patch version
(`scripts/version_sync.py bump <x.y.z>`).

## v0.1.0 — Project foundations (WS-VM VM1)

- Lean project (`lakefile.toml`, Lean 4.28.0) with `autoImplicit` off,
  `warningAsError` and the missing-docs linter on; seLe4n as the only Lake
  dependency, pinned by commit and used only by the `OdoSystem` library.
- `Odo.Prelude` typed identifiers and errors; the guest-physical memory map
  as the first proved core: `Odo.Spec.GuestMem` (spec and
  `insert_preserves_disjoint`), `Odo.Extracted.GuestMem` (model of the Rust
  crate) and `Odo.Refinement.GuestMem` (refinement).  `Odo.System` with the
  VM authority shape and `vcpuThread?_injective`.
- Axiom audit (`tests/AxiomAudit.lean`): building it fails on any `Odo`
  declaration that depends on `sorryAx`, a declared axiom or
  `Lean.ofReduceBool`.
- Rust workspace (`rust/`, Rust 1.94.1, `aarch64-unknown-none-softfloat`) with
  no third-party crates: `odo-types`, `odo-core-guestmem`, `odo-rt` (the one
  crate allowed `unsafe`) and `odo-vmm`; workspace lint table; release profile
  with `panic = "abort"`, overflow checks, fat LTO.
- Shared conformance fixture `tests/fixtures/guestmem_conformance.txt`, run
  by both the Rust crate and the Lean model.
- Gates: version sync, dependency policy (Cargo and Lake, from the tools' own
  metadata), shellcheck, rustfmt, clippy `-D warnings` on host and target.
  Tiered scripts `test_fast` / `test_smoke` / `test_full`, a pre-commit hook,
  and GitHub Actions CI with SHA-pinned actions.
- Docs: specification, threat model, registered debt, claim/evidence index,
  development guide, security policy.
