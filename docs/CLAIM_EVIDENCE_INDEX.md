# Claim / evidence index

Each public claim Odo makes, and the artefact that checks it.  A claim with
no mechanical evidence is listed with its review status instead.

| Claim | Evidence |
|---|---|
| No Lean proof uses `sorry`, a declared axiom or `native_decide` | `tests/AxiomAudit.lean` (Lean `collectAxioms`; runs in Tier 1); `warningAsError` in `lakefile.toml` |
| No third-party code in Rust or Lean | `scripts/check_dependency_policy.py` over `cargo metadata --locked` and `lake-manifest.json` (Tier 0, pre-commit) |
| Rust and Lean use the same seLe4n | same script: one seLe4n commit across Cargo and Lake |
| `unsafe` only in `odo-rt` | workspace lint `unsafe_code = "deny"` in `rust/Cargo.toml`; `#![forbid(unsafe_code)]` in `odo-types`, `odo-core-guestmem`; clippy `-D warnings` (Tier 1, Tier 3) |
| Guest RAM regions stay pairwise disjoint | `Odo.Spec.GuestMem.insert_preserves_disjoint`; `Odo.Refinement.GuestMem.insert_preserves_disjoint` |
| The Rust guest memory map implements its model | `Odo.Refinement.GuestMem.insert_refines`, `lookup_refines` (model ↔ spec); `tests/fixtures/guestmem_conformance.txt` run by `rust/odo-core-guestmem/tests/conformance.rs` and `lake exe guestmem_conformance` (Tier 2) |
| A thread backs at most one vCPU | `Odo.System.VmAuthority.vcpuThread?_injective` (given `WellFormed`) |
| Error codes are stable across languages | `Odo.OdoError.code` / `code_injective`; `odo_types::OdoError::code` (review; a cross-language fixture is future work) |
| No FP/SIMD in Odo's code | `aarch64-unknown-none-softfloat` target (Tier 3) |
| Overflow is never silent in release | `overflow-checks = true` in `[profile.release]` |
