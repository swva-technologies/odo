# Claim / evidence index

Each public claim Odo makes, and the artefact that checks it.  A claim with
no mechanical evidence is listed with its review status instead.  Every
theorem cited here is restated in `tests/TheoremSurface.lean`, whose build
fails if one is renamed, removed or weakened.

| Claim | Evidence |
|---|---|
| No Lean proof uses `sorry`, a declared axiom or `native_decide` | `tests/AxiomAudit.lean` (Lean `collectAxioms`; runs in Tier 1); `warningAsError` in `lakefile.toml` |
| Specifications and their proofs do not depend on the kernel; only `Odo.System` does | `tests/ModuleAudit.lean`, over the import graph in the compiled modules (Tier 1, pre-commit) |
| No `Odo` module escapes the audits | same audit: every file under `Odo/` must be one it loaded |
| Each gate fails when what it checks is broken | `scripts/test_gates.py` (Tier 2): one or more planted violations per gate, each with its expected diagnostic |
| No third-party code in Rust or Lean | `scripts/check_dependency_policy.py` over `cargo metadata --locked` and `lake-manifest.json` (Tier 0, pre-commit) |
| A Rust crate that uses seLe4n uses the commit Lean does | same script: one seLe4n commit across Cargo and Lake (no Rust crate uses it yet) |
| No `unsafe` code | workspace lint `unsafe_code = "deny"` in `rust/Cargo.toml`; `#![forbid(unsafe_code)]` in `odo-types`; clippy `-D warnings` (Tier 1, Tier 3) |
| The guest memory map's specification keeps regions pairwise disjoint | `Odo.Spec.GuestMem.insert_preserves_disjoint` |
| In that specification a guest address lies in at most one region | `Odo.Spec.GuestMem.Disjoint.address_unique` |
| A thread backs at most one vCPU | `Odo.System.VmAuthority.vcpuThread?_injective` (given `WellFormed`) |
| Error codes are stable across languages | `Odo.OdoError.code` / `code_injective`; `odo_types::OdoError::code` (agreement by review; registered as *Error codes across languages*) |
| No FP/SIMD in Odo's code | `aarch64-unknown-none-softfloat` target (Tier 3) |
| Overflow is never silent in release | `overflow-checks = true` in `[profile.release]` |
