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
| `unsafe` only in a core's linked declaration and the bare-metal test program | workspace lint `unsafe_code = "deny"` in `rust/Cargo.toml`, overridden in those two places; `#![forbid(unsafe_code)]` in `odo-types` and `odo-untrusted`; clippy `-D warnings` (Tier 1, Tier 3) |
| The guest memory map's specification keeps regions pairwise disjoint | `Odo.Spec.GuestMem.insert_preserves_disjoint` |
| In that specification a guest address lies in at most one region | `Odo.Spec.GuestMem.Disjoint.address_unique` |
| The syndrome decoder that runs meets its specification on every input | `Odo.Refinement.Decode.decode_eq_spec`; the linked code replays 4,672 of the specification's vectors on the host (Tier 2) and on the bare-metal target (Tier 3) |
| The specification reads the syndrome as the Arm manual defines it | review on 2026-12-24: every field against a published copy of Arm's `ESR_EL2` description, and the positions and status codes against the decoders in Linux (`esr.h`) and Fuchsia (`arm-esr.py`); no mechanical evidence |
| A proved core allocates nothing and depends on nothing it is linked with | `rust/odo-core-decode/build.rs` links the core alone and fails on an undefined symbol or writable data |
| No Odo library or program refers to Rust's allocator | `scripts/check_no_allocation.py`, over the target build's symbol tables (Tier 3); a generic function that nothing instantiates is not seen |
| Shell code cannot decide from a value a guest chose | `odo_untrusted::Untrusted` has no operation; `scripts/check_dependency_policy.py` limits who can open one; the planted violations in `scripts/test_gates.py` do not compile |
| A call to the linked decoder costs at most 16 instructions more than the same decoder in Rust | `odo-core-image` under QEMU's exact instruction counting (Tier 3); 44.0 against 34.8 at v0.1.3 |
| Every exception class a guest can raise has one exit kind, and the rest are `unknown` | `Odo.Spec.Exit.Kind.ofClass_eq_iff`, `ofClass_unknown_iff` (all 64 classes) |
| In the specification an accepted guest access or buffer lies wholly in one region that allows it, and no sum wraps | `Odo.Spec.MemoryMap.resolve_in_bounds`, `resolveRam_in_bounds`; `add_wellFormed` keeps their premise |
| A timer's computed deadline is the first tick its interrupt line is up | `Odo.Spec.Timer.delay_correct`, `delay_none` |
| `CPU_ON` starts only a processor that is off, at an entry point in RAM, and a power call changes no other processor | `Odo.Spec.Power.cpuOn_starts_iff`, `step_frame` |
| The exit, timer and power-call specifications read the architecture as Arm defines it | `tests/ArchitectureExamples.lean`; review on 2026-12-24 against Linux v6.12's `esr.h`, `psci.h`, `arm-smccc.h` and its KVM handlers, and a published copy of Arm's timer register text |
| A thread backs at most one vCPU | `Odo.System.VmAuthority.vcpuThread?_injective` (given `WellFormed`) |
| Error codes are stable across languages | `Odo.OdoError.code` / `code_injective`; `odo_types::OdoError::code` (agreement by review; registered as *Error codes across languages*) |
| No FP/SIMD in Odo's code | `aarch64-unknown-none-softfloat` target (Tier 3) |
| Overflow is never silent in release | `overflow-checks = true` in `[profile.release]` |
