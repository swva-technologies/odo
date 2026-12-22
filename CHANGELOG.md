# Changelog

One entry per PR, newest first.  Every PR bumps the patch version
(`scripts/version_sync.py bump <x.y.z>`).

## v0.1.1 — Foundations closed (WS-VM VM1)

- `tests/ModuleAudit.lean`: over the import graph in the compiled modules,
  only `Odo.System` reaches seLe4n, no module imports a higher layer, and no
  file under `Odo/` goes unimported (such a file escaped the axiom audit).
- `tests/TheoremSurface.lean`: the statement of every theorem the claim index
  cites.  The library `OdoAxiomAudit` is now `OdoAudit` and holds both.
- `scripts/check_identifier_naming.py`: no plan code in a path, a Lean
  declaration or a Rust item, read from git, the compiled modules and rustdoc.
- `scripts/test_gates.py`: every gate must fail, with the right diagnostic,
  on a planted violation, and pass on the unchanged tree.
- `scripts/setup_env.sh` installs elan and Lean from GitHub release archives
  pinned by SHA-256.  The toolchain download was not verified before.
- Tier scripts take `--lane hygiene|lean|rust` and refuse unknown arguments
  or a run with no steps.  CI has one job per lane and caches the seLe4n build
  under its pin; on a cache hit a rebuild of any kernel module fails the job.
- `Odo.Ipa` added (the Rust type named a Lean one that did not exist); the
  guest memory specification and model use it and 64-bit lengths in place of
  unbounded numbers.  New theorem `Disjoint.address_unique`.
- Docs: `docs/DECISIONS.md` (D1 to D17), each adversary mapped to a theorem,
  gate or registered gap, and the plan's external needs X1 to X6 registered.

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
