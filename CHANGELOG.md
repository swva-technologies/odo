# Changelog

Newest first.  Every PR after v0.1.0 bumps the patch version
(`scripts/version_sync.py bump <x.y.z>`) and adds an entry.

## v0.1.0 — Project foundations (WS-VM VM1)

- The WS-VM plan, the seventeen owner decisions, the threat model, the debt
  register and the contributor rules.
- Lean project (`lakefile.toml`, Lean 4.28.0): `autoImplicit` off,
  `warningAsError` and the missing-docs linter on; seLe4n as the only Lake
  dependency, pinned by commit and used only by the `OdoSystem` library.
- `Odo.Prelude`: typed identifiers, guest addresses and errors.  `Odo.System`:
  the shape of one VM's authority, and `vcpuThread?_injective`.
- Audits that run in the build: axioms (no `sorry`, `axiom` or
  `native_decide`), the import graph, and the statement of every theorem the
  claim index cites.
- Rust workspace (Rust 1.94.1, `aarch64-unknown-none-softfloat`) with no
  third-party crates and no `unsafe`: `odo-types`.
- Gates for version sync, dependencies, naming, shellcheck, rustfmt and
  clippy; tiered scripts; a pre-commit hook; `scripts/test_gates.py`, which
  shows each of Odo's own gates failing on a planted violation.
- CI with one job per lane, SHA-pinned actions and a read-only token.  Lean
  and elan are installed from archives pinned by SHA-256.
- `Odo.Spec.GuestMem`: the specification of the guest-physical memory map,
  with `insert_preserves_disjoint` and `Disjoint.address_unique`.
