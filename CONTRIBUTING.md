# Contributing to Odo

1. Read [`CLAUDE.md`](CLAUDE.md): the rules bind every contributor.
2. Set up with `./scripts/setup_env.sh` (installs the pre-commit hook).
3. Follow [`docs/DEVELOPMENT.md`](docs/DEVELOPMENT.md) for the workflow.
4. Run `./scripts/test_smoke.sh` before opening a PR, and
   `./scripts/test_full.sh` if you touched `rust/` or a proof.
5. Bump the patch version (`scripts/version_sync.py bump <x.y.z>`) and add a
   `CHANGELOG.md` entry in the same PR.

Contributions are licensed under the MIT license.
