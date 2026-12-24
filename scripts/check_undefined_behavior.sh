#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# Runs the tests of the runtime's memory code in Miri, the Rust project's
# interpreter that stops at undefined behavior: an access outside its memory or
# at a wrong alignment, a broken borrow, an invented pointer.
#
# Miri comes only with nightly toolchains.  This one is pinned, checks the code
# and builds nothing that ships.  Miri cannot call a linked core, so only the
# modules below run in it, and a test there that calls one is ignored.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../rust"

NIGHTLY="nightly-2026-12-23"
MODULES=(shared:: slots::)

if ! cargo "+${NIGHTLY}" miri --version >/dev/null 2>&1; then
  rustup toolchain install "${NIGHTLY}" --profile minimal --component miri,rust-src
fi
cargo "+${NIGHTLY}" miri setup
said="$(MIRIFLAGS="-Zmiri-strict-provenance" cargo "+${NIGHTLY}" miri test --locked \
  --target-dir target/miri -p odo-rt --lib -- "${MODULES[@]}" 2>&1 | tee /dev/stderr)"
# A filter that matches nothing also passes.
for module in "${MODULES[@]}"; do
  if ! grep -q "^test ${module}.* ok$" <<<"${said}"; then
    echo "no test of ${module} ran" >&2
    exit 1
  fi
done
