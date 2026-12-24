#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# Tier 1: build.  Lean (default targets, the seLe4n-composed library and the
# audits: axioms, theorem surface, import graph, names) and Rust (host build,
# lints, unsafe census, names).
# shellcheck source=scripts/lib.sh
source "$(dirname "${BASH_SOURCE[0]}")/lib.sh"

run_step lean "lake build (Odo)" lake build
run_step lean "lake build OdoSystem (with seLe4n)" lake build OdoSystem
run_step lean "axiom audit and theorem surface (lake build OdoAudit)" lake build OdoAudit
# `lake lean` always elaborates; a cached build would miss an unimported file.
run_step lean "module audit (import graph)" lake lean tests/ModuleAudit.lean
run_step lean "identifier naming (Lean)" python3 scripts/check_identifier_naming.py lean
run_step rust "cargo build (host)" in_rust cargo build --workspace --locked --all-targets
run_step rust "cargo clippy (host, -D warnings)" in_rust cargo clippy --workspace --locked --all-targets -- -D warnings
run_step rust "unsafe code only where it is allowed" python3 scripts/check_unsafe_census.py
run_step rust "identifier naming (Rust)" python3 scripts/check_identifier_naming.py rust
[[ "${BASH_SOURCE[0]}" == "$0" ]] && finish
true
