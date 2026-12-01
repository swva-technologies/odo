#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# Tier 1: build.  Lean (default targets, the seLe4n-composed library and the
# axiom audit, which runs as part of its build) and Rust (host and lints).
# shellcheck source=scripts/lib.sh
source "$(dirname "${BASH_SOURCE[0]}")/lib.sh"

run_step "lake build (Odo, conformance exe)" lake build
run_step "lake build OdoSystem (with seLe4n)" lake build OdoSystem
run_step "axiom audit (lake build OdoAxiomAudit)" lake build OdoAxiomAudit
run_step "cargo build (host)" in_rust cargo build --workspace --locked --all-targets
run_step "cargo clippy (host, -D warnings)" in_rust cargo clippy --workspace --locked --all-targets -- -D warnings
[[ "${BASH_SOURCE[0]}" == "$0" ]] && finish
true
