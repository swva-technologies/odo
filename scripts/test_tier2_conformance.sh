#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# Tier 2: execution.  Rust unit tests, and both implementations of every
# proved core run against their shared conformance fixtures; then every gate
# is shown to fail on a change that breaks what it checks.
# shellcheck source=scripts/lib.sh
source "$(dirname "${BASH_SOURCE[0]}")/lib.sh"

run_step rust "cargo test (host)" in_rust cargo test --workspace --locked
run_step lean "guest memory map conformance (Lean model)" lake exe guestmem_conformance
run_step hygiene "gates fail when broken (hygiene)" python3 scripts/test_gates.py hygiene
run_step lean "gates fail when broken (Lean)" python3 scripts/test_gates.py lean
run_step rust "gates fail when broken (Rust)" python3 scripts/test_gates.py rust
[[ "${BASH_SOURCE[0]}" == "$0" ]] && finish
true
