#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Tier 2: execution.  Rust unit tests; then every gate is shown to fail on a
# change that breaks what it checks.
# shellcheck source=scripts/lib.sh
source "$(dirname "${BASH_SOURCE[0]}")/lib.sh"

run_step rust "cargo test (host)" in_rust cargo test --workspace --locked
run_step rust "the runtime's memory code has no undefined behavior in Miri" ./scripts/check_undefined_behavior.sh
run_step hygiene "gates fail when broken (hygiene)" python3 scripts/test_gates.py hygiene
run_step lean "gates fail when broken (Lean)" python3 scripts/test_gates.py lean
run_step rust "gates fail when broken (Rust)" python3 scripts/test_gates.py rust
run_step emulator "gates fail when broken (under QEMU)" python3 scripts/test_gates.py emulator
[[ "${BASH_SOURCE[0]}" == "$0" ]] && finish
true
