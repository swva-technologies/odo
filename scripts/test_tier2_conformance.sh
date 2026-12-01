#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# Tier 2: execution.  Rust unit tests, and both implementations of every
# proved core run against their shared conformance fixtures.
# shellcheck source=scripts/lib.sh
source "$(dirname "${BASH_SOURCE[0]}")/lib.sh"

run_step "cargo test (host)" in_rust cargo test --workspace --locked
run_step "guest memory map conformance (Lean model)" lake exe guestmem_conformance
[[ "${BASH_SOURCE[0]}" == "$0" ]] && finish
true
