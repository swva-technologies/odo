#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# Tier 3: the real target.  Build and lint every crate for
# aarch64-unknown-none-softfloat; host builds strip every target-gated item,
# so they cannot stand in for this.
# shellcheck source=scripts/lib.sh
source "$(dirname "${BASH_SOURCE[0]}")/lib.sh"

TARGET=aarch64-unknown-none-softfloat
run_step rust "cargo build --release (${TARGET})" in_rust cargo build --locked --release --target "${TARGET}" --workspace
run_step rust "cargo clippy (${TARGET}, -D warnings)" in_rust cargo clippy --locked --target "${TARGET}" --workspace -- -D warnings
[[ "${BASH_SOURCE[0]}" == "$0" ]] && finish
true
