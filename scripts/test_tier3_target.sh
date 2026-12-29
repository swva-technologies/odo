#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Tier 3: the real target.  Build and lint every crate for
# aarch64-unknown-none-softfloat; host builds strip every target-gated item,
# so they cannot stand in for this.  Then read the symbols of what was built,
# and run the linked cores there.
# shellcheck source=scripts/lib.sh
source "$(dirname "${BASH_SOURCE[0]}")/lib.sh"

TARGET=aarch64-unknown-none-softfloat
run_step rust "cargo build --release (${TARGET})" in_rust cargo build --locked --release --target "${TARGET}" --workspace --lib --bins --examples
run_step rust "cargo clippy (${TARGET}, -D warnings)" in_rust cargo clippy --locked --target "${TARGET}" --workspace --lib --bins --examples -- -D warnings
run_step rust "no allocator in any library or program" python3 scripts/check_no_allocation.py
run_step rust "linked cores replay their specifications on an emulated Cortex-A76" ./scripts/run_core_image.sh
run_step rust "a guest runs under the monitor on the test bench" ./scripts/run_test_bench.sh
run_step rust "a hostile guest gets what the specifications say and harms no other" python3 scripts/run_hostile_guest.py
run_step rust "a person at one terminal types to three guests, and none can deceive them" python3 scripts/run_shared_console.py
run_step rust "Linux boots under the monitor on the test bench" python3 scripts/run_linux_guest.py
run_step rust "a component returns, panics and overruns its stack as documented" python3 scripts/check_component_stops.py
run_step rust "a component has no text formatting code" python3 scripts/check_component_formatting.py
run_step rust "built components load from a built bundle" in_rust cargo test --locked -p odo-core-bundle --test built_components -- --ignored
run_step rust "guests' device trees agree with Linux's bindings" python3 scripts/check_device_tree.py
run_step rust "the pinned guest firmware builds to its hash, and the loader takes it" python3 scripts/check_guest_firmware.py build
run_step rust "distributions boot from their own disks to their login prompts" python3 scripts/run_distribution.py
[[ "${BASH_SOURCE[0]}" == "$0" ]] && finish
true
