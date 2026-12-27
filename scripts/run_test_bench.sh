#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Runs a guest under Odo's monitor on an emulated board.  `odo-bench` stands in for the
# kernel at EL2, and `odo-bench-guest` checks the machine it finds itself in.  Needs a
# release build for the target (Tier 3 makes one).
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
built="${root}/rust/target/aarch64-unknown-none-softfloat/release"
if ! command -v qemu-system-aarch64 >/dev/null 2>&1; then
  echo "qemu-system-aarch64 not found (Debian and Ubuntu: qemu-system-arm)" >&2
  exit 1
fi
exec timeout 60 qemu-system-aarch64 -machine virt,virtualization=on,gic-version=2 \
  -cpu cortex-a76 -smp 4 -m 512M -nodefaults -nographic \
  -semihosting-config enable=on,target=native \
  -kernel "${built}/odo-bench" -device "loader,file=${built}/odo-bench-guest"
