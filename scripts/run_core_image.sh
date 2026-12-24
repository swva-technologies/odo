#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# Runs `odo-core-image` on an emulated Cortex-A76: each linked core replays its
# specification's vectors, and its instructions per call are held to a budget.
# `-icount` makes the instruction count exact.  Needs a release build for the
# target (Tier 3 makes one).
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
if ! command -v qemu-system-aarch64 >/dev/null 2>&1; then
  echo "qemu-system-aarch64 not found (Debian and Ubuntu: qemu-system-arm)" >&2
  exit 1
fi
exec timeout 60 qemu-system-aarch64 -machine virt -cpu cortex-a76 -m 128M \
  -icount shift=0 -nographic -monitor none -serial none \
  -semihosting-config enable=on,target=native \
  -kernel "${root}/rust/target/aarch64-unknown-none-softfloat/release/odo-core-image"
