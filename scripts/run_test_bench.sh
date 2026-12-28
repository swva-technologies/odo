#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Runs a guest under Odo's monitor on an emulated board.  `odo-bench` stands in for the
# kernel at EL2, and `odo-bench-guest` checks the machine it finds itself in, which
# `guests/small.toml` describes.  Needs a release build for the target (Tier 3 makes one).
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
built="${root}/rust/target/aarch64-unknown-none-softfloat/release"
if ! command -v qemu-system-aarch64 >/dev/null 2>&1; then
  echo "qemu-system-aarch64 not found (Debian and Ubuntu: qemu-system-arm)" >&2
  exit 1
fi
# A kernel's file is the bytes that are to be in memory, and the linker writes an ELF file.
files="${root}/rust/target/small-guest"
mkdir -p "${files}"
cp "${built}/odo-bench" "${files}/"
host="$(cd "${root}/rust" && rustc -vV | sed -n 's/^host: //p')"
tools="$(cd "${root}/rust" && rustc --print sysroot)/lib/rustlib/${host}/bin"
"${tools}/llvm-objcopy" --output-target=binary "${built}/odo-bench-guest" "${files}/odo-bench-guest"
bundle="${files}/small.bundle"
python3 "${root}/scripts/bench_bundle.py" "${root}/guests/small.toml" "${bundle}" "${files}"
exec timeout 60 qemu-system-aarch64 -machine virt,virtualization=on,gic-version=2 \
  -cpu cortex-a76 -smp 4 -m 768M -nodefaults -nographic \
  -semihosting-config enable=on,target=native -rtc base=2027-01-15T08:00:00 \
  -kernel "${built}/odo-bench" -device "loader,file=${bundle},addr=0x48000000,force-raw=on"
