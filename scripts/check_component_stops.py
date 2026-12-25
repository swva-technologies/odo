#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
"""Run `odo-rt`'s example components and check how each one stops.

    scripts/check_component_stops.py

Each runs as a user process under QEMU's AArch64 user emulator, which starts
it at its entry with the image mapped and reports the exception that ends it,
as seLe4n would to the component's fault handler.  One that returns or panics
must stop at its own breakpoint, and one that overruns its stack must fault
below its image.  Needs a release build of the examples (Tier 3 makes one).
"""

import pathlib
import re
import shutil
import subprocess
import sys

RUST_DIR = pathlib.Path(__file__).resolve().parent.parent / "rust"
EXAMPLES = RUST_DIR / "target/aarch64-unknown-none-softfloat/release/examples"
SIGNAL = re.compile(r"^--- (SIG[A-Z]+) \{.*si_addr=0x([0-9a-f]+)\} ---$", re.M)
BASE = re.compile(r"^ *LOAD +\S+ +0x([0-9a-f]+)", re.M)


def run(*command) -> str:
    done = subprocess.run([str(c) for c in command], cwd=RUST_DIR, capture_output=True,
                          text=True, check=False)
    if done.returncode != 0:
        sys.exit(f"{command[0]} failed:\n{done.stderr}")
    return done.stdout


def stops_at(tools: pathlib.Path, program: pathlib.Path) -> tuple[str, str]:
    """The signal that ended the program, and what it was raised for."""
    done = subprocess.run(["qemu-aarch64", "-strace", program], capture_output=True, text=True,
                          check=False, timeout=60)
    signal = SIGNAL.search(done.stderr)
    if not signal:
        return "no signal", done.stderr
    name, address = signal.group(1), int(signal.group(2), 16)
    if name == "SIGSEGV":
        headers = run(tools / "llvm-readobj", "--program-headers", "--elf-output-style=GNU", program)
        lowest = min(int(base, 16) for base in BASE.findall(headers))
        return name, "just below the image" if lowest - 0x1000 <= address < lowest else hex(address)
    listing = run(tools / "llvm-objdump", "-d", "--no-show-raw-insn",
                  f"--start-address={address}", f"--stop-address={address + 4}", program)
    return name, " ".join(listing.splitlines()[-1].split()[1:])


EXPECTED = {
    "empty": ("SIGTRAP", "brk #0xd00"),
    "pooling": ("SIGTRAP", "brk #0xd00"),
    "panicking": ("SIGTRAP", "brk #0xd01"),
    "overflowing": ("SIGSEGV", "just below the image"),
}


def main() -> int:
    if len(sys.argv) != 1:
        print(__doc__, file=sys.stderr)
        return 2
    if not shutil.which("qemu-aarch64"):
        print("qemu-aarch64 not found (Debian and Ubuntu: qemu-user)", file=sys.stderr)
        return 1
    host = re.search(r"^host: (.*)$", run("rustc", "-vV"), re.M).group(1)
    tools = pathlib.Path(run("rustc", "--print", "sysroot").strip(), "lib/rustlib", host, "bin")
    failures = 0
    for name, expected in EXPECTED.items():
        got = stops_at(tools, EXAMPLES / name)
        failures += got != expected
        print(f"  {'ok' if got == expected else 'FAIL'}  {name}: {got[0]}, {got[1]}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
