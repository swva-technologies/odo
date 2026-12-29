#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Attack Odo's monitor and its devices from a hostile guest on the test bench.

    scripts/run_hostile_guest.py                # a short attack, always the same
    scripts/run_hostile_guest.py SEED STEPS     # this one

`guests/hostile.toml` describes two guests side by side, and `odo-bench-hostile` is both.  One attacks
every device from two processors, with requests that are nearly right, with broken ones, and with memory
that changes while a device looks at it.  The other works like an honest guest, and must not notice: its
part of the disk, its memory and what comes from the network stay as they are to be, and it is not kept
from running.

The bench writes down what the attacker did and what became of it, and `tests/HostileJudge.lean` asks the
proved specifications whether each answer is right.  Every kind of request must have been made, or the run
fails too.

Needs QEMU, Lean, and a release build for the target (Tier 3 makes one).  What was printed the last time is
kept in `rust/target/hostile-guest`, in `log`, and so is the record.
"""

import pathlib
import re
import subprocess
import sys

import bench_bundle
import make_bundle
from bench_bundle import BUILT

ROOT = pathlib.Path(__file__).resolve().parent.parent
KEPT = ROOT / "rust/target/hostile-guest"
# The number that the bench knows these runs by.
RUNS = 5
SECONDS = 1200


def image(program: str, kept: pathlib.Path) -> bytes:
    """The bytes of a program that are to be in memory, which it leaves in this directory: the linker
    writes an ELF file."""
    rust = ROOT / "rust"
    version = subprocess.run(["rustc", "-vV"], cwd=rust, stdout=subprocess.PIPE, text=True, check=True).stdout
    host = re.search(r"^host: (\S+)$", version, re.MULTILINE)
    root = subprocess.run(["rustc", "--print", "sysroot"], cwd=rust, stdout=subprocess.PIPE, text=True,
                          check=True).stdout.strip()
    copy = pathlib.Path(root, "lib/rustlib", host[1], "bin/llvm-objcopy")
    made = kept / program
    subprocess.run([copy, "--output-target=binary", BUILT / program, made], check=True)
    return made.read_bytes()


def main() -> None:
    seed, steps = 1, 6000
    if sys.argv[1:]:
        try:
            seed, steps = map(int, sys.argv[1:])
        except ValueError:
            sys.exit(__doc__)
    KEPT.mkdir(parents=True, exist_ok=True)
    files = {"odo-bench": (BUILT / "odo-bench").read_bytes(), "odo-bench-hostile": image("odo-bench-hostile", KEPT)}
    bundle = KEPT / "bundle"
    lines = {"attacker": f"run=attack seed={seed} steps={steps} ", "watcher": "run=watch"}
    items = bench_bundle.items(ROOT / "guests/hostile.toml", files, lines)
    bundle.write_bytes(make_bundle.bundle(items))
    (KEPT / "manifest").write_bytes(dict(items)["manifest"])
    (KEPT / "record").write_bytes(b"")
    log = KEPT / "log"
    with log.open("wb") as printed:
        try:
            ended = subprocess.run(bench_bundle.emulator(bundle, RUNS), cwd=KEPT, stdin=subprocess.DEVNULL,
                                   stdout=printed, stderr=subprocess.STDOUT, timeout=SECONDS,
                                   check=False).returncode
        except subprocess.TimeoutExpired:
            ended = None
    text = log.read_text(errors="replace")
    print("\n".join(line for line in text.splitlines()[-12:]))
    if ended != 0 or "attacker: done" not in text or "watcher: FAILED" in text:
        how = f"took over {SECONDS} seconds" if ended is None else f"ended with {ended}"
        sys.exit(f"hostile guest: the bench {how}, with seed {seed} and {steps} steps")
    subprocess.run(["lake", "build", "hostile-judge"], cwd=ROOT, stdout=subprocess.DEVNULL, check=True)
    judged = subprocess.run([ROOT / ".lake/build/bin/hostile-judge", KEPT / "manifest", KEPT / "record"],
                            check=False).returncode
    if judged != 0:
        sys.exit(f"hostile guest: something was not as specified, with seed {seed} and {steps} steps")


if __name__ == "__main__":
    main()
