#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
"""Fail if an example component has any of Rust's text formatting code in it.

    scripts/check_component_formatting.py

A component traces by sending words, and the console writes them out
(`odo-rt`'s `trace`), so a release build has no use for `core::fmt`.  This
reads the symbol table of every example the workspace has.  Needs a release
build of the examples (Tier 3 makes one).
"""

import json
import pathlib
import re
import subprocess
import sys

RUST_DIR = pathlib.Path(__file__).resolve().parent.parent / "rust"
EXAMPLES = RUST_DIR / "target/aarch64-unknown-none-softfloat/release/examples"
# What every component has; a program without it was stripped or misread.
ENTRY = "odo_component_main"


def run(*command) -> str:
    done = subprocess.run([str(c) for c in command], cwd=RUST_DIR, capture_output=True,
                          text=True, check=False)
    if done.returncode != 0:
        sys.exit(f"{command[0]} failed:\n{done.stderr}")
    return done.stdout


def main() -> int:
    if len(sys.argv) != 1:
        print(__doc__, file=sys.stderr)
        return 2
    metadata = json.loads(run("cargo", "metadata", "--locked", "--no-deps", "--format-version=1"))
    names = [target["name"] for package in metadata["packages"] for target in package["targets"]
             if "example" in target["kind"]]
    host = re.search(r"^host: (.*)$", run("rustc", "-vV"), re.M).group(1)
    tools = pathlib.Path(run("rustc", "--print", "sysroot").strip(), "lib/rustlib", host, "bin")
    failures = 0 if names else 1
    for name in names:
        symbols = [line.split(maxsplit=2)[2] for line in
                   run(tools / "llvm-nm", "--demangle", "--defined-only",
                       EXAMPLES / name).splitlines()]
        found = [symbol for symbol in symbols if "core::fmt" in symbol]
        if ENTRY not in symbols:
            found.append(f"no {ENTRY}")
        failures += bool(found)
        print(f"  {'FAIL' if found else 'ok'}  {name}: "
              f"{', '.join(found) or 'no formatting code'}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
