#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
"""Refuse Rust's allocator in Odo's libraries and programs.

    scripts/check_no_allocation.py

Odo has no global allocator (decision D18).  This gate builds the workspace
for the real target and reads the symbol table of everything it produced with
the pinned toolchain's `llvm-nm`.  It fails if any symbol, defined or only
referred to, is one of the functions a Rust program allocates through or one
of the `alloc` crate's own.

Libraries are built with `-C link-dead-code`, so a function that is `#[inline]`
or that nothing calls yet is compiled and seen too.  Programs are built as they
ship.  What this cannot see is a generic function that allocates and that
nothing instantiates; the first library or program to use it brings it here.

A proved core cannot allocate either, by a stronger check: its crate's build
script refuses a core that refers to anything outside itself.
"""

import json
import pathlib
import re
import subprocess
import sys

RUST_DIR = pathlib.Path(__file__).resolve().parent.parent / "rust"
TARGET = "aarch64-unknown-none-softfloat"
ALLOCATOR = re.compile(
    r"__rust_(alloc|dealloc|realloc|no_alloc_shim|alloc_error_handler)"  # the entry points
    r"|__(rg|rdl)_(alloc|dealloc|realloc|oom)"  # a registered allocator, and the default one
    r"|^<?alloc::| as alloc::|<alloc::"  # the `alloc` crate, demangled
)


def run(*command: str) -> str:
    done = subprocess.run(command, cwd=RUST_DIR, capture_output=True, text=True, check=False)
    if done.returncode != 0:
        sys.exit(f"{' '.join(command)} failed:\n{done.stderr}")
    return done.stdout


def artifacts(kinds: set[str], *arguments: str) -> list[str]:
    """Builds, and returns the files of those kinds Cargo reports for the target."""
    out = run("cargo", "build", "--workspace", "--locked", "--target", TARGET,
              "--message-format=json-render-diagnostics", *arguments)
    return [
        name
        for message in map(json.loads, out.splitlines())
        if message["reason"] == "compiler-artifact" and kinds.issuperset(message["target"]["kind"])
        for name in message["filenames"]
        if not name.endswith(".rmeta")
    ]


def judge(what: str, files: list[str], nm: pathlib.Path) -> bool:
    """Reports what the files' symbol tables hold; true if none allocates."""
    errors, symbols = [], 0
    for file in files:
        found = run(str(nm), "--demangle", "--format=just-symbols", file).splitlines()
        symbols += len(found)
        for symbol in sorted({s for s in found if ALLOCATOR.search(s)}):
            errors.append(f"{pathlib.Path(file).name}: {symbol}")
    if not symbols:
        errors.append(f"nothing was read: {len(files)} {what} with no symbol")
    if errors:
        print("Rust's allocator is linked:", file=sys.stderr)
        for e in errors:
            print(f"  - {e}", file=sys.stderr)
        return False
    print(f"no allocation: {len(files)} {what}, {symbols} symbols, none of Rust's allocator")
    return True


def main() -> int:
    if len(sys.argv) != 1:
        print(__doc__, file=sys.stderr)
        return 2
    host = re.search(r"^host: (.*)$", run("rustc", "-vV"), re.M).group(1)
    nm = pathlib.Path(run("rustc", "--print", "sysroot").strip(),
                      "lib/rustlib", host, "bin/llvm-nm")
    # Libraries first: a program that needs an allocator and has none does not
    # link, and the library's symbols say which crate is to blame.
    libraries = artifacts({"lib"}, "--lib", "--target-dir", "target/no-allocation",
                          "--config", 'build.rustflags=["-Clink-dead-code"]')
    if not judge("libraries", libraries, nm):
        return 1
    programs = artifacts({"bin", "example"}, "--bins", "--examples", "--release")
    return 0 if judge("programs", programs, nm) else 1


if __name__ == "__main__":
    sys.exit(main())
