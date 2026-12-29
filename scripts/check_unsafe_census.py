#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Hold every use of `unsafe`, and of volatile memory, to the files named here.

    scripts/check_unsafe_census.py

The compiler does the counting.  `--force-warn` makes it report each use of
`unsafe` and each call of a volatile access (`disallowed-methods` in
`rust/clippy.toml`) even where the code allows it, for the host with tests and
examples and for the real target.  The gate fails if a report names a file
that is not listed, or if a listed file has none left.

One thing the compiler does not report: code that a macro from another crate
expands to.  Only `odo-rt` exports a macro (`entry!`), whose two unsafe
attributes name a symbol and a section.
"""

import json
import os
import pathlib
import subprocess
import sys

RUST_DIR = pathlib.Path(__file__).resolve().parent.parent / "rust"
TARGET = "aarch64-unknown-none-softfloat"
UNSAFE = "unsafe_code"
VOLATILE = "clippy::disallowed_methods"
# Each core's declaration of its linked function, which its build script writes.
CORE_DECLARATION = "the linked function's declaration"
ALLOWED = {
    UNSAFE: {
        "odo-bench/src/attack.rs",
        "odo-bench/src/bare_metal.rs",
        "odo-bench/src/bin/odo-bench-init.rs",
        "odo-bench/src/hardware.rs",
        "odo-bench/src/kernel.rs",
        "odo-core-image/src/bare_metal.rs",
        "odo-rt/src/shared.rs",
        "odo-rt/src/start.rs",
        CORE_DECLARATION,
    },
    VOLATILE: {"odo-rt/src/shared.rs"},
}


def reports(*arguments: str) -> set[tuple[str, str, int]]:
    """The (lint, file, line) of every report on a crate of the workspace."""
    done = subprocess.run(
        ["cargo", "clippy", "--workspace", "--locked", "--target-dir", "target/census",
         "--message-format=json", "--config",
         f'build.rustflags=["--force-warn={UNSAFE}", "--force-warn={VOLATILE}"]', *arguments],
        cwd=RUST_DIR, capture_output=True, text=True, check=False,
    )
    messages = [json.loads(line) for line in done.stdout.splitlines()]
    if done.returncode != 0:
        said = [m["message"]["rendered"] for m in messages if m["reason"] == "compiler-message"]
        sys.exit(f"cargo clippy failed:\n{''.join(said)}{done.stderr}")
    found = set()
    for message in messages:
        if message["reason"] != "compiler-message":
            continue
        lint = (message["message"]["code"] or {}).get("code")
        manifest = pathlib.Path(message["manifest_path"])
        if lint not in ALLOWED or not manifest.is_relative_to(RUST_DIR):
            continue
        crate = manifest.parent.name
        for span in message["message"]["spans"]:
            if not span["is_primary"]:
                continue
            file = pathlib.Path(span["file_name"])
            if crate.startswith("odo-core-") and file.is_absolute() and file.name == "extern.rs":
                place = CORE_DECLARATION
            else:
                # A program of the test bench names the files that it shares with others by "..".
                place = os.path.normpath(file)
            found.add((lint, place, span["line_start"]))
    return found


def main() -> int:
    if len(sys.argv) != 1:
        print(__doc__, file=sys.stderr)
        return 2
    found = reports("--all-targets") | reports("--lib", "--bins", "--examples", "--target", TARGET)
    errors = [
        f"{file}:{line}: {'unsafe code' if lint == UNSAFE else 'a volatile access'}"
        for lint, file, line in sorted(found)
        if file not in ALLOWED[lint]
    ]
    for lint, files in ALLOWED.items():
        for file in sorted(files - {f for reported, f, _ in found if reported == lint}):
            errors.append(f"{file}: listed for {lint}, and the compiler reports none there")
    if errors:
        print("unsafe code outside its place:", *errors, sep="\n  - ", file=sys.stderr)
        return 1
    print(f"unsafe census: {len(found)} uses, all in the {len(ALLOWED[UNSAFE])} places allowed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
