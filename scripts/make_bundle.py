#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
"""Write a boot bundle, by the layout `Odo/Spec/Bundle.lean` states.

    scripts/make_bundle.py OUTPUT KIND=FILE [KIND=FILE ...]

KIND is `component`, `guest` or `manifest`.  Items keep the order given, and
the system's description names each by its position.  Nothing trusts this
program: the reader on the target checks the whole table.
"""

import pathlib
import struct
import sys

PAGE = 0x1000
KINDS = {"component": 1, "guest": 2, "manifest": 3}
MOST_ITEMS = 256


def bundle(items: list[tuple[str, bytes]]) -> bytes:
    lines, contents = b"", b""
    start = end = -(-(32 + 32 * len(items)) // PAGE) * PAGE
    for kind, data in items:
        offset = -(-end // PAGE) * PAGE
        contents += bytes(offset - end) + data
        end = offset + len(data)
        lines += struct.pack("<4Q", KINDS[kind], offset, len(data), 0)
    table = struct.pack("<8s3Q", b"ODOBNDL1", len(items), end, 0) + lines
    return table.ljust(start, b"\0") + contents


def main() -> int:
    arguments = [a.partition("=") for a in sys.argv[2:]]
    if not arguments or any(kind not in KINDS or not name for kind, _, name in arguments):
        print(__doc__, file=sys.stderr)
        return 2
    items = [(kind, pathlib.Path(name).read_bytes()) for kind, _, name in arguments]
    empty = [name for (_, _, name), (_, data) in zip(arguments, items) if not data]
    if empty or len(items) > MOST_ITEMS:
        print(f"empty: {empty}" if empty else f"more than {MOST_ITEMS} items", file=sys.stderr)
        return 1
    pathlib.Path(sys.argv[1]).write_bytes(bundle(items))
    return 0


if __name__ == "__main__":
    sys.exit(main())
