#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Write a manifest from its source form, by the layout `Odo/Manifest/Spec.lean`
states.

    scripts/make_manifest.py SOURCE OUTPUT IMAGES

SOURCE is TOML, as in `examples/two_guests.toml`, and IMAGES is the directory
its image files are in.  Rows are named in the source and numbered here.  A
name that is not there, a key that has no meaning or a value of the wrong type
is an error.  Whether the system described is a good one is not looked at, and
nothing trusts this program: the validator on the target checks the whole
manifest.
"""

import collections.abc
import hashlib
import pathlib
import re
import struct
import sys
import tomllib

USES = {"memory": 0, "shareable": 1, "device": 2, "bus-master": 3}
KINDS = {"call": 0, "signal": 1}
# What an access to an address where nothing is does to a machine.
UNCLAIMED = {"abort": 0, "end": 1}
WINDOW = ("color", "width", "height", "slots")
RUN = ("core", "priority", "budget", "period")


class Mistake(Exception):
    """The source cannot be turned into a manifest."""


class Row:
    """The keys of one entry, each of which must be used."""

    def __init__(self, where: str, entry: object):
        if not isinstance(entry, dict):
            raise Mistake(f"{where} is not a table")
        self.where, self.entry = where, dict(entry)

    def take(self, key: str, kind: type, default: object = None):
        value = self.entry.pop(key, default)
        # A bool is an int in Python and not in TOML.
        if type(value) is not kind:
            raise Mistake(f"{self.where}: {key} must be given, as {kind.__name__}")
        if kind is int and not 0 <= value < 2**64:
            raise Mistake(f"{self.where}: {key} is not a 64-bit number")
        return value

    def find(self, key: str, names: dict[str, int], default: str | None = None) -> int:
        return self.look_up(self.take(key, str, default), names)

    def find_all(self, key: str, names: dict[str, int]) -> list[int]:
        return [self.look_up(name, names) for name in self.take(key, list, [])]

    def look_up(self, name: object, names: dict[str, int]) -> int:
        if not isinstance(name, str) or name not in names:
            raise Mistake(f"{self.where}: there is no {name}")
        return names[name]

    def characters(self, key: str) -> tuple[int, int]:
        """Up to 16 characters, as two words."""
        value = self.take(key, str).encode()
        if len(value) > 16:
            raise Mistake(f"{self.where}: {key} has more than 16 characters")
        return struct.unpack("<2Q", value.ljust(16, b"\0"))

    def address(self, key: str) -> int:
        """The address of a network device, as in `02:00:00:00:00:01`, or 0 without one."""
        text = self.take(key, str, "")
        if not text:
            return 0
        if not re.fullmatch("[0-9a-f]{2}(:[0-9a-f]{2}){5}", text):
            raise Mistake(f"{self.where}: {key} is no address")
        return int.from_bytes(bytes.fromhex(text.replace(":", "")), "little")

    def order(self, key: str) -> int:
        """The number a row is sorted by; `take` refuses one that is not."""
        value = self.entry.get(key)
        return value if type(value) is int else 0

    def end(self) -> None:
        if self.entry:
            raise Mistake(f"{self.where}: unknown {', '.join(self.entry)}")


def manifest(source: dict, read: collections.abc.Callable[[str], bytes]) -> bytes:
    """The manifest, if `read` gives an image's file by its name."""
    top = Row("the source", source)
    named = {k: top.take(k, dict, {}) for k in ("domains", "images", "programs", "machines", "disks")}
    desktop = top.take("desktop", dict, {})
    listed = {k: top.take(k, list, []) for k in ("regions", "interrupts", "channels")}
    top.end()
    rows = {kind: [Row(name, entry) for name, entry in named[kind].items()] for kind in named}
    rows |= {
        kind: [Row(f"{kind}[{i}]", entry) for i, entry in enumerate(listed[kind])]
        for kind in listed
    }
    # The core wants these in increasing order.
    rows["images"].sort(key=lambda row: row.order("item"))
    programs = {row.where: i for i, row in enumerate(rows["programs"])}
    rows["machines"].sort(key=lambda row: programs.get(str(row.entry.get("monitor")), 0))
    domains = {row.where: i for i, row in enumerate(rows["domains"])}
    files = {row.where: i for i, row in enumerate(rows["images"])}
    owners = {name: (0, i) for name, i in programs.items()}
    for i, row in enumerate(rows["machines"]):
        if row.where in owners:
            raise Mistake(f"{row.where} is both a program and a machine")
        owners[row.where] = (1, i)

    tables: list[list[tuple[int, ...]]] = [[] for _ in range(13)]
    shares, vcpus = tables[6], tables[4]
    for i, row in enumerate(rows["domains"]):
        label = row.take("confidential", bool, False) | row.take("trusted", bool, False) << 1
        reach = {i, *row.find_all("reaches", domains)}
        tables[0].append((label, sum(1 << j for j in reach)))
    for row in rows["images"]:
        contents = read(row.take("file", str))
        digest = struct.unpack("<4Q", hashlib.sha256(contents).digest())
        tables[1].append((row.take("item", int), *digest))
    for row in rows["programs"]:
        place = (row.find("domain", domains), row.find("image", files))
        tables[2].append((*place, *(row.take(key, int) for key in RUN)))
    seat = Row("desktop", desktop)
    if desktop:
        tables[9].append((seat.find("screen", programs), seat.find("input", programs)))
    seat.end()
    disks = {row.where: i for i, row in enumerate(rows["disks"])}
    for row in rows["disks"]:
        tables[11].append((row.find("server", programs), row.take("sectors", int)))
    windows = {}
    for i, row in enumerate(rows["machines"]):
        # The parts of real disks that each of the machine's two is made of, one after another.
        parts = {key: [Row(f"{row.where}: {key}[{j}]", part)
                       for j, part in enumerate(row.take(key, list, []))]
                 for key in ("disk", "variables")}
        for use, own in enumerate(parts.values()):
            for part in own:
                # It is written, only read, or its changes are kept elsewhere until the next start.
                read_only, fresh = part.take("read_only", bool, False), "changes" in part.entry
                if read_only and fresh:
                    raise Mistake(f"{part.where}: what is only read has no changes")
                access = 2 if fresh else int(read_only)
                tables[12].append((i, part.find("of", disks), part.take("first", int),
                                   part.take("count", int), use, access,
                                   part.take("changes", int, 0)))
                part.end()
        flags = (row.take("debugged", bool, False), row.take("exposed", bool, False),
                 row.take("console", bool, False),
                 row.find("unclaimed", UNCLAIMED, "abort"),
                 bool(parts["disk"]), row.take("common_pool", bool, False),
                 row.take("terminal", bool, False), row.take("entropy", bool, False),
                 row.take("sockets", bool, False), row.take("restart", bool, False),
                 bool(parts["variables"]))
        # These two name an image from 1 on, and 0 is none.
        others = [row.find(key, files) + 1 if key in row.entry else 0
                  for key in ("initramfs", "command_line")]
        tables[3].append((row.find("monitor", programs), row.find("image", files), *others,
                          sum(flag << i for i, flag in enumerate(flags)), row.address("network")))
        for j, entry in enumerate(row.take("vcpus", list)):
            vcpu = Row(f"{row.where}: vcpus[{j}]", entry)
            vcpus.append((i, *(vcpu.take(key, int) for key in RUN)))
            vcpu.end()
        if "window" in row.entry:
            windows[row.where] = (i, Row(f"{row.where}: window", row.take("window", dict)))
    rows["regions"].sort(key=lambda row: row.order("base"))
    for i, row in enumerate(rows["regions"]):
        shape = (row.take("base", int), row.take("length", int))
        tables[5].append((*shape, row.find("use", USES), *row.find("owner", owners)))
        for write, key in enumerate(("readers", "writers")):
            shares.extend((i, program, write) for program in row.find_all(key, programs))
        # A region that is for a window's pictures is shared with the screen.
        for name in [row.take("pictures", str)] if "pictures" in row.entry else []:
            if name not in windows or not desktop:
                raise Mistake(f"{row.where}: {name} has no window")
            machine, window = windows.pop(name)
            shares.append((i, tables[9][0][0], 0))
            look = (*window.characters("name"), *(window.take(key, int) for key in WINDOW))
            tables[10].append((machine, i, *look, window.take("hears", bool, False)))
            window.end()
    if windows:
        raise Mistake(f"{', '.join(windows)}: no region is for the window's pictures")
    for row in rows["interrupts"]:
        tables[7].append((row.take("number", int), *row.find("owner", owners)))
    for row in rows["channels"]:
        ends = (row.find("from", programs), row.find("to", programs))
        tables[8].append((*ends, row.find("kind", KINDS)))
    for table in (shares, tables[7], tables[8], tables[10]):
        table.sort()
    for row in (row for kind in rows.values() for row in kind):
        row.end()

    words = [len(table) for table in tables]
    words += [word for table in tables for row in table for word in row]
    return b"ODOMNFT7" + struct.pack(f"<{len(words)}Q", *words)


def main() -> int:
    if len(sys.argv) != 4:
        print(__doc__, file=sys.stderr)
        return 2
    source, output, images = map(pathlib.Path, sys.argv[1:])
    try:
        with source.open("rb") as file:
            words = manifest(tomllib.load(file), lambda name: (images / name).read_bytes())
    except (Mistake, tomllib.TOMLDecodeError, OSError) as mistake:
        print(f"{source}: {mistake}", file=sys.stderr)
        return 1
    output.write_bytes(words)
    return 0


if __name__ == "__main__":
    sys.exit(main())
