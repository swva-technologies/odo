# SPDX-License-Identifier: MIT
"""Puts a small partition with a few files at the end of a copy of a disk.

Images that distributions publish for clouds have no user who can log in.  Their `cloud-init` makes
one from a file system named `cidata` that it finds on a disk, which is the way that its own
documents give for a machine without a cloud.  Everything that is on the disk already stays as it
is, but for the partition table, which names one partition more.
"""

import pathlib
import struct
import uuid
import zlib

SECTOR = 512
# The partition: 1 MiB of FAT12, with clusters of one sector.
SECTORS, RESERVED, TABLES, TABLE, ROOT = 2048, 1, 2, 6, 32
BASIC_DATA = uuid.UUID("ebd0a0a2-b9e5-4433-87c0-68b6b72699c7")
# Any will do that no other partition has.
OURS = uuid.UUID("6f646f00-0000-4000-8000-000063696461")
HEADER = "<8sIIIIQQQQ16sQIII"


def long_name(name: str) -> bytes:
    """The entries that hold a file's whole name, 13 characters in each, last ones first."""
    short = short_name(name)
    total = 0
    for byte in short:
        total = ((total >> 1) + ((total & 1) << 7) + byte) & 0xFF
    parts = [name[at:at + 13] for at in range(0, len(name), 13)]
    entries = []
    for number, part in enumerate(parts, 1):
        text = (part + "\0" * (len(part) < 13)).encode("utf-16-le").ljust(26, b"\xff")
        last = 0x40 if number == len(parts) else 0
        entries.append(bytes([number | last]) + text[:10] + bytes([0x0F, 0, total]) + text[10:22]
                       + bytes(2) + text[22:])
    return b"".join(reversed(entries))


def short_name(name: str) -> bytes:
    """A name of eight characters and three that stands for it."""
    return (name.replace("-", "")[:6].upper() + "~1").ljust(11).encode()


def file_system(label: str, files: dict[str, bytes]) -> bytes:
    """A FAT12 file system with these files."""
    boot = (b"\xeb\x3c\x90" + b"odo     "
            + struct.pack("<HBHBHHBHHHII", SECTOR, 1, RESERVED, TABLES, ROOT, SECTORS, 0xF8, TABLE,
                          32, 2, 0, 0)
            + struct.pack("<BBBI", 0x80, 0, 0x29, 0x6F646F) + label.ljust(11).encode()
            + b"FAT12   ").ljust(510, b"\0") + b"\x55\xaa"
    links = [0xFF8, 0xFFF]
    root = label.ljust(11).encode() + bytes([0x08]) + bytes(20)
    data = b""
    for name, content in files.items():
        first, count = len(links), -(-len(content) // SECTOR)
        links += [*range(first + 1, first + count), 0xFFF]
        # The first day that such a file can have.
        root += long_name(name) + short_name(name) + bytes([0x20]) + bytes(4) + struct.pack(
            "<HHHHHHI", 0x21, 0x21, 0, 0, 0x21, first, len(content))
        data += content.ljust(count * SECTOR, b"\0")
    links += [0] * (len(links) % 2)
    table = b"".join((low | high << 12).to_bytes(3, "little")
                     for low, high in zip(links[::2], links[1::2])).ljust(TABLE * SECTOR, b"\0")
    whole = boot + table * TABLES + root.ljust(ROOT * 32, b"\0") + data
    if len(whole) > SECTORS * SECTOR:
        raise ValueError("the files do not fit")
    return whole.ljust(SECTORS * SECTOR, b"\0")


def lengthen(disk: pathlib.Path, sectors: int) -> None:
    """Puts zeros after a disk, up to this many sectors."""
    if disk.stat().st_size > sectors * SECTOR:
        raise ValueError(f"{disk}: has more than {sectors} sectors")
    with disk.open("r+b") as image:
        image.truncate(sectors * SECTOR)


def add(disk: pathlib.Path, label: str, files: dict[str, bytes]) -> None:
    """Adds the partition to a disk that has a GUID partition table with a place for it."""
    with disk.open("r+b") as image:
        image.seek(SECTOR)
        fields = list(struct.unpack_from(HEADER, image.read(SECTOR)))
        if fields[0] != b"EFI PART" or fields[2] != struct.calcsize(HEADER) or fields[12] != 128:
            raise ValueError(f"{disk}: no partition table that this program knows")
        image.seek(fields[10] * SECTOR)
        entries = bytearray(image.read(fields[11] * 128))
        # The end of the disk as it is, in whole MiB, then the partition, then the second table.
        start = -(-image.seek(0, 2) // 2**20) * 2048
        spare = start + SECTORS
        last = spare + len(entries) // SECTOR
        empty = next(at for at in range(0, len(entries), 128) if not any(entries[at:at + 16]))
        entries[empty:empty + 128] = struct.pack(
            "<16s16sQQQ72s", BASIC_DATA.bytes_le, OURS.bytes_le, start, spare - 1, 0,
            label.encode("utf-16-le"))
        for here, other, table in [(1, last, fields[10]), (last, 1, spare)]:
            fields[3], fields[5:7], fields[8], fields[10] = 0, [here, other], spare - 1, table
            fields[13] = zlib.crc32(entries)
            fields[3] = zlib.crc32(struct.pack(HEADER, *fields))
            image.seek(table * SECTOR)
            image.write(entries)
            image.seek(here * SECTOR)
            image.write(struct.pack(HEADER, *fields).ljust(SECTOR, b"\0"))
        image.seek(start * SECTOR)
        image.write(file_system(label, files))
        # The first sector says how long the disk is, for programs that know no such table.
        image.seek(446 + 12)
        image.write(struct.pack("<I", min(last, 2**32 - 1)))
