#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Boot Linux under Odo's monitor on the test bench: alone twice, and then two side by side.

    scripts/run_linux_guest.py          # both of these
    scripts/run_linux_guest.py alone    # one Linux, which restarts once
    scripts/run_linux_guest.py beside   # two side by side
    scripts/run_linux_guest.py fetch    # only fetches the packages

`guests/linux.json` pins a distribution's own packages of a kernel and its drivers by their
hashes.  Odo loads the kernel as a file and links none of it, as with the guest firmware
(decision D24).  The initial file system holds the drivers of the screen, the keyboard and the
pointer, and one program, `odo-bench-init`.  It checks memory, the clock, four processors, their
timers, the disk, the screen, the keyboard and the pointer from inside Linux, then restarts the
machine the first time and switches it off the second.  Of two Linux side by side, each has two
processors and a window of its own, and checks its disk and that it hears what is typed for it and
nothing else.  `odo-bench` stands in for the kernel at EL2 (decision D31), draws the screen and
looks at it.

Needs `dpkg-deb`, QEMU, and a release build for the target (Tier 3 makes one).  The packages
are kept under rust/target/linux-guest, and so is what each printed the last time, in `alone.log` and
`beside.log`, and a picture of the screen that the two shared, in `screen.png`.
"""

import hashlib
import io
import json
import pathlib
import re
import struct
import subprocess
import sys
import tarfile
import urllib.request
import zlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
PIN = ROOT / "guests/linux.json"
KEPT = ROOT / "rust/target/linux-guest"
BUILT = ROOT / "rust/target/aarch64-unknown-none-softfloat/release"
SHAPES = {
    "package": r"https?://[a-z.]+\.ubuntu\.com/[A-Za-z0-9/._+-]+\.deb",
    "sha256": "[0-9a-f]{64}",
    "files": r"\./(boot/vmlinuz-[a-z0-9.-]+|lib/modules/[A-Za-z0-9/._-]+\.ko\.zst)",
}
PACKAGES = {"kernel", "modules"}
# Where `odo-bench` looks for the guest's files, and the number of its runs there.
FILES, KERNEL, INITRAMFS = 0x47FFF000, 0x48000000, 0x4C000000
RUNS = {"alone": 1, "beside": 2}
# How many Linux are to pass their checks in either, and the size of the screen.
LINUXES = 2
SCREEN = (1280, 1024)
SECONDS = 240


def pinned() -> dict[str, dict]:
    """The pin, if each package has every field in its one form and no other field."""
    pin = json.loads(PIN.read_text())
    wrong = sorted(PACKAGES ^ pin.keys())
    for package, fields in pin.items():
        wrong += [f"{package}.{name}" for name in SHAPES.keys() ^ fields.keys()]
        for name in SHAPES.keys() & fields.keys():
            values = fields[name] if name == "files" else [fields[name]]
            if not values or not all(re.fullmatch(SHAPES[name], str(value)) for value in values):
                wrong.append(f"{package}.{name}")
    if wrong:
        sys.exit(f"linux guest: {PIN.name}: wrong {', '.join(wrong)}")
    return pin


def package(name: str, pin: dict) -> pathlib.Path:
    """A pinned package, fetched unless it is there already."""
    kept = KEPT / f"{name}.deb"
    if kept.exists() and hashlib.sha256(kept.read_bytes()).hexdigest() == pin["sha256"]:
        return kept
    with urllib.request.urlopen(pin["package"], timeout=60) as answer:
        content = answer.read()
    got = hashlib.sha256(content).hexdigest()
    if got != pin["sha256"]:
        sys.exit(f"linux guest: the hash of the {name} package is {got}, and not the pinned one")
    KEPT.mkdir(parents=True, exist_ok=True)
    kept.write_bytes(content)
    return kept


def contents(name: str, pin: dict) -> dict[str, bytes]:
    """The pinned files of a package, by their names without a directory."""
    done = subprocess.run(["dpkg-deb", "--fsys-tarfile", str(package(name, pin))],
                          stdout=subprocess.PIPE, check=True)
    found = {}
    with tarfile.open(fileobj=io.BytesIO(done.stdout)) as files:
        for path in pin["files"]:
            file = files.extractfile(path)
            if file is None:
                sys.exit(f"linux guest: {path} is not a file")
            found[pathlib.PurePosixPath(path).name] = file.read()
    return found


def initial_file_system(program: bytes, drivers: dict[str, bytes]) -> bytes:
    """A cpio archive, in the form that Linux unpacks, with the program as `/init` and the
    drivers beside it."""
    archive = bytearray()
    files = [("dev", 0o40755, b"", 0, 0), ("proc", 0o40755, b"", 0, 0),
             ("sys", 0o40755, b"", 0, 0),
             ("dev/console", 0o20600, b"", 5, 1), ("init", 0o100755, program, 0, 0),
             *((name, 0o100644, content, 0, 0) for name, content in drivers.items()),
             ("TRAILER!!!", 0, b"", 0, 0)]
    for number, (name, mode, content, major, minor) in enumerate(files, 1):
        fields = [number, mode, 0, 0, 1, 0, len(content), 0, 0, major, minor, len(name) + 1, 0]
        archive += b"070701" + "".join(f"{field:08x}" for field in fields).encode()
        archive += name.encode() + b"\0"
        archive += bytes(-len(archive) % 4) + content
        archive += bytes(-len(archive) % 4)
    return bytes(archive)


def png(pixels: bytes) -> bytes:
    """What the bench had on its screen, as a picture: it has four bytes for a pixel, of which
    the first is blue and the last nothing."""
    width, height = SCREEN
    colors = bytearray(3 * width * height)
    for color in range(3):
        colors[color::3] = pixels[2 - color::4]
    lines = b"".join(b"\0" + colors[at:at + 3 * width] for at in range(0, len(colors), 3 * width))
    parts = [(b"IHDR", struct.pack(">IIBBBBB", width, height, 8, 2, 0, 0, 0)),
             (b"IDAT", zlib.compress(lines)), (b"IEND", b"")]
    return b"\x89PNG\r\n\x1a\n" + b"".join(
        struct.pack(">I", len(content)) + name + content
        + struct.pack(">I", zlib.crc32(name + content)) for name, content in parts)


def main() -> None:
    if sys.argv[1:] == ["fetch"]:
        for name, pin in pinned().items():
            package(name, pin)
        return
    wanted = sys.argv[1:] or list(RUNS)
    if len(sys.argv) > 2 or not set(wanted) <= RUNS.keys():
        sys.exit(__doc__)
    pin = pinned()
    [linux] = contents("kernel", pin["kernel"]).values()
    drivers = contents("modules", pin["modules"])
    initramfs = initial_file_system((BUILT / "odo-bench-init").read_bytes(), drivers)
    for name in wanted:
        boot(name, linux, initramfs)


def boot(name: str, linux: bytes, initramfs: bytes) -> None:
    """Has the bench do one of the RUNS."""
    description = b"".join(n.to_bytes(8, "little") for n in (len(linux), len(initramfs), RUNS[name]))
    command = ["qemu-system-aarch64", "-machine", "virt,virtualization=on,gic-version=2",
               "-cpu", "cortex-a76", "-smp", "4", "-m", "768M", "-nodefaults",
               "-nographic", "-semihosting-config", "enable=on,target=native",
               "-kernel", str(BUILT / "odo-bench")]
    for what, content, address in [("description", description, FILES),
                                   ("kernel", linux, KERNEL), ("initramfs", initramfs, INITRAMFS)]:
        file = KEPT / what
        file.write_bytes(content)
        command += ["-device", f"loader,file={file},addr={address:#x},force-raw=on"]
    log, screen = KEPT / f"{name}.log", KEPT / "screen"
    screen.unlink(missing_ok=True)
    with log.open("wb") as printed:
        try:
            ended = subprocess.run(command, cwd=KEPT, stdin=subprocess.DEVNULL, stdout=printed,
                                   stderr=subprocess.STDOUT, timeout=SECONDS, check=False).returncode
        except subprocess.TimeoutExpired:
            ended = None
    if screen.exists():
        (KEPT / "screen.png").write_bytes(png(screen.read_bytes()))
    text = log.read_text(errors="replace")
    # A panic restarts the machine too, so how a run ended does not say enough.
    passed = text.count("init: every check passed")
    if ended != 0 or passed != LINUXES:
        # Of two guests, the other may print much after one failed.
        lines = text.splitlines()
        print("\n".join([line for line in lines[:-60] if "init: FAILED" in line] + lines[-60:]))
        how = f"took over {SECONDS} seconds" if ended is None else f"ended with {ended}"
        sys.exit(f"linux guest, {name}: the bench {how}, and {passed} of {LINUXES} runs passed their checks")
    for line in text.splitlines():
        if "init: ok: " in line or line.startswith("bench: "):
            print(line)


if __name__ == "__main__":
    main()
