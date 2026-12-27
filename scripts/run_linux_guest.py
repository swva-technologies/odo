#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Boot Linux twice under Odo's monitor on the test bench.

    scripts/run_linux_guest.py          # boots it
    scripts/run_linux_guest.py fetch    # only fetches the kernel's package

`guests/linux.json` pins a distribution's own kernel package by its hash.  Odo loads the
kernel as a file and links none of it, as with the guest firmware (decision D24).  The
initial file system holds one program, `odo-bench-init`, which checks memory, the clock,
four processors, their timers and the disk from inside Linux, then restarts the machine the first time and
switches it off the second.  `odo-bench` stands in for the kernel at EL2 (decision D31).

Needs `dpkg-deb`, QEMU, and a release build for the target (Tier 3 makes one).  The package is
kept under rust/target/linux-guest, and so is what the last run printed.
"""

import hashlib
import io
import json
import pathlib
import re
import subprocess
import sys
import tarfile
import urllib.request

ROOT = pathlib.Path(__file__).resolve().parent.parent
PIN = ROOT / "guests/linux.json"
KEPT = ROOT / "rust/target/linux-guest"
BUILT = ROOT / "rust/target/aarch64-unknown-none-softfloat/release"
SHAPES = {
    "package": r"https?://[a-z.]+\.ubuntu\.com/[A-Za-z0-9/._+-]+\.deb",
    "sha256": "[0-9a-f]{64}",
    "kernel": r"\./boot/vmlinuz-[a-z0-9.-]+",
}
# Where `odo-bench` looks for the guest's files, and Linux's number among its guests.
FILES, KERNEL, INITRAMFS = 0x47FFF000, 0x48000000, 0x4C000000
LINUX = 1
RUNS = 2
SECONDS = 240


def pinned() -> dict[str, str]:
    """The pin, if it has every field in its one form and no other field."""
    pin = json.loads(PIN.read_text())
    wrong = sorted(SHAPES.keys() ^ pin.keys()) or [
        name for name, shape in SHAPES.items() if not re.fullmatch(shape, str(pin[name]))]
    if wrong:
        sys.exit(f"linux guest: {PIN.name}: wrong {', '.join(wrong)}")
    return pin


def package(pin: dict[str, str]) -> pathlib.Path:
    """The pinned package, fetched unless it is there already."""
    kept = KEPT / "package.deb"
    if kept.exists() and hashlib.sha256(kept.read_bytes()).hexdigest() == pin["sha256"]:
        return kept
    with urllib.request.urlopen(pin["package"], timeout=60) as answer:
        content = answer.read()
    got = hashlib.sha256(content).hexdigest()
    if got != pin["sha256"]:
        sys.exit(f"linux guest: the package's hash is {got}, and not the pinned one")
    KEPT.mkdir(parents=True, exist_ok=True)
    kept.write_bytes(content)
    return kept


def kernel(pin: dict[str, str]) -> bytes:
    """The kernel's file from the package."""
    done = subprocess.run(["dpkg-deb", "--fsys-tarfile", str(package(pin))],
                          stdout=subprocess.PIPE, check=True)
    with tarfile.open(fileobj=io.BytesIO(done.stdout)) as files:
        found = files.extractfile(pin["kernel"])
        if found is None:
            sys.exit(f"linux guest: {pin['kernel']} is not a file")
        return found.read()


def initial_file_system(program: bytes) -> bytes:
    """A cpio archive, in the form that Linux unpacks, with the program as `/init`."""
    archive = bytearray()
    files = [("dev", 0o40755, b"", 0, 0), ("proc", 0o40755, b"", 0, 0),
             ("sys", 0o40755, b"", 0, 0),
             ("dev/console", 0o20600, b"", 5, 1), ("init", 0o100755, program, 0, 0),
             ("TRAILER!!!", 0, b"", 0, 0)]
    for number, (name, mode, content, major, minor) in enumerate(files, 1):
        fields = [number, mode, 0, 0, 1, 0, len(content), 0, 0, major, minor, len(name) + 1, 0]
        archive += b"070701" + "".join(f"{field:08x}" for field in fields).encode()
        archive += name.encode() + b"\0"
        archive += bytes(-len(archive) % 4) + content
        archive += bytes(-len(archive) % 4)
    return bytes(archive)


def main() -> None:
    if sys.argv[1:] == ["fetch"]:
        package(pinned())
        return
    if sys.argv[1:]:
        sys.exit(__doc__)
    linux = kernel(pinned())
    initramfs = initial_file_system((BUILT / "odo-bench-init").read_bytes())
    description = b"".join(n.to_bytes(8, "little") for n in (len(linux), len(initramfs), LINUX))
    command = ["qemu-system-aarch64", "-machine", "virt,virtualization=on,gic-version=2",
               "-cpu", "cortex-a76", "-smp", "4", "-m", "512M", "-nodefaults",
               "-nographic", "-semihosting-config", "enable=on,target=native",
               "-kernel", str(BUILT / "odo-bench")]
    for name, content, address in [("description", description, FILES),
                                   ("kernel", linux, KERNEL), ("initramfs", initramfs, INITRAMFS)]:
        file = KEPT / name
        file.write_bytes(content)
        command += ["-device", f"loader,file={file},addr={address:#x},force-raw=on"]
    log = KEPT / "log"
    with log.open("wb") as printed:
        try:
            ended = subprocess.run(command, stdin=subprocess.DEVNULL, stdout=printed,
                                   stderr=subprocess.STDOUT, timeout=SECONDS, check=False).returncode
        except subprocess.TimeoutExpired:
            ended = None
    text = log.read_text(errors="replace")
    # A panic restarts the machine too, so how a run ended does not say enough.
    passed = text.count("init: every check passed")
    if ended != 0 or passed != RUNS:
        print("\n".join(text.splitlines()[-60:]))
        how = f"took over {SECONDS} seconds" if ended is None else f"ended with {ended}"
        sys.exit(f"linux guest: the bench {how}, and {passed} of {RUNS} runs passed their checks")
    for line in text.splitlines():
        if "init: ok: " in line or line.startswith("bench: "):
            print(line)


if __name__ == "__main__":
    main()
