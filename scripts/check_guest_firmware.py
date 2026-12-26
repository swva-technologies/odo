#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
"""Hold the firmware that Odo gives a guest to the one commit and image that are pinned.

    scripts/check_guest_firmware.py          # the pinned commit states the pinned hash
    scripts/check_guest_firmware.py build    # and its source builds that very image,
                                             # which Odo's loader accepts

lean-boot is UEFI firmware that runs inside a guest (decision D24).  Odo loads its
image as it loads a kernel and links none of its code: `check_dependency_policy.py`
refuses its crates and its Lean library as it refuses any other.  The pin is
`firmware/lean-boot.json`.

The first form fetches the commit from its repository, by its hash, and compares
the image's hash that lean-boot records there with the pin.  The second builds the
image with lean-boot's own command, which builds it twice, in two directories.  An
image kept from an earlier run is used again only if it has the pinned hash.
Everything is kept under rust/target/guest-firmware.
"""

import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
PIN = ROOT / "firmware/lean-boot.json"
REPOSITORY = "https://github.com/swva-technologies/lean-boot"
KEPT = ROOT / "rust/target/guest-firmware"
SOURCE = KEPT / "source"
BUILT = SOURCE / "rust/target/firmware/aarch64-unknown-none-softfloat/release/lean-boot.img"
SHAPES = {
    "repository": re.escape(REPOSITORY),
    "commit": "[0-9a-f]{40}",
    "image": re.escape("lean-boot.img"),
    "sha256": "[0-9a-f]{64}",
}


def git(*arguments: str) -> str:
    """What Git prints about the kept source.  A hook's own repository is not used."""
    clean = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    done = subprocess.run(["git", "-C", str(SOURCE), *arguments],
                          env=clean, capture_output=True, text=True, check=False)
    if done.returncode != 0:
        sys.exit(f"guest firmware: git {arguments[0]} failed:\n{done.stderr}")
    return done.stdout


def pinned() -> dict[str, str]:
    """The pin, if it has every field in its one form and no other field."""
    pin = json.loads(PIN.read_text())
    wrong = sorted(SHAPES.keys() ^ pin.keys()) or [
        name for name, shape in SHAPES.items() if not re.fullmatch(shape, str(pin[name]))]
    if wrong:
        sys.exit(f"guest firmware: {PIN.name}: wrong {', '.join(wrong)}")
    return pin


def fetch(commit: str) -> None:
    """Puts the source at the pinned commit, with nothing changed in it."""
    if not (SOURCE / ".git").exists():
        SOURCE.mkdir(parents=True, exist_ok=True)
        git("init", "--quiet")
    held = subprocess.run(["git", "-C", str(SOURCE), "cat-file", "-e", f"{commit}^{{commit}}"],
                          capture_output=True, check=False).returncode == 0
    if not held:
        git("fetch", "--quiet", "--depth", "1", REPOSITORY, commit)
    git("checkout", "--quiet", "--force", "--detach", commit)
    if git("rev-parse", "HEAD").strip() != commit:
        sys.exit(f"guest firmware: the source is not at {commit}")


def digest(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build(pin: dict[str, str]) -> pathlib.Path:
    """The pinned image, built from the source unless it is there already."""
    image = KEPT / pin["image"]
    if not image.exists() or digest(image) != pin["sha256"]:
        # What a build left must not stand in for this one, nor a stray file for a source.
        git("clean", "--quiet", "--force", "-d", "-x", "--exclude=target", "--exclude=.lake")
        BUILT.unlink(missing_ok=True)
        done = subprocess.run([sys.executable, "scripts/reproduce.py"], cwd=SOURCE, check=False)
        if done.returncode != 0:
            sys.exit("guest firmware: lean-boot's own build failed")
        if digest(BUILT) != pin["sha256"]:
            sys.exit(f"guest firmware: the image built has the hash {digest(BUILT)}, "
                     f"and the pin says {pin['sha256']}")
        shutil.copyfile(BUILT, image)
    return image


def accepted(image: pathlib.Path, pin: dict[str, str]) -> None:
    """Loads the image with Odo's loader, against the pinned hash."""
    done = subprocess.run(
        ["cargo", "test", "--locked", "-p", "odo-kernel-loader", "--test", "guest_firmware",
         "--", "--ignored"],
        cwd=ROOT / "rust", check=False,
        env={**os.environ, "GUEST_FIRMWARE": str(image), "GUEST_FIRMWARE_SHA256": pin["sha256"]})
    if done.returncode != 0:
        sys.exit("guest firmware: Odo's loader does not take the image")


def main() -> int:
    if sys.argv[1:] not in ([], ["build"]):
        print(__doc__, file=sys.stderr)
        return 2
    pin = pinned()
    fetch(pin["commit"])
    stated = git("show", f"{pin['commit']}:image.sha256")
    if stated != f"{pin['sha256']}  {pin['image']}\n":
        sys.exit(f"guest firmware: {pin['commit']} states another image: {stated.strip()}")
    if sys.argv[1:]:
        accepted(build(pin), pin)
    done = "states and builds" if sys.argv[1:] else "states"
    print(f"guest firmware: lean-boot at {pin['commit']} {done} the image {pin['sha256']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
