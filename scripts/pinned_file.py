# SPDX-License-Identifier: MIT
"""A file from elsewhere that Odo is tested with, held to the hash that its pin says."""

import hashlib
import pathlib
import sys
import urllib.request


def digest(path: pathlib.Path) -> str:
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def fetched(kept: pathlib.Path, address: str, sha256: str, what: str) -> pathlib.Path:
    """The file at `address`, fetched unless it is kept already.  `what` it is, for a message."""
    if kept.exists() and digest(kept) == sha256:
        return kept
    kept.parent.mkdir(parents=True, exist_ok=True)
    new = kept.with_name(f"{kept.name}.new")
    with urllib.request.urlopen(address, timeout=60) as answer, new.open("wb") as file:
        while piece := answer.read(1 << 20):
            file.write(piece)
    got = digest(new)
    if got != sha256:
        new.unlink()
        sys.exit(f"{what}: its hash is {got}, and not the pinned one")
    new.replace(kept)
    return kept
