#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# Installs Odo's toolchains and git hooks.  Idempotent.
#
# - Lean: the elan binary and the toolchain named in `lean-toolchain`, both
#   release archives from GitHub pinned by SHA-256 (the same pins seLe4n
#   uses).  Nothing is executed or unpacked before its hash is checked.
# - Rust: rustup must already be present; the toolchain, components and the
#   aarch64 target come from `rust/rust-toolchain.toml` on first use, each
#   verified by rustup against the release's channel manifest.
# - Git hooks: scripts/install_git_hooks.sh.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

ELAN_VERSION="v4.2.1"
# The one toolchain these hashes are for; `lean-toolchain` must name it.
LEAN_VERSION="v4.28.0"
case "$(uname -s)-$(uname -m)" in
  Linux-x86_64)
    elan_archive="elan-x86_64-unknown-linux-gnu.tar.gz"
    elan_sha256="4e717523217af592fa2d7b9c479410a31816c065d66ccbf0c2149337cfec0f5c"
    lean_dir="lean-${LEAN_VERSION#v}-linux"
    lean_sha256="b02b74bb23e93e5b05f03f51ad06274814337d107718a02b6f89dc4db1387416" ;;
  Linux-aarch64)
    elan_archive="elan-aarch64-unknown-linux-gnu.tar.gz"
    elan_sha256="bb78726ace6a912c7122a389018bcd69d9122ce04659800101392f7db380d3b3"
    lean_dir="lean-${LEAN_VERSION#v}-linux_aarch64"
    lean_sha256="c608141afb645c7faa3845cc5dc503890ae329a82359f9bf37358d1fab499f81" ;;
  *)
    echo "no pinned Lean toolchain for $(uname -sm); supported: Linux x86_64, aarch64" >&2
    exit 1 ;;
esac

# fetch <url> <sha256> <output>: download, then refuse a wrong hash.
fetch() {
  curl --proto '=https' --tlsv1.2 -fsSL "$1" -o "$3"
  local got
  got="$(sha256sum "$3" | cut -d' ' -f1)"
  if [[ "${got}" != "$2" ]]; then
    echo "SHA-256 mismatch for $1: got ${got}, expected $2" >&2
    exit 1
  fi
}

if [[ "$(cat "${root}/lean-toolchain")" != "leanprover/lean4:${LEAN_VERSION}" ]]; then
  echo "lean-toolchain is not ${LEAN_VERSION}: update the version and hashes here with it" >&2
  exit 1
fi
elan_home="${ELAN_HOME:-${HOME}/.elan}"
toolchain="${elan_home}/toolchains/leanprover--lean4---${LEAN_VERSION}"
work="$(mktemp -d)"
trap 'rm -rf "${work}"' EXIT

if [[ -f "${elan_home}/env" ]]; then
  # shellcheck disable=SC1091
  source "${elan_home}/env"
fi
if ! command -v elan >/dev/null 2>&1; then
  fetch "https://github.com/leanprover/elan/releases/download/${ELAN_VERSION}/${elan_archive}" \
    "${elan_sha256}" "${work}/elan.tar.gz"
  tar -xzf "${work}/elan.tar.gz" -C "${work}"
  "${work}/elan-init" -y --default-toolchain none
  # shellcheck disable=SC1091
  source "${elan_home}/env"
fi
if [[ ! -x "${toolchain}/bin/lean" ]]; then
  fetch "https://github.com/leanprover/lean4/releases/download/${LEAN_VERSION}/${lean_dir}.zip" \
    "${lean_sha256}" "${work}/lean.zip"
  unzip -q "${work}/lean.zip" -d "${work}"
  mkdir -p "${elan_home}/toolchains"
  # Into place in one step, so an interrupted run leaves no half toolchain.
  mv "${work}/${lean_dir}" "${toolchain}.new"
  mv "${toolchain}.new" "${toolchain}"
fi
(cd "${root}" && lake --version)

if ! command -v rustup >/dev/null 2>&1; then
  echo "rustup not found: install it from https://rustup.rs, then re-run" >&2
  exit 1
fi
(cd "${root}/rust" && cargo --version && rustup show active-toolchain)

"${root}/scripts/install_git_hooks.sh"
