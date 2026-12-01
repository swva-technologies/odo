#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# Installs Odo's toolchains and git hooks.  Idempotent.
#
# - Lean: elan, from an installer pinned by commit and SHA-256 (the same pin
#   seLe4n uses), then the toolchain named in `lean-toolchain`.
# - Rust: rustup must already be present; the toolchain, components and the
#   aarch64 target come from `rust/rust-toolchain.toml` on first use.
# - Git hooks: scripts/install_git_hooks.sh.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

ELAN_INSTALLER_URL="https://raw.githubusercontent.com/leanprover/elan/87f5ec2f5627dd3df16b346733147412c3ddeef1/elan-init.sh"
ELAN_INSTALLER_SHA256="4bacca9502cb89736fe63d2685abc2947cfbf34dc87673504f1bb4c43eda9264"

if [[ -f "${HOME}/.elan/env" ]]; then
  # shellcheck disable=SC1091
  source "${HOME}/.elan/env"
fi
if ! command -v elan >/dev/null 2>&1 && ! command -v lake >/dev/null 2>&1; then
  tmp="$(mktemp)"
  trap 'rm -f "${tmp}"' EXIT
  curl --proto '=https' --tlsv1.2 -fsSL "${ELAN_INSTALLER_URL}" -o "${tmp}"
  got="$(sha256sum "${tmp}" | cut -d' ' -f1)"
  if [[ "${got}" != "${ELAN_INSTALLER_SHA256}" ]]; then
    echo "elan installer SHA-256 mismatch: got ${got}, expected ${ELAN_INSTALLER_SHA256}" >&2
    exit 1
  fi
  sh "${tmp}" -y --default-toolchain none
  # shellcheck disable=SC1091
  source "${HOME}/.elan/env"
fi
(cd "${root}" && lake --version)

if ! command -v rustup >/dev/null 2>&1; then
  echo "rustup not found: install it from https://rustup.rs, then re-run" >&2
  exit 1
fi
(cd "${root}/rust" && cargo --version && rustup show active-toolchain)

"${root}/scripts/install_git_hooks.sh"
