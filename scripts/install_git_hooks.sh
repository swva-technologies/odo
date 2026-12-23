#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# Points git at the tracked hooks in scripts/git-hooks.
#   install_git_hooks.sh          install
#   install_git_hooks.sh --check  exit non-zero unless installed
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
want="scripts/git-hooks"
if [[ "${1:-}" == "--check" ]]; then
  have="$(git -C "${root}" config --get core.hooksPath || true)"
  if [[ "${have}" != "${want}" ]]; then
    echo "git hooks not installed (core.hooksPath='${have}'); run scripts/install_git_hooks.sh" >&2
    exit 1
  fi
  echo "git hooks installed"
  exit 0
fi
git -C "${root}" config core.hooksPath "${want}"
echo "installed: core.hooksPath=${want}"
