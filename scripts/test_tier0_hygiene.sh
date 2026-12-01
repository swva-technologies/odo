#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# Tier 0: hygiene.  Fast checks that need no Lean build.
# shellcheck source=scripts/lib.sh
source "$(dirname "${BASH_SOURCE[0]}")/lib.sh"

run_step "version sync" python3 scripts/version_sync.py check
run_step "dependency policy (no third-party code)" python3 scripts/check_dependency_policy.py
run_step "shellcheck" bash -c 'command -v shellcheck >/dev/null || { echo "shellcheck not installed" >&2; exit 1; }; shellcheck -x scripts/*.sh scripts/git-hooks/*'
run_step "python scripts compile" python3 -m py_compile scripts/check_dependency_policy.py scripts/version_sync.py
run_step "rustfmt" in_rust cargo fmt --all --check
[[ "${BASH_SOURCE[0]}" == "$0" ]] && finish
true
