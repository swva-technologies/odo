#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Tier 0: hygiene.  Fast checks that need no Lean build.
# shellcheck source=scripts/lib.sh
source "$(dirname "${BASH_SOURCE[0]}")/lib.sh"

run_step hygiene "version sync" python3 scripts/version_sync.py check
run_step hygiene "changelog entries" python3 scripts/changelog_entries.py --check
run_step hygiene "dependency policy (no third-party code)" python3 scripts/check_dependency_policy.py
run_step hygiene "guest firmware pin (lean-boot)" python3 scripts/check_guest_firmware.py
run_step hygiene "identifier naming (paths)" python3 scripts/check_identifier_naming.py paths
run_step hygiene "shellcheck" bash -c 'command -v shellcheck >/dev/null || { echo "shellcheck not installed" >&2; exit 1; }; shellcheck -x scripts/*.sh scripts/git-hooks/*'
run_step hygiene "python scripts compile" bash -c 'python3 -m py_compile scripts/*.py'
run_step hygiene "rustfmt" in_rust cargo fmt --all --check
[[ "${BASH_SOURCE[0]}" == "$0" ]] && finish
true
