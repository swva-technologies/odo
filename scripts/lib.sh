#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# Shared helpers for Odo's tiered test scripts.  Source, don't execute.
#
#   run_step <label> <command...>   run one check, record PASS/FAIL
#   finish                          print the summary, exit non-zero on failure
#
# A tier stops at its first failing check unless `--continue` is passed
# (or ODO_CONTINUE=1), in which case every failure is collected first.
set -euo pipefail

# Idempotent: the tier aggregators source each tier, which sources this.
if [[ -n "${ODO_LIB_LOADED:-}" ]]; then
  return 0
fi
ODO_LIB_LOADED=1

ODO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export ODO_ROOT
ODO_CONTINUE="${ODO_CONTINUE:-0}"
for arg in "$@"; do
  [[ "${arg}" == "--continue" ]] && ODO_CONTINUE=1
done
export ODO_CONTINUE

ODO_FAILURES=()

if [[ -f "${HOME}/.elan/env" ]]; then
  # shellcheck disable=SC1091
  source "${HOME}/.elan/env"
fi

run_step() {
  local label="$1"
  shift
  printf '[RUN ] %s\n' "${label}"
  local start=${SECONDS}
  if (cd "${ODO_ROOT}" && "$@"); then
    printf '[PASS] %s (%ss)\n' "${label}" "$((SECONDS - start))"
  else
    printf '[FAIL] %s (%ss)\n' "${label}" "$((SECONDS - start))" >&2
    ODO_FAILURES+=("${label}")
    if [[ "${ODO_CONTINUE}" != "1" ]]; then
      finish
    fi
  fi
}

# Run a command from rust/, where rust-toolchain.toml takes effect.
in_rust() {
  (cd "${ODO_ROOT}/rust" && "$@")
}

finish() {
  if [[ ${#ODO_FAILURES[@]} -eq 0 ]]; then
    printf 'All checks passed.\n'
    exit 0
  fi
  printf '%d check(s) failed:\n' "${#ODO_FAILURES[@]}" >&2
  printf '  - %s\n' "${ODO_FAILURES[@]}" >&2
  exit 1
}
