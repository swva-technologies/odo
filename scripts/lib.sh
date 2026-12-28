#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Shared helpers for Odo's tiered test scripts.  Source, don't execute.
#
#   run_step <lane> <label> <command...>   run one check, record PASS/FAIL
#   finish                          print the summary, exit non-zero on failure
#
# A tier stops at its first failing check unless `--continue` is passed
# (or ODO_CONTINUE=1), in which case every failure is collected first.
#
# Every step belongs to one lane: `hygiene`, `lean`, `rust` or `emulator`.  All lanes run
# unless `--lane <name>` (or ODO_LANE) selects one; CI runs one job per lane.
set -euo pipefail

# Idempotent: the tier aggregators source each tier, which sources this.
if [[ -n "${ODO_LIB_LOADED:-}" ]]; then
  return 0
fi
ODO_LIB_LOADED=1

ODO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export ODO_ROOT
ODO_CONTINUE="${ODO_CONTINUE:-0}"
ODO_LANE="${ODO_LANE:-all}"
while [[ $# -gt 0 ]]; do
  case "$1" in
    --continue) ODO_CONTINUE=1 ;;
    --lane)
      ODO_LANE="${2:-}"
      shift ;;
    *)
      echo "unknown argument: $1 (expected --continue or --lane <name>)" >&2
      exit 2 ;;
  esac
  shift
done
case "${ODO_LANE}" in
  all|hygiene|lean|rust|emulator) ;;
  *)
    echo "unknown lane: '${ODO_LANE}' (expected hygiene, lean, rust or emulator)" >&2
    exit 2 ;;
esac
export ODO_CONTINUE ODO_LANE

ODO_FAILURES=()
ODO_STEPS_RUN=0

if [[ -f "${HOME}/.elan/env" ]]; then
  # shellcheck disable=SC1091
  source "${HOME}/.elan/env"
fi

run_step() {
  local lane="$1" label="$2"
  shift 2
  case "${lane}" in
    hygiene|lean|rust|emulator) ;;
    *)
      echo "step '${label}' names no lane: '${lane}'" >&2
      exit 2 ;;
  esac
  if [[ "${ODO_LANE}" != "all" && "${ODO_LANE}" != "${lane}" ]]; then
    return 0
  fi
  ODO_STEPS_RUN=$((ODO_STEPS_RUN + 1))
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
    if [[ ${ODO_STEPS_RUN} -eq 0 ]]; then
      echo "no step ran: this tier has none in lane '${ODO_LANE}'" >&2
      exit 1
    fi
    printf 'All %d checks passed.\n' "${ODO_STEPS_RUN}"
    exit 0
  fi
  printf '%d check(s) failed:\n' "${#ODO_FAILURES[@]}" >&2
  printf '  - %s\n' "${ODO_FAILURES[@]}" >&2
  exit 1
}
