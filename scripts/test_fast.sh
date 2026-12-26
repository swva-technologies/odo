#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Tier 0 + 1: hygiene and build.  Pass --continue to collect every failure.
# shellcheck source=scripts/lib.sh
source "$(dirname "${BASH_SOURCE[0]}")/lib.sh"
# shellcheck source=scripts/test_tier0_hygiene.sh
source "${ODO_ROOT}/scripts/test_tier0_hygiene.sh"
# shellcheck source=scripts/test_tier1_build.sh
source "${ODO_ROOT}/scripts/test_tier1_build.sh"
finish
