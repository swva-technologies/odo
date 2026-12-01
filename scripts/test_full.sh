#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# Tier 0-3: everything, including the aarch64 target build.
# shellcheck source=scripts/lib.sh
source "$(dirname "${BASH_SOURCE[0]}")/lib.sh"
# shellcheck source=scripts/test_tier0_hygiene.sh
source "${ODO_ROOT}/scripts/test_tier0_hygiene.sh"
# shellcheck source=scripts/test_tier1_build.sh
source "${ODO_ROOT}/scripts/test_tier1_build.sh"
# shellcheck source=scripts/test_tier2_conformance.sh
source "${ODO_ROOT}/scripts/test_tier2_conformance.sh"
# shellcheck source=scripts/test_tier3_target.sh
source "${ODO_ROOT}/scripts/test_tier3_target.sh"
finish
