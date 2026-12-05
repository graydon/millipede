#!/usr/bin/env bash
# The gate with every target: scripts/check.sh, then the library MillipedeOther, which holds the
# soundness theorems, proofs and tests of the arm64, RV64, Windows and macOS backends, and the
# stages of scripts/check/run-tests.sh for those targets. It is run by hand; scripts/check.sh does not
# depend on it.
set -euo pipefail
cd "$(dirname "$0")/.."
export MP_ALL_TARGETS=1
echo "== build MillipedeOther =="; lake build MillipedeOther
exec scripts/check.sh
