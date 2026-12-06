#!/usr/bin/env bash
# The gate's run of the seeded checks of the line scanners (scripts/lib/scan-seeds.sh): every seed
# planted in a clone must be refused by test-modularity.sh and by precommit-modularity.sh on the
# staged index and on a range of commits. The logic is in scripts/lib/, with the guards.
set -u
cd "$(dirname "$0")/.."
exec bash scripts/lib/scan-seeds.sh
