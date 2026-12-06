#!/usr/bin/env bash
# The gate's run of the audit of meta code from what the build made (scripts/lib/meta-audit.sh):
# the library must pass it, and its seeded run must be red, each seeded module refused for its
# reason and a clean module passed. The logic is in scripts/lib/, with the guards.
set -u
cd "$(dirname "$0")/.."
status=0
bash scripts/lib/meta-audit.sh || status=1
if bash scripts/lib/meta-audit.sh --seed; then
  echo "test-meta-audit: the seeded run passed, so a refusal no longer fires"
  status=1
fi
if [ "$status" = 0 ]; then echo "test-meta-audit: ok"; else echo "test-meta-audit: red"; fi
exit $status
