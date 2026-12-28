#!/usr/bin/env bash
# The cheap check for iteration: build the library and the axioms test, and scan for forbidden
# tactics. The gate, scripts/gate.sh, runs everything.
set -u
cd "$(dirname "$0")/.."
if [ -x scripts/agent/cg-run ] && [ -w /run/agent-cgroup/agents ] \
   && ! grep -qE '^0::/agents\.slice/([^/]+/)?agents/' /proc/self/cgroup 2>/dev/null; then
  exec scripts/agent/cg-run --name quick --mem "${MILLIPEDE_QUICK_MEM:-32G}" -- bash "$0" "$@"
fi
status=0
lake build Millipede Millipede.Tests.Axioms 2>&1 | grep -E '^(error|✖)|error:|Build completed' || true
lake build Millipede Millipede.Tests.Axioms >/dev/null 2>&1 || status=1
python3 -I scripts/lib/forbidden.py . || status=1
if [ "$status" = 0 ]; then echo "quick: green"; else echo "quick: red"; fi
exit "$status"
