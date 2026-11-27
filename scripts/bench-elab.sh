#!/usr/bin/env bash
# Elaborates every bench/mp/*.lean, so that the bench sources stay valid between runs of
# scripts/bench.sh. Fails on the first file that does not elaborate.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .lake/bench
for f in bench/mp/*.lean; do
  lake env lean "$f" > /dev/null || { echo "bench-elab: $f does not elaborate"; exit 1; }
done
echo "bench-elab: $(ls bench/mp/*.lean | wc -l) files elaborate"
