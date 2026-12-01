#!/usr/bin/env bash
# Elaborates every bench/mp/*.lean, so that the bench sources stay valid between runs of
# scripts/measure/bench.sh. Elaborates the files concurrently and fails if any does not.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
mkdir -p .lake/bench
pids=(); files=(bench/mp/*.lean)
for f in "${files[@]}"; do mp_lean "$f" > /dev/null & pids+=($!); done
for i in "${!pids[@]}"; do
  wait "${pids[$i]}" || { echo "bench-elab: ${files[$i]} does not elaborate"; exit 1; }
done
echo "bench-elab: $(ls bench/mp/*.lean | wc -l) files elaborate"
