#!/usr/bin/env bash
# Measures the proof library layer by layer with `#proof_stats` (Millipede/Meta/ProofStats.lean)
# over the modules of Millipede and MillipedeLink. It appends one row per layer, tagged with the
# commit, to doc/measurements/proof-map.tsv, replacing the rows of that commit, and prints the
# unlisted beside pairs and the statements that are not proved, together with any orphan or stale
# entry of doc/open-claims.md.
#
# Usage: scripts/measure/proof-map.sh [--detail]
# With --detail it also prints the theorems that no declaration or one declaration uses.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
lake build -q Millipede MillipedeLink Millipede.Meta.ProofStats >/dev/null
out=$(printf 'import Millipede\nimport MillipedeLink\nimport Millipede.Meta.ProofStats\n#proof_stats\n' \
  | mp_lean --stdin 2>&1) || { echo "$out" | head -20; echo "proof-map: #proof_stats failed"; exit 1; }
commit=$(git rev-parse --short HEAD)
tsv=doc/measurements/proof-map.tsv
mkdir -p "$(dirname "$tsv")"
rows=$(grep -P '^ROW\t' <<<"$out" | cut -f2-)
header=$(head -1 <<<"$rows")
{ echo -e "commit\t$header"
  if [ -f "$tsv" ]; then tail -n +2 "$tsv" | grep -vP "^$commit\t" || true; fi
  tail -n +2 <<<"$rows" | sed "s/^/$commit\t/"
} > "$tsv.new" && mv "$tsv.new" "$tsv"
column -t -s $'\t' <<<"$rows"
echo "-- beside pairs not in scripts/measure/pairs-kept.txt --"
grep -P '^PAIR\t' <<<"$out" | cut -f2- | column -t -s $'\t' || true
echo "-- statements not proved, and open-claims entries out of step --"
grep -P '^STMT\t' <<<"$out" | grep -vP '\tproved\tok\t' | cut -f2- || true
if [ "${1:-}" = "--detail" ]; then
  echo "-- theorems no declaration uses (USE0) or one uses (USE1) --"
  grep -P '^USE[01]\t' <<<"$out" || true
fi
