#!/usr/bin/env bash
# Report the reviewable surface of the compiler: the comment-aware breakdown of definitions,
# theorem statements, and proofs per directory (scripts/loc.sh --breakdown), and the transitive
# statement-type closure from the headline theorems (scripts/lib/Statements.lean --surface).
set -euo pipefail
cd "$(dirname "$0")/.."

echo "=== Compiler Line Breakdown ==="
bash scripts/loc.sh --breakdown
echo ""
echo "=== Headline Statement-Type Surface ==="
timeout 90s lake env lean -M 4096 --run scripts/lib/Statements.lean --surface
