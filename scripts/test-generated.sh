#!/usr/bin/env bash
# The regression net of the elaborator: print, for every module of the Millipede library of arenas,
# the examples and the tests that holds an `mp def` or `mp prove`, the statement of each constant
# `mp` generates for each of its functions and the value of each such definition, with
# `scripts/lib/Statements.lean --generated`, and compare the output with the stored copy
# scripts/meta/generated.txt. A refactor of the elaborator leaves the output as it was; a change
# that is meant to change it stores the new output with `--update`, and the commit says why.
#
# Seeded check: `--seed` changes the stored copy of one hash in a scratch file and fails unless
# the comparison then reports it.
set -u
cd "$(dirname "$0")/.."
stored=scripts/meta/generated.txt
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
modules=$(git grep -l -E '^ *mp (def|prove) ' -- 'Millipede/Lib/*.lean' 'Millipede/Examples/*/*.lean' \
  'Millipede/Tests/*.lean' | sed 's/\.lean$//; s#/#.#g' | sort)
lake build $modules >"$work/build.log" 2>&1 || { grep -E 'error' "$work/build.log" | head; exit 1; }
# Run `lake env` once around xargs, scaling workers by available memory (~5 GB RSS per worker).
avail_gb=$(awk '/MemAvailable:/ { printf "%d", $2 / 1048576 }' /proc/meminfo 2>/dev/null || echo 48)
jobs=$((avail_gb / 6))
[ "$jobs" -lt 4 ] && jobs=4
max_jobs=${MILLIPEDE_GENERATED_JOBS:-16}
[ "$jobs" -gt "$max_jobs" ] && jobs=$max_jobs
printf '%s\n' $modules | lake env xargs -P "$jobs" -I{} sh -c \
  'lean --run scripts/lib/Statements.lean --generated {} >"$0/{}.txt" 2>&1 || echo "## {} failed" >>"$0/{}.txt"' \
  "$work"
for module in $modules; do cat "$work/$module.txt"; done >"$work/generated.txt"
if [ "${1:-}" = "--update" ]; then
  mkdir -p "$(dirname "$stored")"
  cp "$work/generated.txt" "$stored"
  echo "generated: stored $(grep -c '^## ' "$stored") functions"
  exit 0
fi
compare() {
  if diff -u "$1" "$work/generated.txt" >"$work/diff.txt"; then return 0; fi
  head -60 "$work/diff.txt"
  return 1
}
if [ "${1:-}" = "--seed" ]; then
  sed '0,/#[0-9]\+/s//#0/' "$stored" >"$work/seeded.txt"
  if compare "$work/seeded.txt" >/dev/null; then echo "generated: the seeded change was not reported"; exit 1; fi
  echo "generated: the seeded change was reported"
  exit 0
fi
if compare "$stored"; then
  echo "generated: $(grep -c '^## ' "$stored") functions as stored"
  exit 0
fi
echo "generated: red (a generated statement changed; store it with --update if that is intended)"
exit 1
