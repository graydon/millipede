#!/usr/bin/env bash
# The elaboration time of two large modules, compared with the stored times in
# scripts/meta/elab-time.txt: one function of 160 word statements, and one of 40 `if`s, which
# scripts/bench/gen.py writes. Each module is elaborated as lake elaborates
# Millipede.Examples.Small.Basic, and the test fails when one takes more than 1.3 times its stored time,
# so that a change to the elaborator that makes it slower is noticed. `--update` stores the times
# measured.
#
# Seeded check: `--seed` compares the times measured with half the stored ones and fails unless the
# comparison is then red.
set -u
cd "$(dirname "$0")/.."
stored=scripts/meta/elab-time.txt
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
lean=$(lake env which lean) || exit 1
lake build Millipede.Examples.Small.Basic >"$work/build.log" 2>&1 || { grep -E 'error' "$work/build.log" | head; exit 1; }
python3 scripts/bench/gen.py Line 170 160 line >"$work/Line.lean"
python3 scripts/bench/gen.py Ifs 170 160 ifs >"$work/Ifs.lean"
# both modules at once, each with its own setup, its time in seconds in its own file
for module in Line Ifs; do
  (PATH=$(dirname "$lean"):$PATH bash scripts/bench/elaborate.sh "$PWD" "$work/$module.lean" \
    "Bench$module" >"$work/$module.time") &
done
wait
measured=""
for module in Line Ifs; do
  read -r seconds _ rc errors <"$work/$module.time"
  if [ "$rc" != "rc=0" ] || [ "$errors" != "errors=0" ]; then
    echo "elab-time: $module does not elaborate"; head "$work/Bench$module.log"; exit 1
  fi
  measured="$measured$module $seconds"$'\n'
done
if [ "${1:-}" = "--update" ]; then
  printf '%s' "$measured" >"$stored"
  cat "$stored"
  exit 0
fi
scale=1
[ "${1:-}" = "--seed" ] && scale=0.5
slow=0
while read -r module seconds; do
  [ -n "$module" ] || continue
  limit=$(awk -v m="$module" -v s="$scale" '$1 == m { print $2 * s * 1.3 }' "$stored")
  over=$(awk -v t="$seconds" -v l="$limit" 'BEGIN { print (l == "" || t > l) ? 1 : 0 }')
  printf 'elab-time: %-5s %6.1fs, limit %6.1fs\n' "$module" "$seconds" "${limit:-0}"
  [ "$over" = 1 ] && slow=1
done <<<"$measured"
if [ "${1:-}" = "--seed" ]; then
  [ "$slow" = 1 ] && { echo "elab-time: the seeded limit was reported"; exit 0; }
  echo "elab-time: the seeded limit was not reported"; exit 1
fi
[ "$slow" = 0 ] && { echo "elab-time: ok"; exit 0; }
echo "elab-time: red (a module elaborates more slowly than 1.3 times its stored time)"
exit 1
