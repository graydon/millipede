#!/usr/bin/env bash
# Checks that the data layout follows the C layout for naturally aligned fields. The script
# compiles scripts/check/layout-check.c (sizeof, _Alignof and offsetof of a dozen structs and sums) with
# gcc for x64 and for arm64, runs both programs (each natively on a host of its architecture and
# under qemu elsewhere) and compares their output with Lean's layout of the same types, which
# Tests/Layout.lean `report` produces and scripts/check/layout-dump.lean prints. Exit status 0 means the
# outputs are identical.
#
# With `--selftest`, each seeded bug must make the comparison fail: on the C side the structs
# declared `__attribute__((packed))` (-DPACKED), on the Lean side a layout without tail padding
# (`notail`) and one without field alignment (`noalign`).
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
mp_build Tests.Layout >/dev/null
"$CC_A64" -static -std=gnu11 -O0 -o "$tmp/c" scripts/check/layout-check.c
"$CC_A64" -static -std=gnu11 -O0 -DPACKED -o "$tmp/c-packed" scripts/check/layout-check.c
$RUN_A64 "$tmp/c" > "$tmp/c.txt"
cs="c"
if "$CC_X64" -static -std=gnu11 -O0 -o "$tmp/c-x64" scripts/check/layout-check.c 2> "$tmp/x64.err"; then
  $RUN_X64 "$tmp/c-x64" > "$tmp/c-x64.txt"; cs="c-x64 c"
else
  echo "layout-check: SKIPPED x64: $CC_X64 cannot link a static C program: $(head -1 "$tmp/x64.err")"
fi
mp_lean --run scripts/check/layout-dump.lean > "$tmp/lean.txt"

if [ "${1:-}" = "--selftest" ]; then
  $RUN_A64 "$tmp/c-packed" > "$tmp/c-packed.txt"
  mp_lean --run scripts/check/layout-dump.lean notail > "$tmp/notail.txt"
  mp_lean --run scripts/check/layout-dump.lean noalign > "$tmp/noalign.txt"
  ok=1
  for pair in "c-packed.txt lean.txt" "c.txt notail.txt" "c.txt noalign.txt"; do
    set -- $pair
    if diff -q "$tmp/$1" "$tmp/$2" >/dev/null; then
      echo "layout-check selftest: seeded bug ($1 vs $2) NOT detected"; ok=0
    fi
  done
  [ "$ok" = 1 ] || exit 1
  echo "layout-check selftest: 3/3 seeded bugs detected"
  exit 0
fi

for c in $cs; do
  if ! diff -u "$tmp/$c.txt" "$tmp/lean.txt"; then
    echo "layout-check: Lean layout differs from gcc ($c)"; exit 1
  fi
done
echo "layout-check: $(wc -l < "$tmp/c.txt") types agree with gcc ($cs)"
