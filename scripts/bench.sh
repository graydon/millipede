#!/usr/bin/env bash
# Compare the code Millipede compiles for the example functions of Millipede/Examples/Basic.lean
# with the C versions in scripts/examples/bench-ref.c compiled by gcc -O1. The module ends with
# `mp unit`, and `mp emit` writes its object. The driver scripts/examples/bench.c times both on
# the same arguments and prints the time per call and the ratio of Millipede's to gcc's, which
# DECISIONS.md asks to keep within two, and four early.
set -u
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
corpus=scripts/examples
lake build Millipede.Examples.Basic >"$work/build.log" 2>&1 \
  || { grep -E 'error' "$work/build.log" | head; exit 1; }
printf 'import Millipede.Examples.Basic\nmp emit Millipede.Examples.Basic "%s"\n' \
  "$work/basic.o" >"$work/emit.lean"
lake env lean "$work/emit.lean" >/dev/null || exit 1
gcc -O1 -c -o "$work/ref.o" "$corpus/bench-ref.c" || exit 1
gcc -O1 -o "$work/bench" "$corpus/bench.c" "$work/ref.o" "$work/basic.o" || exit 1
"$work/bench"
