#!/usr/bin/env bash
# Links the module objects that Tests/CInterop.lean writes to .lake/test-cinterop with C code by the
# system tools and runs the programs. The root module of pC, which calls the C functions of
# Tests/cinterop/helper.c, is linked by GNU ld and by ld.lld starting at its entry and must exit
# with 42; the C program Tests/cinterop/main.c, which calls the exports of modules A and lib, is
# linked by the C compiler and must exit with 48. With --selftest the C files are compiled with
# SEED, which swaps the arguments of one call in each direction, and the check passes only if every
# program then exits with another status. Exit status 0 means every check passed.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
seed=(); selftest=0
[ "${1:-}" = "--selftest" ] && { seed=(-DSEED); selftest=1; }

dir=.lake/test-cinterop
mp_build Tests.CInterop >/dev/null
[ -s "$dir/croot.o" ] || mp_lean Tests/CInterop.lean >/dev/null
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
fail=0
# check NAME STATUS EXPECTED: in a normal run the status must be EXPECTED, in a selftest another
check() {
  if [ "$selftest" = 1 ] && [ "$2" != "$3" ]; then echo "cinterop-check: ok: seeded $1 exits $2"
  elif [ "$selftest" = 0 ] && [ "$2" = "$3" ]; then echo "cinterop-check: ok: $1 exits $2"
  else echo "cinterop-check: FAIL: $1 exits $2 (expected $3, selftest $selftest)"; fail=1; fi
}
"$CC_X64" -c -O2 -ffreestanding -fno-pic -fno-stack-protector "${seed[@]}" -o "$work/helper.co" \
  Tests/cinterop/helper.c
for ld in "$LD_X64" ld.lld; do
  if "$ld" -static -e mp_main -o "$work/root.exe" "$dir/croot.o" "$work/helper.co"; then
    rc=0; $RUN_X64 "$work/root.exe" </dev/null >/dev/null 2>&1 || rc=$?
    check "Millipede calling C ($(basename "$ld"))" "$rc" 42
  else echo "cinterop-check: FAIL: $ld refuses the link of croot.o"; fail=1; fi
done
if "$CC_X64" -no-pie -O2 "${seed[@]}" -o "$work/main.exe" Tests/cinterop/main.c \
    "$dir/Tests.Sep.A.o" "$dir/lib.o"; then
  rc=0; $RUN_X64 "$work/main.exe" </dev/null >/dev/null 2>&1 || rc=$?
  check "C calling Millipede" "$rc" 48
else echo "cinterop-check: FAIL: the C compiler refuses the link of main.c"; fail=1; fi
exit "$fail"
