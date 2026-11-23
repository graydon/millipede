#!/usr/bin/env bash
# Checks that the backend compiles a program of many functions in time linear in their number.
# Tests/Scale.lean writes the unit file `.lake/test-scale.mpu` of a program of 12,000 distinct
# functions, a binary tree of calls, and the exit status its image must give. `mpc` compiles the
# unit on both targets, each compile within `SCALE_BOUND` seconds of CPU time (6 by default, about
# three times what the compile takes, while a backend whose passes look functions up in lists
# takes several times the bound), and the images run, under qemu-x86_64 for x64 and natively for
# arm64, and exit with that status.
# `--selftest` requires the check to fail with a bound of 0.01 seconds and with a wrong exit status.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/tools/bin:$PATH"
QEMU="${QEMU:-$HOME/tools/bin/qemu-x86_64}"
mode="${1:-}"
lake build mpc Tests.Scale >/dev/null
[ -s .lake/test-scale.mpu ] && [ -s .lake/test-scale.expect ] || lake env lean Tests/Scale.lean >/dev/null
MPC=.lake/build/bin/mpc
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

# check BOUND WANT: compiles and runs on both targets; prints the failures and returns 1 on any
check() {
  local bound="$1" want="$2" fail=0 t secs rc
  for t in x64-linux arm64-linux; do
    if ! /usr/bin/time -f %U -o "$tmp/time-$t" "$MPC" --no-opt --target "$t" .lake/test-scale.mpu \
        -o "$tmp/img-$t" > /dev/null; then
      echo "scale-check: $t: refused"; fail=1; continue; fi
    secs="$(tail -n 1 "$tmp/time-$t")"
    echo "scale-check: $t: ${secs}s of CPU time"
    if ! awk -v s="$secs" -v b="$bound" 'BEGIN { exit !(s <= b) }'; then
      echo "scale-check: $t: ${secs}s is over the bound of ${bound}s"; fail=1; fi
  done
  for run in "$QEMU $tmp/img-x64-linux" "$tmp/img-arm64-linux"; do
    [ -x "${run##* }" ] || continue
    rc=0; $run > /dev/null || rc=$?
    [ "$rc" = "$want" ] || { echo "scale-check: $run: exit $rc, expected $want"; fail=1; }
  done
  return "$fail"
}

want="$(cat .lake/test-scale.expect)"
if [ "$mode" = --selftest ]; then
  fail=0
  if check 0.01 "$want" > "$tmp/out1"; then echo "scale-check selftest: a bound of 0.01s passed"; fail=1; fi
  if check "${SCALE_BOUND:-6}" "$(( (want + 1) % 256 ))" > "$tmp/out2"; then
    echo "scale-check selftest: a wrong exit status passed"; fail=1; fi
  [ "$fail" = 0 ] && echo "scale-check selftest: OK (a tight bound and a wrong exit status are caught)"
  exit "$fail"
fi
check "${SCALE_BOUND:-6}" "$want" && echo "scale-check: OK (12,000 functions on both targets within ${SCALE_BOUND:-6}s each)"
