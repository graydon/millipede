#!/usr/bin/env bash
# Checks that the backend compiles a program of many functions in time linear in their number.
# Tests/Scale.lean writes the unit file `.lake/test-scale.mpu` of a program of 12,000 distinct
# functions, a binary tree of calls, and the exit status its image must give. `mpc` compiles the
# unit on both targets, each compile within `SCALE_BOUND` seconds of CPU time (11 by default, while
# a backend whose passes look functions up in lists takes several times the bound), and the images
# run, each natively on a host of its architecture and under qemu elsewhere, and exit with that
# status. `mpc --build` compiles the program's build unit `.lake/test-scale-units` within the same
# bound, and that image exits with the same status.
# `--selftest` requires the check to fail with a bound of 0.01 seconds and with a wrong exit status.
# The default bound is measured on the x86_64 host: a compile takes 2.1 to 2.9 s of CPU time on an
# idle machine and 5.4 to 7.3 s while the rest of scripts/check/run-tests.sh runs beside it, which
# inflates CPU time, and the bound is 1.5 times the largest of these.
# The check also times the unit reader alone: `mpc` on the unit without its last byte reads all of it
# and refuses it as truncated before any pass runs. The read takes about 0.25 s of CPU time, and it
# must stay within `READ_BOUND` seconds (1.5 by default), which a reader that is quadratic in the
# size of the file exceeds.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
mode="${1:-}"
mp_build mpc Tests.Scale >/dev/null
[ -s .lake/test-scale.mpu ] && [ -s .lake/test-scale.expect ] && [ -s .lake/test-scale-units/modules.txt ] ||
  mp_lean Tests/Scale.lean >/dev/null
MPC=.lake/build/bin/mpc
# A compile that runs longer than WALL seconds of wall-clock time is killed and counts as refused,
# so a backend that no longer terminates in reasonable time fails the check instead of hanging it.
WALL="${SCALE_WALL:-300}"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

# check BOUND WANT: compiles and runs on both targets; prints the failures and returns 1 on any
check() {
  local bound="$1" want="$2" fail=0 t secs rc
  for t in $MP_TARGETS; do
    if ! /usr/bin/time -f %U -o "$tmp/time-$t" timeout "$WALL" "$MPC" --no-opt --target "$t" .lake/test-scale.mpu \
        -o "$tmp/img-$t" > /dev/null; then
      echo "scale-check: $t: refused"; fail=1; continue; fi
    secs="$(tail -n 1 "$tmp/time-$t")"
    echo "scale-check: $t: ${secs}s of CPU time"
    if ! awk -v s="$secs" -v b="$bound" 'BEGIN { exit !(s <= b) }'; then
      echo "scale-check: $t: ${secs}s is over the bound of ${bound}s"; fail=1; fi
  done
  for run in "$RUN_X64 $tmp/img-x64-linux" "$RUN_A64 $tmp/img-arm64-linux"; do
    [ -x "${run##* }" ] || continue
    rc=0; $run > /dev/null || rc=$?
    [ "$rc" = "$want" ] || { echo "scale-check: $run: exit $rc, expected $want"; fail=1; }
  done
  return "$fail"
}

# one_check BOUND WANT: compiles the program's build unit, one module linked alone (`mpc --build`,
# x64 only), within BOUND seconds of CPU time and runs the image. The module path takes about as
# long as the whole-program compile, so it has the same bound.
one_check() {
  local bound="$1" want="$2" secs rc=0
  if ! /usr/bin/time -f %U -o "$tmp/time-one" timeout "$WALL" "$MPC" --build \
      .lake/test-scale-units -o "$tmp/img-one" > /dev/null; then echo "scale-check: one module: refused"; return 1; fi
  secs="$(tail -n 1 "$tmp/time-one")"
  echo "scale-check: one module: ${secs}s of CPU time"
  awk -v s="$secs" -v b="$bound" 'BEGIN { exit !(s <= b) }' ||
    { echo "scale-check: one module: ${secs}s is over the bound of ${bound}s"; return 1; }
  [ -x "$tmp/img-one" ] || return 0
  $RUN_X64 "$tmp/img-one" > /dev/null || rc=$?
  [ "$rc" = "$want" ] || { echo "scale-check: one module: exit $rc, expected $want"; return 1; }
}

# read_check BOUND: the reader refuses the truncated unit within BOUND seconds of CPU time
read_check() {
  local bound="$1" secs
  head -c "$(( $(stat -c %s .lake/test-scale.mpu) - 1 ))" .lake/test-scale.mpu > "$tmp/trunc.mpu"
  /usr/bin/time -f %U -o "$tmp/time-read" timeout "$WALL" "$MPC" --no-opt "$tmp/trunc.mpu" -o "$tmp/img-read" \
    > /dev/null 2> "$tmp/err-read" || true
  grep -q truncated "$tmp/err-read" || { echo "scale-check: reader: not refused as truncated"; return 1; }
  secs="$(tail -n 1 "$tmp/time-read")"
  echo "scale-check: reader: ${secs}s of CPU time"
  awk -v s="$secs" -v b="$bound" 'BEGIN { exit !(s <= b) }' ||
    { echo "scale-check: reader: ${secs}s is over the bound of ${bound}s"; return 1; }
}

want="$(cat .lake/test-scale.expect)"
if [ "$mode" = --selftest ]; then
  fail=0
  if read_check 0.01 > "$tmp/out0"; then echo "scale-check selftest: a read bound of 0.01s passed"; fail=1; fi
  if check 0.01 "$want" > "$tmp/out1"; then echo "scale-check selftest: a bound of 0.01s passed"; fail=1; fi
  if one_check 0.01 "$want" > "$tmp/out3"; then echo "scale-check selftest: a one-module bound of 0.01s passed"; fail=1; fi
  if one_check "${SCALE_BOUND:-11}" "$(( (want + 1) % 256 ))" > "$tmp/out4"; then
    echo "scale-check selftest: a wrong one-module exit status passed"; fail=1; fi
  if check "${SCALE_BOUND:-11}" "$(( (want + 1) % 256 ))" > "$tmp/out2"; then
    echo "scale-check selftest: a wrong exit status passed"; fail=1; fi
  [ "$fail" = 0 ] && echo "scale-check selftest: OK (a tight bound and a wrong exit status are caught)"
  exit "$fail"
fi
read_check "${READ_BOUND:-1.5}" && check "${SCALE_BOUND:-11}" "$want" && one_check "${SCALE_BOUND:-11}" "$want" && echo "scale-check: OK (12,000 functions on both targets and as one module within ${SCALE_BOUND:-11}s each)"
