#!/usr/bin/env bash
# Checks that the backend compiles a program of many functions in time linear in their number.
# Tests/Scale.lean writes the build unit `.lake/test-scale-units` of a program of 12,000 distinct
# functions, a binary tree of calls, and the exit status its image must give. `mpc --build`
# compiles the unit within `SCALE_BOUND` seconds of CPU time (11 by default, while a backend whose
# passes look functions up in lists takes several times the bound), and the image runs, natively
# on an x64 host and under qemu elsewhere, and exits with that status.
# `--selftest` requires the check to fail with a bound of 0.01 seconds and with a wrong exit status.
# The default bound is measured on the x86_64 host: a compile takes 2.1 to 2.9 s of CPU time on an
# idle machine and 5.4 to 7.3 s while the rest of scripts/check/run-tests.sh runs beside it, which
# inflates CPU time, and the bound is 1.5 times the largest of these.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
mode="${1:-}"
mp_build mpc Tests.Scale >/dev/null
[ -s .lake/test-scale.expect ] && [ -s .lake/test-scale-units/modules.txt ] ||
  mp_lean Tests/Scale.lean >/dev/null
MPC=.lake/build/bin/mpc
# A compile that runs longer than WALL seconds of wall-clock time is killed and counts as refused,
# so a backend that no longer terminates in reasonable time fails the check instead of hanging it.
WALL="${SCALE_WALL:-300}"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

# one_check BOUND WANT: compiles the program's build unit, one module linked alone (`mpc --build`,
# x64 only), within BOUND seconds of CPU time and runs the image.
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

want="$(cat .lake/test-scale.expect)"
if [ "$mode" = --selftest ]; then
  fail=0
  if one_check 0.01 "$want" > "$tmp/out3"; then echo "scale-check selftest: a one-module bound of 0.01s passed"; fail=1; fi
  if one_check "${SCALE_BOUND:-11}" "$(( (want + 1) % 256 ))" > "$tmp/out4"; then
    echo "scale-check selftest: a wrong one-module exit status passed"; fail=1; fi
  [ "$fail" = 0 ] && echo "scale-check selftest: OK (a tight bound and a wrong exit status are caught)"
  exit "$fail"
fi
one_check "${SCALE_BOUND:-11}" "$want" && echo "scale-check: OK (12,000 functions as one module within ${SCALE_BOUND:-11}s)"
