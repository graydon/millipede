#!/usr/bin/env bash
# Runs the program of Tests.Sep.C whose three modules Mod.buildI compiled, each from its own functions
# and its imports' interfaces only, and linked by Mod.link. Tests/ModSrcI.lean writes that image and
# the image of the current module path (Mod.build on the sources of #mp_mod_srcs) to .lake/test-modsrci,
# with the image Mod.buildI gives with every Core pass off,
# with the exit status Lean computes for the program (Sep.C.expected). Each image must exit with it.
# With --selftest the expected status is changed by one, and the check passes only if all three runs then
# fail it. Exit status 0 means every check passed.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
selftest=0
[ "${1:-}" = "--selftest" ] && selftest=1

mp_build Tests.ModSrcI >/dev/null
dir=.lake/test-modsrci
if [ ! -s "$dir/bodyfree" ] || [ ! -s "$dir/current" ] || [ ! -s "$dir/expected" ] || [ ! -s "$dir/unopt" ]; then
  mp_lean Tests/ModSrcI.lean >/dev/null
fi
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
expected=$(cat "$dir/expected")
[ "$selftest" = 1 ] && expected=$(( (expected + 1) % 256 ))
fail=0
for img in bodyfree unopt current; do
  cp "$dir/$img" "$tmp/$img"; chmod +x "$tmp/$img"
  rc=0; $RUN_X64 "$tmp/$img" || rc=$?
  if [ "$rc" != "$expected" ]; then
    [ "$selftest" = 1 ] || echo "modsrci-check: $img exited $rc, expected $expected"
    fail=$((fail + 1))
  fi
done
if [ "$selftest" = 1 ]; then
  if [ "$fail" = 3 ]; then echo "modsrci-check selftest: ok"; exit 0; fi
  echo "modsrci-check selftest: a wrong exit status passed"; exit 1
fi
[ "$fail" = 0 ] && echo "modsrci-check: ok (the three images exit $expected)"
exit "$fail"
