#!/usr/bin/env bash
# Runs the images that Tests/ModSrcL.lean writes to .lake/test-modsrcl: the program of Tests.Sep.C with
# modules A, B and C compiled by Mod.buildL (with and without the Core passes), and the two-module programs
# whose roots call the reference exports `bump` and `addVia` of another module compiled by Mod.buildL.
# Each image must exit with the status that .lake/test-modsrcl/expected gives it. With --selftest every
# expected status is changed by one, and the check passes only if every run then fails it. Exit status 0
# means every check passed.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
selftest=0
[ "${1:-}" = "--selftest" ] && selftest=1

mp_build Tests.ModSrcL >/dev/null
dir=.lake/test-modsrcl
if [ ! -s "$dir/expected" ] || [ ! -s "$dir/sep" ] || [ ! -s "$dir/sepN" ] || [ ! -s "$dir/bump" ] || [ ! -s "$dir/via" ]; then
  mp_lean Tests/ModSrcL.lean >/dev/null
fi
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
fail=0
total=0
while read -r img expected; do
  [ "$selftest" = 1 ] && expected=$(( (expected + 1) % 256 ))
  cp "$dir/$img" "$tmp/$img"; chmod +x "$tmp/$img"
  rc=0; $RUN_X64 "$tmp/$img" || rc=$?
  total=$((total + 1))
  if [ "$rc" != "$expected" ]; then
    [ "$selftest" = 1 ] || echo "modsrcl-check: $img exited $rc, expected $expected"
    fail=$((fail + 1))
  fi
done < "$dir/expected"
if [ "$selftest" = 1 ]; then
  if [ "$fail" = "$total" ]; then echo "modsrcl-check selftest: ok"; exit 0; fi
  echo "modsrcl-check selftest: a wrong exit status passed"; exit 1
fi
[ "$fail" = 0 ] && echo "modsrcl-check: ok ($total images)"
exit "$fail"
