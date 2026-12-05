#!/usr/bin/env bash
# Runs the program of Tests.Sep.C from the sources that #mp_emit_mod declares for the Lean modules
# Tests.Sep.A, B and C, each compiled by Mod.build from its own functions and its imports'
# interfaces and linked by Mod.link. Tests/EmitModSep.lean writes the image to
# .lake/test-emitmod/sep, and the image must exit with the status Lean computes for the program
# (Sep.C.expected), which Tests/ModSrcL.lean writes to .lake/test-modsrcl/expected-sep.
# With --selftest the expected status is changed by one, and the check passes only if the run then
# fails it. Exit status 0 means the check passed.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
selftest=0
[ "${1:-}" = "--selftest" ] && selftest=1

mp_build Tests.EmitModSep Tests.ModSrcL >/dev/null
[ -s .lake/test-emitmod/sep ] || mp_lean Tests/EmitModSep.lean >/dev/null
[ -s .lake/test-modsrcl/expected ] || mp_lean Tests/ModSrcL.lean >/dev/null
expected=$(awk '$1 == "sep" { print $2 }' .lake/test-modsrcl/expected)
[ "$selftest" = 1 ] && expected=$(( (expected + 1) % 256 ))
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp .lake/test-emitmod/sep "$tmp/sep"; chmod +x "$tmp/sep"
rc=0; $RUN_X64 "$tmp/sep" || rc=$?
if [ "$selftest" = 1 ]; then
  if [ "$rc" != "$expected" ]; then echo "modsrci-check selftest: ok"; exit 0; fi
  echo "modsrci-check selftest: a wrong exit status passed"; exit 1
fi
if [ "$rc" != "$expected" ]; then echo "modsrci-check: sep exited $rc, expected $expected"; exit 1; fi
echo "modsrci-check: ok (the emitted image exits $expected)"
