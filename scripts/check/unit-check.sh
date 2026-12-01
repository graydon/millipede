#!/usr/bin/env bash
# Checks the split compiler: the frontend writes unit files and `mpc`, the backend, compiles them.
# For every program of `Examples.registry` and both targets, the image that `mpc` compiles from
# the program's unit file must be byte for byte the image that `compile` gives in process
# (scripts/check/unit-check.lean writes both). The program `unitProg` of Tests/UnitFile.lean, which is
# not in the registry, is compiled from its unit file on both targets, must give the images that
# `#mp_compile` wrote for it, and is run on both targets, each natively on a host of its
# architecture and under qemu elsewhere.
# `--selftest` requires `mpc` to refuse, with a message, a unit file that is empty, truncated, has
# a byte after the unit, or has another header or another version, and requires the unit of
# `exit42` with its immediate 42 replaced by 43 to compile to bytes other than exit42's, which
# exit with status 43.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
mode="${1:-}"
mp_build mpc Millipede Tests.UnitFile >/dev/null
if [ ! -s .lake/test-unitfile-prog.mpu ] || [ ! -x .lake/test-unitfile-prog-x64 ] ||
   [ ! -x .lake/test-unitfile-prog-a64 ]; then
  mp_lean Tests/UnitFile.lean >/dev/null
fi
MPC=.lake/build/bin/mpc
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
MP_UNIT_CHECK="$tmp" mp_lean scripts/check/unit-check.lean
fail=0
targets="$MP_TARGETS"

if [ "$mode" = --selftest ]; then
  u="$tmp/units/hello.mpu"
  refused() {  # the unit file $1, described by $2, must be refused with a message about unit files
    local rc=0
    "$MPC" "$1" -o "$tmp/img" > /dev/null 2> "$tmp/err" || rc=$?
    if [ "$rc" = 0 ]; then echo "unit-check selftest: $2 accepted"; fail=1
    elif ! grep -q "unit file: " "$tmp/err"; then
      echo "unit-check selftest: $2 refused without a message: $(cat "$tmp/err")"; fail=1; fi
  }
  head -c -1 "$u" > "$tmp/trunc.mpu";                  refused "$tmp/trunc.mpu" "a truncated unit"
  { cat "$u"; printf '\0'; } > "$tmp/trail.mpu";        refused "$tmp/trail.mpu" "a unit with a trailing byte"
  { printf 'X'; tail -c +2 "$u"; } > "$tmp/magic.mpu"; refused "$tmp/magic.mpu" "a unit with another header"
  { head -c 4 "$u"; printf '\177'; tail -c +6 "$u"; } > "$tmp/version.mpu"
  refused "$tmp/version.mpu" "a unit of version 127"
  : > "$tmp/empty.mpu";                                 refused "$tmp/empty.mpu" "an empty file"
  for t in $targets; do
    "$MPC" --target "$t" "$tmp/seeded/exit42.mpu" -o "$tmp/seeded-$t" > /dev/null ||
      { echo "unit-check selftest: the seeded unit is refused for $t"; fail=1; continue; }
    if cmp -s "$tmp/seeded-$t" "$tmp/refs/exit42.$t"; then
      echo "unit-check selftest: the seeded unit gives exit42's bytes for $t"; fail=1; fi
  done
  rc=0; $RUN_X64 "$tmp/seeded-x64-linux" || rc=$?
  [ "$rc" = 43 ] || { echo "unit-check selftest: the seeded x64 image exits $rc, expected 43"; fail=1; }
  if [ "$MP_IMGS" != x64 ]; then
    rc=0; $RUN_A64 "$tmp/seeded-arm64-linux" || rc=$?
    [ "$rc" = 43 ] || { echo "unit-check selftest: the seeded arm64 image exits $rc, expected 43"; fail=1; }
  fi
  [ "$fail" = 0 ] &&
    echo "unit-check selftest: OK (5 malformed unit files refused; a changed unit gives other bytes on $targets)"
  exit "$fail"
fi

n=0
for f in "$tmp"/units/*.mpu; do
  name="$(basename "$f" .mpu)"
  for t in $targets; do
    if ! "$MPC" --target "$t" "$f" -o "$tmp/img" > /dev/null; then
      echo "unit-check: $name $t: refused"; fail=1; continue; fi
    if ! cmp -s "$tmp/img" "$tmp/refs/$name.$t"; then
      echo "unit-check: $name $t: the image from the unit file differs from compile's"; fail=1; fi
    n=$((n + 1))
  done
done

# unitProg, defined only in Tests/UnitFile.lean
for t in $targets; do
  "$MPC" --target "$t" .lake/test-unitfile-prog.mpu -o "$tmp/prog-$t" > /dev/null ||
    { echo "unit-check: unitProg $t: refused"; fail=1; continue; }
  grep -q "^safety    : Millipede.Tests.UnitFile.unitProg.safe : p.Safe" "$tmp/prog-$t.ledger.txt" ||
    { echo "unit-check: unitProg $t: the ledger lacks the safety theorem"; fail=1; }
done
cmp -s "$tmp/prog-x64-linux" .lake/test-unitfile-prog-x64 ||
  { echo "unit-check: unitProg x64: the image differs from #mp_compile's"; fail=1; }
runs=("$RUN_X64 $tmp/prog-x64-linux")
if [ "$MP_IMGS" != x64 ]; then
  cmp -s "$tmp/prog-arm64-linux" .lake/test-unitfile-prog-a64 ||
    { echo "unit-check: unitProg arm64: the image differs from #mp_compile's"; fail=1; }
  runs+=("$RUN_A64 $tmp/prog-arm64-linux")
fi
want="$(printf 'unit\nunit\nunit')"
for run in "${runs[@]}"; do
  rc=0; got="$($run)" || rc=$?
  [ "$rc" = 17 ] || { echo "unit-check: $run: exit $rc, expected 17"; fail=1; }
  [ "$got" = "$want" ] || { echo "unit-check: $run: output '$got'"; fail=1; }
done

[ "$fail" = 0 ] &&
  echo "unit-check: OK ($n registry images from unit files equal to compile's; unitProg from its unit file on $targets)"
exit "$fail"
