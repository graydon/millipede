#!/usr/bin/env bash
# Test instruction selection by running the selected code.
#
# The sample Lin module of Millipede.Tests.SelectSamples is selected, assembled and written as an
# ELF relocatable file, which objdump must disassemble without complaint. A C harness compiled
# by gcc calls every sample, checks each result against the value C computes, checks that the
# callee-saved registers survive and that the stack is 16-byte aligned at each call into C, and
# exits with status 0 only when all checks pass. The suite then writes the module again with a
# seeded bug, `sub` turned into `add` and the move that breaks a cycle of argument moves dropped,
# and fails unless the harness catches it.
set -euo pipefail
cd "$(dirname "$0")/.."

lake build Millipede.Target.X64.Emit Millipede.Object.Elf Millipede.Tests.SelectSamples >/dev/null
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
failures=0

fail() { echo "FAIL: $*"; failures=$((failures + 1)); }

lake env lean --run scripts/select/WriteObject.lean "$work/select.o"
objdump -dr "$work/select.o" >"$work/select.dis" 2>"$work/objdump.err"
[ ! -s "$work/objdump.err" ] || fail "objdump: $(cat "$work/objdump.err")"
! grep -q "(bad)" "$work/select.dis" || fail "objdump finds undecodable bytes"
gcc -O0 -fno-omit-frame-pointer -o "$work/harness" scripts/select/harness.c "$work/select.o"
"$work/harness" >"$work/harness.out" || fail "harness: $(grep -c FAIL "$work/harness.out") checks failed
$(head -5 "$work/harness.out")"

lake env lean --run scripts/select/WriteObject.lean "$work/seeded.o" seed
gcc -O0 -fno-omit-frame-pointer -o "$work/seeded" scripts/select/harness.c "$work/seeded.o"
caught=0
"$work/seeded" >"$work/seeded.out" 2>&1 || caught=$(grep -c FAIL "$work/seeded.out" || true)
[ "$caught" -gt 0 ] || fail "the seeded bug was not caught"

if [ "$failures" -eq 0 ]; then
  echo "test-select: ok (seeded bug caught by $caught checks)"
else
  exit 1
fi
