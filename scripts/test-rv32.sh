#!/usr/bin/env bash
# The test of the RISC-V 32 target.
#
# `millipede-e2e` builds every program of Millipede/Tests/E2EPrograms.lean for x86-64 Linux and
# every 32-bit program for RISC-V 32 Linux. The script runs the x86-64 executables on the host and
# the RISC-V 32 ones under qemu-riscv32, and checks that each run's exit status and output match
# the source's expectation and agree across targets.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
qemu=/usr/bin/qemu-riscv32
failures=0
fail() { echo "test-rv32: $*"; failures=$((failures + 1)); }

taskset -c 6-11 lake build millipede-e2e Millipede.Tests.RV32 >"$work/build.log" 2>&1 \
  || { grep -E 'error' "$work/build.log" | head; exit 1; }

[ -x "$qemu" ] || { echo "test-rv32: $qemu is missing"; exit 1; }
.lake/build/bin/millipede-e2e "$work/x64" x86_64-linux >/dev/null || fail "the x86-64 build failed"
.lake/build/bin/millipede-e2e "$work/rv32" riscv32-linux >/dev/null || fail "the RISC-V 32 build failed"

for expect in "$work"/rv32/*.expect; do
  name=$(basename "$expect" .expect)
  if ! grep -q '^entry code: RV32.reactorInstrs' "$work/rv32/$name.ledger"; then
    fail "the ledger of $name does not name the RISC-V 32 entry code"
  fi
  timeout 10 "$work/x64/$name" >"$work/x64/$name.stdout" && x64_status=0 || x64_status=$?
  timeout 10 "$qemu" "$work/rv32/$name" >"$work/rv32/$name.stdout" && status=0 || status=$?
  [ "$status" = "$(cat "$expect")" ] \
    || fail "$name exited with $status on RISC-V 32, expected $(cat "$expect")"
  [ "$status" = "$x64_status" ] \
    || fail "$name exited with $status on RISC-V 32 and $x64_status on x86-64"
  cmp -s "$work/rv32/$name.stdout" "$work/rv32/$name.out" \
    || fail "the output of $name on RISC-V 32 differs from $name.out"
  cmp -s "$work/rv32/$name.stdout" "$work/x64/$name.stdout" \
    || fail "the outputs of $name on RISC-V 32 and x86-64 differ"
done

if [ "$failures" = 0 ]; then
  echo "test-rv32: green"
  exit 0
fi
echo "test-rv32: red"
exit 1
