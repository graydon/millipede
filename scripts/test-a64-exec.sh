#!/usr/bin/env bash
# Differential test of the AArch64 machine model against qemu-aarch64.
#
# Generates straight-line and forward-branch cases from a seed, runs each on the model
# `Millipede.A64.step` and, in a small C harness, under `qemu-aarch64`, and compares all
# general-purpose registers, sp, NZCV flags, and a scratch region of memory after each case,
# skipping what the model leaves undefined. With --seed-bug it first compiles a copy of the model
# whose `Flags.ofCompare` flips the carry flag when the operands are equal, and expects the test
# to fail, which shows the comparison catches a wrong flag.
#
# Usage: scripts/test-a64-exec.sh [--seed-bug] [SEED] [COUNT]
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"

seed_bug=0
if [[ "${1:-}" == "--seed-bug" ]]; then seed_bug=1; shift; fi
seed="${1:-1}"
count="${2:-300}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

lake build Millipede.Target.A64.Sem Millipede.Target.A64.Asm >/dev/null
leanpath="$(lake env printenv LEAN_PATH)"
lean="$(lake env which lean)"

if [[ $seed_bug -eq 1 ]]; then
  # A copy of the built modules with the mutated model in place of the real one.
  mkdir -p "$work/olean" "$work/src/Millipede/Target/A64"
  cp -r .lake/build/lib/lean/Millipede "$work/olean/"
  rm -f "$work/olean/Millipede/Target/A64/Sem."*
  sed 's/(rhs.toNat ≤ lhs.toNat)/(rhs.toNat < lhs.toNat)/' Millipede/Target/A64/Sem.lean \
    > "$work/src/Millipede/Target/A64/Sem.lean"
  grep -q 'rhs.toNat < lhs.toNat' "$work/src/Millipede/Target/A64/Sem.lean"
  leanpath="$work/olean:${leanpath#*:}"
  LEAN_PATH="$leanpath" "$lean" --root="$work/src" "$work/src/Millipede/Target/A64/Sem.lean" \
    -o "$work/olean/Millipede/Target/A64/Sem.olean"
fi

LEAN_PATH="$leanpath" "$lean" --run scripts/a64/ExecGen.lean gen "$seed" "$count" "$work"
aarch64-linux-gnu-gcc -O1 -static -o "$work/harness" scripts/a64/exec_harness.c "$work/cases.s"
qemu="$(command -v qemu-aarch64 || echo /usr/bin/qemu-aarch64)"
"$qemu" "$work/harness" > "$work/qemu.txt"

status=0
LEAN_PATH="$leanpath" "$lean" --run scripts/a64/ExecGen.lean compare "$work/model.txt" "$work/qemu.txt" qemu || status=1

if [[ $seed_bug -eq 1 ]]; then
  if [[ $status -eq 0 ]]; then echo "seeded bug NOT caught"; exit 1; fi
  echo "seeded bug caught"
  exit 0
fi
exit $status
