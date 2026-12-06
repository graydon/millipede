#!/usr/bin/env bash
# Differential test of the x86-64 machine model against the processor and qemu.
#
# Generates straight-line cases from a seed, runs each on the model `Millipede.X64.run` and, in a
# small C harness, on the host processor and under qemu-x86_64, and compares the registers, the
# flags and a scratch region of memory after each case, skipping what the model leaves undefined.
# With --seed-bug it first compiles a copy of the model whose `sub` and `cmp` set the carry flag
# when the operands are equal too, and expects the test to fail; that shows the comparison
# catches a wrong flag.
#
# Usage: scripts/test-x64-exec.sh [--seed-bug] [SEED] [COUNT]
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
seed_bug=0
if [[ "${1:-}" == "--seed-bug" ]]; then seed_bug=1; shift; fi
seed="${1:-1}"
count="${2:-300}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

lake build Millipede.Target.X64.Sem Millipede.Target.X64.Asm >/dev/null
leanpath="$(lake env printenv LEAN_PATH)"
lean="$(lake env which lean)"

if [[ $seed_bug -eq 1 ]]; then
  # A copy of the built modules with the mutated model in place of the real one.
  mkdir -p "$work/olean" "$work/src/Millipede/Target/X64"
  cp -r .lake/build/lib/lean/Millipede "$work/olean/"
  rm -f "$work/olean/Millipede/Target/X64/Sem."*
  sed 's/(dst.toNat < src.toNat)/(dst.toNat ≤ src.toNat)/' Millipede/Target/X64/Sem.lean \
    > "$work/src/Millipede/Target/X64/Sem.lean"
  grep -q 'dst.toNat ≤ src.toNat' "$work/src/Millipede/Target/X64/Sem.lean"
  leanpath="$work/olean:${leanpath#*:}"
  LEAN_PATH="$leanpath" "$lean" --root="$work/src" "$work/src/Millipede/Target/X64/Sem.lean" \
    -o "$work/olean/Millipede/Target/X64/Sem.olean"
fi

python3 -I scripts/x64/exec_test.py gen "$seed" "$count" "$work"
LEAN_PATH="$leanpath" "$lean" --run "$work/Cases.lean" > "$work/model.txt"
python3 -I scripts/x64/exec_test.py asm "$work/model.txt" "$work/regs.txt" > "$work/cases.s"
gcc -O1 -static -no-pie -o "$work/harness" scripts/x64/harness.c "$work/cases.s"
"$work/harness" > "$work/host.txt"
qemu="$(command -v qemu-x86_64 || echo "$HOME/tools/bin/qemu-x86_64")"
"$qemu" "$work/harness" > "$work/qemu.txt"

status=0
python3 -I scripts/x64/exec_test.py compare "$work/model.txt" "$work/host.txt" host || status=1
python3 -I scripts/x64/exec_test.py compare "$work/model.txt" "$work/qemu.txt" qemu || status=1

if [[ $seed_bug -eq 1 ]]; then
  if [[ $status -eq 0 ]]; then echo "seeded bug NOT caught"; exit 1; fi
  echo "seeded bug caught"
  exit 0
fi
exit $status
