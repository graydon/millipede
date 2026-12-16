#!/usr/bin/env bash
# Differential test of the RISC-V 64 machine model against qemu-riscv64.
#
# Generates straight-line RV64IM cases from a seed, runs each on `Millipede.RV64` in Lean and the
# exact encoded machine bytes in `scripts/rv64/exec_harness.c` under `qemu-riscv64`, and compares
# all 31 general-purpose registers (x1..x31) and the 4 KiB scratch memory region after each case,
# skipping any register the model leaves undefined. With --seed-bug it first compiles a copy of
# `Millipede/Target/RV64/Sem.lean` whose `sra` performs a logical shift right, and expects the test
# to fail.
#
# Usage: scripts/test-rv64-exec.sh [--seed-bug] [SEED] [COUNT]
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
seed_bug=0
if [[ "${1:-}" == "--seed-bug" ]]; then seed_bug=1; shift; fi
seed="${1:-1}"
count="${2:-300}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

clang_bin="$(command -v clang || true)"
ld_rv="$(command -v riscv64-linux-gnu-ld || true)"
qemu="$(command -v qemu-riscv64 || echo "$HOME/tools/bin/qemu-riscv64")"
for bin in "$clang_bin" "$ld_rv"; do
  if [[ -z "$bin" ]]; then
    echo "test-rv64-exec: missing required RISC-V toolchain binary (clang or riscv64-linux-gnu-ld)" >&2
    exit 1
  fi
done
if [[ ! -x "$qemu" ]]; then
  echo "test-rv64-exec: qemu-riscv64 is missing ($qemu)" >&2
  exit 1
fi

lake build Millipede.Target.RV64.Sem Millipede.Target.RV64.Asm >/dev/null
leanpath="$(lake env printenv LEAN_PATH)"
lean="$(lake env which lean)"

if [[ $seed_bug -eq 1 ]]; then
  mkdir -p "$work/olean" "$work/src/Millipede/Target/RV64"
  cp -r .lake/build/lib/lean/Millipede "$work/olean/"
  rm -f "$work/olean/Millipede/Target/RV64/Sem."*
  sed 's/| \.sra => lhs\.sshiftRight (rhs\.toNat % 64)/| .sra => lhs >>> (rhs.toNat % 64)/' \
    Millipede/Target/RV64/Sem.lean > "$work/src/Millipede/Target/RV64/Sem.lean"
  grep -Fq '| .sra => lhs >>> (rhs.toNat % 64)' "$work/src/Millipede/Target/RV64/Sem.lean"
  leanpath="$work/olean:${leanpath#*:}"
  LEAN_PATH="$leanpath" "$lean" --root="$work/src" "$work/src/Millipede/Target/RV64/Sem.lean" \
    -o "$work/olean/Millipede/Target/RV64/Sem.olean"
fi

LEAN_PATH="$leanpath" "$lean" --run scripts/rv64/ExecGen.lean gen "$seed" "$count" "$work"
"$clang_bin" --target=riscv64-linux-gnu -march=rv64im -mabi=lp64 -O1 -ffreestanding -nostdlib \
  -c scripts/rv64/exec_harness.c -o "$work/harness.o"
"$clang_bin" --target=riscv64-linux-gnu -march=rv64im -mabi=lp64 \
  -c "$work/cases.s" -o "$work/cases.o"
"$ld_rv" -static -o "$work/harness" "$work/harness.o" "$work/cases.o"
"$qemu" "$work/harness" > "$work/qemu.txt"

status=0
LEAN_PATH="$leanpath" "$lean" --run scripts/rv64/ExecGen.lean compare \
  "$work/model.txt" "$work/qemu.txt" || status=1

if [[ $seed_bug -eq 1 ]]; then
  if [[ $status -eq 0 ]]; then echo "seeded bug NOT caught"; exit 1; fi
  echo "seeded bug caught"
  exit 0
fi
exit $status
