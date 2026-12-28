#!/usr/bin/env bash
# Shared differential test runner for the RISC-V 64 and RISC-V 32 machine models.
#
# Invoked by scripts/test-rv64-exec.sh (XLEN=64) and scripts/test-rv32-exec.sh (XLEN=32).
# Generates seeded RV{64,32}IM cases, runs each on `Millipede.RV{64,32}` in Lean and the exact
# encoded machine bytes in `scripts/rv64/exec_harness.c` under `qemu-riscv{64,32}`, and compares
# all 31 general-purpose registers (x1..x31) and the 4 KiB scratch memory region after each case,
# skipping any register the model leaves undefined. With --seed-bug it first compiles a copy of
# `Millipede/Target/RV/Sem.lean` whose `sra` performs a logical shift right, recompiles
# `Millipede/Target/RV{64,32}/Sem.lean` against it, and expects the test to fail.
#
# Usage: scripts/rv64/run_exec.sh <64|32> [--seed-bug] [SEED] [COUNT]
set -euo pipefail
root="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$root"

xlen="${1:?missing XLEN (64 or 32)}"
shift
case "$xlen" in
  64)
    rv_mod="RV64"
    clang_target="riscv64-linux-gnu"
    clang_arch="rv64im"
    clang_abi="lp64"
    ld_emul=()
    qemu_name="qemu-riscv64"
    label="qemu-rv64"
    ;;
  32)
    rv_mod="RV32"
    clang_target="riscv32-linux-gnu"
    clang_arch="rv32im"
    clang_abi="ilp32"
    ld_emul=(-m elf32lriscv)
    qemu_name="qemu-riscv32"
    label="qemu-rv32"
    ;;
  *)
    echo "run_exec.sh: unsupported XLEN '$xlen' (expected 64 or 32)" >&2
    exit 2
    ;;
esac

seed_bug=0
if [[ "${1:-}" == "--seed-bug" ]]; then seed_bug=1; shift; fi
seed="${1:-1}"
count="${2:-500}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

clang_bin="$(command -v clang || true)"
ld_rv="$(command -v riscv64-linux-gnu-ld || true)"
qemu="$(command -v "$qemu_name" || echo "$HOME/tools/bin/$qemu_name")"
for bin in "$clang_bin" "$ld_rv"; do
  if [[ -z "$bin" ]]; then
    echo "test-rv${xlen}-exec: missing required RISC-V toolchain binary (clang or riscv64-linux-gnu-ld)" >&2
    exit 1
  fi
done
if [[ ! -x "$qemu" ]]; then
  echo "test-rv${xlen}-exec: $qemu_name is missing ($qemu)" >&2
  exit 1
fi

lake build Millipede.Target.RV64.Sem Millipede.Target.RV64.Asm \
  Millipede.Target.RV32.Sem Millipede.Target.RV32.Asm >/dev/null
leanpath="$(lake env printenv LEAN_PATH)"
lean="$(lake env which lean)"

if [[ $seed_bug -eq 1 ]]; then
  mkdir -p "$work/olean" "$work/src/Millipede/Target/RV" "$work/src/Millipede/Target/$rv_mod"
  cp -r .lake/build/lib/lean/Millipede "$work/olean/"
  rm -f "$work/olean/Millipede/Target/RV/Sem."* "$work/olean/Millipede/Target/$rv_mod/Sem."*
  sed 's/| \.sra => lhs\.sshiftRight (rhs\.toNat % xlen)/| .sra => lhs >>> (rhs.toNat % xlen)/' \
    Millipede/Target/RV/Sem.lean > "$work/src/Millipede/Target/RV/Sem.lean"
  grep -Fq '| .sra => lhs >>> (rhs.toNat % xlen)' "$work/src/Millipede/Target/RV/Sem.lean"
  cp "Millipede/Target/$rv_mod/Sem.lean" "$work/src/Millipede/Target/$rv_mod/Sem.lean"
  leanpath="$work/olean:${leanpath#*:}"
  LEAN_PATH="$leanpath" "$lean" --root="$work/src" "$work/src/Millipede/Target/RV/Sem.lean" \
    -o "$work/olean/Millipede/Target/RV/Sem.olean"
  LEAN_PATH="$leanpath" "$lean" --root="$work/src" "$work/src/Millipede/Target/$rv_mod/Sem.lean" \
    -o "$work/olean/Millipede/Target/$rv_mod/Sem.olean"
fi

LEAN_PATH="$leanpath" "$lean" --run scripts/rv64/ExecGen.lean gen --xlen "$xlen" "$seed" "$count" "$work"
"$clang_bin" --target="$clang_target" -march="$clang_arch" -mabi="$clang_abi" \
  "-DRV_XLEN=$xlen" -O1 -ffreestanding -nostdlib \
  -c scripts/rv64/exec_harness.c -o "$work/harness.o"
"$clang_bin" --target="$clang_target" -march="$clang_arch" -mabi="$clang_abi" \
  -c "$work/cases.s" -o "$work/cases.o"
"$ld_rv" "${ld_emul[@]}" -static -o "$work/harness" "$work/harness.o" "$work/cases.o"
"$qemu" "$work/harness" > "$work/qemu.txt"

status=0
LEAN_PATH="$leanpath" "$lean" --run scripts/rv64/ExecGen.lean compare \
  "$work/model.txt" "$work/qemu.txt" "$label" || status=1

if [[ $seed_bug -eq 1 ]]; then
  if [[ $status -eq 0 ]]; then echo "seeded bug NOT caught"; exit 1; fi
  echo "seeded bug caught"
  exit 0
fi
exit $status
