#!/usr/bin/env bash
# Test instruction selection by running the selected code on x86_64, aarch64, and riscv64.
#
# For each target, scripts/select/WriteObject.lean maps Millipede.Tests.SelectSamples onto the
# target's registers, selects and assembles each function, and writes an ELF relocatable file. The
# target's disassembler must decode every function with no errors or invalid instructions. A C
# harness checks every sample against C's value, checks that callee-saved registers survive and that
# the stack pointer is 16-byte aligned at calls into C, and exits 0 only when all checks pass. The
# suite then writes the module with a seeded bug (`sub` turned into `add` and the cycle-breaking
# scratch move dropped) and fails unless the harness catches it on every architecture.
set -euo pipefail
cd "$(dirname "$0")/.."

lake build Millipede.Target.X64.Emit Millipede.Target.A64.Toolchain \
  Millipede.Target.RV64.Toolchain Millipede.Object.Elf Millipede.Tests.SelectSamples >/dev/null
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
failures=0
summary=""

fail() { echo "FAIL: $*"; failures=$((failures + 1)); }

# Disassemble $2 for architecture $1 in scratch directory $3 and check for errors or invalid code.
check_disasm() {
  local arch=$1 obj=$2 dir=$3
  case "$arch" in
    x86_64)
      objdump -dr "$obj" >"$dir/select.dis" 2>"$dir/objdump.err"
      [ ! -s "$dir/objdump.err" ] || fail "$arch objdump: $(cat "$dir/objdump.err")"
      ! grep -q "(bad)" "$dir/select.dis" || fail "$arch objdump finds undecodable bytes"
      ;;
    aarch64)
      aarch64-linux-gnu-objdump -dr "$obj" >"$dir/select.dis" 2>"$dir/objdump.err"
      [ ! -s "$dir/objdump.err" ] || fail "$arch objdump: $(cat "$dir/objdump.err")"
      local funcs=0
      while read -r sym val size; do
        funcs=$((funcs + 1))
        aarch64-linux-gnu-objdump -dr --disassemble="$sym" "$obj" >"$dir/fn.dis" 2>"$dir/fn.err"
        [ ! -s "$dir/fn.err" ] || fail "$arch objdump ($sym): $(cat "$dir/fn.err")"
        grep -q "<$sym>:" "$dir/fn.dis" || fail "$arch objdump missing symbol $sym"
        if grep -qE '(\(bad\)|undefined|\.word\b|\.inst\b|\budf\b)' "$dir/fn.dis"; then
          fail "$arch objdump finds invalid instruction in $sym"
        fi
      done < <(readelf -Ws "$obj" | awk '$4 == "FUNC" { print $8, $2, $3 }')
      [ "$funcs" -ge 12 ] || fail "$arch expected at least 12 functions, got $funcs"
      ;;
    riscv64)
      llvm-objdump -dr --mattr=+m "$obj" >"$dir/select.dis" 2>"$dir/objdump.err"
      [ ! -s "$dir/objdump.err" ] || fail "$arch llvm-objdump: $(cat "$dir/objdump.err")"
      local funcs=0
      while read -r sym val size; do
        funcs=$((funcs + 1))
        local start=$((16#$val))
        local stop=$((start + size))
        llvm-objdump -dr --mattr=+m --start-address="$start" --stop-address="$stop" "$obj" \
          >"$dir/fn.dis" 2>"$dir/fn.err"
        [ ! -s "$dir/fn.err" ] || fail "$arch llvm-objdump ($sym): $(cat "$dir/fn.err")"
        grep -q "<$sym>:" "$dir/fn.dis" || fail "$arch llvm-objdump missing symbol $sym"
        if grep -qE '(<unknown>|\(bad\)|\.word\b|\.insn\b|\bunimp\b)' "$dir/fn.dis"; then
          fail "$arch llvm-objdump finds invalid instruction in $sym"
        fi
      done < <(readelf -Ws "$obj" | awk '$4 == "FUNC" { print $8, $2, $3 }')
      [ "$funcs" -ge 12 ] || fail "$arch expected at least 12 functions, got $funcs"
      ;;
  esac
}

# Link object $2 with the C harness for architecture $1 into executable $3 using directory $4.
link_harness() {
  local arch=$1 obj=$2 bin=$3 dir=$4
  case "$arch" in
    x86_64)
      gcc -O0 -fno-omit-frame-pointer -Wall -Werror -o "$bin" scripts/select/harness.c "$obj"
      ;;
    aarch64)
      aarch64-linux-gnu-gcc -O0 -fno-omit-frame-pointer -Wall -Werror -ffreestanding -fno-builtin \
        -fno-stack-protector -nostdlib -static -o "$bin" scripts/select/harness-fixed.c "$obj"
      ;;
    riscv64)
      clang --target=riscv64-linux-gnu -march=rv64im -mabi=lp64 -O0 -fno-omit-frame-pointer \
        -Wall -Werror -ffreestanding -fno-builtin -fno-stack-protector -mno-relax \
        -c scripts/select/harness-fixed.c -o "$dir/harness.o"
      riscv64-linux-gnu-ld -static -nostdlib -o "$bin" "$dir/harness.o" "$obj"
      ;;
  esac
}

# Run executable $2 for architecture $1 and write output to $3.
run_harness() {
  local arch=$1 bin=$2 out=$3
  case "$arch" in
    x86_64) timeout 30 "$bin" >"$out" 2>&1 ;;
    aarch64) timeout 30 qemu-aarch64 "$bin" >"$out" 2>&1 ;;
    riscv64) timeout 30 qemu-riscv64 "$bin" >"$out" 2>&1 ;;
  esac
}

# Run the full select test suite for architecture $1.
test_arch() {
  local arch=$1
  local dir="$work/$arch"
  mkdir -p "$dir"

  lake env lean --run scripts/select/WriteObject.lean "$dir/select.o" "$arch"
  check_disasm "$arch" "$dir/select.o" "$dir"
  link_harness "$arch" "$dir/select.o" "$dir/harness" "$dir"
  run_harness "$arch" "$dir/harness" "$dir/harness.out" || \
    fail "$arch harness: $(grep -c FAIL "$dir/harness.out" || true) checks failed
$(head -5 "$dir/harness.out")"

  lake env lean --run scripts/select/WriteObject.lean "$dir/seeded.o" "$arch" seed
  link_harness "$arch" "$dir/seeded.o" "$dir/seeded" "$dir"
  local caught=0
  run_harness "$arch" "$dir/seeded" "$dir/seeded.out" || \
    caught=$(grep -c FAIL "$dir/seeded.out" || true)
  [ "$caught" -gt 0 ] || fail "$arch: the seeded bug was not caught"

  summary="${summary}${summary:+; }$arch: seeded bug caught by $caught checks"
}

test_arch x86_64

if command -v aarch64-linux-gnu-gcc >/dev/null &&
    command -v aarch64-linux-gnu-objdump >/dev/null &&
    command -v qemu-aarch64 >/dev/null; then
  test_arch aarch64
else
  fail "aarch64-linux-gnu-gcc, aarch64-linux-gnu-objdump, or qemu-aarch64 is missing"
fi

if command -v clang >/dev/null &&
    command -v llvm-objdump >/dev/null &&
    command -v riscv64-linux-gnu-ld >/dev/null &&
    command -v qemu-riscv64 >/dev/null; then
  test_arch riscv64
else
  fail "clang, llvm-objdump, riscv64-linux-gnu-ld, or qemu-riscv64 is missing"
fi

if [ "$failures" -eq 0 ]; then
  echo "test-select: ok ($summary)"
else
  exit 1
fi
