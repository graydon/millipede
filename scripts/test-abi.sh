#!/usr/bin/env bash
# The calling-convention conformance test. scripts/abi/Gen.lean compiles each case of
# Millipede/Tests/AbiCases.lean with Driver.compileUnit to an object, gcc links the objects with
# the C harness scripts/abi/harness.c, and the harness runs on the host and under qemu-x86_64. C
# calls each Millipede function and checks its results, the memory it writes, the hidden result
# pointer and the callee-saved registers. Each Millipede function that calls C has its arguments and
# stack alignment checked by the C callee, and its use of the results checked by the C caller. A
# case the compiler refuses fails the test with the compiler's message.
#
# The suite then seeds bugs into the compiled objects with scripts/abi/seed.py, runs each on the
# host, and fails unless the harness prints the expected FAIL line for each one: argument registers
# swapped in a callee and in a caller, rbx not restored, rsp misaligned at a call into C, and the
# wrong pointer returned for a hidden result, a signed comparison read as unsigned, and an `Int32`
# zero-extended where it is sign-extended, from an argument and from a C result.
#
# The AArch64 and RISC-V 64 targets run both directions with scripts/abi/harness-fixed.c under
# qemu-aarch64 and qemu-riscv64. C calls the Millipede functions as on x86-64, and the C callees
# of the other direction check the eight words in the argument registers, the stack words after
# them, the stack alignment and the bytes of narrow and structure arguments, and a trampoline
# fills the caller-saved registers with garbage on return, so a caller that relies on more than
# the convention promises computes a wrong value. A C function that returns through a hidden
# result pointer checks that the pointer, which AAPCS64 passes in x8 and the RISC-V convention as
# the first word, points into the caller's frame, and neither convention gives it back. The
# harness also calls each Millipede function with canaries in the callee-saved registers. Bugs
# are seeded into the compiled objects of each target with scripts/abi/seed.py: the first two
# argument registers exchanged in a callee and in a caller, a callee-saved register not restored,
# the stack pointer off by 8 at a call into C, the hidden result pointer passed in another
# register, in a call through `extern c` and in a call of an imported function, a signed
# comparison read as unsigned, and 32-bit values zero-extended where they are sign-extended.
set -u
cd "$(dirname "$0")/.."

if ! lake build Millipede.Tests.AbiCases Millipede.Compile.Driver Millipede.Object.Emit \
    Millipede.Target.A64.Toolchain Millipede.Target.RV64.Toolchain >/dev/null 2>&1; then
  echo "test-abi: the build failed"
  lake build Millipede.Tests.AbiCases 2>&1 | grep -E 'error' | head
  exit 1
fi
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
failures=0
fail() { echo "test-abi: $*"; failures=$((failures + 1)); }

lake env lean --run scripts/abi/Gen.lean "$work/obj" ||
  { echo "test-abi: Gen.lean failed"; exit 1; }
while IFS=$'\t' read -r name message; do
  fail "the compiler refuses $name: $message"
done <"$work/obj/refused"
mapfile -t cases <"$work/obj/compiled"

# Link the harness with the objects in directory $2 into the executable $1.
link() {
  local objects=("${cases[@]/#/$2/}")
  gcc -O1 -Wall -Werror -o "$1" scripts/abi/harness.c "${objects[@]/%/.o}"
}

link "$work/harness" "$work/obj" || { echo "test-abi: gcc could not link the harness"; exit 1; }
for runner in "" qemu-x86_64; do
  where=${runner:-host}
  if ! timeout 20 $runner "$work/harness" >"$work/out.$where" 2>&1; then
    fail "on the $where: $(tail -1 "$work/out.$where")"
    grep '^FAIL' "$work/out.$where" | sed "s/^/  /"
  fi
done

# Each seed: the bug, the function it goes into, the case whose object holds the function, and
# the start of the line the harness must print.
seeds=(
  "swap-args mp_args2 mp_args2 FAIL mp_args2: result"
  "swap-args mp_x_call2 mp_x_call2 FAIL c_take2: argument"
  "clobber-rbx mp_x_call1 mp_x_call1 FAIL mp_x_call1: callee-saved rbx"
  "misalign mp_x_call1 mp_x_call1 FAIL c_take1: rsp % 16"
  "hidden-result mp_ret_triple mp_ret_triple FAIL mp_ret_triple: rax holds the hidden pointer"
  "unsigned-compare mp_i64_lt mp_i64_lt FAIL mp_i64_lt: result of -1 < 1"
  "missing-sext mp_i32_wide mp_i32_wide FAIL mp_i32_wide: result of -5"
  "missing-sext mp_x_ret_int mp_x_ret_int FAIL mp_x_ret_int: result"
)
caught=0
for seed in "${seeds[@]}"; do
  read -r bug function case expected <<<"$seed"
  rm -rf "$work/seeded" && cp -r "$work/obj" "$work/seeded"
  if ! python3 scripts/abi/seed.py "$bug" "$work/obj/$case.o" "$work/seeded/$case.o" "$function" \
      >/dev/null; then
    fail "seed $bug could not be applied to $function"
    continue
  fi
  link "$work/seeded/harness" "$work/seeded" || { fail "seed $bug: gcc could not link"; continue; }
  timeout 20 "$work/seeded/harness" >"$work/seeded.out" 2>&1
  if grep -qF "$expected" "$work/seeded.out"; then
    caught=$((caught + 1))
  else
    fail "seed $bug in $function was not caught; expected a line starting \"$expected\""
  fi
done

# The seeds of the fixed-width targets: the architectures it applies to, the bug, the function,
# and the start of the line the harness must print.
fixed_seeds=(
  "aarch64,riscv64 swap-args mp_args2 FAIL mp_args2: result"
  "aarch64,riscv64 swap-args mp_x_call2 FAIL c_take2: argument"
  "aarch64,riscv64 clobber-saved mp_x_call2 FAIL mp_x_call2: callee-saved"
  "aarch64,riscv64 misalign mp_x_call2 FAIL c_take2: sp % 16"
  "aarch64,riscv64 hidden-pointer mp_x_triple FAIL c_triple: hidden result pointer"
  "aarch64,riscv64 hidden-pointer mp_y_triple FAIL cimp_triple: hidden result pointer"
  "aarch64,riscv64 unsigned-compare mp_i64_lt FAIL mp_i64_lt: result of -1 < 1"
  "aarch64,riscv64 missing-sext mp_i32_wide FAIL mp_i32_wide: result of -5"
  "aarch64,riscv64 missing-sext mp_x_ret_int FAIL mp_x_ret_int: result"
  "riscv64 missing-sext mp_i32_ops FAIL mp_i32_ops: sign-extended"
  "riscv64 missing-sext mp_u32_wrap FAIL mp_u32_wrap: sign-extended"
  "riscv64 missing-sext mp_x_take_int FAIL c_take_int: argument"
  "riscv64 missing-sext mp_x_take_u32 FAIL c_take_u32: argument"
  "riscv64 missing-sext mp_x_take_u32_stack FAIL c_take_u32_stack: argument"
)
fixed_summary=""

# Run the direction in which Millipede calls C on one fixed-width target: $1 is the name of the
# target for Gen.lean, $2 the architecture of seed.py and $3 the qemu program.
run_fixed() {
  local target=$1 runner=$3
  local arch=$2 dir="$work/$2"
  mkdir -p "$dir"
  lake env lean --run scripts/abi/Gen.lean "$dir/obj" "$target" ||
    { fail "Gen.lean failed for $target"; return; }
  while IFS=$'\t' read -r name message; do
    fail "the compiler refuses $name for $target: $message"
  done <"$dir/obj/refused"
  mapfile -t fixed_cases <"$dir/obj/compiled"
  fixed_build "$dir/harness" "$dir/obj" "$arch" || { fail "could not build the $target harness"; return; }
  if ! timeout 60 "$runner" "$dir/harness" >"$dir/out" 2>&1; then
    fail "on $target: $(tail -1 "$dir/out")"
    grep '^FAIL' "$dir/out" | sed "s/^/  /"
  fi
  local caught_here=0 seeded_here=0
  for seed in "${fixed_seeds[@]}"; do
    read -r arches bug function expected <<<"$seed"
    [[ ",$arches," == *",$arch,"* ]] || continue
    seeded_here=$((seeded_here + 1))
    rm -rf "$dir/seeded" && cp -r "$dir/obj" "$dir/seeded"
    if ! python3 scripts/abi/seed.py "$bug" "$dir/obj/$function.o" "$dir/seeded/$function.o" \
        "$function" "$arch" >/dev/null; then
      fail "seed $bug could not be applied to $function on $target"
      continue
    fi
    fixed_build "$dir/seeded/harness" "$dir/seeded" "$arch" ||
      { fail "seed $bug: could not link on $target"; continue; }
    timeout 60 "$runner" "$dir/seeded/harness" >"$dir/seeded.out" 2>&1
    if grep -qF "$expected" "$dir/seeded.out"; then
      caught_here=$((caught_here + 1))
    else
      fail "seed $bug in $function on $target was not caught; expected a line starting \"$expected\""
    fi
  done
  fixed_summary="$fixed_summary; $target: $(tail -1 "$dir/out" | sed 's/^abi harness: //'),"
  fixed_summary="$fixed_summary ${#fixed_cases[@]} cases,"
  fixed_summary="$fixed_summary $caught_here of $seeded_here seeded bugs caught"
}

# The objects of directory $2 are linked with the harness of architecture $3 into the executable
# $1.
fixed_build() {
  local objects=("$2"/mp_*.o)
  case "$3" in
    aarch64)
      aarch64-linux-gnu-gcc -O1 -Wall -Werror -ffreestanding -fno-builtin -fno-stack-protector \
        -nostdlib -static -o "$1" scripts/abi/harness-fixed.c "${objects[@]}" ;;
    riscv64)
      clang --target=riscv64-linux-gnu -march=rv64im -mabi=lp64 -O1 -Wall -Werror -ffreestanding \
        -fno-builtin -fno-stack-protector -mno-relax -c scripts/abi/harness-fixed.c \
        -o "$2/harness.o" &&
      riscv64-linux-gnu-ld -static -nostdlib -o "$1" "$2/harness.o" "${objects[@]}" ;;
  esac
}

if command -v aarch64-linux-gnu-gcc >/dev/null && command -v qemu-aarch64 >/dev/null; then
  run_fixed aarch64-linux aarch64 qemu-aarch64
else
  fail "aarch64-linux-gnu-gcc or qemu-aarch64 is missing"
fi
if command -v clang >/dev/null && command -v riscv64-linux-gnu-ld >/dev/null &&
    command -v qemu-riscv64 >/dev/null; then
  run_fixed riscv64-linux riscv64 qemu-riscv64
else
  fail "clang, riscv64-linux-gnu-ld or qemu-riscv64 is missing"
fi

if [ "$failures" -eq 0 ]; then
  echo "test-abi: ok ($(tail -1 "$work/out.host"), on the host and qemu; ${#cases[@]} cases;" \
    "$caught of ${#seeds[@]} seeded bugs caught$fixed_summary)"
else
  echo "test-abi: red ($failures failures, $caught of ${#seeds[@]} seeded bugs caught$fixed_summary)"
  exit 1
fi
