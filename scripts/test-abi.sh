#!/usr/bin/env bash
# The calling-convention conformance test. scripts/abi/Gen.lean compiles each case of
# Millipede/Tests/AbiCases.lean with Driver.compileModule to an object, gcc links the objects with
# the C harness scripts/abi/harness.c, and the harness runs on the host and under qemu-x86_64. C
# calls each Millipede function and checks its results, the memory it writes, the hidden result
# pointer and the callee-saved registers. Each Millipede function that calls C has its arguments and
# stack alignment checked by the C callee, and its use of the results checked by the C caller. A
# case the compiler refuses fails the test with the compiler's message.
#
# The suite then seeds bugs into the compiled objects with scripts/abi/seed.py, runs each on the
# host, and fails unless the harness prints the expected FAIL line for each one: argument registers
# swapped in a callee and in a caller, rbx not restored, rsp misaligned at a call into C, and the
# wrong pointer returned for a hidden result.
set -u
cd "$(dirname "$0")/.."

if ! lake build Millipede.Tests.AbiCases Millipede.Compile.Driver Millipede.Object.Emit \
    >/dev/null 2>&1; then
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

if [ "$failures" -eq 0 ]; then
  echo "test-abi: ok ($(tail -1 "$work/out.host"), on the host and qemu; ${#cases[@]} cases;" \
    "$caught of ${#seeds[@]} seeded bugs caught)"
else
  echo "test-abi: red ($failures failures, $caught of ${#seeds[@]} seeded bugs caught)"
  exit 1
fi
