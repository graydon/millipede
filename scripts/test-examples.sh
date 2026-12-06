#!/usr/bin/env bash
# The test of the example programs. `millipede-examples` compiles the module
# Millipede/Examples/Basic.lean and the arenas of Millipede/Lib with Millipede's driver to ELF
# objects, and writes for each example function and each arena the results its normal form
# gives on the lines of its corpus scripts/examples/NAME.in. This script links the objects with
# the C harness scripts/examples/harness.c, which calls each function through the C calling
# convention, runs every corpus through the executable and compares its output with those
# results.
#
# The program Millipede/Examples/Upper.lean, a reactor, is linked with the C functions of
# scripts/examples/sys.c and run on each input of scripts/examples/upper, and its output and exit
# status are compared with those of the source reactor's run under an oracle that answers its
# reads with the same input.
#
# The test then shows that it catches seeded bugs: `millipede-examples --seed` compiles `kindOf`
# from a copy whose table holds 92 where it should hold 91, and `upper` with a copy of `upperOf`
# that leaves `z` in lower case, and the comparison must fail on the corpus of `kindOf` and on
# the input `mixed` of `upper`. The script fails if a seeded bug goes unnoticed.
set -u
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
corpus=scripts/examples
lake build millipede-examples >/dev/null 2>&1 \
  || { lake build millipede-examples 2>&1 | grep -E 'error' | head; exit 1; }

# Build the examples into DIR, with the seeded bugs when the second argument is --seed, and print
# the name of each function whose compiled results differ from its normal form's.
run_examples() {
  local dir=$1 seed=${2:-}
  mkdir -p "$dir"
  .lake/build/bin/millipede-examples "$dir" "$corpus" $seed || { echo "build"; return; }
  gcc -O1 -o "$dir/harness" "$corpus/harness.c" "$dir/basic.o" "$dir/bump.o" "$dir/pool.o" || { echo "link"; return; }
  for input in "$corpus"/*.in; do
    name=$(basename "$input" .in)
    if ! timeout 10 "$dir/harness" "$name" < "$input" > "$dir/$name.got" 2>&1 \
        || ! cmp -s "$dir/$name.expect" "$dir/$name.got"; then
      echo "$name"
    fi
  done
}

# Link the program `upper` built into DIR with the C functions of scripts/examples/sys.c, run it
# on each input of scripts/examples/upper and print the name of each input on which its output
# or exit status differs from the source semantics'.
run_upper() {
  local dir=$1
  gcc -O1 -ffreestanding -fno-stack-protector -c -o "$dir/sys.o" "$corpus/sys.c" \
    && gcc -nostdlib -static -o "$dir/upper.run" "$dir/upper.0.o" "$dir/upper.1.o" "$dir/sys.o" \
    || { echo "upper-link"; return; }
  for input in "$corpus"/upper/*.txt; do
    name=$(basename "$input" .txt)
    timeout 10 "$dir/upper.run" < "$input" > "$dir/upper/$name.got"
    echo $? > "$dir/upper/$name.gotstatus"
    if ! cmp -s "$dir/upper/$name.out" "$dir/upper/$name.got" \
        || ! cmp -s "$dir/upper/$name.status" "$dir/upper/$name.gotstatus"; then
      echo "upper/$name"
    fi
  done
}

failed=$(run_examples "$work/clean"; run_upper "$work/clean")
status=0
for name in $failed; do
  echo "test-examples: $name differs from its normal form"
  diff "$work/clean/$name.expect" "$work/clean/$name.got" | head -5
  status=1
done
seeded=$(run_examples "$work/seeded" --seed; run_upper "$work/seeded")
if ! echo "$seeded" | grep -qx kindOf || ! echo "$seeded" | grep -qx upper/mixed; then
  echo "test-examples: a seeded bug was not caught (failures: $(echo $seeded))"
  status=1
fi
if [ "$status" = 0 ]; then echo "test-examples: green"; else echo "test-examples: red"; exit 1; fi
