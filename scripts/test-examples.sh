#!/usr/bin/env bash
# The test of the example programs. `millipede-examples` compiles the module
# Millipede/Examples/Basic.lean and the arenas of Millipede/Lib with Millipede's driver to ELF
# objects, and writes for each example function and each arena the results its normal form
# gives on the lines of its corpus scripts/examples/NAME.in. This script links the objects with
# the C harness scripts/examples/harness.c, which calls each function through the C calling
# convention, runs every corpus through the executable and compares its output with those
# results.
#
# The reactors `upper` and `http` of Millipede/Examples are linked with the C functions of
# scripts/examples/sys.c and run on each input of scripts/examples/upper and
# scripts/examples/http, and their output and exit status are compared with those of the source
# reactor's run under an oracle that answers its reads with the same input.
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

# Link each reactor P built into DIR with the C functions of scripts/examples/sys.c, run it on
# each input of scripts/examples/P and print P/NAME for each input NAME on which its output or
# exit status differs from the source reactor's.
run_reactors() {
  local dir=$1
  gcc -O1 -ffreestanding -fno-stack-protector -c -o "$dir/sys.o" "$corpus/sys.c" \
    || { echo "sys"; return; }
  for program in upper http; do
    gcc -nostdlib -static -o "$dir/$program.run" "$dir/$program.0.o" "$dir/$program.1.o" \
      "$dir/sys.o" || { echo "$program-link"; continue; }
    for input in "$corpus/$program"/*.txt; do
      name=$(basename "$input" .txt)
      timeout 10 "$dir/$program.run" < "$input" > "$dir/$program/$name.got"
      echo $? > "$dir/$program/$name.gotstatus"
      if ! cmp -s "$dir/$program/$name.out" "$dir/$program/$name.got" \
          || ! cmp -s "$dir/$program/$name.status" "$dir/$program/$name.gotstatus"; then
        echo "$program/$name"
      fi
    done
  done
}

failed=$(run_examples "$work/clean"; run_reactors "$work/clean")
status=0
for name in $failed; do
  echo "test-examples: $name differs from its normal form"
  diff "$work/clean/$name.expect" "$work/clean/$name.got" | head -5
  status=1
done
seeded=$(run_examples "$work/seeded" --seed; run_reactors "$work/seeded")
if ! echo "$seeded" | grep -qx kindOf || ! echo "$seeded" | grep -qx upper/mixed; then
  echo "test-examples: a seeded bug was not caught (failures: $(echo $seeded))"
  status=1
fi
if [ "$status" = 0 ]; then echo "test-examples: green"; else echo "test-examples: red"; exit 1; fi
