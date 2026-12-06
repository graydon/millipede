#!/usr/bin/env bash
# The end-to-end test. `millipede-e2e` builds each example program of
# Millipede/Tests/E2EPrograms.lean for x86-64 Linux: each Core module is compiled on its own by
# Driver.compileUnit against the declarations of the modules before it, and the units are linked
# by Millipede's linker with Link.linkUnits. One program, `multi`, has three modules. This script runs each executable and checks its exit status and
# its output against the ones the program's source behaviour gives, then links the same
# relocatable objects with `gcc -nostdlib` and checks that executable too. A program the build refuses fails the test
# with the build's message. The ledger written next to each executable must name the entry code.
# Seeding a wrong exit status in the source of `countdown`, such as
# comparing with 43, makes the run of both executables fail the check.
set -u
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
lake build millipede-e2e >/dev/null 2>&1 || { lake build millipede-e2e 2>&1 | grep -E 'error' | head; exit 1; }
failures=0
if ! .lake/build/bin/millipede-e2e "$work"; then
  failures=$((failures + 1))
fi
for expect in "$work"/*.expect; do
  [ -e "$expect" ] || continue
  name=$(basename "$expect" .expect)
  objects=$(ls "$work/$name".*.o | sort -t. -k2 -n)
  if gcc -nostdlib -static -o "$work/$name.gcc" $objects; then
    executables="$name $name.gcc"
  else
    echo "test-e2e: gcc could not link the objects of $name"
    failures=$((failures + 1))
    executables="$name"
  fi
  if ! grep -q '^entry code: X64.reactorInstrs, run by ' "$work/$name.ledger"; then
    echo "test-e2e: the ledger of $name does not name the entry code"
    failures=$((failures + 1))
  fi
  for executable in $executables; do
    timeout 10 "$work/$executable" >"$work/$executable.stdout"; got=$?
    if [ "$got" != "$(cat "$expect")" ]; then
      echo "test-e2e: $executable exited with $got, expected $(cat "$expect")"
      failures=$((failures + 1))
    fi
    if ! cmp -s "$work/$executable.stdout" "$work/$name.out"; then
      echo "test-e2e: the output of $executable differs from $name.out"
      failures=$((failures + 1))
    fi
  done
done
if [ "$failures" = 0 ]; then echo "test-e2e: green"; else echo "test-e2e: red"; exit 1; fi
