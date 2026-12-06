#!/usr/bin/env bash
# The end-to-end test. `millipede-e2e` builds each example program of
# Millipede/Tests/E2EPrograms.lean for x86-64 Linux, from its Core modules to an executable
# linked by Millipede's linker. This script runs each executable and checks its exit status
# against the one the program's source behaviour gives, then links the same relocatable objects
# with `gcc -nostdlib` and checks that executable too. A program the build refuses fails the test
# with the build's message. Seeding a wrong exit status in the source of `countdown`, such as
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
  want=$(cat "$expect")
  timeout 10 "$work/$name"; got=$?
  if [ "$got" != "$want" ]; then
    echo "test-e2e: $name linked by Millipede exited with $got, expected $want"
    failures=$((failures + 1))
  fi
  objects=$(ls "$work/$name".*.o | sort -t. -k2 -n)
  if gcc -nostdlib -static -o "$work/$name.gcc" $objects; then
    timeout 10 "$work/$name.gcc"; got=$?
    if [ "$got" != "$want" ]; then
      echo "test-e2e: $name linked by gcc exited with $got, expected $want"
      failures=$((failures + 1))
    fi
  else
    echo "test-e2e: gcc could not link the objects of $name"
    failures=$((failures + 1))
  fi
done
if [ "$failures" = 0 ]; then echo "test-e2e: green"; else echo "test-e2e: red"; exit 1; fi
