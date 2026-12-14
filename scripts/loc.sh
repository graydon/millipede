#!/usr/bin/env bash
# Print the lines of Lean code (not blanks or comments, as tokei counts them) in each directory of
# the library, the library's total, the examples and the tests. The library's budget of 100,000
# lines of code counts proofs and leaves out the examples and the tests.
set -u
cd "$(dirname "$0")/.."
code() { tokei "$@" -t Lean -o json 2>/dev/null | jq '.Lean.code // 0'; }
for dir in Millipede/*/; do
  name=$(basename "$dir")
  [ "$name" = Tests ] || [ "$name" = Examples ] && continue
  printf '%-10s %7d\n' "$name" "$(code "$dir")"
done
printf '%-10s %7d\n' "library" "$(code Millipede Millipede.lean --exclude Tests --exclude Tests.lean \
  --exclude Examples --exclude Examples.lean)"
printf '%-10s %7d\n' "examples" "$(code Millipede/Examples Millipede/Examples.lean)"
printf '%-10s %7d\n' "tests" "$(code Millipede/Tests Millipede/Tests.lean)"
