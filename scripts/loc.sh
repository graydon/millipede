#!/usr/bin/env bash
# Print the number of non-blank lines of Lean in each directory of the library, the library's
# total, and the lines of tests, which the library's budget of 75,000 lines leaves out.
set -u
cd "$(dirname "$0")/.."
count() { find "$@" -name '*.lean' -print0 2>/dev/null | xargs -0 -r cat | grep -cv '^[[:space:]]*$'; }
total=0
for dir in Millipede/*/; do
  name=$(basename "$dir")
  [ "$name" = Tests ] && continue
  lines=$(count "$dir")
  total=$((total + lines))
  printf '%-10s %7d\n' "$name" "$lines"
done
roots=$(ls Millipede/*.lean Millipede.lean | grep -v Tests.lean | xargs cat | grep -cv '^[[:space:]]*$')
total=$((total + roots))
printf '%-10s %7d\n' "(roots)" "$roots"
printf '%-10s %7d\n' "library" "$total"
printf '%-10s %7d\n' "tests" "$(count Millipede/Tests Millipede/Tests.lean)"
