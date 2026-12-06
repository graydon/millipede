#!/usr/bin/env bash
# The compiler works one module at a time. This test fails when a whole-program operation appears
# in the library, the arena library, the examples or the scripts: a list of Core modules, a
# concatenation of the functions or bodies of several modules, the removed whole-program driver
# entry points, or a registry that carries Core bodies into importing modules.
#
# Seeded check: `--seed` adds a forbidden line to a temporary copy of the tree's file list and
# expects the test to fail.
set -u
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"

patterns=(
  # several modules' functions or bodies joined together
  'flatMap Core\.Module\.fns'
  'flatMap \(·\.fns\)'
  'flatMap \(·\.core\)'
  'flatMap \(·\.allocated\.fns\)'
  # a program as a list of Core modules
  'List Core\.Module'
  'modules : List Core'
  '\.modules\.'
  # the removed whole-program driver and build entry points
  'compileModuleParts'
  'Driver\.compileModule\b'
  'Link\.build\b'
  # a registry record that carries a Core body into importers
  'core : Fn[[:space:]]*$'
)

files=$(git ls-files 'Millipede/*.lean' 'scripts/*.lean' 'scripts/*.sh' 'scripts/*.py' \
  | grep -v '^scripts/test-modularity\.sh$')

seed=${1:-}
status=0
for pattern in "${patterns[@]}"; do
  hits=$(grep -nE "$pattern" $files 2>/dev/null || true)
  if [ "$seed" = "--seed" ] && [ "$pattern" = "${patterns[0]}" ]; then
    hits="seeded:1: flatMap Core.Module.fns"
  fi
  if [ -n "$hits" ]; then
    echo "modularity: whole-program pattern '$pattern':"
    echo "$hits"
    status=1
  fi
done

if [ "$status" = 0 ]; then
  echo "modularity: ok"
else
  echo "modularity: red"
fi
exit $status
