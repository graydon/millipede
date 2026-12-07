#!/usr/bin/env bash
# The compiler works one module at a time. This test fails when a whole-program operation appears
# in the library, the arena library, the examples, the scripts or the documents: a list of Core
# modules, a concatenation of the functions or bodies of several modules, the removed
# whole-program driver entry points, or a registry that carries Core bodies into importing modules
# (scripts/lib/modularity-patterns.sh). It also runs scripts/lib/lean-code.pl on every Lean file,
# which refuses `import all`, meta code, macros and syntax outside Millipede/Meta/ and a library
# file without the `module` header, and checks the lakefile.
#
# Seeded check: `--seed` plants a temporary file that joins several modules' functions, and the
# test must then fail. scripts/lib/scan-seeds.sh plants one case of each other refusal.
set -u
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
. "$root/scripts/lib/modularity-patterns.sh"

# Only the documents of doc/agents/ are left out, which describe the patterns in prose.
files=$(git ls-files '*.lean' 'scripts/*.sh' 'scripts/*.py' 'doc/*.md' 'lakefile.toml' ':!doc/agents/*.md' \
  | grep -v -e '^scripts/test-modularity\.sh$' -e '^scripts/lib/modularity-patterns\.sh$' -e '^scripts/precommit-modularity\.sh$')
lean_files=$(git ls-files '*.lean')
if [ "${1:-}" = "--seed" ]; then
  planted=$(mktemp --suffix=.lean)
  printf 'def everything (ms : List Core.Module) := ms.flatMap Core.Module.fns\n' >"$planted"
  files="$files $planted"
  trap 'rm -f "$planted"' EXIT
fi
status=0
for pattern in "${patterns[@]}"; do
  hits=$(grep -nE -- "$pattern" $files 2>/dev/null || true)
  if [ -n "$hits" ]; then
    echo "modularity: whole-program pattern '$pattern':"
    echo "$hits"
    status=1
  fi
done
if ! hits=$(perl scripts/lib/lean-code.pl $lean_files); then
  echo "modularity: meta code, a macro or syntax outside Millipede/Meta/, import all, or no module header:"
  echo "$hits"
  status=1
fi
for pattern in "${lakefile_patterns[@]}"; do
  hits=$(grep -nE -- "$pattern" lakefile.toml || true)
  if [ -n "$hits" ]; then
    echo "modularity: the lakefile builds or loads code from outside Millipede/ ('$pattern'):"
    echo "$hits"
    status=1
  fi
done
if [ "$status" = 0 ]; then echo "modularity: ok"; else echo "modularity: red"; fi
exit $status
