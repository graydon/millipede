#!/usr/bin/env bash
# The compiler works one module at a time. This test fails when a whole-program operation appears
# in the library, the arena library, the examples or the scripts: a list of Core modules, a
# concatenation of the functions or bodies of several modules, the removed whole-program driver
# entry points, or a registry that carries Core bodies into importing modules.
#
# Seeded check: `--seed` plants a temporary file that joins several modules' functions, and the
# test must then fail.
set -u
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"

. "$root/scripts/lib/modularity-patterns.sh"

files=$(git ls-files '*.lean' 'Millipede/*.lean' 'scripts/*.lean' 'scripts/*.sh' 'scripts/*.py' 'doc/*.md' \
  'lakefile.toml' ':!doc/agents/*' \
  | grep -v -e '^scripts/test-modularity\.sh$' -e '^scripts/lib/modularity-patterns\.sh$' -e '^scripts/precommit-modularity\.sh$')

seed=${1:-}
if [ "$seed" = "--seed" ]; then
  # Plant a file that joins several modules' functions and expect the scan to find it.
  planted=$(mktemp --suffix=.lean)
  printf 'def everything (ms : List Core.Module) := ms.flatMap Core.Module.fns\n' > "$planted"
  files="$files $planted"
  trap 'rm -f "$planted"' EXIT
fi
status=0
for pattern in "${patterns[@]}"; do
  hits=$(grep -nE "$pattern" $files 2>/dev/null || true)
  if [ -n "$hits" ]; then
    echo "modularity: whole-program pattern '$pattern':"
    echo "$hits"
    status=1
  fi
done

# an `import all` split across lines or by a comment, which a scan line by line misses
for file in $files; do
  case "$file" in *.lean) ;; *) continue ;; esac
  if perl -0777 -ne 'exit 1 if /(^|\n)[ \t]*(public[ \t\n]+)?(meta[ \t\n]+)?import(\s|\/-.*?-\/|--[^\n]*\n)+all\b/s' "$file"; then :; else
    echo "modularity: an import of private bodies (import all) in $file"
    status=1
  fi
done

# a second, independent search for the same: comments removed in one left-to-right pass, then
# `import` followed by `all` anywhere, which also finds an `import all` behind a comment on its line
for file in $files; do
  case "$file" in *.lean) ;; *) continue ;; esac
  if perl -0777 -ne 's{(--[^\n]*)|(/-.*?-/)}{ }gs; exit 1 if /\bimport\s+all\b/s' "$file"; then :; else
    echo "modularity: an import of private bodies (import all, behind a comment) in $file"
    status=1
  fi
done

# meta code outside the elaborator, which could write its registries or build terms the proof
# checks do not see
for file in $files; do
  case "$file" in *.lean) ;; *) continue ;; esac
  printf '%s\n' "$file" | grep -qE "$meta_exempt" && continue
  for pattern in "${meta_patterns[@]}"; do
    hits=$(grep -nE "$pattern" "$file" 2>/dev/null || true)
    if [ -n "$hits" ]; then
      echo "modularity: meta code outside Millipede/Meta/ ('$pattern') in $file:"
      echo "$hits"
      status=1
    fi
  done
done

# a tracked path that the scans above would not read: git quotes a path with other than plain
# characters, and the shell splits one with whitespace, so such a file would be skipped
odd=$(git ls-files -z | tr '\0' '\n' | grep -vE '^[A-Za-z0-9_./+-]+$' || true)
if [ -n "$odd" ]; then
  echo "modularity: tracked paths with characters the scans cannot read (use plain names):"
  printf '%s\n' "$odd"
  status=1
fi
# a tracked symbolic link, whose target the scans would read only where it happens to exist
links=$(git ls-files -s | awk '$1 == "120000" { print $4 }')
if [ -n "$links" ]; then
  echo "modularity: tracked symbolic links (the scans cannot vouch for their targets):"
  printf '%s\n' "$links"
  status=1
fi

# loading modules at run time outside the elaborator and the audit's reader of claims
for file in $files; do
  case "$file" in *.lean) ;; *) continue ;; esac
  printf '%s\n' "$file" | grep -qE "$import_exempt" && continue
  for pattern in "${import_patterns[@]}"; do
    hits=$(grep -nE "$pattern" "$file" 2>/dev/null || true)
    if [ -n "$hits" ]; then
      echo "modularity: modules loaded at run time ('$pattern') in $file:"
      echo "$hits"
      status=1
    fi
  done
done

if [ "$status" = 0 ]; then
  echo "modularity: ok"
else
  echo "modularity: red"
fi
exit $status
