#!/usr/bin/env bash
# Refuse a change that adds a whole-program pattern. With no arguments it reads the change the
# commit being made records (the staged index, or the temporary index git uses for
# `git commit -- <paths>`); with two commits OLD NEW it reads what NEW changes from OLD, so the
# reference-transaction hook can check every branch update, however it is made. The whole-program
# patterns are read in the lines the change adds, so another agent's uncommitted work does not
# block an unrelated commit and a change that removes a pattern always passes; each Lean file the
# change adds or modifies is read whole by scripts/lib/lean-code.pl, as it is after the change.
# Exit code 2 refuses the change.
set -u
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
. "$root/scripts/lib/modularity-patterns.sh"
# the change as git diff options: the index against HEAD, or NEW against OLD
if [ $# -eq 2 ]; then range=("$1" "$2"); else range=(--cached); fi
# every diff is read as text, without conversions or external programs that git attributes or
# configuration could attach to a path
plain=(--text --no-textconv --no-ext-diff)
scope=(-- '*.lean' '*.sh' '*.py' '*.toml' '*.md' '*.json'
  ':!scripts/test-modularity.sh' ':!scripts/lib/modularity-patterns.sh'
  ':!scripts/precommit-modularity.sh' ':!doc/agents/*.md')
added=$(git diff "${plain[@]}" --unified=0 "${range[@]}" "${scope[@]}" | grep -E '^\+[^+]' || true)
hits=""
for pattern in "${patterns[@]}"; do
  found=$(printf '%s\n' "$added" | grep -E -- "$pattern" || true)
  [ -n "$found" ] && hits="$hits\npattern '$pattern':\n$found"
done
lake_added=$(git diff "${plain[@]}" --unified=0 "${range[@]}" -- lakefile.toml | grep -E '^\+[^+]' || true)
for pattern in "${lakefile_patterns[@]}"; do
  found=$(printf '%s\n' "$lake_added" | grep -E -- "$pattern" || true)
  [ -n "$found" ] && hits="$hits\nthe lakefile builds or loads code from outside Millipede/ ('$pattern'):\n$found"
done
# each Lean file the change adds or modifies, as it is after the change, in a scratch directory
changed=$(git diff --name-only --diff-filter=ACMRT "${range[@]}" -- '*.lean')
if [ -n "$changed" ]; then
  tree=$(mktemp -d)
  trap 'rm -rf "$tree"' EXIT
  if [ $# -eq 2 ]; then
    git archive "$2" -- $changed | tar -x -C "$tree"
  else
    git checkout-index --prefix="$tree/" -- $changed
  fi
  if ! found=$(cd "$tree" && perl "$root/scripts/lib/lean-code.pl" $changed); then
    hits="$hits\nmeta code, a macro or syntax outside Millipede/Meta/, import all, or no module header:\n$found"
  fi
fi
if [ -n "$hits" ]; then
  printf 'BLOCKED: this change adds a whole-program operation. Millipede compiles strictly one module at a time; a caller sees a callee only through its declaration.%b\n' "$hits" >&2
  exit 2
fi
exit 0
