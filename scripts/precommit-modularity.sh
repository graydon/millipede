#!/usr/bin/env bash
# Refuse a change that adds a whole-program pattern. With no arguments it reads the lines the
# commit being made adds (the staged index, or the temporary index git uses for
# `git commit -- <paths>`); with two commits OLD NEW it reads the lines that NEW adds to OLD, so
# the reference-transaction hook can check every branch update, however it is made. Only added
# lines are read, so another agent's uncommitted work does not block an unrelated commit, and a
# change that removes a whole-program pattern always passes. Exit code 2 refuses the change.
set -u
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
. "$root/scripts/lib/modularity-patterns.sh"
scope=(-- '*.lean' '*.sh' '*.py' '*.toml' '*.md' '*.json'
  ':!scripts/test-modularity.sh' ':!scripts/lib/modularity-patterns.sh'
  ':!scripts/precommit-modularity.sh' ':!doc/agents/*')
if [ $# -eq 2 ]; then
  diff_output=$(git diff --unified=0 "$1" "$2" "${scope[@]}")
else
  diff_output=$(git diff --cached --unified=0 "${scope[@]}")
fi
added=$(printf '%s\n' "$diff_output" | grep -E '^\+[^+]' || true)
hits=""
for pattern in "${patterns[@]}"; do
  found=$(printf '%s\n' "$added" | grep -E -- "$pattern" || true)
  [ -n "$found" ] && hits="$hits\npattern '$pattern':\n$found"
done
# each Lean file the change adds or modifies, read whole at the new revision: an import of private
# bodies however it is spelled, and meta code in the lines it adds outside Millipede/Meta/
if [ $# -eq 2 ]; then
  changed=$(git diff --name-only --diff-filter=ACMRT "$1" "$2" -- '*.lean')
  every=$(git diff -z --name-only --diff-filter=ACMRT "$1" "$2" | tr '\0' '\n')
else
  changed=$(git diff --cached --name-only --diff-filter=ACMRT -- '*.lean')
  every=$(git diff --cached -z --name-only --diff-filter=ACMRT | tr '\0' '\n')
fi
# a path that the checks below would not read: git quotes a path with other than plain
# characters, and the shell splits one with whitespace, so such a file would be skipped
odd=$(printf '%s\n' "$every" | grep -vE '^([A-Za-z0-9_./+-]+)?$' || true)
[ -n "$odd" ] && hits="$hits\npaths with characters the checks cannot read (use plain names):\n$odd"
# a symbolic link the change adds, whose target the checks would not read
if [ $# -eq 2 ]; then
  links=$(git diff --raw --no-abbrev --diff-filter=ACMRT "$1" "$2" | awk '$2 == "120000" { print $NF }')
else
  links=$(git diff --cached --raw --no-abbrev --diff-filter=ACMRT | awk '$2 == "120000" { print $NF }')
fi
[ -n "$links" ] && hits="$hits\nsymbolic links (the checks cannot vouch for their targets):\n$links"
for file in $changed; do
  if [ $# -eq 2 ]; then content=$(git show "$2:$file"); else content=$(git show ":$file"); fi
  if ! printf '%s' "$content" | perl -0777 -ne 'exit 1 if /(^|\n)[ \t]*(public[ \t\n]+)?(meta[ \t\n]+)?import(\s|\/-.*?-\/|--[^\n]*\n)+all\b/s' \
     || ! printf '%s' "$content" | perl -0777 -ne 's{(--[^\n]*)|(/-.*?-/)}{ }gs; exit 1 if /\bimport\s+all\b/s'; then
    hits="$hits\nan import of private bodies (import all) in $file"
  fi
  if [ $# -eq 2 ]; then
    file_added=$(git diff --unified=0 "$1" "$2" -- "$file" | grep -E '^\+[^+]' | sed 's/^+//' || true)
  else
    file_added=$(git diff --cached --unified=0 -- "$file" | grep -E '^\+[^+]' | sed 's/^+//' || true)
  fi
  if ! printf '%s\n' "$file" | grep -qE "$import_exempt"; then
    for pattern in "${import_patterns[@]}"; do
      found=$(printf '%s\n' "$file_added" | grep -E -- "$pattern" || true)
      [ -n "$found" ] && hits="$hits\nmodules loaded at run time ('$pattern') in $file:\n$found"
    done
  fi
  printf '%s\n' "$file" | grep -qE "$meta_exempt" && continue
  for pattern in "${meta_patterns[@]}"; do
    found=$(printf '%s\n' "$file_added" | grep -E -- "$pattern" || true)
    [ -n "$found" ] && hits="$hits\nmeta code outside Millipede/Meta/ ('$pattern') in $file:\n$found"
  done
done
if [ -n "$hits" ]; then
  printf 'BLOCKED: this change adds a whole-program operation. Millipede compiles strictly one module at a time; a caller sees a callee only through its declaration.%b\n' "$hits" >&2
  exit 2
fi
exit 0
