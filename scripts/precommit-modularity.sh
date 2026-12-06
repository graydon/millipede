#!/usr/bin/env bash
# Refuse a commit whose staged changes add a whole-program pattern. It reads the lines the commit
# adds, so another agent's uncommitted work does not block an unrelated commit, and a commit that
# removes a whole-program pattern always passes. Called by the PreToolUse hook on `git commit`;
# exit code 2 blocks the commit and shows the reason.
set -u
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
. "$root/scripts/lib/modularity-patterns.sh"
added=$(git diff --cached --unified=0 -- 'Millipede/*.lean' 'scripts/*.lean' 'scripts/*.sh' \
  'scripts/*.py' ':!scripts/test-modularity.sh' ':!scripts/lib/modularity-patterns.sh' \
  ':!scripts/precommit-modularity.sh' | grep -E '^\+[^+]' || true)
hits=""
for pattern in "${patterns[@]}"; do
  found=$(printf '%s\n' "$added" | grep -E -- "$pattern" || true)
  [ -n "$found" ] && hits="$hits\npattern '$pattern':\n$found"
done
if [ -n "$hits" ]; then
  printf 'BLOCKED: this commit adds a whole-program operation. Millipede compiles strictly one module at a time; a caller sees a callee only through its declaration.%b\n' "$hits" >&2
  exit 2
fi
exit 0
