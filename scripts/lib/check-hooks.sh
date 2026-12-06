#!/usr/bin/env bash
# Check that the repository's git hooks are in force: core.hooksPath names scripts/githooks, and
# the pre-commit, pre-merge-commit and reference-transaction hooks there are present and
# executable. The hourly audit runs it; exit code 1 means a hook is missing or switched off.
set -u
root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root"
status=0
path=$(git config --get core.hooksPath || true)
case "$path" in
  scripts/githooks|"$root/scripts/githooks") ;;
  *) echo "check-hooks: core.hooksPath is '$path', not scripts/githooks"; status=1 ;;
esac
for hook in pre-commit pre-merge-commit reference-transaction; do
  [ -x "scripts/githooks/$hook" ] || { echo "check-hooks: scripts/githooks/$hook is missing or not executable"; status=1; }
done
[ "$status" = 0 ] && echo "check-hooks: ok"
exit $status
