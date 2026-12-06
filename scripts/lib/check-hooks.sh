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
# the hooks and the scanner run from the working tree, so an uncommitted change to them takes
# effect at once: they must be as committed
guards="scripts/githooks scripts/lib scripts/precommit-modularity.sh scripts/test-modularity.sh scripts/test-ref-guard.sh scripts/test-commit-guard.sh scripts/test-multimodule.sh scripts/test-meta-audit.sh scripts/test-scan-seeds.sh .claude/settings.json"
if ! git diff --quiet HEAD -- $guards; then
  echo "check-hooks: the guard files differ from the last commit:"
  git diff --stat HEAD -- $guards
  status=1
fi
untracked=$(git ls-files --others --exclude-standard -- $guards)
if [ -n "$untracked" ]; then
  echo "check-hooks: untracked files among the guards: $untracked"
  status=1
fi
# the guard files must also match the hashes pinned outside the repository, because comparing
# with HEAD alone accepts a weakening once it is committed, or an old checkout's older hooks
pin=/home/dev/.millipede-guard.pin
if [ -f "$pin" ]; then
  if ! sha256sum --quiet -c "$pin"; then
    echo "check-hooks: the guard files differ from the hashes pinned in $pin"
    status=1
  fi
else
  echo "check-hooks: no pin at $pin"
  status=1
fi
[ "$status" = 0 ] && echo "check-hooks: ok"
exit $status
