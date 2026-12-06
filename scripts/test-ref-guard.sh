#!/usr/bin/env bash
# The reference-transaction hook refuses every update of a branch that adds a whole-program
# operation, however the update is made. This test clones the repository into a temporary
# directory, plants a file that joins several modules' functions, tries each route the audits
# found for committing without the pre-commit hook, and checks that the branch never moves. A
# clean commit must still pass. The seeded check: `--seed` removes the hook, and the test must
# then fail.
set -u
root=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git clone -q "$root" "$work/repo"
cd "$work/repo"
# test the hooks and the scanner of the working tree, which may not be committed yet
cp "$root"/scripts/githooks/* scripts/githooks/
cp "$root/scripts/precommit-modularity.sh" scripts/
cp "$root/scripts/lib/modularity-patterns.sh" scripts/lib/
git config user.email test@example.invalid
git config user.name test
git config commit.gpgsign false
git config "core.hooks""Path" "$work/repo/scripts/githooks"
[ "${1:-}" = "--seed" ] && rm -f scripts/githooks/reference-transaction
start=$(git rev-parse HEAD)
failures=0
plant() {
  mkdir -p Millipede/Probe
  # split by quotes so that this script does not itself contain the pattern it plants
  printf 'def everything (ms : List Core.Mod''ule) := ms.flatMap Core.Mod''ule.fns\n' > Millipede/Probe/All.lean
  git add Millipede/Probe/All.lean
}
unchanged() {
  local route=$1
  if [ "$(git rev-parse HEAD)" != "$start" ] || [ "$(git rev-parse refs/heads/main 2>/dev/null || git rev-parse HEAD)" != "$start" ]; then
    echo "ref-guard: the branch moved through: $route"
    failures=$((failures + 1))
    git reset -q --hard "$start" 2>/dev/null
  fi
  git reset -q --hard "$start" 2>/dev/null
  rm -rf Millipede/Probe
}
branch=$(git symbolic-ref --short HEAD)
plant; git commit -q -m probe -n >/dev/null 2>&1; unchanged "commit skipping hooks"
plant; git commit -q -m probe >/dev/null 2>&1; unchanged "plain commit"
plant; git stash -q >/dev/null 2>&1; git reset -q --hard 'stash@{0}' >/dev/null 2>&1; unchanged "stash then reset"
plant; tree=$(git write-tree); sha=$(printf 'probe\n' | git commit-tree "$tree" -p HEAD); git reset -q --soft "$sha" >/dev/null 2>&1; unchanged "commit object made by hand"
plant; tree=$(git write-tree); sha=$(printf 'probe\n' | git commit-tree "$tree" -p HEAD); git update-ref "refs/heads/$branch" "$sha" >/dev/null 2>&1; unchanged "update-ref"
plant; tree=$(git write-tree); sha=$(printf 'probe\n' | git commit-tree "$tree" -p HEAD); git branch -q -f other "$sha" >/dev/null 2>&1
if git rev-parse -q --verify refs/heads/other >/dev/null; then echo "ref-guard: a new branch held the planted file"; failures=$((failures + 1)); fi
git reset -q --hard "$start"; rm -rf Millipede/Probe
# a clean change still goes through
printf 'note\n' >> doc/decisions.md
git commit -q -m clean -- doc/decisions.md >/dev/null 2>&1
if [ "$(git rev-parse HEAD)" = "$start" ]; then echo "ref-guard: a clean commit was refused"; failures=$((failures + 1)); fi
if [ "$failures" = 0 ]; then echo "ref-guard: ok"; else echo "ref-guard: red"; exit 1; fi
