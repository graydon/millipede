#!/usr/bin/env bash
# The reference-transaction hook refuses every update of a branch that adds a whole-program
# operation, however the update is made. This test clones the repository into a temporary
# directory, plants a file that joins several modules' functions, tries each route the audits
# found for moving a branch, and checks that the branch never moves. A clean commit must still
# pass. The hooks and the scanner are copied to a directory outside the clone, as the real
# repository keeps them outside its git directory, so no route can restore or replace them.
# The seeded check: `--seed` removes the reference-transaction hook. Then every route that does
# not go through pre-commit must move the branch; the seeded run exits 1 (red) exactly when all
# of them did, which shows that each check depends on the hook, and exits 0 with an error when
# any of them did not, which would mean the check is broken.
set -u
root=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git clone -q "$root" "$work/repo"
mkdir -p "$work/guard/scripts/lib"
cp -r "$root/scripts/githooks" "$work/guard/scripts/"
cp "$root/scripts/precommit-modularity.sh" "$work/guard/scripts/"
cp "$root/scripts/lib/modularity-patterns.sh" "$root/scripts/lib/lakefile-roots.pl" "$root/scripts/lib/lean-code.pl" "$work/guard/scripts/lib/"
seed=${1:-}
[ "$seed" = "--seed" ] && rm -f "$work/guard/scripts/githooks/reference-transaction"
cd "$work/repo"
git config user.email test@example.invalid
git config user.name test
git config commit.gpgsign false
git config "core.hooks""Path" "$work/guard/scripts/githooks"
branch=$(git symbolic-ref --short HEAD)
start=$(git rev-parse HEAD)
failures=0
moved=0
tried=0
plant() {
  mkdir -p Millipede/Probe
  # split by quotes so that this script does not itself contain the pattern it plants
  printf 'def everything (ms : List Core.Mod''ule) := ms.flatMap Core.Mod''ule.fns\n' > Millipede/Probe/All.lean
  git add Millipede/Probe/All.lean
}
made() { tree=$(git write-tree); printf 'probe\n' | git commit-tree "$tree" -p "$start"; }
check() {
  local route=$1
  tried=$((tried + 1))
  if [ "$(git rev-parse "refs/heads/$branch")" != "$start" ] || git rev-parse -q --verify refs/heads/other >/dev/null; then
    moved=$((moved + 1))
    [ "$seed" = "--seed" ] || { echo "ref-guard: the branch moved through: $route"; failures=$((failures + 1)); }
  elif [ "$seed" = "--seed" ]; then
    echo "ref-guard: without the hook, the branch still did not move through: $route"
  fi
  git update-ref "refs/heads/$branch" "$start" 2>/dev/null
  git branch -q -D other 2>/dev/null
  git reset -q --hard "$start" 2>/dev/null
  rm -rf Millipede/Probe
}
# a plain commit is also refused by pre-commit, so it says nothing about this hook when seeded
if [ "$seed" != "--seed" ]; then
  plant; git commit -q -m probe >/dev/null 2>&1; check "plain commit"
fi
plant; git commit -q -m probe -n >/dev/null 2>&1; check "commit skipping hooks"
plant; git stash -q >/dev/null 2>&1; git reset -q --hard 'stash@{0}' >/dev/null 2>&1; check "stash then reset"
plant; sha=$(made); git reset -q --soft "$sha" >/dev/null 2>&1; check "commit object made by hand"
plant; sha=$(made); git update-ref "refs/heads/$branch" "$sha" >/dev/null 2>&1; check "update-ref"
plant; sha=$(made); git branch -q -f other "$sha" >/dev/null 2>&1; check "new branch"
plant; sha=$(git stash create); git branch -q -f other "$sha" >/dev/null 2>&1; check "stash create then branch"
plant; sha=$(made); git -C .git branch -q -f other "$sha" >/dev/null 2>&1; check "git -C into the git directory"
plant; sha=$(made); mkdir -p "$work/tree"; git --work-tree="$work/tree" branch -q -f other "$sha" >/dev/null 2>&1; check "another work tree"
plant; git stash -q >/dev/null 2>&1; git checkout -q --detach 'stash@{0}' >/dev/null 2>&1; git switch -q -c other >/dev/null 2>&1; git checkout -q "$branch" >/dev/null 2>&1; check "new branch at a detached head"
if [ "$seed" = "--seed" ]; then
  if [ "$moved" = "$tried" ]; then
    echo "ref-guard: red (seeded: without the hook, all $tried routes moved the branch)"
    exit 1
  fi
  echo "ref-guard: BROKEN CHECK: without the hook only $moved of $tried routes moved the branch"
  exit 0
fi
# a clean change still goes through
printf 'note\n' >> doc/decisions.md
git commit -q -m clean -- doc/decisions.md >/dev/null 2>&1
if [ "$(git rev-parse HEAD)" = "$start" ]; then echo "ref-guard: a clean commit was refused"; failures=$((failures + 1)); fi
if [ "$failures" = 0 ]; then echo "ref-guard: ok ($tried routes refused, a clean commit passed)"; else echo "ref-guard: red"; exit 1; fi
