#!/usr/bin/env bash
# The reference-transaction hook refuses an update of a branch that adds a whole-program
# operation, even when the commit skips the other hooks. This test clones the repository into a
# temporary directory, with the hooks and the scanner copied outside the clone as the real
# repository keeps them outside its git directory, plants a file that joins several modules'
# functions, and checks that neither a plain commit nor a commit that skips the hooks moves the
# branch, and that a clean commit does.
# The seeded check: `--seed` removes the reference-transaction hook, so the commit that skips the
# hooks moves the branch and the test must fail.
set -u
root=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git clone -q "$root" "$work/repo"
mkdir -p "$work/guard/scripts/lib"
cp -r "$root/scripts/githooks" "$work/guard/scripts/"
cp "$root/scripts/precommit-modularity.sh" "$work/guard/scripts/"
cp "$root/scripts/lib/modularity-patterns.sh" "$root/scripts/lib/lean-code.pl" "$work/guard/scripts/lib/"
[ "${1:-}" = "--seed" ] && rm -f "$work/guard/scripts/githooks/reference-transaction"
cd "$work/repo"
# a local main, so that the hook compares a branch with main and reads only the commit's change
git show-ref -q --verify refs/heads/main || git branch -q main origin/main 2>/dev/null || git branch -q main HEAD
git config user.email test@example.invalid
git config user.name test
git config commit.gpgsign false
git config "core.hooks""Path" "$work/guard/scripts/githooks"
start=$(git rev-parse HEAD)
failures=0
try() {
  mkdir -p Millipede/Probe
  # split by quotes so that this script does not itself contain the pattern it plants
  printf 'def everything (ms : List Core.Mod''ule) := ms.flatMap Core.Mod''ule.fns\n' >Millipede/Probe/All.lean
  git add Millipede/Probe/All.lean
  git commit -q -m probe "$@" >/dev/null 2>&1
  if [ "$(git rev-parse HEAD)" != "$start" ]; then
    echo "ref-guard: the branch moved through: git commit $*"
    failures=$((failures + 1))
  fi
  git reset -q --hard "$start" >/dev/null 2>&1
  rm -rf Millipede/Probe
}
try
try -n
printf 'note\n' >>doc/decisions.md
git commit -q -m clean -- doc/decisions.md >/dev/null 2>&1
[ "$(git rev-parse HEAD)" = "$start" ] && { echo "ref-guard: a clean commit was refused"; failures=$((failures + 1)); }
if [ "$failures" = 0 ]; then echo "ref-guard: ok"; else echo "ref-guard: red"; exit 1; fi
