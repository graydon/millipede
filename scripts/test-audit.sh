#!/usr/bin/env bash
# Show that each check of the audit catches a seeded fault. Each case writes a small tree in a
# temporary directory and runs one check of scripts/audit.sh on it: the scan of forbidden tactics
# must report the faults in code and ignore the same words in comments and strings and the
# encoding lemmas' `bv_decide`, and the comparison of claims must report a claim missing from
# doc/claims and a listed claim the library does not define.
set -u
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
failures=0
check() { # name expected-status actual-status
  if [ "$2" != "$3" ]; then echo "test-audit: $1: expected exit $2, got $3"; failures=$((failures + 1)); fi
}

mkdir -p "$work/clean/Millipede/A" "$work/clean/Millipede/Target/X64"
cat >"$work/clean/Millipede/A/B.lean" <<'LEAN'
/- sorry /- axiom nested -/ native_decide -/
-- admit
def message := "sorry, axiom"
theorem ok : True := trivial
LEAN
echo 'theorem enc : True := by bv_decide' >"$work/clean/Millipede/Target/X64/EncodeLemmas.lean"
python3 -I scripts/lib/forbidden.py "$work/clean" >/dev/null; check "clean tree" 0 $?

for fault in 'theorem t : True := by sorry' 'theorem t : 1 = 1 := by native_decide' \
    'private axiom t : False' 'theorem t : True := by admit' 'theorem t : True := by bv_decide'; do
  rm -rf "$work/dirty"; cp -r "$work/clean" "$work/dirty"
  echo "$fault" >>"$work/dirty/Millipede/A/B.lean"
  python3 -I scripts/lib/forbidden.py "$work/dirty" >/dev/null; check "seeded '$fault'" 1 $?
done
mkdir -p "$work/clean/Millipede/A/scratch"
echo 'theorem t : True := by sorry' >"$work/clean/Millipede/A/scratch/Try.lean"
python3 -I scripts/lib/forbidden.py "$work/clean" >/dev/null; check "scratch directory" 0 $?

# An agent's live work tree in `.claude/worktrees` is skipped; a work tree anywhere else, one
# whose `.git` file is gone, and a directory holding a made-up `.git` file are all scanned.
repo="$work/repo"
cp -r "$work/clean" "$repo"
rm -rf "$repo/Millipede/A/scratch"
gitq() { git -C "$repo" -c user.name=audit -c user.email=audit@example.invalid \
  -c commit.gpgsign=false "$@" >/dev/null 2>&1; }
gitq init -q && gitq add -A && gitq commit -q -m base
sorry_in() { mkdir -p "$1/Millipede"; echo 'theorem t : True := by sorry' >"$1/Millipede/W.lean"; }
gitq worktree add -q "$repo/.claude/worktrees/agent" -b agent
sorry_in "$repo/.claude/worktrees/agent"
python3 -I scripts/lib/forbidden.py "$repo" >/dev/null; check "agent work tree" 0 $?
gitq worktree add -q "$repo/Millipede/Nested" -b nested
sorry_in "$repo/Millipede/Nested"
python3 -I scripts/lib/forbidden.py "$repo" >/dev/null; check "work tree in the sources" 1 $?
gitq worktree remove --force "$repo/Millipede/Nested"
rm -f "$repo/.claude/worktrees/agent/.git"
python3 -I scripts/lib/forbidden.py "$repo" >/dev/null; check "work tree without .git" 1 $?
rm -rf "$repo/.claude/worktrees/agent"; gitq worktree prune
mkdir -p "$repo/.claude/worktrees/fake"
echo "gitdir: $repo/.git/worktrees/fake" >"$repo/.claude/worktrees/fake/.git"
sorry_in "$repo/.claude/worktrees/fake"
python3 -I scripts/lib/forbidden.py "$repo" >/dev/null; check "made-up .git file" 1 $?

mkdir -p "$work/claims"
printf 'Millipede.A.Statement\nMillipede.B.C.Statement\n' >"$work/defined"
printf -- '- `Millipede.A.Statement`: a.\n- `B.C.Statement`: c.\n' >"$work/claims/a.md"
bash scripts/lib/claims.sh "$work/defined" "$work/claims" >/dev/null; check "claims agree" 0 $?
echo 'Millipede.D.Statement' >>"$work/defined"
bash scripts/lib/claims.sh "$work/defined" "$work/claims" >/dev/null; check "claim not listed" 1 $?
printf 'Millipede.A.Statement\n' >"$work/defined"
bash scripts/lib/claims.sh "$work/defined" "$work/claims" >/dev/null; check "stale claim" 1 $?

if [ "$failures" = 0 ]; then echo "test-audit: green"; else exit 1; fi
