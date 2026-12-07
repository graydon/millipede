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

# The agents' work trees under `.claude` are skipped.
mkdir -p "$work/clean/.claude/worktrees/agent/Millipede"
echo 'theorem t : True := by sorry' >"$work/clean/.claude/worktrees/agent/Millipede/W.lean"
python3 -I scripts/lib/forbidden.py "$work/clean" >/dev/null; check "agent work tree" 0 $?

mkdir -p "$work/claims"
printf 'Millipede.A.Statement\nMillipede.B.C.Statement\n' >"$work/defined"
printf -- '- `Millipede.A.Statement`: a.\n- `B.C.Statement`: c.\n' >"$work/claims/a.md"
bash scripts/lib/claims.sh "$work/defined" "$work/claims" >/dev/null; check "claims agree" 0 $?
echo 'Millipede.D.Statement' >>"$work/defined"
bash scripts/lib/claims.sh "$work/defined" "$work/claims" >/dev/null; check "claim not listed" 1 $?
printf 'Millipede.A.Statement\n' >"$work/defined"
bash scripts/lib/claims.sh "$work/defined" "$work/claims" >/dev/null; check "stale claim" 1 $?

if [ "$failures" = 0 ]; then echo "test-audit: green"; else exit 1; fi
