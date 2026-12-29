#!/usr/bin/env bash
# The audit of the gate. It fails when
# - a Lean file outside a scratch directory uses `sorry`, `admit`, `native_decide` or declares an
#   `axiom`, or uses `bv_decide` outside the encoding lemmas of a target (scripts/lib/forbidden.py);
# - a Lean file in an enforced readability directory violates the readability checks
#   (scripts/lib/lean-readability.py --enforced);
# - a definition `…Statement : Prop` of the library is missing from doc/claims, or doc/claims
#   names a claim the library does not define (scripts/lib/Statements.lean);
# - a theorem the headline rests on depends on an axiom other than `propext`, `Quot.sound` and
#   `Classical.choice` (Millipede/Tests/Axioms.lean, which `#guard_msgs` the axioms).
# The library must be built first. The seeded faults that show each check works are in
# scripts/test-audit.sh.
set -u
cd "$(dirname "$0")/.."
root="${AUDIT_ROOT:-.}"
status=0

echo "audit: forbidden tactics and declarations"
if ! python3 -I scripts/lib/forbidden.py "$root"; then
  status=1
fi

echo "audit: Lean readability (enforced directories)"
if ! python3 -I scripts/lib/lean-readability.py --root "$root" --enforced; then
  status=1
fi

echo "audit: open claims"
# The claims of the library of arenas and of the examples are listed too, so their modules are
# built first.
if ! lake build Millipede Millipede.Lib Millipede.Examples >/dev/null 2>&1; then
  echo "audit: the library, the arenas or the examples do not build"
  status=1
fi
claims_out=$(mktemp)
if ! lake env lean --run scripts/lib/Statements.lean >"$claims_out" 2>&1; then
  cat "$claims_out"
  echo "audit: could not list the library's claims"
  status=1
else
  sed -n 's/.*STATEMENT \(.*\)$/\1/p' "$claims_out" >"$claims_out.names"
  bash scripts/lib/claims.sh "$claims_out.names" "$root/doc/claims" || status=1
  rm -f "$claims_out.names"
fi
rm -f "$claims_out"

echo "audit: axioms of the headline's theorems"
if ! axioms_out=$(lake build Millipede.Tests.Axioms 2>&1); then
  echo "$axioms_out" | grep -vE '^(trace|info|⚠|ℹ|✔)' | head -40
  status=1
fi

if [ "$status" = 0 ]; then echo "audit: green"; else echo "audit: red"; fi
exit "$status"
