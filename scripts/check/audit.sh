#!/usr/bin/env bash
# The semantic audit. It runs `#audit` over the whole library and the assumption-ledger skeleton,
# prints the axioms of the two headline theorems, and checks the open claims: every `.Statement`
# definition must be the type of some `theorem` in Millipede/ (which `#audit` guarantees has no
# sorry or axiom) or be an entry of the open-claims list in doc/open-claims.md, a line of the form
# "- `X.Statement` — file — what blocks it". A name mentioned elsewhere in that file does not
# count. The check reads only the modules that the gate builds, so the frozen library
# MillipedeOther neither proves a claim nor needs one listed. Exit status 0 means
# every check passed.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
export PATH="$HOME/tools/bin:$PATH"

lake build Millipede MillipedeLink Millipede.Meta.Audit >/dev/null

echo "-- #audit (all of Millipede and MillipedeLink) --"
out=$(mp_lean --stdin <<'LEAN' 2>&1
import Millipede
import MillipedeLink
import Millipede.Meta.Audit
#audit
#audit_ledger
LEAN
) && rc=0 || rc=$?
echo "$out"
if [ "$rc" -ne 0 ] || grep -q ': error' <<<"$out"; then
  echo "audit: #audit reported errors"; exit 1
fi

echo "-- headline theorems: soundness of modules compiled by interface on x64 Linux, and their axioms --"
# Each headline theorem exists, and depends only on propext, Classical.choice, Quot.sound and the
# axioms `bv_decide` adds for encode/decode lemmas (`…._native.bv_decide.ax_…`).
hl=$(mp_lean --stdin <<'LEAN' 2>&1
import Millipede
import MillipedeLink
#print axioms Millipede.Comp.X64.modulesI_sound
#print axioms Millipede.ModUnit.build_eq
LEAN
) && rc=0 || rc=$?
if [ "$rc" -ne 0 ] || grep -q 'error' <<<"$hl"; then echo "$hl"; echo "audit: headline check failed"; exit 1; fi
bad=$(tr ',[]' '\n\n\n' <<<"$hl" | sed -E 's/.*depends on axioms: *//; s/^ +//' | grep -vE '^$|^(propext|Classical\.choice|Quot\.sound)$|\._native\.bv_decide\.ax_[0-9_]+✝?$' || true)
if [ -n "$bad" ]; then echo "$hl"; echo "audit: a headline depends on other axioms: $bad"; exit 1; fi
echo "proved: Comp.X64.modulesI_sound (modules linked, from BuildISim.Statement), ModUnit.build_eq (build units)"
echo "  axioms: propext, Classical.choice, Quot.sound, bv_decide (encode/decode lemmas: $(grep -oE '[A-Za-z0-9_.]+\._native' <<<"$hl" | sed 's/\._native//' | sort -u | tr '\n' ' '))"


echo "-- open claims (doc/open-claims.md) --"
cat doc/open-claims.md
missing=0
# the source files of the modules the gate builds: the import closure of its roots
gated=$(python3 -I - <<'PY'
import os, re
roots = ['Millipede', 'MillipedeLink', 'Tests', 'Examples', 'Mpc', 'Tests.CoSim.Main']
seen, todo = set(), list(roots)
while todo:
    m = todo.pop()
    f = m.replace('.', '/') + '.lean'
    if m in seen or not os.path.exists(f):
        continue
    seen.add(m)
    todo += re.findall(r'^(?:public |meta |private )*import (?:all )?(\S+)', open(f).read(), re.M)
print('\n'.join(sorted(m.replace('.', '/') + '.lean' for m in seen)))
PY
)
# the entries of the open-claims list: "- `name` — …"
listed=$(grep -oE '^- `[A-Za-z0-9_.'"'"']+\.Statement` —' doc/open-claims.md | sed -E 's/^- `([^`]+)` —$/\1/' || true)
while IFS= read -r name; do
  [ -z "$name" ] && continue
  if grep -E '^Millipede/' <<<"$gated" | xargs grep -qE "^\s*theorem [A-Za-z0-9_.']+ *: *([A-Za-z0-9_]+\.)*${name//./\\.}( |$)"; then
    echo "proved: $name"; continue
  fi
  # a def written inside a namespace is listed by its qualified name, which ends in the written one
  if grep -qxF "$name" <<<"$listed" || grep -qE "\.${name//./\\.}$" <<<"$listed"; then
    echo "open (listed): $name"; continue; fi
  echo "audit: '$name' is a .Statement def but is neither proved nor an entry of the open-claims list of doc/open-claims.md"
  missing=1
done < <(xargs grep -hoE '^\s*(private |protected )?(noncomputable )?def [A-Za-z0-9_.'"'"']+\.Statement\b' \
           <<<"$gated" 2>/dev/null \
         | sed -E 's/.* def ([A-Za-z0-9_.'"'"']+)$/\1/; s/^def //' | sort -u)
[ "$missing" -eq 0 ] || exit 1
echo "audit: ok"
