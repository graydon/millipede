#!/usr/bin/env bash
# Interface probe: body edits of Tests/Sep/A's `mix` that keep its contract and the set of axioms
# the body uses keep A's public .olean and A's interface unit, so B (which calls `mix`) is not
# rebuilt. An edit that changes the set of axioms changes only Lean's `exportedAxiomsExt` entry of
# the .olean, which records the axioms of each exported declaration. A change of the contract
# changes the unit, which shows that the comparison has teeth.
set -euo pipefail
cd "$(dirname "$0")/../.."
lp="$(lake env printenv LEAN_PATH)"; lean="$(lake env which lean)"
T="$(mktemp -d)"; trap 'rm -rf "$T"' EXIT
mkdir -p "$T/Tests/Sep"
for m in A B; do
  sed -e 's/^meta import Millipede.Meta.EmitUnit$/meta import Millipede.Meta.EmitUnit\npublic import Millipede.Meta.EmitMod\nmeta import Millipede.Meta.EmitMod/' \
    "Tests/Sep/$m.lean" > "$T/Tests/Sep/$m.lean"
  printf '\n#mp_emit_mod "%s/units"\n' "$T" >> "$T/Tests/Sep/$m.lean"
done
# `strip SRC DST` writes the module data of SRC without the `exportedAxiomsExt` entry to DST.
cat > "$T/strip.lean" <<'LEAN'
import Lean
open Lean
def main (args : List String) : IO Unit := do
  let [src, dst] := args | throw (IO.userError "usage: strip SRC DST")
  let (d, _) ← readModuleData src
  let keep := d.entries.filter fun (n, _) => n.componentsRev.head? != some `exportedAxiomsExt
  unless keep.size + 1 == d.entries.size do throw (IO.userError "no exportedAxiomsExt entry")
  saveModuleData dst `M { d with entries := keep }
LEAN
strip() { LEAN_PATH="$lp" "$lean" --run "$T/strip.lean" "$1" "$2"; }
build() { LEAN_PATH="$T:$lp" "$lean" -R "$T" -o "$T/Tests/Sep/$1.olean" "$T/Tests/Sep/$1.lean" | grep -E 'wrote|error' || true; }
fail() { echo "probe: FAIL: $*"; exit 1; }
edit() { python3 -c 'import sys;p,a,b=sys.argv[1:];s=open(p).read();assert a in s,a;open(p,"w").write(s.replace(a,b))' "$T/Tests/Sep/A.lean" "$1" "$2"; }
build A; build B
cp "$T/Tests/Sep/A.olean" "$T/a0.olean"; cp "$T/units/Tests.Sep.A.mpb" "$T/a0.mpb"
grep -q 'Millipede.Tests.Sep.A.mix' "$T/units/Tests.Sep.B.mpb" || fail "B's unit does not import mix"
edit 'mp def mix (x : UInt64) : UInt64 := x *% 3 +% 7' 'mp def mix (x : UInt64) : UInt64 := x *% 3 +% 8'
build A
cmp -s "$T/a0.olean" "$T/Tests/Sep/A.olean" || fail "edit 1 changed A's public .olean"
cmp -s "$T/a0.mpb" "$T/units/Tests.Sep.A.mpb" || fail "edit 1 changed A's interface unit"
edit 'mp def mix (x : UInt64) : UInt64 := x *% 3 +% 8' 'mp def mix (x : UInt64) : UInt64 := x *% 5 +% 9'
build A
cmp -s "$T/a0.olean" "$T/Tests/Sep/A.olean" || fail "edit 2 changed A's public .olean"
cmp -s "$T/a0.mpb" "$T/units/Tests.Sep.A.mpb" || fail "edit 2 changed A's interface unit"
echo "probe: two body edits of mix keep A's public .olean and A's interface unit, so B is not rebuilt"
edit 'mp def mix (x : UInt64) : UInt64 := x *% 5 +% 9' 'mp def mix (x : UInt64) : UInt64 := (x ^^^ 5) *% 9'
build A
cmp -s "$T/a0.olean" "$T/Tests/Sep/A.olean" && fail "edit 3 was meant to change the set of axioms mix uses"
strip "$T/a0.olean" "$T/s0.olean"; strip "$T/Tests/Sep/A.olean" "$T/s3.olean"
cmp -s "$T/s0.olean" "$T/s3.olean" || fail "edit 3 changed A's public .olean beyond exportedAxiomsExt"
cmp -s "$T/a0.mpb" "$T/units/Tests.Sep.A.mpb" || fail "edit 3 changed A's interface unit"
echo "probe: an edit of mix that changes the axioms it uses changes A's public .olean only in exportedAxiomsExt"
edit 'mp def mix (x : UInt64) : UInt64 := (x ^^^ 5) *% 9' 'mp def mix (x : UInt64) ensures result = result : UInt64 := x *% 3'
build A
cmp -s "$T/a0.mpb" "$T/units/Tests.Sep.A.mpb" && fail "a contract change kept A's interface unit"
echo "probe: a change of mix's contract changes A's interface unit"
