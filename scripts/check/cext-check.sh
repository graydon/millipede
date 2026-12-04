#!/usr/bin/env bash
# Checks that x64 Linux compiles calls of C functions. The modules lib and root of
# Tests/CExtern.lean call c_count, c_add and c_pair, which returns a struct of two words in rax and
# rdx, so the exit status depends on both words and on their order. The modules, compiled for the
# system linker by Mod.build and written as one object by Mod.objectC, are linked by GNU ld and by
# ld.lld with the C functions of Tests/cext/cext.c, which the system C compiler compiles, and each
# executable must exit with status 42. So must the object that `lake exe mpc --build` writes from
# the build units of the two modules, whose ledger must name c_add among the C imports.
# Exit status 0 means every check passed.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh

mp_build Tests.CExtern mpc >/dev/null

work=$(mktemp -d)
src=$(mktemp -d)
trap 'rm -rf "$work" "$src"' EXIT
note() { echo "cext-check: $*"; }

cat > "$src/Emit.lean" <<'LEAN'
import Tests.CExtern
import Millipede.Top.ModUnit
open Millipede in
def main (args : List String) : IO UInt32 := do
  match Tests.CExtern.objC with
  | .error e => IO.eprintln e; pure 1
  | .ok m =>
    IO.FS.writeBinFile (args[0]! ++ "/pc-mod.o") m.bytes
    IO.FS.writeFile (args[0]! ++ "/pc-mod.entry") m.entry
    match ← ModUnit.writeAll {} (args[0]! ++ "/units") Tests.CExtern.pC2
        [Tests.CExtern.modLib, Tests.CExtern.modRoot] ("pC2", "lib and root") [] with
    | .error e => IO.eprintln e; pure 1
    | .ok _ => pure 0
LEAN

mp_lean --run "$src/Emit.lean" "$work" || { note "FAIL: emit"; exit 1; }
lake exe mpc --build "$work/units" -o "$work/pc-build.o" >"$work/build.out" \
  || { note "FAIL: mpc --build"; exit 1; }
grep -q "^C imports : .*c_add" "$work/pc-build.o.ledger.txt" \
  || { note "FAIL: the build ledger does not list c_add"; exit 1; }
note "ok: mpc --build"
"$CC_X64" -c -O2 -ffreestanding -fno-pic -fno-stack-protector -fno-asynchronous-unwind-tables \
  -o "$work/cext.co" Tests/cext/cext.c
fail=0
for obj in pc-mod pc-build; do
  e=$(cat "$work/pc-mod.entry")
  [ "$obj" = pc-build ] && e=$(sed -n 's/.*, entry \([^)]*\)).*/\1/p' "$work/build.out")
  for ld in "$LD_X64" ld.lld; do
    if ! "$ld" -static -e "$e" -o "$work/$obj.exe" "$work/$obj.o" "$work/cext.co"; then
      note "FAIL: $ld refuses the link of $obj.o"; fail=1; continue
    fi
    rc=0; $RUN_X64 "$work/$obj.exe" </dev/null >/dev/null 2>&1 || rc=$?
    if [ "$rc" = 42 ]; then note "ok: $obj.o, $ld, exit 42"
    else note "FAIL: $obj.o, $ld: exit $rc, expected 42"; fail=1; fi
  done
done
exit "$fail"
