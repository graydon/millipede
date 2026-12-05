#!/usr/bin/env bash
# Checks that a library module's exports, compiled alone by Mod.build, update and read their
# caller's memory. The modules lib and root of Tests/RefExport.lean, written as one object by
# Mod.objectC, are linked by GNU ld and by ld.lld with Tests/cext/refexport.c, whose c_refs calls
# lib's exports with the addresses of its locals: bump (`&mut UInt64`), peek (`&Pair`), sum2 (a
# slice of words and its length), triple (three words returned through a result pointer) and
# second (a pair passed as the address of a copy). Root, compiled alone, calls them directly, sum2
# also with a view of the middle of an array, and through lib's word export viaRefs. Each
# executable must exit with status 104. With --selftest the check links objByValue instead, lib
# compiled without its reference views, and passes only if that program does not exit with 104.
# Exit status 0 means every check passed.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
selftest=0
[ "${1:-}" = "--selftest" ] && selftest=1

mp_build Tests.RefExport >/dev/null

work=$(mktemp -d)
src=$(mktemp -d)
trap 'rm -rf "$work" "$src"' EXIT
note() { echo "refexport-check: $*"; }
obj=objRef; [ "$selftest" = 1 ] && obj=objByValue

cat > "$src/Emit.lean" <<LEAN
import Tests.RefExport
open Millipede in
def main (args : List String) : IO UInt32 := do
  match Tests.RefExport.$obj with
  | .error e => IO.eprintln e; pure 1
  | .ok o =>
    IO.FS.writeBinFile (args[0]! ++ "/ref.o") o.bytes
    IO.FS.writeFile (args[0]! ++ "/ref.entry") o.entry
    pure 0
LEAN

mp_lean --run "$src/Emit.lean" "$work" || { note "FAIL: emit"; exit 1; }
"$CC_X64" -c -O2 -ffreestanding -fno-pic -fno-stack-protector -fno-asynchronous-unwind-tables \
  -o "$work/refexport.co" Tests/cext/refexport.c
fail=0
for ld in "$LD_X64" ld.lld; do
  if ! "$ld" -static -e "$(cat "$work/ref.entry")" -o "$work/ref.exe" "$work/ref.o" "$work/refexport.co"; then
    note "FAIL: $ld refuses the link"; fail=1; continue
  fi
  rc=0; $RUN_X64 "$work/ref.exe" </dev/null >/dev/null 2>&1 || rc=$?
  if [ "$selftest" = 1 ]; then
    if [ "$rc" != 104 ]; then note "ok: the seeded bug is caught ($ld: exit $rc)"
    else note "FAIL: the seeded bug exits with 104 ($ld)"; fail=1; fi
  elif [ "$rc" = 104 ]; then note "ok: $ld, exit 104"
  else note "FAIL: $ld: exit $rc, expected 104"; fail=1; fi
done
exit "$fail"
