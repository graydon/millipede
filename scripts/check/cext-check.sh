#!/usr/bin/env bash
# Checks that x64 Linux compiles calls of C functions. The program pC of Tests/CExtern.lean calls
# c_count and c_add. Its relocatable object, from Compile.objectC, is linked by GNU ld and by
# ld.lld with the C functions of Tests/cext/cext.c, which the system C compiler compiles, and each
# executable must exit with status 42.
# Exit status 0 means every check passed.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh

mp_build Tests.CExtern >/dev/null

work=$(mktemp -d)
src=$(mktemp -d)
trap 'rm -rf "$work" "$src"' EXIT
note() { echo "cext-check: $*"; }

cat > "$src/Emit.lean" <<'LEAN'
import Tests.CExtern
open Millipede in
def main (args : List String) : IO UInt32 := do
  match Compile.objectC Tests.CExtern.pC with
  | .error e => IO.eprintln e; pure 1
  | .ok o =>
    IO.FS.writeBinFile (args[0]! ++ "/pc.o") o.bytes
    IO.FS.writeFile (args[0]! ++ "/pc.entry") o.entry
    pure 0
LEAN

mp_lean --run "$src/Emit.lean" "$work" || { note "FAIL: emit"; exit 1; }
entry=$(cat "$work/pc.entry")
"$CC_X64" -c -O2 -ffreestanding -fno-pic -fno-stack-protector -fno-asynchronous-unwind-tables \
  -o "$work/cext.co" Tests/cext/cext.c
fail=0
for ld in "$LD_X64" ld.lld; do
  if ! "$ld" -static -e "$entry" -o "$work/pc.exe" "$work/pc.o" "$work/cext.co"; then
    note "FAIL: $ld refuses the link"; fail=1; continue
  fi
  rc=0; $RUN_X64 "$work/pc.exe" </dev/null >/dev/null 2>&1 || rc=$?
  if [ "$rc" = 42 ]; then note "ok: $ld, exit 42"
  else note "FAIL: $ld: exit $rc, expected 42"; fail=1; fi
done
exit "$fail"
