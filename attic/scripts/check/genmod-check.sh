#!/usr/bin/env bash
# Checks that instances of generic functions, emitted in the module that defines the generic
# functions, are called by name from other modules and from C. The three modules of the program of
# Tests/Gen/Main.lean, each compiled alone by Mod.build from the sources that #mp_mod_srcs writes
# and written as one object by Mod.objectC, are linked by GNU ld and by ld.lld with
# Tests/cext/gen.c, whose c_gen calls two instances by their C names. Each executable must exit
# with status 46. With --selftest the check links objSwapped instead, in which the defining module
# compiles two instances' bodies under each other's names, and passes only if that program does not
# exit with 46.
# Exit status 0 means every check passed.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
selftest=0
[ "${1:-}" = "--selftest" ] && selftest=1

mp_build Tests.GenModules >/dev/null

work=$(mktemp -d)
src=$(mktemp -d)
trap 'rm -rf "$work" "$src"' EXIT
note() { echo "genmod-check: $*"; }
obj=objGen; [ "$selftest" = 1 ] && obj=objSwapped

cat > "$src/Emit.lean" <<LEAN
import Tests.GenModules
open Millipede in
def main (args : List String) : IO UInt32 := do
  match Tests.GenModules.$obj with
  | .error e => IO.eprintln e; pure 1
  | .ok o =>
    IO.FS.writeBinFile (args[0]! ++ "/gen.o") o.bytes
    IO.FS.writeFile (args[0]! ++ "/gen.entry") o.entry
    pure 0
LEAN

mp_lean --run "$src/Emit.lean" "$work" || { note "FAIL: emit"; exit 1; }
"$CC_X64" -c -O2 -ffreestanding -fno-pic -fno-stack-protector -fno-asynchronous-unwind-tables \
  -o "$work/gen.co" Tests/cext/gen.c
fail=0
for ld in "$LD_X64" ld.lld; do
  if ! "$ld" -static -e "$(cat "$work/gen.entry")" -o "$work/gen.exe" "$work/gen.o" "$work/gen.co"; then
    note "FAIL: $ld refuses the link"; fail=1; continue
  fi
  rc=0; $RUN_X64 "$work/gen.exe" </dev/null >/dev/null 2>&1 || rc=$?
  if [ "$selftest" = 1 ]; then
    if [ "$rc" != 46 ]; then note "ok: the seeded bug is caught ($ld: exit $rc)"
    else note "FAIL: the seeded bug exits with 46 ($ld)"; fail=1; fi
  elif [ "$rc" = 46 ]; then note "ok: $ld, exit 46"
  else note "FAIL: $ld: exit $rc, expected 46"; fail=1; fi
done
exit "$fail"
