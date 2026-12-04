#!/usr/bin/env bash
# Checks the debug information of a module object. The module of pD in Tests/Debug.lean is written
# by Mod.objectCDbg as a code object and a debug object, which GNU ld links into one executable
# that must exit with 42. llvm-dwarfdump --verify must accept the executable's DWARF and find a
# line for bumpPt at Debug.lean:41, and gdb, stopped by a breakpoint at Debug.lean:41, must
# report the function bumpPt and print the fields of the struct that p points to: y is 7.
# llvm-dwarfdump finds the line through the unit's address ranges, and gdb through the line table.
# The objects merged by ld -r must give the same result. Exit status 0 means every check passed.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh

mp_build Tests.Debug >/dev/null

work=$(mktemp -d)
src=$(mktemp -d)
trap 'rm -rf "$work" "$src"' EXIT
note() { echo "debug-check: $*"; }

cat > "$src/Emit.lean" <<'LEAN'
import Tests.Debug
def main (args : List String) : IO UInt32 := do
  match Millipede.Tests.Debug.objD args[1]! with
  | .error e => IO.eprintln e; pure 1
  | .ok (o, d) =>
    IO.FS.writeBinFile (args[0]! ++ "/code.o") o.bytes
    IO.FS.writeBinFile (args[0]! ++ "/debug.o") d
    IO.FS.writeFile (args[0]! ++ "/entry") o.entry
    pure 0
LEAN

mp_lean --run "$src/Emit.lean" "$work" "$PWD" || { note "FAIL: emit"; exit 1; }
entry=$(cat "$work/entry")
fail=0
"$LD_X64" -r -o "$work/merged.o" "$work/code.o" "$work/debug.o" || { note "FAIL: ld -r"; exit 1; }
for v in two merged; do
  objs="$work/code.o $work/debug.o"; [ "$v" = merged ] && objs="$work/merged.o"
  # shellcheck disable=SC2086
  "$LD_X64" -static -e "$entry" -o "$work/$v.exe" $objs || { note "FAIL: ld ($v)"; fail=1; continue; }
  rc=0; $RUN_X64 "$work/$v.exe" </dev/null >/dev/null 2>&1 || rc=$?
  [ "$rc" = 42 ] && note "ok: $v, exit 42" || { note "FAIL: $v: exit $rc, expected 42"; fail=1; }
  if llvm-dwarfdump --verify "$work/$v.exe" >"$work/verify.txt" 2>&1; then note "ok: $v, dwarfdump --verify"
  else note "FAIL: $v, dwarfdump --verify"; head -20 "$work/verify.txt"; fail=1; fi
  addr=$(nm "$work/$v.exe" | awk '$3 == "Millipede.Tests.Debug.bumpPt" { print $1 }')
  if llvm-dwarfdump --lookup="0x$addr" "$work/$v.exe" | grep -q "Debug.lean', line 41,"; then
    note "ok: $v, bumpPt is at Debug.lean:41"
  else note "FAIL: $v, no line Debug.lean:41 at bumpPt"; fail=1; fi
  gdb -batch -nx -ex "break Debug.lean:41" -ex run -ex "print p->y" -ex "print *p" -ex kill \
    "$work/$v.exe" >"$work/gdb.txt" 2>&1 || true
  if grep -q "Millipede.Tests.Debug.bumpPt (p=" "$work/gdb.txt" && grep -q '^\$1 = 7$' "$work/gdb.txt" \
     && grep -q '^\$2 = {x = 40, z = 1 .\\001., y = 7}$' "$work/gdb.txt"; then
    note "ok: $v, gdb stops in bumpPt and prints p->y = 7"
  else note "FAIL: $v, gdb"; cat "$work/gdb.txt"; fail=1; fi
done
exit $fail
