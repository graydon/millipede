#!/usr/bin/env bash
# Runs programs whose modules Mod.build compiled alone, each against the signatures of the modules
# before it, and linked by the system linker. Tests/ModBuildRun.lean writes two objects: sepObj, the
# three modules of Tests.Sep.C, whose root calls A's slice function with a view of part of an array,
# and decObj, the HTTP server's OutBuf, Lib.Slice and Decimal modules under a root that calls
# Tests/cext/moddec.c, which calls the server's buffer functions by their C names: a result through
# the result pointer, slices with their lengths and a `&mut` buffer written in place. Each object
# is linked by GNU ld and by ld.lld and run; sepObj must exit with the status that Lean computes
# for the program (Sep.C.expected) and decObj with 49. With --selftest the C file is compiled with
# the length that it passes `put` one too large, and the check passes only if decObj then does not
# exit with 49. Exit status 0 means every check passed.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
selftest=0
[ "${1:-}" = "--selftest" ] && selftest=1

mp_build Tests.ModBuildRun >/dev/null

work=$(mktemp -d)
src=$(mktemp -d)
trap 'rm -rf "$work" "$src"' EXIT
note() { echo "modbuild-check: $*"; }

cat > "$src/Emit.lean" <<LEAN
import Tests.ModBuildRun
open Millipede
def emit (dir name : String) (o : Except String Compile.SysObject) : IO Bool := do
  match o with
  | .error e => IO.eprintln e; pure false
  | .ok o =>
    IO.FS.writeBinFile (dir ++ "/" ++ name ++ ".o") o.bytes
    IO.FS.writeFile (dir ++ "/" ++ name ++ ".entry") o.entry
    pure true
def main (args : List String) : IO UInt32 := do
  let a ← emit args[0]! "sep" Tests.ModBuildRun.sepObj
  let b ← emit args[0]! "dec" Tests.ModBuildRun.decObj
  IO.FS.writeFile (args[0]! ++ "/sep.expected") (toString Tests.Sep.C.expected)
  pure (if a && b then 0 else 1)
LEAN

mp_lean --run "$src/Emit.lean" "$work" || { note "FAIL: emit"; exit 1; }

sed 's/mpc_Httpd_OutBuf_put_512_20(&o, s, 2);/mpc_Httpd_OutBuf_put_512_20(\&o, s, PUTLEN);/' \
  Tests/cext/moddec.c > "$src/moddec.c"
putlen=2; [ "$selftest" = 1 ] && putlen=3
"$CC_X64" -c -O2 -ffreestanding -fno-pic -fno-stack-protector -fno-asynchronous-unwind-tables \
  -DPUTLEN=$putlen -o "$work/moddec.co" "$src/moddec.c"
fail=0
run() { # name, objects..., expected status
  local name=$1 want=$2; shift 2
  for ld in "$LD_X64" ld.lld; do
    if ! "$ld" -static -e "$(cat "$work/$name.entry")" -o "$work/$name.exe" "$@"; then
      note "FAIL: $ld refuses to link $name"; fail=1; continue
    fi
    local rc=0; $RUN_X64 "$work/$name.exe" </dev/null >/dev/null 2>&1 || rc=$?
    if [ "$selftest" = 1 ] && [ "$name" = dec ]; then
      if [ "$rc" != "$want" ]; then note "ok: the seeded bug is caught ($ld: exit $rc)"
      else note "FAIL: the seeded bug exits with $want ($ld)"; fail=1; fi
    elif [ "$rc" = "$want" ]; then note "ok: $name, $ld, exit $rc"
    else note "FAIL: $name, $ld: exit $rc, expected $want"; fail=1; fi
  done
}
[ "$selftest" = 1 ] || run sep "$(cat "$work/sep.expected")" "$work/sep.o"
run dec 49 "$work/dec.o" "$work/moddec.co"
exit "$fail"
