#!/usr/bin/env bash
# Checks the x64 frame-pointer chain across separately compiled modules and C. The program pFp of
# Tests/FramePtr.lean makes three nested calls: main, in the root module, calls fpMid of module
# mid, which calls fpLeaf of module lib, which calls the C function fp_probe of Tests/cext/fp.c.
# The object of the three modules, from Mod.objectC, is linked by GNU ld with fp.c, which gcc
# compiles at -O1 with frame pointers, and the script checks that
#   (a) every function of the object starts with `push rbp; mov rbp, rsp`;
#   (b) the executable exits with 15, so fp_probe's walk of the rbp chain found four records, its
#       own, fpLeaf's, fpMid's and main's, ending at the zero that main saved;
#   (c) under gdb, stopped in fp_probe, both gdb's backtrace and a walk of the rbp chain that reads
#       each record's return address name fpLeaf, fpMid and mp_main, in this order.
# With --selftest it replaces the prologue of fpMid in the object by four no-ops, as a compiler that
# omits it would leave the chain, and requires (b) and the walk of (c) to fail.
# Exit status 0 means every check passed.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
selftest=0
[ "${1:-}" = "--selftest" ] && selftest=1

mp_build Tests.FramePtr >/dev/null
work=$(mktemp -d)
src=$(mktemp -d)
trap 'rm -rf "$work" "$src"' EXIT
[ -n "${FP_KEEP:-}" ] && trap - EXIT
note() { echo "fp-check: $*"; }

cat > "$src/Emit.lean" <<'LEAN'
import Tests.FramePtr
def main (args : List String) : IO UInt32 := do
  match Millipede.Tests.FramePtr.obj with
  | .error e => IO.eprintln e; pure 1
  | .ok o =>
    IO.FS.writeBinFile (args[0]! ++ "/fp.o") o.bytes
    IO.FS.writeFile (args[0]! ++ "/fp.entry") o.entry
    pure 0
LEAN
mp_lean --run "$src/Emit.lean" "$work" || { note "FAIL: emit"; exit 1; }
entry=$(cat "$work/fp.entry")
"$CC_X64" -c -O1 -fno-omit-frame-pointer -ffreestanding -fno-pic -fno-stack-protector \
  -fno-asynchronous-unwind-tables -o "$work/fpc.o" Tests/cext/fp.c

# the file offset in object $1 of the defined symbol $2
symOff() {
  local val ndx
  read -r val ndx < <(readelf -s -W "$1" | awk -v s="$2" '$8 == s && $7 != "UND" {print $2, $7}')
  [ -n "$ndx" ] || return 1
  local off
  off=$(readelf -S -W "$1" | sed 's/\[ */[/' | awk -v n="[$ndx]" '$1 == n {print $5}')
  echo $(( 16#$off + 16#$val ))
}

# (a) the prologue of every function of the object
fail=0
for s in $(nm "$work/fp.o" | awk '$2 == "T" {print $3}'); do
  off=$(symOff "$work/fp.o" "$s")
  bytes=$(xxd -s "$off" -l 4 -p "$work/fp.o")
  if [ "$bytes" != 554889e5 ]; then
    note "FAIL: (a) $s starts with $bytes, not push rbp; mov rbp, rsp"; fail=1
  fi
done
[ "$fail" = 0 ] && note "ok: (a) every function starts with push rbp; mov rbp, rsp"

if [ "$selftest" = 1 ]; then
  off=$(symOff "$work/fp.o" Millipede.Tests.FramePtr.fpMid)
  printf '\x90\x90\x90\x90' | dd of="$work/fp.o" bs=1 seek="$off" conv=notrunc status=none
  note "selftest: fpMid's prologue replaced by no-ops"
fi
"$LD_X64" -static -e "$entry" -o "$work/fp.exe" "$work/fp.o" "$work/fpc.o"

# (b) the walk of fp_probe
rc=0; $RUN_X64 "$work/fp.exe" </dev/null >/dev/null 2>&1 || rc=$?
okB=0; [ "$rc" = 15 ] && okB=1

# (c) gdb's backtrace and a walk of the chain from fp_probe's frame
cat > "$work/walk.gdb" <<'GDB'
set pagination off
break fp_probe
run
bt
echo WALK\n
set $rec = (unsigned long *) $rbp
set $n = 0
while $rec != 0 && $n < 16
  info symbol *($rec + 1)
  set $rec = (unsigned long *) *$rec
  set $n = $n + 1
end
kill
GDB
gdb -batch -nx -x "$work/walk.gdb" "$work/fp.exe" > "$work/gdb.out" 2>&1 || true
names() { { grep -oE 'fpLeaf|fpMid|mp_main' || true; } | uniq | tr '\n' ' '; }
bt=$(sed -n '/^#/p' "$work/gdb.out" | names)
walk=$(sed -n '/^WALK/,$p' "$work/gdb.out" | names)
okBt=0; [ "$bt" = "fpLeaf fpMid mp_main " ] && okBt=1
okWalk=0; [ "$walk" = "fpLeaf fpMid mp_main " ] && okWalk=1

if [ "$selftest" = 1 ]; then
  [ "$okB" = 0 ] || { note "selftest FAIL: the broken chain still exits with $rc"; exit 1; }
  [ "$okWalk" = 0 ] || { note "selftest FAIL: the walk of the broken chain names $walk"; exit 1; }
  note "selftest: the walk in fp_probe finds 3 records (exit $rc), the chain names $walk, gdb's backtrace names $bt"
  exit 0
fi
[ "$okB" = 1 ] && note "ok: (b) exit 15, four records" || { note "FAIL: (b) exit $rc, expected 15"; fail=1; }
[ "$okBt" = 1 ] && note "ok: (c) gdb backtrace: $bt" || { note "FAIL: (c) gdb backtrace names $bt"; sed -n '/^#/p' "$work/gdb.out"; fail=1; }
[ "$okWalk" = 1 ] && note "ok: (c) rbp walk: $walk" || { note "FAIL: (c) rbp walk names $walk"; fail=1; }
exit "$fail"
