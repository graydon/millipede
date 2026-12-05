#!/usr/bin/env bash
# Calls compiled code from C with lent memory placed as the export contract allows (`Pre.lent` and
# the signature's `data` and `shared` ranges in Millipede/Link/X64Abi.lean). The object of Tests/Contract/Probe.lean holds `sum2`,
# which reads a slice through a shared reference, and `tri`, which increments a word through a
# `&mut` reference and returns three words through the result pointer. Tests/cext/contract.c lends
# `sum2` a slice of two cells and its length, read-only at the end of a mapped page and in .rodata, and lends `tri` writable
# memory at the end of a page and in .bss, and checks the results and the bytes around each range.
# With --selftest it turns the first load of `sum2` into a store to the same address, a body that
# writes a shared byte, and requires the run to fail. Exit status 0 means every check passed.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
selftest=0
[ "${1:-}" = "--selftest" ] && selftest=1

mp_build Tests.Contract.Probe >/dev/null
work=$(mktemp -d)
src=$(mktemp -d)
trap 'rm -rf "$work" "$src"' EXIT
note() { echo "contract-check: $*"; }

cat > "$src/Emit.lean" <<'LEAN'
import Tests.Contract.Probe
def main (args : List String) : IO UInt32 := do
  match Millipede.Tests.Contract.Probe.obj with
  | .error e => IO.eprintln e; pure 1
  | .ok o => IO.FS.writeBinFile (args[0]! ++ "/probe.o") o.bytes; pure 0
LEAN
mp_lean --run "$src/Emit.lean" "$work" || { note "FAIL: emit"; exit 1; }

if [ "$selftest" = 1 ]; then
  # the file offset of sum2's first `mov r9, [r9]` (4d 8b 09 or with a displacement), made a store
  val=$(readelf -s -W "$work/probe.o" | awk '$8 == "Millipede.Tests.Sep.A.sum2" {print $2, $7}')
  read -r sv ndx <<<"$val"
  off=$(readelf -S -W "$work/probe.o" | sed 's/\[ */[/' | awk -v n="[$ndx]" '$1 == n {print $5}')
  base=$(( 16#$off + 16#$sv ))
  rel=$(objdump -d "$work/probe.o" --start-address=$((16#$sv)) | awk '/mov +0x0\(%r9\),%r9/ {sub(":","",$1); print $1; exit}')
  [ -n "$rel" ] || { note "FAIL: selftest found no load in sum2"; exit 1; }
  printf '\x89' | dd of="$work/probe.o" bs=1 seek=$(( base + 16#$rel - 16#$sv + 1 )) conv=notrunc status=none
  note "selftest: sum2's first load made a store"
fi

"$CC_X64" -c -O1 -ffreestanding -fno-pic -fno-stack-protector -fno-asynchronous-unwind-tables \
  -o "$work/c.o" Tests/cext/contract.c
"$LD_X64" -static -e _start -o "$work/c.exe" "$work/probe.o" "$work/c.o"
rc=0; $RUN_X64 "$work/c.exe" </dev/null >/dev/null 2>&1 || rc=$?
if [ "$selftest" = 1 ]; then
  [ "$rc" != 0 ] || { note "FAIL: selftest: a store to a shared byte went unnoticed"; exit 1; }
  note "ok: selftest: the store to a shared byte fails the run (status $rc)"; exit 0
fi
[ "$rc" = 0 ] || { note "FAIL: the C caller's check $rc failed"; exit 1; }
note "ok: sum2 reads read-only lent memory on a page end and in .rodata; tri writes its word and result in place on a page end and in .bss"
