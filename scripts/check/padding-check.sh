#!/usr/bin/env bash
# Calls the functions of Tests/Contract/PadProbe.lean from C (Tests/cext/padding.c) twice, with the
# stack below the caller filled with different stale bytes and the call made at different depths,
# and prints the bytes each call leaves in the memory the caller lends. The functions are exports of
# a library module, which end by zeroing the padding they leave there, so the check fails when a
# byte differs between the runs or a padding byte is not zero. With --selftest it also counts the
# byte field of Pad3 as padding and requires the check to fail.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh

mp_build Tests.Contract.PadProbe >/dev/null
work=$(mktemp -d)
src=$(mktemp -d)
trap 'rm -rf "$work" "$src"' EXIT

cat > "$src/Emit.lean" <<'LEAN'
import Tests.Contract.PadProbe
def main (args : List String) : IO UInt32 := do
  match Millipede.Tests.Contract.PadProbe.obj with
  | .error e => IO.eprintln e; pure 1
  | .ok o => IO.FS.writeBinFile (args[0]! ++ "/probe.o") o.bytes; pure 0
LEAN
mp_lean --run "$src/Emit.lean" "$work"

# give each probed function a C name
sym() { readelf -s -W "$work/probe.o" | awk -v p="$1" 'index($8, p) == 1 {print $8; exit}'; }
args=()
for pair in pp_set:Millipede.Tests.Contract.PadProbe.padSet pp_mk:Millipede.Tests.Contract.PadProbe.padMk \
    pp_swap:Millipede.Tests.Contract.PadProbe.padSwap pp_compact:Httpd.InBuf.compact pp_new:Httpd.InBuf.new; do
  s=$(sym "${pair#*:}"); [ -n "$s" ] || { echo "padding-check: no symbol ${pair#*:}"; exit 1; }
  args+=(--redefine-sym "$s=${pair%%:*}")
done
objcopy "${args[@]}" "$work/probe.o"
[ "${1:-}" = "--disasm" ] && objdump -d --no-show-raw-insn "$work/probe.o" | awk '/<pp_/,/^$/'

"$CC_X64" -c -O1 -ffreestanding -fno-pic -fno-stack-protector -fno-asynchronous-unwind-tables \
  -o "$work/c.o" Tests/cext/padding.c
"$LD_X64" -static -e _start -o "$work/c.exe" "$work/probe.o" "$work/c.o"
$RUN_X64 "$work/c.exe" "$(printf '\x11')" 0 > "$work/a.txt"
$RUN_X64 "$work/c.exe" "$(printf '\xee')" 5 > "$work/b.txt"
# the padding bytes of each type, which must be zero after every call
pad3=000000000000000001111111
# with --selftest the byte field of Pad3 counts as padding, and its nonzero value must fail the check
[ "${1:-}" = "--selftest" ] && pad3=000000000000000011111111
inbuf=0000000000000000000000000000000001111111
status=0
while read -r name a && read -r _ b <&3; do
  case $name in compact|new) mask=$inbuf ;; *) mask=$pad3 ;; esac
  diffs=""; dirty=""
  for ((i = 0; i < ${#a} / 2; i++)); do
    [ "${a:2*i:2}" = "${b:2*i:2}" ] || diffs+=" $i"
    [ "${mask:i:1}" = 1 ] && [ "${a:2*i:2}${b:2*i:2}" != 0000 ] && dirty+=" $i"
  done
  echo "padding-check: $name: ${a}  differs at:${diffs:- none}"
  [ -z "$diffs" ] || { echo "padding-check: FAIL: $name depends on the placement at$diffs"; status=1; }
  [ -z "$dirty" ] || { echo "padding-check: FAIL: $name leaves nonzero padding at$dirty"; status=1; }
done < "$work/a.txt" 3< "$work/b.txt"
if [ "${1:-}" = "--selftest" ]; then
  [ "$status" = 1 ] || { echo "padding-check: FAIL: selftest: a nonzero byte in the mask went unnoticed"; exit 1; }
  echo "padding-check: ok: selftest: a nonzero byte in the mask fails the check"; exit 0
fi
exit $status
