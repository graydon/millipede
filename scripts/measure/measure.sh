#!/usr/bin/env bash
# Measures code size and executed instructions: the static text bytes and instruction lines of the
# executable segment of the `mpc` instances and of one-case differential harnesses, and the
# instructions qemu executes for the cost programs (Tests/Differential/Cost.lean). The results
# are recorded in doc/measurements.md. The stack bound each image asks for, which is its
# PT_GNU_STACK p_memsz and the proved Lin bound, is printed with its text.
#
# Usage: scripts/measure/measure.sh [extra differential function names...]
# The slot-resident value functions of SlotFuncs.lean are always measured.
#   MP_REGALLOC=<k>     k preserved register locations (default 6, both targets)
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
QEMU="$QEMU_X64"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
text() {  # elf -> "text=<bytes> bytes  insns=<n>  stack=<bytes>"
  local f="$1" off sz
  read -r off sz < <(readelf -lW "$f" | awk '$1=="LOAD" && / E / {print $2, $5; exit}')
  dd if="$f" of="$tmp/seg" bs=1 skip=$((off)) count=$((sz)) status=none
  local n
  n="$("$OBJDUMP_X64" -D -b binary -mi386:x86-64 "$tmp/seg" | grep -cE '^ +[0-9a-f]+:'$'\t')"
  echo "text=$((sz)) bytes  insns=$n  stack=$(( $(readelf -lW "$f" | awk '$1=="GNU_STACK" {print $6}') ))"
}
echo "## (a) mpc instances: text segment bytes / instruction lines"
scripts/check/units.sh >/dev/null
for i in exit42 hello sum ticks readcount pooltally revchunks; do
  lake exe mpc "$i" -o "$tmp/$i" >/dev/null 2>&1
  printf '%-12s %s\n' "$i" "$(text "$tmp/$i")"
done
echo
echo "## differential functions (one-case harness ELF): text bytes / instruction lines"
lake build differential >/dev/null
EXE=.lake/build/bin/differential
for f in addClamp divmod mBorrow mop mSliceArg pRet sRev rPlainSum pSwapArg iBubble alAFill iRoot \
    $($EXE list-slot) "$@"; do
  rm -rf "$tmp/d"; mkdir -p "$tmp/d"
  $EXE gen "$tmp/d" "$f" 1 >/dev/null
  printf '%-12s %s\n' "$f" "$(text "$(ls "$tmp/d"/*.elf | head -1)")"
done
echo
echo "## Cost regression: qemu instructions executed (ops6, ops2, extra = 6 ops minus 2 ops)"
$EXE cost "$tmp/c" >/dev/null
icount() { "$QEMU" -one-insn-per-tb -d exec,nochain -D "$tmp/tr" "$tmp/c/cost.$1.elf" < /dev/null > /dev/null || true
  grep -c '^Trace' "$tmp/tr"; }
for k in mut shr bmut bshr slm sls sla slma root lpm lps lpr val lpv; do
  s6=$(icount "s-${k}6"); s2=$(icount "s-${k}2"); l6=$(icount "l-${k}6"); l2=$(icount "l-${k}2")
  printf '%-5s s:ops6=%s ops2=%s extra=%s l:ops6=%s ops2=%s extra=%s\n' "$k" "$s6" "$s2" $((s6 - s2)) "$l6" "$l2" $((l6 - l2))
done
