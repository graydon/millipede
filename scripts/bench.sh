#!/usr/bin/env bash
# Compare the code Millipede compiles for the example functions of Millipede/Examples/Small/Basic.lean,
# for Udp's crc32, Sums's fnvUpdate and CtA's doubleRoundStep, with the C versions in
# scripts/examples/bench-ref.c compiled by gcc -O1. Each module ends with `mp unit`, and `mp emit`
# writes its object. The driver scripts/examples/bench.c times both on the same arguments and
# prints the time per call and the ratio of Millipede's to gcc's, which DECISIONS.md asks to keep
# within two, and four early. The script also prints the instruction count of each double round.
set -u
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
corpus=scripts/examples
mods="Small.Basic Net.Udp Net.Ipv4 Sums.Sums Crypto.CtA"
lib_mods="Bytes Io Args"
lake build $(printf 'Millipede.Examples.%s ' $mods) $(printf 'Millipede.Lib.%s ' $lib_mods) >"$work/build.log" 2>&1 \
  || { grep -E 'error' "$work/build.log" | head; exit 1; }
{
  for m in $mods; do printf 'import Millipede.Examples.%s\n' "$m"; done
  for m in $lib_mods; do printf 'import Millipede.Lib.%s\n' "$m"; done
  for m in $mods; do printf 'mp emit Millipede.Examples.%s "%s"\n' "$m" "$work/$m.o"; done
  for m in $lib_mods; do printf 'mp emit Millipede.Lib.%s "%s"\n' "$m" "$work/Lib.$m.o"; done
} >"$work/emit.lean"
lake env lean -M 4096 "$work/emit.lean" >/dev/null || exit 1
gcc -O1 -c -o "$work/sys.o" "$corpus/sys.c" || exit 1
gcc -O1 -c -o "$work/ref.o" "$corpus/bench-ref.c" || exit 1
gcc -O1 -o "$work/bench" "$corpus/bench.c" "$work/ref.o" "$work/sys.o" \
  $(printf "$work/%s.o " $mods) $(printf "$work/Lib.%s.o " $lib_mods) || exit 1
"$work/bench"
status=$?
count() { objdump -d --no-show-raw-insn "$1" | awk -v f="<$2>:" '$2 == f {p = 1; next} /^$/ {p = 0} p' | wc -l; }
echo "doubleRound instructions: millipede $(count "$work/Crypto.CtA.o" Millipede.Examples.Ct.doubleRoundStep)," \
  "gcc -O1 $(count "$work/ref.o" c_double_round)"
exit "$status"
