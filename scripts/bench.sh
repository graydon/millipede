#!/usr/bin/env bash
# Compare the code Millipede compiles for the example functions of Millipede/Examples/Small/Basic.lean,
# for Udp's crc32, SumFnv's fnvUpdate and CtA's doubleRoundStep, with the C versions in
# scripts/examples/bench-ref.c compiled by gcc -O1. Each module ends with `mp unit`, and `mp emit`
# writes its object. The driver scripts/examples/bench.c times both on the same arguments and
# prints the time per call and the ratio of Millipede's to gcc's, which DECISIONS.md asks to keep
# within two, and four early. The script also prints the instruction count of each double round.
set -u
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
corpus=scripts/examples
mods="Basic Udp Ipv4 SumFnv CtA"
lake build $(printf 'Millipede.Examples.%s ' $mods) >"$work/build.log" 2>&1 \
  || { grep -E 'error' "$work/build.log" | head; exit 1; }
{
  for m in $mods; do printf 'import Millipede.Examples.%s\n' "$m"; done
  for m in $mods; do printf 'mp emit Millipede.Examples.%s "%s"\n' "$m" "$work/$m.o"; done
} >"$work/emit.lean"
lake env lean "$work/emit.lean" >/dev/null || exit 1
gcc -O1 -c -o "$work/ref.o" "$corpus/bench-ref.c" || exit 1
gcc -O1 -o "$work/bench" "$corpus/bench.c" "$work/ref.o" $(printf "$work/%s.o " $mods) || exit 1
"$work/bench"
status=$?
count() { objdump -d --no-show-raw-insn "$1" | awk -v f="<$2>:" '$2 == f {p = 1; next} /^$/ {p = 0} p' | wc -l; }
echo "doubleRound instructions: millipede $(count "$work/CtA.o" Millipede.Examples.Ct.doubleRoundStep)," \
  "gcc -O1 $(count "$work/ref.o" c_double_round)"
exit "$status"
