#!/usr/bin/env bash
# Compare the code Millipede compiles for live Millipede/Lib kernels (Crc32, Crypto.CtA,
# Crypto.Sha256, and Crypto.Blake2s) with the C versions in scripts/examples/bench-ref.c compiled
# by gcc -O1. Each module ends with `mp unit`, and `mp emit` writes its object. The driver
# scripts/examples/bench.c times both on the same arguments, checks result equality, and prints
# the time per call, runtime ratio, and instruction counts vs gcc -O1.
set -u
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
corpus=scripts/examples
lib_mods="Crc32 Crypto.CtA Crypto.Sha256 Crypto.Blake2s"
lake build $(printf 'Millipede.Lib.%s ' $lib_mods) >"$work/build.log" 2>&1 \
  || { grep -E 'error' "$work/build.log" | head; exit 1; }
{
  for m in $lib_mods; do printf 'import Millipede.Lib.%s\n' "$m"; done
  for m in $lib_mods; do printf 'mp emit Millipede.Lib.%s "%s"\n' "$m" "$work/Lib.$m.o"; done
} >"$work/emit.lean"
lake env lean -M 4096 "$work/emit.lean" >/dev/null || exit 1
gcc -O1 -c -o "$work/ref.o" "$corpus/bench-ref.c" || exit 1
gcc -O1 -o "$work/bench" "$corpus/bench.c" "$work/ref.o" \
  $(printf "$work/Lib.%s.o " $lib_mods) || exit 1
"$work/bench"
status=$?
count() {
  objdump -d --no-show-raw-insn "$1" |
    awk -v f="<$2>:" '$2 == f {p = 1; next} /^$/ {p = 0} p && !/\tint3/' | wc -l
}
report_insns() {
  local name="$1" mp_obj="$2" mp_sym="$3" c_sym="$4"
  local mp_n c_n
  mp_n=$(count "$mp_obj" "$mp_sym")
  c_n=$(count "$work/ref.o" "$c_sym")
  awk -v name="$name" -v m="$mp_n" -v c="$c_n" \
    'BEGIN { printf "%-12s instructions: millipede %4d  gcc -O1 %4d  ratio %5.2f\n", name, m, c, (c > 0 ? m / c : 0) }'
}
echo
report_insns crc32       "$work/Lib.Crc32.o"          Millipede.Lib.crc32                    c_crc32
report_insns ctEqBytes   "$work/Lib.Crypto.CtA.o"     Millipede.Lib.Crypto.Ct.ctEqBytes      c_ct_eq
report_insns doubleRound "$work/Lib.Crypto.CtA.o"     Millipede.Lib.Crypto.Ct.doubleRoundStep c_double_round
report_insns chachaBlock "$work/Lib.Crypto.CtA.o"     Millipede.Lib.Crypto.Ct.chachaBlock    c_chacha_block
report_insns sha256Comp  "$work/Lib.Crypto.Sha256.o"  Millipede.Lib.Crypto.Sha256.compress   c_sha256_compress
report_insns blake2sInto "$work/Lib.Crypto.Blake2s.o" Millipede.Lib.Crypto.Blake2s.hashInto  c_blake2s
exit "$status"
