#!/usr/bin/env bash
# Compares the x64 code of the module compiler with hand-written C. The programs are upper,
# revchunks, frame, kvsrv (sources in bench/mp) and the HTTP server of Examples/Httpd. The build
# unit of each program is compiled by `mpc --build`, which runs Mod.build; the server is the image
# that Tests/EmitModHttpd.lean links from its modules. The C side (bench/c) is freestanding, with
# raw system calls, and is built at -O1 and -O2 by gcc. The inputs are in bench/corpus.
#
# For each program the script runs every image on its corpus inputs and requires standard output,
# standard error and exit status to be the same for all of them. The server and kvsrv are also fed
# one byte at a time through a pipe. It then prints a markdown table of executed instructions
# (qemu -one-insn-per-tb -d exec,nochain on the benchmark input, deterministic) and code bytes
# (Millipede's executable segment, the .text section of a C image), with ratios against -O1. The
# script is not part of scripts/check.sh.
#   BENCH_PROGS="upper frame"   restrict to some programs
#   MPC=path/to/mpc             the compiler to measure, by default the one lake builds
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
OUT=.lake/bench
MPC="${MPC:-.lake/build/bin/mpc}"
PROGS="${BENCH_PROGS:-upper revchunks frame kvsrv httpd}"
mkdir -p "$OUT/mp" "$OUT/c" "$OUT/run"
fail=0
declare -A INS=([upper]=upper [revchunks]=revchunks [frame]=frame [kvsrv]="kvsrv kvsrv-bad"
  [httpd]="httpd-pipelined httpd-mixed httpd-malformed httpd-slow")
declare -A SLOW=([kvsrv]=kvsrv [httpd]="httpd-slow httpd-mixed")
declare -A COUNT=([httpd]="httpd-pipelined httpd-mixed")

# ---- Millipede side
lake build mpc >/dev/null
for p in $PROGS; do
  if [ "$p" = httpd ]; then
    mp_build Tests.EmitModHttpd >/dev/null
    [ -s .lake/test-emitmod/httpd-x64 ] || mp_lean Tests/EmitModHttpd.lean >/dev/null
    cp .lake/test-emitmod/httpd-x64 "$OUT/mp/$p"; chmod +x "$OUT/mp/$p"; continue
  fi
  src="bench/mp/${p^}.lean"; units="$OUT/$p-units"
  [ "$p" = kvsrv ] && lake build Tests.FormatKVSrv >/dev/null
  if [ ! -f "$units/modules.txt" ] || [ "$src" -nt "$units/modules.txt" ] ||
     [ .lake/build/lib/libmillipede_Millipede.so -nt "$units/modules.txt" ]; then mp_lean "$src" >/dev/null; fi
  "$MPC" --build "$units" -o "$OUT/mp/$p" >/dev/null
done

# ---- C side
for p in $PROGS; do for o in O1 O2; do
  "$CC_X64" -"$o" -ffreestanding -fno-builtin -nostdlib -static -fno-stack-protector -fno-pic \
    -fno-asynchronous-unwind-tables -fno-tree-loop-distribute-patterns -Ibench/c -o "$OUT/c/$p.$o" "bench/c/$p.c"
done; done

# ---- outputs: the reference is the gcc -O2 image run from a file
run() {  # IMG INPUT TAG [slow]: writes $OUT/run/TAG.{out,err,rc}
  local rc=0
  if [ -n "${4:-}" ]; then
    python3 bench/feed.py "$2" | $RUN_X64 "$1" > "$OUT/run/$3.out" 2> "$OUT/run/$3.err" || rc="${PIPESTATUS[1]}"
  else $RUN_X64 "$1" < "$2" > "$OUT/run/$3.out" 2> "$OUT/run/$3.err" || rc=$?; fi
  echo "$rc" > "$OUT/run/$3.rc"
}
for p in $PROGS; do
  for b in ${INS[$p]}; do for how in "" slow; do
    [ -n "$how" ] && [[ " ${SLOW[$p]:-} " != *" $b "* ]] && continue
    in="bench/corpus/$b.in"; ref="$p.$b.ref"
    run "$OUT/c/$p.O2" "$in" "$ref"
    [ -s "$OUT/run/$ref.out" ] || [ -s "$OUT/run/$ref.err" ] || { echo "bench: $p < $b: the reference wrote nothing"; fail=1; }
    for k in mp:"$OUT/mp/$p" O1:"$OUT/c/$p.O1"; do
      tag="$p.$b.${k%%:*}$how"; run "${k#*:}" "$in" "$tag" $how
      for e in out err rc; do
        cmp -s "$OUT/run/$ref.$e" "$OUT/run/$tag.$e" ||
          { echo "bench: $p < $b ${how:+one byte at a time }${k%%:*}: $e differs from the reference"; fail=1; }
      done
    done
  done; done
done
[ "$fail" = 0 ] || { echo "bench: outputs differ"; exit 1; }
echo "bench: outputs identical on every input"; echo

# ---- measuring
count() {  # IMG INPUT -> executed instructions
  local fifo="$OUT/run/fifo"; rm -f "$fifo"; mkfifo "$fifo"
  grep -c '^Trace' "$fifo" > "$OUT/run/n" & local g=$!
  $QEMU_X64 -one-insn-per-tb -d exec,nochain -D "$fifo" "$1" < "$2" > /dev/null 2>&1 || true
  wait "$g" || true; cat "$OUT/run/n"
}
TSV="$OUT/results.tsv"; : > "$TSV"
for p in $PROGS; do
  for b in ${COUNT[$p]:-${INS[$p]%% *}}; do
    for k in mp O1 O2; do
      img="$OUT/c/$p.$k"; kind=text; [ "$k" = mp ] && { img="$OUT/mp/$p"; kind=code; }
      printf '%s %s %s %s\n' "$b" "$k" "$(count "$img" "bench/corpus/$b.in")" "$(python3 bench/report.py $kind "$img")" >> "$TSV"
    done
  done
done
python3 bench/report.py table "$TSV"
