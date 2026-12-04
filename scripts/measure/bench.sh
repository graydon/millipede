#!/usr/bin/env bash
# Compares the code Millipede generates with hand-written C. The programs are upper, revchunks,
# frame, kvsrv and the HTTP server of Examples/Httpd. Millipede's side is compiled by `mpc` for
# x64-linux, arm64-linux and rv64-linux. The C side (bench/c) is freestanding, with raw system
# calls, and is built at -O1 and -O2 by gcc for x64 and aarch64, and by clang for riscv64 because
# no riscv64 gcc is installed (-fstack-usage does not exist there, so its stack column is empty).
# The inputs are in bench/corpus.
#
# For each program the script runs every image on its corpus inputs and requires standard output,
# standard error and exit status to be the same for all of them. The HTTP server and the key-value
# server are also fed one byte at a time through a pipe, and must give the same output. It then
# prints markdown tables of
#   executed instructions: qemu with -one-insn-per-tb -d exec,nochain, as elsewhere, on the
#                          benchmark input of the program (deterministic)
#   code bytes:            Millipede's executable segment (arm64 without its trailing page
#                          padding), the .text section of the C image
#   static stack bytes:    the stack size in Millipede's ledger, the deepest call chain of the
#                          -fstack-usage frames for gcc
#   wall-clock:            hyperfine on the native x64 images, the only column that varies
# with each ratio taken against the -O1 build. The script is not part of scripts/check.sh.
# `--selftest` builds upper with a seeded bug and requires the output comparison to reject it.
#   BENCH_PROGS="upper frame"   restrict to some programs
#   BENCH_ARCHS="x64"           restrict to some targets
#   MPC_FLAGS="--no-jumps"      options passed to every mpc compile
#   MPC=path/to/mpc             the compiler to measure, by default the one lake builds
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
mode="${1:-}"
: "${QEMU_RV64:=qemu-riscv64 -cpu rv64,c=false}"
RUN_RV64="$QEMU_RV64"
OUT=.lake/bench
MPC="${MPC:-.lake/build/bin/mpc}"
PROGS="${BENCH_PROGS:-upper revchunks frame kvsrv httpd}"
ARCHS="${BENCH_ARCHS:-x64 arm64 rv64}"
if [ "$mode" = --selftest ]; then PROGS=upper; ARCHS=x64; fi
mkdir -p "$OUT/mp" "$OUT/c" "$OUT/run" "$OUT/cnt"
fail=0

# the inputs: the one that is counted and timed, and the others, which are only checked
bench_in() {
  case "$1" in
    upper) echo bench/corpus/upper.in ;; revchunks) echo bench/corpus/revchunks.in ;;
    frame) echo bench/corpus/frame.in ;; kvsrv) echo bench/corpus/kvsrv.in ;;
    httpd) echo bench/corpus/httpd-pipelined.in ;;
  esac
}
extra_ins() {
  case "$1" in
    kvsrv) echo bench/corpus/kvsrv-bad.in ;;
    httpd) echo bench/corpus/httpd-mixed.in bench/corpus/httpd-malformed.in bench/corpus/httpd-slow.in ;;
  esac
}
slow_in() {  # inputs also fed one byte at a time
  case "$1" in
    kvsrv) echo bench/corpus/kvsrv.in ;;
    httpd) echo bench/corpus/httpd-slow.in bench/corpus/httpd-mixed.in ;;
  esac
}
# the second input of httpd that is counted (a second row)
row_names() { case "$1" in httpd) echo "httpd httpd-mixed" ;; *) echo "$1" ;; esac; }
row_in() { case "$1" in httpd-mixed) echo bench/corpus/httpd-mixed.in ;; *) bench_in "$1" ;; esac; }

# ---- Millipede side: unit files, then images
newer() { [ -f "$1" ] && [ -z "$(find "${@:2}" -newer "$1" 2>/dev/null | head -1)" ]; }
lake build mpc >/dev/null
for p in $PROGS; do
  case "$p" in
    upper|frame)
      if ! newer "$OUT/$p.mpu" "bench/mp/${p^}.lean" .lake/build/lib/libmillipede_Millipede.so; then mp_lean "bench/mp/${p^}.lean" >/dev/null; fi
      unit="$OUT/$p.mpu" ;;
    kvsrv)
      lake build Tests.FormatKVSrv >/dev/null
      if ! newer "$OUT/$p.mpu" bench/mp/Kvsrv.lean .lake/build/lib/libmillipede_Millipede.so; then mp_lean bench/mp/Kvsrv.lean >/dev/null; fi
      unit="$OUT/$p.mpu" ;;
    httpd)
      lake build Examples.Httpd.Image >/dev/null
      if ! newer .lake/httpd.mpu .lake/build/lib/libmillipede_Millipede.so || [ ! -d .lake/httpd-units ]; then
        mp_lean Examples/Httpd/Image.lean >/dev/null; fi
      unit=.lake/httpd.mpu ;;
    revchunks)
      scripts/check/units.sh >/dev/null
      if ! newer "$OUT/revchunks-units/modules.txt" bench/mp/Revchunks.lean .lake/build/lib/libmillipede_Millipede.so; then
        mp_lean bench/mp/Revchunks.lean >/dev/null; fi
      unit=revchunks ;;
  esac
  for a in $ARCHS; do
    # x64 Linux compiles the program's build units, written next to its unit file, with `mpc --build`
    units="${unit%.mpu}-units"; [ "$p" = revchunks ] && units="$OUT/revchunks-units"
    if [ "$a" = x64 ] && [ -d "$units" ]; then
      "$MPC" ${MPC_FLAGS:-} --build "$units" -o "$OUT/mp/$p.$a" >/dev/null
    else
      "$MPC" ${MPC_FLAGS:-} --target "$a-linux" "$unit" -o "$OUT/mp/$p.$a" >/dev/null
    fi
  done
done

# ---- C side
CFLAGS="-ffreestanding -fno-builtin -nostdlib -static -fno-stack-protector -fno-pic -fno-asynchronous-unwind-tables -Ibench/c"
cc_for() {  # arch opt out src [extra flags]
  local a="$1" o="$2" out="$3" src="$4"; shift 4
  case "$a" in
    x64) "$CC_X64" -"$o" $CFLAGS -fno-tree-loop-distribute-patterns -fstack-usage -fcallgraph-info=su "$@" -o "$out" "$src" ;;
    arm64) "$CC_A64" -"$o" $CFLAGS -fno-tree-loop-distribute-patterns -fstack-usage -fcallgraph-info=su "$@" -o "$out" "$src" ;;
    rv64) clang --target=riscv64-linux-gnu -march=rv64g -"$o" $CFLAGS -fuse-ld=lld "$@" -o "$out" "$src" ;;
  esac
}
for p in $PROGS; do
  # the reference image is built whichever architectures are selected
  case " $ARCHS " in *" x64 "*) ;; *) cc_for x64 O2 "$OUT/c/$p.x64.O2" "bench/c/$p.c" ;; esac
  for a in $ARCHS; do
    for o in O1 O2; do cc_for "$a" "$o" "$OUT/c/$p.$a.$o" "bench/c/$p.c"; done
  done
done

# ---- running
runner() { case "$1" in x64) echo "$RUN_X64" ;; arm64) echo "$RUN_A64" ;; rv64) echo "$RUN_RV64" ;; esac; }
qemu_for() { case "$1" in x64) echo "$QEMU_X64" ;; arm64) echo "$QEMU_A64" ;; rv64) echo "$QEMU_RV64" ;; esac; }
# run ARCH IMG INPUT TAG [slow]: writes $OUT/run/TAG.{out,err,rc}
run() {
  local a="$1" img="$2" in="$3" tag="$4" slow="${5:-}" rc=0 r
  r="$(runner "$a")"
  if [ -n "$slow" ]; then
    if python3 bench/feed.py "$in" | $r "$img" > "$OUT/run/$tag.out" 2> "$OUT/run/$tag.err"; then rc=0
    else rc="${PIPESTATUS[1]}"; fi
  else
    $r "$img" < "$in" > "$OUT/run/$tag.out" 2> "$OUT/run/$tag.err" || rc=$?
  fi
  echo "$rc" > "$OUT/run/$tag.rc"
}
same() {  # TAG1 TAG2: the outputs and exit statuses agree
  cmp -s "$OUT/run/$1.out" "$OUT/run/$2.out" && cmp -s "$OUT/run/$1.err" "$OUT/run/$2.err" &&
    cmp -s "$OUT/run/$1.rc" "$OUT/run/$2.rc"
}
# the reference of a program and input is the gcc -O2 x64 image run from a file
check_input() {  # PROG INPUT [slow]
  local p="$1" in="$2" slow="${3:-}" b ref img a k
  b="$(basename "$in" .in)"
  run x64 "$OUT/c/$p.x64.O2" "$in" "$b.ref"
  [ -s "$OUT/run/$b.ref.out" ] || [ -s "$OUT/run/$b.ref.err" ] || { echo "bench: $p < $b: the reference wrote nothing"; fail=1; }
  for a in $ARCHS; do
    for k in mp O1 O2; do
      if [ "$k" = mp ]; then img="$OUT/mp/$p.$a"; else img="$OUT/c/$p.$a.$k"; fi
      run "$a" "$img" "$in" "$b.$a.$k${slow:+.slow}" $slow
      same "$b.ref" "$b.$a.$k${slow:+.slow}" || { echo "bench: $p < $b: $a $k${slow:+ (one byte at a time)} differs from the reference"; fail=1; }
    done
  done
}

if [ "$mode" = --selftest ]; then
  # a C image with a seeded bug must be rejected by the comparison, and the right one accepted
  cc_for x64 O1 "$OUT/c/upper.x64.bad" bench/c/upper.c -DBENCH_WRONG
  in=bench/corpus/upper.in
  run x64 "$OUT/mp/upper.x64" "$in" selftest.mp
  run x64 "$OUT/c/upper.x64.O1" "$in" selftest.good
  run x64 "$OUT/c/upper.x64.bad" "$in" selftest.bad
  same selftest.mp selftest.good || { echo "bench selftest: the right C output differs from Millipede's"; exit 1; }
  if same selftest.mp selftest.bad; then echo "bench selftest: a wrong C output was accepted"; exit 1; fi
  echo "bench selftest: ok (the seeded bug is rejected)"
  exit 0
fi

for p in $PROGS; do
  check_input "$p" "$(bench_in "$p")"
  for in in $(extra_ins "$p"); do check_input "$p" "$in"; done
  for in in $(slow_in "$p"); do check_input "$p" "$in" slow; done
done
if [ "$fail" != 0 ]; then echo "bench: outputs differ"; exit 1; fi
echo "bench: outputs identical on every input, image and target"
echo

# ---- measuring
count() {  # ARCH IMG INPUT -> executed instructions
  local a="$1" img="$2" in="$3" fifo="$OUT/cnt/fifo" res="$OUT/cnt/n"
  rm -f "$fifo"; mkfifo "$fifo"
  grep -c '^Trace' "$fifo" > "$res" &
  local g=$!
  $(qemu_for "$a") -one-insn-per-tb -d exec,nochain -D "$fifo" "$img" < "$in" > /dev/null 2>&1 || true
  wait "$g" || true
  cat "$res"
}
wall() {  # IMG INPUT -> mean milliseconds
  hyperfine -N --warmup 3 --runs 30 --input "$2" --export-json "$OUT/cnt/h.json" -- "$1" >/dev/null 2>&1 || true
  python3 -c 'import json,sys; print("%.3f" % (json.load(open(sys.argv[1]))["results"][0]["mean"]*1000))' "$OUT/cnt/h.json" 2>/dev/null || echo -
}
TSV="$OUT/results.tsv"; : > "$TSV"
for p in $PROGS; do
  for row in $(row_names "$p"); do
    in="$(row_in "$row")"
    for a in $ARCHS; do
      for k in mp O1 O2; do
        if [ "$k" = mp ]; then
          img="$OUT/mp/$p.$a"
          size="$(python3 bench/report.py code "$img" "$a")"
          stack="$(python3 bench/report.py mpstack "$img.ledger.txt")"
        else
          img="$OUT/c/$p.$a.$k"
          size="$(python3 bench/report.py text "$img")"
          if [ "$a" = rv64 ]; then stack=-; else stack="$(python3 bench/report.py cstack "$img-$p.ci")"; fi
        fi
        n="$(count "$a" "$img" "$in")"
        w=-; if [ "$a" = x64 ]; then w="$(wall "$img" "$in")"; fi
        printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$row" "$a" "$k" "$n" "$size" "$stack" "$w" >> "$TSV"
      done
    done
  done
done
python3 bench/report.py table "$TSV"
