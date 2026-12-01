#!/usr/bin/env bash
# Checks that the code generators outside the x64 gate still emit working code, without the
# MillipedeOther library. `mpc` compiles the registered programs exit42, hello, sum and ticks for
# x64 Linux, arm64 Linux and RV64 Linux; each arm64 and RV64 image runs under qemu and must give
# the standard output and exit status of the x64 image of the same program. `mpc` also compiles
# the program hello for `x64-windows` and `arm64-macos`, which cannot run here, and each must give
# a file that starts with the magic bytes of a PE file ("MZ") or of a 64-bit Mach-O file.
# `--selftest` flips one byte in the code of the arm64 image and of the RV64 image of `sum` and
# requires the comparison with x64 to fail for both.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
mp_build mpc >/dev/null
scripts/check/units.sh >/dev/null
MPC=.lake/build/bin/mpc
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
fail=0
progs=(exit42 hello sum ticks)
declare -A RUNNER=([x64-linux]="$RUN_X64" [arm64-linux]="$RUN_A64" [rv64-linux]="$QEMU_RV64")
for t in x64-linux arm64-linux rv64-linux; do
  for p in "${progs[@]}"; do
    "$MPC" --target "$t" "$p" -o "$tmp/$p.$t" >/dev/null || { echo "tier2-smoke: $p for $t: refused"; fail=1; }
  done
done
# run_image PROGRAM TARGET runs an image and leaves its output and exit status in $tmp/PROGRAM.TARGET.{out,rc}
run_image() {
  local rc=0
  # the runner is a command prefix, expanded unquoted
  { ${RUNNER[$2]} "$tmp/$1.$2" > "$tmp/$1.$2.out" || rc=$?; } 2>/dev/null
  echo "$rc" > "$tmp/$1.$2.rc"
}
# agree PROGRAM TARGET runs an image and succeeds if its output and exit status equal those of the x64 image
agree() {
  run_image "$1" "$2"
  cmp -s "$tmp/$1.$2.out" "$tmp/$1.x64-linux.out" && cmp -s "$tmp/$1.$2.rc" "$tmp/$1.x64-linux.rc"
}
for p in "${progs[@]}"; do run_image "$p" x64-linux; done
for t in arm64-linux rv64-linux; do
  for p in "${progs[@]}"; do
    agree "$p" "$t" || { echo "tier2-smoke: $p for $t: output or exit status differs from x64 (exit $(cat "$tmp/$p.$t.rc") against $(cat "$tmp/$p.x64-linux.rc"))"; fail=1; }
  done
done
"$MPC" --target x64-windows hello -o "$tmp/hello.exe" >/dev/null || { echo "tier2-smoke: hello for x64-windows: refused"; fail=1; }
[ "$(head -c 2 "$tmp/hello.exe" 2>/dev/null)" = MZ ] || { echo "tier2-smoke: the x64-windows image is not a PE file"; fail=1; }
"$MPC" --target arm64-macos hello -o "$tmp/hello.macho" >/dev/null || { echo "tier2-smoke: hello for arm64-macos: refused"; fail=1; }
[ "$(head -c 4 "$tmp/hello.macho" 2>/dev/null | xxd -p)" = cffaedfe ] || { echo "tier2-smoke: the arm64-macos image is not a 64-bit Mach-O file"; fail=1; }
if [ "${1:-}" = "--selftest" ]; then
  # `sum` computes its exit status in a loop, so flipping a byte of its code must change the run
  # unless the byte is padding; the script tries a few offsets
  for t in arm64-linux rv64-linux; do
    size=$(stat -c %s "$tmp/sum.$t")
    good="$tmp/sum.$t.good"
    cp "$tmp/sum.$t" "$good"
    caught=0
    for k in 0 4 8 12 16 20 24 28; do
      off=$((size / 2 + k))
      cp "$good" "$tmp/sum.$t"
      byte=$(od -An -tu1 -j "$off" -N1 "$good" | tr -d ' ')
      printf "$(printf '\\%03o' $((byte ^ 85)))" | dd of="$tmp/sum.$t" bs=1 seek="$off" conv=notrunc status=none
      if ! agree sum "$t"; then caught=1; break; fi
    done
    [ "$caught" = 1 ] || { echo "tier2-smoke: selftest: a corrupted $t image was accepted"; fail=1; }
  done
  [ "$fail" = 0 ] && echo "tier2-smoke: selftest OK"
fi
[ "$fail" = 0 ] && echo "tier2-smoke: OK (${#progs[@]} programs on arm64 and RV64 Linux agree with x64; PE and Mach-O files written)"
exit "$fail"
