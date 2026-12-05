#!/usr/bin/env bash
# Module compilation for arm64 Linux. scripts/check/units.sh builds the registered programs exit42,
# hello, sum and ticks as one module each for x64 and arm64 Linux, and each arm64 image runs under
# qemu-aarch64 and must give the standard output and exit status of the x64 image. The
# three-module program of Tests/Sep/ is written as module units by `#mp_emit_modules`, compiled
# and linked by scripts/check/modules.sh for both targets, and both images must exit with 39. The
# disassembly of every arm64 image must push a frame record (`mov x29, sp`) once per function
# entry and pop it before every `ret`.
# `--selftest` flips one byte in the code of the arm64 image of `sum` and requires the comparison
# with x64 to fail, and requires the frame-record check to fail on an image whose `mov x29, sp` is
# replaced by a `nop`.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
mp_build mpc Tests.Sep.C >/dev/null
scripts/check/units.sh >/dev/null
MPC=.lake/build/bin/mpc
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
fail=0
progs=(exit42 hello sum ticks)
for p in "${progs[@]}"; do
  for t in x64-linux arm64-linux; do
    src=".lake/images/$p"; [ "$t" = x64-linux ] || src="$src.$t"
    cp "$src" "$tmp/$p.$t" || { echo "a64-modules: $p for $t: no image"; fail=1; }
  done
done
# run_image IMAGE RUNNER leaves the image's output and exit status in IMAGE.out and IMAGE.rc
run_image() {
  local rc=0
  # the runner is a command prefix, expanded unquoted
  { $2 "$1" > "$1.out" </dev/null || rc=$?; } 2>/dev/null
  echo "$rc" > "$1.rc"
}
# agree PROGRAM succeeds if the arm64 image's output and exit status equal those of the x64 image
agree() {
  run_image "$tmp/$1.arm64-linux" "$RUN_A64"
  cmp -s "$tmp/$1.arm64-linux.out" "$tmp/$1.x64-linux.out" && cmp -s "$tmp/$1.arm64-linux.rc" "$tmp/$1.x64-linux.rc"
}
# frames IMAGE succeeds if the image's code has a frame-record push per function and a pop before each ret
frames() {
  "$OBJDUMP_A64" -D -b binary -maarch64 "$1" > "$1.dis" 2>/dev/null
  local push ret pop
  push=$(grep -c 'mov	x29, sp' "$1.dis" || true)
  ret=$(grep -c $'\tret$' "$1.dis" || true)
  pop=$(grep -B2 $'\tret$' "$1.dis" | grep -c 'ldr	x30, \[sp, #8\]' || true)
  [ "$push" -ge 1 ] && [ "$pop" = "$ret" ] && [ "$push" -ge "$ret" ]
}
for p in "${progs[@]}"; do
  [ -f "$tmp/$p.arm64-linux" ] || continue
  run_image "$tmp/$p.x64-linux" "$RUN_X64"
  agree "$p" || { echo "a64-modules: $p: output or exit status differs from x64 (exit $(cat "$tmp/$p.arm64-linux.rc") against $(cat "$tmp/$p.x64-linux.rc"))"; fail=1; }
  frames "$tmp/$p.arm64-linux" || { echo "a64-modules: $p: a function without a frame record"; fail=1; }
done
# the three-module program of Tests/Sep, compiled module by module
lp="$(lake env printenv LEAN_PATH)"
cat > "$tmp/emit.lean" <<EOF
import Tests.Sep.C
#mp_emit_modules Millipede.Tests.Sep.C.prog "$tmp/units"
EOF
LEAN_PATH="$lp" lake env lean "$tmp/emit.lean" > "$tmp/emit.log" || { cat "$tmp/emit.log"; echo "a64-modules: the frontend refused Tests.Sep.C"; exit 1; }
for t in x64-linux arm64-linux; do
  scripts/check/modules.sh --target "$t" "$tmp/units" "$tmp/build" "$tmp/sep.$t" > "$tmp/sep-$t.log" ||
    { cat "$tmp/sep-$t.log"; echo "a64-modules: Tests.Sep for $t: refused"; fail=1; continue; }
done
run_image "$tmp/sep.x64-linux" "$RUN_X64"
run_image "$tmp/sep.arm64-linux" "$RUN_A64"
for t in x64-linux arm64-linux; do
  [ "$(cat "$tmp/sep.$t.rc")" = 39 ] || { echo "a64-modules: Tests.Sep for $t exits with $(cat "$tmp/sep.$t.rc"), expected 39"; fail=1; }
done
if [ "${1:-}" = "--selftest" ]; then
  # `sum` computes its exit status in a loop, so flipping a byte of its code must change the run
  # unless the byte is padding; the script tries a few offsets
  size=$(stat -c %s "$tmp/sum.arm64-linux")
  cp "$tmp/sum.arm64-linux" "$tmp/sum.good"
  caught=0
  for k in 0 4 8 12 16 20 24 28; do
    off=$((size / 2 + k))
    cp "$tmp/sum.good" "$tmp/sum.arm64-linux"
    byte=$(od -An -tu1 -j "$off" -N1 "$tmp/sum.good" | tr -d ' ')
    printf "$(printf '\\%03o' $((byte ^ 85)))" | dd of="$tmp/sum.arm64-linux" bs=1 seek="$off" conv=notrunc status=none
    if ! agree sum; then caught=1; break; fi
  done
  [ "$caught" = 1 ] || { echo "a64-modules: selftest: a corrupted arm64 image was accepted"; fail=1; }
  # `mov x29, sp` is the word fd 03 00 91; a nop is 1f 20 03 d5
  cp "$tmp/sum.good" "$tmp/sum.nofp"
  sed -i 's/\xfd\x03\x00\x91/\x1f\x20\x03\xd5/g' "$tmp/sum.nofp"
  if frames "$tmp/sum.nofp"; then echo "a64-modules: selftest: an image without frame records was accepted"; fail=1; fi
  [ "$fail" = 0 ] && echo "a64-modules: selftest OK"
fi
[ "$fail" = 0 ] && echo "a64-modules: OK (${#progs[@]} programs as one module and Tests.Sep as three modules on arm64 Linux agree with x64)"
exit "$fail"
