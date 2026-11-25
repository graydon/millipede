#!/usr/bin/env bash
# Checks the two arm64 macOS targets against LLVM's tools and the independent checker
# scripts/macho.py: NAME.macho of the target that makes system calls with `svc #0x80`
# (Millipede/Target/A64/MacOS.lean), and NAME.lib.macho of the target that calls libSystem through
# the GOT (Millipede/Target/A64/MacLib.lean). This machine is not a Mac, so nothing here runs an
# image; scripts/macos-run.sh runs them on an arm64 Mac.
#  1. Tests/Platforms.lean `emit` compiles every program of the registry, `status` and `badfd` for
#     every target, and writes the Mach-O loader model's description of each macOS image.
#  2. scripts/macho.py, which rebuilds the code signature byte for byte and decodes the bind
#     opcodes, gives that description for each image, and so do llvm-readobj, llvm-otool and
#     llvm-objdump --macho --bind, which read it without a warning; for NAME.lib.macho the bind
#     table lists the four GOT slots bound to libSystem.
#  3. llvm-objdump disassembles each image: the entry point holds the start sequence, 31 `mov` of
#     zero and `cmn x0, #0x1` before a `b`. In NAME.macho the routine `mp_mac_sys` is the
#     instructions of `A64.Mac.sysFn`, the only `svc` instructions are the routine's two
#     `svc #0x80`, and every other call of the system is a `bl` to the routine. NAME.lib.macho has
#     no `svc` at all, and its routine calls through the GOT with `ret x16`.
#  4. `model mac` and `model maclib`: under the Lean models, the trace of each macOS image is that
#     of the arm64 Linux image of the same program.
#  5. The expected output of each program on a fixed input is that of its arm64 Linux image
#     NAME.a64.elf, run here, and is written to NAME.expect for scripts/macos-run.sh. With
#     MACOS_OUT=<dir>, the images, the input, the expectations, two corrupted files that dyld
#     must refuse and scripts/macos-run.sh are copied to <dir> to be run on a Mac. The corrupted
#     files are hello.lib.macho with its bind opcodes changed to bind into `__TEXT`, and with
#     `_write` renamed, each re-signed; the checker and the Lean loader model refuse both.
# ld64.lld does not apply to these images, which are linked by Millipede's own linker; the shape of
# the file is compared with ld64.lld's by scripts/macho-check.sh.
# With --selftest, the seeded bugs of Tests/Platforms.lean (`macBugs` and `macLibBugs`) must each
# change some trace under the model or be refused by it, the image without the start sequence must
# fail the check of 3, an image whose routine makes `svc #0` instead of `svc #0x80` must be refused
# by the checker, and once re-signed must fail the check of 3, and a re-signed NAME.lib.macho with
# one instruction replaced by `svc #0` must fail the check of 3.
# Exit status 0 means every check passed, or that one of the tools is missing, which is reported.
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/host.sh
selftest=0
[ "${1:-}" = --selftest ] && selftest=1

for t in llvm-readobj llvm-objdump llvm-otool-19 python3; do
  command -v "$t" >/dev/null || { echo "macos-check: SKIPPED: $t not installed"; exit 0; }
done
lake build Tests.Platforms >/dev/null

work=$(mktemp -d)
src=$(mktemp -d)
trap 'rm -rf "$work" "$src"' EXIT
fail=0
note() { echo "macos-check: $*"; }
bad() { echo "macos-check: FAIL: $*"; fail=1; }

cat > "$src/Plat.lean" <<'LEAN'
import Tests.Platforms
def main (args : List String) : IO UInt32 := Millipede.Tests.Platforms.main args
LEAN
plat() { lake env lean --run "$src/Plat.lean" "$@"; }
py() { python3 -I scripts/macho.py "$@"; }

plat emit "$work" || bad "the emitter failed"
printf 'abc\ndefgh\nxyz' > "$work/input"
progs=$(cd "$work" && ls *.a64.elf | sed 's/\.a64\.elf$//')

# startcheck FILE DISASSEMBLY -> "" when the entry holds the start sequence, else what is wrong
startcheck() {
  local f=$1 dis=$2 ot entry start text seq want
  ot=$(llvm-otool-19 -l "$f")
  entry=$(awk '/entryoff/{print $2}' <<<"$ot")
  text=$(awk '/segname __TEXT/{getline; print $2; exit}' <<<"$ot")
  start=$(printf '%x' $((text + entry)))
  seq=$(awk -v a="$start:" '$1 == a {on = 1} on && n < 33 {print $2, $3, $4; n++}' <<<"$dis")
  want="$(for k in $(seq 0 30); do echo "mov x$k, #0x0"; done)
cmn x0, #0x1
b 0x"
  [ "$(sed 's/ *;.*//; s/ *<.*>$//; s/^b 0x[0-9a-f]*$/b 0x/' <<<"$seq")" = "$want" ] || echo " entry does not hold the start sequence;"
}

# check3 FILE -> "" when the disassembly of NAME.macho is right, else what is wrong
check3() {
  local f=$1 dis rt why=""
  dis=$(llvm-objdump -d --no-show-raw-insn "$f" 2>&1) || { echo "llvm-objdump failed"; return; }
  why=$(startcheck "$f" "$dis")
  rt=$(awk '$2 == "cmp" && $3 == "x8," && $4 == "#0x5d" {on = 1} on && n < 12 {print $2, $3, $4, $5; n++}' <<<"$dis" \
    | sed 's/ *;.*//; s/ 0x[0-9a-f]* <.*//; s/ *$//')
  want="cmp x8, #0x5d
b.eq
sub x16, x8, #0x3c
mov x17, x1
svc #0x80
b.lo
neg x0, x0
mov x1, x17
ret
mov x16, #0x1
svc #0x80
b"
  [ "$rt" = "$want" ] || why="$why the routine is not mp_mac_sys;"
  local svcs
  svcs=$(awk '$2 == "svc" {print $3}' <<<"$dis" | tr '\n' ' ')
  [ "$svcs" = "#0x80 #0x80 " ] || why="$why svc instructions '$svcs';"
  # the routine is called
  local rta
  rta=$(awk '$2 == "cmp" && $3 == "x8," && $4 == "#0x5d" {sub(":", "", $1); print $1; exit}' <<<"$dis")
  awk -v r="0x$rta" '$2 == "bl" && $3 == r' <<<"$dis" | grep -q . || why="$why no call of the routine;"
  echo "$why"
}

# check3lib FILE -> "" when the disassembly of NAME.lib.macho is right, else what is wrong
check3lib() {
  local f=$1 dis why=""
  dis=$(llvm-objdump -d --no-show-raw-insn "$f" 2>&1) || { echo "llvm-objdump failed"; return; }
  why=$(startcheck "$f" "$dis")
  local svcs
  svcs=$(awk '$2 == "svc"' <<<"$dis" | wc -l)
  [ "$svcs" = 0 ] || why="$why $svcs svc instructions;"
  awk '$2 == "ret" && $3 == "x16"' <<<"$dis" | grep -q . || why="$why no call through the GOT;"
  awk '$2 == "bl"' <<<"$dis" | grep -q . || why="$why no call of the routine;"
  echo "$why"
}

for p in $progs; do
  f="$work/$p.macho"
  m="$work/$p.macho.model"
  d=$(py describe "$f")
  [ "$d" = "$(cat "$m")" ] || bad "$p.macho: the independent checker gives '$d', the model '$(cat "$m")'"
  ro=$(llvm-readobj --all --macho-segment "$f" 2>&1) || bad "$p.macho: llvm-readobj failed"
  grep -qi 'warning\|error\|invalid\|truncated' <<<"$ro" && bad "$p.macho: llvm-readobj complains"
  for pat in 'Format: Mach-O arm64' 'FileType: Executable' 'MH_PIE'; do
    grep -q "$pat" <<<"$ro" || bad "$p.macho: llvm-readobj output lacks '$pat'"
  done
  r=$(py tools "$ro" "$(llvm-otool-19 -l "$f" 2>&1)" "$(llvm-objdump --macho --bind "$f" 2>&1)")
  [ "$r" = "$(cat "$m")" ] || bad "$p.macho: llvm-readobj and llvm-otool give '$r'"
  why=$(check3 "$f")
  [ -z "$why" ] || bad "$p.macho:$why"
  f="$work/$p.lib.macho"
  m="$work/$p.lib.macho.model"
  d=$(py describe "$f")
  [ "$d" = "$(cat "$m")" ] || bad "$p.lib.macho: the independent checker gives '$d', the model '$(cat "$m")'"
  ro=$(llvm-readobj --all --macho-segment "$f" 2>&1) || bad "$p.lib.macho: llvm-readobj failed"
  grep -qi 'warning\|error\|invalid\|truncated' <<<"$ro" && bad "$p.lib.macho: llvm-readobj complains"
  r=$(py tools "$ro" "$(llvm-otool-19 -l "$f" 2>&1)" "$(llvm-objdump --macho --bind "$f" 2>&1)")
  [ "$r" = "$(cat "$m")" ] || bad "$p.lib.macho: llvm-readobj, llvm-otool and llvm-objdump --bind give '$r'"
  why=$(check3lib "$f")
  [ -z "$why" ] || bad "$p.lib.macho:$why"
  chmod +x "$work/$p.a64.elf"
  rc=0; timeout 60 $RUN_A64 "$work/$p.a64.elf" < "$work/input" > "$work/$p.out" 2>/dev/null || rc=$?
  echo "$rc|$(od -An -tx1 "$work/$p.out" | tr -d ' \n')" > "$work/$p.expect"
  [ "$rc" != 1 ] || ! grep -q 'Error while loading' "$work/$p.out" 2>/dev/null \
    || bad "$p.a64.elf: qemu refused the arm64 Linux image, so $p.expect is not its output"
done
note "$(wc -w <<<"$progs") programs, two images each: the checker (signature rebuilt, bind opcodes decoded) and llvm-readobj/llvm-otool/llvm-objdump --bind agree with the loader model, llvm-objdump shows the start sequence, the routine, no other svc in NAME.macho and no svc in NAME.lib.macho"

# files that dyld must refuse: a bind into __TEXT, and a symbol libSystem does not export
python3 -I - "$work/hello.lib.macho" "$work/bad-bind-text.lib.macho" "$work/bad-symbol.lib.macho" <<'PY'
import struct, sys
b = open(sys.argv[1], 'rb').read()
off = 32
for _ in range(struct.unpack_from('<I', b, 16)[0]):
    cmd, size = struct.unpack_from('<2I', b, off)
    if cmd == 0x80000022:
        bind = struct.unpack_from('<I', b, off + 16)[0]
    off += size
assert b[bind + 2] & 0xf0 == 0x70
open(sys.argv[2], 'wb').write(b[:bind + 2] + bytes([0x71]) + b[bind + 3:])
i = b.index(b'_write\0', bind)
open(sys.argv[3], 'wb').write(b[:i] + b'_wrxte\0' + b[i + 7:])
PY
for n in bind-text symbol; do
  py resign "$work/bad-$n.lib.macho"
  case $(py describe "$work/bad-$n.lib.macho") in
    refused*) note "bad-$n.lib.macho is refused by the checker ($(py describe "$work/bad-$n.lib.macho" | sed 's/refused: //'))" ;;
    *) bad "bad-$n.lib.macho passes the checker" ;;
  esac
done

# the model: the trace of each macOS image is that of the arm64 Linux image
if [ "$selftest" = 0 ]; then
  for t in mac maclib; do
    if plat model $t > "$work/model.log"; then note "the Lean models ($t): every macOS trace is the arm64 Linux trace ($(grep -c '^same' "$work/model.log") programs)"
    else cat "$work/model.log"; bad "the Lean models disagree ($t)"; fi
  done
fi

if [ -n "${MACOS_OUT:-}" ]; then
  mkdir -p "$MACOS_OUT"
  for p in $progs; do cp "$work/$p.macho" "$work/$p.lib.macho" "$work/$p.expect" "$MACOS_OUT"/; done
  cp "$work/bad-bind-text.lib.macho" "$work/bad-symbol.lib.macho" "$MACOS_OUT"/
  cp "$work/input" scripts/macos-run.sh "$MACOS_OUT"/
  note "copied the images, their expected outputs, the files dyld must refuse and macos-run.sh to $MACOS_OUT"
fi

if [ "$selftest" = 1 ]; then
  for t in mac maclib; do
    if plat selftest $t > "$work/self.log"; then note "the model catches every seeded bug ($t):"; sed 's/^/  /' "$work/self.log"
    else cat "$work/self.log"; bad "a seeded bug passes the model ($t)"; fi
  done
  python3 -I - "$work/hello.lib.macho" "$work/svc-hello.lib.macho" <<'PY'
import sys
b = open(sys.argv[1], 'rb').read()
ret16 = bytes.fromhex('00025fd6')
i = b.index(ret16)
open(sys.argv[2], 'wb').write(b[:i] + bytes.fromhex('010000d4') + b[i + 4:])
PY
  py resign "$work/svc-hello.lib.macho"
  why=$(check3lib "$work/svc-hello.lib.macho")
  [ -n "$why" ] && note "a re-signed lib image with svc #0 for a ret x16 fails the disassembly check:$why" \
    || bad "a lib image with an svc passes the disassembly check"
  why=$(check3 "$work/start-hello.macho")
  [ -n "$why" ] && note "an image without the start sequence fails the disassembly check:$why" \
    || bad "an image without the start sequence passes the disassembly check"
  python3 -I - "$work/hello.macho" "$work/svc0-hello.macho" <<'PY'
import sys
b = open(sys.argv[1], 'rb').read()
svc80, svc0 = bytes.fromhex('011000d4'), bytes.fromhex('010000d4')
i = b.index(svc80)
open(sys.argv[2], 'wb').write(b[:i] + svc0 + b[i + 4:])
PY
  case $(py describe "$work/svc0-hello.macho") in
    refused*) note "an image patched to svc #0 is refused by the checker (signature)" ;;
    *) bad "an image patched to svc #0 passes the checker" ;;
  esac
  py resign "$work/svc0-hello.macho"
  why=$(check3 "$work/svc0-hello.macho")
  [ -n "$why" ] && note "re-signed, it fails the disassembly check:$why" \
    || bad "the re-signed image with svc #0 passes the disassembly check"
fi

[ "$fail" = 0 ] && note "OK"
exit "$fail"
