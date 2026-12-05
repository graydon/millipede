#!/usr/bin/env bash
# Checks the Mach-O writer, the loader model and SHA-256 against tools. This machine is not a
# Mac, so nothing here runs a file; doc/phases/p5-macho.md says how to run one on a Mac.
#  1. SHA-256: the Lean function hashes files of 0 to 70000 bytes exactly as sha256sum does.
#  2. Tests/MachO.lean `emit` writes hello, two and three (.macho), threelib, which is three with
#     the GOT and bind opcodes of the four libSystem imports, the loader model's description of
#     each (.model) and the corruptions; every good file must load and every corruption must
#     be refused by the model.
#  3. An independent checker, written in Python from Apple's headers (mach-o/loader.h and the
#     code-signing blob layout), parses each good file, checks the platform rules (arm64
#     MH_EXECUTE, PIE, __PAGEZERO, dyld, libSystem, LC_MAIN, W^X, page alignment, no overlap),
#     rebuilds the ad-hoc signature from scratch and requires it byte-identical, recomputing every
#     page hash with hashlib, and decodes the bind opcodes; its description of the segments, entry
#     point, stack, GOT and imports must equal the model's. It must reject every corruption.
#  4. llvm-readobj --all and llvm-otool -l read each good file without complaint, and their
#     segments, protections, entry offset and stack size give the model's description;
#     llvm-objdump -d disassembles the code to the expected instructions, and for threelib
#     llvm-objdump --macho --bind lists the four GOT slots, in order, bound to libSystem.
#  5. The same programs, assembled by llvm-mc and linked by ld64.lld-19 (with a TAPI stub of
#     libSystem), have the same header, the same sequence of load commands, the same dyld and
#     libSystem paths, platform, __PAGEZERO, stack size and signature parameters, and the same
#     instructions (byte-identical code for hello). For threelib, linked by ld64.lld with
#     -no_fixup_chains from three and loads of the four imports' GOT slots, the shape is the same,
#     __DATA_CONST has the same protections, flags and __got alignment, and the bind table lists
#     the same symbols, library and type.
# With --selftest, seeded bugs must each be caught: a SHA-256 with one round constant wrong;
# files that were corrupted and then re-signed, so that only the model's rules or the comparison
# with the expected description can catch them (W+X data, a section of initialiser pointers, a
# segment moved by a page, an entry point moved by one instruction, a smaller stack, platform
# iOS); a signature whose identifier differs from the one the writer uses; and a writer that
# hashes the last, partial page of the file padded with zeros.
# Exit status 0 means every check passed.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
selftest=0
[ "${1:-}" = "--selftest" ] && selftest=1

mp_build Tests.MachO >/dev/null

work=$(mktemp -d)
src=$(mktemp -d)
trap 'rm -rf "$work" "$src"' EXIT
fail=0
note() { echo "macho-check: $*"; }
bad() { echo "macho-check: FAIL: $*"; fail=1; }

cat > "$src/MachOEmit.lean" <<'LEAN'
import Tests.MachO
open Millipede Millipede.MachO
def main (args : List String) : IO UInt32 := do
  match args with
  | "hash" :: fs => Tests.hashFiles fs; return 0
  | "parse" :: fs =>
    for f in fs do
      let b ← IO.FS.readBinFile f
      match parse Tests.cfg 14 Tests.top b.toList with
      | some img => IO.FS.writeFile (f ++ ".lean-model") (Tests.describe img)
      | none => IO.FS.writeFile (f ++ ".lean-model") "refused\n"
    return 0
  | dir :: _ => Tests.emit dir
  | [] => return 1
LEAN
emit() { mp_lean --run "$src/MachOEmit.lean" "$@"; }

# The independent checker is scripts/targets/macho.py.
py() { python3 -I scripts/targets/macho.py "$@"; }

# 1. SHA-256 against sha256sum
python3 -I - "$work" <<'PY'
import sys
for n in [0, 1, 3, 55, 56, 63, 64, 65, 119, 120, 128, 4095, 4096, 4097, 70000]:
    open('%s/sha-%d.bin' % (sys.argv[1], n), 'wb').write(bytes((i * 131 + n) % 256 for i in range(n)))
PY
shafiles=("$work"/sha-*.bin)
leansha=$(emit hash "${shafiles[@]}")
refsha=$(sha256sum "${shafiles[@]}")
if [ "$leansha" = "$refsha" ]; then note "SHA-256 agrees with sha256sum on ${#shafiles[@]} inputs"
else bad "SHA-256 differs from sha256sum"; diff <(echo "$leansha") <(echo "$refsha") || true; fi

# 2. the writer and the loader model
if ! emit "$work"; then bad "Lean loader model gave unexpected verdicts"; fi

# 3 and 4: the independent checker and the LLVM tools
readobj_describe() {  # file -> the description from llvm-readobj, llvm-otool and llvm-objdump
  python3 -I scripts/targets/macho.py tools "$(llvm-readobj --all --macho-segment "$1" 2>&1)" \
    "$(llvm-otool-19 -l "$1" 2>&1)" "$(llvm-objdump --macho --bind "$1" 2>&1)"
}
declare -A insns=(
  [hello]="mov mov svc"
  [two]="mov adrp add mov mov svc mov mov svc"
  [three]="mov adrp add mov mov svc adrp add ldr add str ldr mov svc"
  [threelib]="mov adrp add mov mov svc adrp add ldr add str ldr mov svc")
for f in hello two three threelib; do
  m="$work/$f.model"
  [ -s "$m" ] || { bad "$f: no model description"; continue; }
  d=$(py describe "$work/$f.macho")
  if [ "$d" = "$(cat "$m")" ]; then note "$f: independent checker agrees with the model (signature rebuilt byte-identical)"
  else bad "$f: independent checker: $d"; fi
  ro=$(llvm-readobj --all --macho-segment "$work/$f.macho" 2>&1) || bad "$f: llvm-readobj failed"
  if grep -qi 'warning\|error\|invalid\|truncated' <<<"$ro"; then bad "$f: llvm-readobj complains"; fi
  for pat in 'Format: Mach-O arm64' 'FileType: Executable' 'MH_PIE' 'Name: __PAGEZERO' 'Name: __LINKEDIT'; do
    grep -q "$pat" <<<"$ro" || bad "$f: llvm-readobj output lacks '$pat'"
  done
  r=$(readobj_describe "$work/$f.macho")
  if [ "$r" = "$(cat "$m")" ]; then note "$f: llvm-readobj and llvm-otool agree with the model"
  else bad "$f: llvm-readobj/otool give"; echo "$r"; echo "model:"; cat "$m"; fi
  dis=$(llvm-objdump -d --no-show-raw-insn "$work/$f.macho" 2>&1)
  got=$(awk '/^ *[0-9a-f]+:/{print $2}' <<<"$dis" | tr '\n' ' ' | sed 's/ $//')
  if [ "$got" = "${insns[$f]}" ]; then note "$f: llvm-objdump disassembles: $got"
  else bad "$f: llvm-objdump gives '$got', expected '${insns[$f]}'"; fi
done
for b in "$work"/bad-*.macho; do
  v=$(py describe "$b")
  case $v in refused*) ;; *) bad "$(basename "$b"): the independent checker accepts it" ;; esac
done
note "the independent checker rejects all $(ls "$work"/bad-*.macho | wc -l) corruptions"

# 5. ld64.lld references
cat > "$work/libSystem.tbd" <<'TBD'
--- !tapi-tbd
tbd-version:     4
targets:         [ arm64-macos ]
install-name:    '/usr/lib/libSystem.B.dylib'
current-version: 1319
exports:
  - targets:         [ arm64-macos ]
    symbols:         [ _exit, _write, _read, __exit, ___error ]
...
TBD
cat > "$work/hello.s" <<'S'
.globl _main
.p2align 2
_main:
  mov x0, #42
  mov x16, #1
  svc #0x80
S
cat > "$work/two.s" <<'S'
.globl _main
.p2align 2
_main:
  mov x0, #1
  adrp x1, msg@PAGE
  add x1, x1, msg@PAGEOFF
  mov x2, #3
  mov x16, #4
  svc #0x80
  mov x0, #7
  mov x16, #1
  svc #0x80
.section __TEXT,__const
msg: .ascii "hi\n"
S
cat > "$work/three.s" <<'S'
.globl _main
.p2align 2
_main:
  mov x0, #1
  adrp x1, msg@PAGE
  add x1, x1, msg@PAGEOFF
  mov x2, #3
  mov x16, #4
  svc #0x80
  adrp x1, d@PAGE
  add x1, x1, d@PAGEOFF
  ldr x0, [x1]
  add x3, x1, #0x1000
  str x0, [x3]
  ldr x0, [x3]
  mov x16, #1
  svc #0x80
.section __TEXT,__const
msg: .ascii "hi\n"
.data
d: .quad 5
.zerofill __DATA,__bss,b,8192,3
S
# threelib: three with a load of each import's GOT slot, which ld64.lld binds by opcodes
{ cat "$work/three.s"; cat <<'S'
.text
.p2align 2
got:
  adrp x9, _write@GOTPAGE
  ldr x9, [x9, _write@GOTPAGEOFF]
  adrp x9, _read@GOTPAGE
  ldr x9, [x9, _read@GOTPAGEOFF]
  adrp x9, __exit@GOTPAGE
  ldr x9, [x9, __exit@GOTPAGEOFF]
  adrp x9, ___error@GOTPAGE
  ldr x9, [x9, ___error@GOTPAGEOFF]
S
} > "$work/threelib.s"
shape() {  # file -> header and load-command shape, from llvm-otool: the segments (name and
  # protection, sorted by name, since ld64.lld orders a renamed segment after __DATA), then the
  # header and the other commands in order
  local o
  o=$(llvm-otool-19 -hlv "$1" | awk '
    /MH_MAGIC_64/ { print "header", $2, $3, $5, $8, $9, $10, $11 }
    / cmd / && $2 != "LC_SEGMENT_64" { print "cmd", $2 }
    / cmd LC_SEGMENT_64/ { seg = 1 }
    /^  segname / && seg { name = $2 }
    /^ initprot / && seg { print "segment", name, $2; seg = 0 }
    /^ *name / { print "name", $2 }
    /^ *platform / || /^ *minos / { print $1, $2 }
    /segname __PAGEZERO/ { pz = 1 } pz && /vmsize/ { print "pagezero", $2; pz = 0 }')
  grep '^segment' <<<"$o" | sort
  grep -v '^segment' <<<"$o"
}
cdparams() {  # file -> CodeDirectory version, flags, hash size and type, page size, special slots, exec-segment flags
  python3 -I - "$1" <<'PY'
import struct, sys
b = open(sys.argv[1], 'rb').read()
ncmds = struct.unpack_from('<I', b, 16)[0]
off = 32
for _ in range(ncmds):
    cmd, size = struct.unpack_from('<2I', b, off)
    if cmd == 0x1d:
        dataoff = struct.unpack_from('<I', b, off + 8)[0]
    off += size
magic, length, count = struct.unpack_from('>3I', b, dataoff)
cd = dataoff + [struct.unpack_from('>2I', b, dataoff + 12 + 8 * i)[1] for i in range(count)
                if struct.unpack_from('>2I', b, dataoff + 12 + 8 * i)[0] == 0][0]
f = struct.unpack_from('>9I4B', b, cd)
print('superblob', hex(magic), count, 'cd', hex(f[0]), hex(f[2]), hex(f[3]), 'special', f[6],
      'hash', f[9], f[10], 'page', f[12], 'execflags', struct.unpack_from('>Q', b, cd + 80)[0])
PY
}
gotinfo() {  # file -> the protections and flags of __DATA_CONST and the alignment of __got
  llvm-otool-19 -l "$1" | awk '/segname __DATA_CONST/ && !s {s = 1; next}
    s == 1 && /maxprot|initprot|nsects|flags/ {print $1, $2}
    s == 1 && /sectname __got/ {s = 2} s == 2 && /align/ {print "got", $1, $2; exit}'
}
bindrows() {  # file -> the bind table without addresses, sorted by symbol
  llvm-objdump --macho --bind "$1" | awk '$1 == "__DATA_CONST" {print $1, $2, $4, $5, $6, $7}' | sort -k6
}
for f in hello two three threelib; do
  llvm-mc -triple=arm64-apple-macos11 -filetype=obj "$work/$f.s" -o "$work/$f.o"
  ld64.lld-19 -arch arm64 -platform_version macos 11.0 11.0 -e _main -x -no_function_starts \
    -no_data_in_code_info -no_exported_symbols -no_fixup_chains \
    -rename_section __TEXT __const __RODATA __const -segprot __RODATA r r \
    -o "$work/$f.lld" "$work/$f.o" "$work/libSystem.tbd"
  ours=$(shape "$work/$f.macho"); ref=$(shape "$work/$f.lld")
  if [ "$ours" = "$ref" ]; then note "$f: header, load commands, segment names and protections match ld64.lld ($(grep -c '^segment' <<<"$ours") segments, $(grep -c '^cmd' <<<"$ours") other commands)"
  else bad "$f: shape differs from ld64.lld"; diff <(echo "$ours") <(echo "$ref") || true; fi
  ours=$(cdparams "$work/$f.macho"); ref=$(cdparams "$work/$f.lld")
  if [ "$ours" = "$ref" ]; then note "$f: code-signature parameters match ld64.lld ($ours)"
  else bad "$f: signature parameters: ours '$ours', ld64.lld '$ref'"; fi
  if [ "$f" = threelib ]; then
    ours=$(gotinfo "$work/$f.macho"); ref=$(gotinfo "$work/$f.lld")
    if [ -n "$ours" ] && [ "$ours" = "$ref" ]; then note "$f: __DATA_CONST and __got match ld64.lld ($(tr '\n' ' ' <<<"$ours"))"
    else bad "$f: __DATA_CONST differs from ld64.lld"; diff <(echo "$ours") <(echo "$ref") || true; fi
    ours=$(bindrows "$work/$f.macho"); ref=$(bindrows "$work/$f.lld")
    if [ "$(wc -l <<<"$ours")" = 4 ] && [ "$ours" = "$ref" ]; then note "$f: the bind table matches ld64.lld's (4 slots bound to libSystem)"
    else bad "$f: the bind table differs from ld64.lld's"; diff <(echo "$ours") <(echo "$ref") || true; fi
    continue
  fi
  ours=$(llvm-objdump -d --no-show-raw-insn "$work/$f.macho" | awk '/^ *[0-9a-f]+:/{print $2}')
  ref=$(llvm-objdump -d --no-show-raw-insn "$work/$f.lld" | awk '/^ *[0-9a-f]+:/{print $2}')
  [ "$ours" = "$ref" ] && note "$f: same instructions as ld64.lld" || bad "$f: instructions differ from ld64.lld"
done
if cmp -s <(llvm-objcopy-19 --dump-section __TEXT,__text=/dev/stdout "$work/hello.macho" 2>/dev/null) \
          <(llvm-objcopy-19 --dump-section __TEXT,__text=/dev/stdout "$work/hello.lld" 2>/dev/null) &&
   [ -n "$(llvm-objcopy-19 --dump-section __TEXT,__text=/dev/stdout "$work/hello.lld" 2>/dev/null | od -An -tx1)" ]; then
  note "hello: __text byte-identical to ld64.lld"
else bad "hello: __text differs from ld64.lld"; fi

# seeded bugs
if [ "$selftest" = 1 ]; then
  # a wrong SHA-256 round constant must make the hashes disagree with sha256sum
  sed 's/0x428a2f98/0x428a2f99/' Millipede/Object/MachO/Sha256.lean > "$src/BadSha.lean"
  cat >> "$src/BadSha.lean" <<'LEAN'
def main (fs : List String) : IO Unit := do
  for f in fs do
    let b ← IO.FS.readBinFile f
    let h := Millipede.MachO.Sha256.hash b.toList
    let d := h.map fun x => let s := Nat.toDigits 16 x.toNat; String.ofList (if s.length = 1 then '0' :: s else s)
    IO.println s!"{String.join d}  {f}"
LEAN
  cmp -s "$src/BadSha.lean" Millipede/Object/MachO/Sha256.lean && bad "the SHA-256 mutation did not apply"
  badsha=$(mp_lean --run "$src/BadSha.lean" "${shafiles[@]}")
  if [ "$badsha" != "$refsha" ]; then note "seeded bug sha-constant caught (differs from sha256sum)"
  else bad "seeded bug sha-constant NOT caught"; fi
  # a writer that hashes the last, partial page padded with zeros to 4 KiB must be refused by the
  # independent checker; the loader model shares `codeSignature` and cannot catch it
  { echo "import Millipede.Object.Elf.Write"; echo "import Millipede.Object.MachO.Sha256"
    sed -E '/^(module|(public )?(meta )?import .*|@\[expose\] public section)$/d' Millipede/Object/MachO/Format.lean |
      sed 's/Sha256.hash (bs.take CS_PAGE) ++/Sha256.hash (bs.take CS_PAGE ++ zeros (CS_PAGE - bs.length)) ++/'
    sed -E '/^(module|(public )?(meta )?import .*|@\[expose\] public section)$/d' Millipede/Object/MachO/Write.lean
    cat <<'LEAN'
open Millipede Millipede.MachO in
def main (args : List String) : IO UInt32 := do
  let code : List UInt8 := [0x40, 0x05, 0x80, 0xd2, 0x30, 0x00, 0x80, 0xd2, 0x01, 0x10, 0x00, 0xd4]
  let sg : Segment := { vaddr := 0x100004000, bytes := code, memSize := 16384, perm := Perm.rx }
  let img : Image := { segments := [sg], entry := 0x100004000, stackSize := 16384 }
  match write Config.a64Macos 14 0x7ff000000000 img with
  | .ok bs => IO.FS.writeBinFile (args.headD "") ⟨bs.toArray⟩; return 0
  | .error e => IO.eprintln e; return 1
LEAN
  } > "$src/BadSig.lean"
  grep -q 'zeros (CS_PAGE - bs.length)' "$src/BadSig.lean" || bad "the page-hash mutation did not apply"
  mp_lean --run "$src/BadSig.lean" "$work/seed-lastpage.bin"
  d=$(py describe "$work/seed-lastpage.bin")
  case $d in
    "refused: code signature") note "seeded bug last-page-hash caught (checker: code signature)" ;;
    *) bad "seeded bug last-page-hash NOT caught: $d" ;;
  esac
  # re-signed corruptions of three.macho: header offsets as in Tests/MachO.lean
  t=$((32 + 72)); ro=$((t + 152)); da=$((ro + 152)); mn=$((da + 152 + 72 + 48 + 24 + 80 + 32 + 24 + 24))
  seeds=(
    "data-wx $((da + 56)) <I 7"
    "data-wx2 $((da + 60)) <I 7"
    "init-func $((da + 72 + 64)) <I 9"
    "rodata-moved $((ro + 24)) <Q 0x10000c000"
    "entry-moved $((mn + 8)) <Q 0x4004"
    "stack-smaller $((mn + 16)) <Q 0x84000"
    "platform-ios $((mn - 16)) <I 2")
  for s in "${seeds[@]}"; do
    read -r name off fmt val <<<"$s"
    py patch "$work/three.macho" "$work/seed-$name.macho" "$off" "$fmt" "$val"
    py resign "$work/seed-$name.macho"
  done
  py sign-ident "$work/three.macho" "$work/seed-ident.macho"
  seeded=("$work"/seed-*.macho)
  emit parse "${seeded[@]}"
  for f in "${seeded[@]}"; do
    name=$(basename "$f" .macho)
    cmp -s "$f" "$work/three.macho" && { bad "$name did not change the file"; continue; }
    how=""
    lm=$(cat "$f.lean-model")
    [ "$lm" = "refused" ] && how="model refuses"
    [ "$lm" != "refused" ] && [ "$lm" != "$(cat "$work/three.model")" ] && how="model's description changes"
    d=$(py describe "$f")
    case $d in refused*) how="$how${how:+; }checker: ${d#refused: }" ;; esac
    case $d in
      refused*) ;;
      *) [ "$(readobj_describe "$f")" != "$(cat "$work/three.model")" ] &&
           how="$how${how:+; }llvm-readobj differs from the expected description" ;;
    esac
    [ "$(shape "$f")" != "$(shape "$work/three.lld")" ] && how="$how${how:+; }shape differs from ld64.lld"
    if [ -n "$how" ]; then note "seeded bug $name caught ($how)"
    else bad "seeded bug $name NOT caught"; fi
  done
fi

if [ "$fail" = 0 ]; then echo "macho-check: OK"; else echo "macho-check: FAILED"; exit 1; fi
