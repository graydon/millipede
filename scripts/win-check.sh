#!/usr/bin/env bash
# Checks the x64 Windows target (Millipede/Target/X64/Windows.lean) against LLVM's tools, wine and
# the Lean models. There is no Windows machine here, and wine's loader accepts files that Windows
# refuses, so a run under wine shows only that the code does what it should.
#  1. Tests/Platforms.lean `emit` compiles every program of the registry and `status` for every
#     target. llvm-readobj reads each NAME.exe without a warning as an AMD64 PE32+ console program
#     that imports ExitProcess, GetStdHandle, WriteFile and ReadFile from kernel32.dll, and
#     llvm-objdump disassembles it: the code holds no `syscall`, and the entry point holds the
#     start sequence, 15 `xor` of a register with itself, `cmp rsp, 0` and a `jmp`.
#  2. Under wine each NAME.exe, given a fixed input, writes the bytes and exits with the status of
#     the x64 Linux image NAME.x64.elf on the same input.
#  3. `model win`: under the Lean models, the trace of each Windows image is that of the x64 Linux
#     image of the same program.
#  4. The differential suite's functions (a sample of $WIN_SAMPLE, by default 24), compiled for
#     x64-windows by `differential gen` with MP_TARGET=x64-windows, run under wine and print one
#     dot per case.
# With --selftest, which skips 3 and 4, the seeded bugs of Tests/Platforms.lean (`winBugs`: a call
# through the wrong import slot, a stack off 16-byte alignment at each call, the saved words in the
# shadow space) must each change some trace under the model (`selftest win`). They are also
# run under wine, where the wrong slot must change some program's behaviour; wine is lenient
# about alignment and the shadow space, so for those the script reports what wine did.
# Exit status 0 means every check passed, or that llvm-readobj or llvm-objdump is missing, which is reported.
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/host.sh
selftest=0
[ "${1:-}" = --selftest ] && selftest=1

for t in llvm-readobj llvm-objdump; do
  command -v "$t" >/dev/null || { echo "win-check: SKIPPED: $t not installed (Debian package llvm)"; exit 0; }
done
lake build Tests.Platforms differential >/dev/null

work=$(mktemp -d)
src=$(mktemp -d)
trap 'rm -rf "$work" "$src"' EXIT
fail=0
note() { echo "win-check: $*"; }
bad() { echo "win-check: FAIL: $*"; fail=1; }

cat > "$src/Plat.lean" <<'LEAN'
import Tests.Platforms
def main (args : List String) : IO UInt32 := Millipede.Tests.Platforms.main args
LEAN
plat() { lake env lean --run "$src/Plat.lean" "$@"; }

plat emit "$work" || bad "the emitter failed"
printf 'abc\ndefgh\nxyz' > "$work/input"
chmod +x "$work"/*.elf
progs=$(cd "$work" && ls *.x64.elf | sed 's/\.x64\.elf$//')

havewine=0
if ! [ -x "$WINE64" ]; then note "SKIPPED the runs under wine: $WINE64 not installed (Debian package wine64)"
elif ! command -v ${RUN_WIN64%% *} >/dev/null; then note "SKIPPED the runs under wine: ${RUN_WIN64%% *} not installed"
else havewine=1; fi
prefix="${WIN_WINEPREFIX:-$PWD/.lake/wine-win$selftest}"   # its own, so that concurrent runs never set one up twice
mkdir -p "$prefix"
# one wine server for the whole check, kept for 10 minutes after its last client, so that the runs
# do not each start one, which under load sometimes fails
[ "$havewine" = 1 ] && [ -x "$(dirname "$WINE64")/wineserver" ] && \
  WINEPREFIX="$prefix" "$(dirname "$WINE64")/wineserver" -p600 2>/dev/null || true
# wstatus FILE INPUT -> "status|stdout as hex", run under wine headless in this tree's own prefix
wrun() {
  local rc=0
  (cd "$(dirname "$1")" && env -u DISPLAY -u WAYLAND_DISPLAY WINEPREFIX="$prefix" WINEDEBUG=-all \
    WINEDLLOVERRIDES="winedbg.exe=d;mscoree=d;mshtml=d;winemenubuilder.exe=d" \
    BOX64_LOG=0 BOX64_NOBANNER=1 timeout 120 $RUN_WIN64 "./$(basename "$1")" < "$2" \
    > "$1.out" 2>/dev/null) || rc=$?
  echo "$rc|$(od -An -tx1 "$1.out" | tr -d ' \n')"
}
# wine that fails to start under load exits 1 with no output, so such a run is made up to twice more
wstatus() {
  local r i; r=$(wrun "$1" "$2")
  for i in 1 2; do
    [ "$r" = "1|" ] || break
    echo "win-check: $(basename "$1"): wine exited 1 with no output, run again" >&2
    r=$(wrun "$1" "$2")
  done
  echo "$r"
}
lrun() {
  local rc=0
  timeout 60 $RUN_X64 "$1" < "$2" > "$1.out" 2>/dev/null || rc=$?
  echo "$rc|$(od -An -tx1 "$1.out" | tr -d ' \n')"
}

# 1. llvm-readobj and llvm-objdump
for p in $progs; do
  f="$work/$p.exe"
  ro=$(llvm-readobj --file-headers --coff-imports "$f" 2>&1) || bad "$p.exe: llvm-readobj failed"
  grep -qi 'warning\|error' <<<"$ro" && bad "$p.exe: llvm-readobj complains"
  for pat in 'Format: COFF-x86-64' 'Machine: IMAGE_FILE_MACHINE_AMD64' 'Magic: 0x20B' \
      'Subsystem: IMAGE_SUBSYSTEM_WINDOWS_CUI' 'Name: kernel32.dll'; do
    grep -q "$pat" <<<"$ro" || bad "$p.exe: llvm-readobj output lacks '$pat'"
  done
  got=$(grep -o 'Symbol: [A-Za-z]*' <<<"$ro" | sed 's/Symbol: //' | tr '\n' ' ')
  [ "$got" = "ExitProcess GetStdHandle WriteFile ReadFile " ] || bad "$p.exe: imports '$got'"
  base=$(awk '/ImageBase:/{print $2}' <<<"$ro")
  entry=$(awk '/AddressOfEntryPoint:/{print $2}' <<<"$ro")
  dis=$(llvm-objdump -d -M intel --no-show-raw-insn "$f" 2>&1) || bad "$p.exe: llvm-objdump failed"
  grep -q 'syscall' <<<"$dis" && bad "$p.exe: the code holds a syscall"
  start=$(printf '%x' $((base + entry)))
  seq=$(awk -v a="$start:" '$1 == a {on = 1} on && n < 17 {print $2; n++}' <<<"$dis" | tr '\n' ' ')
  want="$(printf 'xor %.0s' $(seq 15))cmp jmp "
  [ "$seq" = "$want" ] || bad "$p.exe: the entry holds '$seq', not the start sequence"
done
note "llvm-readobj and llvm-objdump accept $(wc -w <<<"$progs") images: AMD64 PE32+ console programs importing the four functions of kernel32.dll, no syscall, the start sequence at the entry"

# 2. under wine, against the Linux images
if [ "$havewine" = 1 ]; then
  for p in $progs; do
    w=$(wstatus "$work/$p.exe" "$work/input")
    l=$(lrun "$work/$p.x64.elf" "$work/input")
    if [ "$w" = "$l" ]; then note "$p.exe under wine: exit ${w%%|*}, the output of the Linux image"
    else bad "$p.exe under wine: got '$w', the Linux image '$l'"; fi
  done
fi

# 3. the models
if [ "$selftest" = 0 ]; then
  if plat model win > "$work/model.log"; then note "the Lean models: every Windows trace is the Linux trace ($(grep -c '^same' "$work/model.log") programs)"
  else cat "$work/model.log"; bad "the Lean models disagree"; fi
fi

# 4. the differential suite under wine
if [ "$havewine" = 1 ] && [ "$selftest" = 0 ]; then
  EXE=.lake/build/bin/differential
  names=$($EXE list | awk -v n="${WIN_SAMPLE:-24}" 'NR % 7 == 1 && c < n {print; c++}')
  mkdir -p "$work/diff"
  printf '%s\n' $names | MP_TARGET=x64-windows xargs -P "${JOBS:-8}" -I{} \
    sh -c "$EXE gen '$work/diff' {} >/dev/null 2>&1 || echo {} >> '$work/diff/failed'"
  [ -e "$work/diff/failed" ] && bad "differential gen failed for: $(tr '\n' ' ' < "$work/diff/failed")"
  nok=0
  for n in $names; do
    while read -r k cases mode; do
      inp=/dev/null; [ "$mode" = stdin ] && inp="$work/diff/$n.$k.in"
      cp "$work/diff/$n.$k.elf" "$work/diff/$n.$k.exe"
      r=$(wstatus "$work/diff/$n.$k.exe" "$inp")
      want="0|$(head -c "$cases" < /dev/zero | tr '\0' '.' | od -An -tx1 | tr -d ' \n')"
      if [ "$r" = "$want" ]; then nok=$((nok + 1)); else bad "differential $n chunk $k under wine: status ${r%%|*}"; fi
    done < "$work/diff/$n.cases"
  done
  note "differential suite under wine: $nok chunks of $(wc -w <<<"$names") functions print one dot per case"
fi

if [ "$selftest" = 1 ]; then
  if plat selftest win > "$work/self.log"; then note "the models catch every seeded bug:"; sed 's/^/  /' "$work/self.log"
  else cat "$work/self.log"; bad "a seeded bug passes the models"; fi
  if [ "$havewine" = 1 ]; then
    for b in slot align shadow; do
      diffs=""
      for p in $progs; do
        [ "$(wstatus "$work/$b-$p.exe" "$work/input")" = "$(lrun "$work/$p.x64.elf" "$work/input")" ] || diffs="$diffs $p"
      done
      if [ -n "$diffs" ]; then note "seeded bug $b changes under wine:$diffs"
      elif [ "$b" = slot ]; then bad "seeded bug slot runs like the good files under wine"
      else note "seeded bug $b runs like the good files under wine, which is lenient here; the model catches it"; fi
    done
  fi
fi

[ "$fail" = 0 ] && note "OK"
exit "$fail"
