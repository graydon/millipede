#!/usr/bin/env bash
# Test the COFF and PE writers and the x86_64-windows toolchain against the LLVM tools and wine.
#
# The sample objects of Millipede.Tests.PeSamples, the runtime's object and the objects
# millipede-e2e builds for x86_64-windows are written as COFF relocatable files, which
# llvm-readobj and llvm-objdump must read without a warning, whose relocations llvm-objdump must
# list as the objects hold them, and which lld-link must link against an import library of
# kernel32 that llvm-dlltool makes. The executables Millipede's linker gives must read without a
# warning and import kernel32's four functions. When wine runs 64-bit PE executables here, which
# the suite finds out first, each executable, Millipede's and lld-link's, runs under wine and must
# end with the status in its `.expect` file and write the output in its `.out` file; otherwise
# the suite says so and checks the files only. The suite then writes the samples again with a
# seeded bug, every `pc32` relocation written as `IMAGE_REL_AMD64_ADDR64` instead of `REL32`, and
# fails unless the seeded files are caught by at least 6 checks.
set -euo pipefail
cd "$(dirname "$0")/.."

lake build Millipede.Object Millipede.Target.X64.Windows Millipede.Tests.PeSamples millipede-e2e millipede-link >/dev/null
linker=.lake/build/bin/millipede-link
work="$(mktemp -d)"
trap 'WINEPREFIX="$work/wine" wineserver -k >/dev/null 2>&1 || true; rm -rf "$work" 2>/dev/null || true' EXIT
failures=0

fail() { echo "FAIL: $*"; failures=$((failures + 1)); }

# An import library of the four functions of kernel32 the runtime calls.
printf 'LIBRARY KERNEL32.dll\nEXPORTS\nGetStdHandle\nReadFile\nWriteFile\nExitProcess\n' >"$work/kernel32.def"
llvm-dlltool -m i386:x86-64 -d "$work/kernel32.def" -l "$work/kernel32.lib"

link() {
  local out="$1" entry="$2"
  shift 2
  lld-link /nologo /subsystem:console /nodefaultlib "/entry:$entry" "/out:$out" "$@" \
    "$work/kernel32.lib" >/dev/null
}

# Whether wine runs a 64-bit executable: probe with the one lld-link links from the samples.
# Wine runs headless: with no display it opens no window, and the overrides stop the fresh
# prefix from offering to install Mono and Gecko or adding menu entries.
export WINEPREFIX="$work/wine" WINEDEBUG=-all \
  WINEDLLOVERRIDES="mscoree,mshtml=;winemenubuilder.exe=d"
unset DISPLAY WAYLAND_DISPLAY
wine_ok=false

# Run an executable under wine, when wine runs here, and compare its status and output with the
# `.expect` and `.out` files given.
runs() {
  local exe="$1" expect="$2" out="$3" status=0
  "$wine_ok" || return 0
  timeout 120 wine "$exe" >"$exe.stdout" 2>/dev/null || status=$?
  [ "$status" -eq "$(cat "$expect")" ] || { echo "  $exe ends with $status"; return 1; }
  cmp -s "$exe.stdout" "$out" || { echo "  $exe writes other output"; return 1; }
}

# Check that llvm-readobj and llvm-objdump read a file without a warning or an error.
readable() {
  local out
  out="$(llvm-readobj --file-headers --sections --symbols -r --coff-imports "$1" 2>&1)" \
    || { echo "  llvm-readobj rejects $1"; return 1; }
  if grep -qi "warning\|error" <<<"$out"; then echo "  llvm-readobj warns on $1"; return 1; fi
  out="$(llvm-objdump -d -r -t "$1" 2>&1 >/dev/null)"
  [ -z "$out" ] || { echo "  llvm-objdump $1: $out"; return 1; }
}

# Check that the relocations of an object are those listed in $2, as `offset type symbol` lines.
relocs() {
  local listed
  listed="$(llvm-objdump -r "$1" | awk '/^[0-9A-Fa-f]{16} / { print $1, $2, $3 }' |
    while read -r offset type symbol; do echo "$((16#$offset)) $type $symbol"; done | sort)"
  [ "$listed" = "$(sort "$2")" ] || { echo "  $1 holds relocations"; echo "$listed"; return 1; }
}

# Check an executable Millipede's linker gives: it reads and imports kernel32's four functions.
executable() {
  local n=0
  readable "$1" || n=$((n + 1))
  [ "$(llvm-readobj --coff-imports "$1" | grep -c "Name: KERNEL32.dll")" -eq 4 ] \
    || { echo "  $1 does not import four functions"; n=$((n + 1)); }
  return "$n"
}

# Write the samples into $1 (with `seed` as $2 for the seeded bug), then run every check on them
# and print how many failed.
check() {
  local dir="$1" n=0
  mkdir -p "$dir"
  echo 42 >"$dir/answer.expect"
  : >"$dir/answer.out"
  lake env lean --run scripts/pe/WriteFiles.lean "$dir" ${2:-} >"$dir/relocs" || n=$((n + 1))
  for obj in answer rich runtime; do
    awk -v obj="$obj" '$1 == obj { print $2, $3, $4 }' "$dir/relocs" >"$dir/$obj.relocs"
    readable "$dir/$obj.o" || n=$((n + 1))
    relocs "$dir/$obj.o" "$dir/$obj.relocs" || n=$((n + 1))
  done
  if link "$dir/lld-answer.exe" _start "$dir/answer.o" "$dir/runtime.o"; then
    runs "$dir/lld-answer.exe" "$dir/answer.expect" "$dir/answer.out" || n=$((n + 1))
  else
    echo "  lld-link rejects answer"; n=$((n + 1))
  fi
  link "$dir/lld-rich.exe" rich_entry "$dir/rich.o" && readable "$dir/lld-rich.exe" || n=$((n + 1))
  if [ -f "$dir/answer.exe" ]; then
    executable "$dir/answer.exe" || n=$((n + $?))
    runs "$dir/answer.exe" "$dir/answer.expect" "$dir/answer.out" || n=$((n + 1))
  else
    echo "  no executable answer"; n=$((n + 3))
  fi
  if "$linker" -o "$dir/link-answer.exe" "$dir/answer.o"; then
    executable "$dir/link-answer.exe" || n=$((n + $?))
    runs "$dir/link-answer.exe" "$dir/answer.expect" "$dir/answer.out" || n=$((n + 1))
  else
    echo "  millipede-link failed on auto-detected COFF"; n=$((n + 3))
  fi
  if "$linker" --format pe -o "$dir/link-answer-fmt.exe" "$dir/answer.o"; then
    executable "$dir/link-answer-fmt.exe" || n=$((n + $?))
    runs "$dir/link-answer-fmt.exe" "$dir/answer.expect" "$dir/answer.out" || n=$((n + 1))
  else
    echo "  millipede-link failed with --format pe"; n=$((n + 3))
  fi
  return "$n"
}

# Find out whether wine runs 64-bit PE: link the samples with lld-link and run them once.
mkdir -p "$work/probe"
lake env lean --run scripts/pe/WriteFiles.lean "$work/probe" >/dev/null
link "$work/probe/answer-probe.exe" _start "$work/probe/answer.o" "$work/probe/runtime.o"
probe=0
command -v wine >/dev/null && { timeout 300 wine "$work/probe/answer-probe.exe" >/dev/null 2>&1 || probe=$?; }
if [ "$probe" -eq 42 ]; then wine_ok=true; else echo "test-pe: wine does not run 64-bit PE here; checking files only"; fi

status=0
check "$work/good" || status=$?
[ "$status" -eq 0 ] || fail "$status checks failed on the samples"

# The objects and executables of the end-to-end programs, each linked by Millipede and by
# lld-link with the runtime, and run.
.lake/build/bin/millipede-e2e "$work/e2e" x86_64-windows >/dev/null || fail "millipede-e2e"
for exe in countdown hello bumper multi; do
  objects=("$work/e2e/$exe".*.o)
  for obj in "${objects[@]}"; do readable "$obj" || fail "$obj"; done
  executable "$work/e2e/$exe" || fail "$exe"
  runs "$work/e2e/$exe" "$work/e2e/$exe.expect" "$work/e2e/$exe.out" || fail "$exe under wine"
  "$linker" -o "$work/e2e/link-$exe.exe" "${objects[@]}" || fail "millipede-link rejects $exe"
  executable "$work/e2e/link-$exe.exe" || fail "link-$exe"
  runs "$work/e2e/link-$exe.exe" "$work/e2e/$exe.expect" "$work/e2e/$exe.out" || fail "millipede-link's $exe under wine"
  link "$work/e2e/lld-$exe.exe" _start "$work/good/runtime.o" "${objects[@]}" || fail "lld-link rejects $exe"
  runs "$work/e2e/lld-$exe.exe" "$work/e2e/$exe.expect" "$work/e2e/$exe.out" || fail "lld-link's $exe under wine"
done
# An import must resolve to an export of an earlier object.
if "$linker" -o "$work/e2e/link-bad.exe" "$work/e2e/hello.1.o" "$work/e2e/hello.0.o" 2>/dev/null; then
  fail "millipede-link accepted COFF objects in the wrong order"
fi

seeded=0
check "$work/seeded" seed >/dev/null 2>&1 || seeded=$?
[ "$seeded" -ge 6 ] || fail "the seeded bug was caught by only $seeded checks"

if [ "$failures" -eq 0 ]; then
  echo "test-pe: ok (wine runs: $wine_ok; seeded bug caught by $seeded checks)"
else
  exit 1
fi
