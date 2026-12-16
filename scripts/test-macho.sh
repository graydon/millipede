#!/usr/bin/env bash
# Test the Mach-O writer and the arm64-macos toolchain against the LLVM tools.
#
# No macOS machine runs here, so the suite checks the files structurally. The sample objects of
# Millipede.Tests.MachOSamples and the objects millipede-e2e builds for arm64-macos are written as
# Mach-O relocatable files, which llvm-readobj and llvm-objdump must read without a warning, whose
# relocations llvm-objdump must list as the objects hold them, and which ld64.lld must link
# against a stub of libSystem into executables whose calls reach their targets. The executables
# Millipede's linker gives must read without a warning and bind libSystem's four functions in
# __got, with a stub each in __stubs. The suite then writes the samples again with a seeded bug,
# every ARM64_RELOC_BRANCH26 written as ARM64_RELOC_UNSIGNED, and fails unless the seeded files
# are caught by at least 6 checks.
set -euo pipefail
cd "$(dirname "$0")/.."

lake build Millipede.Object Millipede.Tests.MachOSamples millipede-e2e millipede-link >/dev/null
linker=.lake/build/bin/millipede-link
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
failures=0

fail() { echo "FAIL: $*"; failures=$((failures + 1)); }

# A text stub of libSystem that ld64.lld links against.
cat >"$work/libSystem.tbd" <<'EOF'
--- !tapi-tbd
tbd-version:     4
targets:         [ arm64-macos ]
install-name:    '/usr/lib/libSystem.B.dylib'
current-version: 1345.100.2
exports:
  - targets:         [ arm64-macos ]
    symbols:         [ _read, _write, __exit, _exit, dyld_stub_binder ]
...
EOF

lld() { ld64.lld-19 -arch arm64 -platform_version macos 11.0 11.0 "$@" "$work/libSystem.tbd"; }

# Check that llvm-readobj and llvm-objdump read a file without a warning or an error.
readable() {
  local out
  out="$(llvm-readobj --file-headers --macho-segment --macho-dysymtab --symbols -r "$1" 2>&1)" \
    || { echo "  llvm-readobj rejects $1"; return 1; }
  if grep -qi "warning\|error" <<<"$out"; then echo "  llvm-readobj warns on $1"; return 1; fi
  out="$(llvm-objdump --macho --private-headers -d -r -t "$1" 2>&1 >/dev/null)"
  [ -z "$out" ] || { echo "  llvm-objdump $1: $out"; return 1; }
}

# Check that the relocations of an object are those listed in $2, as `offset type symbol` lines.
relocs() {
  local listed
  listed="$(llvm-objdump --macho -r "$1" | awk '/^[0-9a-f]{8} / { print $1, $(NF - 2), $NF }' |
    while read -r offset type symbol; do echo "$((16#$offset)) $type $symbol"; done | sort)"
  [ "$listed" = "$(sort "$2")" ] || { echo "  $1 holds relocations"; echo "$listed"; return 1; }
}

# Check that the disassembly of an executable holds each of the given lines.
calls() {
  local exe="$1" dump
  shift
  dump="$(llvm-objdump --macho -d "$exe")"
  for want in "$@"; do
    grep -qF -- "$want" <<<"$dump" || { echo "  $exe lacks: $want"; return 1; }
  done
}

# Check an executable Millipede's linker gives: it reads, binds libSystem's four functions in
# __got and has a stub for each.
executable() {
  local n=0
  readable "$1" || n=$((n + 1))
  [ "$(llvm-objdump --macho --bind "$1" | grep -c "__got .* libSystem")" -eq 4 ] \
    || { echo "  $1 does not bind four functions"; n=$((n + 1)); }
  [ "$(llvm-objdump --macho --indirect-symbols "$1" | grep -c "^0x")" -eq 8 ] \
    || { echo "  $1 lacks its indirect symbols"; n=$((n + 1)); }
  return "$n"
}

# Write the samples into $1 (with `seed` as $2 for the seeded bug), then run every check on them
# and print how many failed.
check() {
  local dir="$1" n=0
  mkdir -p "$dir"
  lake env lean --run scripts/macho/WriteFiles.lean "$dir" ${2:-} >"$dir/relocs" || n=$((n + 1))
  for obj in exit_answer start rich; do
    awk -v obj="$obj" '$1 == obj { print $2, $3, $4 }' "$dir/relocs" >"$dir/$obj.relocs"
  done
  for obj in exit_answer start rich; do
    readable "$dir/$obj.o" || n=$((n + 1))
    relocs "$dir/$obj.o" "$dir/$obj.relocs" || n=$((n + 1))
  done
  lld -e _start -o "$dir/lld-answer" "$dir/exit_answer.o" "$dir/start.o" \
    && calls "$dir/lld-answer" "bl	exit_answer" "symbol stub for: _exit" || n=$((n + 1))
  lld -e rich_entry -o "$dir/lld-rich" "$dir/rich.o" \
    && calls "$dir/lld-rich" "bl	helper" "symbol stub for: _write" || n=$((n + 1))
  [ "$(llvm-objdump --macho --rebase "$dir/lld-rich" 2>/dev/null | grep -c "__data")" -eq 2 ] \
    || { echo "  lld-rich does not rebase its two words"; n=$((n + 1)); }
  if [ -f "$dir/answer" ]; then
    executable "$dir/answer" || n=$((n + $?))
    calls "$dir/answer" "symbol stub for: _exit" || n=$((n + 1))
  else
    echo "  no executable answer"; n=$((n + 2))
  fi
  if "$linker" -o "$dir/link-answer" "$dir/exit_answer.o" "$dir/start.o"; then
    executable "$dir/link-answer" || n=$((n + $?))
    calls "$dir/link-answer" "symbol stub for: _exit" || n=$((n + 1))
  else
    echo "  millipede-link failed on auto-detected Mach-O"; n=$((n + 2))
  fi
  if "$linker" --format macho -o "$dir/link-answer-fmt" "$dir/exit_answer.o" "$dir/start.o"; then
    executable "$dir/link-answer-fmt" || n=$((n + $?))
    calls "$dir/link-answer-fmt" "symbol stub for: _exit" || n=$((n + 1))
  else
    echo "  millipede-link failed with --format macho"; n=$((n + 2))
  fi
  # An import must resolve to an export of an earlier object.
  if "$linker" -o "$dir/link-bad" "$dir/start.o" "$dir/exit_answer.o" 2>/dev/null; then
    echo "  millipede-link accepted objects in the wrong order"; n=$((n + 1))
  fi
  return "$n"
}

status=0
check "$work/good" || status=$?
[ "$status" -eq 0 ] || fail "$status checks failed on the samples"

# The objects and executables of the end-to-end programs.
.lake/build/bin/millipede-e2e "$work/e2e" arm64-macos >/dev/null || fail "millipede-e2e"
for exe in countdown hello bumper multi; do
  objects=("$work/e2e/$exe".*.o)
  for obj in "${objects[@]}"; do readable "$obj" || fail "$obj"; done
  lld -e _start -o "$work/e2e/lld-$exe" "${objects[@]}" || fail "ld64.lld rejects $exe"
  executable "$work/e2e/$exe" || fail "$exe"
  "$linker" -o "$work/e2e/link-$exe" "${objects[@]}" || fail "millipede-link rejects $exe"
  executable "$work/e2e/link-$exe" || fail "link-$exe"
done
calls "$work/e2e/hello" "symbol stub for: _write" "symbol stub for: __exit" || fail "hello"
calls "$work/e2e/link-hello" "symbol stub for: _write" "symbol stub for: __exit" || fail "link-hello"

seeded=0
check "$work/seeded" seed >/dev/null 2>&1 || seeded=$?
[ "$seeded" -ge 6 ] || fail "the seeded bug was caught by only $seeded checks"

if [ "$failures" -eq 0 ]; then
  echo "test-macho: ok (seeded bug caught by $seeded checks)"
else
  exit 1
fi
