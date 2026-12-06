#!/usr/bin/env bash
# Test the ELF writer and Millipede's linker against the system tools.
#
# The sample objects of Millipede.Tests.ObjectSamples are written as ELF relocatable files, read
# back by readelf and objdump, which must report no warning, and linked both by gcc and by
# Millipede's own linker, both from Lean and through the millipede-link command, which also links
# a gcc-compiled C object. Every executable must exit with status 42. The suite then writes the
# samples again with a seeded bug, every relocation addend 4 too large, and fails unless
# the seeded executables are caught.
set -euo pipefail
cd "$(dirname "$0")/.."

lake build Millipede.Object Millipede.Tests.ObjectSamples millipede-link >/dev/null
link=.lake/build/bin/millipede-link
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
failures=0

fail() { echo "FAIL: $*"; failures=$((failures + 1)); }

# Run an executable and check that it exits with status 42.
expect42() {
  local status=0
  "$1" || status=$?
  [ "$status" -eq 42 ] || { echo "  $1 exited with $status"; return 1; }
}

# Check that readelf reads a file without a warning or an error.
readable() {
  local errors
  errors="$(readelf -a -W "$1" 2>&1 >/dev/null)"
  [ -z "$errors" ] || { echo "  readelf $1: $errors"; return 1; }
  readelf -a -W "$1" | grep -qi warning && { echo "  readelf warns on $1"; return 1; }
  return 0
}

# Write the samples into $1 (with `seed` as $2 for the seeded bug), then run every check and
# print how many failed.
check() {
  local dir="$1" n=0
  mkdir -p "$dir"
  lake env lean --run scripts/elf/WriteObjects.lean "$dir" ${2:-} || return 99
  chmod +x "$dir/exit42" "$dir/answer"
  for obj in exit42.o start.o answer.o; do
    readable "$dir/$obj" || n=$((n + 1))
    objdump -dr "$dir/$obj" >/dev/null 2>"$dir/objdump.err" && [ ! -s "$dir/objdump.err" ] \
      || { echo "  objdump rejects $obj"; n=$((n + 1)); }
  done
  gcc -nostdlib -static-pie -o "$dir/gcc-answer" "$dir/start.o" "$dir/answer.o" \
    && expect42 "$dir/gcc-answer" || n=$((n + 1))
  gcc -nostdlib -static -o "$dir/gcc-exit42" "$dir/exit42.o" \
    && expect42 "$dir/gcc-exit42" || n=$((n + 1))
  ld -o "$dir/ld-answer" "$dir/start.o" "$dir/answer.o" \
    && expect42 "$dir/ld-answer" || n=$((n + 1))
  for exe in exit42 answer; do
    readable "$dir/$exe" || n=$((n + 1))
    expect42 "$dir/$exe" || n=$((n + 1))
  done
  gcc -c -O1 -fno-asynchronous-unwind-tables -fcf-protection=none -fno-stack-protector \
    -o "$dir/c.o" scripts/elf/exit_answer.c
  "$link" -o "$dir/link-answer" "$dir/answer.o" "$dir/start.o" \
    && readable "$dir/link-answer" && expect42 "$dir/link-answer" || n=$((n + 1))
  "$link" -o "$dir/link-c" "$dir/c.o" "$dir/start.o" \
    && readable "$dir/link-c" && expect42 "$dir/link-c" || n=$((n + 1))
  "$link" --fixed -o "$dir/link-fixed" "$dir/c.o" "$dir/start.o" \
    && expect42 "$dir/link-fixed" || n=$((n + 1))
  # An import must resolve to an export of an earlier object.
  if "$link" -o "$dir/link-bad" "$dir/start.o" "$dir/answer.o" 2>/dev/null; then
    echo "  millipede-link accepted objects in the wrong order"; n=$((n + 1))
  fi
  return "$n"
}

status=0
check "$work/good" || status=$?
[ "$status" -eq 0 ] || fail "$status checks failed on the samples"

seeded=0
check "$work/seeded" seed >/dev/null 2>&1 || seeded=$?
[ "$seeded" -ge 6 ] && [ "$seeded" -lt 99 ] || fail "the seeded bug was caught by only $seeded checks"

if [ "$failures" -eq 0 ]; then
  echo "test-elf: ok (seeded bug caught by $seeded checks)"
else
  exit 1
fi
