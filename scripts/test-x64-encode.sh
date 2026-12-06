#!/usr/bin/env bash
# Differential test of the x86-64 encoder against objdump.
#
# Encodes every instruction of `Millipede.Tests.X64Samples.samples`, disassembles the bytes with
# objdump and checks that objdump prints the instruction the encoder was given, at the address
# the encoder's lengths give. With --seed-bug it first compiles a copy of the encoder whose `cmp`
# opcode is that of `cmp r64, r/m64`, which swaps the operands, and expects the test to fail;
# that shows the comparison catches a wrong opcode.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
objdump="$(command -v objdump || echo "$HOME/tools/bin/x64-objdump")"

lake build Millipede.Tests.X64Samples >/dev/null
leanpath="$(lake env printenv LEAN_PATH)"
lean="$(lake env which lean)"

if [[ "${1:-}" == "--seed-bug" ]]; then
  # Compile the mutated encoder and the samples against it into a directory searched first.
  mkdir -p "$work/olean/Millipede/Target/X64" "$work/olean/Millipede/Tests" \
    "$work/src/Millipede/Target/X64"
  sed 's/| .cmp => 0x39/| .cmp => 0x3B/' Millipede/Target/X64/Encode.lean \
    > "$work/src/Millipede/Target/X64/Encode.lean"
  grep -q '0x3B' "$work/src/Millipede/Target/X64/Encode.lean"
  # Lean finds a package's modules under one root, so the root holds a copy of the instructions.
  cp .lake/build/lib/lean/Millipede/Target/X64/Instr.* "$work/olean/Millipede/Target/X64/"
  leanpath="$work/olean:${leanpath#*:}"
  LEAN_PATH="$leanpath" "$lean" --root="$work/src" \
    "$work/src/Millipede/Target/X64/Encode.lean" -o "$work/olean/Millipede/Target/X64/Encode.olean"
  LEAN_PATH="$leanpath" "$lean" --root="$root" Millipede/Tests/X64Samples.lean \
    -o "$work/olean/Millipede/Tests/X64Samples.olean"
fi

LEAN_PATH="$leanpath" "$lean" --run scripts/x64/EncodeDump.lean > "$work/dump.txt"
if python3 -I scripts/x64/compare_objdump.py "$work/dump.txt" "$work" "$objdump"; then
  status=0
else
  status=1
fi

if [[ "${1:-}" == "--seed-bug" ]]; then
  if [[ $status -eq 0 ]]; then echo "seeded bug NOT caught"; exit 1; fi
  echo "seeded bug caught"
  exit 0
fi
exit $status
