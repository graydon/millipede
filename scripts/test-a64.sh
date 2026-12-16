#!/usr/bin/env bash
# The test of the AArch64 target.
#
# The programs: `millipede-e2e` builds every program of Millipede/Tests/E2EPrograms.lean twice
# from the same Core modules, each module compiled on its own, once for x86-64 Linux and once for
# AArch64 Linux. The script runs the x86-64 executables on the host and the AArch64 ones under
# qemu-aarch64, and checks that each run's exit status and output are the source's and that the
# two targets agree. It links the AArch64 objects with the GNU linker too and runs that
# executable, which checks the ELF objects and their CALL26 relocations against the system tools.
#
# The encoder: every sample of Millipede/Tests/A64Samples.lean is encoded by Millipede and
# assembled from its text by aarch64-linux-gnu-as, and the words must be the same; the samples'
# own guards check that the decoder reads each word back. With --seed-bug the script first
# compiles a copy of the encoder whose `sub` pattern sets bit 21, which the decoder of the copy
# reads back but which is another instruction, and expects the encoder
# comparison to fail, which shows the comparison catches a wrong encoding.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
qemu=/usr/bin/qemu-aarch64
as=aarch64-linux-gnu-as
objdump=aarch64-linux-gnu-objdump
gcc_a64=aarch64-linux-gnu-gcc
failures=0
fail() { echo "test-a64: $*"; failures=$((failures + 1)); }

seed=false
[[ "${1:-}" == "--seed-bug" ]] && seed=true

lake build millipede-e2e Millipede.Tests.A64Samples Millipede.Tests.A64 >"$work/build.log" 2>&1 \
  || { grep -E 'error' "$work/build.log" | head; exit 1; }

# ## The programs on both targets

if ! $seed; then
  .lake/build/bin/millipede-e2e "$work/x64" x86_64-linux >/dev/null || fail "the x86-64 build failed"
  .lake/build/bin/millipede-e2e "$work/a64" aarch64-linux >/dev/null || fail "the AArch64 build failed"
  for expect in "$work"/a64/*.expect; do
    name=$(basename "$expect" .expect)
    if ! grep -q '^entry code: A64.reactorInstrs' "$work/a64/$name.ledger"; then
      fail "the ledger of $name does not name the AArch64 entry code"
    fi
    objects=$(ls "$work/a64/$name".*.o | sort -t. -k2 -n)
    $gcc_a64 -nostdlib -static -o "$work/a64/$name.gcc" $objects \
      || fail "the GNU linker could not link the AArch64 objects of $name"
    timeout 10 "$work/x64/$name" >"$work/x64/$name.stdout" && x64_status=0 || x64_status=$?
    for executable in "$name" "$name.gcc"; do
      [ -e "$work/a64/$executable" ] || continue
      timeout 10 "$qemu" "$work/a64/$executable" >"$work/a64/$executable.stdout" \
        && status=0 || status=$?
      [ "$status" = "$(cat "$expect")" ] \
        || fail "$executable exited with $status on AArch64, expected $(cat "$expect")"
      [ "$status" = "$x64_status" ] \
        || fail "$executable exited with $status on AArch64 and $x64_status on x86-64"
      cmp -s "$work/a64/$executable.stdout" "$work/a64/$name.out" \
        || fail "the output of $executable on AArch64 differs from $name.out"
      cmp -s "$work/a64/$executable.stdout" "$work/x64/$name.stdout" \
        || fail "the outputs of $executable on AArch64 and x86-64 differ"
    done
  done
fi

# ## The encoder against the GNU assembler

leanpath="$(lake env printenv LEAN_PATH)"
lean="$(lake env which lean)"
if $seed; then
  # Compile the mutated encoder, the decoder and the samples against it into a directory searched
  # first; Lean finds a package's modules under one root, so the root holds copies of the
  # modules the encoder imports.
  mkdir -p "$work/olean/Millipede/Target/A64" "$work/olean/Millipede/Compile" \
    "$work/olean/Millipede/Backend" "$work/olean/Millipede/Tests" "$work/src/Millipede/Target/A64"
  sed 's/| .reg .sub => 0xCB000000/| .reg .sub => 0xCB200000/' Millipede/Target/A64/Encode.lean \
    >"$work/src/Millipede/Target/A64/Encode.lean"
  grep -q '| .reg .sub => 0xCB200000' "$work/src/Millipede/Target/A64/Encode.lean"
  cp .lake/build/lib/lean/Millipede/Target/A64/Instr.* "$work/olean/Millipede/Target/A64/"
  cp .lake/build/lib/lean/Millipede/Compile/FlatSyntax.* "$work/olean/Millipede/Compile/"
  cp .lake/build/lib/lean/Millipede/Backend/Encoding.* "$work/olean/Millipede/Backend/"
  leanpath="$work/olean:${leanpath#*:}"
  LEAN_PATH="$leanpath" "$lean" --root="$work/src" "$work/src/Millipede/Target/A64/Encode.lean" \
    -o "$work/olean/Millipede/Target/A64/Encode.olean"
  LEAN_PATH="$leanpath" "$lean" --root="$root" Millipede/Target/A64/Decode.lean \
    -o "$work/olean/Millipede/Target/A64/Decode.olean"
  # the samples' round-trip guard holds of the mutated encoder too, which is why the comparison
  # with the assembler is needed
  LEAN_PATH="$leanpath" "$lean" --root="$root" Millipede/Tests/A64Samples.lean \
    -o "$work/olean/Millipede/Tests/A64Samples.olean"
fi
LEAN_PATH="$leanpath" "$lean" --run scripts/a64/EncodeDump.lean >"$work/dump.txt"
cut -f2 "$work/dump.txt" >"$work/samples.s"
"$as" "$work/samples.s" -o "$work/samples.o"
"$objdump" -d "$work/samples.o" | awk -F'\t' '/^ *[0-9a-f]+:\t/ { print $2 }' | tr -d ' ' \
  >"$work/gnu.txt"
cut -f1 "$work/dump.txt" >"$work/ours.txt"
count=$(wc -l <"$work/ours.txt")
[ "$count" -gt 300 ] || fail "only $count samples"
if ! cmp -s "$work/ours.txt" "$work/gnu.txt"; then
  paste "$work/ours.txt" "$work/gnu.txt" "$work/samples.s" | awk -F'\t' '$1 != $2' | head -5
  encoder_ok=false
else
  encoder_ok=true
fi

if $seed; then
  if $encoder_ok; then echo "test-a64: seeded bug NOT caught"; exit 1; fi
  echo "test-a64: seeded bug caught"
  exit 0
fi
$encoder_ok || fail "the encoder differs from the GNU assembler"
if [ "$failures" = 0 ]; then echo "test-a64: green ($count encoder samples)"; else echo "test-a64: red"; exit 1; fi
