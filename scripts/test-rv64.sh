#!/usr/bin/env bash
# The test of the RISC-V 64 target.
#
# The programs: `millipede-e2e` builds every program of Millipede/Tests/E2EPrograms.lean twice
# from the same Core modules, each module compiled on its own, once for x86-64 Linux and once for
# RISC-V 64 Linux. The script runs the x86-64 executables on the host and the RISC-V ones under
# qemu-riscv64, and checks that each run's exit status and output are the source's and that the
# two targets agree. When the GNU linker for RISC-V is installed it links the RISC-V objects with
# it too and runs that executable, which checks the ELF objects and their R_RISCV_JAL relocations
# against the system tools.
#
# The encoder: every sample of Millipede/Tests/RV64Samples.lean is encoded by Millipede and
# assembled from its text by an external assembler, clang's integrated assembler when clang and
# llvm-objdump are installed and otherwise the GNU assembler, and the words must be the same; the
# samples' own guards check that the decoder reads each word back. When neither assembler is
# installed the comparison is skipped with a note. With --seed-bug the script first compiles a
# copy of the encoder whose `sub` pattern sets bit 14, which the decoder of the copy reads back
# but which is not `sub`, and expects the encoder comparison to fail, which shows the comparison
# catches a wrong encoding.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
qemu=/usr/bin/qemu-riscv64
ld_rv=riscv64-linux-gnu-ld
failures=0
fail() { echo "test-rv64: $*"; failures=$((failures + 1)); }

seed=false
[[ "${1:-}" == "--seed-bug" ]] && seed=true

lake build millipede-e2e Millipede.Tests.RV64Samples Millipede.Tests.RV64 >"$work/build.log" 2>&1 \
  || { grep -E 'error' "$work/build.log" | head; exit 1; }

# ## The programs on both targets

if ! $seed; then
  [ -x "$qemu" ] || { echo "test-rv64: $qemu is missing"; exit 1; }
  .lake/build/bin/millipede-e2e "$work/x64" x86_64-linux >/dev/null || fail "the x86-64 build failed"
  .lake/build/bin/millipede-e2e "$work/rv64" riscv64-linux >/dev/null || fail "the RISC-V build failed"
  if ! command -v "$ld_rv" >/dev/null; then
    echo "test-rv64: $ld_rv is not installed, so the objects are not linked by the GNU linker"
  fi
  for expect in "$work"/rv64/*.expect; do
    name=$(basename "$expect" .expect)
    if ! grep -q '^entry code: RV64.reactorInstrs' "$work/rv64/$name.ledger"; then
      fail "the ledger of $name does not name the RISC-V entry code"
    fi
    if command -v "$ld_rv" >/dev/null; then
      objects=$(ls "$work/rv64/$name".*.o | sort -t. -k2 -n)
      "$ld_rv" -static -e _start -o "$work/rv64/$name.gnu" $objects \
        || fail "the GNU linker could not link the RISC-V objects of $name"
    fi
    timeout 10 "$work/x64/$name" >"$work/x64/$name.stdout" && x64_status=0 || x64_status=$?
    for executable in "$name" "$name.gnu"; do
      [ -e "$work/rv64/$executable" ] || continue
      timeout 10 "$qemu" "$work/rv64/$executable" >"$work/rv64/$executable.stdout" \
        && status=0 || status=$?
      [ "$status" = "$(cat "$expect")" ] \
        || fail "$executable exited with $status on RISC-V, expected $(cat "$expect")"
      [ "$status" = "$x64_status" ] \
        || fail "$executable exited with $status on RISC-V and $x64_status on x86-64"
      cmp -s "$work/rv64/$executable.stdout" "$work/rv64/$name.out" \
        || fail "the output of $executable on RISC-V differs from $name.out"
      cmp -s "$work/rv64/$executable.stdout" "$work/x64/$name.stdout" \
        || fail "the outputs of $executable on RISC-V and x86-64 differ"
    done
  done
fi

# ## The encoder against an external assembler

if command -v clang >/dev/null && command -v llvm-objdump >/dev/null; then
  assemble() { clang --target=riscv64-linux-gnu -march=rv64im -mno-relax -c "$1" -o "$2"; }
  disassemble() { llvm-objdump -d "$1" | awk '/^ *[0-9a-f]+: / { print $2 }'; }
elif command -v riscv64-linux-gnu-as >/dev/null && command -v riscv64-linux-gnu-objdump >/dev/null
then
  assemble() { riscv64-linux-gnu-as -march=rv64im -mno-relax "$1" -o "$2"; }
  disassemble() {
    riscv64-linux-gnu-objdump -d "$1" | awk -F'\t' '/^ *[0-9a-f]+:\t/ { print $2 }' | tr -d ' '
  }
else
  echo "test-rv64: no RISC-V assembler is installed, so the encoder is not compared with one"
  $seed && exit 1
  if [ "$failures" = 0 ]; then echo "test-rv64: green (encoder not compared)"; exit 0; fi
  echo "test-rv64: red"; exit 1
fi

leanpath="$(lake env printenv LEAN_PATH)"
lean="$(lake env which lean)"
if $seed; then
  # Compile the mutated encoder, the decoder and the samples against it into a directory searched
  # first; Lean finds a package's modules under one root, so the root holds copies of the
  # modules the encoder imports.
  mkdir -p "$work/olean/Millipede/Target/RV64" "$work/olean/Millipede/Compile" \
    "$work/olean/Millipede/Backend" "$work/olean/Millipede/Tests" "$work/src/Millipede/Target/RV64"
  sed 's/| .reg .sub => 0x40000033/| .reg .sub => 0x40004033/' Millipede/Target/RV64/Encode.lean \
    >"$work/src/Millipede/Target/RV64/Encode.lean"
  grep -q '| .reg .sub => 0x40004033' "$work/src/Millipede/Target/RV64/Encode.lean"
  cp .lake/build/lib/lean/Millipede/Target/RV64/Instr.* "$work/olean/Millipede/Target/RV64/"
  cp .lake/build/lib/lean/Millipede/Compile/FlatSyntax.* "$work/olean/Millipede/Compile/"
  cp .lake/build/lib/lean/Millipede/Backend/Encoding.* "$work/olean/Millipede/Backend/"
  leanpath="$work/olean:${leanpath#*:}"
  LEAN_PATH="$leanpath" "$lean" --root="$work/src" "$work/src/Millipede/Target/RV64/Encode.lean" \
    -o "$work/olean/Millipede/Target/RV64/Encode.olean"
  LEAN_PATH="$leanpath" "$lean" --root="$root" Millipede/Target/RV64/Decode.lean \
    -o "$work/olean/Millipede/Target/RV64/Decode.olean"
  # the samples' round-trip guard holds of the mutated encoder too, which is why the comparison
  # with the assembler is needed
  LEAN_PATH="$leanpath" "$lean" --root="$root" Millipede/Tests/RV64Samples.lean \
    -o "$work/olean/Millipede/Tests/RV64Samples.olean"
fi
LEAN_PATH="$leanpath" "$lean" --run scripts/rv64/EncodeDump.lean >"$work/dump.txt"
cut -f2 "$work/dump.txt" >"$work/samples.s"
assemble "$work/samples.s" "$work/samples.o"
disassemble "$work/samples.o" >"$work/theirs.txt"
cut -f1 "$work/dump.txt" >"$work/ours.txt"
count=$(wc -l <"$work/ours.txt")
[ "$count" -gt 400 ] || fail "only $count samples"
if ! cmp -s "$work/ours.txt" "$work/theirs.txt"; then
  paste "$work/ours.txt" "$work/theirs.txt" "$work/samples.s" | awk -F'\t' '$1 != $2' | head -5
  encoder_ok=false
else
  encoder_ok=true
fi

if $seed; then
  if $encoder_ok; then echo "test-rv64: seeded bug NOT caught"; exit 1; fi
  echo "test-rv64: seeded bug caught"
  exit 0
fi
$encoder_ok || fail "the encoder differs from the external assembler"
if [ "$failures" = 0 ]; then echo "test-rv64: green ($count encoder samples)"; else echo "test-rv64: red"; exit 1; fi
