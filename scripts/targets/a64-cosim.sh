#!/usr/bin/env bash
# Compares the arm64 instruction model with an arm64 CPU, the host's on an arm64 host and
# qemu-aarch64 elsewhere. Random instruction sequences from the modelled subset are encoded by
# Millipede's encoder and run by a small C harness; registers, sp, NZCV, a 512-byte memory window and faults must equal what the Lean model
# (`A64.exec`) computes. The generator and the model run are in Tests/A64CoSim/Main.lean, the
# harness in Tests/A64CoSim/harness.c.
#
#   scripts/targets/a64-cosim.sh              run (A64_COSIM_SEED and A64_COSIM_N set the seed and case count;
#                                     the seed is the current time unless given, and is printed)
#   scripts/targets/a64-cosim.sh --selftest   require each seeded bug to be caught
#
# About one case in eight makes `read`, `write` and `exit` system calls, in a child process with
# pipes for standard input and output. Exit status 0 means every case agreed; in the self-test it means every bug was caught. The seeded bugs
# are numbered. Model bugs: 1 `subs` carry inverted, 2 32-bit shift amount taken mod 64, 3 `ldrb`
# sign-extends, 7 no stack-alignment check, 8 the result of a system call one too large. Every bug number also runs the encoder bug of that number in Tests/A64.lean: 4 swaps the
# source registers of a register add or subtract, 5 drops the flag-setting bit of an immediate
# add or subtract, and 6 keeps only the low eight bits of an unscaled store offset. qemu-aarch64
# does not check the alignment of sp, so under qemu the cases make no access through a misaligned
# sp (A64_COSIM_SP_ALIGN=0) and the self-test skips bug 7, saying so.
set -euo pipefail
cd "$(dirname "$0")/../.."
SEED="${A64_COSIM_SEED:-$(date +%s)}"   # a new seed each run unless given; printed below
N="${A64_COSIM_N:-20000}"
source scripts/host.sh
echo "a64-cosim: seed $SEED${RUN_A64:+, under $RUN_A64}"
if [ -n "$RUN_A64" ]; then export A64_COSIM_SP_ALIGN=0; fi
mp_build a64cosim >/dev/null
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
"$CC_A64" -static -O1 -fno-stack-protector -o "$tmp/run" Tests/A64CoSim/harness.c Tests/A64CoSim/stub.S
EXE=".lake/build/bin/a64cosim"

if [ "${1:-}" = "--selftest" ]; then
  ok=0
  for bug in 1 2 3 4 5 6 7 8; do
    if [ "$bug" = 7 ] && [ -n "$RUN_A64" ]; then
      echo "a64-cosim selftest: SKIPPED seeded bug 7 (no stack-alignment check): $RUN_A64 does not check sp alignment"
      continue
    fi
    "$EXE" gen "$tmp/c$bug" "$tmp/e$bug" "$SEED" 1000 "$bug"
    if $RUN_A64 "$tmp/run" "$tmp/c$bug" "$tmp/e$bug" > "$tmp/log$bug" 2>&1; then
      echo "a64-cosim selftest: seeded bug $bug NOT caught"; ok=1
    else
      echo "a64-cosim selftest: caught seeded bug $bug ($(tail -1 "$tmp/log$bug"))"
    fi
  done
  exit "$ok"
fi

"$EXE" gen "$tmp/cases" "$tmp/expect" "$SEED" "$N"
$RUN_A64 "$tmp/run" "$tmp/cases" "$tmp/expect"
