#!/usr/bin/env bash
# The differential suite on RV64. Every test function of Tests/Differential (`differential list`)
# is compiled with `compile … rv64Linux` (`MP_TARGET=rv64-linux differential gen`) and its ELFs
# run under qemu-riscv64 (or natively on a RISC-V host). A function passes when its output is
# exactly one dot per case and its exit status is 0, as in scripts/differential.sh.
#
# With `--selftest`, each RV64 selection mutant (`rv64Mutants` in Tests/Differential/RV64Mutants.lean,
# a mutation of the selected RV64 Asm program before assembly) must make some function of its
# list fail. The mutants are a wrong branch condition, a wrong frame-offset scaling, a missing
# `ra` save, a wrong shift in a constant, sign instead of zero extension of a byte load and a
# misaligned frame. The seeded bugs of the `do` translation (`differential domut`,
# Tests/Differential/DoFuncs.lean) are run too. Exit status 0 means every function passed, or in
# the self-test every mutant was caught.
set -euo pipefail
cd "$(dirname "$0")/.."
JOBS="${JOBS:-8}"
selftest=0
[ "${1:-}" = "--selftest" ] && selftest=1
lake build differential >/dev/null
EXE=".lake/build/bin/differential"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
source scripts/host.sh
RUN="$RUN_RV64"        # run images
QCOUNT="$QEMU_RV64"    # count instructions (cost programs)
export RUN EXE
source scripts/difflib.sh

if [ "$selftest" = 0 ]; then
  # every program is compiled with the passes of $MP_OPT (default: all) and must be accepted as
  # optimised, with no fallback to a shorter prefix of the passes (`compileRun`)
  export MP_OPT_STRICT=1
  names="$($EXE list)"
  echo "$names" | MP_TARGET=rv64-linux xargs -P "$JOBS" -I{} sh -c "$EXE gen '$tmp' {} 2> '$tmp/{}.err' || echo {} >> '$tmp/gen-failed'"
  # A compare-and-branch reaches 4 KiB, so the assembler refuses the functions whose branches
  # span more (never an image). Any other failure of generation fails the suite.
  far=""
  if [ -e "$tmp/gen-failed" ]; then
    for n in $(cat "$tmp/gen-failed"); do
      if grep -q 'assemble: branch out of range' "$tmp/$n.err"; then far="$far $n"
      else echo "differential-rv64: generation failed for $n: $(cat "$tmp/$n.err")"; exit 1; fi
    done
    names="$(echo "$names" | grep -vxF -f "$tmp/gen-failed")"
    echo "differential-rv64: refused for a branch out of range:$far"
  fi
  # the test programs read their cases at run time, so the images of the dividing functions divide
  div_guard "$OBJDUMP_RV64 -D -b binary -mriscv:rv64" 'div|divu|rem|remu' || exit 1
  echo "$names" | xargs -P "$JOBS" -I{} bash -c "run_one {} '$tmp'" > "$tmp/results.txt" || true
  if grep -q '^FAIL' "$tmp/results.txt"; then grep '^FAIL' "$tmp/results.txt"; exit 1; fi
  echo "differential-rv64: $(grep -c '^ok' "$tmp/results.txt") functions pass on RV64${RUN:+ under $RUN}"
  # constructs outside the fragment are refused (never an image)
  MP_TARGET=rv64-linux $EXE refuse >/dev/null || { echo "differential-rv64: refusal test failed"; exit 1; }
  # the lock-step I/O program
  mkdir -p "$tmp/io" && MP_TARGET=rv64-linux $EXE io "$tmp/io" > /dev/null || { echo "differential-rv64: the I/O program failed to compile"; exit 1; }
  io_drive "$tmp/io/io.elf" "$tmp/io/io.script"
  # the cost regression, as for x64: 4 more operations cost the same for a 4-word and a 64-word
  # struct passed by reference, and more for one passed by value
  cost_kinds="mut shr bmut bshr slm sls sla slma root lpm lps lpr"
  for k in s l; do for m in $cost_kinds val lpv; do for n in 2 6; do echo "$k-$m$n"; done; done; done \
    | MP_TARGET=rv64-linux xargs -P "$JOBS" -I{} sh -c "$EXE cost '$tmp' {} || echo {} >> '$tmp/cost-failed'"
  [ -e "$tmp/cost-failed" ] && { echo "differential-rv64: cost programs failed to compile"; exit 1; }
  for kind in $cost_kinds; do cost_check "$kind" || exit 1; done
  st=0; cost_check val >/dev/null || st=$?
  if [ "$st" != 1 ]; then echo "cost: by-value passing did not grow with the struct's size"; exit 1; fi
  echo "cost: by value grows with size (as it must)"
  exit 0
fi

ok=0
for m in $($EXE list-rv64-mutants); do
  sub="$($EXE list-rv64-mutant-funcs "$m")"
  # shellcheck disable=SC2086
  n="$(mutant_run genmut-rv64 "$m" "$tmp/$m" $sub)" || { ok=1; continue; }
  if [ "$n" = 0 ]; then echo "selftest: RV64 mutant $m NOT caught"; ok=1
  else echo "selftest: caught RV64 mutant $m ($n of $(echo $sub | wc -w) functions fail)"; fi
done
# Seeded bugs of the `do` translation, which are independent of the target because the term is
# wrong before any pass (Tests/Differential/DoFuncs.lean): each must disagree with its reference.
if ! $EXE domut | sed 's/^/selftest: do translation: /'; then ok=1; fi
exit "$ok"
