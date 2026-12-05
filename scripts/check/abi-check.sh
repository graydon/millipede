#!/usr/bin/env bash
# Checks the calls between compiled modules and C against the System V AMD64 calling convention.
# Tests/AbiCheck.lean compiles Tests/Abi/Lib.lean and Tests/Abi/Wide.lean to relocatable objects in
# .lake/test-abi, and this script links them with the C harness Tests/abicheck/harness.c, compiled by gcc
# -O1, and runs it. The harness calls each export through an assembly trampoline that checks the
# callee-saved registers and rsp, the hidden result address and the returned registers, and the
# exports call C functions that check their arguments and the stack alignment at entry and
# overwrite the caller-saved registers. With --selftest the harness runs under each of its mutants,
# stubs that break one rule of the convention, and each must make a case fail.
# The harness is linked by GNU ld and by ld.lld. Exit status 0 means every check passed.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
dir=.lake/test-abi
mp_build Tests.AbiCheck >/dev/null
[ -s "$dir/lib.o" ] || mp_lean Tests/AbiCheck.lean >/dev/null
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
# the cases that deviate from the convention today, each a -D flag of the harness
known=(-DKNOWN_PAIRARG=1 -DKNOWN_TRIARG=1)
objs=("$dir/lib.o")
if [ -s "$dir/wide.o" ]; then objs+=("$dir/wide.o"); known+=(-DWIDE)
else echo "abi-check: known deviation: exports of more than six argument words are refused"; fi
fail=0
# the harness linked by GNU ld as a position-dependent program and by ld.lld as a PIE
for link in "-no-pie" "-pie -fuse-ld=lld"; do
  # shellcheck disable=SC2086
  if ! "$CC_X64" $link -O1 -fno-omit-frame-pointer "${known[@]}" -o "$work/abi.exe" \
      Tests/abicheck/harness.c "${objs[@]}"; then
    echo "abi-check: FAIL: the link $link of the harness"; fail=1; continue
  fi
  echo "abi-check: linked with $link"
  if [ "${1:-}" = "--selftest" ]; then
    muts=(rbx swap align rdx retptr); [ -s "$dir/wide.o" ] && muts+=(stack)
    for m in "${muts[@]}"; do $RUN_X64 "$work/abi.exe" "$m" || fail=1; done
  else
    $RUN_X64 "$work/abi.exe" || fail=1
  fi
done
exit "$fail"
