#!/usr/bin/env bash
# Compares the i386 model with qemu-i386. Each hand-written case of Tests/X86CoSim.lean is
# written as a static ELF32 executable by the project's ELF32 writer, run under `qemu-i386`, and
# its exit status and standard output must equal what the Lean model computes from the same file
# through the ELF32 loader model and `X86.linux`. The output of a case that does not exit by
# itself holds the registers, the flags and a scratch area of results, so the final register
# state is compared too. A case the model says gets stuck must be killed by a signal.
#
#   scripts/targets/x86-cosim.sh              run every case
#   scripts/targets/x86-cosim.sh --selftest   require each seeded model bug to be caught: 1 the carry of
#                                     `sub` and `cmp` inverted, 2 the 8-bit displacement of `jcc`
#                                     and `jmp` zero-extended, 3 a shift count in `cl` taken
#                                     modulo 64 instead of 32
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
QEMU="${QEMU_I386:-qemu-i386}"
mp_build Tests.X86CoSim >/dev/null
ulimit -c 0
work=$(mktemp -d)
src=$(mktemp -d)
trap 'rm -rf "$work" "$src"' EXIT

run() {
  local bug="$1" dir="$work/$1" bad=0 n=0
  mkdir -p "$dir"
  cat > "$src/X86CoSimEmit.lean" <<LEAN
import Tests.X86CoSim
def main : IO Unit := Millipede.X86.CoSim.emit "$dir" $bug
LEAN
  mp_lean --run "$src/X86CoSimEmit.lean"
  for elf in "$dir"/*.elf; do
    local name="${elf%.elf}"
    chmod +x "$elf"
    n=$((n + 1))
    local st=0
    { $QEMU "$elf" < "$name.in" > "$name.out" 2> "$name.err"; } 2>/dev/null || st=$?
    local got
    if [ "$st" -ge 128 ]; then got="fault"
    else got=$(printf 'exit %s\n%s\n' "$st" "$(xxd -p "$name.out" | tr -d '\n')")
    fi
    if [ "$got" != "$(cat "$name.exp")" ]; then
      bad=$((bad + 1))
      echo "x86-cosim: $(basename "$name"): qemu gives '$(echo "$got" | head -c 400 | tr '\n' ' ')', model '$(head -c 400 "$name.exp" | tr '\n' ' ')'"
    fi
  done
  if [ "$bad" -ne 0 ]; then echo "x86-cosim: FAILED ($bad of $n cases differ)"; return 1; fi
  echo "x86-cosim: OK ($n cases agree with ${QEMU})"
}

if [ "${1:-}" = "--selftest" ]; then
  ok=0
  for bug in 1 2 3; do
    if run "$bug" > "$work/log$bug" 2>&1; then
      echo "x86-cosim selftest: seeded bug $bug NOT caught"; ok=1
    else
      echo "x86-cosim selftest: caught seeded bug $bug ($(tail -1 "$work/log$bug"))"
    fi
  done
  exit "$ok"
fi
run 0
