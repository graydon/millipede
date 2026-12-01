#!/usr/bin/env bash
# Compares the 68020 model with qemu-m68k. Each hand-written case of Tests/M68kCoSim.lean is
# written as a static big-endian ELF32 executable by the project's ELF32 writer, run under
# `qemu-m68k` with its default CPU, and its exit status and standard output must equal what the
# Lean model computes from the same file through the ELF32 loader model and `M68k.linux`. The
# output of a case that does not exit by itself holds the registers it may use and the condition
# codes, so the final register state is compared too. A case the model says gets stuck must be
# killed by a signal.
#
#   scripts/targets/m68k-cosim.sh              run every case
#   scripts/targets/m68k-cosim.sh --selftest   require each seeded model bug to be caught: 1 a move to
#                                      memory stored little-endian, 2 X left unchanged by `addx`
#                                      and `subx`, 3 a byte branch displacement counted from the
#                                      branch instead of the branch plus 2, 4 the mode (d16,An)
#                                      decoded as (An)
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
QEMU="${QEMU_M68K:-qemu-m68k}"
mp_build Tests.M68kCoSim >/dev/null
ulimit -c 0
work=$(mktemp -d)
src=$(mktemp -d)
trap 'rm -rf "$work" "$src"' EXIT

run() {
  local bug="$1" dir="$work/$1" bad=0 n=0
  mkdir -p "$dir"
  cat > "$src/M68kCoSimEmit.lean" <<LEAN
import Tests.M68kCoSim
def main : IO Unit := Millipede.M68k.CoSim.emit "$dir" $bug
LEAN
  mp_lean --run "$src/M68kCoSimEmit.lean"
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
      echo "m68k-cosim: $(basename "$name"): qemu gives '$(echo "$got" | head -c 300 | tr '\n' ' ')', model '$(head -c 300 "$name.exp" | tr '\n' ' ')'"
    fi
  done
  if [ "$bad" -ne 0 ]; then echo "m68k-cosim: FAILED ($bad of $n cases differ)"; return 1; fi
  echo "m68k-cosim: OK ($n cases agree with ${QEMU})"
}

if [ "${1:-}" = "--selftest" ]; then
  ok=0
  for bug in 1 2 3 4; do
    if run "$bug" > "$work/log$bug" 2>&1; then
      echo "m68k-cosim selftest: seeded bug $bug NOT caught"; ok=1
    else
      echo "m68k-cosim selftest: caught seeded bug $bug ($(tail -1 "$work/log$bug"))"
    fi
  done
  exit "$ok"
fi
run 0
