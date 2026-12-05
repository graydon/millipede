#!/usr/bin/env bash
# Compares the Thumb-2 model with qemu-arm. Each hand-written case of Tests/ThumbCoSim.lean is
# written as a static ELF32 executable by the project's ELF32 writer, run under
# `qemu-arm -cpu cortex-m3`, and its exit status and standard output must equal what the Lean
# model computes from the same file through the ELF32 loader model and `Thumb.linux`. The output
# of a case that does not exit by itself holds the registers it may use and the flags, so the
# final register state is compared too. A case the model says gets stuck must be killed by a
# signal.
#
#   scripts/targets/thumb-cosim.sh              run every case
#   scripts/targets/thumb-cosim.sh --selftest   require each seeded model bug to be caught: 1 modified
#                                       immediates expanded wrongly, 2 the carry of `cmp`
#                                       inverted, 3 branch targets counted from the branch
#                                       instead of pc + 4, 4 a 32-bit prefix decoded as 16 bits
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
QEMU="${QEMU_ARM:-qemu-arm -cpu cortex-m3}"
mp_build Tests.ThumbCoSim >/dev/null
ulimit -c 0
work=$(mktemp -d)
src=$(mktemp -d)
trap 'rm -rf "$work" "$src"' EXIT

run() {
  local bug="$1" dir="$work/$1" bad=0 n=0
  mkdir -p "$dir"
  cat > "$src/ThumbCoSimEmit.lean" <<LEAN
import Tests.ThumbCoSim
def main : IO Unit := Millipede.Thumb.CoSim.emit "$dir" $bug
LEAN
  mp_lean --run "$src/ThumbCoSimEmit.lean"
  for elf in "$dir"/*.elf; do
    local name="${elf%.elf}"
    chmod +x "$elf"
    n=$((n + 1))
    local st=0
    { $QEMU "$elf" < "$name.in" > "$name.out" 2> "$name.err"; } 2>/dev/null || st=$?
    local got
    if [ "$st" -ge 128 ] || grep -q "unhandled CPU exception" "$name.err"; then got="fault"
    else got=$(printf 'exit %s\n%s\n' "$st" "$(xxd -p "$name.out" | tr -d '\n')")
    fi
    if [ "$got" != "$(cat "$name.exp")" ]; then
      bad=$((bad + 1))
      echo "thumb-cosim: $(basename "$name"): qemu gives '$(echo "$got" | head -c 200 | tr '\n' ' ')', model '$(head -c 200 "$name.exp" | tr '\n' ' ')'"
    fi
  done
  if [ "$bad" -ne 0 ]; then echo "thumb-cosim: FAILED ($bad of $n cases differ)"; return 1; fi
  echo "thumb-cosim: OK ($n cases agree with ${QEMU})"
}

if [ "${1:-}" = "--selftest" ]; then
  ok=0
  for bug in 1 2 3 4; do
    if run "$bug" > "$work/log$bug" 2>&1; then
      echo "thumb-cosim selftest: seeded bug $bug NOT caught"; ok=1
    else
      echo "thumb-cosim selftest: caught seeded bug $bug ($(tail -1 "$work/log$bug"))"
    fi
  done
  exit "$ok"
fi
run 0
