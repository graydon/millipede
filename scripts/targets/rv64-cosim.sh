#!/usr/bin/env bash
# Compares the RV64 model with qemu-riscv64. Each hand-written case of Tests/RV64CoSim.lean is
# written as a static ELF executable by the project's ELF writer, run under qemu-riscv64 without
# the compressed extension, and its exit status and standard output must equal what the Lean
# model computes from the same file through the ELF loader model and `RV64.linux`. The output of
# a case that does not exit by itself holds the registers it may use, so the final register
# state is compared too. A case the model says gets stuck must be killed by a signal.
#
#   scripts/targets/rv64-cosim.sh              run every case
#   scripts/targets/rv64-cosim.sh --selftest   require each seeded model bug to be caught: 1 immediates
#                                      zero-extended, 2 `sltu` compares signed, 3 `x0` writable,
#                                      4 branch and `jal` offsets counted in words
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
QEMU="${QEMU_RV64:-qemu-riscv64 -cpu rv64,c=false}"
mp_build Tests.RV64CoSim >/dev/null
ulimit -c 0
work=$(mktemp -d)
src=$(mktemp -d)
trap 'rm -rf "$work" "$src"' EXIT

# run <bug>: emit the cases with model bug <bug> into $work/<bug>, run them and compare; prints
# one line per mismatch and exits 1 if there is any.
run() {
  local bug="$1" dir="$work/$1" bad=0 n=0
  mkdir -p "$dir"
  cat > "$src/RV64CoSimEmit.lean" <<LEAN
import Tests.RV64CoSim
def main : IO Unit := Millipede.RV64.CoSim.emit "$dir" $bug
LEAN
  mp_lean --run "$src/RV64CoSimEmit.lean"
  for elf in "$dir"/*.elf; do
    local name="${elf%.elf}"
    chmod +x "$elf"
    n=$((n + 1))
    local st=0
    { $QEMU "$elf" < "$name.in" > "$name.out" 2> "$name.err"; } 2>/dev/null || st=$?
    local got
    # Linux kills a faulting program by a signal; qemu-user stops at an exception that it does
    # not turn into one, such as a misaligned jump target, with a message and status 1.
    if [ "$st" -ge 128 ] || grep -q "unhandled CPU exception" "$name.err"; then got="fault"
    else got=$(printf 'exit %s\n%s\n' "$st" "$(xxd -p "$name.out" | tr -d '\n')")
    fi
    if [ "$got" != "$(cat "$name.exp")" ]; then
      bad=$((bad + 1))
      echo "rv64-cosim: $(basename "$name"): qemu gives '$(echo "$got" | head -c 200 | tr '\n' ' ')', model '$(head -c 200 "$name.exp" | tr '\n' ' ')'"
    fi
  done
  if [ "$bad" -ne 0 ]; then echo "rv64-cosim: FAILED ($bad of $n cases differ)"; return 1; fi
  echo "rv64-cosim: OK ($n cases agree with ${QEMU%% *})"
}

if [ "${1:-}" = "--selftest" ]; then
  ok=0
  for bug in 1 2 3 4; do
    if run "$bug" > "$work/log$bug" 2>&1; then
      echo "rv64-cosim selftest: seeded bug $bug NOT caught"; ok=1
    else
      echo "rv64-cosim selftest: caught seeded bug $bug ($(tail -1 "$work/log$bug"))"
    fi
  done
  exit "$ok"
fi
run 0
