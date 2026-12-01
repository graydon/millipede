#!/usr/bin/env bash
# Cross-checks the RV32 encoder against independent tools, for RV32I and RV32E.
#  1. Lean prints, for every instruction of `sample` in Tests/RV32.lean (each form of the subset
#     with 60 pseudo-random operand sets, plus every operation, condition and width), the word
#     `encode` emits, the text `llvm-mc` should assemble to that word (pc-relative operands as
#     offsets), the text llvm-objdump should print for it (`-M numeric -M no-aliases`) and the
#     text GNU `as` should assemble to it (pc-relative operands relative to `.`).
#  2. `llvm-mc -triple=riscv32 -mattr=+m` (`+e,+m` for RV32E) assembles the first texts; every
#     word must equal ours.
#  3. Our words, as one little-endian blob at 0x200000, are disassembled by llvm-objdump; every
#     line must read as the second text, with numbers compared by value and `<sym>` dropped.
#  4. When riscv64-linux-gnu-as is installed, it assembles the third texts with
#     `-march=rv32im` (`rv32em`); the words of its object must equal ours.
# Exit status 0 means every tool agrees with every line.
#   scripts/targets/rv32-encode-check.sh               normal run
#   scripts/targets/rv32-encode-check.sh --selftest    require each seeded encoder bug to be caught
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
LLVM_MC="${LLVM_MC:-llvm-mc}"
LLVM_OBJDUMP="${LLVM_OBJDUMP:-llvm-objdump}"
LLVM_OBJCOPY="${LLVM_OBJCOPY:-llvm-objcopy}"
GNU_AS="${GNU_AS_RV:-riscv64-linux-gnu-as}"
GNU_OBJCOPY="${GNU_OBJCOPY_RV:-riscv64-linux-gnu-objcopy}"
if ! command -v "$GNU_AS" >/dev/null || ! command -v "$GNU_OBJCOPY" >/dev/null; then GNU_AS=""; fi

work=$(mktemp -d)
src=$(mktemp -d)
trap 'rm -rf "$work" "$src"' EXIT

# check <listing> <e>: exit 0 iff every oracle agrees with every line; <e> is 1 for RV32E.
check() {
  local listing="$1" attr="+m" march="rv32im" mabi="ilp32"
  if [ "$2" = 1 ]; then attr="+e,+m"; march="rv32em"; mabi="ilp32e"; fi
  cut -f2 "$listing" > "$work/in.s"
  "$LLVM_MC" -triple=riscv32 -mattr="$attr" -show-encoding "$work/in.s" > "$work/mc.txt" 2> "$work/mc.err" || true
  python3 -I - "$listing" "$work/blob.bin" <<'PY'
import sys
with open(sys.argv[2], "wb") as f:
    for l in open(sys.argv[1]):
        if l.strip():
            f.write(int(l.split("\t")[0], 16).to_bytes(4, "little"))
PY
  (cd "$work" && "$LLVM_OBJCOPY" -I binary -O elf32-littleriscv blob.bin blob.o)
  "$LLVM_OBJDUMP" -D -j .data --mattr="$attr" -M numeric -M no-aliases --adjust-vma=0x200000 "$work/blob.o" \
    > "$work/objdump.txt"
  : > "$work/gnu.bin"; : > "$work/gnu.err"
  if [ -n "$GNU_AS" ]; then
    cut -f4 "$listing" > "$work/gnu.s"
    if "$GNU_AS" -march="$march" -mabi="$mabi" -mno-relax "$work/gnu.s" -o "$work/gnu.o" 2> "$work/gnu.err"; then
      "$GNU_OBJCOPY" -O binary -j .text "$work/gnu.o" "$work/gnu.bin"
    fi
  fi
  python3 -I - "$listing" "$work/mc.txt" "$work/mc.err" "$work/objdump.txt" "$work/gnu.bin" "$work/gnu.err" "${GNU_AS:+1}" <<'PY'
import re, sys
expected = [l.rstrip("\n").split("\t") for l in open(sys.argv[1]) if l.strip()]
def norm(s):
    s = re.sub(r"<[^>]*>", "", s)
    s = re.sub(r"(?<![\w.])(-?)(0x[0-9a-f]+|[0-9]+)\b",
               lambda m: str(int(m.group(1) + m.group(2), 0)), s)
    return re.sub(r"\s+", " ", s.strip())
mc = [int("".join(reversed(re.findall(r"0x([0-9a-f]{2})", m))), 16)
      for m in re.findall(r"encoding: \[([^\]]*)\]", open(sys.argv[2]).read())]
mcerr = open(sys.argv[3]).read().strip()
od = []
for l in open(sys.argv[4]):
    m = re.match(r"^\s*([0-9a-f]+):\s+([0-9a-f]{8})\s+(.*)$", l.rstrip("\n"))
    if m:
        od.append((int(m.group(1), 16), int(m.group(2), 16), norm(m.group(3))))
gnu_on = len(sys.argv) > 7 and sys.argv[7] == "1"
gb = open(sys.argv[5], "rb").read()
gnu = [int.from_bytes(gb[k:k + 4], "little") for k in range(0, len(gb), 4)]
gnuerr = open(sys.argv[6]).read().strip()
bad = 0
def report(msg):
    global bad
    bad += 1
    if bad <= 20: print("rv32-encode-check: " + msg)
if mcerr:
    report("llvm-mc errors:\n" + "\n".join(mcerr.splitlines()[:12]))
if len(mc) != len(expected):
    report(f"llvm-mc assembled {len(mc)} instructions, {len(expected)} expected")
if len(od) != len(expected):
    report(f"llvm-objdump disassembled {len(od)} instructions, {len(expected)} expected")
if gnu_on:
    if gnuerr:
        report("GNU as errors:\n" + "\n".join(gnuerr.splitlines()[:12]))
    if len(gnu) != len(expected):
        report(f"GNU as assembled {len(gnu)} instructions, {len(expected)} expected")
for k, (w, asm, dis, gas) in enumerate(expected):
    w = int(w, 16)
    if k < len(mc) and mc[k] != w:
        report(f"#{k} llvm-mc: '{asm}' assembles to {mc[k]:08x}, our word {w:08x}")
    if k < len(od):
        a, ow, t = od[k]
        if a != 0x200000 + 4 * k or ow != w or t != norm(dis):
            report(f"#{k} llvm-objdump: our word {w:08x} reads as '{t}', model text '{norm(dis)}'")
    if gnu_on and k < len(gnu) and gnu[k] != w:
        report(f"#{k} GNU as: '{gas}' assembles to {gnu[k]:08x}, our word {w:08x}")
tools = "llvm-mc, llvm-objdump" + (" and GNU as" if gnu_on else "")
if bad:
    print(f"rv32-encode-check: FAILED ({bad} mismatches of {len(expected)})"); sys.exit(1)
print(f"rv32-encode-check: OK ({len(expected)} instructions agree with {tools})")
PY
}

emit() {  # emit <e> <bug>: the listing of RV32E (1) or RV32I (0) with seeded encoder bug <bug>
  local e=false
  if [ "$1" = 1 ]; then e=true; fi
  cat > "$src/RV32Emit.lean" <<LEAN
import Tests.RV32
def main : IO Unit := Millipede.RV32.Tests.printListing $e $2
LEAN
  mp_lean --run "$src/RV32Emit.lean"
}

mp_build Tests.RV32 >/dev/null
if [ "${1:-}" = "--selftest" ]; then
  ok=0
  for bug in 1 2 3 4 5 6; do
    emit 0 "$bug" > "$work/bug$bug.tsv"
    if check "$work/bug$bug.tsv" 0 > "$work/bug$bug.log" 2>&1; then
      echo "rv32-encode-check selftest: seeded bug $bug NOT caught"; ok=1
    else
      echo "rv32-encode-check selftest: caught seeded bug $bug ($(grep -c '^rv32-encode-check: #' "$work/bug$bug.log" || true)+ mismatches)"
    fi
  done
  exit "$ok"
fi
for e in 0 1; do
  emit "$e" 0 > "$work/listing$e.tsv"
  printf '%s ' "$([ "$e" = 1 ] && echo RV32E || echo RV32I)"
  check "$work/listing$e.tsv" "$e"
done
