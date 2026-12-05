#!/usr/bin/env bash
# Cross-checks the 68020 encoder against three independent tools.
#  1. Lean prints, for every instruction of `sample` in Tests/M68k.lean (each form of the subset
#     with 50 pseudo-random operand sets, plus every operation, condition and size), the bytes
#     `bytes` emits, the text GNU `as` should assemble to those bytes, and whether `llvm-mc`
#     parses that text.
#  2. `m68k-linux-gnu-as -mcpu=68020` assembles every text; its listing gives each line's bytes,
#     which must equal ours.
#  3. `llvm-mc -triple=m68k -mcpu=M68020 -show-encoding` assembles the texts it parses; every
#     encoding must equal ours. Its disassembler is not used, since LLVM 19 does not disassemble
#     most of the subset.
#  4. Our bytes, as one blob, are disassembled by GNU objdump, whose mnemonic for each instruction
#     must be the one of our text, at the address our lengths give.
# Exit status 0 means every tool agrees with every line.
#   scripts/targets/m68k-encode-check.sh               normal run
#   scripts/targets/m68k-encode-check.sh --selftest    require each seeded encoder bug to be caught
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
GNU_AS="${GNU_AS:-m68k-linux-gnu-as}"
GNU_OBJDUMP="${GNU_OBJDUMP:-m68k-linux-gnu-objdump}"
LLVM_MC="${LLVM_MC:-llvm-mc}"

work=$(mktemp -d)
src=$(mktemp -d)
trap 'rm -rf "$work" "$src"' EXIT

# check <listing>: exit 0 iff all three tools agree with every line.
check() {
  local listing="$1"
  cut -f2 "$listing" > "$work/in.s"
  "$GNU_AS" -mcpu=68020 -al="$work/gas.lst" -o "$work/gas.o" "$work/in.s" 2> "$work/gas.err" || true
  awk -F'\t' '$3 == 1 { print $2 }' "$listing" > "$work/llvm.s"
  "$LLVM_MC" -triple=m68k -mcpu=M68020 -show-encoding "$work/llvm.s" > "$work/mc.txt" 2> "$work/mc.err" || true
  python3 -I - "$listing" "$work/blob.bin" <<'PY'
import sys
with open(sys.argv[2], "wb") as f:
    for l in open(sys.argv[1]):
        if l.strip():
            f.write(bytes.fromhex(l.split("\t")[0]))
PY
  "$GNU_OBJDUMP" -D -b binary -m m68k:68020 "$work/blob.bin" > "$work/gnu.txt"
  python3 -I - "$listing" "$work/gas.lst" "$work/gas.err" "$work/mc.txt" "$work/mc.err" "$work/gnu.txt" <<'PY'
import re, sys
expected = [l.rstrip("\n").split("\t") for l in open(sys.argv[1]) if l.strip()]
# The GNU listing: a line `N ADDR HEX...  text` starts source line N, and `N      HEX...`
# continues its bytes.
gas = {}
for l in open(sys.argv[2]):
    m = re.match(r"^\s*(\d+) ([0-9a-f]{4}) ((?:[0-9A-F]{4} ?)+)", l)
    if m:
        gas[int(m.group(1))] = m.group(3).replace(" ", "").lower(); continue
    m = re.match(r"^\s*(\d+)      ((?:[0-9A-F]{4} ?)+)", l)
    if m and int(m.group(1)) in gas:
        gas[int(m.group(1))] += m.group(2).replace(" ", "").lower()
gaserr = open(sys.argv[3]).read().strip()
mc = ["".join(re.findall(r"0x([0-9a-f]{2})", e))
      for e in re.findall(r"; encoding: \[([^\]]*)\]", open(sys.argv[4]).read())]
mcerr = open(sys.argv[5]).read().strip()
gnu = []
for l in open(sys.argv[6]):
    m = re.match(r"^\s*([0-9a-f]+):\s+((?:[0-9a-f]{4} ?)+)\s+(\S.*)$", l.rstrip("\n"))
    if m:
        gnu.append((int(m.group(1), 16), m.group(3).split()[0]))
# The objdump mnemonic of our text: the size suffix joined to the name, `s` for a byte branch,
# and `divul` for the 32-bit division.
def mnem(t):
    m = t.split()[0]
    m = re.sub(r"^(b\w+|bra|bsr)\.b$", r"\1.s", m)
    m = m.replace(".", "")
    return {"divul": "divull"}.get(m, m)
bad = 0
def report(msg):
    global bad
    bad += 1
    if bad <= 20: print("m68k-encode-check: " + msg)
if gaserr:
    report("GNU as errors:\n" + "\n".join(gaserr.splitlines()[:12]))
if mcerr:
    report("llvm-mc errors:\n" + "\n".join(mcerr.splitlines()[:12]))
nllvm = sum(1 for e in expected if e[2] == "1")
if len(mc) != nllvm:
    report(f"llvm-mc gives {len(mc)} instructions, {nllvm} expected")
addr, k_mc, k_gnu = 0, 0, 0
gnu_at = dict(gnu)
for k, (bs, text, llvm) in enumerate(expected):
    if gas.get(k + 1) != bs:
        report(f"#{k} GNU as: '{text}' assembles to {gas.get(k + 1)}, our bytes {bs}")
    if llvm == "1":
        if k_mc < len(mc) and mc[k_mc] != bs:
            report(f"#{k} llvm-mc: '{text}' assembles to {mc[k_mc]}, our bytes {bs}")
        k_mc += 1
    if gnu_at.get(addr) != mnem(text):
        report(f"#{k} GNU objdump: our bytes {bs} at {addr:#x} read as '{gnu_at.get(addr)}', text '{text}'")
    addr += len(bs) // 2
if bad:
    print(f"m68k-encode-check: FAILED ({bad} mismatches of {len(expected)})"); sys.exit(1)
print(f"m68k-encode-check: OK ({len(expected)} instructions agree with GNU as and GNU objdump, "
      f"{nllvm} of them with llvm-mc)")
PY
}

emit() {  # emit <bug>: the listing with seeded encoder bug <bug> (0: none)
  cat > "$src/M68kEmit.lean" <<LEAN
import Tests.M68k
def main : IO Unit := Millipede.M68k.Tests.printListing $1
LEAN
  mp_lean --run "$src/M68kEmit.lean"
}

mp_build Tests.M68k >/dev/null
if [ "${1:-}" = "--selftest" ]; then
  ok=0
  for bug in 1 2 3 4; do
    emit "$bug" > "$work/bug$bug.tsv"
    if check "$work/bug$bug.tsv" > "$work/bug$bug.log" 2>&1; then
      echo "m68k-encode-check selftest: seeded bug $bug NOT caught"; ok=1
    else
      echo "m68k-encode-check selftest: caught seeded bug $bug ($(grep -c '^m68k-encode-check: #' "$work/bug$bug.log" || true)+ mismatches)"
    fi
  done
  exit "$ok"
fi
emit 0 > "$work/listing.tsv"
check "$work/listing.tsv"
