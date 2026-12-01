#!/usr/bin/env bash
# Cross-checks the Thumb-2 encoder against three independent tools.
#  1. Lean prints, for every instruction of `sample` in Tests/Thumb.lean (each form of the subset
#     with 50 pseudo-random operand sets, plus every operation, shift, condition and width), the
#     bytes `bytes` emits and the text `llvm-mc` should assemble to those bytes.
#  2. `llvm-mc -triple=thumbv7m -show-encoding` assembles the texts; every encoding must equal ours.
#  3. Our bytes, as one blob, are disassembled by llvm-objdump, whose text for each instruction
#     must be the text llvm-mc prints for it, with branch targets compared as offsets, and by GNU
#     objdump `-M force-thumb`, whose mnemonic for each instruction must be llvm's.
# Exit status 0 means every tool agrees with every line.
#   scripts/targets/thumb-encode-check.sh               normal run
#   scripts/targets/thumb-encode-check.sh --selftest    require each seeded encoder bug to be caught
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
LLVM_MC="${LLVM_MC:-llvm-mc}"
LLVM_OBJDUMP="${LLVM_OBJDUMP:-llvm-objdump}"
GNU_OBJDUMP="${GNU_OBJDUMP:-arm-linux-gnueabihf-objdump}"

work=$(mktemp -d)
src=$(mktemp -d)
trap 'rm -rf "$work" "$src"' EXIT

# check <listing>: exit 0 iff all three tools agree with every line.
check() {
  local listing="$1"
  cut -f2 "$listing" > "$work/in.s"
  "$LLVM_MC" -triple=thumbv7m -show-encoding "$work/in.s" > "$work/mc.txt" 2> "$work/mc.err" || true
  python3 -I - "$listing" "$work/blob.bin" <<'PY'
import sys
with open(sys.argv[2], "wb") as f:
    for l in open(sys.argv[1]):
        if l.strip():
            f.write(bytes.fromhex(l.split("\t")[0]))
PY
  "$LLVM_OBJDUMP" -D -b binary --triple=thumbv7m "$work/blob.bin" > "$work/llvm.txt" 2>/dev/null || \
    { llvm-objcopy -I binary -O elf32-littlearm "$work/blob.bin" "$work/blob.o"
      "$LLVM_OBJDUMP" -D -j .data --triple=thumbv7m "$work/blob.o" > "$work/llvm.txt"; }
  "$GNU_OBJDUMP" -D -b binary -marm -M force-thumb "$work/blob.bin" > "$work/gnu.txt"
  python3 -I - "$listing" "$work/mc.txt" "$work/mc.err" "$work/llvm.txt" "$work/gnu.txt" <<'PY'
import re, sys
expected = [l.rstrip("\n").split("\t") for l in open(sys.argv[1]) if l.strip()]
mctext = open(sys.argv[2]).read()
mc = [(t.strip(), "".join(re.findall(r"0x([0-9a-f]{2})", e)))
      for t, e in re.findall(r"^\s*([^@\n]*?)\s*@ encoding: \[([^\]]*)\]", mctext, re.M)]
mcerr = open(sys.argv[3]).read().strip()
def lines(path):
    out = []
    for l in open(path):
        m = re.match(r"^\s*([0-9a-f]+):\s+((?:[0-9a-f]{4} ?)+)\s+(.*)$", l.rstrip("\n"))
        if m and not m.group(3).startswith("<"):
            out.append((int(m.group(1), 16), m.group(3).split(";")[0].split("@")[0].strip()))
    return out
llvm, gnu = lines(sys.argv[4]), lines(sys.argv[5])
def norm(s):
    s = re.sub(r"\s+", " ", s.strip())
    return re.sub(r"(?<![\w.])(-?)(0x[0-9a-f]+|[0-9]+)\b", lambda m: str(int(m.group(1) + m.group(2), 0)), s)
def branch(text, addr):
    text = re.sub(r"\s*<[^>]*>$", "", text.strip())
    m = re.match(r"^(b\w*(?:\.w)?|bl)\s+(?:#)?(0x[0-9a-f]+|-?[0-9]+)$", text)
    if m and addr is not None:
        off = (int(m.group(2), 0) - addr - 4 + 2 ** 31) % 2 ** 32 - 2 ** 31
        return f"{m.group(1)} #{off}"
    return text
# GNU objdump prints a shift by an immediate as `mov` with a shifted operand, and the conditions
# cs and cc as such where llvm prints hs and lo.
ALIAS = {"lsl": "mov", "lsr": "mov", "asr": "mov", "lsls": "movs", "lsrs": "movs", "asrs": "movs",
         "bhs": "bcs", "blo": "bcc"}
def mnem(s):
    m = re.sub(r"\.(w|n)$", "", s.split()[0]) if s.split() else ""
    if m in ALIAS and not (m.startswith(("l", "a")) and s.count(",") == 2 and "#" not in s):
        return ALIAS[m]
    return m
bad = 0
def report(msg):
    global bad
    bad += 1
    if bad <= 20: print("thumb-encode-check: " + msg)
if mcerr:
    report("llvm-mc errors:\n" + "\n".join(mcerr.splitlines()[:12]))
for name, got in (("llvm-mc", mc), ("llvm-objdump", llvm), ("GNU objdump", gnu)):
    if len(got) != len(expected):
        report(f"{name} gives {len(got)} instructions, {len(expected)} expected")
addr = 0
for k, (bs, asm) in enumerate(expected):
    if k < len(mc):
        mt, me = mc[k]
        if me != bs:
            report(f"#{k} llvm-mc: '{asm}' assembles to {me}, our bytes {bs}")
        if k < len(llvm):
            a, t = llvm[k]
            if a != addr or norm(branch(t, a)) != norm(mt):
                report(f"#{k} llvm-objdump: our bytes {bs} read as '{t}' at {a:#x}, llvm-mc text '{mt}'")
        if k < len(gnu):
            a, t = gnu[k]
            if a != addr or mnem(t) != mnem(mt):
                report(f"#{k} GNU objdump: our bytes {bs} read as '{t}' at {a:#x}, llvm-mc text '{mt}'")
    addr += len(bs) // 2
if bad:
    print(f"thumb-encode-check: FAILED ({bad} mismatches of {len(expected)})"); sys.exit(1)
print(f"thumb-encode-check: OK ({len(expected)} instructions agree with llvm-mc, llvm-objdump and GNU objdump)")
PY
}

emit() {  # emit <bug>: the listing with seeded encoder bug <bug> (0: none)
  cat > "$src/ThumbEmit.lean" <<LEAN
import Tests.Thumb
def main : IO Unit := Millipede.Thumb.Tests.printListing $1
LEAN
  mp_lean --run "$src/ThumbEmit.lean"
}

mp_build Tests.Thumb >/dev/null
if [ "${1:-}" = "--selftest" ]; then
  ok=0
  for bug in 1 2 3 4; do
    emit "$bug" > "$work/bug$bug.tsv"
    if check "$work/bug$bug.tsv" > "$work/bug$bug.log" 2>&1; then
      echo "thumb-encode-check selftest: seeded bug $bug NOT caught"; ok=1
    else
      echo "thumb-encode-check selftest: caught seeded bug $bug ($(grep -c '^thumb-encode-check: #' "$work/bug$bug.log" || true)+ mismatches)"
    fi
  done
  exit "$ok"
fi
emit 0 > "$work/listing.tsv"
check "$work/listing.tsv"
