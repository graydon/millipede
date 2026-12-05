#!/usr/bin/env bash
# Cross-checks the i386 encoder against three independent tools.
#  1. Lean prints, for every instruction of `sample` in Tests/X86.lean (each form of the subset
#     with 30 pseudo-random operand sets, plus every operation, condition, register and scale),
#     the bytes `encode` emits, a kind and the Intel-syntax text llvm-mc should assemble to them.
#  2. `llvm-mc -triple=i386 -show-encoding` assembles the texts of the non-branch instructions.
#     An instruction of kind `x` must assemble to exactly our bytes. One of kind `a` may assemble
#     to a shorter encoding, which llvm-objdump must then read as the same text as ours.
#  3. Our bytes, as one blob, are disassembled by llvm-objdump and by GNU objdump (i686), whose
#     text for each instruction must equal llvm-objdump's text of llvm-mc's bytes, with numbers
#     normalised. A branch must read as its mnemonic with the target at the offset we encoded.
# Exit status 0 means every tool agrees with every line.
#   scripts/targets/x86-encode-check.sh               normal run
#   scripts/targets/x86-encode-check.sh --selftest    require each seeded encoder bug to be caught
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/host.sh
LLVM_MC="${LLVM_MC:-llvm-mc}"
LLVM_OBJDUMP="${LLVM_OBJDUMP:-llvm-objdump}"
GNU_OBJDUMP="${GNU_OBJDUMP:-i686-linux-gnu-objdump}"

work=$(mktemp -d)
src=$(mktemp -d)
trap 'rm -rf "$work" "$src"' EXIT

# check <listing>: exit 0 iff all three tools agree with every line.
check() {
  local listing="$1"
  python3 -I - "$listing" "$work" <<'PY'
import sys
lines = [l.rstrip("\n").split("\t") for l in open(sys.argv[1]) if l.strip()]
w = sys.argv[2]
with open(w + "/in.s", "w") as f:
    f.write(".intel_syntax noprefix\n")
    for bs, kind, asm in lines:
        if kind != "b":
            f.write(asm + "\n")
with open(w + "/blob.bin", "wb") as f:
    for bs, kind, asm in lines:
        f.write(bytes.fromhex(bs))
PY
  "$LLVM_MC" -triple=i386 -show-encoding "$work/in.s" > "$work/mc.txt" 2> "$work/mc.err" || true
  python3 -I - "$work/mc.txt" "$work/mcblob.bin" <<'PY'
import re, sys
enc = re.findall(r"# encoding: \[([^\]]*)\]", open(sys.argv[1]).read())
with open(sys.argv[2], "wb") as f:
    for e in enc:
        f.write(bytes(int(x, 16) for x in re.findall(r"0x([0-9a-f]{2})", e)))
PY
  "$LLVM_OBJDUMP" -D -b binary --triple=i386 -M intel "$work/blob.bin" > "$work/llvm.txt" 2>/dev/null || \
    { llvm-objcopy -I binary -O elf32-i386 "$work/blob.bin" "$work/blob.o"
      "$LLVM_OBJDUMP" -D -j .data -M intel "$work/blob.o" > "$work/llvm.txt"; }
  llvm-objcopy -I binary -O elf32-i386 "$work/mcblob.bin" "$work/mcblob.o"
  "$LLVM_OBJDUMP" -D -j .data -M intel "$work/mcblob.o" > "$work/llvmmc.txt"
  "$GNU_OBJDUMP" -D -b binary -mi386 -M intel "$work/blob.bin" > "$work/gnu.txt"
  python3 -I - "$listing" "$work/mc.txt" "$work/mc.err" "$work/llvm.txt" "$work/gnu.txt" "$work/llvmmc.txt" <<'PY'
import re, sys
expected = [l.rstrip("\n").split("\t") for l in open(sys.argv[1]) if l.strip()]
mc = ["".join(re.findall(r"0x([0-9a-f]{2})", e))
      for e in re.findall(r"# encoding: \[([^\]]*)\]", open(sys.argv[2]).read())]
mcerr = open(sys.argv[3]).read().strip()
def lines(path):
    out = []
    for l in open(path):
        m = re.match(r"^\s*([0-9a-f]+):\s+((?:[0-9a-f]{2} )+)\s*(.*)$", l.rstrip("\n"))
        if m and not m.group(3).startswith("<"):
            out.append((int(m.group(1), 16), m.group(2).replace(" ", ""), m.group(3).strip()))
    return out
def join(ls):
    # objdump splits a long instruction over two lines, the second without text
    out = []
    for a, b, t in ls:
        if t == "" and out:
            out[-1] = (out[-1][0], out[-1][1] + b, out[-1][2])
        else:
            out.append((a, b, t))
    return out
llvm, gnu, llvmmc = join(lines(sys.argv[4])), join(lines(sys.argv[5])), join(lines(sys.argv[6]))
def num(m):
    v = int(m.group(1) + m.group(2), 0)
    return str(v % 2 ** 32 if v < 0 else v)
def norm(s):
    s = re.sub(r"\s*<[^>]*>$", "", s.strip().lower())
    s = s.split("#")[0].strip()
    s = re.sub(r"^(shl|shr|sar)\s+(\w+)$", r"\1 \2, 1", s)
    s = re.sub(r"ds:(0x[0-9a-f]+)", r"[\1]", s).replace(" ", "")
    s = re.sub(r"([a-z]{3})\*([1248])", r"\2*\1", s)
    s = s.replace("1*", "")
    s = re.sub(r"\[([^\]]*)\]", lambda m: "[" + m.group(1).replace("-", "+-") + "]", s)
    s = re.sub(r"(?<![\w.])(-?)(0x[0-9a-f]+|[0-9]+)\b", num, s)
    s = s.replace("+0]", "]").replace("[+", "[")
    return s
def branch(text, addr, size):
    m = re.match(r"^(j\w+|call)\s+(?:0x)?([0-9a-f]+)", text.strip())
    if not m: return text.strip()
    off = (int(m.group(2), 16) - addr - size + 2 ** 31) % 2 ** 32 - 2 ** 31
    return f"{m.group(1)} {off}"
bad = 0
def report(msg):
    global bad
    bad += 1
    if bad <= 20: print("x86-encode-check: " + msg)
if mcerr:
    report("llvm-mc errors:\n" + "\n".join(mcerr.splitlines()[:12]))
for name, got in (("llvm-objdump", llvm), ("GNU objdump", gnu)):
    if len(got) != len(expected):
        report(f"{name} gives {len(got)} instructions, {len(expected)} expected")
nb = sum(1 for e in expected if e[1] != "b")
if len(mc) != nb or len(llvmmc) != nb:
    report(f"llvm-mc gives {len(mc)} encodings ({len(llvmmc)} disassembled), {nb} expected")
addr = 0
k = 0
exact = alt = 0
# Mnemonic aliases: GNU and llvm name some conditions differently.
ALIAS = {"jnae": "jb", "jc": "jb", "jnb": "jae", "jnc": "jae", "jz": "je", "jnz": "jne",
         "jna": "jbe", "jnbe": "ja", "jnge": "jl", "jnl": "jge", "jng": "jle", "jnle": "jg",
         "setnae": "setb", "setc": "setb", "setnb": "setae", "setnc": "setae", "setz": "sete",
         "setnz": "setne", "setna": "setbe", "setnbe": "seta", "setnge": "setl", "setnl": "setge",
         "setng": "setle", "setnle": "setg", "sal": "shl"}
def alias(t):
    p = t.split(None, 1)
    if not p: return t
    return " ".join([ALIAS.get(p[0], p[0])] + p[1:])
for j, (bs, kind, asm) in enumerate(expected):
    size = len(bs) // 2
    if kind == "b":
        want = alias(asm)
        for name, got in (("llvm-objdump", llvm), ("GNU objdump", gnu)):
            if j < len(got):
                a, b, t = got[j]
                if a != addr or b != bs or alias(branch(t, a, size)) != want:
                    report(f"#{j} {name}: our bytes {bs} read as '{t}' at {a:#x}, expected '{asm}'")
    elif k < len(mc):
        me = mc[k]
        mt = llvmmc[k][2] if k < len(llvmmc) else "?"
        if me == bs: exact += 1
        elif kind == "a": alt += 1
        else: report(f"#{j} llvm-mc: '{asm}' assembles to {me}, our bytes {bs}")
        for name, got in (("llvm-objdump", llvm), ("GNU objdump", gnu)):
            if j < len(got):
                a, b, t = got[j]
                if a != addr or b != bs or norm(alias(t)) != norm(alias(mt)):
                    report(f"#{j} {name}: our bytes {bs} read as '{t}' at {a:#x}, llvm-mc's bytes as '{mt}'")
        k += 1
    addr += size
if bad:
    print(f"x86-encode-check: FAILED ({bad} mismatches of {len(expected)})"); sys.exit(1)
print(f"x86-encode-check: OK ({len(expected)} instructions agree with llvm-mc ({exact} byte for byte, {alt} as a longer form of the same instruction), llvm-objdump and GNU objdump)")
PY
}

emit() {  # emit <bug>: the listing with seeded encoder bug <bug> (0: none)
  cat > "$src/X86Emit.lean" <<LEAN
import Tests.X86
def main : IO Unit := Millipede.X86.Tests.printListing $1
LEAN
  mp_lean --run "$src/X86Emit.lean"
}

mp_build Tests.X86 >/dev/null
if [ "${1:-}" = "--selftest" ]; then
  ok=0
  for bug in 1 2; do
    emit "$bug" > "$work/bug$bug.tsv"
    if check "$work/bug$bug.tsv" > "$work/bug$bug.log" 2>&1; then
      echo "x86-encode-check selftest: seeded bug $bug NOT caught"; ok=1
    else
      echo "x86-encode-check selftest: caught seeded bug $bug ($(grep -c '^x86-encode-check: #' "$work/bug$bug.log" || true)+ mismatches)"
    fi
  done
  exit "$ok"
fi
emit 0 > "$work/listing.tsv"
check "$work/listing.tsv"
