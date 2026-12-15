#!/usr/bin/env python3
"""Seed a calling-convention bug into one function of an ELF relocatable object.

usage: seed.py BUG IN.o OUT.o FUNCTION [ARCH]

ARCH is x86_64, the default, aarch64 or riscv64.

The bug is applied by rewriting the text of instructions of FUNCTION as objdump prints them,
assembling each rewritten instruction with `as`, and patching its bytes in place, padded with
`nop` when the new encoding is shorter. A rewrite that would change the length of the code is
refused, and so is a bug that finds nothing to rewrite, so a seed never silently does nothing.

The bugs are the following.
  swap-args        swap rdi and rsi in every instruction, which is the function compiled with its
                   first two argument registers exchanged
  clobber-rbx      restore rbx with `pop %rcx` instead of `pop %rbx`, so rbx is not preserved
  misalign         grow every `sub`/`add` of an immediate to rsp by 8, so rsp is off by 8 at a call
  hidden-result    return rsi in rax instead of the hidden result pointer rdi
  unsigned-compare read every signed comparison as unsigned: `setl` as `setb`, `jge` as `jae`
  missing-sext     shift right logically where the code shifts arithmetically, `shr` for `sar`,
                   so a 32-bit value is zero-extended where it should be sign-extended

On aarch64 and riscv64 the bugs are swap-args, which exchanges the first two argument registers,
clobber-saved, which restores the first callee-saved register the function uses into a scratch
register, and misalign, which grows the inner frame of the function by 8 bytes, so sp is off by 8
at a call, and hidden-pointer, which moves the hidden result pointer of the first call of C that
returns through one into another register than the one the callee reads it from: `x9` for `x8`
on aarch64 and `t0` for `a0` on riscv64. On both, unsigned-compare reads every signed comparison
as unsigned: the conditions lt, le, gt and ge as lo, ls, hi and hs on aarch64, and `slt` as `sltu`
on riscv64, and missing-sext shifts right logically where the code shifts arithmetically, `lsr` for
`asr` and `srl` for `sra`.
"""
import os
import re
import subprocess
import sys
import tempfile


def swap_args(text):
    swap = {"di": "si", "si": "di"}
    return re.sub(r"%(r|e)?(di|si)(l)?\b",
                  lambda m: "%" + (m.group(1) or "") + swap[m.group(2)] + (m.group(3) or ""), text)


def clobber_rbx(text):
    return re.sub(r"^pop\s+%rbx$", "pop %rcx", text)


def misalign(text):
    m = re.match(r"^(sub|add)\s+\$0x([0-9a-f]+),%rsp$", text)
    return f"{m.group(1)} ${int(m.group(2), 16) + 8:#x},%rsp" if m else text


def hidden_result(text):
    return re.sub(r"^mov\s+%rdi,%rax$", "mov %rsi,%rax", text)


def unsigned_x64(text):
    unsigned = {"l": "b", "le": "be", "g": "a", "ge": "ae"}
    return re.sub(r"^(set|j|cmov)(l|le|g|ge)\b",
                  lambda m: m.group(1) + unsigned[m.group(2)], text)


def unsigned_a64(text):
    unsigned = {"lt": "lo", "le": "ls", "gt": "hi", "ge": "hs"}
    return re.sub(r"\b(lt|le|gt|ge)$", lambda m: unsigned[m.group(1)], text) \
        if re.match(r"^(cset|csel|csinc|b\.)", text) else text


def unsigned_rv(text):
    return re.sub(r"^slt\b", "sltu", text)


def zero_extend_x64(text):
    return re.sub(r"^sar(q?)\s", lambda m: "shr" + m.group(1) + " ", text)


def zero_extend_a64(text):
    return re.sub(r"^asr\b", "lsr", text)


def zero_extend_rv(text):
    return re.sub(r"^sra(i?)\b", lambda m: "srl" + m.group(1), text)


BUGS = {"unsigned-compare": unsigned_x64, "swap-args": swap_args, "clobber-rbx": clobber_rbx, "misalign": misalign,
        "hidden-result": hidden_result, "missing-sext": zero_extend_x64}


def swap_a64(text):
    return re.sub(r"\b([xw])([01])\b", lambda m: m.group(1) + str(1 - int(m.group(2))), text)


def clobber_a64(text):
    return re.sub(r"^ldr x19,", "ldr x9,", text)


def misalign_a64():
    seen = {"alloc": 0, "free": 0}

    def rewrite(text):
        m = re.match(r"^(sub|add) sp, sp, #0x10$", text)
        if not m:
            return text
        kind = "alloc" if m.group(1) == "sub" else "free"
        seen[kind] += 1
        if seen[kind] == (2 if kind == "alloc" else 1):
            return f"{m.group(1)} sp, sp, #0x18"
        return text
    return rewrite


def first_only(pattern, replacement):
    seen = {"done": False}

    def rewrite(text):
        if seen["done"] or not re.match(pattern, text):
            return text
        seen["done"] = True
        return re.sub(pattern, replacement, text)
    return rewrite


def swap_rv(text):
    return re.sub(r"\ba([01])\b", lambda m: "a" + str(1 - int(m.group(1))), text)


def clobber_rv(text):
    return re.sub(r"^ld s1,", "ld t0,", text)


def misalign_rv():
    seen = {"alloc": 0, "free": 0}

    def rewrite(text):
        m = re.match(r"^addi sp,sp,(-?)16$", text)
        if not m:
            return text
        kind = "alloc" if m.group(1) else "free"
        seen[kind] += 1
        if seen[kind] == (2 if kind == "alloc" else 1):
            return f"addi sp,sp,{m.group(1)}24"
        return text
    return rewrite


# For each architecture: the binutils prefix, the assembler options, the pattern of a comment in the
# disassembly, the padding of a shorter encoding, and the bugs.
ARCHES = {
    "x86_64": ("", ["--64"], r"\s+#.*$", b"\x90", lambda: BUGS),
    "aarch64": ("aarch64-linux-gnu-", [], r"\s+//.*$", b"",
                lambda: {"swap-args": swap_a64, "clobber-saved": clobber_a64,
                         "misalign": misalign_a64(),
                         "hidden-pointer": first_only(r"^(\w+) x8,", r"\1 x9,"),
                         "unsigned-compare": unsigned_a64, "missing-sext": zero_extend_a64}),
    "riscv64": ("riscv64-linux-gnu-", ["-march=rv64im"], r"\s+#.*$", b"",
                lambda: {"swap-args": swap_rv, "clobber-saved": clobber_rv,
                         "misalign": misalign_rv(),
                         "hidden-pointer": first_only(r"^mv a0,(s\d+)$", r"mv t0,\1"),
                         "unsigned-compare": unsigned_rv, "missing-sext": zero_extend_rv}),
}


def run(*args):
    return subprocess.run(args, check=True, capture_output=True, text=True).stdout


def text_offset(path, prefix):
    """The file offset of the object's .text section."""
    for line in run(prefix + "objdump", "-h", path).splitlines():
        fields = line.split()
        if len(fields) >= 6 and fields[1] == ".text":
            return int(fields[5], 16)
    raise SystemExit(f"seed: {path} has no .text section")


def instructions(path, function, prefix, comment):
    """The address, length and text of each instruction of `function`."""
    out = run(prefix + "objdump", "-d", "--insn-width=16", f"--disassemble={function}", path)
    found = []
    for line in out.splitlines():
        m = re.match(r"^\s*([0-9a-f]+):\t([0-9a-f ]+?)\s*\t(.*)$", line)
        if m:
            text = re.sub(comment, "", m.group(3)).strip()
            length = len(m.group(2).replace(" ", "")) // 2
            found.append((int(m.group(1), 16), length, re.sub(r"\s+", " ", text)))
    if not found:
        raise SystemExit(f"seed: {path} has no function {function}")
    return found


def assemble(text, work, prefix, options):
    source, obj, binary = (os.path.join(work, n) for n in ("i.s", "i.o", "i.bin"))
    with open(source, "w") as f:
        f.write(f".text\n{text}\n")
    run(prefix + "as", *options, "-o", obj, source)
    run(prefix + "objcopy", "-O", "binary", "-j", ".text", obj, binary)
    with open(binary, "rb") as f:
        return f.read()


def main():
    arch = sys.argv[5] if len(sys.argv) == 6 else "x86_64"
    if len(sys.argv) not in (5, 6) or arch not in ARCHES:
        raise SystemExit(__doc__)
    prefix, options, comment, pad, bugs = ARCHES[arch]
    bugs = bugs()
    if sys.argv[1] not in bugs:
        raise SystemExit(__doc__)
    bug, source, target, function = bugs[sys.argv[1]], sys.argv[2], sys.argv[3], sys.argv[4]
    data = bytearray(open(source, "rb").read())
    base = text_offset(source, prefix)
    patched = 0
    with tempfile.TemporaryDirectory() as work:
        for address, length, text in instructions(source, function, prefix, comment):
            new = bug(text)
            if new == text:
                continue
            code = assemble(new, work, prefix, options)
            if len(code) > length or (not pad and len(code) != length):
                raise SystemExit(f"seed: `{new}` takes {len(code)} bytes, `{text}` {length}")
            data[base + address:base + address + length] = code + pad * (length - len(code))
            patched += 1
    if patched == 0:
        raise SystemExit(f"seed: {sys.argv[1]} finds nothing to rewrite in {function}")
    open(target, "wb").write(data)
    print(f"seed: {sys.argv[1]} rewrote {patched} instructions of {function}")


main()
