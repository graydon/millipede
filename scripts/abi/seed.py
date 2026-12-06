#!/usr/bin/env python3
"""Seed a calling-convention bug into one function of an x86-64 ELF relocatable object.

usage: seed.py BUG IN.o OUT.o FUNCTION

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


BUGS = {"swap-args": swap_args, "clobber-rbx": clobber_rbx, "misalign": misalign,
        "hidden-result": hidden_result}


def run(*args):
    return subprocess.run(args, check=True, capture_output=True, text=True).stdout


def text_offset(path):
    """The file offset of the object's .text section."""
    for line in run("objdump", "-h", path).splitlines():
        fields = line.split()
        if len(fields) >= 6 and fields[1] == ".text":
            return int(fields[5], 16)
    raise SystemExit(f"seed: {path} has no .text section")


def instructions(path, function):
    """The address, length and text of each instruction of `function`."""
    out = run("objdump", "-d", "--insn-width=16", f"--disassemble={function}", path)
    found = []
    for line in out.splitlines():
        m = re.match(r"^\s*([0-9a-f]+):\t((?:[0-9a-f]{2} )+)\s*\t(.*)$", line)
        if m:
            text = re.sub(r"\s+#.*$", "", m.group(3)).strip()
            found.append((int(m.group(1), 16), len(m.group(2).split()), re.sub(r"\s+", " ", text)))
    if not found:
        raise SystemExit(f"seed: {path} has no function {function}")
    return found


def assemble(text, work):
    source, obj, binary = (os.path.join(work, n) for n in ("i.s", "i.o", "i.bin"))
    with open(source, "w") as f:
        f.write(f".text\n{text}\n")
    run("as", "--64", "-o", obj, source)
    run("objcopy", "-O", "binary", "-j", ".text", obj, binary)
    with open(binary, "rb") as f:
        return f.read()


def main():
    if len(sys.argv) != 5 or sys.argv[1] not in BUGS:
        raise SystemExit(__doc__)
    bug, source, target, function = BUGS[sys.argv[1]], sys.argv[2], sys.argv[3], sys.argv[4]
    data = bytearray(open(source, "rb").read())
    base = text_offset(source)
    patched = 0
    with tempfile.TemporaryDirectory() as work:
        for address, length, text in instructions(source, function):
            new = bug(text)
            if new == text:
                continue
            code = assemble(new, work)
            if len(code) > length:
                raise SystemExit(f"seed: `{new}` takes {len(code)} bytes, `{text}` {length}")
            data[base + address:base + address + length] = code + b"\x90" * (length - len(code))
            patched += 1
    if patched == 0:
        raise SystemExit(f"seed: {sys.argv[1]} finds nothing to rewrite in {function}")
    open(target, "wb").write(data)
    print(f"seed: {sys.argv[1]} rewrote {patched} instructions of {function}")


main()
