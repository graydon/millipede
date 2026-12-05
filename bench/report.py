#!/usr/bin/env python3
"""Helpers of scripts/measure/bench.sh.

  report.py code ELF   bytes of the executable segment of a Millipede image
  report.py text ELF   bytes of the .text section of a C image
  report.py table TSV  the markdown table of a results file of lines `row kind instructions bytes`
"""
import re
import struct
import subprocess
import sys


def code(elf):
    d = open(elf, "rb").read()
    phoff, = struct.unpack_from("<Q", d, 32)
    phentsize, phnum = struct.unpack_from("<HH", d, 54)
    for i in range(phnum):
        t, flags, off, _va, _pa, filesz, _memsz, _al = struct.unpack_from("<IIQQQQQQ", d, phoff + i * phentsize)
        if t == 1 and flags & 1:
            return filesz
    sys.exit("no executable segment in " + elf)


def text(elf):
    out = subprocess.run(["readelf", "-SW", elf], capture_output=True, text=True, check=True).stdout
    for line in out.splitlines():
        m = re.search(r"\]\s+\.text\s+\S+\s+\S+\s+\S+\s+([0-9a-f]+)", line)
        if m:
            return int(m.group(1), 16)
    sys.exit("no .text in " + elf)


def table(path):
    rows, order = {}, []
    for line in open(path):
        prog, kind, n, size = line.split()
        rows[(prog, kind)] = (int(n), int(size))
        if prog not in order:
            order.append(prog)
    print("| program | executed mp | O1 | O2 | mp / O1 | code mp | O1 | mp / O1 |")
    print("|---|---:|---:|---:|---:|---:|---:|---:|")
    for p in order:
        mp, o1, o2 = (rows[(p, k)] for k in ("mp", "O1", "O2"))
        print("| %s | %s | %s | %s | %.2f | %s | %s | %.2f |" % (
            p, f"{mp[0]:,}", f"{o1[0]:,}", f"{o2[0]:,}", mp[0] / o1[0], f"{mp[1]:,}", f"{o1[1]:,}", mp[1] / o1[1]))


if __name__ == "__main__":
    c = sys.argv[1]
    if c == "code":
        print(code(sys.argv[2]))
    elif c == "text":
        print(text(sys.argv[2]))
    elif c == "table":
        table(sys.argv[2])
    else:
        sys.exit("unknown command " + c)
