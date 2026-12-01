#!/usr/bin/env python3
"""Helpers of scripts/measure/bench.sh: the size, stack and table computations.

  report.py code ELF ARCH      bytes of the executable segment of a Millipede image; on arm64 the
                               segment is padded to a page, so trailing zero words are dropped
  report.py text ELF           bytes of the .text section of a C image
  report.py mpstack LEDGER     the stack size in bytes that a Millipede ledger states
  report.py cstack CI          the deepest call chain in bytes from cmain, from gcc's
                               -fcallgraph-info=su output
  report.py table TSV          the markdown tables of a results file: executed instructions, code
                               bytes (Millipede's executable segment, the .text of C) and static
                               stack bytes (Millipede's stack size, the deepest -fstack-usage chain),
                               and the wall-clock times
"""
import re
import struct
import subprocess
import sys


def code(elf, arch):
    d = open(elf, "rb").read()
    phoff, = struct.unpack_from("<Q", d, 32)
    phentsize, phnum = struct.unpack_from("<HH", d, 54)
    best = None
    for i in range(phnum):
        t, flags, off, _va, _pa, filesz, _memsz, _al = struct.unpack_from("<IIQQQQQQ", d, phoff + i * phentsize)
        if t == 1 and flags & 1:
            best = d[off:off + filesz]
            break
    if best is None:
        sys.exit("no executable segment in " + elf)
    if arch == "arm64":
        n = len(best) // 4
        while n > 0 and best[4 * (n - 1):4 * n] == b"\0\0\0\0":
            n -= 1
        return 4 * n
    return len(best)


def text(elf):
    out = subprocess.run(["readelf", "-SW", elf], capture_output=True, text=True, check=True).stdout
    for line in out.splitlines():
        m = re.search(r"\]\s+\.text\s+\S+\s+\S+\s+\S+\s+([0-9a-f]+)", line)
        if m:
            return int(m.group(1), 16)
    sys.exit("no .text in " + elf)


def mpstack(ledger):
    m = re.search(r"stack size of (\d+) bytes", open(ledger).read())
    if not m:
        sys.exit("no stack size in " + ledger)
    return int(m.group(1))


def cstack(ci):
    size, edges = {}, {}
    for line in open(ci):
        m = re.match(r'node: \{ title: "([^"]+)" label: "([^"\\]+)\\n[^"]*?\\n(\d+) bytes', line)
        if m:
            size[m.group(1)] = int(m.group(3))
            continue
        m = re.match(r'edge: \{ sourcename: "([^"]+)" targetname: "([^"]+)"', line)
        if m:
            edges.setdefault(m.group(1), set()).add(m.group(2))
    start = [n for n in size if n == "cmain" or n.endswith(":cmain")]
    if not start:
        sys.exit("no cmain in " + ci)

    def depth(n, seen):
        if n in seen:
            sys.exit("recursion in " + ci)
        return size.get(n, 0) + max([depth(c, seen | {n}) for c in edges.get(n, ())] or [0])

    return depth(start[0], frozenset())


def ratio(a, b):
    return "%.2f" % (a / b) if a is not None and b else "-"


def table(path):
    rows = {}
    order = []
    for line in open(path):
        f = line.rstrip("\n").split("\t")
        prog, arch, kind = f[0], f[1], f[2]
        v = [None if x == "-" else float(x) if "." in x else int(x) for x in f[3:]]
        rows[(prog, arch, kind)] = v  # insns code stack wall
        if (prog, arch) not in order:
            order.append((prog, arch))

    def fmt(x):
        return "-" if x is None else "{:,}".format(x)

    print("| program, target | executed mp | O1 | O2 | mp / O1 | code mp | O1 | mp / O1 | stack mp | O1 |")
    print("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
    for prog, arch in order:
        g = lambda k, i: rows.get((prog, arch, k), [None] * 4)[i]
        second = "-" in prog  # a second input of the same image: its code and stack repeat the first row
        print("| %s, %s | %s | %s | %s | %s | %s | %s | %s | %s | %s |" % (
            prog, arch, fmt(g("mp", 0)), fmt(g("O1", 0)), fmt(g("O2", 0)), ratio(g("mp", 0), g("O1", 0)),
            *(["", "", "", "", ""] if second else
              [fmt(g("mp", 1)), fmt(g("O1", 1)), ratio(g("mp", 1), g("O1", 1)), fmt(g("mp", 2)), fmt(g("O1", 2))])))
    print()
    print("Wall-clock milliseconds (hyperfine, native x64 image, mean; varies between runs)")
    print()
    print("| program | mp | O1 | O2 | mp / O1 |")
    print("|---|---:|---:|---:|---:|")
    for prog, arch in order:
        if arch != "x64":
            continue
        w = [rows.get((prog, arch, k), [None] * 4)[3] for k in ["mp", "O1", "O2"]]
        print("| %s | %s | %s | %s | %s |" % (prog, *["-" if x is None else "%.2f" % x for x in w], ratio(w[0], w[1])))


if __name__ == "__main__":
    c = sys.argv[1]
    if c == "code":
        print(code(sys.argv[2], sys.argv[3]))
    elif c == "text":
        print(text(sys.argv[2]))
    elif c == "mpstack":
        print(mpstack(sys.argv[2]))
    elif c == "cstack":
        print(cstack(sys.argv[2]))
    elif c == "table":
        table(sys.argv[2])
    else:
        sys.exit("unknown command " + c)
