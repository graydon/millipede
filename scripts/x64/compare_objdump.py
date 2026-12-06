"""Compare the encoder's bytes with objdump's disassembly of them.

Reads the dump of scripts/x64/EncodeDump.lean, writes its bytes to a flat binary, disassembles
it with objdump in Intel syntax, and checks that objdump prints, at each sample's address, the
lines the dump expects. Prints each mismatch and exits non-zero when there is one.
"""
import re
import subprocess
import sys

dump_path, work_dir, objdump = sys.argv[1], sys.argv[2], sys.argv[3]
BASE = 0x100000000

expected = []  # (address, text) for every machine instruction line
code = bytearray()
for line in open(dump_path):
    line = line.rstrip("\n")
    if not line or "\t" not in line:
        continue
    addr, hex_bytes, texts = line.split("\t")
    if hex_bytes == "NONE":
        print(f"no encoding: {texts}")
        sys.exit(1)
    addr = int(addr)
    assert addr == BASE + len(code), "dump addresses are not contiguous"
    code += bytes(int(b, 16) for b in hex_bytes.split())
    expected.append((addr, texts.split("|")))

binary = f"{work_dir}/samples.bin"
open(binary, "wb").write(code)
out = subprocess.run(
    [objdump, "-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel",
     f"--adjust-vma={BASE:#x}", binary],
    check=True, capture_output=True, text=True).stdout

actual = {}  # address -> text
for line in out.splitlines():
    match = re.match(r"\s*([0-9a-f]+):\t[0-9a-f ]+\t(.*)$", line)
    if match:
        text = re.sub(r"\s+", " ", match.group(2)).strip()
        actual[int(match.group(1), 16)] = text
order = sorted(actual)

failures = 0
for addr, texts in expected:
    # the machine instructions of one sample follow each other at increasing addresses
    index = order.index(addr) if addr in actual else None
    got = [] if index is None else [actual[a] for a in order[index:index + len(texts)]]
    if got != texts:
        failures += 1
        if failures <= 20:
            print(f"{addr:#x}: expected {texts}, objdump {got}")
print(f"{len(expected)} samples, {failures} mismatches")
sys.exit(1 if failures else 0)
