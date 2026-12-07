# Not part of the gate: writes a synthetic Millipede module for timing its elaboration.
import sys, random
# gen.py NAME LINES [SIZE] [SHAPES] : a synthetic Millipede module of about LINES lines of
# `mp def`s, each about SIZE lines, cycling through the shapes.
name = sys.argv[1]; target = int(sys.argv[2]); size = int(sys.argv[3]) if len(sys.argv) > 3 else 10
shapes = sys.argv[4].split(',') if len(sys.argv) > 4 else ['line', 'ifs', 'loop', 'call']
rnd = random.Random(1)
out = ["module", "", "public import Millipede.Meta", "", "set_option experimental.vcgen true", "",
       f"namespace Bench.{name}", ""]
fns = []
def head(n):
    return [f"mp def {n} (x : UInt64) (y : UInt64) : UInt64 := do", "  let mut a := x",
            "  let mut b := y"]
def line(n, k):
    b = head(n)
    for i in range(k):
        op = rnd.choice(['+%', '*%', '^^^', '|||', '&&&', '-%'])
        c = rnd.randint(1, 999)
        if i % 2 == 0: b.append(f"  a := (a {op} b) +% {c}")
        else: b.append(f"  b := (b {op} {c}) ^^^ a")
    b.append("  a +% b"); return b
def ifs(n, k):
    b = head(n)
    for i in range(max(1, k // 4)):
        c = rnd.randint(1, 999)
        b += [f"  if a < {c} then", f"    a := a +% b", "  else", f"    b := b ^^^ {c}"]
    b.append("  a +% b"); return b
def loop(n, k):
    b = head(n) + ["  for i in (0 : UInt64)...<8 do"]
    for i in range(max(1, k - 2)):
        c = rnd.randint(1, 999)
        b.append(f"    a := (a +% i) ^^^ {c}" if i % 2 == 0 else f"    b := b +% a")
    b.append("  a +% b"); return b
def call(n, k):
    b = head(n)
    for i in range(k):
        if fns and i % 2 == 0:
            g = rnd.choice(fns[-8:]); b.append(f"  a := {g} a b")
        else:
            b.append(f"  b := b +% {rnd.randint(1, 999)}")
    b.append("  a +% b"); return b
gens = {'line': line, 'ifs': ifs, 'loop': loop, 'call': call}
i = 0
while len(out) < target:
    n = f"f{i}"; body = gens[shapes[i % len(shapes)]](n, size)
    out += body + [""]; fns.append(n); i += 1
out += [f"end Bench.{name}"]
print("\n".join(out))
