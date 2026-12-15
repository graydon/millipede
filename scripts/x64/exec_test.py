"""Differential test of the x86-64 model against the processor and qemu.

`gen SEED COUNT DIR` writes DIR/Cases.lean, a Lean program that runs COUNT generated
straight-line cases on the model `Millipede.X64.run` and prints, for each, the code bytes and the
final registers, flags and scratch memory, and DIR/regs.txt, each case's starting registers.
`asm MODEL_DUMP REGS` prints the assembly of the harness's cases from the code bytes in the
model's dump and the starting registers. `compare MODEL_DUMP RUN_DUMP` compares the model with a run of the harness,
skipping registers and flags the model leaves undefined, and fails on any difference.
"""
import random
import sys

SCRATCH = 0x10000000
FRAME = SCRATCH + 0x400  # rbp, the base of data accesses
STACK = SCRATCH + 0xF00  # rsp at the start of each case
REGS = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
        "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]
DSTS = [r for r in REGS if r not in ("rsp", "rbp")]
ALU = ["add", "sub", "and", "or", "xor", "cmp"]
CONDS = ["e", "ne", "b", "be", "a", "ae", "l", "le"]
INTERESTING = [0, 1, 2, 0x7f, 0x80, 0xff, 0x7fffffff, 0x80000000, 0xffffffff, 0x100000000,
               0x7fffffffffffffff, 0x8000000000000000, 0xffffffffffffffff, 0xfffffffffffffffe]


def value(rng):
    return rng.choice(INTERESTING) if rng.random() < 0.4 else rng.getrandbits(64)


def int_imm(rng, bits):
    edges = [0, 1, -1, 2 ** (bits - 1) - 1, -2 ** (bits - 1)]
    return rng.choice(edges) if rng.random() < 0.3 else rng.randint(-2 ** (bits - 1), 2 ** (bits - 1) - 1)


def mem(base, disp):
    return f"{{ base := .{base}, disp := {disp} }}"


def gen_case(rng):
    regs = [value(rng) for _ in REGS]
    regs[4], regs[5] = STACK, FRAME
    instrs = [f".aluRR .cmp .{rng.choice(DSTS)} .{rng.choice(REGS)}"]
    depth = 0
    for _ in range(rng.randint(3, 14)):
        d, s = rng.choice(DSTS), rng.choice(REGS)
        kind = rng.randrange(19)
        if kind == 0:
            instrs.append(f".{rng.choice(['movRR', 'movRR32'])} .{d} .{s}")
        elif kind == 1:
            instrs.append(f".movRI .{d} {value(rng)}")
        elif kind == 2:
            instrs.append(f".aluRR .{rng.choice(ALU)} .{d} .{s}")
        elif kind == 3:
            instrs.append(f".aluRI .{rng.choice(ALU)} .{d} ({int_imm(rng, rng.choice([8, 32]))})")
        elif kind == 4:
            instrs.append(f".imulRR .{d} .{s}")
        elif kind == 5:
            divisor = rng.choice([r for r in DSTS if r != "rdx"])
            instrs.append(f".aluRI .or .{divisor} 1")
            instrs.append(f".div .{divisor}")
        elif kind == 6:
            instrs.append(f".shiftCL .{rng.choice(['shl', 'shr', 'sar'])} .{d}")
        elif kind == 7:
            instrs.append(f".shiftI .{rng.choice(['shl', 'shr', 'sar'])} .{d} {rng.choice([0, 1, 2, 31, 32, 63, rng.randrange(64)])}")
        elif kind == 8:
            instrs.append(f".notR .{d}")
        elif kind == 9:
            instrs.append(f".setcc .{rng.choice(CONDS)} .{d}")
        elif kind == 10:
            instrs.append(f".testRR .{d} .{s}")
        elif kind == 11:
            op = rng.choice(["load64", "load32", "load16", "load8"])
            instrs.append(f".{op} .{d} {mem('rbp', rng.randint(-0x400, 0x700))}")
        elif kind == 12:
            op = rng.choice(["store64", "store32", "store16", "store8"])
            instrs.append(f".{op} {mem('rbp', rng.randint(-0x400, 0x700))} .{s}")
        elif kind == 13:
            instrs.append(f".lea .{d} {mem(s, rng.randint(-2 ** 31, 2 ** 31 - 1))}")
        elif kind == 14 and depth < 20:
            instrs.append(f".push .{s}")
            depth += 1
        elif kind == 15 and depth > -10:
            instrs.append(f".pop .{d}")
            depth -= 1
        elif kind == 16:
            instrs.append(f".load64 .{d} {mem('rsp', rng.randint(-0x100, 0x80) & ~7)}")
        elif kind == 17:
            instrs.append(f".mulR .{s}")
        elif kind == 18:
            # a divisor neither 0 nor -1, of either sign, so that `idiv` does not fault
            divisor = rng.choice([r for r in DSTS if r != "rdx"])
            instrs.append(f".shiftI .shr .{divisor} 1")
            instrs.append(f".aluRI .or .{divisor} 1")
            if rng.random() < 0.5:
                instrs.append(f".notR .{divisor}")
            instrs.append(f".idiv .{divisor}")
    return regs, instrs


def gen(seed, count, out_dir):
    rng = random.Random(seed)
    lean = open(f"{out_dir}/Cases.lean", "w")
    regs_file = open(f"{out_dir}/regs.txt", "w")
    print = lambda *args: __builtins__.print(*args, file=lean)
    print("import Millipede.Target.X64.Sem")
    print("import Millipede.Target.X64.Asm")
    print("open Millipede Millipede.X64")
    print(f"def scratchBase : Nat := {SCRATCH}")
    names = []
    for index in range(count):
        regs, instrs = gen_case(rng)
        regs_file.write(" ".join(map(str, regs)) + "\n")
        print(f"def case{index} : List Nat × List Instr :=")
        print(f"  ([{', '.join(map(str, regs))}],\n   [{', '.join(instrs)}])")
        names.append(f"case{index}")
    # one short list per fifty cases keeps each term small for the elaborator
    chunks = [names[i:i + 50] for i in range(0, len(names), 50)]
    print("def cases : List (List Nat × List Instr) :=")
    print("  " + " ++\n  ".join("[" + ", ".join(chunk) + "]" for chunk in chunks))
    print(MODEL_MAIN)


MODEL_MAIN = r'''
def allRegs : List Reg :=
  [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

def codeBase : Nat := 0x20000000

def hex2 (byte : Nat) : String := String.ofList ((Nat.toDigits 16 (256 + byte)).drop 1)

def hex16 (word : Nat) : String := String.ofList ((Nat.toDigits 16 (2 ^ 64 + word)).drop 1)

def flagText : Option Bool → String
  | some true => "1" | some false => "0" | none => "?"

def runCase (regs : List Nat) (instrs : List Instr) : String :=
  match assemble instrs with
  | .error e => s!"error {e}"
  | .ok out =>
    let code := out.bytes
    let mem : Memory :=
      { bytes := fun addr =>
          if codeBase ≤ addr && addr < codeBase + code.length then code.getD (addr - codeBase) 0
          else if scratchBase ≤ addr && addr < scratchBase + 4096 then
            UInt8.ofNat (((addr - scratchBase) * 37 + 11) % 256)
          else 0,
        regions := [{ base := codeBase, size := code.length, writable := false },
                    { base := scratchBase, size := 4096, writable := true }] }
    let env : MachEnv :=
      { code := [{ base := codeBase, size := code.length, writable := false }], cEntries := [],
        syscalls := SyscallSpec.linux, oracle := fun _ _ => { result := 0, bytesOut := [] } }
    let start : MachState :=
      { regs := fun reg => some (BitVec.ofNat 64 (regs.getD reg.num 0)),
        rip := BitVec.ofNat 64 codeBase, flags := Flags.undefined, mem, world := [] }
    let bytesText := String.join (code.map fun b => hex2 b.toNat)
    match run env (instrs.length + 1) start with
    | .stuck state =>
      if state.rip.toNat != codeBase + code.length then s!"stuck {bytesText}" else
      let regText := " ".intercalate (allRegs.map fun reg =>
        match state.regs reg with | some v => hex16 v.toNat | none => "?")
      let flags := state.flags
      let memText := String.join ((List.range 4096).map fun i =>
        hex2 (state.mem.bytes (scratchBase + i)).toNat)
      s!"{bytesText} {regText} {flagText flags.zf}{flagText flags.cf}{flagText flags.sf}{flagText flags.of} {memText}"
    | _ => s!"stuck {bytesText}"

def main : IO Unit := do
  let mut index := 0
  for (regs, instrs) in cases do
    IO.println s!"case {index} {runCase regs instrs}"
    index := index + 1
'''


def asm(model_dump, regs_path):
    starts = [list(map(int, line.split())) for line in open(regs_path)]
    out = [".intel_syntax noprefix", ".text"]
    cases = []
    for line in open(model_dump):
        parts = line.split()
        index = int(parts[1])
        code = parts[3] if parts[2] == "stuck" else parts[2]
        cases.append(index)
        out.append(f"x64_case_{index}:")
        for r in ["rbx", "rbp", "r12", "r13", "r14", "r15"]:
            out.append(f"  push {r}")
        out.append("  mov QWORD PTR [x64_saved_rsp], rsp")
        for n, r in enumerate(REGS):
            if r != "rsp":
                out.append(f"  movabs {r}, {starts[index][n]}")
        out.append(f"  movabs rsp, {starts[index][4]}")
        out.append(f"  .byte {', '.join(str(int(code[i:i + 2], 16)) for i in range(0, len(code), 2))}"
                   if code else "")
        for n, r in enumerate(REGS):
            out.append(f"  mov QWORD PTR [x64_out+{8 * n}], {r}")
        out.append("  mov rsp, QWORD PTR [x64_saved_rsp]")
        out.append("  pushfq")
        out.append("  pop QWORD PTR [x64_out+128]")
        for r in ["r15", "r14", "r13", "r12", "rbp", "rbx"]:
            out.append(f"  pop {r}")
        out.append("  ret")
    out.append(".data")
    out.append(".globl x64_cases")
    out.append(".globl x64_case_count")
    out.append("x64_case_count: .quad " + str(len(cases)))
    out.append("x64_cases:")
    for index in cases:
        out.append(f"  .quad x64_case_{index}")
    print("\n".join(out))


def compare(model_dump, run_dump, label):
    model = [line.split() for line in open(model_dump)]
    run = {int(p[1]): p for p in (line.split() for line in open(run_dump))}
    checked = stuck = failures = 0
    for parts in model:
        index = int(parts[1])
        if parts[2] == "stuck":
            stuck += 1
            continue
        checked += 1
        got = run.get(index)
        problems = []
        if got is None:
            problems.append("no run output")
        else:
            for n, r in enumerate(REGS):
                want = parts[3 + n]
                if want != "?" and want != got[2 + n]:
                    problems.append(f"{r}: model {want}, {label} {got[2 + n]}")
            for n, f in enumerate(["zf", "cf", "sf", "of"]):
                want = parts[19][n]
                if want != "?" and want != got[18][n]:
                    problems.append(f"{f}: model {want}, {label} {got[18][n]}")
            if parts[20] != got[19]:
                first = next(i for i in range(0, len(parts[20]), 2)
                             if parts[20][i:i + 2] != got[19][i:i + 2])
                problems.append(f"scratch memory differs first at offset {first // 2:#x}")
        if problems:
            failures += 1
            if failures <= 10:
                print(f"case {index} ({label}): " + "; ".join(problems))
    print(f"{label}: {checked} cases compared, {stuck} stuck in the model, {failures} differ")
    if stuck * 2 > checked + stuck:
        print("too many cases stuck in the model")
        return 1
    return 1 if failures else 0


if __name__ == "__main__":
    command = sys.argv[1]
    if command == "gen":
        gen(int(sys.argv[2]), int(sys.argv[3]), sys.argv[4])
    elif command == "asm":
        asm(sys.argv[2], sys.argv[3])
    elif command == "compare":
        sys.exit(compare(sys.argv[2], sys.argv[3], sys.argv[4]))
