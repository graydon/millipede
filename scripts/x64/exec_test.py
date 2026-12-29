"""Differential test of the x86-64 model against the processor and qemu.

`gen SEED COUNT DIR` writes DIR/Cases.lean, a Lean program that runs COUNT generated cases
(targeted edge cases, multi-instruction dependency chains, and randomized sequences with
branches, indexed addressing, shifts, rotates, narrow loads/stores, and mul/div/idiv) on the
model `Millipede.X64.run` and prints, for each, the code bytes and the final registers, flags
and scratch memory, and DIR/regs.txt, each case's starting registers.
`asm MODEL_DUMP REGS` prints the assembly of the harness's cases from the code bytes in the
model's dump and the starting registers. `compare MODEL_DUMP RUN_DUMP` compares the model with
a run of the harness, skipping registers and flags the model leaves undefined, and fails on any
difference.
"""
import random
import sys

SCRATCH = 0x10000000
FRAME = SCRATCH + 0x400  # rbp, the base of data accesses
STACK = SCRATCH + 0xF00  # rsp at the start of each case
REGS = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
        "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]
DSTS = [r for r in REGS if r not in ("rsp", "rbp")]
IDX_REGS = [r for r in DSTS if r != "rsp"]
ALU = ["add", "sub", "and", "or", "xor", "cmp"]
SHIFTS = ["shl", "shr", "sar"]
CONDS = ["e", "ne", "b", "be", "a", "ae", "l", "le"]
INTERESTING = [
    0, 1, 2, 3, 7, 15, 16, 31, 32, 33, 63, 64, 65, 0x7f, 0x80, 0xff,
    0x7fff, 0x8000, 0xffff, 0x7fffffff, 0x80000000, 0xffffffff, 0x100000000,
    0x7fffffffffffffff, 0x8000000000000000, 0x8000000000000001,
    0xffffffffffffffff, 0xfffffffffffffffe, 0xffffffff80000000,
    0x1122334455667788, 0xdeadbeefcafebabe,
]


def value(rng):
    return rng.choice(INTERESTING) if rng.random() < 0.45 else rng.getrandbits(64)


def int_imm(rng, bits):
    edges = [0, 1, -1, 2 ** (bits - 1) - 1, -2 ** (bits - 1)]
    return rng.choice(edges) if rng.random() < 0.35 else rng.randint(-2 ** (bits - 1), 2 ** (bits - 1) - 1)


def mem(base, disp, index=None):
    if index is None:
        return f"{{ base := .{base}, disp := {disp} }}"
    idx_reg, scale = index
    return f"{{ base := .{base}, disp := {disp}, index := some (.{idx_reg}, {scale}) }}"


def make_regs(rng, overrides=None):
    regs = [value(rng) for _ in REGS]
    regs[4], regs[5] = STACK, FRAME
    if overrides:
        for name, val in overrides.items():
            regs[REGS.index(name)] = val & ((1 << 64) - 1)
    return regs


def _targeted_rot_shift(idx, rng):
    if idx < 6:
        counts = [0, 1, 7, 15, 16, 31, 32, 33, 63, 64, 96, 128, 255, 256]
        c1, c2, c3 = counts[(idx * 3) % len(counts)], counts[(idx * 3 + 1) % len(counts)], counts[(idx * 3 + 2) % len(counts)]
        regs = make_regs(rng, {"rax": 0x1122334455667788, "rbx": 0xffffffff80000001,
                               "r8": 0xdeadbeefcafebabe, "r12": 0x800000007fffffff, "rcx": c1})
        return regs, [
            ".rotl32CL .rax", f".movRI .rcx {c2}", ".rotl32CL .rbx", f".movRI .rcx {c3}",
            ".rotl32CL .r8", ".rotl32CL .rcx", f".rotl32I .r12 {1 + (idx * 5) % 31}",
            f".rotl32I .rax {31 - idx}", ".aluRR .cmp .rax .rbx",
        ]
    op = SHIFTS[idx % 3]
    counts = [0, 1, 2, 31, 32, 63, 64, 65, 127, 128, 192, 255]
    c1, c2 = counts[(idx * 2) % len(counts)], counts[(idx * 2 + 1) % len(counts)]
    regs = make_regs(rng, {"rax": 0x8000000000000001, "rbx": 0x7fffffffffffffff,
                           "rdx": 0xffffffffffffffff, "r9": 0x0000000080000001, "rcx": c1})
    return regs, [
        ".aluRR .cmp .rax .rbx", f".shiftCL .{op} .rax", f".movRI .rcx {c2}", f".shiftCL .{op} .rbx",
        f".shiftI .{op} .rdx 0", f".shiftI .{op} .r9 1", f".shiftI .{op} .rax 63",
        f".shiftI .{op} .rbx {31 + (idx % 2)}", f".shiftI .{op} .rdx {1 if idx % 2 == 0 else 2}",
    ]


def _targeted_alu_mov(idx, rng):
    if idx < 18:
        op = ALU[idx - 12]
        regs = make_regs(rng, {"rax": 0x7fffffffffffffff, "rbx": 0x8000000000000000,
                               "rcx": 0xffffffffffffffff, "rdx": 0, "r10": 1, "r15": 0x80000000})
        return regs, [
            f".aluRR .{op} .rax .r10", f".aluRR .{op} .rbx .r10", f".aluRR .{op} .rcx .r10",
            f".aluRR .{op} .rdx .rdx", f".aluRI .{op} .rax (-2147483648)", f".aluRI .{op} .rax 2147483647",
            f".aluRI .{op} .r15 (-128)", f".aluRI .{op} .r15 127", f".aluRI .{op} .r15 0x12345678",
        ]
    regs = make_regs(rng, {"rax": 0xdeadbeef12345678, "r8": 0xffffffff80000000,
                           "rsi": 0x12345678ffffffff, "r15": 0x8000000000000001})
    return regs, [
        ".movRR32 .rbx .rax", ".movRR32 .r9 .r8", ".movRR32 .rdi .rsi", ".movRR32 .r15 .r15",
        ".movRI .rax 0", ".movRI .rcx 0xffffffff", ".movRI .rdx 0x100000000",
        ".movRI .r10 0xffffffff80000000", ".movRI .r11 0xffffffffffffffff",
        ".movRI .r12 0x7fffffffffffffff", ".movRI .r13 0x8000000000000000", ".aluRR .cmp .rbx .r9",
    ]


def _targeted_mul_div_lo(sub, rng):
    if sub == 0:
        regs = make_regs(rng, {"rax": 0x8000000000000000, "rbx": 0xffffffffffffffff,
                               "rcx": 0x7fffffff, "r8": 2, "r9": 0xfffffffffffffffd})
        return regs, [".imulRR .rcx .r8", ".imulRR .r8 .r9", ".imulRR .rax .rbx",
                      ".movRI .rax 0x100000000", ".mulR .rcx", ".movRI .rax 0xffffffffffffffff", ".mulR .rax"]
    if sub == 1:
        regs = make_regs(rng, {"rax": 0xffffffffffffffff, "rbx": 2, "rcx": 0xffffffffffffffff,
                               "r8": 1, "r9": 0x8000000000000000})
        return regs, [".div .rbx", ".movRR .r10 .rax", ".movRR .r11 .rdx", ".div .rax",
                      ".movRI .rax 0", ".div .rcx", ".movRI .rax 1", ".div .rcx", ".movRR .rax .r9", ".div .r8"]
    regs = make_regs(rng, {"rax": 0xfffffffffffffff9, "rbx": 3, "rcx": 0xfffffffffffffffd, "r8": 0xfffffffffffffffb})
    return regs, [".idiv .rbx", ".movRR .r9 .rax", ".movRR .r10 .rdx", ".movRI .rax 7",
                  ".idiv .rcx", ".movRR .r11 .rax", ".movRR .r12 .rdx", ".movRI .rax 0xfffffffffffffff9",
                  ".idiv .rcx", ".movRR .r13 .rax", ".movRR .r14 .rdx", ".movRI .rax 0", ".idiv .r8"]


def _targeted_mul_div_hi(sub, rng):
    if sub == 3:
        regs = make_regs(rng, {"rax": 0x8000000000000000, "rbx": 1, "rcx": 2,
                               "r8": 0xfffffffffffffffe, "r9": 0xffffffffffffffff})
        return regs, [".idiv .rbx", ".movRR .r10 .rax", ".movRR .r11 .rdx",
                      ".movRI .rax 0x8000000000000000", ".idiv .rcx", ".movRR .r12 .rax",
                      ".movRI .rax 0x8000000000000000", ".idiv .r8", ".movRR .r13 .rax",
                      ".movRI .rax 0x7fffffffffffffff", ".idiv .r9"]
    if sub == 4:
        regs = make_regs(rng, {"rax": 0xffffffffffffff9c, "rdx": 0x12345678, "rbx": 0xffffffff80000000})
        return regs, [".idiv .rdx", ".movRR .r8 .rax", ".movRR .r9 .rdx", ".movRR .rax .rbx", ".idiv .rdx"]
    regs = make_regs(rng, {"rax": 0x8000000000000000, "rdx": 2, "rbx": 0x12345678})
    return regs, [".mulR .rdx", ".movRR .r8 .rax", ".movRR .r9 .rdx", ".movRI .rax 100", ".mulR .rbx"]


def _targeted_cond_branch(idx, rng):
    cond = CONDS[idx - 28]
    pairs = [(0, 0), (0, 1), (1, 0), (0x7fffffffffffffff, 0xffffffffffffffff),
             (0x8000000000000000, 1), (0xffffffffffffffff, 0xfffffffffffffffe),
             (0x8000000000000000, 0x7fffffffffffffff), (42, 42)]
    lhs_v, rhs_v = pairs[idx - 28]
    regs = make_regs(rng, {"rax": lhs_v, "rbx": rhs_v, "r10": 0xaaaaaaaaaaaaaaaa})
    return regs, [
        ".aluRR .cmp .rax .rbx", f".setcc .{cond} .rcx", f".setcc .{cond} .rsi", f".setcc .{cond} .r10",
        f".jcc .{cond} 0", ".movRI .rdx 0x1111", ".jmp 1", ".label 0", ".movRI .rdx 0x2222", ".label 1",
        ".aluRR .cmp .rbx .rax", ".jmp 2", ".label 3", ".movRI .r11 0x3333", ".jmp 4",
        ".label 2", f".jcc .{cond} 3", ".movRI .r11 0x4444", ".label 4", f".setcc .{cond} .rdi",
    ]


def _targeted_mem(idx, rng):
    if idx < 42:
        regs = make_regs(rng, {"rax": 0x1122334455667788, "rbx": 0xfedcba9876543210,
                               "rsi": 0xaabbccddeeff1234, "rdi": 0x5566778899aabbcc,
                               "r12": 0x0102030405060708, "r15": 0x9988776655443322})
        off = -0x200 + (idx - 36) * 64
        return regs, [
            f".store64 {mem('rbp', off)} .rax", f".load8 .rcx {mem('rbp', off)}",
            f".load8 .rdx {mem('rbp', off + 7)}", f".load16 .r8 {mem('rbp', off + 1)}",
            f".load32 .r9 {mem('rbp', off + 3)}", f".store8 {mem('rbp', off + 2)} .rsi",
            f".store8 {mem('rbp', off + 3)} .rdi", f".store8 {mem('rbp', off + 4)} .rsp",
            f".store8 {mem('rbp', off + 5)} .rbp", f".store16 {mem('rbp', off + 6)} .r12",
            f".store32 {mem('rbp', off + 8)} .r15", f".load64 .r10 {mem('rbp', off)}",
            f".load64 .r11 {mem('rbp', off + 8)}", ".aluRR .cmp .r10 .r11",
        ]
    scale = (idx - 42) % 4
    base_choice = ["rbp", "r12", "r13", "rsp", "r15", "rax"][idx - 42]
    idx_choice = ["rcx", "rdi", "r8", "r12", "r13", "r15"][idx - 42]
    if idx_choice == base_choice:
        idx_choice = "rbx"
    base_val = STACK if base_choice == "rsp" else (FRAME if base_choice == "rbp" else SCRATCH + 0x200)
    disp = [0, 8, -128, -256, 128, 0][idx - 42]
    regs = make_regs(rng, {base_choice: base_val, idx_choice: 5,
                           "rdx": 0x1122334455667788, "r9": 0xdeadbeefcafebabe})
    m0 = mem(base_choice, disp, (idx_choice, scale))
    m1 = mem(base_choice, disp + 8, (idx_choice, scale))
    m2 = mem(base_choice, disp + 12, (idx_choice, scale))
    m3 = mem(base_choice, disp + 14, (idx_choice, scale))
    return regs, [f".lea .r10 {m0}", f".store64 {m0} .rdx", f".load64 .r11 {m0}",
                  f".store32 {m1} .r9", f".load32 .r14 {m1}", f".store16 {m2} .r9",
                  f".load16 .rsi {m2}", f".store8 {m3} .rdx", f".load8 .rbx {m3}", ".aluRR .cmp .r11 .rdx"]


def _targeted_misc_chain(idx, rng):
    if idx < 51:
        regs = make_regs(rng, {"rax": 0x8000000000000001, "rbx": 1, "rcx": 0})
        return regs, [".testRR .rax .rax", ".notR .rbx", ".push .rsp", ".pop .r8", ".push .rax",
                      ".push .rbx", ".pop .r9", ".pop .r10", ".testRR .rax .rcx",
                      ".setcc .e .r11", ".setcc .l .r12"]
    cond = CONDS[(idx - 51) % len(CONDS)]
    regs = make_regs(rng, {
        "rax": 0x8000000000000001 if idx % 2 == 0 else 0x7ffffffffffffffe,
        "rbx": 0xffffffffffffff9c if idx % 3 == 0 else 0x123456789abcdef1,
        "rcx": (idx * 7) % 64, "r8": 4,
    })
    return regs, [
        ".aluRR .xor .rax .rbx", ".shiftCL .sar .rax", ".rotl32CL .rbx", ".rotl32I .rbx 13",
        ".imulRR .rax .rbx", ".movRR32 .r9 .rax",
        ".store64 { base := .rbp, disp := 64, index := some (.r8, 3) } .rax",
        ".store8 { base := .rbp, disp := 65, index := some (.r8, 3) } .rbx",
        ".load64 .r10 { base := .rbp, disp := 64, index := some (.r8, 3) }",
        ".load16 .r11 { base := .rbp, disp := 64, index := some (.r8, 3) }",
        ".movRR .r12 .r11", ".shiftI .shr .r12 2", ".aluRI .or .r12 2", ".idiv .r12",
        ".aluRR .add .rax .rdx", ".aluRR .cmp .rax .r10", f".jcc .{cond} 0",
        ".notR .rax", ".aluRI .sub .r10 0x12345", ".jmp 1", ".label 0",
        ".mulR .r9", ".aluRR .xor .rax .rdx", ".label 1", ".testRR .rax .r10", f".setcc .{cond} .r13",
    ]


def gen_targeted_case(idx, rng):
    """60 targeted edge cases covering every X64 instruction family and corner case."""
    if idx < 12:
        return _targeted_rot_shift(idx, rng)
    if idx < 22:
        return _targeted_alu_mov(idx, rng)
    if idx < 25:
        return _targeted_mul_div_lo(idx - 22, rng)
    if idx < 28:
        return _targeted_mul_div_hi(idx - 22, rng)
    if idx < 36:
        return _targeted_cond_branch(idx, rng)
    if idx < 48:
        return _targeted_mem(idx, rng)
    return _targeted_misc_chain(idx, rng)


def _emit_alu_step(rng, kind, d, s, state):
    """Emit a random ALU, move, shift, rotate, or multiply/divide step."""
    if kind == 0:
        state["record"](d)
        return [f".{rng.choice(['movRR', 'movRR32'])} .{d} .{s}"]
    if kind == 1:
        state["record"](d)
        return [f".movRI .{d} {value(rng)}"]
    if kind in (2, 3):
        op = rng.choice(ALU)
        if op != "cmp":
            state["record"](d)
        if state["allow_flags"]:
            state["has_flags"] = True
            if kind == 2:
                return [f".aluRR .{op} .{d} .{s}"]
            return [f".aluRI .{op} .{d} ({int_imm(rng, rng.choice([8, 32]))})"]
        state["record"](d)
        return [f".movRR .{d} .{s}"] if kind == 2 else [f".notR .{d}"]
    if kind == 4:
        state["record"](d)
        state["has_flags"] = False
        return [f".imulRR .{d} .{s}"]
    if kind == 5:
        divisor = rng.choice([r for r in DSTS if r != "rdx"])
        state["record"]("rax"); state["record"]("rdx"); state["has_flags"] = False
        return [f".aluRI .or .{divisor} 1", f".div .{divisor}"]
    if kind == 6:
        state["record"](d); state["has_flags"] = False
        return [f".shiftCL .{rng.choice(SHIFTS)} .{d}"]
    if kind == 7:
        amt = rng.choice([0, 1, 2, 31, 32, 63, rng.randrange(64)])
        state["record"](d)
        if amt > 1:
            state["has_flags"] = False
        return [f".shiftI .{rng.choice(SHIFTS)} .{d} {amt}"]
    if kind == 8:
        state["record"](d)
        return [f".notR .{d}"]
    if kind == 17:
        state["record"]("rax"); state["record"]("rdx"); state["has_flags"] = False
        return [f".mulR .{s}"]
    if kind == 18:
        divisor = rng.choice([r for r in DSTS if r != "rdx"])
        seq = [f".shiftI .shr .{divisor} 2", f".aluRI .or .{divisor} 2"]
        if rng.random() < 0.5:
            seq.append(f".notR .{divisor}")
        seq.append(f".idiv .{divisor}")
        state["record"]("rax"); state["record"]("rdx"); state["has_flags"] = False
        return seq
    state["record"](d); state["has_flags"] = False
    if kind == 19:
        return [f".rotl32CL .{d}"]
    return [f".rotl32I .{d} {rng.choice([1, 2, 7, 15, 16, 31, rng.randint(1, 31)])}"]


def _emit_mem_misc_step(rng, kind, d, s, state):
    """Emit a random flags, stack, LEA, or base/indexed memory step."""
    if kind == 9 and state["has_flags"] and state["allow_flags"]:
        state["record"](d)
        return [f".setcc .{rng.choice(CONDS)} .{d}"]
    if kind == 10 and state["allow_flags"]:
        state["has_flags"] = True
        return [f".testRR .{d} .{s}"]
    if kind == 11:
        op = rng.choice(["load64", "load32", "load16", "load8"])
        state["record"](d)
        return [f".{op} .{d} {mem('rbp', rng.randint(-0x400, 0x700))}"]
    if kind == 12:
        op = rng.choice(["store64", "store32", "store16", "store8"])
        return [f".{op} {mem('rbp', rng.randint(-0x400, 0x700))} .{s}"]
    if kind == 13:
        state["record"](d)
        if rng.random() < 0.4:
            return [f".lea .{d} {mem(s, rng.randint(-2 ** 31, 2 ** 31 - 1), (rng.choice(IDX_REGS), rng.randrange(4)))}"]
        return [f".lea .{d} {mem(s, rng.randint(-2 ** 31, 2 ** 31 - 1))}"]
    if kind == 14 and state["depth"] < 20:
        state["depth"] += 1
        return [f".push .{s}"]
    if kind == 15 and state["depth"] > -10:
        state["depth"] -= 1
        state["record"](d)
        return [f".pop .{d}"]
    if kind == 16:
        state["record"](d)
        return [f".load64 .{d} {mem('rsp', rng.randint(-0x100, 0x80) & ~7)}"]
    idx_r, scale = rng.choice(IDX_REGS), rng.randrange(4)
    idx_val, disp = rng.randint(0, 64), rng.randint(-0x300, 0x200)
    if kind == 21:
        op = rng.choice(["load64", "load32", "load16", "load8"])
        state["record"](d)
        return [f".movRI .{idx_r} {idx_val}", f".{op} .{d} {mem('rbp', disp, (idx_r, scale))}"]
    op = rng.choice(["store64", "store32", "store16", "store8"])
    return [f".movRI .{idx_r} {idx_val}", f".{op} {mem('rbp', disp, (idx_r, scale))} .{s}"]


def _emit_random_simple(rng, state):
    recent = state["recent"]
    d = rng.choice(DSTS)
    s = rng.choice(recent) if recent and rng.random() < 0.5 else rng.choice(REGS)
    kind = rng.randrange(23)
    if kind <= 8 or kind in (17, 18, 19, 20):
        return _emit_alu_step(rng, kind, d, s, state)
    return _emit_mem_misc_step(rng, kind, d, s, state)


def gen_random_case(rng):
    regs = make_regs(rng)
    allow_flags = rng.randrange(10) != 0
    instrs = []
    has_flags = False
    if allow_flags:
        op = f".aluRR .cmp .{rng.choice(DSTS)} .{rng.choice(REGS)}" if rng.random() < 0.7 \
            else f".testRR .{rng.choice(DSTS)} .{rng.choice(REGS)}"
        instrs.append(op)
        has_flags = True
    recent = []

    def record_dst(d):
        recent.append(d)
        if len(recent) > 6:
            del recent[0]

    state = {"allow_flags": allow_flags, "has_flags": has_flags, "depth": 0,
             "recent": recent, "record": record_dst}
    next_lbl = 0
    for _ in range(rng.randint(5, 15)):
        shape = rng.randrange(16)
        if shape == 0 and state["has_flags"] and allow_flags:
            cond, l_a = rng.choice(CONDS), next_lbl
            next_lbl += 1
            b1 = _emit_random_simple(rng, state)
            if rng.random() < 0.5:
                l_b = next_lbl
                next_lbl += 1
                b2 = _emit_random_simple(rng, state)
                instrs.extend([f".jcc .{cond} {l_a}"] + b1 + [f".jmp {l_b}", f".label {l_a}"] + b2 + [f".label {l_b}"])
            else:
                instrs.extend([f".jcc .{cond} {l_a}"] + b1 + [f".label {l_a}"])
        elif shape == 1:
            l_a = next_lbl
            next_lbl += 1
            instrs.extend([f".jmp {l_a}"] + _emit_random_simple(rng, state) + [f".label {l_a}"])
        elif shape == 2 and state["has_flags"] and allow_flags:
            cond = rng.choice(CONDS)
            l_back, l_entry, l_done = next_lbl, next_lbl + 1, next_lbl + 2
            next_lbl += 3
            b1 = _emit_random_simple(rng, state)
            b2 = _emit_random_simple(rng, state)
            instrs.extend(
                [f".jmp {l_entry}", f".label {l_back}"] + b1 + [f".jmp {l_done}",
                 f".label {l_entry}", f".jcc .{cond} {l_back}"] + b2 + [f".label {l_done}"])
        else:
            instrs.extend(_emit_random_simple(rng, state))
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
    targeted = min(count, 60)
    for index in range(count):
        if index < targeted:
            regs, instrs = gen_targeted_case(index, rng)
        else:
            regs, instrs = gen_random_case(rng)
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
    match run env (instrs.length * 2 + 16) start with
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
        is_stuck = parts[2] == "stuck"
        code = parts[3] if is_stuck else parts[2]
        cases.append(index)
        out.append(f"x64_case_{index}:")
        for r in ["rbx", "rbp", "r12", "r13", "r14", "r15"]:
            out.append(f"  push {r}")
        out.append("  mov QWORD PTR [x64_saved_rsp], rsp")
        for n, r in enumerate(REGS):
            if r != "rsp":
                out.append(f"  movabs {r}, {starts[index][n]}")
        out.append(f"  movabs rsp, {starts[index][4]}")
        if code and not is_stuck:
            out.append(f"  .byte {', '.join(str(int(code[i:i + 2], 16)) for i in range(0, len(code), 2))}")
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
