module

public import Millipede.Target.RV64.Isa
public import Tests.Rand
meta import Millipede.Target.RV64.Isa
meta import Tests.Rand

@[expose] public section

/-!
# RV64 ISA model tests

These tests check the RV64 model by kernel evaluation. Known encodings, checked with
`llvm-mc -triple=riscv64 -mattr=+m -show-encoding`, encode and decode as expected. Words outside
the modelled subset decode to `none`. The execution tests cover `x0`, signed and unsigned
comparison, sign-extended immediates and loads, division by zero, the scaling of branch offsets,
faults on unmapped and read-only memory and on a misaligned jump target, and `ecall` through a
trap. The co-simulation of `scripts/targets/rv64-cosim.sh` runs whole programs under `qemu-riscv64`.

`listing` feeds an independent cross-check, `scripts/targets/rv64-encode-check.sh`. For every instruction
of `sample` it gives the encoded word, the instruction's text as `llvm-mc` assembles it and its
text as `llvm-objdump` disassembles it with `-M numeric -M no-aliases`. The script requires
`llvm-mc` to assemble the first text to the word and `llvm-objdump` to read the word as the
second text.
-/

namespace Millipede.RV64.Tests

open Millipede Millipede.RV64 Millipede.Tests

/-! ## 1. Known encodings -/

example : encode (.op .add 10 11 12) = 0x00c58533#32 := by decide
example : encode (.branch .beq 1 2 8) = 0x00208863#32 := by decide
example : encode (.jal 1 0xffffc) = 0xff9ff0ef#32 := by decide
example : encode (.lui 5 0xfffff) = 0xfffff2b7#32 := by decide
example : encode (.addiw 5 5 0xfff) = 0xfff2829b#32 := by decide
example : encode (.mop .mulhsu 1 2 3) = 0x023120b3#32 := by decide
example : encode .ecall = 0x00000073#32 := by decide

example : decodeWord 0x00c58533#32 = some (.op .add 10 11 12) := by decide
example : decodeWord 0xff9ff0ef#32 = some (.jal 1 0xffffc) := by decide
example : decodeWord 0x023120b3#32 = some (.mop .mulhsu 1 2 3) := by decide

/-! ## 2. Words outside the subset -/

/-- A doubleword load marked unsigned, which the architecture does not have. -/
example : decodeWord 0x00007003#32 = none := by decide
/-- `fence`, `ebreak` and `addw`. -/
example : decodeWord 0x0ff0000f#32 = none := by decide
example : decodeWord 0x00100073#32 = none := by decide
example : decodeWord 0x00c5853b#32 = none := by decide
/-- A branch with the unallocated `funct3 = 2`, and `slli` with a non-zero `funct6`. -/
example : decodeWord 0x0020a063#32 = none := by decide
example : decodeWord 0x40209093#32 = none := by decide
/-- A compressed instruction, whose low bits are not `11`. -/
example : decodeWord 0x00000001#32 = none := by decide

/-! ## 3. Execution -/

/-- A memory in which page 1, `0x1000`–`0x1FFF`, is read-write, page 2 is read-only with `0x80`
at `0x2000`, and page 4 is read-execute. Everything else is unmapped. -/
def mem0 : Memory where
  pageBits := 12
  bytes a := if a = 0x2000 then 0x80 else 0
  perm p := if p = 1 then Perm.rw else if p = 2 then Perm.r_ else if p = 4 then Perm.rx else Perm.none

/-- The state with `x1 = 5`, `x2 = 0x1100`, `x3 = 2^64 - 1`, `x4 = 0x2000`, the other registers 0
and `pc = 0x4000`. -/
def regs0 : Regs where
  x k := if k = 1 then 5 else if k = 2 then 0x1100 else if k = 3 then 0xFFFFFFFFFFFFFFFF
    else if k = 4 then 0x2000 else 0
  pc := 0x4000

def s0 : State := ⟨regs0, mem0, World.init⟩

def noTrap : State → Option State := fun _ => none

/-- Run one instruction and observe something. -/
def run1 {α : Type} (i : Instr) (f : State → α) (s : State := s0) (trap := noTrap) : Option α :=
  (exec trap i 4 s).map f

def x (k : Reg) (s : State) : UInt64 := s.regs.get k
def pc (s : State) : UInt64 := s.regs.pc

/-- A write to `x0` is discarded, and `x0` reads as zero. -/
example : run1 (.opImm .addi 0 1 7) (fun s => (x 0 s, s.regs.x 0)) = some (0, 0) := by decide
example : run1 (.op .add 5 0 1) (x 5) = some 5 := by decide
/-- An immediate is sign-extended, so `addi x5, x1, -1` gives 4 and `sltiu x5, x0, -1` gives 1. -/
example : run1 (.opImm .addi 5 1 0xfff) (x 5) = some 4 := by decide
example : run1 (.opImm .sltiu 5 0 0xfff) (x 5) = some 1 := by decide
/-- `-1 < 5` holds signed and fails unsigned. -/
example : run1 (.op .slt 5 3 1) (x 5) = some 1 := by decide
example : run1 (.op .sltu 5 3 1) (x 5) = some 0 := by decide
/-- `lui` sign-extends from 32 bits, and `addiw` sign-extends its 32-bit sum. -/
example : run1 (.lui 5 0x80000) (x 5) = some 0xFFFFFFFF80000000 := by decide
example : run1 (.addiw 5 3 0) (x 5) = some 0xFFFFFFFFFFFFFFFF := by decide
example : run1 (.auipc 5 1) (x 5) = some 0x5000 := by decide
/-- A shift amount is taken modulo 64, and `srai` keeps the sign. -/
example : run1 (.op .sll 5 1 3) (x 5) = some 0x8000000000000000 := by decide
example : run1 (.shImm .srai 5 3 63) (x 5) = some 0xFFFFFFFFFFFFFFFF := by decide
example : run1 (.shImm .srli 5 3 63) (x 5) = some 1 := by decide
/-- Division by zero gives all ones or the dividend, and `mulhu` is the high half. -/
example : run1 (.mop .divu 5 1 0) (x 5) = some 0xFFFFFFFFFFFFFFFF := by decide
example : run1 (.mop .div 5 1 0) (x 5) = some 0xFFFFFFFFFFFFFFFF := by decide
example : run1 (.mop .remu 5 1 0) (x 5) = some 5 := by decide
example : run1 (.mop .rem 5 3 0) (x 5) = some 0xFFFFFFFFFFFFFFFF := by decide
example : run1 (.mop .mulhu 5 3 3) (x 5) = some 0xFFFFFFFFFFFFFFFE := by decide
example : run1 (.mop .mulh 5 3 3) (x 5) = some 0 := by decide
/-- `lb` sign-extends and `lbu` zero-extends; a store to read-only memory and a load from
unmapped memory fault. -/
example : run1 (.load .b false 5 4 0) (x 5) = some 0xFFFFFFFFFFFFFF80 := by decide
example : run1 (.load .b true 5 4 0) (x 5) = some 0x80 := by decide
example : run1 (.store .b 1 4 0) pc = none := by decide
example : run1 (.load .d false 5 0 0) pc = none := by decide
/-- A store then a load of a word through `x2`, with a negative offset. -/
example : ((exec noTrap (.store .w 3 2 0xff8) 4 s0).bind fun s =>
    run1 (.load .w true 5 2 0xff8) (x 5) (s := s)) = some 0xFFFFFFFF := by decide
/-- Branch and `jal` offsets count halfwords; `jal` and `jalr` link `pc + 4`; a not-taken branch
falls through. -/
example : run1 (.branch .bltu 1 3 4) pc = some 0x4008 := by decide
example : run1 (.branch .blt 1 3 4) pc = some 0x4004 := by decide
example : run1 (.jal 1 0xffffe) (fun s => (pc s, x 1 s)) = some (0x3FFC, 0x4004) := by decide
example : run1 (.jalr 1 1 0x7fd) (fun s => (pc s, x 1 s)) (s := { s0 with regs := regs0.set 1 0x5000 }) =
    some (0x57FC, 0x4004) := by decide
/-- A jump to a target that is not a multiple of 4 faults, after `jalr` has cleared bit 0, and
so does an instruction at such a `pc`. -/
example : run1 (.jal 0 1) pc = none := by decide
example : run1 (.jalr 1 1 0x7ff) pc (s := { s0 with regs := regs0.set 1 0x5000 }) = none := by decide
example : run1 (.op .add 5 1 1) pc (s := { s0 with regs := { regs0 with pc := 0x4002 } }) = none := by
  decide
/-- `ecall` takes the trap's result and moves to `pc + 4`, and without a trap there is no step. -/
example : run1 .ecall (fun s => (x 10 s, pc s)) (trap := fun s => some { s with regs := s.regs.set 10 99 }) =
    some (99, 0x4004) := by decide
example : run1 .ecall pc = none := by decide

/-- A memory holding `add x5, x1, x1` at `0x1000` in a page with permission `perm`. The machine
step decodes from executable memory only. -/
def codeMem (perm : Perm) : Memory where
  pageBits := 12
  bytes a := if a = 0x1000 then 0xb3 else if a = 0x1001 then 0x82 else if a = 0x1002 then 0x10
    else 0
  perm p := if p = 1 then perm else Perm.none

example : (isa.step noTrap ⟨{ regs0 with pc := 0x1000 }, codeMem Perm.rx, World.init⟩).map
    (fun s => (s.regs.get 5, s.regs.pc)) = some (10, 0x1004) := by decide
example : (isa.step noTrap ⟨{ regs0 with pc := 0x1000 }, codeMem Perm.r_, World.init⟩).map
    (fun s => s.regs.pc) = none := by decide

/-! ## 4. The cross-check listing -/

def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

def r (k : Reg) : String := s!"x{k.toNat}"

def AluOp.name : AluOp → String
  | .add => "add" | .sub => "sub" | .sll => "sll" | .slt => "slt" | .sltu => "sltu"
  | .xor => "xor" | .srl => "srl" | .sra => "sra" | .or => "or" | .and => "and"

def MulOp.name : MulOp → String
  | .mul => "mul" | .mulh => "mulh" | .mulhsu => "mulhsu" | .mulhu => "mulhu" | .div => "div"
  | .divu => "divu" | .rem => "rem" | .remu => "remu"

def ImmOp.name : ImmOp → String
  | .addi => "addi" | .slti => "slti" | .sltiu => "sltiu" | .xori => "xori" | .ori => "ori"
  | .andi => "andi"

def ShOp.name : ShOp → String
  | .slli => "slli" | .srli => "srli" | .srai => "srai"

def BrCond.name : BrCond → String
  | .beq => "beq" | .bne => "bne" | .blt => "blt" | .bge => "bge" | .bltu => "bltu"
  | .bgeu => "bgeu"

def Width.letter : Width → String
  | .b => "b" | .h => "h" | .w => "w" | .d => "d"

/-- The text of an instruction at address `pc` as `llvm-mc` reads it, with pc-relative operands
as offsets, and as `llvm-objdump` prints it, with absolute targets. Numbers are compared by value,
so the objdump text may give them in decimal. -/
def text (pc : Int) (i : Instr) : String × String :=
  let same (t : String) := (t, t)
  match i with
  | .lui d imm => same s!"lui {r d}, {imm.toNat}"
  | .auipc d imm => same s!"auipc {r d}, {imm.toNat}"
  | .opImm op d a imm => same s!"{ImmOp.name op} {r d}, {r a}, {imm.toInt}"
  | .shImm op d a sh => same s!"{ShOp.name op} {r d}, {r a}, {sh.toNat}"
  | .addiw d a imm => same s!"addiw {r d}, {r a}, {imm.toInt}"
  | .op op d a b => same s!"{AluOp.name op} {r d}, {r a}, {r b}"
  | .mop op d a b => same s!"{MulOp.name op} {r d}, {r a}, {r b}"
  | .load wd u d a imm => same s!"l{Width.letter wd}{if u then "u" else ""} {r d}, {imm.toInt}({r a})"
  | .store wd t a imm => same s!"s{Width.letter wd} {r t}, {imm.toInt}({r a})"
  | .jal d imm => (s!"jal {r d}, {imm.toInt * 2}", s!"jal {r d}, {pc + imm.toInt * 2}")
  | .jalr d a imm => same s!"jalr {r d}, {imm.toInt}({r a})"
  | .branch c a b imm =>
    (s!"{BrCond.name c} {r a}, {r b}, {imm.toInt * 2}", s!"{BrCond.name c} {r a}, {r b}, {pc + imm.toInt * 2}")
  | .ecall => same "ecall"

/-- The generator monad, whose state is the SplitMix state. -/
abbrev G := StateM UInt64

def next : G UInt64 := modifyGet fun s => let (s', z) := splitmix s; (z, s')

/-- A field of `n` bits, which is random or one of the edge values all zeros, all ones, one and the
sign bit. -/
def field (n : Nat) : G (BitVec n) := do
  let k := (← next).toNat % 6
  let r := BitVec.ofNat n (← next).toNat
  pure (match k with | 0 => 0 | 1 => BitVec.allOnes n | 2 => 1 | 3 => BitVec.ofNat n (2 ^ (n - 1)) | _ => r)

def bool : G Bool := do pure ((← next) % 2 == 0)

def pick {α : Type} [Inhabited α] (xs : List α) : G α := do
  pure (xs[(← next).toNat % xs.length]!)

def reg : G Reg := do pure (BitVec.ofNat 5 (← next).toNat)

def aluOps : List AluOp := [.add, .sub, .sll, .slt, .sltu, .xor, .srl, .sra, .or, .and]
def mulOps : List MulOp := [.mul, .mulh, .mulhsu, .mulhu, .div, .divu, .rem, .remu]
def immOps : List ImmOp := [.addi, .slti, .sltiu, .xori, .ori, .andi]
def brConds : List BrCond := [.beq, .bne, .blt, .bge, .bltu, .bgeu]
def widths : List Width := [.b, .h, .w, .d]

/-- A random encodable instruction of form number `k`, from 0 to 12, where every `k` from 12 on
gives `ecall`. -/
def randInstr (k : Nat) : G Instr := do
  match k with
  | 0 => pure (.lui (← reg) (← field 20))
  | 1 => pure (.auipc (← reg) (← field 20))
  | 2 => pure (.opImm (← pick immOps) (← reg) (← reg) (← field 12))
  | 3 => pure (.shImm (← pick [.slli, .srli, .srai]) (← reg) (← reg) (← field 6))
  | 4 => pure (.addiw (← reg) (← reg) (← field 12))
  | 5 => pure (.op (← pick aluOps) (← reg) (← reg) (← reg))
  | 6 => pure (.mop (← pick mulOps) (← reg) (← reg) (← reg))
  | 7 => do
    let wd ← pick widths
    pure (.load wd (wd != .d && (← bool)) (← reg) (← reg) (← field 12))
  | 8 => pure (.store (← pick widths) (← reg) (← reg) (← field 12))
  | 9 => pure (.jal (← reg) (← field 20))
  | 10 => pure (.jalr (← reg) (← reg) (← field 12))
  | 11 => pure (.branch (← pick brConds) (← reg) (← reg) (← field 12))
  | _ => pure .ecall

/-- The instructions cross-checked, which are the forms 0 to 12 60 times each with random operands,
and every operation, condition and access width explicitly. -/
def sample : List Instr :=
  let rnd := ((List.range 13).flatMap fun k => (List.range 60).map fun _ => k).mapM randInstr
  Id.run (rnd.run' 20261125) ++
  aluOps.map (fun o => Instr.op o 1 2 3) ++ mulOps.map (fun o => Instr.mop o 31 30 29) ++
  immOps.map (fun o => Instr.opImm o 4 5 0x800) ++ brConds.map (fun c => Instr.branch c 6 7 0x7ff) ++
  [.shImm .slli 8 9 32, .shImm .srli 8 9 1, .shImm .srai 8 9 63] ++
  (widths.flatMap fun wd => [Instr.load wd false 10 11 0x7ff, .store wd 12 13 0x800]) ++
  [.load .b true 1 2 3, .load .h true 1 2 3, .load .w true 1 2 3, .jal 0 0x80000, .jalr 0 1 0]

/-- The encoder with a seeded bug, each of which `scripts/targets/rv64-encode-check.sh --selftest`
requires to be caught. Bug 1 swaps the source registers of register operations, bug 2 swaps
offset bits 11 and 12 of branches, bug 3 drops the high seven bits of store offsets, bug 4 swaps
the two middle immediate fields of `jal`, bug 5 encodes `srai` as `srli`, and bug 6 encodes `lwu`
as `lw`. `0` is the real encoder. -/
def encodeBug (bug : Nat) (i : Instr) : BitVec 32 :=
  match bug, i with
  | 1, .op op d a b => encode (.op op d b a)
  | 2, .branch c a b imm =>
    encode (.branch c a b ((imm &&& 0x3ff) ||| ((imm &&& 0x400) <<< 1) ||| ((imm &&& 0x800) >>> 1)))
  | 3, .store wd t a imm => encode (.store wd t a (imm &&& 0x1f))
  | 4, .jal d imm => encode (.jal d ((imm &&& 0x80000) ||| ((imm &&& 0x3ff) <<< 9) ||| ((imm >>> 10) &&& 0x1ff)))
  | 5, .shImm .srai d a sh => encode (.shImm .srli d a sh)
  | 6, .load .w true d a imm => encode (.load .w false d a imm)
  | _, i => encode i

/-- The word, the `llvm-mc` text and the `llvm-objdump` text of each instruction of `sample`,
encoded by `encodeBug bug` and laid out from address `0x200000`, so that every `jal` target is
positive. -/
def listing (bug : Nat := 0) : List (String × String × String) :=
  (sample.zip (List.range sample.length)).map fun (i, k) =>
    let (a, o) := text (0x200000 + 4 * k) i
    (hex (encodeBug bug i).toNat, a, o)

/-- Print the listing, one instruction per line: `word<TAB>llvm-mc text<TAB>objdump text`. -/
def printListing (bug : Nat := 0) : IO Unit :=
  for (w, a, o) in listing bug do IO.println s!"{w}\t{a}\t{o}"

end Millipede.RV64.Tests
