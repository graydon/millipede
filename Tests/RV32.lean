module

public import Millipede.Target.RV32.Isa
public import Tests.RV64
meta import Millipede.Target.RV32.Isa
meta import Tests.RV64

@[expose] public section

/-!
# RV32 ISA model tests

These tests check the RV32 model by kernel evaluation. Known encodings, checked with
`llvm-mc -triple=riscv32 -mattr=+m -show-encoding`, encode and decode as expected. Words that
RV64 decodes but RV32 lacks, such as `addiw`, a shift by 32, `ld`, `sd` and `lwu`, decode to
`none`, and under RV32E so does every instruction that names `x16` to `x31`. The execution tests
cover 32-bit wrap-around, shifts modulo 32, the high half of a 64-bit product, division by zero,
sign-extending loads, zero-extended addresses and `ecall` through a trap. The co-simulation of
`scripts/targets/rv32-cosim.sh` runs whole programs under `qemu-riscv32`.

`listing` feeds an independent cross-check, `scripts/targets/rv32-encode-check.sh`. For every instruction
of `sample b` it gives the encoded word, the instruction's text as `llvm-mc` assembles it, its
text as `llvm-objdump` disassembles it with `-M numeric -M no-aliases`, and its text as GNU `as`
assembles it, with pc-relative targets written relative to `.`.
-/

namespace Millipede.RV32.Tests

open Millipede Millipede.RV32
open Millipede.RV64 (Reg AluOp MulOp ImmOp ShOp BrCond Width)
open Millipede.RV64.Tests (hex r G next field bool pick aluOps mulOps immOps brConds)

/-! ## 1. Known encodings -/

example : encode (.op .add 10 11 12) = 0x00c58533#32 := by decide
example : encode (.shImm .slli 10 10 31) = 0x01f51513#32 := by decide
example : encode (.shImm .srai 5 6 17) = 0x41135293#32 := by decide
example : encode (.load .h true 1 2 0xffe) = 0xffe15083#32 := by decide
example : encode (.lui 5 0x80000) = 0x800002b7#32 := by decide
example : encode (.mop .mulhsu 1 2 3) = 0x023120b3#32 := by decide

example : decodeWord .i 0x00c58533#32 = some (.op .add 10 11 12) := by decide
example : decodeWord .i 0x01f51513#32 = some (.shImm .slli 10 10 31) := by decide
example : decodeWord .e 0x41135293#32 = some (.shImm .srai 5 6 17) := by decide

/-! ## 2. Words outside the subset -/

/-- `addiw`, `slli x10, x10, 32`, `ld`, `sd` and `lwu`, which RV64 has and RV32 lacks. -/
example : decodeWord .i 0xfff2829b#32 = none := by decide
example : decodeWord .i 0x02051513#32 = none := by decide
example : decodeWord .i 0x00003003#32 = none := by decide
example : decodeWord .i 0x00003023#32 = none := by decide
example : decodeWord .i 0x00006003#32 = none := by decide
/-- `add x16, x1, x2` and `add x1, x2, x31` decode under RV32I and not under RV32E. -/
example : decodeWord .i 0x00208833#32 = some (.op .add 16 1 2) := by decide
example : decodeWord .e 0x00208833#32 = none := by decide
example : decodeWord .e 0x01f100b3#32 = none := by decide
/-- The encoder refuses what does not decode. -/
example : (isa .e).encode (.op .add 16 1 2) = none := by decide
example : (isa .i).encode (.load .d false 1 2 0) = none := by decide

/-! ## 3. Execution -/

/-- A memory in which page 1, `0x1000`–`0x1FFF`, is read-write, page 2 is read-only with `0x80`
at `0x2000`, and page 4 is read-execute. Everything else is unmapped. -/
def mem0 : Memory where
  pageBits := 12
  bytes a := if a = 0x2000 then 0x80 else 0
  perm p := if p = 1 then Perm.rw else if p = 2 then Perm.r_ else if p = 4 then Perm.rx else Perm.none

/-- The state with `x1 = 5`, `x2 = 0x1100`, `x3 = 2^32 - 1`, `x4 = 0x2000`, the other registers 0
and `pc = 0x4000`. -/
def regs0 : Regs where
  x k := if k = 1 then 5 else if k = 2 then 0x1100 else if k = 3 then 0xFFFFFFFF
    else if k = 4 then 0x2000 else 0
  pc := 0x4000

def s0 : State := ⟨regs0, mem0, World.init⟩

def noTrap : State → Option State := fun _ => none

/-- Run one instruction and observe something. -/
def run1 {α : Type} (i : Instr) (f : State → α) (s : State := s0) (trap := noTrap) : Option α :=
  (exec trap i 4 s).map f

def x (k : Reg) (s : State) : UInt32 := s.regs.get k
def pc (s : State) : UInt32 := s.regs.pc

/-- A write to `x0` is discarded, and arithmetic wraps at 32 bits. -/
example : run1 (.opImm .addi 0 1 7) (fun s => (x 0 s, s.regs.x 0)) = some (0, 0) := by decide
example : run1 (.opImm .addi 5 3 1) (x 5) = some 0 := by decide
example : run1 (.opImm .sltiu 5 0 0xfff) (x 5) = some 1 := by decide
example : run1 (.op .slt 5 3 1) (x 5) = some 1 := by decide
example : run1 (.op .sltu 5 3 1) (x 5) = some 0 := by decide
/-- `lui` fills the upper 20 bits, and `auipc` adds them to `pc`. -/
example : run1 (.lui 5 0x80000) (x 5) = some 0x80000000 := by decide
example : run1 (.auipc 5 1) (x 5) = some 0x5000 := by decide
/-- A shift amount is taken modulo 32, and `srai` keeps the sign. -/
example : run1 (.op .sll 5 1 1) (fun s => (x 5 s)) (s := { s0 with regs := regs0.set 1 33 }) =
    some 66 := by decide
example : run1 (.shImm .srai 5 3 31) (x 5) = some 0xFFFFFFFF := by decide
example : run1 (.shImm .srli 5 3 31) (x 5) = some 1 := by decide
/-- Division by zero gives all ones or the dividend, and `mulhu` is the high half. -/
example : run1 (.mop .divu 5 1 0) (x 5) = some 0xFFFFFFFF := by decide
example : run1 (.mop .remu 5 1 0) (x 5) = some 5 := by decide
example : run1 (.mop .mulhu 5 3 3) (x 5) = some 0xFFFFFFFE := by decide
example : run1 (.mop .mulh 5 3 3) (x 5) = some 0 := by decide
/-- `lb` sign-extends to 32 bits and `lbu` zero-extends; a store to read-only memory, a load from
unmapped memory and a doubleword load fault. -/
example : run1 (.load .b false 5 4 0) (x 5) = some 0xFFFFFF80 := by decide
example : run1 (.load .b true 5 4 0) (x 5) = some 0x80 := by decide
example : run1 (.store .b 1 4 0) pc = none := by decide
example : run1 (.load .w false 5 0 0) pc = none := by decide
example : run1 (.load .d false 5 2 0) pc = none := by decide
/-- An address wraps at 32 bits: `0x1100 + 0xFFFFFFFF + 1` is `0x1100`. -/
example : ((exec noTrap (.store .w 1 2 0) 4 s0).bind fun s =>
    run1 (.load .w false 5 3 0x1) (x 5) (s := { s with regs := s.regs.set 3 0x10FF })) = some 5 := by
  decide
/-- Branch and `jal` offsets count halfwords; `jal` links `pc + 4`; a misaligned target faults. -/
example : run1 (.branch .bltu 1 3 4) pc = some 0x4008 := by decide
example : run1 (.branch .blt 1 3 4) pc = some 0x4004 := by decide
example : run1 (.jal 1 0xffffe) (fun s => (pc s, x 1 s)) = some (0x3FFC, 0x4004) := by decide
example : run1 (.jal 0 1) pc = none := by decide
/-- `ecall` takes the trap's result and moves to `pc + 4`. -/
example : run1 .ecall (fun s => (x 10 s, pc s)) (trap := fun s => some { s with regs := s.regs.set 10 99 }) =
    some (99, 0x4004) := by decide

/-! ## 4. The cross-check listing -/

def Width.letter : Width → String
  | .b => "b" | .h => "h" | .w => "w" | .d => "d"

/-- A pc-relative target for GNU `as`, written relative to `.`. -/
def dot (off : Int) : String := if off < 0 then s!".{off}" else s!".+{off}"

/-- The text of an instruction at address `pc` as `llvm-mc` reads it, with pc-relative operands
as offsets, as `llvm-objdump` prints it, with absolute targets, and as GNU `as` reads it. -/
def text (pc : Int) (i : Instr) : String × String × String :=
  let same (t : String) := (t, t, t)
  match i with
  | .lui d imm => same s!"lui {r d}, {imm.toNat}"
  | .auipc d imm => same s!"auipc {r d}, {imm.toNat}"
  | .opImm o d a imm => same s!"{RV64.Tests.ImmOp.name o} {r d}, {r a}, {imm.toInt}"
  | .shImm o d a sh => same s!"{RV64.Tests.ShOp.name o} {r d}, {r a}, {sh.toNat}"
  | .op o d a b => same s!"{RV64.Tests.AluOp.name o} {r d}, {r a}, {r b}"
  | .mop o d a b => same s!"{RV64.Tests.MulOp.name o} {r d}, {r a}, {r b}"
  | .load wd u d a imm => same s!"l{Width.letter wd}{if u then "u" else ""} {r d}, {imm.toInt}({r a})"
  | .store wd t a imm => same s!"s{Width.letter wd} {r t}, {imm.toInt}({r a})"
  | .jal d imm =>
    (s!"jal {r d}, {imm.toInt * 2}", s!"jal {r d}, {pc + imm.toInt * 2}", s!"jal {r d}, {dot (imm.toInt * 2)}")
  | .jalr d a imm => same s!"jalr {r d}, {imm.toInt}({r a})"
  | .branch c a b imm =>
    let n := RV64.Tests.BrCond.name c
    (s!"{n} {r a}, {r b}, {imm.toInt * 2}", s!"{n} {r a}, {r b}, {pc + imm.toInt * 2}",
      s!"{n} {r a}, {r b}, {dot (imm.toInt * 2)}")
  | .ecall => same "ecall"

/-- A register of base configuration `b`. -/
def reg (b : Base) : G Reg := do pure (BitVec.ofNat 5 ((← next).toNat % b.nregs))

/-- A random valid instruction of form number `k`, from 0 to 11, where every `k` from 11 on
gives `ecall`. -/
def randInstr (b : Base) (k : Nat) : G Instr := do
  match k with
  | 0 => pure (.lui (← reg b) (← field 20))
  | 1 => pure (.auipc (← reg b) (← field 20))
  | 2 => pure (.opImm (← pick immOps) (← reg b) (← reg b) (← field 12))
  | 3 => pure (.shImm (← pick [.slli, .srli, .srai]) (← reg b) (← reg b) (← field 5))
  | 4 => pure (.op (← pick aluOps) (← reg b) (← reg b) (← reg b))
  | 5 => pure (.mop (← pick mulOps) (← reg b) (← reg b) (← reg b))
  | 6 => do
    let wd ← pick [Width.b, .h, .w]
    pure (.load wd (wd != .w && (← bool)) (← reg b) (← reg b) (← field 12))
  | 7 => pure (.store (← pick [Width.b, .h, .w]) (← reg b) (← reg b) (← field 12))
  | 8 => pure (.jal (← reg b) (← field 20))
  | 9 => pure (.jalr (← reg b) (← reg b) (← field 12))
  | 10 => pure (.branch (← pick brConds) (← reg b) (← reg b) (← field 12))
  | _ => pure .ecall

/-- The instructions cross-checked in base configuration `b`, which are the forms 0 to 11 60 times
each with random operands, and every operation, condition and access width explicitly. -/
def sample (b : Base) : List Instr :=
  let top : Reg := BitVec.ofNat 5 (b.nregs - 1)
  let rnd := ((List.range 12).flatMap fun k => (List.range 60).map fun _ => k).mapM (randInstr b)
  Id.run (rnd.run' 20261126) ++
  aluOps.map (fun o => Instr.op o 1 2 3) ++ mulOps.map (fun o => Instr.mop o top 14 13) ++
  immOps.map (fun o => Instr.opImm o 4 5 0x800) ++ brConds.map (fun c => Instr.branch c 6 7 0x7ff) ++
  [.shImm .slli 8 9 31, .shImm .srli 8 9 1, .shImm .srai 8 9 16] ++
  ([Width.b, .h, .w].flatMap fun wd => [Instr.load wd false 10 11 0x7ff, .store wd 12 13 0x800]) ++
  [.load .b true 1 2 3, .load .h true 1 2 3, .jal 0 0x80000, .jalr 0 1 0]

/-- The encoder with a seeded bug, each of which `scripts/targets/rv32-encode-check.sh --selftest`
requires to be caught. Bug 1 swaps the source registers of register operations, bug 2 swaps
offset bits 11 and 12 of branches, bug 3 drops the high seven bits of store offsets, bug 4 sets
bit 25 of a shift by an immediate, the bit a 6-bit RV64 amount would use, bug 5 encodes `srai` as
`srli`, and bug 6 encodes `lhu` as `lh`. `0` is the real encoder. -/
def encodeBug (bug : Nat) (i : Instr) : BitVec 32 :=
  match bug, i with
  | 1, .op o d a b => encode (.op o d b a)
  | 2, .branch c a b imm =>
    encode (.branch c a b ((imm &&& 0x3ff) ||| ((imm &&& 0x400) <<< 1) ||| ((imm &&& 0x800) >>> 1)))
  | 3, .store wd t a imm => encode (.store wd t a (imm &&& 0x1f))
  | 4, .shImm o d a sh => RV64.encode (.shImm o d a (sh.setWidth 6 ||| 0x20))
  | 5, .shImm .srai d a sh => encode (.shImm .srli d a sh)
  | 6, .load .h true d a imm => encode (.load .h false d a imm)
  | _, i => encode i

/-- The word and the three texts of each instruction of `sample b`, encoded by `encodeBug bug`
and laid out from address `0x200000`, so that every `jal` target is positive. -/
def listing (b : Base) (bug : Nat := 0) : List (String × String × String × String) :=
  ((sample b).zip (List.range (sample b).length)).map fun (i, k) =>
    let (a, o, g) := text (0x200000 + 4 * k) i
    (hex (encodeBug bug i).toNat, a, o, g)

/-- Print the listing of base configuration `b` (`e` when `rv32e` holds), one instruction per
line: `word<TAB>llvm-mc text<TAB>objdump text<TAB>GNU as text`. It fails if the sample holds an
instruction that is not valid in `b`. -/
def printListing (rv32e : Bool) (bug : Nat := 0) : IO Unit := do
  let b := if rv32e then Base.e else Base.i
  unless (sample b).all (·.valid b) do throw (IO.userError "rv32: the sample has an invalid instruction")
  for (w, a, o, g) in listing b bug do IO.println s!"{w}\t{a}\t{o}\t{g}"

end Millipede.RV32.Tests
