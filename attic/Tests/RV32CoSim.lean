module

public import Millipede.Target.RV32.Isa
public import Millipede.Object.Elf.Elf32
public import Tests.RV32
public import Tests.RV64CoSim
meta import Millipede.Target.RV32.Isa
meta import Millipede.Object.Elf.Elf32
meta import Tests.RV32
meta import Tests.RV64CoSim

@[expose] public section

/-!
# Co-simulation of the RV32 model

`scripts/targets/rv32-cosim.sh` checks the RV32 encoder, execution model, Linux ABI and ELF32 loader
parameters against `qemu-riscv32`. Each case is a short hand-written instruction sequence, which
`emit` wraps into a whole program and writes as a static ELF32 executable through `Elf.write32`
with `Elf.Config32.rv32Linux`. The script runs the file under qemu with the case's standard input
and compares its exit status and standard output with what the Lean model computes.

The model run loads the same bytes with the loader model `Elf.load32` and steps the machine with
the system-call model `RV32.linux` and an oracle that answers as Linux does on a pipe, until the
program exits or gets stuck. The program's code lies at `0x400000` and a read-write data segment
at `DATA = 0x600000`, whose first 64 bytes hold a pattern with bytes above `0x7F`. A prologue
copies the initial `sp` into `x30`. Unless the case exits by itself, an epilogue subtracts `x30`
from `sp`, stores `x1` to `x29` at `DATA + 0x1000` through `x31`, writes those 116 bytes to
standard output and exits with status 0, so the output shows every register the case may use. A
case uses neither `x29`, `x30` nor `x31`. A case that faults must be killed by a signal under qemu
and must get stuck in the model.

The last argument of `emit` seeds a bug in the model, and `scripts/targets/rv32-cosim.sh --selftest`
requires each to be caught. In bug 1 the immediate of `addi` and its relatives is zero-extended
instead of sign-extended, in bug 2 `sltu` and `sltiu` compare as signed numbers, in bug 3 `x0` is
an ordinary register, modelled by renaming it to `x29`, and in bug 4 `mulh`, `mulhsu` and `mulhu`
give the low half of the product.
-/

namespace Millipede.RV32.CoSim

open Millipede Millipede.RV32
open Millipede.RV64 (Reg AluOp MulOp ImmOp ShOp BrCond Width)
open Millipede.RV64.CoSim (pipeOracle dataBytes)

def CODE : UInt64 := 0x400000
def DATA : UInt64 := 0x600000

/-! ## Building programs -/

def addi (d a : Reg) (v : Int) : Instr := .opImm .addi d a (BitVec.ofInt 12 v)

/-- Set `d` to a 32-bit value, by `addi` or by `lui` and `addi`. -/
def li (d : Reg) (v : Int) : List Instr :=
  if -2048 ≤ v ∧ v < 2048 then [addi d 0 v]
  else
    let lo := (v + 2048) % 4096 - 2048
    [.lui d (BitVec.ofInt 20 ((v - lo) / 4096)), addi d d lo]

/-- A branch or `jal` to `off` bytes from itself. -/
def br (c : BrCond) (a b : Reg) (off : Int) : Instr := .branch c a b (BitVec.ofInt 12 (off / 2))
def jal (d : Reg) (off : Int) : Instr := .jal d (BitVec.ofInt 20 (off / 2))
def ld (wd : RV64.Width) (u : Bool) (d a : Reg) (off : Int) : Instr := .load wd u d a (BitVec.ofInt 12 off)
def st (wd : RV64.Width) (t a : Reg) (off : Int) : Instr := .store wd t a (BitVec.ofInt 12 off)

/-- A system call with number `nr`. -/
def sys (nr : Int) : List Instr := [addi 17 0 nr, .ecall]

/-- A case: its name, its instructions and its standard input. -/
structure Case where
  name : String
  body : List Instr
  inp : List UInt8 := []

/-- The prologue, which copies `sp` into `x30`. -/
def prologue : List Instr := [addi 30 2 0]

/-- The epilogue, which writes `x1` to `x29`, with `sp` relative to its initial value, and exits
with status 0. -/
def epilogue : List Instr :=
  [.op .sub 2 2 30, .lui 31 0x601] ++
  ((List.range 29).map fun k => st .w (BitVec.ofNat 5 (k + 1)) 31 (4 * k)) ++
  [addi 10 0 1, addi 11 31 0, addi 12 0 116] ++ sys 64 ++ [addi 10 0 0] ++ sys 93

/-- The image of a case, with its instructions encoded by `enc`. -/
def image (enc : Instr → BitVec 32) (c : Case) : Image :=
  let code := (prologue ++ c.body ++ epilogue).flatMap fun i => natBytes 4 (enc i).toNat
  { segments := [⟨CODE, code, code.length, Perm.rx⟩, ⟨DATA, dataBytes, 0x2000, Perm.rw⟩]
    entry := CODE
    stackSize := 0x10000 }

def elfBytes (enc : Instr → BitVec 32) (c : Case) : Except String (List UInt8) :=
  Elf.write32 Elf.Config32.rv32Linux 12 rv32LinuxStackTop (image enc c)

/-! ## The cases -/

def cases : List Case := [
  { name := "entry", body := [] },
  { name := "alu"
    body := li 5 (-7) ++ li 6 3 ++
      [.op .add 7 5 6, .op .sub 8 5 6, .op .sll 9 6 5, .op .slt 10 5 6, .op .sltu 11 5 6,
       .op .xor 12 5 6, .op .srl 13 5 6, .op .sra 14 5 6, .op .or 15 5 6, .op .and 16 5 6,
       .opImm .slti 17 5 0xfff, .opImm .sltiu 18 6 0xfff, .opImm .xori 19 5 0xfff,
       .opImm .ori 20 6 0x7f0, .opImm .andi 21 5 0x0ff, .shImm .slli 22 6 30,
       .shImm .srli 23 5 1, .shImm .srai 24 5 1, addi 25 5 0x7ff, .lui 26 0x80000,
       .auipc 27 0, addi 28 26 (-1), .opImm .sltiu 1 0 1, .opImm .slti 3 5 0x800] ++
      li 4 0x7ffff800 },
  { name := "mul"
    body := li 5 (-7) ++ li 6 3 ++ [.lui 7 0x80000, addi 8 0 (-1)] ++
      [.mop .mul 9 5 6, .mop .mulh 10 5 6, .mop .mulhsu 11 5 6, .mop .mulhu 12 5 6,
       .mop .div 13 5 6, .mop .divu 14 5 6, .mop .rem 15 5 6, .mop .remu 16 5 6,
       .mop .div 17 5 0, .mop .divu 18 5 0, .mop .rem 19 5 0, .mop .remu 20 5 0,
       .mop .div 21 7 8, .mop .rem 22 7 8, .mop .mulh 23 7 7, .mop .mulhsu 24 8 8,
       .mop .mulhu 25 8 8, .mop .mul 26 7 8, .mop .divu 27 8 6, .mop .remu 28 8 6] },
  { name := "x0"
    body := [addi 0 0 5, .op .add 5 0 0, addi 6 0 1, .lui 0 1, .op .or 7 0 6,
      .opImm .ori 0 6 0x7ff, .op .sub 8 0 6, jal 0 8, addi 9 0 1, addi 10 0 2] },
  { name := "mem"
    body := [.lui 5 0x600, ld .w false 6 5 0, ld .w false 7 5 4,
      ld .h false 9 5 2, ld .h true 10 5 2, ld .b false 11 5 7, ld .b true 12 5 7,
      st .w 6 5 64, st .h 9 5 76, st .b 11 5 78, ld .w false 13 5 64,
      ld .w false 14 5 76, ld .w false 15 5 3, addi 16 5 100, ld .w false 16 16 (-100),
      st .w 6 5 1001, ld .h false 17 5 1003,
      addi 2 2 (-16), st .w 6 2 8, ld .w false 18 2 8, st .h 6 2 0, ld .w false 19 2 0,
      addi 2 2 16, addi 5 0 0] },
  { name := "branch"
    body := li 5 (-1) ++ li 6 1 ++ [addi 7 0 0,
      br .beq 5 5 8, addi 7 7 1, br .bne 5 5 8, addi 7 7 2,
      br .blt 5 6 8, addi 7 7 4, br .bltu 5 6 8, addi 7 7 8,
      br .bge 6 5 8, addi 7 7 16, br .bgeu 6 5 8, addi 7 7 32,
      br .bge 5 5 8, addi 7 7 64, br .bgeu 5 6 8, addi 7 7 128,
      addi 8 0 5, addi 9 0 0, addi 9 9 3, addi 8 8 (-1), br .bne 8 0 (-8),
      br .beq 0 0 12, addi 10 0 1, addi 10 0 2, addi 11 0 7] },
  { name := "jump"
    body := [jal 1 12, addi 5 0 1, addi 6 0 1, .auipc 7 0, addi 7 7 16, .jalr 3 7 1,
      addi 8 0 1, addi 9 0 1, addi 10 0 1, .op .sub 3 3 7, .op .sub 1 1 7, addi 7 0 0,
      .auipc 11 0, .jalr 0 11 12, addi 12 0 1, addi 13 0 1, .op .sub 11 11 11] },
  { name := "syscall"
    inp := "hello, rv32".toList.map (·.toNat.toUInt8)
    body := [addi 10 0 1, .lui 11 0x600, addi 12 0 8] ++ sys 64 ++ [addi 5 10 0] ++
      [addi 10 0 0, .lui 11 0x600, addi 11 11 16, addi 12 0 8] ++ sys 63 ++ [addi 6 10 0] ++
      [addi 10 0 1, .lui 11 0x600, addi 11 11 16, addi 12 6 0] ++ sys 64 ++
      [addi 10 0 0, .lui 11 0x600, addi 12 0 8] ++ sys 63 ++ [addi 7 10 0, addi 10 0 0] ++
      [addi 10 0 1, .lui 11 0x600, addi 11 11 16, addi 12 7 0] ++ sys 64 ++ [addi 10 0 42] ++ sys 93 },
  { name := "exit-group", body := [addi 10 0 7] ++ sys 94 },
  { name := "read-eof"
    body := [addi 10 0 0, .lui 11 0x600, addi 12 0 8] ++ sys 63 ++ [addi 5 10 0] },
  { name := "fault-store-code", body := [.lui 5 0x400, st .w 0 5 0] },
  { name := "fault-load-unmapped", body := [.lui 5 0x10, ld .w false 6 5 0] },
  { name := "fault-misaligned-jump", body := [jal 0 6, addi 5 0 1, addi 5 0 2] }]

/-! ## The model run -/

/-- Rename `x0` to `x29` in every register field, for model bug 3. -/
def Instr.x0to29 (i : Instr) : Instr :=
  let f (k : Reg) : Reg := if k = 0 then 29 else k
  match i with
  | .lui d imm => .lui (f d) imm
  | .auipc d imm => .auipc (f d) imm
  | .opImm o d a imm => .opImm o (f d) (f a) imm
  | .shImm o d a sh => .shImm o (f d) (f a) sh
  | .op o d a b => .op o (f d) (f a) (f b)
  | .mop o d a b => .mop o (f d) (f a) (f b)
  | .load wd u d a imm => .load wd u (f d) (f a) imm
  | .store wd t a imm => .store wd (f t) (f a) imm
  | .jal d imm => .jal (f d) imm
  | .jalr d a imm => .jalr (f d) (f a) imm
  | .branch c a b imm => .branch c (f a) (f b) imm
  | .ecall => .ecall

/-- `exec` with the model bug `bug` of the module documentation, or none. -/
def execBug (bug : Nat) (trap : State → Option State) (i : Instr) (s : State) : Option State :=
  let r := s.regs
  match bug, i with
  | 1, .opImm o d a imm =>
    if r.pc % 4 ≠ 0 then none
    else some (s.goto (r.set d (eval o.alu (r.get a) imm.toNat.toUInt32)) (r.pc + 4))
  | 2, .op .sltu d a b => exec trap (.op .slt d a b) 4 s
  | 2, .opImm .sltiu d a imm => exec trap (.opImm .slti d a imm) 4 s
  | 3, i => exec trap (Instr.x0to29 i) 4 s
  | 4, .mop .mulh d a b | 4, .mop .mulhsu d a b | 4, .mop .mulhu d a b =>
    exec trap (.mop .mul d a b) 4 s
  | _, i => exec trap i 4 s

/-- Run the machine until it exits, for at most `fuel` steps, and give the exit status and
standard output, or `none` when it gets stuck. -/
def run (bug : Nat) (oracle : Oracle) : Nat → State → Option (Nat × List UInt8)
  | 0, _ => none
  | fuel + 1, s =>
    if s.world.halted then
      let out := (s.world.events.filter (·.sym = "write")).flatMap (·.bytesIn.headD [])
      let code := ((s.world.events.find? (·.sym = "exit")).map (·.args.headD 0)).getD 0
      some (code.toNat % 256, out)
    else
      match decode .i (s.mem.fetch s.regs.pc.toUInt64 4) with
      | some (i, _) => (execBug bug (linux.trap oracle) i s).bind (run bug oracle fuel)
      | none => none

/-- The expected outcome of a case: `exit N` and the output as hex, or `fault`. -/
def expected (bug : Nat) (c : Case) : Except String String := do
  let bs ← elfBytes encode c
  let some s0 := Elf.load32 Elf.Config32.rv32Linux linux bs
    | throw s!"{c.name}: the loader refused the file"
  match run bug (pipeOracle c.inp) 100000 s0 with
  | some (code, out) =>
    pure s!"exit {code}\n{String.join (out.map fun b => (RV64.Tests.hex (b.toNat + 256)).drop 3 |>.toString)}\n"
  | none => pure "fault\n"

/-- Write each case's ELF file, its input and the outcome the model with bug `bug` expects, into
`dir`. -/
def emit (dir : System.FilePath) (bug : Nat := 0) : IO Unit := do
  for c in cases do
    let bs ← IO.ofExcept (elfBytes encode c)
    IO.FS.writeBinFile (dir / s!"{c.name}.elf") ⟨bs.toArray⟩
    IO.FS.writeBinFile (dir / s!"{c.name}.in") ⟨c.inp.toArray⟩
    IO.FS.writeFile (dir / s!"{c.name}.exp") (← IO.ofExcept (expected bug c))

end Millipede.RV32.CoSim
