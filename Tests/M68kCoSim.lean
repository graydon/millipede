module

public import Millipede.Target.M68k.Isa
public import Millipede.Object.Elf.Elf32
public import Tests.M68k
meta import Millipede.Target.M68k.Isa
meta import Millipede.Object.Elf.Elf32
meta import Tests.M68k

@[expose] public section

/-!
# Co-simulation of the 68020 model

`scripts/targets/m68k-cosim.sh` checks the 68020 encoder, the decoder, the execution model, the Linux ABI
and the big-endian ELF32 writer against `qemu-m68k`. Each case is a short hand-written sequence of
instructions, which `emit` wraps into a whole program and writes as a static ELF32 executable
through `Elf.write32` with `Elf.Config32.m68kLinux`. The script runs the file under qemu with the
case's standard input and compares its exit status and standard output with what the Lean model
computes.

The model run loads the same bytes with the loader model `Elf.load32` and steps the machine with
`M68k.linux` and an oracle that answers as Linux does on a pipe, until the program exits or gets
stuck. The code lies at `0x10000` and a read-write data segment at `DATA = 0x20000`, whose first
64 bytes hold a pattern with bytes above `0x7F`. A prologue copies the initial `sp` into `a6` and
points `a5` at `DATA + 0x1000`. Unless the case exits by itself, an epilogue gathers N, Z, V and C
into `a4` by conditional branches and additions to `a4`, which change no condition code, stores
`d0` to `d7`, `a0` to `a3` and `a4` at `a5`, then X, which `addx` of two zero registers yields,
and `sp` less its initial value, writes those 60 bytes to standard output and exits with status
0. A case therefore uses only `d0` to `d7`, `a0` to `a3` and `sp`. A case that faults must be
killed by a signal under qemu and must get stuck in the model.

The last argument of `emit` seeds a bug in the model, and `scripts/targets/m68k-cosim.sh --selftest`
requires each to be caught: in bug 1 a move to memory stores its value little-endian, in bug 2
`addx` and `subx` leave X unchanged, in bug 3 a taken branch with a byte displacement counts it
from the branch itself instead of from the branch plus 2, and in bug 4 the decoder reads the
mode `(d16,An)` as `(An)`, ignoring the displacement.
-/

namespace Millipede.M68k.CoSim

open Millipede Millipede.M68k

def CODE : UInt64 := 0x10000
def DATA : UInt64 := 0x20000
def OUT : Nat := DATA.toNat + 0x1000

/-- A case: its name, its code and its standard input. -/
structure Case where
  name : String
  body : List Instr := []
  inp : List UInt8 := []

/-- A long move of a constant to a data register. -/
def li (d : Reg) (v : Nat) : Instr := .move .l (.imm (BitVec.ofNat 32 v)) (.dr d)

/-- A long move of a constant to an address register. -/
def la (a : Reg) (v : Nat) : Instr := .movea .l (.imm (BitVec.ofNat 32 v)) a

/-- A system call with number `nr`. -/
def sys (nr : Nat) : List Instr := [.moveq 0 (BitVec.ofNat 8 nr), .trap]

/-- A branch on `c` over the next `k` bytes. -/
def skip (c : Cond) (k : Nat) : Instr := .bcc c (.b (BitVec.ofNat 8 k))

def prologue : List Instr := [.movea .l (.ar 7) 6, .lea (.abs (BitVec.ofNat 32 OUT)) 5]

/-- A long store of `e` to `a5 + k`. -/
def out (e : Ea) (k : Nat) : Instr := .move .l e (.disp 5 (BitVec.ofNat 16 k))

/-- The epilogue of the module documentation. -/
def epilogue : List Instr :=
  [la 4 0, skip .pl 2, .addq false 0 (.ar 4), skip .ne 2, .addq false 4 (.ar 4),
   skip .vc 2, .addq false 2 (.ar 4), skip .cc 2, .addq false 1 (.ar 4)] ++
  ((List.range 8).map fun k => out (.dr (BitVec.ofNat 3 k)) (4 * k)) ++
  ((List.range 5).map fun k => out (.ar (BitVec.ofNat 3 k)) (32 + 4 * k)) ++
  [.moveq 0 0, .moveq 1 0, .addx false 1 0, out (.dr 0) 52,
   .move .l (.ar 7) (.dr 1), .alu .sub (.ar 6) 1, out (.dr 1) 56,
   .moveq 1 1, .move .l (.ar 5) (.dr 2), .moveq 3 60] ++ sys 4 ++ [.moveq 1 0] ++ sys 1

def dataBytes : List UInt8 := (List.range 64).map fun k => UInt8.ofNat (37 * k + 0x81)

def image (enc : Instr → List UInt8) (c : Case) : Image :=
  let code := (prologue ++ c.body ++ epilogue).flatMap enc
  { segments := [⟨CODE, code, code.length, Perm.rx⟩, ⟨DATA, dataBytes, 0x2000, Perm.rw⟩]
    entry := CODE
    stackSize := 0x10000 }

def elfBytes (c : Case) : Except String (List UInt8) :=
  Elf.write32 Elf.Config32.m68kLinux 12 m68kLinuxStackTop (image bytes c)

/-! ## The cases -/

def cases : List Case := [
  { name := "entry" },
  { name := "alu"
    body := [li 0 0xfffffff9, li 1 3, .move .l (.dr 0) (.dr 2), .alu .add (.dr 1) 2,
      .move .l (.dr 0) (.dr 3), .alu .sub (.dr 1) 3, .move .l (.dr 1) (.dr 4), .alu .sub (.dr 0) 4,
      .move .l (.dr 0) (.dr 5), .alu .and (.dr 1) 5, .move .l (.dr 0) (.dr 6), .alu .or (.dr 1) 6,
      .move .l (.dr 0) (.dr 7), .alu .eor (.dr 1) 7, .aluImm .add 0x7fffffff 1,
      .aluImm .sub 0xabcdef01 4, .aluImm .and 0xff00ff00 5, .aluImm .or 0x12 6,
      .aluImm .eor 0x80000000 7, .aluImm .cmp 0x80000002 1] },
  { name := "addx"
    body := [li 0 0xffffffff, li 1 1, li 2 1, li 3 0, li 4 0, .alu .add (.dr 0) 2,
      .addx false 1 3, .addx false 4 4, li 5 1, li 6 0, .alu .sub (.dr 5) 6, li 7 5,
      .addx true 6 7, .addx true 3 4, li 0 0, .aluImm .add 0 0, .addx false 0 0] },
  { name := "shift"
    body := [li 0 0x80000001, li 1 33, li 2 32, li 3 0, .move .l (.dr 0) (.dr 4),
      .shImm .lsl 1 4, .move .l (.dr 0) (.dr 5), .shImm .lsr 0 5, .move .l (.dr 0) (.dr 6),
      .shImm .asr 7 6, .move .l (.dr 0) (.dr 7), .shReg .asr 2 7, .shReg .lsl 1 0,
      li 1 0xf00000f1, .shReg .ror 3 1, .move .l (.dr 1) (.dr 2), .shImm .rol 4 2,
      .move .l (.dr 1) (.dr 3), .shImm .ror 1 3, li 0 63] },
  { name := "shift-reg"
    body := [li 0 0xc0000003, li 1 31, .move .l (.dr 0) (.dr 2), .shReg .lsr 1 2, li 3 32,
      .move .l (.dr 0) (.dr 4), .shReg .lsr 3 4, .move .l (.dr 0) (.dr 5), .shReg .rol 1 5,
      .move .l (.dr 0) (.dr 6), .shReg .asr 1 6, .move .l (.dr 0) (.dr 7), .shReg .lsl 3 7] },
  { name := "muldiv"
    body := [li 0 0xfffffff9, li 1 0x80000000, li 2 3, li 3 0xffffffff,
      .move .l (.dr 0) (.dr 4), .mul false (.dr 2) 4, .move .l (.dr 0) (.dr 5),
      .mul true (.dr 2) 5, .move .l (.dr 0) (.dr 6), .divu (.dr 2) 6, .move .l (.dr 3) (.dr 7),
      .divu (.imm 0x10000) 7, .mul true (.dr 3) 1, .mul false (.imm 0x10000) 3] },
  { name := "unary"
    body := [li 0 0x1234ff80, .move .l (.dr 0) (.dr 1), .ext .bw 1, .move .l (.dr 0) (.dr 2),
      .ext .wl 2, .move .l (.dr 0) (.dr 3), .ext .bl 3, .move .l (.dr 0) (.dr 4), .swap 4,
      .move .l (.dr 0) (.dr 5), .neg 5, .move .l (.dr 0) (.dr 6), .not 6, .moveq 7 0x80,
      li 1 0x80000000, .neg 1, .tst .w (.dr 0)] },
  { name := "cond"
    body := [li 0 0x7fffffff, li 1 1, .alu .cmp (.dr 1) 0, .scc .t 2, .scc .f 3, .scc .hi 4,
      .scc .ls 5, .scc .cc 6, .scc .cs 7, .swap 2, .swap 3, .swap 4, .swap 5, .swap 6, .swap 7,
      .alu .cmp (.dr 0) 1, .scc .ne 2, .scc .eq 3, .scc .vc 4, .scc .vs 5, .scc .pl 6,
      .scc .mi 7, .shImm .lsl 0 2, .shImm .lsl 0 3, .shImm .lsl 0 4, .shImm .lsl 0 5,
      .shImm .lsl 0 6, .shImm .lsl 0 7, .aluImm .add 1 0, .scc .ge 2, .scc .lt 3, .scc .gt 4,
      .scc .le 5, .tst .b (.dr 1), .scc .gt 6, .scc .le 7] },
  { name := "branch"
    body := [.moveq 0 0, .moveq 1 5, .moveq 2 0,
      .addq false 3 (.dr 0), .addq true 1 (.dr 1), .bcc .eq (.w 4), .bcc .t (.b 0xf6),
      .bcc .t (.l 10), li 2 0xdead, .addq false 7 (.dr 2), .aluImm .cmp 15 0, .bcc .ne (.l 4),
      .moveq 3 1, .bcc .ls (.b 2), .moveq 4 2] },
  { name := "mem"
    body := [la 0 DATA.toNat, li 1 2, .move .l (.ind 0) (.dr 2), .move .w (.disp 0 6) (.dr 3),
      .move .b (.disp 0 7) (.dr 4), .move .l (.idx 0 ⟨false, 1, true, 2⟩ 3) (.dr 5),
      li 6 0xfffffffe, .move .w (.idx 0 ⟨false, 6, false, 0⟩ 9) (.dr 6),
      .move .l (.abs (BitVec.ofNat 32 (DATA.toNat + 12))) (.dr 7),
      .move .l (.dr 2) (.disp 0 100), .move .w (.dr 3) (.disp 0 107), .move .b (.dr 4) (.disp 0 110),
      .move .l (.disp 0 100) (.dr 1), .move .l (.disp 0 106) (.dr 0),
      .move .l (.imm 0x12345678) (.abs (BitVec.ofNat 32 (DATA.toNat + 200))),
      .move .l (.abs (BitVec.ofNat 32 (DATA.toNat + 201))) (.dr 2),
      .movea .w (.disp 0 0) 1, .movea .l (.idx 0 ⟨true, 0, true, 0⟩ 0) 2,
      .tst .l (.disp 0 4)] },
  { name := "addr"
    body := [la 0 0x20000, .lea (.disp 0 0x7ffc) 1, .lea (.idx 1 ⟨false, 0, true, 0⟩ 0x80) 2,
      .addq true 4 (.ar 0), .addq false 0 (.ar 1), .movea .w (.imm 0x8000) 3,
      .alu .add (.ar 3) 0, .alu .cmp (.ar 2) 0, .move .l (.ar 3) (.dr 1)] },
  { name := "call"
    body := [.moveq 0 0, .moveq 1 0, .bsr (.b 4), .moveq 1 1, .bcc .t (.b 6),
      .addq false 1 (.dr 0), .move .l (.ind 7) (.dr 2), .rts,
      .move .l (.ar 7) (.dr 5), la 2 0x1234, .link 2 0xfff8, .move .l (.ar 7) (.dr 3),
      .alu .sub (.ar 2) 3, .move .l (.imm 0x55) (.ind 7), .move .l (.ind 2) (.dr 4),
      .move .l (.ar 2) (.dr 6), .alu .sub (.dr 5) 6, .unlk 2, .move .l (.ar 7) (.dr 7),
      .alu .sub (.dr 5) 7, .jsr (.abs (BitVec.ofNat 32 (CODE.toNat + 18))), .moveq 5 0] },
  { name := "syscall"
    inp := "hello, m68k".toList.map (·.toNat.toUInt8)
    body := [.moveq 1 1, li 2 DATA.toNat, .moveq 3 8] ++ sys 4 ++ [.move .l (.dr 0) (.dr 5),
      .moveq 1 0, li 2 (DATA.toNat + 16), .moveq 3 8] ++ sys 3 ++ [.move .l (.dr 0) (.dr 6),
      .moveq 1 1, li 2 (DATA.toNat + 16), .move .l (.dr 6) (.dr 3)] ++ sys 4 ++
      [.moveq 1 42, li 0 247, .trap] },
  { name := "read-eof"
    body := [.moveq 1 0, li 2 DATA.toNat, .moveq 3 8] ++ sys 3 ++ [.move .l (.dr 0) (.dr 5)] },
  { name := "fault-divzero", body := [.moveq 1 0, .moveq 2 7, .divu (.dr 1) 2] },
  { name := "fault-store-code", body := [la 0 CODE.toNat, .move .l (.dr 0) (.ind 0)] }]

/-! ## The model run -/

def pipeOracle (inp : List UInt8) : Oracle :=
  ⟨fun hist c =>
    if c.sym = "read" then
      let used := (hist.filter (·.sym = "read")).foldl (fun a e => a + e.result.toNat) 0
      let bs := (inp.drop used).take (c.outCaps.headD 0)
      ⟨UInt64.ofNat bs.length, [bs], 0⟩
    else if c.sym = "write" then ⟨UInt64.ofNat (c.bytesIn.headD []).length, [], 0⟩
    else ⟨0, [], 0⟩⟩

/-- `(d16,An)` read as `(An)`, the operand of model bug 4. -/
def dropDisp : Ea → Ea
  | .disp n _ => .ind n
  | e => e

/-- `decode` with model bug 4. -/
def decodeBug (bug : Nat) (bs : List UInt8) : Option (Instr × Nat) :=
  (decode bs).map fun (i, n) =>
    if bug ≠ 4 then (i, n) else
    match i with
    | .move sz s d => (.move sz (dropDisp s) (dropDisp d), n)
    | .movea sz s a => (.movea sz (dropDisp s) a, n)
    | .lea s a => (.lea (dropDisp s) a, n)
    | .tst sz s => (.tst sz (dropDisp s), n)
    | i => (i, n)

/-- `exec` with the model bugs 1 to 3. -/
def execBug (bug : Nat) (trap : State → Option State) (i : Instr) (n : Nat) (s : State) :
    Option State :=
  let r := s.regs
  match bug, i with
  | 1, .move sz src dst =>
    match dst.addr r with
    | none => exec trap i n s
    | some a => (src.read s sz).bind fun v =>
      (s.mem.writeWord (addr a) sz.bytes v.toUInt64).map fun m =>
        { s.goto { r with ccr := nzf sz v r.ccr.x false false } (r.pc + UInt32.ofNat n) with mem := m }
  | 2, .addx .. =>
    (exec trap i n s).map fun s' => { s' with regs := { s'.regs with ccr := { s'.regs.ccr with x := r.ccr.x } } }
  | 3, .bcc _ (.b _) =>
    (exec trap i n s).map fun s' =>
      if s'.regs.pc = r.pc + UInt32.ofNat n then s' else s'.goto s'.regs (s'.regs.pc - 2)
  | _, i => exec trap i n s

def run (bug : Nat) (oracle : Oracle) : Nat → State → Option (Nat × List UInt8)
  | 0, _ => none
  | fuel + 1, s =>
    if s.world.halted then
      let out := (s.world.events.filter (·.sym = "write")).flatMap (·.bytesIn.headD [])
      let code := ((s.world.events.find? (·.sym = "exit")).map (·.args.headD 0)).getD 0
      some (code.toNat % 256, out)
    else
      match decodeBug bug (s.mem.fetch s.regs.pc.toUInt64 10) with
      | some (i, n) => (execBug bug (linux.trap oracle) i n s).bind (run bug oracle fuel)
      | none => none

def expected (bug : Nat) (c : Case) : Except String String := do
  let bs ← elfBytes c
  let some s0 := Elf.load32 Elf.Config32.m68kLinux linux bs
    | throw s!"{c.name}: the loader refused the file"
  match run bug (pipeOracle c.inp) 100000 s0 with
  | some (code, out) => pure s!"exit {code}\n{String.join (out.map Tests.hexByte)}\n"
  | none => pure "fault\n"

/-- Write each case's ELF file, its input and the outcome the model with bug `bug` expects into
`dir`. -/
def emit (dir : System.FilePath) (bug : Nat := 0) : IO Unit := do
  for c in cases do
    let bs ← IO.ofExcept (elfBytes c)
    IO.FS.writeBinFile (dir / s!"{c.name}.elf") ⟨bs.toArray⟩
    IO.FS.writeBinFile (dir / s!"{c.name}.in") ⟨c.inp.toArray⟩
    IO.FS.writeFile (dir / s!"{c.name}.exp") (← IO.ofExcept (expected bug c))

end Millipede.M68k.CoSim
