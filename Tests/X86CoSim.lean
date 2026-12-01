module

public import Millipede.Target.X86.Isa
public import Millipede.Object.Elf.Elf32
public import Tests.X86
public import Tests.ThumbCoSim
meta import Millipede.Target.X86.Isa
meta import Millipede.Object.Elf.Elf32
meta import Tests.X86
meta import Tests.ThumbCoSim

@[expose] public section

/-!
# Co-simulation of the i386 model

`scripts/targets/x86-cosim.sh` checks the i386 encoder, decoder, execution model, Linux ABI and ELF32
writer against `qemu-i386`. Each case is a short hand-written sequence of instructions, which
`emit` wraps into a whole program and writes as a static ELF32 executable through `Elf.write32`
with `Elf.Config32.i386Linux`. The script runs the file under qemu with the case's standard input
and compares its exit status and standard output with what the Lean model computes.

The model run loads the same bytes with the loader model `Elf.load32` and steps the machine with
`X86.linux` and an oracle that answers as Linux does on a pipe, until the program exits or gets
stuck. The code lies at `0x10000` and a read-write data segment at `DATA = 0x20000`, whose first
64 bytes hold a pattern with bytes above `0x7F`. A prologue stores the initial `esp` at
`DATA + 0x1100`. Unless the case exits by itself, an epilogue stores `eax`, `ecx`, `edx`, `ebx`,
`esp` less its initial value, `ebp`, `esi` and `edi` at `REC = DATA + 0x1000`, then CF, ZF, SF and
OF as one byte each, writes the 128 bytes from `REC` to standard output and exits with status 0.
A case may keep further results in the scratch area `SCR = REC + 64`, which is part of that
output. A case that faults must be killed by a signal under qemu and must get stuck in the model.

The last argument of `emit` seeds a bug in the model, and `scripts/targets/x86-cosim.sh --selftest`
requires each to be caught: in bug 1 the carry of `sub` and `cmp` is inverted, in bug 2 the 8-bit
displacement of `jcc` and `jmp` is zero-extended instead of sign-extended, and in bug 3 a shift
by `cl` takes the count modulo 64 instead of 32, so that a count from 32 to 63 clears the
register.
-/

namespace Millipede.X86.CoSim

open Millipede Millipede.X86


def CODE : UInt64 := 0x10000
def DATA : UInt32 := 0x20000
def REC : UInt32 := DATA + 0x1000
def SCR : UInt32 := REC + 64
def SAVE : UInt32 := DATA + 0x1100

/-- A case: its name, its code and its standard input. -/
structure Case where
  name : String
  body : List Instr := []
  inp : List UInt8 := []

/-- The length of the encoding of a sequence. -/
def len (is : List Instr) : Nat := (is.flatMap encode).length

/-- A conditional 8-bit branch over `is`, followed by `is`. -/
def over (c : X64.Cond) (is : List Instr) : List Instr := .jcc8 c (UInt8.ofNat (len is)) :: is

/-- A system call with number `nr`. -/
def sys (nr : Nat) : List Instr := [.movRI .eax (UInt32.ofNat nr), .int80]

/-- Store register `r` into the scratch area at `off`. -/
def keep (r : Reg) (off : Nat) : Instr := .store (.abs (SCR + UInt32.ofNat off)) r

/-- Store CF, ZF, SF and OF as bytes at `SCR + off`, through `al`. -/
def keepFlags (off : Nat) : List Instr :=
  ([X64.Cond.b, .e, .s, .o].zip (List.range 4)).flatMap fun (c, k) =>
    [.setcc c .eax, .store8 (.abs (SCR + UInt32.ofNat (off + k))) .eax]

def prologue : List Instr := [.store (.abs SAVE) .esp]

/-- The epilogue of the module documentation. -/
def epilogue : List Instr :=
  ([Reg.eax, .ecx, .edx, .ebx, .esp, .ebp, .esi, .edi].zip (List.range 8)).filterMap
    (fun (r, k) => if r = .esp then none else some (.store (.abs (REC + UInt32.ofNat (4 * k))) r)) ++
  ([X64.Cond.b, .e, .s, .o].zip (List.range 4)).flatMap
    (fun (c, k) => [.setcc c .eax, .store8 (.abs (REC + 32 + UInt32.ofNat k)) .eax]) ++
  [.movRR .eax .esp, .aluRM .sub .eax (.abs SAVE), .store (.abs (REC + 16)) .eax,
   .movRI .ebx 1, .movRI .ecx REC, .movRI .edx 128] ++ sys 4 ++ [.movRI .ebx 0] ++ sys 1

def dataBytes : List UInt8 := (List.range 64).map fun k => UInt8.ofNat (37 * k + 0x81)

def image (enc : Instr → List UInt8) (c : Case) : Image :=
  let code := (prologue ++ c.body ++ epilogue).flatMap enc
  { segments := [⟨CODE, code, code.length, Perm.rx⟩, ⟨DATA.toUInt64, dataBytes, 0x2000, Perm.rw⟩]
    entry := CODE
    stackSize := 0x10000 }

def elfBytes (c : Case) : Except String (List UInt8) :=
  Elf.write32 Elf.Config32.i386Linux 12 x86LinuxStackTop (image encode c)

/-! ## The cases -/

def conds : List X64.Cond := [.o, .no, .b, .ae, .e, .ne, .be, .a, .s, .ns, .l, .ge, .le, .g]

/-- Compare `a` with `b`, then store the outcome of every condition as a byte at `SCR + off`,
through the byte registers in turn. -/
def allConds (a b : UInt32) (off : Nat) : List Instr :=
  [.movRI .esi a, .movRI .edi b, .aluRR .cmp .esi .edi] ++
  ((conds.zip (List.range 14)).flatMap fun (c, k) =>
    let r := Reg.all[k % 8]!
    [.setcc c r, .store8 (.abs (SCR + UInt32.ofNat (off + k))) r])

def loopBody : List Instr := [.aluRR .add .eax .ecx, .aluRI .sub .ecx 1]

/-- An addition to `ebp` and a jump, the shape of the two blocks the `branch` case jumps
between. -/
def hop : List Instr := [.aluRI .add .ebp 0, .jmp 0]

def fn : List Instr := [.aluRI .add .eax 100, .push .eax, .pop .edx, .ret]

def cases : List Case := [
  { name := "entry" },
  { name := "alu"
    body := [.movRI .eax 0xfffffff9, .movRI .ebx 3, .movRR .ecx .eax, .aluRR .add .ecx .ebx,
      .movRR .edx .eax, .aluRR .sub .edx .ebx, .movRR .esi .ebx, .aluRR .sub .esi .eax] ++
      keepFlags 0 ++
      [.movRR .edi .eax, .aluRR .xor .edi .ebx, .aluRI .and .eax 0xff0, .aluRI .or .ebx 0x80000000,
       .aluRI .sub .ebp 1] ++ keepFlags 4 ++
      [.aluRI .add .ebp 1] ++ keepFlags 8 ++ [.aluRI .cmp .ebx 0x80000004] },
  { name := "adc-sbb"
    body := [.movRI .eax 0xffffffff, .movRI .edx 1, .movRI .ecx 1, .movRI .ebx 2,
      .aluRR .add .eax .ecx, .aluRR .adc .edx .ebx] ++ keepFlags 0 ++
      [.movRI .ebx 0, .movRI .ecx 0, .aluRI .sub .ebx 1, .aluRI .sbb .ecx 0] ++ keepFlags 4 ++
      [.movRI .esi 0x7fffffff, .aluRI .cmp .ebx 0, .aluRI .adc .esi 0] ++ keepFlags 8 ++
      [.movRI .edi 0x80000000, .aluRI .cmp .ebp 1, .aluRI .sbb .edi 0] },
  { name := "cond"
    body := allConds 0x7fffffff 0xffffffff 0 ++ allConds 5 5 14 ++ allConds 1 0x80000000 28 ++
      allConds 0x80000000 1 42 },
  { name := "muldiv"
    body := [.movRI .eax 0xfffffff9, .movRI .ecx 3, .mul .ecx, keep .eax 0, keep .edx 4] ++
      keepFlags 8 ++
      [.movRI .eax 7, .mul .ecx] ++ keepFlags 12 ++
      [.movRI .esi 0x10000, .imul .esi .esi] ++ keepFlags 16 ++ [keep .esi 20,
       .movRI .ebx 0xfffffffe, .imulI .edi .ebx 0x7fffffff] ++ keepFlags 24 ++ [keep .edi 28,
       .movRI .ebx 0xfffffffe, .imul .ebx .ebx,
       .movRI .edx 1, .movRI .eax 5, .movRI .ecx 7, .div .ecx, .imulI .ebp .ecx 0xfffffffd] },
  { name := "shift"
    body := [.movRI .eax 0x80000001, .movRR .ebx .eax, .shiftI .shl .ebx 1] ++ keepFlags 0 ++
      [.movRR .ecx .eax, .shiftI .shr .ecx 1] ++ keepFlags 4 ++
      [.movRR .edx .eax, .shiftI .sar .edx 31] ++ keepFlags 8 ++
      [.movRR .esi .eax, .shiftI .sar .esi 33, keep .esi 12, .movRR .esi .eax,
       .shiftI .shr .esi 4] ++ keepFlags 16 ++
      [.movRI .ecx 33, .movRR .edi .eax, .shiftCL .shl .edi] ++ keepFlags 20 ++ [keep .edi 24,
       .movRI .ecx 0x20, .movRR .edi .eax, .shiftCL .shr .edi, keep .edi 28,
       .movRI .ecx 0xff, .movRR .ebp .eax, .shiftCL .sar .ebp] ++ keepFlags 32 ++
      [.movRI .ecx 2, .movRR .ebx .eax, .shiftCL .shr .ebx, .shiftI .shl .ecx 0,
       .movRI .ecx 63, .movRR .edx .eax, .shiftCL .shl .edx] },
  { name := "mem"
    body := [.movRI .eax DATA, .movRI .ebx 3,
      .load .ecx (.base .eax 4), .load8 .edx (.base .eax 7), .load16 .esi (.base .eax 6),
      .load .edi (.sib .eax ⟨.ebx, nofun⟩ .s4 1), keep .edi 0,
      .load .edi (.sib .eax ⟨.ebx, nofun⟩ .s8 0), keep .edi 4,
      .load .edi (.abs (DATA + 9)), keep .edi 8, .load16 .edi (.sib .eax ⟨.ebx, nofun⟩ .s2 0),
      keep .edi 12,
      .store (.base .eax 100) .ecx, .store16 (.base .eax 107) .edx, .store8 (.base .eax 110) .esi,
      .store8 (.base .eax 111) .esp, .load .ebp (.base .eax 100), keep .ebp 16,
      .load .ebp (.base .eax 108), keep .ebp 20, .lea .ebp (.sib .eax ⟨.ebx, nofun⟩ .s8 0xfffffff0),
      .aluRM .add .ebp (.base .eax 0), .aluRM .xor .ebp (.abs (DATA + 12)), keep .ebp 24,
      .movzx .edi .ecx, .movzx .esi .ebp, .aluRM .cmp .ecx (.base .eax 4),
      .aluRI .sub .esp 16, .store (.base .esp 4) .ecx, .load16 .ebp (.base .esp 5),
      .aluRI .add .esp 16] },
  { name := "branch"
    body := [.movRI .eax 0, .movRI .ecx 5] ++ loopBody ++
      [.jcc8 .ne (UInt8.ofNat (256 - (len loopBody + 2)))] ++
      over .e [.movRI .ebx 1] ++ over .ne [.movRI .ebx 2] ++
      [.jcc .ne (UInt32.ofNat (len [.movRI .edx 7])), .movRI .edx 7,
       .jmp8 (UInt8.ofNat (len [.movRI .esi 9])), .movRI .esi 9,
       .call (UInt32.ofNat (len [Instr.jmp8 0])), .jmp8 (UInt8.ofNat (len fn))] ++ fn ++
      [.push .eax, .movRI .eax 0, .pop .edi, .movRI .ebp 0, .movRI .esi 0,
       .jmp (UInt32.ofNat (len hop)), .aluRI .add .ebp 2, .jmp (UInt32.ofNat (len hop)),
       .aluRI .add .ebp 5, .jmp (UInt32.ofNat (2 ^ 32 - 2 * len hop)),
       .aluRI .add .esi 1, .aluRI .cmp .esi 3,
       .jcc .b (UInt32.ofNat (2 ^ 32 - len [.aluRI .add .esi 1, .aluRI .cmp .esi 3, .jcc .b 0]))] },
  { name := "syscall"
    inp := "hello, i386".toList.map (·.toNat.toUInt8)
    body := [.movRI .ebx 1, .movRI .ecx DATA, .movRI .edx 8] ++ sys 4 ++ [.movRR .esi .eax,
      .movRI .ebx 0, .movRI .ecx (DATA + 16), .movRI .edx 8] ++ sys 3 ++ [.movRR .edi .eax,
      .movRI .ebx 1, .movRI .ecx (DATA + 16), .movRR .edx .edi] ++ sys 4 ++
      [.movRI .ebx 42] ++ sys 252 },
  { name := "read-eof"
    body := [.movRI .ebx 0, .movRI .ecx DATA, .movRI .edx 8] ++ sys 3 ++ [.movRR .esi .eax] },
  { name := "fault-div0", body := [.movRI .ecx 0, .div .ecx] },
  { name := "fault-div-overflow", body := [.movRI .edx 7, .movRI .ecx 7, .div .ecx] },
  { name := "fault-store-code", body := [.movRI .eax (UInt32.ofNat CODE.toNat), .store (.base .eax 0) .ecx] }]

/-! ## The model run -/

/-- `exec` with the model bugs 1 to 3. -/
def execBug (bug : Nat) (trap : State → Option State) (i : Instr) (n : Nat) (s : State) :
    Option State :=
  let flipCF (s' : State) : State :=
    { s' with regs := { s'.regs with flags := { s'.regs.flags with cf := !s'.regs.flags.cf } } }
  let isSub (op : Alu) := op == .sub || op == .cmp
  match bug, i with
  | 1, .aluRR op .. | 1, .aluRI op .. | 1, .aluRM op .. =>
    if isSub op then (exec trap i n s).map flipCF else exec trap i n s
  | 2, .jcc8 c rel => exec trap (.jcc c rel.toUInt32) n s
  | 2, .jmp8 rel => exec trap (.jmp rel.toUInt32) n s
  | 3, .shiftCL _ d =>
    if s.regs.gpr .ecx &&& 63 ≥ 32 then
      some (s.withRegs { s.regs.set d 0 with eip := s.regs.eip + UInt32.ofNat n })
    else exec trap i n s
  | _, i => exec trap i n s

def run (bug : Nat) (oracle : Oracle) : Nat → State → Option (Nat × List UInt8)
  | 0, _ => none
  | fuel + 1, s =>
    if s.world.halted then
      let out := (s.world.events.filter (·.sym = "write")).flatMap (·.bytesIn.headD [])
      let code := ((s.world.events.find? (·.sym = "exit")).map (·.args.headD 0)).getD 0
      some (code.toNat % 256, out)
    else
      match decode (s.mem.fetch s.regs.eip.toUInt64 15) with
      | some (i, n) => (execBug bug (linux.trap oracle) i n s).bind (run bug oracle fuel)
      | none => none

def expected (bug : Nat) (c : Case) : Except String String := do
  let bs ← elfBytes c
  let some s0 := Elf.load32 Elf.Config32.i386Linux linux bs
    | throw s!"{c.name}: the loader refused the file"
  match run bug (Thumb.CoSim.pipeOracle c.inp) 100000 s0 with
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

end Millipede.X86.CoSim
