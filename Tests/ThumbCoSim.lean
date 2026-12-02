module

public import Millipede.Target.Thumb.Isa
public import Millipede.Object.Elf.Elf32
public import Tests.Thumb
meta import Millipede.Target.Thumb.Isa
meta import Millipede.Object.Elf.Elf32
meta import Tests.Thumb

@[expose] public section

/-!
# Co-simulation of the Thumb-2 model

`scripts/targets/thumb-cosim.sh` checks the Thumb-2 encoder, the 16-bit decoder, the execution model, the
Linux ABI and the ELF32 writer against `qemu-arm -cpu cortex-m3`. Each case is a short
hand-written sequence of instructions and raw 16-bit halfwords, which `emit` wraps into a whole
program and writes as a static ELF32 executable through `Elf.write32` with
`Elf.Config32.armLinux`, with the entry address's bit 0 set. The script runs the file under qemu
with the case's standard input and compares its exit status and standard output with what the
Lean model computes.

The model run loads the same bytes with the loader model `Elf.load32` and steps the machine with
`Thumb.linux` and an oracle that answers as Linux does on a pipe, until the program exits or gets
stuck. The code lies at `0x10000` and a read-write data segment at `DATA = 0x20000`, whose first
64 bytes hold a pattern with bytes above `0x7F`. A prologue copies the initial `sp` into `r11`
and clears `r1` and `r2`, in which `qemu-arm` passes pointers to the arguments and the environment
while Linux passes zero.
Unless the case exits by itself, an epilogue gathers the flags into `r9` by conditional branches,
puts `sp` less its initial value into `r12`, stores `r0` to `r9`, `r12` and `lr` at
`DATA + 0x1000` through `r10`, writes those 48 bytes to standard output and exits with status 0.
A case therefore uses only `r0` to `r8`, `sp` and `lr`. A case that faults must be killed by a
signal under qemu and must get stuck in the model.

The last argument of `emit` seeds a bug in the model, and `scripts/targets/thumb-cosim.sh --selftest`
requires each to be caught: in bug 1 the modified-immediate patterns `00XY00XY` and `XY00XY00`
are swapped, in bug 2 the carry of `cmp` is inverted, in bug 3 branch targets count from the
branch itself instead of from `pc + 4`, and in bug 4 the decoder reads a first halfword whose top
five bits are `11101` as a 16-bit instruction.
-/

namespace Millipede.Thumb.CoSim

open Millipede Millipede.Thumb

def CODE : UInt64 := 0x10000
def DATA : UInt64 := 0x20000

/-- A case: its name, its code and its standard input. The code is `body`, encoded by the
encoder, followed by the raw 16-bit halfwords `halves`. -/
structure Case where
  name : String
  body : List Instr := []
  halves : List Nat := []
  inp : List UInt8 := []

/-- A move of a small constant. -/
def mov (d : Reg) (v : Nat) : Instr := Instr.movw false d (BitVec.ofNat 16 v)

/-- A 32-bit constant by `movw` and `movt`. -/
def li (d : Reg) (v : Nat) : List Instr :=
  [mov d (v % 65536), Instr.movw true d (BitVec.ofNat 16 (v / 65536))]

/-- A system call with number `nr`. -/
def sys (nr : Nat) : List Instr := [mov 7 nr, Instr.svc]

/-- A conditional branch over the next `k` bytes. -/
def skip (c : Cond) (k : Nat) : Instr := Instr.bcond c (BitVec.ofNat 20 (k / 2))

/-- `b.w` and `bl` to `off` bytes from `pc + 4`, as the encoded `S:J1:J2:imm10:imm11` field. -/
def brField (off : Int) : BitVec 24 :=
  let x := BitVec.ofInt 24 (off / 2)
  let s := x.toNat / 8388608
  BitVec.ofNat 24 (s * 8388608 + (x.toNat / 4194304 % 2 + s + 1) % 2 * 4194304 +
    (x.toNat / 2097152 % 2 + s + 1) % 2 * 2097152 + x.toNat % 2097152)

def prologue : List Instr := [Instr.shImm .lsl false 11 13 0, mov 1 0, mov 2 0]

/-- The epilogue of the module documentation. -/
def epilogue : List Instr :=
  [mov 9 0, skip .pl 4, Instr.dpImm .orr false 9 9 8, skip .ne 4, Instr.dpImm .orr false 9 9 4,
   skip .cc 4, Instr.dpImm .orr false 9 9 2, skip .vc 4, Instr.dpImm .orr false 9 9 1,
   Instr.shImm .lsl false 12 13 0, Instr.dpReg .sub false 12 12 11] ++ li 10 (DATA.toNat + 0x1000) ++
  ((List.range 10).map fun k => (Instr.ldst false .w (BitVec.ofNat 4 k) 10 (BitVec.ofNat 12 (4 * k)))) ++
  [Instr.ldst false .w 12 10 40, Instr.ldst false .w 14 10 44, mov 0 1,
   Instr.shImm .lsl false 1 10 0, mov 2 48] ++ sys 4 ++ [mov 0 0] ++ sys 1

def dataBytes : List UInt8 := (List.range 64).map fun k => UInt8.ofNat (37 * k + 0x81)

def image (enc : Instr → List UInt8) (c : Case) : Image :=
  let code := (prologue ++ c.body).flatMap enc ++ c.halves.flatMap (natBytes 2) ++
    epilogue.flatMap enc
  { segments := [⟨CODE, code, code.length, Perm.rx⟩, ⟨DATA, dataBytes, 0x2000, Perm.rw⟩]
    entry := CODE + 1
    stackSize := 0x10000 }

def elfBytes (enc : Instr → List UInt8) (c : Case) : Except String (List UInt8) :=
  Elf.write32 Elf.Config32.armLinux 12 thumbLinuxStackTop (image enc c)

/-! ## The cases -/

def cases : List Case := [
  { name := "entry" },
  { name := "alu"
    body := li 0 0xfffffff9 ++ [mov 1 3,
      Instr.dpReg .add true 2 0 1, Instr.dpReg .sub true 3 0 1, Instr.dpReg .rsb false 4 0 1,
      Instr.dpReg .and false 5 0 1, Instr.dpReg .orr false 6 0 1, Instr.dpReg .eor false 7 0 1,
      Instr.dpImm .add true 8 1 0x1ff, Instr.dpImm .sub false 14 0 0x2ab, Instr.addw false 4 4 0xfff,
      Instr.addw true 5 5 0x123, Instr.dpImm .rsb true 6 1 0x4c3] },
  { name := "imm"
    body := [Instr.movImm false 0 0x1ab, Instr.movImm false 1 0x2ab, Instr.movImm false 2 0x3ab,
      Instr.movImm false 3 0x4ff, Instr.movImm true 4 0xfff, Instr.dpImm .eor false 5 3 0x155,
      Instr.dpImm .and true 6 4 0x7c0, Instr.movw false 7 0xbeef, Instr.movw true 7 0xdead,
      Instr.dpImm .orr true 8 7 0x255] },
  { name := "shift"
    body := li 0 0x80000001 ++ [mov 1 33, mov 2 32, mov 3 1,
      Instr.shImm .lsl true 4 0 1, Instr.shImm .lsr true 5 0 0, Instr.shImm .asr false 6 0 0,
      Instr.shImm .asr true 7 0 31, Instr.shReg .lsl true 8 0 2, Instr.shReg .lsr false 14 0 1,
      Instr.shReg .asr true 1 0 1, Instr.shReg .lsr true 2 0 3, Instr.shImm .lsl false 3 0 0] },
  { name := "cond"
    body := li 0 0x7fffffff ++ [mov 1 1, mov 2 0, Instr.cmpReg false 0 1] ++
      (([Cond.eq, .ne, .cs, .cc, .mi, .pl, .vs, .vc, .hi, .ls, .ge, .lt, .gt, .le].zip
        (List.range 14)).flatMap fun (c, k) =>
          [skip c 4, Instr.dpImm .orr false 2 2 (BitVec.ofNat 12 (if k < 8 then 1 <<< k else 0)),
           skip c 4, Instr.dpImm .orr false 3 3 (BitVec.ofNat 12 (if k < 8 then 0 else 1 <<< (k - 8)))]) ++
      [Instr.cmpImm true 0 1, Instr.dpReg .add false 4 2 3, Instr.cmpImm false 1 0x1ab,
       Instr.cmpReg true 0 0] },
  { name := "muldiv"
    body := li 0 0xfffffff9 ++ li 1 0x80000000 ++ [mov 2 3, mov 3 0] ++ li 4 0xffffffff ++
      [Instr.mul false 5 0 2, Instr.div true 6 0 2, Instr.div false 7 0 2, Instr.div true 8 0 3,
       Instr.div false 14 0 3, Instr.div true 0 1 4, Instr.div false 3 4 2] },
  { name := "mem"
    body := li 0 DATA.toNat ++ [
      Instr.ldst true .w 1 0 4, Instr.ldst true .h 2 0 6, Instr.ldst true .b 3 0 7,
      mov 4 3, Instr.ldstReg true .w 5 0 4 2, Instr.ldstReg true .b 6 0 4 0,
      Instr.ldst false .w 1 0 100, Instr.ldst false .h 2 0 107, Instr.ldst false .b 3 0 110,
      Instr.ldst true .w 7 0 100, Instr.ldst true .w 8 0 106, Instr.ldstReg false .h 5 0 4 3,
      Instr.ldst true .w 14 0 24,
      Instr.dpImm .sub false 13 13 16, Instr.ldst false .w 1 13 8, Instr.ldst true .h 4 13 9,
      Instr.addw false 13 13 16] },
  { name := "call"
    body := [mov 0 0, mov 1 5,
      Instr.dpImm .add false 0 0 3, Instr.dpImm .sub true 1 1 1, skip .eq 4, Instr.b (brField (-12)),
      Instr.bl (brField 8), mov 2 1, Instr.b (brField 6), Instr.dpImm .add false 3 0 1, Instr.bx 14,
      mov 4 7, Instr.bl (brField (-14)), Instr.dpImm .sub false 13 13 8, Instr.ldst false .w 14 13 0,
      mov 14 0, Instr.ldst true .w 5 13 0, Instr.addw false 13 13 8] },
  { name := "narrow"
    halves := [0x2005, 0x2103, 0x1842, 0x1a43, 0x1d0c, 0x3c02, 0x4048,
      0x0089, 0x08ca, 0x4259, 0x4351, 0x2a05, 0x4691, 0x4628,
      0xb082, 0x9001, 0x9e01, 0xa801, 0xb002, 0xd000, 0x3001,
      0xe000, 0x3001, 0x4288, 0x40cc, 0x4108, 0x42c1, 0x4301,
      0x4002] },
  { name := "syscall"
    inp := "hello, thumb".toList.map (·.toNat.toUInt8)
    body := [mov 0 1] ++ li 1 DATA.toNat ++ [mov 2 8] ++ sys 4 ++ [Instr.shImm .lsl false 5 0 0,
      mov 0 0] ++ li 1 (DATA.toNat + 16) ++ [mov 2 8] ++ sys 3 ++ [Instr.shImm .lsl false 6 0 0,
      mov 0 1] ++ li 1 (DATA.toNat + 16) ++ [Instr.shImm .lsl false 2 6 0] ++ sys 4 ++
      [mov 0 42] ++ sys 248 },
  { name := "read-eof"
    body := [mov 0 0] ++ li 1 DATA.toNat ++ [mov 2 8] ++ sys 3 ++ [Instr.shImm .lsl false 5 0 0] },
  { name := "fault-store-code", body := li 0 CODE.toNat ++ [Instr.ldst false .w 1 0 0] },
  { name := "fault-bx-arm", body := [mov 0 0x100, Instr.bx 0] }]

/-! ## The model run -/

def pipeOracle (inp : List UInt8) : Oracle :=
  ⟨fun hist c =>
    if c.sym = "read" then
      let used := (hist.filter (·.sym = "read")).foldl (fun a e => a + e.result.toNat) 0
      let bs := (inp.drop used).take (c.outCaps.headD 0)
      ⟨UInt64.ofNat bs.length, [bs], 0⟩
    else if c.sym = "write" then ⟨UInt64.ofNat (c.bytesIn.headD []).length, [], 0⟩
    else ⟨0, [], 0⟩⟩

/-- `decode` with model bug 4. -/
def decodeBug (bug : Nat) (bs : List UInt8) : Option (Instr × Nat) :=
  match bug, bs with
  | 4, b0 :: b1 :: _ => if half b0 b1 / 2048 = 29 then (decodeNarrow (half b0 b1)).map (·, 2) else decode bs
  | _, bs => decode bs

/-- `exec` with the model bugs 1 to 3. -/
def execBug (bug : Nat) (trap : State → Option State) (i : Instr) (n : Nat) (s : State) :
    Option State :=
  let swap (imm : BitVec 12) : BitVec 12 :=
    if imm.toNat / 1024 = 0 ∧ (imm.toNat / 256 % 4 = 1 ∨ imm.toNat / 256 % 4 = 2) then imm ^^^ 0x300
    else imm
  let back (s' : State) : State :=
    if s'.regs.pc = s.regs.pc + UInt32.ofNat n then s' else s'.goto s'.regs (s'.regs.pc - 4)
  match bug, i with
  | 1, .dpImm op f d a imm => exec trap (.dpImm op f d a (swap imm)) n s
  | 1, .movImm f d imm => exec trap (.movImm f d (swap imm)) n s
  | 1, .cmpImm g a imm => exec trap (.cmpImm g a (swap imm)) n s
  | 2, .cmpImm false .. | 2, .cmpReg false .. =>
    (exec trap i n s).map fun s' => { s' with regs := { s'.regs with fl := { s'.regs.fl with c := !s'.regs.fl.c } } }
  | 3, .b .. | 3, .bl .. | 3, .bcond .. => (exec trap i n s).map back
  | _, i => exec trap i n s

def run (bug : Nat) (oracle : Oracle) : Nat → State → Option (Nat × List UInt8)
  | 0, _ => none
  | fuel + 1, s =>
    if s.world.halted then
      let out := (s.world.events.filter (·.sym = "write")).flatMap (·.bytesIn.headD [])
      let code := ((s.world.events.find? (·.sym = "exit")).map (·.args.headD 0)).getD 0
      some (code.toNat % 256, out)
    else
      match decodeBug bug (s.mem.fetch s.regs.pc.toUInt64 4) with
      | some (i, n) => (execBug bug (linux.trap oracle) i n s).bind (run bug oracle fuel)
      | none => none

def expected (bug : Nat) (c : Case) : Except String String := do
  let bs ← elfBytes bytes c
  let some s0 := Elf.load32 Elf.Config32.armLinux linux bs
    | throw s!"{c.name}: the loader refused the file"
  match run bug (pipeOracle c.inp) 100000 s0 with
  | some (code, out) => pure s!"exit {code}\n{String.join (out.map Tests.hexByte)}\n"
  | none => pure "fault\n"

/-- Write each case's ELF file, its input and the outcome the model with bug `bug` expects into
`dir`. -/
def emit (dir : System.FilePath) (bug : Nat := 0) : IO Unit := do
  for c in cases do
    let bs ← IO.ofExcept (elfBytes bytes c)
    IO.FS.writeBinFile (dir / s!"{c.name}.elf") ⟨bs.toArray⟩
    IO.FS.writeBinFile (dir / s!"{c.name}.in") ⟨c.inp.toArray⟩
    IO.FS.writeFile (dir / s!"{c.name}.exp") (← IO.ofExcept (expected bug c))

end Millipede.Thumb.CoSim
