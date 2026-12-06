module

public import Millipede.Target.A64.Decode
public import Millipede.Backend.LinuxSyscall
public import Millipede.Backend.Machine

/-!
# The AArch64 machine

The model of the AArch64 machine that runs compiled code. One step fetches the four bytes at the
program counter from executable memory, decodes one instruction of the subset and executes it.
A step is stuck, `none`, when the bytes are not executable or not an instruction of the subset,
when the program counter is not a multiple of four, when an access leaves the accessible memory,
when an access through `sp` finds it not a multiple of 16, which faults on Linux, and when an
instruction reads a register or flag whose value is undefined. Code proved not to get stuck
therefore never depends on such a value.

The model has no entries of C functions, so a call of C is a branch to an address with no code
and is stuck. A system call is the shared Linux model `Backend.SyscallAbi.perform` with the
registers `syscallAbi` names: the number is in `x8`, the arguments are in `x0` to `x5`, the result
goes to `x0`, and the numbers are those of the kernel's generic table.
-/

@[expose] public section

namespace Millipede.A64

/-- The registers that carry the arguments of a Linux system call, in order. -/
def syscallArgRegs : List Reg := [.x0, .x1, .x2, .x3, .x4, .x5]

/-- How AArch64 Linux takes a system call: the number in `x8`, numbered by the generic table, and
the arguments from `x0`. -/
def syscallAbi : Backend.SyscallAbi Reg :=
  { numberReg := .x8, argRegs := syscallArgRegs, canonical := Backend.genericCanonical }

/-- The four condition flags. A flag is `none` when its value is undefined. This is data. -/
structure Flags where
  /-- negative -/
  n : Option Bool
  /-- zero -/
  z : Option Bool
  /-- carry, which a compare sets when the subtraction does not borrow -/
  c : Option Bool
  /-- signed overflow -/
  v : Option Bool
  deriving DecidableEq, Repr, Inhabited

/-- Flags that are all undefined. -/
def Flags.undefined : Flags := { n := none, z := none, c := none, v := none }

/-- The flags of the compare `lhs - rhs`. -/
def Flags.ofCompare (lhs rhs : BitVec 64) : Flags :=
  let difference := lhs - rhs
  { n := some difference.msb, z := some (difference == 0), c := some (rhs.toNat ≤ lhs.toNat),
    v := some (lhs.msb != rhs.msb && difference.msb != lhs.msb) }

/-- Whether a condition holds, or `none` when a flag it reads is undefined. -/
def Cond.eval (cond : Cond) (flags : Flags) : Option Bool := do
  match cond with
  | .eq => flags.z
  | .ne => return !(← flags.z)
  | .hs => flags.c
  | .lo => return !(← flags.c)
  | .hi => return (← flags.c) && !(← flags.z)
  | .ls => return !(← flags.c) || (← flags.z)

/-- The value of a register operation. A division by zero gives zero and a shift takes its
count modulo 64, as the processor does. -/
def RegOp.eval (op : RegOp) (lhs rhs : BitVec 64) : BitVec 64 :=
  match op with
  | .add => lhs + rhs
  | .sub => lhs - rhs
  | .and => lhs &&& rhs
  | .orr => lhs ||| rhs
  | .eor => lhs ^^^ rhs
  | .mul => lhs * rhs
  | .udiv => if rhs = 0 then 0 else lhs / rhs
  | .lslv => lhs <<< (rhs.toNat % 64)
  | .lsrv => lhs >>> (rhs.toNat % 64)

/-- The state of the machine: registers, program counter, flags, memory, the world of events so
far, and the exit status once the process has ended. This is data. -/
structure MachState where
  /-- each register's value, or `none` when it is undefined -/
  regs : Reg → Option (BitVec 64)
  /-- the address of the next instruction -/
  pc : BitVec 64
  /-- the flags -/
  flags : Flags
  /-- the memory -/
  mem : Memory
  /-- the events of the run so far -/
  world : World
  /-- the exit status, once an `exit` system call has ended the process -/
  exitStatus : Option Nat := none

/-- What the machine runs against, as on every fixed-width target. -/
abbrev MachEnv := Backend.MachEnv

namespace MachState

/-- The state with register `reg` set to `value`. -/
def setReg (state : MachState) (reg : Reg) (value : BitVec 64) : MachState :=
  { state with regs := fun other => if other = reg then some value else state.regs other }

/-- The address `[base + offset]`, wrapping at 64 bits as the processor does. An access through
`sp` needs it to be a multiple of 16. -/
def addr (state : MachState) (base : Reg) (offset : Nat) : Option Nat := do
  let baseValue ← state.regs base
  if base = .sp && baseValue.toNat % 16 != 0 then none
  return (baseValue + BitVec.ofNat 64 offset).toNat

/-- The zero-extended value of `width` bytes at `[base + offset]`. -/
def load (state : MachState) (width : Flat.Width) (base : Reg) (offset : Nat) :
    Option (BitVec 64) := do
  loadWord 64 state.mem width.bytes (← state.addr base offset)

/-- The state after storing the low `width` bytes of `value` at `[base + offset]`. -/
def store (state : MachState) (width : Flat.Width) (base : Reg) (offset : Nat)
    (value : BitVec 64) : Option MachState := do
  let mem ← storeWord state.mem width.bytes (← state.addr base offset) value
  return { state with mem }

end MachState

/-- The mask of the 16 bits of a `movk` at shift `shift`. -/
def wideMask (shift : Nat) : BitVec 64 := BitVec.ofNat 64 (0xFFFF * 2 ^ (16 * shift))

/-- The state after a plain instruction, given the address of the next instruction. Labels,
branches and calls are never plain. -/
def execPlain (env : MachEnv) (state : MachState) (next : BitVec 64) :
    Instr → Option MachState
  | .reg op dst lhs rhs => do
    return { state.setReg dst (op.eval (← state.regs lhs) (← state.regs rhs)) with pc := next }
  | .mvn dst src => do return { state.setReg dst (~~~(← state.regs src)) with pc := next }
  | .msub dst lhs rhs acc => do
    let product := (← state.regs lhs) * (← state.regs rhs)
    return { state.setReg dst ((← state.regs acc) - product) with pc := next }
  | .addImm dst src imm => do
    return { state.setReg dst ((← state.regs src) + BitVec.ofNat 64 imm) with pc := next }
  | .subImm dst src imm => do
    return { state.setReg dst ((← state.regs src) - BitVec.ofNat 64 imm) with pc := next }
  | .cmp lhs rhs => do
    return { state with flags := Flags.ofCompare (← state.regs lhs) (← state.regs rhs), pc := next }
  | .cmpImm lhs imm => do
    return { state with flags := Flags.ofCompare (← state.regs lhs) (BitVec.ofNat 64 imm), pc := next }
  | .movz dst imm shift =>
    return { state.setReg dst (BitVec.ofNat 64 (imm * 2 ^ (16 * shift))) with pc := next }
  | .movk dst imm shift => do
    let kept := (← state.regs dst) &&& ~~~(wideMask shift)
    return { state.setReg dst (kept ||| BitVec.ofNat 64 (imm * 2 ^ (16 * shift))) with pc := next }
  | .cset dst cond => do
    let holds ← cond.eval state.flags
    return { state.setReg dst (if holds then 1 else 0) with pc := next }
  | .ldr width dst base offset => do
    return { state.setReg dst (← state.load width base offset) with pc := next }
  | .str width src base offset => do
    return { (← state.store width base offset (← state.regs src)) with pc := next }
  | .ret => do return { state with pc := ← state.regs .x30 }
  | .svc => do
    let effect ← syscallAbi.perform env.syscalls env.oracle
      { regs := state.regs, mem := state.mem, world := state.world }
    return { state.setReg .x0 effect.result with
      mem := effect.mem, world := effect.world, exitStatus := effect.exitStatus, pc := next }
  | .label _ | .b _ | .bcond _ _ | .bl _ => none

/-- The state after a machine instruction at `state.pc`, given the address of the next
instruction. -/
def exec (env : MachEnv) (state : MachState) (next : BitVec 64) : MachInstr → Option MachState
  | .plain instr => execPlain env state next instr
  | .bRel offset => return { state with pc := state.pc + BitVec.ofInt 64 offset }
  | .bcondRel cond offset => do
    let holds ← cond.eval state.flags
    return { state with pc := if holds then state.pc + BitVec.ofInt 64 offset else next }
  | .blRel offset =>
    return { state.setReg .x30 next with pc := state.pc + BitVec.ofInt 64 offset }

/-- The instruction at the program counter, when it is aligned, its bytes are executable and they
decode. -/
def fetch (env : MachEnv) (state : MachState) : Option MachInstr :=
  (env.fetchBytes state.mem state.pc).bind decode

/-- One step of the machine, or `none` when it is stuck or the process has ended. -/
def step (env : MachEnv) (state : MachState) : Option MachState := do
  if state.exitStatus.isSome then none
  let instr ← fetch env state
  exec env state (state.pc + BitVec.ofNat 64 instrLength) instr

end Millipede.A64
