module

public import Millipede.Target.RV64.Decode
public import Millipede.Backend.LinuxSyscall

/-!
# The RISC-V 64 machine

The model of the RV64IM machine that runs compiled code. One step fetches the four bytes at the
program counter from executable memory, decodes one instruction of the subset and executes it.
A step is stuck, `none`, when the bytes are not executable or not an instruction of the subset,
when the program counter is not a multiple of four, when an access leaves the accessible memory,
and when an instruction reads a register whose value is undefined. Code proved not to get stuck
therefore never depends on such a value. Register `zero` always reads as 0 and a write to it is
dropped.

The model has no entries of C functions, so a call of C is a jump to an address with no code and
is stuck. A system call is the shared Linux model `Backend.SyscallAbi.perform` with the registers
`syscallAbi` names: the number is in `a7`, the arguments are in `a0` to `a5`, the result goes to
`a0`, and the numbers are those of the kernel's generic table, as on AArch64.
-/

@[expose] public section

namespace Millipede.RV64

/-- The value of a register operation. A division by zero gives all ones and a remainder by zero
gives the dividend, and a shift takes its count modulo 64, as the processor does. -/
def RegOp.eval (op : RegOp) (lhs rhs : BitVec 64) : BitVec 64 :=
  match op with
  | .add => lhs + rhs
  | .sub => lhs - rhs
  | .and => lhs &&& rhs
  | .or => lhs ||| rhs
  | .xor => lhs ^^^ rhs
  | .sll => lhs <<< (rhs.toNat % 64)
  | .srl => lhs >>> (rhs.toNat % 64)
  | .sltu => if lhs.toNat < rhs.toNat then 1 else 0
  | .mul => lhs * rhs
  | .divu => if rhs = 0 then BitVec.allOnes 64 else lhs / rhs
  | .remu => if rhs = 0 then lhs else lhs % rhs

/-- The value of an immediate operation on a register and the sign-extended immediate. -/
def ImmOp.eval (op : ImmOp) (src : BitVec 64) (imm : Int) : BitVec 64 :=
  let value : BitVec 64 := BitVec.ofInt 64 imm
  match op with
  | .addi => src + value
  | .xori => src ^^^ value
  | .sltiu => if src.toNat < value.toNat then 1 else 0

/-- Whether a branch condition holds of two registers' values. -/
def Cond.eval (cond : Cond) (lhs rhs : BitVec 64) : Bool :=
  match cond with
  | .eq => lhs == rhs
  | .ne => lhs != rhs
  | .ltu => decide (lhs.toNat < rhs.toNat)
  | .geu => decide (rhs.toNat ≤ lhs.toNat)

/-- The registers that carry the arguments of a Linux system call, in order. -/
def syscallArgRegs : List Reg := [.a0, .a1, .a2, .a3, .a4, .a5]

/-- How RISC-V Linux takes a system call: the number in `a7`, numbered by the generic table, and
the arguments from `a0`. -/
def syscallAbi : Backend.SyscallAbi Reg :=
  { numberReg := .a7, argRegs := syscallArgRegs, canonical := Backend.genericCanonical }

/-- The state of the machine: registers, program counter, memory, the world of events so far, and
the exit status once the process has ended. This is data. -/
structure MachState where
  /-- each register's value, or `none` when it is undefined; `zero` is read through `get` -/
  regs : Reg → Option (BitVec 64)
  /-- the address of the next instruction -/
  pc : BitVec 64
  /-- the memory -/
  mem : Memory
  /-- the events of the run so far -/
  world : World
  /-- the exit status, once an `exit` system call has ended the process -/
  exitStatus : Option Nat := none

/-- What the machine runs against: the executable regions, the system-call model and the oracle.
This is data, fixed for a whole run. -/
structure MachEnv where
  /-- the regions from which instructions may be fetched -/
  code : List Region
  /-- which buffers each system call reads and writes -/
  syscalls : SyscallSpec
  /-- the oracle that answers extern calls -/
  oracle : Oracle

namespace MachState

/-- The value of a register: 0 for `zero`, and otherwise what the state holds. -/
def get (state : MachState) (reg : Reg) : Option (BitVec 64) :=
  if reg = .zero then some 0 else state.regs reg

/-- The state with register `reg` set to `value`, which a write to `zero` leaves alone. -/
def setReg (state : MachState) (reg : Reg) (value : BitVec 64) : MachState :=
  if reg = .zero then state
  else { state with regs := fun other => if other = reg then some value else state.regs other }

/-- The address `base + offset`, wrapping at 64 bits as the processor does. -/
def addr (state : MachState) (base : Reg) (offset : Int) : Option Nat := do
  return ((← state.get base) + BitVec.ofInt 64 offset).toNat

/-- The zero-extended value of `width` bytes at `base + offset`. -/
def load (state : MachState) (width : Flat.Width) (base : Reg) (offset : Int) :
    Option (BitVec 64) := do
  loadWord 64 state.mem width.bytes (← state.addr base offset)

/-- The state after storing the low `width` bytes of `value` at `base + offset`. -/
def store (state : MachState) (width : Flat.Width) (base : Reg) (offset : Int)
    (value : BitVec 64) : Option MachState := do
  let mem ← storeWord state.mem width.bytes (← state.addr base offset) value
  return { state with mem }

end MachState

/-- The state after a plain instruction, given the address of the next instruction. Labels,
jumps, branches and calls are never plain. -/
def execPlain (env : MachEnv) (state : MachState) (next : BitVec 64) :
    Instr → Option MachState
  | .reg op dst lhs rhs => do
    return { state.setReg dst (op.eval (← state.get lhs) (← state.get rhs)) with pc := next }
  | .imm op dst src imm => do
    return { state.setReg dst (op.eval (← state.get src) imm) with pc := next }
  | .slli dst src shamt => do
    return { state.setReg dst ((← state.get src) <<< shamt) with pc := next }
  | .lui dst imm => return { state.setReg dst (BitVec.ofInt 64 (imm * 4096)) with pc := next }
  | .load width dst base offset => do
    return { state.setReg dst (← state.load width base offset) with pc := next }
  | .store width src base offset => do
    return { (← state.store width base offset (← state.get src)) with pc := next }
  | .ret => do return { state with pc := (← state.get .ra) &&& ~~~1 }
  | .ecall => do
    let effect ← syscallAbi.perform env.syscalls env.oracle
      { regs := state.get, mem := state.mem, world := state.world }
    return { state.setReg .a0 effect.result with
      mem := effect.mem, world := effect.world, exitStatus := effect.exitStatus, pc := next }
  | .label _ | .j _ | .branch _ _ _ _ | .call _ => none

/-- The state after a machine instruction at `state.pc`, given the address of the next
instruction. -/
def exec (env : MachEnv) (state : MachState) (next : BitVec 64) : MachInstr → Option MachState
  | .plain instr => execPlain env state next instr
  | .jalRel rd offset =>
    return { state.setReg rd next with pc := state.pc + BitVec.ofInt 64 offset }
  | .branchRel cond lhs rhs offset => do
    let holds := cond.eval (← state.get lhs) (← state.get rhs)
    return { state with pc := if holds then state.pc + BitVec.ofInt 64 offset else next }

/-- Whether every byte of `[addr, addr + count)` lies in an executable region. -/
def executable (env : MachEnv) (addr count : Nat) : Bool :=
  (List.range count).all fun i => env.code.any fun region => region.contains (addr + i)

/-- The instruction at the program counter, when it is aligned, its bytes are executable and they
decode. -/
def fetch (env : MachEnv) (state : MachState) : Option MachInstr := do
  if state.pc.toNat % 4 != 0 || !executable env state.pc.toNat instrLength then none
  decode (state.mem.readBytes state.pc.toNat instrLength)

/-- One step of the machine, or `none` when it is stuck or the process has ended. -/
def step (env : MachEnv) (state : MachState) : Option MachState := do
  if state.exitStatus.isSome then none
  let instr ← fetch env state
  exec env state (state.pc + BitVec.ofNat 64 instrLength) instr

end Millipede.RV64
