module

public import Millipede.Target.RV32.Decode
public import Millipede.Backend.LinuxSyscall
public import Millipede.Backend.Machine

/-!
# The RISC-V 32 machine

The model of the RV32IM machine. One step fetches the four bytes at the program counter from
executable memory, decodes one instruction and executes it. A step is stuck when the bytes are
not executable or not an instruction of the subset, when an access leaves the accessible memory,
and when an instruction reads an undefined register. `zero` reads as 0 and ignores writes. A system
call is `Backend.SyscallAbi.perform` with the number in `a7`, the arguments in `a0` to `a5` and the
result in `a0`.

A `jal ra` to an address that the environment marks as the entry of a C function is one step, which
makes one extern call against the oracle. It rests on the trusted assumption that the C function
keeps the RISC-V psABI, touches only the memory its contract names besides its own stack below
`sp`, and returns. The argument words are in `a0` to `a7` and then on the stack from `sp` up, and
the result words in `a0` and `a1`. The call clobbers `ra`, `t0` to `t6` and `a0` to `a7`, and keeps
`sp`, `s0` to `s11`, `gp` and `tp`. What a call reads, writes and records is `cCallMeaning`, which
follows from the function's Core signature by `CEntry.ofSig`. A function with a hidden result is no
entry, because the psABI passes the result's address in `a0` and does not return it.
-/

namespace Millipede.RV32

/-- The value of a register operation. A division by zero gives all ones and a remainder by zero
gives the dividend, and a shift takes its count modulo 32, as the processor does. A signed
division of the smallest word by -1 gives the smallest word and its remainder 0, which `sdiv` and
`srem` give. -/
@[expose] public def RegOp.eval (op : RegOp) (lhs rhs : BitVec 32) : BitVec 32 :=
  match op with
  | .add => lhs + rhs
  | .sub => lhs - rhs
  | .and => lhs &&& rhs
  | .or => lhs ||| rhs
  | .xor => lhs ^^^ rhs
  | .sll => lhs <<< (rhs.toNat % 32)
  | .srl => lhs >>> (rhs.toNat % 32)
  | .sltu => if lhs.toNat < rhs.toNat then 1 else 0
  | .mul => lhs * rhs
  | .mulhu => BitVec.ofNat 32 (lhs.toNat * rhs.toNat / 2 ^ 32)
  | .divu => if rhs = 0 then BitVec.allOnes 32 else lhs / rhs
  | .remu => if rhs = 0 then lhs else lhs % rhs
  | .sra => lhs.sshiftRight (rhs.toNat % 32)
  | .slt => if lhs.slt rhs then 1 else 0
  | .div => if rhs = 0 then BitVec.allOnes 32 else lhs.sdiv rhs
  | .rem => if rhs = 0 then lhs else lhs.srem rhs

/-- The value of an immediate operation on a register and the sign-extended immediate. -/
@[expose] public def ImmOp.eval (op : ImmOp) (src : BitVec 32) (imm : Int) : BitVec 32 :=
  let value : BitVec 32 := BitVec.ofInt 32 imm
  match op with
  | .addi => src + value
  | .xori => src ^^^ value
  | .sltiu => if src.toNat < value.toNat then 1 else 0

/-- Whether a branch condition holds of two registers' values. -/
@[expose] public def Cond.eval (cond : Cond) (lhs rhs : BitVec 32) : Bool :=
  match cond with
  | .eq => lhs == rhs
  | .ne => lhs != rhs
  | .ltu => decide (lhs.toNat < rhs.toNat)
  | .geu => decide (rhs.toNat ≤ lhs.toNat)

/-- The registers that carry the arguments of a Linux system call, in order. -/
@[expose] public def syscallArgRegs : List Reg :=
  [.a0, .a1, .a2, .a3, .a4, .a5]

/-- How RISC-V Linux takes a system call: the generic number in `a7`, arguments from `a0`. -/
@[expose] public def syscallAbi : Backend.SyscallAbi Reg :=
  { numberReg := .a7, argRegs := syscallArgRegs, canonical := Backend.genericCanonical }

/-- The registers that carry the first argument words of a call of C, in order. -/
@[expose] public def cArgRegs : List Reg :=
  [.a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7]

/-- The registers that a call of C may change, besides those that hold its results: the
caller-saved registers of the psABI, and the link register. -/
@[expose] public def callerSavedRegs : List Reg :=
  [.ra, .t0, .t1, .t2, .a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7, .t3, .t4, .t5, .t6]

/-- The state of the machine: registers, program counter, memory, the world of events so far, and
the exit status once the process has ended. This is data. -/
public structure MachState where
  /-- each register's value, or `none` when it is undefined; `zero` is read through `get` -/
  regs : Reg → Option (BitVec 32)
  /-- the address of the next instruction -/
  pc : BitVec 32
  /-- the memory -/
  mem : Memory
  /-- the events of the run so far -/
  world : World
  /-- the exit status, once an `exit` system call has ended the process -/
  exitStatus : Option Nat := none

/-- What the machine runs against, as on every fixed-width target. -/
public abbrev MachEnv :=
  Backend.MachEnv

namespace MachState

/-- The value of a register: 0 for `zero`, and otherwise what the state holds. -/
@[expose] public def get (state : MachState) (reg : Reg) : Option (BitVec 32) :=
  if reg = .zero then some 0 else state.regs reg

/-- The state with register `reg` set to `value`, which a write to `zero` leaves alone. -/
@[expose] public def setReg (state : MachState) (reg : Reg) (value : BitVec 32) : MachState :=
  if reg = .zero then state
  else { state with regs := fun other => if other = reg then some value else state.regs other }

/-- The state with every register of `regs` undefined. -/
@[expose] public def forgetRegs (state : MachState) (regs : List Reg) : MachState :=
  { state with regs := fun other => if regs.contains other then none else state.regs other }

/-- The address `base + offset`, wrapping at 32 bits as the processor does. -/
@[expose] public def addr (state : MachState) (base : Reg) (offset : Int) : Option Nat := do
  return ((← state.get base) + BitVec.ofInt 32 offset).toNat

/-- The zero-extended value of `width` bytes at `base + offset`. -/
@[expose] public def load (state : MachState) (width : MemWidth) (base : Reg) (offset : Int) :
    Option (BitVec 32) := do
  loadWord 32 state.mem width.bytes (← state.addr base offset)

/-- The state after storing the low `width` bytes of `value` at `base + offset`. -/
@[expose] public def store (state : MachState) (width : MemWidth) (base : Reg) (offset : Int) (value : BitVec 32) :
    Option MachState := do
  let mem ← storeWord state.mem width.bytes (← state.addr base offset) value
  return { state with mem }

end MachState

/-- The state after a plain instruction other than a system call, never a jump, branch, call or
label. -/
@[expose] public def execBasic (state : MachState) (next : BitVec 32) : Instr → Option MachState
  | .reg op dst lhs rhs => do
    return { state.setReg dst (op.eval (← state.get lhs) (← state.get rhs)) with pc := next }
  | .imm op dst src imm => do
    return { state.setReg dst (op.eval (← state.get src) imm) with pc := next }
  | .slli dst src shamt => do
    return { state.setReg dst ((← state.get src) <<< shamt) with pc := next }
  | .lui dst imm => return { state.setReg dst (BitVec.ofInt 32 (imm * 4096)) with pc := next }
  | .load width dst base offset => do
    return { state.setReg dst (← state.load width base offset) with pc := next }
  | .store width src base offset => do
    return { (← state.store width base offset (← state.get src)) with pc := next }
  | .ret => do
    return { state with pc := (← state.get .ra) &&& ~~~1 }
  | .ecall | .label _ | .j _ | .branch _ _ _ _ | .call _ => none

/-- The state after a plain instruction, never a jump, branch, call or label. -/
@[expose] public def execPlain (env : MachEnv) (state : MachState) (next : BitVec 32) : Instr → Option MachState
  | .ecall => do
    let effect ←
      syscallAbi.perform env.syscalls env.oracle
          { regs := state.get, mem := state.mem, world := state.world }
    return { state.setReg .a0 effect.result with
        mem := effect.mem, world := effect.world, exitStatus := effect.exitStatus, pc := next }
  | instr => execBasic state next instr

/-- The state after a call of C returns to `next` with `outcome`: the result words are in `a0` and
`a1`, the other caller-saved registers and the link register are undefined, and the memory and the
events are the outcome's. -/
@[expose] public def MachState.returned (state : MachState) (outcome : CallOutcome 32) (next : BitVec 32) :
    MachState :=
  let cleared : MachState := state.forgetRegs callerSavedRegs
  let withResults : MachState :=
    match outcome.results with
    | [] => cleared
    | [low] => cleared.setReg .a0 low
    | low :: high :: _ => (cleared.setReg .a0 low).setReg .a1 high
  { withResults with
    mem := outcome.mem, world := outcome.world, pc := next }

/-- The state after a call of the C function `entry`: one extern call against the oracle, with the
argument words from the argument registers and then from the stack from `sp` up, then a return to
`next` as `returned` says. A function whose result goes through a hidden pointer takes that
pointer as its first word and does not give it back, so no result register holds a word after
it. The call is stuck unless `sp` is 16-byte aligned. -/
@[expose] public def callC (env : MachEnv) (state : MachState) (entry : CEntry) (next : BitVec 32) :
    Option MachState := do
  let sp ← state.get .sp
  if sp.toNat % 16 != 0 then
    none
  let regArgs ← (cArgRegs.take entry.arity).mapM state.get
  let stackArgs ←
    (List.range (entry.arity - cArgRegs.length)).mapM fun i =>
        state.load .w4 .sp (4 * (i : Nat) : Int)
  let outcome ← cCallMeaning env.oracle entry state.world (regArgs ++ stackArgs) state.mem
  return state.returned (if entry.hiddenResult then { outcome with results := [] } else outcome)
      next

/-- The state after the instruction at `state.pc`, given the next instruction's address. -/
@[expose] public def exec (env : MachEnv) (state : MachState) (next : BitVec 32) : MachInstr → Option MachState
  | .plain instr => execPlain env state next instr
  | .jalRel rd offset =>
    let target := state.pc + BitVec.ofInt 32 offset
    match (if rd = .ra then env.cEntryAt target.toNat (wordBits := 32) else none) with
    | some entry => callC env state entry next
    | none => return { state.setReg rd next with pc := target }
  | .branchRel cond lhs rhs offset => do
    let holds := cond.eval (← state.get lhs) (← state.get rhs)
    return { state with pc := if holds then state.pc + BitVec.ofInt 32 offset else next }

/-- The instruction at the program counter, when it is aligned, executable and decodes. -/
@[expose] public def fetch (env : MachEnv) (state : MachState) : Option MachInstr :=
  (env.fetchBytes state.mem state.pc).bind decode

/-- One step of the machine, or `none` when it is stuck or the process has ended. -/
@[expose] public def step (env : MachEnv) (state : MachState) : Option MachState := do
  if state.exitStatus.isSome then
    none
  let instr ← fetch env state
  exec env state (state.pc + BitVec.ofNat 32 instrLength) instr

end Millipede.RV32
