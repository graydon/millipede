module

public import Millipede.Target.RV.Decode
public import Millipede.Backend.LinuxSyscall
public import Millipede.Backend.Machine

/-!
# The shared RISC-V machine model

XLEN-parameterized semantics of the RV32IM / RV64IM subset: `RegOp.eval`, `ImmOp.eval`,
`Cond.eval`, `MachState`, `execBasic`, `execPlain`, `callC`, `exec`, `fetch`, and `step`,
together with `@[simp]` lemmas on `MachState`.
-/

namespace Millipede.RV

/-- The value of a register operation at width `xlen`. A division by zero gives all ones and a
remainder by zero gives the dividend, and a shift takes its count modulo `xlen`. -/
@[expose]
public def RegOp.eval (xlen : Nat) (op : RegOp) (lhs rhs : BitVec xlen) : BitVec xlen :=
  match op with
  | .add => lhs + rhs
  | .sub => lhs - rhs
  | .and => lhs &&& rhs
  | .or => lhs ||| rhs
  | .xor => lhs ^^^ rhs
  | .sll => lhs <<< (rhs.toNat % xlen)
  | .srl => lhs >>> (rhs.toNat % xlen)
  | .sltu => if lhs.toNat < rhs.toNat then 1 else 0
  | .mul => lhs * rhs
  | .mulhu => BitVec.ofNat xlen (lhs.toNat * rhs.toNat / 2 ^ xlen)
  | .divu => if rhs = 0 then BitVec.allOnes xlen else lhs / rhs
  | .remu => if rhs = 0 then lhs else lhs % rhs
  | .sra => lhs.sshiftRight (rhs.toNat % xlen)
  | .slt => if lhs.slt rhs then 1 else 0
  | .div => if rhs = 0 then BitVec.allOnes xlen else lhs.sdiv rhs
  | .rem => if rhs = 0 then lhs else lhs.srem rhs

/-- The value of an immediate operation on a register and the sign-extended immediate. -/
@[expose]
public def ImmOp.eval (xlen : Nat) (op : ImmOp) (src : BitVec xlen) (imm : Int) : BitVec xlen :=
  let value : BitVec xlen := BitVec.ofInt xlen imm
  match op with
  | .addi => src + value
  | .xori => src ^^^ value
  | .sltiu => if src.toNat < value.toNat then 1 else 0

/-- Whether a branch condition holds of two registers' values. -/
@[expose]
public def Cond.eval (xlen : Nat) (cond : Cond) (lhs rhs : BitVec xlen) : Bool :=
  match cond with
  | .eq => lhs == rhs
  | .ne => lhs != rhs
  | .ltu => decide (lhs.toNat < rhs.toNat)
  | .geu => decide (rhs.toNat ≤ lhs.toNat)

/-- The registers that carry the arguments of a Linux system call, in order. -/
@[expose]
public def syscallArgRegs : List Reg :=
  [.a0, .a1, .a2, .a3, .a4, .a5]

/-- The RISC-V Linux system call convention places the generic number in `a7` and arguments starting
at `a0`. -/
@[expose]
public def syscallAbi : Backend.SyscallAbi Reg :=
  { numberReg := .a7, argRegs := syscallArgRegs, canonical := Backend.genericCanonical }

/-- The registers that carry the first argument words of a call of C, in order. -/
@[expose]
public def cArgRegs : List Reg :=
  [.a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7]

/-- A C call may overwrite the psABI caller-saved registers and the link register in addition to
the result registers. -/
@[expose]
public def callerSavedRegs : List Reg :=
  [.ra, .t0, .t1, .t2, .a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7, .t3, .t4, .t5, .t6]

/-- A RISC-V machine state stores registers, the program counter, memory, world events so far, and
the exit status once the process has ended. This is data. -/
public structure MachState (xlen : Nat) where
  /-- each register's value, or `none` when it is undefined; `zero` is read through `get` -/
  regs : Reg → Option (BitVec xlen)
  /-- the address of the next instruction -/
  pc : BitVec xlen
  /-- the memory -/
  mem : Memory
  /-- the events of the run so far -/
  world : World
  /-- the exit status once the process has ended, or `none` while running -/
  exitStatus : Option Nat := none

namespace MachState

/-- `MachState.get` returns 0 for `zero` and otherwise the value held in `state.regs`. -/
@[expose]
public def get {xlen : Nat} (state : MachState xlen) (reg : Reg) : Option (BitVec xlen) :=
  if reg = .zero then some 0 else state.regs reg

/-- The state with register `reg` set to `value`, which a write to `zero` leaves alone. -/
@[expose]
public def setReg {xlen : Nat} (state : MachState xlen) (reg : Reg) (value : BitVec xlen) :
    MachState xlen :=
  if reg = .zero then state
  else { state with regs := fun other => if other = reg then some value else state.regs other }

/-- The state with the registers in `regs` undefined. -/
@[expose]
public def forgetRegs {xlen : Nat} (state : MachState xlen) (regs : List Reg) : MachState xlen :=
  { state with regs := fun other => if regs.contains other then none else state.regs other }

/-- The address `base + offset`, wrapping at `xlen` bits as the processor does. -/
@[expose]
public def addr {xlen : Nat} (state : MachState xlen) (base : Reg) (offset : Int) : Option Nat := do
  return ((← state.get base) + BitVec.ofInt xlen offset).toNat

/-- The zero-extended value of `width` bytes at `base + offset`. -/
@[expose]
public def load {xlen : Nat} {W : Type} (wBytes : W → Nat) (state : MachState xlen) (width : W)
    (base : Reg) (offset : Int) : Option (BitVec xlen) := do
  loadWord xlen state.mem (wBytes width) (← state.addr base offset)

/-- The state after storing the low `width` bytes of `value` at `base + offset`. -/
@[expose]
public def store {xlen : Nat} {W : Type} (wBytes : W → Nat) (state : MachState xlen) (width : W)
    (base : Reg) (offset : Int) (value : BitVec xlen) : Option (MachState xlen) := do
  let mem ← storeWord state.mem (wBytes width) (← state.addr base offset) value
  return { state with mem }

/-- `MachState.returned` installs the C call's result words in `a0` and `a1`, clears the other
caller-saved registers and `ra`, updates `mem` and `world` from `outcome`, and sets `pc` to `next`.
-/
@[expose]
public def returned {xlen : Nat} (state : MachState xlen) (outcome : CallOutcome xlen)
    (next : BitVec xlen) : MachState xlen :=
  let cleared : MachState xlen := state.forgetRegs callerSavedRegs
  let withResults : MachState xlen :=
    match outcome.results with
    | [] => cleared
    | [r0] => cleared.setReg .a0 r0
    | r0 :: r1 :: _ => (cleared.setReg .a0 r0).setReg .a1 r1
  { withResults with
    pc := next, mem := outcome.mem, world := outcome.world }

/-- Reading `zero` always yields 0. -/
@[simp]
public theorem get_zero {xlen : Nat} (state : MachState xlen) : state.get .zero = some 0 :=
  rfl

/-- `forgetRegs` clears every nonzero register listed in `regs` and leaves all others unchanged. -/
@[simp]
public theorem get_forgetRegs {xlen : Nat} (state : MachState xlen) (regs : List Reg) (reg : Reg) :
    (state.forgetRegs regs).get reg =
      if reg ≠ .zero ∧ regs.contains reg then none else state.get reg := by
  unfold forgetRegs get
  by_cases hz : reg = .zero <;> by_cases hc : regs.contains reg <;> simp [hz]

/-- `setReg` updates `reg` when `reg` is not `zero` and leaves every other register unchanged. -/
@[simp]
public theorem get_setReg {xlen : Nat} (state : MachState xlen) (reg other : Reg)
    (value : BitVec xlen) :
    (state.setReg reg value).get other =
      if other = reg ∧ reg ≠ .zero then some value else state.get other := by
  unfold setReg get
  by_cases h : reg = .zero <;> by_cases h' : other = reg <;> simp_all

/-- `setReg` leaves the program counter unchanged. -/
@[simp]
public theorem setReg_pc {xlen : Nat} (state : MachState xlen) (reg : Reg) (value : BitVec xlen) :
    (state.setReg reg value).pc = state.pc := by
  unfold setReg
  split <;> rfl

/-- `setReg` leaves memory unchanged. -/
@[simp]
public theorem setReg_mem {xlen : Nat} (state : MachState xlen) (reg : Reg) (value : BitVec xlen) :
    (state.setReg reg value).mem = state.mem := by
  unfold setReg
  split <;> rfl

/-- `setReg` leaves world events unchanged. -/
@[simp]
public theorem setReg_world {xlen : Nat} (state : MachState xlen) (reg : Reg)
    (value : BitVec xlen) : (state.setReg reg value).world = state.world := by
  unfold setReg
  split <;> rfl

/-- `setReg` leaves the exit status unchanged. -/
@[simp]
public theorem setReg_exitStatus {xlen : Nat} (state : MachState xlen) (reg : Reg)
    (value : BitVec xlen) : (state.setReg reg value).exitStatus = state.exitStatus := by
  unfold setReg
  split <;> rfl

/-- `setReg_regs` expands the register map produced by `setReg`. -/
public theorem setReg_regs {xlen : Nat} (state : MachState xlen) (reg : Reg) (value : BitVec xlen) :
    (state.setReg reg value).regs =
      if reg = .zero then state.regs
      else fun other => if other = reg then some value else state.regs other := by
  unfold setReg
  split <;> rfl

/-- Rebuilding a `MachState` with the `regs` of `state.setReg reg value` and the unchanged fields of
`state` equals `state.setReg reg value`. -/
@[simp]
public theorem setReg_withPc {xlen : Nat} (state : MachState xlen) (reg : Reg)
    (value : BitVec xlen) :
    ({ regs := (state.setReg reg value).regs, pc := state.pc, mem := state.mem,
       world := state.world, exitStatus := state.exitStatus } :
        MachState xlen) =
      state.setReg reg value := by
  unfold setReg
  split <;> rfl

/-- Updating `pc` commutes with `setReg`. -/
public theorem setReg_withPc' {xlen : Nat} (state : MachState xlen) (pc : BitVec xlen) (r : Reg)
    (v : BitVec xlen) : ({ state with pc }.setReg r v) = { state.setReg r v with pc } := by
  unfold setReg
  split <;> rfl

end MachState

/-- `MachEnv` bundles the executable memory, C entries, system calls, and oracle for the machine. -/
public abbrev MachEnv :=
  Backend.MachEnv

/-- The outcome of a call of a C function at `entry` in `world` with `args` and `mem`. -/
@[expose]
public def cCallMeaning {xlen : Nat} (oracle : Oracle) (entry : CEntry) (world : World)
    (args : List (BitVec xlen)) (mem : Memory) : Option (CallOutcome xlen) :=
  _root_.Millipede.cCallMeaning oracle entry world args mem

/-- The state after a plain instruction other than a system call, never a jump, branch, call or
label. -/
@[expose]
public def execBasic (xlen : Nat) {W : Type} (wBytes : W → Nat) (state : MachState xlen)
    (next : BitVec xlen) : Instr W → Option (MachState xlen)
  | .reg op dst lhs rhs => do
    return { state.setReg dst (RegOp.eval xlen op (← state.get lhs) (← state.get rhs)) with
        pc := next }
  | .imm op dst src imm => do
    return { state.setReg dst (ImmOp.eval xlen op (← state.get src) imm) with pc := next }
  | .slli dst src shamt => do
    return { state.setReg dst ((← state.get src) <<< shamt) with pc := next }
  | .lui dst imm => return { state.setReg dst (BitVec.ofInt xlen (imm * 4096)) with pc := next }
  | .load width dst base offset => do
    return { state.setReg dst (← state.load wBytes width base offset) with pc := next }
  | .store width src base offset => do
    return { (← state.store wBytes width base offset (← state.get src)) with pc := next }
  | .ret => do
    return { state with pc := (← state.get .ra) &&& ~~~1 }
  | .ecall | .label _ | .j _ | .branch _ _ _ _ | .call _ => none

/-- The state after a plain instruction, never a jump, branch, call or label. -/
@[expose]
public def execPlain (xlen : Nat) {W : Type} (wBytes : W → Nat) (env : MachEnv)
    (state : MachState xlen) (next : BitVec xlen) : Instr W → Option (MachState xlen)
  | .ecall => do
    let effect ←
      syscallAbi.perform env.syscalls env.oracle
          { regs := state.get, mem := state.mem, world := state.world }
    return { state.setReg .a0 effect.result with
        pc := next, mem := effect.mem, world := effect.world, exitStatus := effect.exitStatus }
  | instr => execBasic xlen wBytes state next instr

/-- `callC` checks `sp` alignment, reads register and stack arguments, runs `cCallMeaning`, and
returns to `next`. -/
@[expose]
public def callC (xlen : Nat) {W : Type} (wBytes : W → Nat) (wordWidth : W) (wordBytes : Nat)
    (env : MachEnv) (state : MachState xlen) (entry : CEntry) (next : BitVec xlen) :
    Option (MachState xlen) := do
  let sp ← state.get .sp
  if sp.toNat % 16 != 0 then
    none
  let regArgs ← (cArgRegs.take entry.arity).mapM state.get
  let stackArgs ←
    (List.range (entry.arity - cArgRegs.length)).mapM fun i =>
        state.load wBytes wordWidth .sp (wordBytes * (i : Nat) : Int)
  let outcome ←
    _root_.Millipede.cCallMeaning env.oracle entry state.world (regArgs ++ stackArgs) state.mem
  return state.returned (if entry.hiddenResult then { outcome with results := [] } else outcome)
      next

/-- The state after the instruction at `state.pc`, given the next instruction's address. -/
@[expose]
public def exec (xlen : Nat) {W : Type} (wBytes : W → Nat) (wordWidth : W) (wordBytes : Nat)
    (env : MachEnv) (state : MachState xlen) (next : BitVec xlen) :
    MachInstr W → Option (MachState xlen)
  | .plain instr => execPlain xlen wBytes env state next instr
  | .jalRel rd offset =>
    let target := state.pc + BitVec.ofInt xlen offset
    match (if rd = .ra then env.cEntryAt target.toNat (wordBits := xlen) else none) with
    | some entry => callC xlen wBytes wordWidth wordBytes env state entry next
    | none => return { state.setReg rd next with pc := target }
  | .branchRel cond lhs rhs offset => do
    let holds := Cond.eval xlen cond (← state.get lhs) (← state.get rhs)
    return { state with pc := if holds then state.pc + BitVec.ofInt xlen offset else next }

/-- The instruction at the program counter, when it is aligned, executable and decodes. -/
@[expose]
public def fetch {xlen : Nat} {W : Type} (decodeBytes : List UInt8 → Option (MachInstr W))
    (env : MachEnv) (state : MachState xlen) : Option (MachInstr W) :=
  (env.fetchBytes state.mem state.pc).bind decodeBytes

/-- `step` fetches the instruction at `state.pc` and executes it when the process is running. -/
@[expose]
public def step (xlen : Nat) {W : Type} (wBytes : W → Nat) (wordWidth : W) (wordBytes : Nat)
    (decodeBytes : List UInt8 → Option (MachInstr W)) (env : MachEnv) (state : MachState xlen) :
    Option (MachState xlen) := do
  if state.exitStatus.isSome then
    none
  let instr ← fetch decodeBytes env state
  exec xlen wBytes wordWidth wordBytes env state (state.pc + BitVec.ofNat xlen instrLength) instr

end Millipede.RV
