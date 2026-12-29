module

public import Millipede.Target.A64.Decode
public import Millipede.Backend.LinuxSyscall
public import Millipede.Backend.Machine

/-!
# The AArch64 machine

The model of the AArch64 machine. One step fetches the four bytes at the program counter from
executable memory, decodes one instruction and executes it. A step is stuck when the bytes are
not executable or not an instruction of the subset, when an access leaves the accessible memory
or goes through an `sp` that is not a multiple of 16, and when an instruction reads an undefined
register or flag. A system call is `Backend.SyscallAbi.perform` with the number in `x8`, the
arguments in `x0` to `x5` and the result in `x0`.

A `bl` to an address that the environment marks as the entry of a C function is one step, which
makes one extern call against the oracle. It rests on the trusted assumption that the C function
keeps AAPCS64, touches only the memory its contract names besides its own stack below `sp`, and
returns. The argument words are in `x0` to `x7` and then on the stack from `sp` up, and the result
words in `x0` and `x1`. The call clobbers `x0` to `x18`, the link register and the flags, and keeps
`x19` to `x29` and `sp`. What a call reads, writes and records is `cCallMeaning`, which follows from
the function's Core signature by `CEntry.ofSig`. A function with a hidden result is no entry,
because AAPCS64 passes the result's address in `x8` and does not return it.
-/

namespace Millipede.A64

/-- The registers that carry the arguments of a Linux system call, in order. -/
@[expose]
public def syscallArgRegs : List Reg :=
  [.x0, .x1, .x2, .x3, .x4, .x5]

/-- How AArch64 Linux takes a system call: the generic number in `x8`, arguments from `x0`. -/
@[expose]
public def syscallAbi : Backend.SyscallAbi Reg :=
  { numberReg := .x8, argRegs := syscallArgRegs, canonical := Backend.genericCanonical }

/-- The registers that carry the first argument words of a call of C, in order. -/
@[expose]
public def cArgRegs : List Reg :=
  [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7]

/-- The registers that carry the first argument words of a call of C whose result goes through a
hidden pointer: AAPCS64 passes the pointer in `x8` and the other words as for any call. -/
@[expose]
public def cHiddenArgRegs : List Reg :=
  .x8 :: cArgRegs

/-- The registers that a call of C may change, besides those that hold its results: the
caller-saved registers of AAPCS64, `x18` the platform register among them, and the link register. -/
@[expose]
public def callerSavedRegs : List Reg :=
  [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
    .x18, .x30]

/-- The four condition flags. A flag is `none` when its value is undefined. This is data. -/
public structure Flags where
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
public def Flags.undefined : Flags :=
  { n := none, z := none, c := none, v := none }

/-- The flags of the compare `lhs - rhs`. -/
@[expose]
public def Flags.ofCompare (lhs rhs : BitVec 64) : Flags :=
  let difference := lhs - rhs
  { n := some difference.msb, z := some (difference == 0), c := some (rhs.toNat ≤ lhs.toNat),
    v := some (lhs.msb != rhs.msb && difference.msb != lhs.msb) }

/-- Whether a condition holds, or `none` when a flag it reads is undefined. -/
@[expose]
public def Cond.eval (cond : Cond) (flags : Flags) : Option Bool := do
  match cond with
  | .eq =>
    flags.z
  | .ne =>
    return !(← flags.z)
  | .hs =>
    flags.c
  | .lo =>
    return !(← flags.c)
  | .hi =>
    return (← flags.c) && !(← flags.z)
  | .ls =>
    return !(← flags.c) || (← flags.z)
  | .ge =>
    return (← flags.n) == (← flags.v)
  | .lt =>
    return (← flags.n) != (← flags.v)
  | .gt =>
    return !(← flags.z) && (← flags.n) == (← flags.v)
  | .le =>
    return (← flags.z) || (← flags.n) != (← flags.v)

/-- The value of a register operation. A division by zero gives zero, a signed division of the
smallest integer by -1 gives the smallest integer, and a shift takes its count modulo 64, as the
processor does. -/
@[expose]
public def RegOp.eval (op : RegOp) (lhs rhs : BitVec 64) : BitVec 64 :=
  match op with
  | .add => lhs + rhs
  | .sub => lhs - rhs
  | .and => lhs &&& rhs
  | .orr => lhs ||| rhs
  | .eor => lhs ^^^ rhs
  | .mul => lhs * rhs
  | .umulh => BitVec.ofNat 64 (lhs.toNat * rhs.toNat / 2 ^ 64)
  | .udiv => if rhs = 0 then 0 else lhs / rhs
  | .sdiv => if rhs = 0 then 0 else lhs.sdiv rhs
  | .lslv => lhs <<< (rhs.toNat % 64)
  | .lsrv => lhs >>> (rhs.toNat % 64)
  | .asrv => lhs.sshiftRight (rhs.toNat % 64)

/-- The state of the machine: registers, program counter, flags, memory, the world of events so
far, and the exit status once the process has ended. This is data. -/
public structure MachState where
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
public abbrev MachEnv :=
  Backend.MachEnv

namespace MachState

/-- The state with register `reg` set to `value`. -/
@[expose]
public def setReg (state : MachState) (reg : Reg) (value : BitVec 64) : MachState :=
  { state with regs := fun other => if other = reg then some value else state.regs other }

/-- The state with every register of `regs` undefined. -/
@[expose]
public def forgetRegs (state : MachState) (regs : List Reg) : MachState :=
  { state with regs := fun other => if regs.contains other then none else state.regs other }

/-- The address `[base + offset]`, wrapping at 64 bits as the processor does. An access through
`sp` needs it to be a multiple of 16. -/
@[expose]
public def addr (state : MachState) (base : Reg) (offset : Nat) : Option Nat := do
  let baseValue ← state.regs base
  if base = .sp && baseValue.toNat % 16 != 0 then
    none
  return (baseValue + BitVec.ofNat 64 offset).toNat

/-- The zero-extended value of `width` bytes at `[base + offset]`. -/
@[expose]
public def load (state : MachState) (width : Flat.Width) (base : Reg) (offset : Nat) :
    Option (BitVec 64) := do
  loadWord 64 state.mem width.bytes (← state.addr base offset)

/-- The state after storing the low `width` bytes of `value` at `[base + offset]`. -/
@[expose]
public def store (state : MachState) (width : Flat.Width) (base : Reg) (offset : Nat)
    (value : BitVec 64) : Option MachState := do
  let mem ← storeWord state.mem width.bytes (← state.addr base offset) value
  return { state with mem }

/-- The offset `index * width` of a register-offset access whose index is `scaled`, or `index`
alone. -/
@[expose]
public def idxOffset (state : MachState) (width : Flat.Width) (index : Reg) (scaled : Bool) :
    Option Nat := do
  return ((← state.regs index) * BitVec.ofNat 64 (if scaled then width.bytes else 1)).toNat

end MachState

/-- The mask of the 16 bits of a `movk` at shift `shift`. -/
@[expose]
public def wideMask (shift : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (0xFFFF * 2 ^ (16 * shift))

/-- The state after a plain instruction other than a system call, never a label, branch or call,
given the next address. -/
@[expose]
public def execBasic (state : MachState) (next : BitVec 64) : Instr → Option MachState
  | .reg op dst lhs rhs => do
    return { state.setReg dst (op.eval (← state.regs lhs) (← state.regs rhs)) with pc := next }
  | .mvn dst src => do
    return { state.setReg dst (~~~(← state.regs src)) with pc := next }
  | .msub dst lhs rhs acc => do
    let product := (← state.regs lhs) * (← state.regs rhs)
    return { state.setReg dst ((← state.regs acc) - product) with pc := next }
  | .addImm dst src imm => do
    return { state.setReg dst ((← state.regs src) + BitVec.ofNat 64 imm) with pc := next }
  | .subImm dst src imm => do
    return { state.setReg dst ((← state.regs src) - BitVec.ofNat 64 imm) with pc := next }
  | .cmp lhs rhs => do
    return { state with
        flags := Flags.ofCompare (← state.regs lhs) (← state.regs rhs), pc := next }
  | .cmpImm lhs imm => do
    return { state with
        flags := Flags.ofCompare (← state.regs lhs) (BitVec.ofNat 64 imm), pc := next }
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
  | .ldrIdx width dst base index scaled => do
    let value ← state.load width base (← state.idxOffset width index scaled)
    return { state.setReg dst value with pc := next }
  | .strIdx width src base index scaled => do
    let mem ← state.store width base (← state.idxOffset width index scaled) (← state.regs src)
    return { mem with pc := next }
  | .ret => do
    return { state with pc := ← state.regs .x30 }
  | .svc | .label _ | .b _ | .bcond _ _ | .bl _ => none

/-- The state after a plain instruction, never a label, branch or call, given the next address. -/
@[expose]
public def execPlain (env : MachEnv) (state : MachState) (next : BitVec 64) :
    Instr → Option MachState
  | .svc => do
    let effect ←
      syscallAbi.perform env.syscalls env.oracle
          { regs := state.regs, mem := state.mem, world := state.world }
    return { state.setReg .x0 effect.result with
        mem := effect.mem, world := effect.world, exitStatus := effect.exitStatus, pc := next }
  | instr => execBasic state next instr

/-- The state after a call of C returns to `next` with `outcome`: the result words are in `x0` and
`x1`, the other caller-saved registers, the link register and the flags are undefined, and the
memory and the events are the outcome's. -/
@[expose]
public def MachState.returned (state : MachState) (outcome : CallOutcome 64) (next : BitVec 64) :
    MachState :=
  let cleared : MachState := { state.forgetRegs callerSavedRegs with flags := Flags.undefined }
  let withResults : MachState :=
    match outcome.results with
    | [] => cleared
    | [low] => cleared.setReg .x0 low
    | low :: high :: _ => (cleared.setReg .x0 low).setReg .x1 high
  { withResults with
    mem := outcome.mem, world := outcome.world, pc := next }

/-- The state after a call of the C function `entry`: one extern call against the oracle, with the
argument words from the argument registers and then from the stack from `sp` up, then a return to
`next` as `returned` says. A function whose result goes through a hidden pointer takes that
pointer from `x8` and does not give it back, so no result register holds a word after it. The
call is stuck unless `sp` is 16-byte aligned. -/
@[expose]
public def callC (env : MachEnv) (state : MachState) (entry : CEntry) (next : BitVec 64) :
    Option MachState := do
  let sp ← state.regs .sp
  if sp.toNat % 16 != 0 then
    none
  let argRegs := if entry.hiddenResult then cHiddenArgRegs else cArgRegs
  let regArgs ← (argRegs.take entry.arity).mapM state.regs
  let stackArgs ←
    (List.range (entry.arity - argRegs.length)).mapM fun i => state.load .w8 .sp (8 * i)
  let outcome ← cCallMeaning env.oracle entry state.world (regArgs ++ stackArgs) state.mem
  return state.returned (if entry.hiddenResult then { outcome with results := [] } else outcome)
      next

/-- The state after the instruction at `state.pc`, given the next instruction's address. -/
@[expose]
public def exec (env : MachEnv) (state : MachState) (next : BitVec 64) :
    MachInstr → Option MachState
  | .plain instr => execPlain env state next instr
  | .bRel offset => return { state with pc := state.pc + BitVec.ofInt 64 offset }
  | .bcondRel cond offset => do
    let holds ← cond.eval state.flags
    return { state with pc := if holds then state.pc + BitVec.ofInt 64 offset else next }
  | .blRel offset =>
    let target := state.pc + BitVec.ofInt 64 offset
    match env.cEntryAt target.toNat with
    | some entry => callC env state entry next
    | none => return { state.setReg .x30 next with pc := target }

/-- The instruction at the program counter, when it is aligned, executable and decodes. -/
@[expose]
public def fetch (env : MachEnv) (state : MachState) : Option MachInstr :=
  (env.fetchBytes state.mem state.pc).bind decode

/-- One step of the machine, or `none` when it is stuck or the process has ended. -/
@[expose]
public def step (env : MachEnv) (state : MachState) : Option MachState := do
  if state.exitStatus.isSome then
    none
  let instr ← fetch env state
  exec env state (state.pc + BitVec.ofNat 64 instrLength) instr

end Millipede.A64
