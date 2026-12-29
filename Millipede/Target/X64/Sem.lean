module

public import Millipede.Target.X64.Decode
public import Millipede.Target.X64.Syscall
public import Millipede.Compile.CCall

/-!
# The x86-64 machine

The model of the x86-64 machine that runs compiled code. One step fetches the bytes at `rip`
from executable memory, decodes one instruction of the subset and executes it. A step is stuck,
`none`, when the bytes are not executable or not an instruction of the subset, when an access
leaves the accessible memory, when an instruction reads an undefined register or flag, and on a
division by zero or a signed division whose quotient does not fit. A register or flag is undefined
when the processor leaves it unspecified, such as the flags after `div`, or when the model does not
track it, such as `r11` after `syscall`, so code that never gets stuck never depends on such a
value.

A call to an address that the loader marks as the entry of a C function is one step, which makes
one extern call against the oracle. It rests on the trusted assumption that the C function keeps
the System V convention, touches only the memory its contract names besides its own stack below
`rsp`, and returns its result as the convention says. What a call reads, writes and records
follows from the function's Core signature by `CEntry.ofSig`.
-/

namespace Millipede.X64

/-- The four flags the subset uses, each `none` when undefined. This is data. -/
public structure Flags where
  /-- the zero flag -/
  zf : Option Bool
  /-- the carry flag -/
  cf : Option Bool
  /-- the sign flag -/
  sf : Option Bool
  /-- the overflow flag -/
  of : Option Bool
  deriving DecidableEq, Repr, Inhabited

/-- Flags that are all undefined. -/
public def Flags.undefined : Flags :=
  { zf := none, cf := none, sf := none, of := none }

/-- The state of the machine: registers, instruction pointer, flags, memory, the world of events
so far, and the exit status once the process has ended. This is data. -/
public structure MachState where
  /-- each register's value, or `none` when it is undefined -/
  regs : Reg → Option (BitVec 64)
  /-- the address of the next instruction -/
  rip : BitVec 64
  /-- the flags -/
  flags : Flags
  /-- the memory -/
  mem : Memory
  /-- the events of the run so far -/
  world : World
  /-- the exit status, once an `exit` system call has ended the process -/
  exitStatus : Option Nat := none
  /-- the addresses whose bytes are undefined, because an undefined register was pushed there -/
  undef : Nat → Bool := fun _ => false

/-- What the machine runs against: the executable regions, the entries of C functions, the
system-call model and the oracle. This is data, fixed for a whole run. -/
public structure MachEnv where
  /-- the regions from which instructions may be fetched -/
  code : List Region
  /-- the entries of the C functions the program calls -/
  cEntries : List CEntry
  /-- which buffers each system call reads and writes -/
  syscalls : SyscallSpec
  /-- the oracle that answers extern calls -/
  oracle : Oracle

/-- The registers that a call of C may change, besides `rax`, which holds its result. -/
@[expose]
public def callerSavedRegs : List Reg :=
  [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

namespace MachState

/-- The state with register `reg` set to `value`. -/
@[expose]
public def setReg (state : MachState) (reg : Reg) (value : BitVec 64) : MachState :=
  { state with regs := fun other => if other = reg then some value else state.regs other }

/-- The state with register `reg` set to `value`, which may be undefined. -/
@[expose]
public def setRegOpt (state : MachState) (reg : Reg) (value : Option (BitVec 64)) : MachState :=
  { state with regs := fun other => if other = reg then value else state.regs other }

/-- Whether any of the `count` bytes from `addr` is undefined. -/
@[expose]
public def anyUndef (state : MachState) (addr count : Nat) : Bool :=
  (List.range count).any fun i => state.undef (addr + i)

/-- The state with `[addr, addr + count)` defined, or undefined when `undefined` holds. -/
@[expose]
public def markBytes (state : MachState) (addr count : Nat) (undefined : Bool) : MachState :=
  { state with undef := fun a => if addr ≤ a ∧ a < addr + count then undefined else state.undef a }

/-- The state with every register of `regs` undefined. -/
@[expose]
public def forgetRegs (state : MachState) (regs : List Reg) : MachState :=
  { state with regs := fun other => if regs.contains other then none else state.regs other }

/-- The address `[base + index * 2^scale + disp]` names, wrapping at 64 bits as the processor
does. -/
@[expose]
public def addr (state : MachState) (mem : Mem) : Option Nat := do
  let base ← state.regs mem.base
  match mem.index with
  | none =>
    return (base + BitVec.ofInt 64 mem.disp).toNat
  | some (i, s) =>
    let idx ← state.regs i
    return (base + idx * BitVec.ofNat 64 (2 ^ s) + BitVec.ofInt 64 mem.disp).toNat

/-- An indexed memory addressing mode `[base + index * 2^scale + disp]`. This is data. -/
public structure IndexAccess where
  /-- base register -/
  base : Reg
  /-- index register -/
  index : Reg
  /-- log2 scaling factor applied to `index` -/
  scale : Nat
  /-- signed byte displacement -/
  disp : Int

/-- `IdxSpec.toMem` builds a `Mem` operand from an indexed addressing specification. -/
@[expose]
public def IndexAccess.toMem (access : IndexAccess) : Mem :=
  { base := access.base, disp := access.disp, index := some (access.index, access.scale) }

/-- The address of an indexed operand evaluates to `base + index * 2^scale + disp` when both
registers hold defined words. -/
public theorem addr_index {state : MachState} (access : IndexAccess) {baseVal indexVal : BitVec 64}
    (hbase : state.regs access.base = some baseVal)
    (hindex : state.regs access.index = some indexVal) :
    state.addr access.toMem =
      some
        (baseVal + indexVal * BitVec.ofNat 64 (2 ^ access.scale) +
            BitVec.ofInt 64 access.disp).toNat := by
  simp [addr, IndexAccess.toMem, hbase, hindex]

/-- The zero-extended value of `count` bytes at `addr`: `none` when they are not readable,
`some none` when one of them is undefined. -/
@[expose]
public def loadAt (state : MachState) (count addr : Nat) : Option (Option (BitVec 64)) := do
  let value ← loadWord 64 state.mem count addr
  return if state.anyUndef addr count then none else some value

/-- The zero-extended value of `count` bytes at `[base + disp]`, or `none` when they are not
readable or one of them is undefined. -/
@[expose]
public def load (state : MachState) (count : Nat) (mem : Mem) : Option (BitVec 64) := do
  (← state.loadAt count (← state.addr mem))

/-- The state after storing the low `count` bytes of `value` at `addr`, which may be undefined;
storing an undefined value leaves the bytes as they are and marks them undefined. -/
@[expose]
public def storeAt (state : MachState) (count addr : Nat) (value : Option (BitVec 64)) :
    Option MachState :=
  match value with
  | some word => do
    let mem' ← storeWord state.mem count addr word
    return { state.markBytes addr count false with mem := mem' }
  | none => if state.mem.writable addr count then some (state.markBytes addr count true) else none

/-- The state after storing the low `count` bytes of `value` at `[base + disp]`. -/
@[expose]
public def store (state : MachState) (count : Nat) (mem : Mem) (value : BitVec 64) :
    Option MachState := do
  state.storeAt count (← state.addr mem) (some value)

/-- The state after pushing a word, which may be undefined. -/
@[expose]
public def pushOpt (state : MachState) (value : Option (BitVec 64)) : Option MachState := do
  let rsp ← state.regs .rsp
  let stored ← (state.setReg .rsp (rsp - 8)).storeAt 8 (rsp - 8).toNat value
  return stored

/-- The state after pushing a word. -/
@[expose]
public def push (state : MachState) (value : BitVec 64) : Option MachState :=
  state.pushOpt (some value)

/-- The word on top of the stack, maybe undefined, and the state after popping it. This is data. -/
public structure Popped where
  /-- the word popped, or `none` when it is undefined -/
  value : Option (BitVec 64)
  /-- the state after the pop, with `rsp` advanced -/
  state : MachState

/-- Pop a word. -/
@[expose]
public def pop (state : MachState) : Option Popped := do
  let rsp ← state.regs .rsp
  let value ← state.loadAt 8 rsp.toNat
  return { value, state := state.setReg .rsp (rsp + 8) }

end MachState

/-- Flags set from a result whose carry and overflow are given. -/
@[expose]
public def resultFlags (result : BitVec 64) (cf overflow : Bool) : Flags :=
  { zf := some (result == 0), cf := some cf, sf := some result.msb, of := some overflow }

/-- A two-operand operation's result, `none` for `cmp`, and the flags it sets. This is data. -/
public structure AluResult where
  /-- the value written to the destination, if any -/
  value : Option (BitVec 64)
  /-- the flags after the operation -/
  flags : Flags

/-- The effect of `op dst, src` on 64-bit operands. -/
@[expose]
public def AluOp.eval (op : AluOp) (dst src : BitVec 64) : AluResult :=
  let difference := dst - src
  let subFlags : Flags :=
    resultFlags difference (dst.toNat < src.toNat) (dst.msb != src.msb && difference.msb != dst.msb)
  match op with
  | .add =>
    let sum := dst + src
    { value := some sum,
      flags :=
        resultFlags sum (2 ^ 64 ≤ dst.toNat + src.toNat)
          (dst.msb == src.msb && sum.msb != dst.msb) }
  | .sub => { value := some difference, flags := subFlags }
  | .cmp => { value := none, flags := subFlags }
  | .and => { value := some (dst &&& src), flags := resultFlags (dst &&& src) false false }
  | .or => { value := some (dst ||| src), flags := resultFlags (dst ||| src) false false }
  | .xor => { value := some (dst ^^^ src), flags := resultFlags (dst ^^^ src) false false }

/-- The result of a shift and the flags it leaves. This is data. -/
public structure Shifted where
  /-- the shifted value -/
  value : BitVec 64
  /-- the flags after the shift -/
  flags : Flags

/-- The effect of shifting `value` by `count`, already masked to six bits. A shift by zero
leaves the flags alone, and the overflow flag is defined only for a shift by one. -/
@[expose]
public def ShiftOp.eval (op : ShiftOp) (value : BitVec 64) (count : Nat) (flags : Flags) :
    Shifted :=
  if count = 0 then { value, flags }
  else
    match op with
    | .shl =>
      let result := value <<< count
      let carry := value.getLsbD (64 - count)
      { value := result,
        flags :=
          { zf := some (result == 0), cf := some carry, sf := some result.msb,
            of := if count = 1 then some (result.msb != carry) else none } }
    | .shr =>
      let result := value >>> count
      { value := result,
        flags :=
          { zf := some (result == 0), cf := some (value.getLsbD (count - 1)), sf := some result.msb,
            of := if count = 1 then some value.msb else none } }
    | .sar =>
      let result := value.sshiftRight count
      { value := result,
        flags :=
          { zf := some (result == 0), cf := some (value.getLsbD (count - 1)), sf := some result.msb,
            of := if count = 1 then some false else none } }

/-- Whether a condition holds, or `none` when a flag it reads is undefined. -/
@[expose]
public def Cond.eval (cond : Cond) (flags : Flags) : Option Bool := do
  match cond with
  | .e =>
    flags.zf
  | .ne =>
    return !(← flags.zf)
  | .b =>
    flags.cf
  | .ae =>
    return !(← flags.cf)
  | .be =>
    return (← flags.cf) || (← flags.zf)
  | .a =>
    return !(← flags.cf) && !(← flags.zf)
  | .l =>
    return (← flags.sf) != (← flags.of)
  | .le =>
    return (← flags.zf) || ((← flags.sf) != (← flags.of))

/-- The quotient and remainder of a division. This is data. -/
public structure Divided where
  /-- the quotient -/
  quotient : BitVec 64
  /-- the remainder -/
  remainder : BitVec 64

/-- What `cqo; idiv src` computes: `rax` sign-extended into `rdx` and divided by `src`, truncating,
or `none` for a zero divisor or a quotient that does not fit, the smallest integer by -1, on which
the processor faults. -/
@[expose]
public def MachState.idiv (state : MachState) (src : Reg) : Option Divided := do
  let dividend ← state.regs .rax
  let divisor ←
    if src = .rdx then
      some (if dividend.msb then BitVec.allOnes 64 else 0)
    else
      state.regs src
  if divisor = 0 ∨ (dividend = BitVec.intMin 64 ∧ divisor = BitVec.allOnes 64) then
    none
  else
    return { quotient := dividend.sdiv divisor, remainder := dividend.srem divisor }

/-- The state after a plain instruction, never a label, jump or call, given the next address. -/
@[expose]
public def execPlain (state : MachState) (next : BitVec 64) : Instr → Option MachState
  | .movRR dst src => do
    return { (state.setReg dst (← state.regs src)) with rip := next }
  | .movRR32 dst src => do
    return { (state.setReg dst (((← state.regs src).setWidth 32).setWidth 64)) with rip := next }
  | .movRI dst imm => return { (state.setReg dst (BitVec.ofNat 64 imm)) with rip := next }
  | .load64 dst src => do
    return { (state.setReg dst (← state.load 8 src)) with rip := next }
  | .load32 dst src => do
    return { (state.setReg dst (← state.load 4 src)) with rip := next }
  | .load16 dst src => do
    return { (state.setReg dst (← state.load 2 src)) with rip := next }
  | .load8 dst src => do
    return { (state.setReg dst (← state.load 1 src)) with rip := next }
  | .store64 dst src => do
    return { (← state.store 8 dst (← state.regs src)) with rip := next }
  | .store32 dst src => do
    return { (← state.store 4 dst (← state.regs src)) with rip := next }
  | .store16 dst src => do
    return { (← state.store 2 dst (← state.regs src)) with rip := next }
  | .store8 dst src => do
    return { (← state.store 1 dst (← state.regs src)) with rip := next }
  | .lea dst src => do
    return { (state.setReg dst (BitVec.ofNat 64 (← state.addr src))) with rip := next }
  | .aluRR op dst src => do
    let result := op.eval (← state.regs dst) (← state.regs src)
    let written :=
      match result.value with
      | some value => state.setReg dst value
      | none => state
    return { written with
        flags := result.flags, rip := next }
  | .aluRI op dst imm => do
    let result := op.eval (← state.regs dst) (BitVec.ofInt 64 imm)
    let written :=
      match result.value with
      | some value => state.setReg dst value
      | none => state
    return { written with
        flags := result.flags, rip := next }
  | .imulRR dst src => do
    let lhs ← state.regs dst
    let rhs ← state.regs src
    let product := lhs * rhs
    let overflow := product.toInt != lhs.toInt * rhs.toInt
    return { (state.setReg dst product) with
        flags := { zf := none, sf := none, cf := some overflow, of := some overflow }, rip := next }
  | .div src => do
    -- `xor edx, edx` first, so the dividend is `rax` alone
    let divisor ←
      if src = .rdx then
        some 0
      else
        state.regs src
    let dividend ← state.regs .rax
    if divisor = 0 then
      none
    else
      return { ((state.setReg .rax (dividend / divisor)).setReg .rdx (dividend % divisor)) with
          flags := Flags.undefined, rip := next }
  | .idiv src => do
    let divided ← state.idiv src
    return { ((state.setReg .rax divided.quotient).setReg .rdx divided.remainder) with
        flags := Flags.undefined, rip := next }
  | .mulR src => do
    let product := (← state.regs .rax).toNat * (← state.regs src).toNat
    let high := product / 2 ^ 64
    return { ((state.setReg .rax (BitVec.ofNat 64 product)).setReg .rdx (BitVec.ofNat 64 high)) with
        flags := { zf := none, sf := none, cf := some (high != 0), of := some (high != 0) },
        rip := next }
  | .shiftCL op dst => do
    let count := (← state.regs .rcx).toNat % 256 % 64
    let shifted := op.eval (← state.regs dst) count state.flags
    return { (state.setReg dst shifted.value) with
        flags := shifted.flags, rip := next }
  | .shiftI op dst amount => do
    let shifted := op.eval (← state.regs dst) (amount % 64) state.flags
    return { (state.setReg dst shifted.value) with
        flags := shifted.flags, rip := next }
  | .rotl32CL dst => do
    let v ← state.regs dst
    let k := (← state.regs .rcx).toNat % 256 % 32
    let x := v.toNat % 2 ^ 32
    let res :=
      if k = 0 then BitVec.ofNat 64 x
      else BitVec.ofNat 64 (((x <<< k) % 2 ^ 32) ||| (x >>> (32 - k)))
    return { (state.setReg dst res) with
        flags := Flags.undefined, rip := next }
  | .rotl32I dst amount => do
    let v ← state.regs dst
    let k := amount % 32
    let x := v.toNat % 2 ^ 32
    let res :=
      if k = 0 then BitVec.ofNat 64 x
      else BitVec.ofNat 64 (((x <<< k) % 2 ^ 32) ||| (x >>> (32 - k)))
    return { (state.setReg dst res) with
        flags := Flags.undefined, rip := next }
  | .notR dst => do
    return { (state.setReg dst (~~~(← state.regs dst))) with rip := next }
  | .setcc c dst => do
    let holds ← c.eval state.flags
    return { (state.setReg dst (if holds then 1 else 0)) with rip := next }
  | .testRR a b => do
    let value := (← state.regs a) &&& (← state.regs b)
    return { state with
        flags := resultFlags value false false, rip := next }
  | .push src => do
    return { (← state.pushOpt (state.regs src)) with rip := next }
  | .pop dst => do
    let popped ← state.pop
    return { (popped.state.setRegOpt dst popped.value) with rip := next }
  | .ret => do
    let popped ← state.pop
    return { popped.state with rip := ← popped.value }
  | .syscall => none
  | .label _ => none
  | .jmp _ => none
  | .jcc _ _ => none
  | .call _ => none
  | .leaSym _ _ _ => none

/-- Whether every byte of the input buffers of a call is defined. -/
@[expose]
public def _root_.Millipede.SyscallBuffers.definedIn (buffers : SyscallBuffers) (args : List Nat)
    (state : MachState) : Bool :=
  buffers.inputs.all fun buf => !state.anyUndef (buf.addr args) buf.len

/-- The state after the answer's bytes `out` are written over the buffers `bufs` in order, each
taking at most its length, with every byte of each buffer defined. -/
@[expose]
public def MachState.writeBuffers (state : MachState) (args : List Nat) :
    List Buffer → List UInt8 → MachState
  | [], _ => state
  | buf :: bufs, out =>
    let written : MachState :=
      { state.markBytes (buf.addr args) buf.len false with
        mem := state.mem.writeBytes (buf.addr args) (out.take buf.len) }
    written.writeBuffers args bufs (out.drop buf.len)

/-- The state after a call of the C function `entry`: one extern call against the oracle, with the
argument words from the argument registers and then from the stack above `rsp`, then a return to
`next` with the result in `rax`, the other caller-saved registers and the flags undefined, and the
return address written below `rsp`. The answer's bytes fill the buffers the call writes, in order.
Two result words return in `rax` and `rdx` as the number `rax + 2^64 * rdx`, and a hidden result
pointer returns in `rax`. The event records the argument words as a system call's does, cut to
`entry.argBytes`. The call is stuck unless `rsp` is 16-byte aligned. -/
@[expose]
public def callC (env : MachEnv) (state : MachState) (entry : CEntry) (next : BitVec 64) :
    Option MachState := do
  let rsp ← state.regs .rsp
  let regArgs ← (cArgRegs.take entry.arity).mapM state.regs
  -- the seventh argument word and those after it are on the stack, from `rsp` up
  let stackArgs ←
    (List.range (entry.arity - cArgRegs.length)).mapM fun i => do
        (← state.loadAt 8 (rsp + BitVec.ofNat 64 (8 * i)).toNat)
  let argNats : List Nat := (regArgs ++ stackArgs).map (·.toNat)
  let buffers : SyscallBuffers := entry.buffers argNats
  let pushed ← state.push next
  if
      rsp.toNat % 16 != 0 || !buffers.accessible argNats state.mem ||
        !buffers.definedIn argNats state then
    none
  else
    let bytesIn : List UInt8 :=
      buffers.inputs.flatMap fun buf => state.mem.readBytes (buf.addr argNats) buf.len
    let eventArgs : List Nat := keepWords buffers.addrArgs 0 (maskWords entry.argBytes argNats)
    let outcome : ExternOutcome :=
      World.callExtern env.oracle state.world
        { name := .cfn entry.symbol, args := eventArgs, bytesIn }
    let written : MachState := pushed.writeBuffers argNats buffers.writes outcome.answer.bytesOut
    let returned : MachState := (written.forgetRegs callerSavedRegs).setReg .rsp rsp
    let result : Nat := outcome.answer.result
    let withResult : MachState :=
      if entry.hiddenResult then returned.setReg .rax (BitVec.ofNat 64 (argNats.headD 0))
      else
        if entry.resultWords = 2 then
          (returned.setReg .rax (BitVec.ofNat 64 result)).setReg .rdx
            (BitVec.ofNat 64 (result / 2 ^ 64))
        else returned.setReg .rax (BitVec.ofNat 64 result)
    return { withResult with
        world := outcome.world, flags := Flags.undefined, rip := next }

/-- The state after the instruction at `state.rip`, given the next instruction's address. -/
@[expose]
public def exec (env : MachEnv) (state : MachState) (next : BitVec 64) :
    MachInstr → Option MachState
  | .plain .syscall => do
    let effect ← linuxSyscall env.syscalls env.oracle state.world state.mem state.regs
    if !effect.buffers.definedIn effect.args state then
      none
    let written : MachState :=
      match effect.buffers.output with
      | none => state
      | some buf => state.markBytes (buf.addr effect.args) buf.len false
    let returned := ((written.setReg .rax effect.result).setReg .rcx next).forgetRegs [.r11]
    return { returned with
        mem := effect.mem, world := effect.world, exitStatus := effect.exitStatus, rip := next }
  | .plain instr => execPlain state next instr
  | .jmpRel offset => return { state with rip := state.rip + BitVec.ofInt 64 offset }
  | .jccRel c offset => do
    let holds ← c.eval state.flags
    return { state with rip := if holds then state.rip + BitVec.ofInt 64 offset else next }
  | .callRel offset => do
    let target := state.rip + BitVec.ofInt 64 offset
    match env.cEntries.find? (·.addr == target.toNat) with
    | some entry =>
      callC env state entry next
    | none =>
      return { (← state.push next) with rip := target }
  | .leaRel dst offset =>
    return { (state.setReg dst (state.rip + BitVec.ofInt 64 offset)) with rip := next }

/-- Whether every byte of `[addr, addr + count)` lies in an executable region. -/
@[expose]
public def executable (env : MachEnv) (addr count : Nat) : Bool :=
  (List.range count).all fun i => env.code.any fun region => region.contains (addr + i)

/-- The instruction at `rip`, when its bytes are executable and decode. -/
@[expose]
public def fetch (env : MachEnv) (state : MachState) : Option Decoded := do
  let decoded ← decode (state.mem.readBytes state.rip.toNat maxInstrLength)
  if executable env state.rip.toNat decoded.length then
    some decoded
  else
    none

/-- One step of the machine, or `none` when it is stuck or the process has ended. -/
@[expose]
public def step (env : MachEnv) (state : MachState) : Option MachState := do
  if state.exitStatus.isSome then
    none
  let decoded ← fetch env state
  exec env state (state.rip + BitVec.ofNat 64 decoded.length) decoded.instr

/-- How a run ends: an exit, a stuck step, or no steps left, each with the last state. -/
public inductive RunEnd where
  | exited (state : MachState)
  | stuck (state : MachState)
  | running (state : MachState)

/-- Run the machine for at most `fuel` steps. -/
public def run (env : MachEnv) : Nat → MachState → RunEnd
  | 0, state => .running state
  | fuel + 1, state =>
    if state.exitStatus.isSome then .exited state
    else
      match step env state with
      | some next => run env fuel next
      | none => .stuck state

end Millipede.X64
