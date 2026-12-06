module

public import Millipede.Target.X64.AsmRuns

/-!
# The simulation of Lin by selected code

The pieces `Select.Statement` splits into. While a selected function runs, a machine state
agrees with a Lin state, `Agrees`, when every location live at Lin's next instruction holds its
Lin word in its spot, `rsp` is the body's, Lin's memory is a view of the machine's that hides the
private part of the frame, the events are the same, and the saved registers and return address
are as the prologue left them.

`SelectStep.Statement` says that the pattern of an instruction that neither calls nor returns
takes an agreeing state to one that agrees after Lin's step, running the selected instructions
with `stepCode` from the start of the pattern to the start of the pattern Lin goes to next.
`SelectEntry.Statement`, `SelectCall.Statement` and `SelectReturn.Statement` say the same of the
prologue, of calls and system calls, and of returns, on the machine itself, and
`select_of_pieces` in `SelCompose.lean` proves that these give `Select.Statement`.
`Millipede.Tests.SelectSim` checks `Agrees` at every instruction of whole runs of the samples.
-/

@[expose] public section

namespace Millipede.X64

open Millipede.Lin (Loc)

/-- Where the running function's frame is on the machine and what Lin may not see. This is data
fixed by the function's entry. -/
structure FrameAt where
  /-- `rsp` in the body, the lowest address of the frame -/
  rsp : BitVec 64
  /-- `rsp` before the caller's `call`, the address above the return address -/
  top : Nat
  /-- the lowest address of the stack the call may use, for its frame and its callees' -/
  low : Nat
  /-- the addresses the caller hides from Lin -/
  callerHidden : Nat → Bool
  /-- the machine's bytes at entry -/
  entryBytes : Nat → UInt8
  /-- the bytes of the saved registers, the saved `rbp` and the return address, as the prologue
  leaves them -/
  saved : Nat → UInt8
  /-- the machine's registers at entry -/
  entryRegs : Reg → Option (BitVec 64)
  /-- the machine's accessible regions at entry, which no step changes -/
  entryRegions : List Region

/-- Whether an address is in the data block of the frame. -/
def FrameAt.inData (frameAt : FrameAt) (frame : Frame) (addr : Nat) : Bool :=
  inRange (frameAt.rsp.toNat + frame.dataOffset) frame.dataBytes addr

/-- The addresses Lin may not see while the function runs: the stack the call may use except the
data block, and outside that stack those the caller hides. -/
def FrameAt.hidden (frameAt : FrameAt) (frame : Frame) (addr : Nat) : Bool :=
  if inRange frameAt.low (frameAt.top - frameAt.low) addr then !frameAt.inData frame addr
  else frameAt.callerHidden addr

/-- Whether an address holds a saved register, the saved `rbp` or the return address. -/
def FrameAt.savedArea (frameAt : FrameAt) (frame : Frame) (addr : Nat) : Bool :=
  inRange (frameAt.rsp.toNat + frame.bodyBytes) (frame.stackBytes - frame.bodyBytes) addr

/-- A machine state agrees with a Lin state of the function that `ctx` selects. This is
proof-only evidence. -/
structure Agrees (ctx : SelCtx) (frameAt : FrameAt) (lin : Lin.State (Loc Reg) 64)
    (mach : MachState) : Prop where
  /-- every location live before Lin's next instruction holds its word in its spot -/
  live : ∀ loc, (ctx.live.liveBefore lin.pc).contains (locIndex loc) = true →
    mach.spotValue (ctx.spot loc) = some (lin.vals loc)
  /-- `rsp` is the body's -/
  rsp : mach.regs .rsp = some frameAt.rsp
  /-- Lin's memory is a view of the machine's -/
  mem : MemView lin.mem mach.mem (frameAt.hidden ctx.frame)
  /-- the bytes the caller hides outside the call's stack are as at entry -/
  callerKept : ∀ addr, frameAt.callerHidden addr = true →
    inRange frameAt.low (frameAt.top - frameAt.low) addr = false →
    mach.mem.bytes addr = frameAt.entryBytes addr
  /-- the saved registers and the return address are as the prologue left them -/
  savedKept : ∀ addr, frameAt.savedArea ctx.frame addr = true →
    mach.mem.bytes addr = frameAt.saved addr
  /-- the events are the same -/
  world : mach.world = lin.world
  /-- the process is running -/
  running : mach.exitStatus = none
  /-- the frame sits just below the caller's `rsp` -/
  frameTop : frameAt.rsp.toNat + ctx.frame.stackBytes = frameAt.top
  /-- the stack the call may use lies below the frame and may be written -/
  stackWritable : frameAt.low ≤ frameAt.rsp.toNat ∧
    mach.mem.writable frameAt.low (frameAt.top - frameAt.low) = true
  /-- the frame does not wrap around the end of the address space -/
  noWrap : frameAt.top < 2 ^ 64
  /-- no byte is undefined -/
  defined : ∀ addr, mach.undef addr = false
  /-- the accessible memory is as at entry -/
  regions : mach.mem.regions = frameAt.entryRegions
  /-- the caller's `rsp` was 16-byte aligned, and so is the body's -/
  aligned : frameAt.top % 16 = 0
  /-- `rbp` and the callee-saved registers hold values -/
  savedDefined : ∀ r, r ∈ Reg.rbp :: calleeSaved → (mach.regs r).isSome
  /-- the callee-saved registers the function does not save are as at entry -/
  unsavedKept : ∀ r, r ∈ calleeSaved → r ∉ ctx.frame.savedRegs → mach.regs r = frameAt.entryRegs r
  /-- without the region of the data block, Lin's memory reaches nothing of the call's stack -/
  leaveView : ∀ addr,
    (leaveFrame lin.mem (frameAt.rsp.toNat + ctx.frame.dataOffset) ctx.frame.dataBytes).readable
      addr 1 = true →
    inRange frameAt.low (frameAt.top - frameAt.low) addr = false

/-- Runs of `stepCode` over a list of instructions, from an index and a state to another, with
`rsp` in `[low, high]` before every step. -/
inductive CodeStepsIn (code : List Instr) (low high : Nat) : Nat → MachState → Nat → MachState →
    Prop
  /-- no step -/
  | refl (pc : Nat) (state : MachState) : CodeStepsIn code low high pc state pc state
  /-- one step from a state whose `rsp` is in bounds, then more -/
  | step (pc : Nat) (state : MachState) (next : CodeStep) (pc' : Nat) (state' : MachState) :
      (∃ r, state.regs .rsp = some r ∧ low ≤ r.toNat ∧ r.toNat ≤ high) →
      stepCode code pc state = some next → CodeStepsIn code low high next.pc next.state pc' state' →
      CodeStepsIn code low high pc state pc' state'

/-- The index in the selected instructions where the pattern of the Lin instruction at `pc`
starts: after the prologue and the patterns before it. -/
def patternStart (fn : Lin.Fn (Loc Reg)) (pc : Nat) : Nat :=
  let ctx : SelCtx := SelCtx.ofFn fn
  ((prologue ctx (fn.params.map ctx.spot)).toOption.getD []).length +
    ((selectCode ctx 0 (fn.code.take pc)).toOption.getD []).length

/-- Whether a Lin instruction neither calls nor returns, so its pattern runs in `stepCode`. -/
def isStraight : Lin.Instr (Loc Reg) → Bool
  | .call .. | .syscall .. | .ret _ => false
  | _ => true

/-- The Lin setting of a selected function whose frame is at `frameAt`: calls destroy the
caller-saved registers and the data block is where the frame puts it. -/
def frameSetting (env : MachEnv) (calls : CallEnv 64) (fn : Lin.Fn (Loc Reg))
    (frameAt : FrameAt) (junk : Nat → Loc Reg → Word 64) : Lin.Setting (Loc Reg) 64 :=
  { oracle := env.oracle, syscalls := env.syscalls, calls, junk,
    dataAddr := frameAt.rsp.toNat + (Frame.ofFn fn).dataOffset,
    clobbered := Backend.x64Regs.callClobbers }

/-- **A pattern that neither calls nor returns simulates Lin's step.** From a machine state that
agrees with a Lin state at the start of the pattern of Lin's next instruction, `stepCode` runs
the selected instructions to the start of the pattern of the instruction after Lin's step, in a
state that agrees with Lin's state there. -/
def SelectStep.Statement : Prop :=
  ∀ (fn : Lin.Fn (Loc Reg)) (instrs : List Instr) (frameAt : FrameAt) (env : MachEnv)
    (calls : CallEnv 64) (junk : Nat → Loc Reg → Word 64) (lin lin' : Lin.State (Loc Reg) 64)
    (mach : MachState),
    select fn = .ok instrs →
    Agrees (SelCtx.ofFn fn) frameAt lin mach →
    (fn.code[lin.pc]?).any isStraight = true →
    Lin.step (frameSetting env calls fn frameAt junk) fn.code lin = some (.running lin') →
    ∃ mach' : MachState, CodeStepsIn instrs frameAt.low frameAt.top (patternStart fn lin.pc) mach
      (patternStart fn lin'.pc) mach' ∧ Agrees (SelCtx.ofFn fn) frameAt lin' mach'

/-- The bytes the prologue leaves in the saved area: the return address as at entry, then `rbp`
and the saved registers as at entry, pushed in order below it. -/
def savedBytesOf (frame : Frame) (entry : MachState) (rsp : BitVec 64) : Nat → UInt8 :=
  let words : List (BitVec 64) := (Reg.rbp :: frame.savedRegs).map fun r => (entry.regs r).getD 0
  (words.zipIdx.foldl (fun mem (word, i) => mem.writeNat (rsp.toNat - 8 * (i + 1)) 8 word.toNat)
    entry.mem).bytes

/-- The frame that the entry state `entry`, with `rsp` at the return address and `need` bytes of
stack to use, places. -/
def FrameAt.ofEntry (frame : Frame) (entry : MachState) (rsp : BitVec 64) (need : Nat)
    (callerHidden : Nat → Bool) : FrameAt :=
  { rsp := BitVec.ofNat 64 (rsp.toNat + 8 - frame.stackBytes), top := rsp.toNat + 8,
    low := rsp.toNat + 8 - need,
    callerHidden, entryBytes := entry.mem.bytes, saved := savedBytesOf frame entry rsp,
    entryRegs := entry.regs, entryRegions := entry.mem.regions }

/-- **The prologue reaches an agreeing state.** From an entry under the C convention, the
selected instructions run the prologue to the start of the first pattern, in a state that agrees
with Lin's entry state on the caller's memory with the machine's bytes in the data block. -/
def SelectEntry.Statement : Prop :=
  ∀ (fn : Lin.Fn (Loc Reg)) (instrs : List Instr) (env : MachEnv) (calls : CallEnv 64)
    (junk : Nat → Loc Reg → Word 64) (entry : MachState) (rsp retAddr : BitVec 64) (need : Nat)
    (args : List (BitVec 64)) (linMem : Memory) (callerHidden : Nat → Bool)
    (lin : Lin.State (Loc Reg) 64),
    select fn = .ok instrs → (Frame.ofFn fn).stackBytes ≤ need →
    EntryOk entry.rip.toNat args retAddr need entry rsp →
    MemView linMem entry.mem (fun a => callerHidden a || inRange (rsp.toNat + 8 - need) need a) →
    (∀ addr, entry.undef addr = false) →
    let frameAt := FrameAt.ofEntry (Frame.ofFn fn) entry rsp need callerHidden
    let setting := frameSetting env calls fn frameAt junk
    fn.entry setting args
      (withMachineBlock linMem entry.mem setting.dataAddr (Frame.ofFn fn).dataBytes) entry.world =
        some lin →
    ∃ mach : MachState, CodeStepsIn instrs frameAt.low frameAt.top 0 entry (patternStart fn 0) mach ∧
      Agrees (SelCtx.ofFn fn) frameAt lin mach

/-- The address of the start of the pattern of the Lin instruction at `pc` in placed code. -/
def patternAddr (placement : Placement) (asm : AsmOut) (fn : Lin.Fn (Loc Reg)) (pc : Nat) :
    BitVec 64 :=
  BitVec.ofNat 64 (placement.codeBase + asm.offsets.getD (patternStart fn pc) 0)

/-- A selected Lin function as it is compiled, placed and run: the function, its selected
instructions and their assembly, the machine it runs on, where its code and its callees are
placed, and what Lin's calls mean. This is data. -/
structure SelImage where
  /-- the Lin function -/
  fn : Lin.Fn (Loc Reg)
  /-- its selected instructions -/
  instrs : List Instr
  /-- their assembly -/
  asm : AsmOut
  /-- the machine -/
  env : MachEnv
  /-- where the code and its callees are placed -/
  placement : Placement
  /-- the meaning of each symbol Lin calls -/
  calls : CallEnv 64

/-- How the machine code of a selected function is placed: selected, assembled and patched, its
bytes one of the pieces of loaded code, with its callees realising the call environment. This is
proof-only evidence. -/
structure SelPlaced (image : SelImage) : Prop where
  /-- selection accepts the function -/
  selected : select image.fn = .ok image.instrs
  /-- the assembler accepts the instructions -/
  assembled : assemble image.instrs = .ok image.asm
  /-- the patched bytes are a piece of the loaded code -/
  placed : ∃ bytes, patchedBytes image.placement image.asm = some bytes ∧
    ⟨image.placement.codeBase, bytes⟩ ∈ image.placement.code
  /-- the symbols the function calls realise the call environment -/
  callees : CalleesRealise image.env image.placement image.calls (callSyms image.fn.code)

/-- **A call or a system call simulates Lin's step on the machine.** From a machine state that
agrees with a Lin state at a call or a system call, at the address of its pattern, the machine
steps to the address of the next pattern in a state that agrees with Lin's state after the call,
or ends the process at an `exit` whose events begin Lin's. -/
def SelectCall.Statement : Prop :=
  ∀ (fn : Lin.Fn (Loc Reg)) (instrs : List Instr) (asm : AsmOut)
    (env : MachEnv) (placement : Placement) (calls : CallEnv 64) (frameAt : FrameAt)
    (junk : Nat → Loc Reg → Word 64) (lin lin' : Lin.State (Loc Reg) 64) (mach : MachState),
    SelPlaced ⟨fn, instrs, asm, env, placement, calls⟩ → CodeIn env mach.mem placement.code →
    Agrees (SelCtx.ofFn fn) frameAt lin mach →
    mach.rip = patternAddr placement asm fn lin.pc →
    (fn.code[lin.pc]?).any (fun instr => instr matches .call .. | .syscall ..) = true →
    stackNeed placement fn ≤ frameAt.top - frameAt.low → 8 ≤ frameAt.low →
    Lin.step (frameSetting env calls fn frameAt junk) fn.code lin = some (.running lin') →
    ∃ (steps : Nat) (mach' : MachState), stepN env steps mach = some mach' ∧
      RspWithin env mach steps frameAt.low frameAt.top ∧
      ((mach'.rip = patternAddr placement asm fn lin'.pc ∧
        Agrees (SelCtx.ofFn fn) frameAt lin' mach') ∨
       ExitedEarly { results := [], mem := lin'.mem, world := lin'.world } mach')

/-- **A return gives back what Lin returns.** From a machine state that agrees with a Lin state
at a `ret`, at the address of its pattern, the machine runs the epilogue and returns as
`ExitOk` says, with the outcome Lin's return leaves. -/
def SelectReturn.Statement : Prop :=
  ∀ (fn : Lin.Fn (Loc Reg)) (instrs : List Instr) (asm : AsmOut)
    (env : MachEnv) (placement : Placement) (calls : CallEnv 64) (entry : MachState)
    (rsp retAddr : BitVec 64) (args : List (BitVec 64)) (callerHidden : Nat → Bool)
    (junk : Nat → Loc Reg → Word 64) (lin : Lin.State (Loc Reg) 64) (mach : MachState)
    (out : Lin.Returned 64),
    SelPlaced ⟨fn, instrs, asm, env, placement, calls⟩ →
    EntryOk entry.rip.toNat args retAddr (stackNeed placement fn) entry rsp →
    let frameAt := FrameAt.ofEntry (Frame.ofFn fn) entry rsp (stackNeed placement fn) callerHidden
    CodeIn env mach.mem placement.code →
    Agrees (SelCtx.ofFn fn) frameAt lin mach →
    mach.rip = patternAddr placement asm fn lin.pc →
    (Lin.step (frameSetting env calls fn frameAt junk) fn.code lin).map
        (Lin.Config.leave (frameAt.rsp.toNat + (Frame.ofFn fn).dataOffset)
          (Frame.ofFn fn).dataBytes) =
      some (.returned out) →
    ∃ (steps : Nat) (final : MachState), stepN env steps mach = some final ∧
      RspWithin env mach steps frameAt.low frameAt.top ∧
      ExitOk entry rsp retAddr (stackNeed placement fn) callerHidden out.outcome final

end Millipede.X64
