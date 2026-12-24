module

public import Millipede.Backend.SelTarget

/-!
# The simulation of Lin by selected code, for every target

A machine state agrees with a Lin state, `SelTarget.Agrees`, when every live location holds its
Lin word in its spot, Lin's memory is a view of the machine's that hides the private part of the
frame `FrameAt` places, and the saved area holds what the prologue left there. `selectEntry`,
`selectStep`, `call_pattern` and `selectReturn` prove that the patterns keep agreement.
-/

namespace Millipede.Backend

namespace SelTarget

open Millipede.Lin (Loc)

/-- Where the running function's frame is and how it was entered. This is data. -/
public structure FrameAt (t : SelTarget) where
  /-- the stack pointer in the body, the lowest address of the frame -/
  sp : BitVec t.wordBits
  /-- the caller's stack pointer, above the frame -/
  top : Nat
  /-- the lowest address of the stack the call may use, for its frame and its callees' -/
  low : Nat
  /-- the addresses the caller hides from Lin -/
  callerHidden : Nat → Bool
  /-- the machine state at entry -/
  entry : t.State
  /-- the machine state after the head of the prologue, whose saved area the epilogue reads -/
  headed : t.State
  /-- the address the function returns to -/
  retAddr : BitVec t.wordBits

namespace FrameAt

variable {t : SelTarget}

/-- Whether an address is in the data block of the frame. -/
@[expose] public def inData (frameAt : t.FrameAt) (frame : Frame t.Reg) (addr : Nat) : Bool :=
  inRange (frameAt.sp.toNat + frame.dataOffset) frame.dataBytes addr

/-- Whether an address is in the stack the call may use. -/
@[expose] public def inStack (frameAt : t.FrameAt) (addr : Nat) : Bool :=
  inRange frameAt.low (frameAt.top - frameAt.low) addr

/-- The addresses Lin may not see: the call's stack but the data block, and what the caller hides. -/
@[expose] public def hidden (frameAt : t.FrameAt) (frame : Frame t.Reg) (addr : Nat) : Bool :=
  if frameAt.inStack addr then !frameAt.inData frame addr else frameAt.callerHidden addr

/-- Whether an address is in the saved area at the top of the frame, which the prologue writes. -/
@[expose] public def savedArea (frameAt : t.FrameAt) (frame : Frame t.Reg) (addr : Nat) : Bool :=
  inRange (frameAt.sp.toNat + frame.bodyBytes) (frame.stackBytes - frame.bodyBytes) addr

/-- Whether the `t.wordBytes` bytes at `w` lie in the frame below its data block, which Lin does not see. -/
@[expose] public def Private (frameAt : t.FrameAt) (frame : Frame t.Reg) (w : Nat) : Prop :=
  frameAt.sp.toNat ≤ w ∧ w + t.wordBytes ≤ frameAt.sp.toNat + frame.dataOffset

/-- The facts of the entry that the epilogue needs to give the caller's registers and stack back.
This is proof-only evidence. -/
public structure Entered (frameAt : t.FrameAt) (frame : Frame t.Reg) : Prop where
  /-- the stack pointer at entry is the caller's less the return address's stack -/
  sp : t.regs frameAt.entry t.sp = some (BitVec.ofNat t.wordBits (frameAt.top - t.retBytes))
  /-- a return from the entry goes to the return address -/
  retAt : t.retAt frameAt.entry frameAt.retAddr
  /-- the frame may be written -/
  writable : (t.mem frameAt.entry).writable (frameAt.top - frame.stackBytes) frame.stackBytes = true
  /-- no byte is undefined at entry -/
  defined : ∀ a, t.undef frameAt.entry a = false
  /-- the kept registers hold values at entry -/
  keptDefined : ∀ r ∈ t.keptRegs, (t.regs frameAt.entry r).isSome
  /-- the saved registers are callee-saved -/
  savedCallee : ∀ r ∈ frame.savedRegs, r ∈ t.kit.conv.calleeSaved
  /-- the head of the prologue runs from the entry to `headed` -/
  ran :
    t.RunsIn (frameAt.top - frame.stackBytes) frameAt.top (t.kit.enter frame) frameAt.entry
      frameAt.headed

end FrameAt

/-- A machine state agrees with a Lin state of the function `ctx` selects. This is proof-only
evidence. -/
public structure Agrees (t : SelTarget) (ctx : SelCtx t.Reg) (frameAt : t.FrameAt)
    (lin : Lin.State (Loc t.Reg) t.wordBits) (mach : t.State) : Prop where
  /-- every location live before Lin's next instruction holds its word in its spot -/
  live :
    ∀ loc,
      (ctx.live.liveBefore lin.pc).contains (t.kit.locIndex loc) = true →
        t.spotValue mach (ctx.spot loc) = some (lin.vals loc)
  /-- the stack pointer is the body's -/
  sp : t.regs mach t.sp = some frameAt.sp
  /-- Lin's memory is a view of the machine's -/
  mem : MemView lin.mem (t.mem mach) (frameAt.hidden ctx.frame)
  /-- the bytes the caller hides outside the call's stack are as at entry -/
  callerKept :
    ∀ addr,
      frameAt.callerHidden addr = true →
        frameAt.inStack addr = false → (t.mem mach).bytes addr = (t.mem frameAt.entry).bytes addr
  /-- the saved area is as the head of the prologue left it -/
  savedKept :
    ∀ addr,
      frameAt.savedArea ctx.frame addr = true →
        (t.mem mach).bytes addr = (t.mem frameAt.headed).bytes addr
  /-- the events are the same -/
  world : t.world mach = lin.world
  /-- the process is running -/
  running : t.exitStatus mach = none
  /-- the frame sits just below the caller's stack pointer -/
  frameTop : frameAt.sp.toNat + ctx.frame.stackBytes = frameAt.top
  /-- the stack the call may use lies below the frame and may be written -/
  stackWritable :
    frameAt.low ≤ frameAt.sp.toNat ∧
      (t.mem mach).writable frameAt.low (frameAt.top - frameAt.low) = true
  /-- the frame does not wrap around the end of the address space -/
  noWrap : frameAt.top < 2 ^ t.wordBits
  /-- no byte is undefined -/
  defined : ∀ addr, t.undef mach addr = false
  /-- the accessible memory is as at entry -/
  regions : (t.mem mach).regions = (t.mem frameAt.entry).regions
  /-- the caller's stack pointer is a multiple of 16, and so is the body's -/
  aligned : frameAt.top % 16 = 0
  /-- the kept registers hold values -/
  keptDefined : ∀ r ∈ t.keptRegs, (t.regs mach r).isSome
  /-- the callee-saved registers the function does not save are as at entry -/
  unsavedKept :
    ∀ r ∈ t.kit.conv.calleeSaved, r ∉ ctx.frame.savedRegs → t.regs mach r = t.regs frameAt.entry r
  /-- without the region of the data block, Lin's memory reaches nothing of the call's stack -/
  leaveView :
    ∀ addr,
      (leaveFrame lin.mem (frameAt.sp.toNat + ctx.frame.dataOffset) ctx.frame.dataBytes).readable
            addr 1 =
          true →
        frameAt.inStack addr = false
  /-- the function was entered as `frameAt` says -/
  entered : frameAt.Entered ctx.frame

/-- The Lin setting of a selected function whose frame is at `frameAt`. -/
@[expose] public def frameSetting (t : SelTarget) (env : t.Env) (calls : CallEnv t.wordBits)
    (fn : Lin.Fn (Loc t.Reg)) (frameAt : t.FrameAt) (junk : Nat → Loc t.Reg → Word t.wordBits) :
    Lin.Setting (Loc t.Reg) t.wordBits :=
  { oracle := t.oracle env, syscalls := t.syscalls env, calls, junk,
    dataAddr := frameAt.top - (t.frameOf fn).stackBytes + (t.frameOf fn).dataOffset,
    clobbered := t.kit.conv.callClobbers }

/-- One run of a placed selected function from an entry under the C convention. This is data. -/
public structure EntryRun (t : SelTarget) where
  /-- the machine state at the entry -/
  entry : t.State
  /-- the stack pointer at the entry -/
  sp : BitVec t.wordBits
  /-- the return address -/
  retAddr : BitVec t.wordBits
  /-- the argument words -/
  args : List (BitVec t.wordBits)
  /-- the addresses the caller hides from Lin -/
  callerHidden : Nat → Bool
  /-- the words Lin's setting gives the locations a call destroys -/
  junk : Nat → Loc t.Reg → Word t.wordBits

/-- The frame of `frame` that a run's entry places, using `need` bytes of stack. -/
@[expose] public def EntryRun.frameAt {t : SelTarget} (run : t.EntryRun) (frame : Frame t.Reg) (need : Nat)
    (headed : t.State) : t.FrameAt :=
  { sp := BitVec.ofNat t.wordBits (run.sp.toNat + t.retBytes - frame.stackBytes),
    top := run.sp.toNat + t.retBytes, low := run.sp.toNat + t.retBytes - need,
    callerHidden := run.callerHidden, entry := run.entry, headed, retAddr := run.retAddr }

/-- A selected Lin function as it is compiled, placed and run. This is data. -/
public structure SelImage (t : SelTarget) where
  /-- the Lin function -/
  fn : Lin.Fn (Loc t.Reg)
  /-- its selected instructions -/
  instrs : List t.Instr
  /-- their assembly -/
  asm : AsmOut
  /-- the machine -/
  env : t.Env
  /-- where the code and its callees are placed -/
  placement : Placement
  /-- the meaning of each symbol Lin calls -/
  calls : CallEnv t.wordBits
  /-- the machine steps a call of each symbol may take, when the symbol's declaration bounds them -/
  cost : String → Option Nat

/-- How the machine code of a selected function is placed. This is proof-only evidence. -/
public structure SelPlaced (t : SelTarget) (image : t.SelImage) : Prop where
  /-- selection accepts the function -/
  selected : t.kit.select image.fn = .ok image.instrs
  /-- the assembler accepts the instructions -/
  assembled : t.assemble image.instrs = .ok image.asm
  /-- the code is aligned -/
  aligned : image.placement.codeBase % t.codeAlign = 0
  /-- the patched bytes are a piece of the loaded code -/
  placed :
    ∃ bytes,
      t.patch image.placement image.asm = some bytes ∧
        ⟨image.placement.codeBase, bytes⟩ ∈ image.placement.code
  /-- the symbols the function calls realise the call environment, each within its cost -/
  callees :
    t.CalleesWithin image.env image.placement image.calls image.cost (callSyms image.fn.code)
      image.fn.hiddenCalls

/-- Every symbol the function calls has a cost, at most what `callCost` gives it, so a call of one
takes at most that many steps. -/
@[expose] public def SelImage.CostsLe {t : SelTarget} (image : t.SelImage) (callCost : String → Nat) : Prop :=
  ∀ sym ∈ callSyms image.fn.code, ∃ bound, image.cost sym = some bound ∧ bound ≤ callCost sym

/-- The machine steps the instruction at `pc` may take besides its own pattern's: `callCost` of
its callee when it is a call. -/
@[expose] public def SelImage.callCharge {t : SelTarget} (image : t.SelImage) (callCost : String → Nat) (pc : Nat) :
    Nat :=
  ((image.fn.code[pc]?).map (·.callCharge callCost)).getD 0

/-- A placed image is `Placed` in every memory that holds the code. -/
public theorem SelPlaced.placedIn {t : SelTarget} {image : t.SelImage} (placed : t.SelPlaced image)
    {mem : Memory} (codeIn : t.CodeIn image.env mem image.placement.code) :
    t.Placed image.env image.placement image.instrs image.asm mem :=
  ⟨placed.assembled, placed.aligned, placed.placed, codeIn⟩

end SelTarget

end Millipede.Backend
