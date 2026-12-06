module

public import Millipede.Backend.SelTarget

/-!
# The simulation of Lin by selected code, for every target

While a selected function runs, a machine state agrees with a Lin state, `SelTarget.Agrees`, when
every location live at Lin's next instruction holds its Lin word in its spot, Lin's memory is a
view of the machine's that hides the private part of the frame, and the saved area at the top of
the frame holds what the head of the prologue left there. `FrameAt` records where the frame is,
and `FrameAt.Entered` the facts of the entry that the epilogue needs to give the caller's
registers back. `selectEntry`, `selectStep`, `select_call` and `selectReturn` prove that the
patterns keep agreement.
-/

@[expose] public section

namespace Millipede.Backend

namespace SelTarget

open Millipede.Lin (Loc)

/-- Where the running function's frame is on the machine, how it was entered, and what Lin may
not see. This is data fixed by the function's entry. -/
structure FrameAt (t : SelTarget) where
  /-- the stack pointer in the body, the lowest address of the frame -/
  sp : BitVec 64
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
  retAddr : BitVec 64

namespace FrameAt

variable {t : SelTarget}

/-- Whether an address is in the data block of the frame. -/
def inData (frameAt : t.FrameAt) (frame : Frame t.Reg) (addr : Nat) : Bool :=
  inRange (frameAt.sp.toNat + frame.dataOffset) frame.dataBytes addr

/-- Whether an address is in the stack the call may use. -/
def inStack (frameAt : t.FrameAt) (addr : Nat) : Bool :=
  inRange frameAt.low (frameAt.top - frameAt.low) addr

/-- The addresses Lin may not see while the function runs: the stack the call may use except the
data block, and outside that stack those the caller hides. -/
def hidden (frameAt : t.FrameAt) (frame : Frame t.Reg) (addr : Nat) : Bool :=
  if frameAt.inStack addr then !frameAt.inData frame addr else frameAt.callerHidden addr

/-- Whether an address is in the saved area at the top of the frame, which the head of the
prologue writes and the epilogue reads. -/
def savedArea (frameAt : t.FrameAt) (frame : Frame t.Reg) (addr : Nat) : Bool :=
  inRange (frameAt.sp.toNat + frame.bodyBytes) (frame.stackBytes - frame.bodyBytes) addr

/-- Whether the eight bytes at `w` lie in the frame below its data block, in the outgoing
arguments, the save slots or the spill slots, which Lin does not see. -/
def Private (frameAt : t.FrameAt) (frame : Frame t.Reg) (w : Nat) : Prop :=
  frameAt.sp.toNat ≤ w ∧ w + 8 ≤ frameAt.sp.toNat + frame.dataOffset

/-- The facts of the entry that the epilogue needs to give the caller's registers and stack
back: the entry state's stack pointer, return address, stack and registers, and the run of the
head of the prologue to `headed`. This is proof-only evidence. -/
structure Entered (frameAt : t.FrameAt) (frame : Frame t.Reg) : Prop where
  /-- the stack pointer at entry is the caller's less the return address's stack -/
  sp : t.regs frameAt.entry t.sp = some (BitVec.ofNat 64 (frameAt.top - t.retBytes))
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
  ran : t.RunsIn (frameAt.top - frame.stackBytes) frameAt.top (t.kit.enter frame) frameAt.entry
    frameAt.headed

end FrameAt

/-- A machine state agrees with a Lin state of the function that `ctx` selects. This is
proof-only evidence. -/
structure Agrees (t : SelTarget) (ctx : SelCtx t.Reg) (frameAt : t.FrameAt)
    (lin : Lin.State (Loc t.Reg) 64) (mach : t.State) : Prop where
  /-- every location live before Lin's next instruction holds its word in its spot -/
  live : ∀ loc, (ctx.live.liveBefore lin.pc).contains (t.kit.locIndex loc) = true →
    t.spotValue mach (ctx.spot loc) = some (lin.vals loc)
  /-- the stack pointer is the body's -/
  sp : t.regs mach t.sp = some frameAt.sp
  /-- Lin's memory is a view of the machine's -/
  mem : MemView lin.mem (t.mem mach) (frameAt.hidden ctx.frame)
  /-- the bytes the caller hides outside the call's stack are as at entry -/
  callerKept : ∀ addr, frameAt.callerHidden addr = true → frameAt.inStack addr = false →
    (t.mem mach).bytes addr = (t.mem frameAt.entry).bytes addr
  /-- the saved area is as the head of the prologue left it -/
  savedKept : ∀ addr, frameAt.savedArea ctx.frame addr = true →
    (t.mem mach).bytes addr = (t.mem frameAt.headed).bytes addr
  /-- the events are the same -/
  world : t.world mach = lin.world
  /-- the process is running -/
  running : t.exitStatus mach = none
  /-- the frame sits just below the caller's stack pointer -/
  frameTop : frameAt.sp.toNat + ctx.frame.stackBytes = frameAt.top
  /-- the stack the call may use lies below the frame and may be written -/
  stackWritable : frameAt.low ≤ frameAt.sp.toNat ∧
    (t.mem mach).writable frameAt.low (frameAt.top - frameAt.low) = true
  /-- the frame does not wrap around the end of the address space -/
  noWrap : frameAt.top < 2 ^ 64
  /-- no byte is undefined -/
  defined : ∀ addr, t.undef mach addr = false
  /-- the accessible memory is as at entry -/
  regions : (t.mem mach).regions = (t.mem frameAt.entry).regions
  /-- the caller's stack pointer is a multiple of 16, and so is the body's -/
  aligned : frameAt.top % 16 = 0
  /-- the kept registers hold values -/
  keptDefined : ∀ r ∈ t.keptRegs, (t.regs mach r).isSome
  /-- the callee-saved registers the function does not save are as at entry -/
  unsavedKept : ∀ r ∈ t.kit.conv.calleeSaved, r ∉ ctx.frame.savedRegs →
    t.regs mach r = t.regs frameAt.entry r
  /-- without the region of the data block, Lin's memory reaches nothing of the call's stack -/
  leaveView : ∀ addr,
    (leaveFrame lin.mem (frameAt.sp.toNat + ctx.frame.dataOffset) ctx.frame.dataBytes).readable
      addr 1 = true → frameAt.inStack addr = false
  /-- the function was entered as `frameAt` says -/
  entered : frameAt.Entered ctx.frame

/-- The Lin setting of a selected function whose frame is at `frameAt`: calls destroy the
caller-saved registers and the data block is where the frame puts it. -/
def frameSetting (t : SelTarget) (env : t.Env) (calls : CallEnv 64) (fn : Lin.Fn (Loc t.Reg))
    (frameAt : t.FrameAt) (junk : Nat → Loc t.Reg → Word 64) : Lin.Setting (Loc t.Reg) 64 :=
  { oracle := t.oracle env, syscalls := t.syscalls env, calls, junk,
    dataAddr := frameAt.top - (t.frameOf fn).stackBytes + (t.frameOf fn).dataOffset,
    clobbered := t.kit.conv.callClobbers }

/-- One run of a placed selected function from an entry under the C convention: the entry state,
the stack pointer and the return address there, the argument words, the addresses the caller
hides, and the junk words of Lin's setting. This is data. -/
structure EntryRun (t : SelTarget) where
  /-- the machine state at the entry -/
  entry : t.State
  /-- the stack pointer at the entry -/
  sp : BitVec 64
  /-- the return address -/
  retAddr : BitVec 64
  /-- the argument words -/
  args : List (BitVec 64)
  /-- the addresses the caller hides from Lin -/
  callerHidden : Nat → Bool
  /-- the words Lin's setting gives the locations a call destroys -/
  junk : Nat → Loc t.Reg → Word 64

/-- The frame of `frame` that a run's entry places, using `need` bytes of stack, with the head of
the prologue run to `headed`. -/
def EntryRun.frameAt {t : SelTarget} (run : t.EntryRun) (frame : Frame t.Reg) (need : Nat)
    (headed : t.State) : t.FrameAt :=
  { sp := BitVec.ofNat 64 (run.sp.toNat + t.retBytes - frame.stackBytes),
    top := run.sp.toNat + t.retBytes, low := run.sp.toNat + t.retBytes - need,
    callerHidden := run.callerHidden, entry := run.entry, headed, retAddr := run.retAddr }

/-- A selected Lin function as it is compiled, placed and run: the function, its selected
instructions and their assembly, the machine it runs on, where its code and its callees are
placed, and what Lin's calls mean. This is data. -/
structure SelImage (t : SelTarget) where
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
  calls : CallEnv 64

/-- How the machine code of a selected function is placed: selected, assembled and patched, its
bytes one of the pieces of loaded code at an aligned address, with its callees realising the call
environment. This is proof-only evidence. -/
structure SelPlaced (t : SelTarget) (image : t.SelImage) : Prop where
  /-- selection accepts the function -/
  selected : t.kit.select image.fn = .ok image.instrs
  /-- the assembler accepts the instructions -/
  assembled : t.assemble image.instrs = .ok image.asm
  /-- the code is aligned -/
  aligned : image.placement.codeBase % t.codeAlign = 0
  /-- the patched bytes are a piece of the loaded code -/
  placed : ∃ bytes, t.patch image.placement image.asm = some bytes ∧
    ⟨image.placement.codeBase, bytes⟩ ∈ image.placement.code
  /-- the symbols the function calls realise the call environment -/
  callees : t.CalleesRealise image.env image.placement image.calls (callSyms image.fn.code)

/-- A placed image is `Placed` in every memory that holds the code. -/
theorem SelPlaced.placedIn {t : SelTarget} {image : t.SelImage} (placed : t.SelPlaced image)
    {mem : Memory} (codeIn : t.CodeIn image.env mem image.placement.code) :
    t.Placed image.env image.placement image.instrs image.asm mem :=
  ⟨placed.assembled, placed.aligned, placed.placed, codeIn⟩

end SelTarget

end Millipede.Backend
