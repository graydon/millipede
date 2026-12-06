module

public import Millipede.Target.X64.SelSim
public import Millipede.Tests.SelectExample
meta import Millipede.Target.X64.SelSim
meta import Millipede.Tests.SelectExample

/-!
# The pieces of selection's simulation on real runs

Each sample function of `Millipede.Tests.SelectSamples` is placed and run on the machine, and
Lin runs the same function in lockstep under `frameSetting`. At Lin's entry and after each of
Lin's steps the machine runs to the address of the pattern of Lin's next instruction, and the
check evaluates `Agrees` there on every location the function names and every address below
`0x9000`. This checks the conclusions of `selectEntry`, `selectStep` and `select_call` on every
instruction of the runs, and that the machine reaches the return address after Lin's `ret`, which
`selectReturn` concludes. At each call of a C function it also checks the premise
`CalleesRealise.realiseC`, that Lin's call environment means what `cCallMeaning` gives. Dropping the store of a
register to a spill slot in `moveTo` makes the check fail on four of the samples, and recording
one argument word fewer in the event of `simCalls` makes it fail on `call8`.
-/

@[expose] public section

namespace Millipede.X64.Tests.SelectSim

open Millipede.Tests.SelectSamples
open Millipede.Backend (Placement CodePiece MemView inRange withMachineBlock callSyms)
open Millipede.X64.Tests.SelectExample

/-- The entry of `c_sum8`, which takes eight words, two of them on the stack. -/
def cSum8 : CEntry :=
  { addr := 0x5100, symbol := "c_sum8", arity := 8, buffers := fun _ => { inputs := [], output := none } }

/-- The placement of the lockstep runs, with both C functions. -/
def simPlacement : Placement :=
  { placement with
    symbolAddr := fun sym =>
      if sym == "c_triple" then some 0x5000 else if sym == "c_sum8" then some 0x5100 else none }

/-- Lin's call environment for both C functions: one event answered by the oracle, when the call
passes as many words as the function takes. -/
def simCalls : CallEnv 64 := fun sym world args mem =>
  if (sym == "c_triple" && args.length == 3) || (sym == "c_sum8" && args.length == 8) then
    let outcome := World.callExtern oracle world
      { name := .cfn sym, args := args.map (·.toNat), bytesIn := [] }
    some { results := [BitVec.ofNat 64 outcome.answer.result], mem, world := outcome.world }
  else none

/-- The machine environment of the lockstep runs. -/
def simEnv (bytes : List UInt8) : MachEnv :=
  { env bytes with cEntries := [cTriple, cSum8] }

/-- The assembled code of a sample and its patched bytes. -/
def assembled (fn : Lin.Fn (Lin.Loc Reg)) : Option (AsmOut × List UInt8) :=
  match select fn >>= assemble with
  | .ok asm => (patchedBytes simPlacement asm).map fun bytes => (asm, bytes)
  | .error _ => none

/-- The addresses the caller hides: its stack above the return address. -/
def callerHidden (addr : Nat) : Bool := inRange 0x8000 0x100 addr

/-- The addresses the checks look at. -/
def addrs : List Nat := List.range 0x9000

/-- `Agrees`, evaluated on the locations a function names and the addresses below `0x9000`. -/
def agreesB (fn : Lin.Fn (Lin.Loc Reg)) (frameAt : FrameAt) (lin : Lin.State (Lin.Loc Reg) 64)
    (mach : MachState) : Bool :=
  let ctx := SelCtx.ofFn fn
  let hidden := frameAt.hidden ctx.frame
  (usedLocsOf fn).all (fun loc => !(ctx.live.liveBefore lin.pc).contains (locIndex loc) ||
      mach.spotValue (ctx.spot loc) == some (lin.vals loc)) &&
    mach.regs .rsp == some frameAt.rsp &&
    addrs.all (fun a =>
      (hidden a || mach.mem.bytes a == lin.mem.bytes a) &&
      (!lin.mem.readable a 1 || (mach.mem.readable a 1 && !hidden a)) &&
      (!lin.mem.writable a 1 || mach.mem.writable a 1) &&
      (!callerHidden a || inRange frameAt.low (frameAt.top - frameAt.low) a ||
        mach.mem.bytes a == frameAt.entryBytes a) &&
      (!frameAt.savedArea ctx.frame a || mach.mem.bytes a == frameAt.saved a) &&
      !mach.undef a &&
      (!(leaveFrame lin.mem (frameAt.rsp.toNat + ctx.frame.dataOffset)
          ctx.frame.dataBytes).readable a 1 ||
        !inRange frameAt.low (frameAt.top - frameAt.low) a)) &&
    mach.world == lin.world && mach.exitStatus == none &&
    frameAt.rsp.toNat + ctx.frame.stackBytes == frameAt.top &&
    decide (frameAt.low ≤ frameAt.rsp.toNat) &&
    mach.mem.writable frameAt.low (frameAt.top - frameAt.low) && decide (frameAt.top < 2 ^ 64) &&
    mach.mem.regions == frameAt.entryRegions && frameAt.top % 16 == 0 &&
    (Reg.rbp :: calleeSaved).all (fun r => (mach.regs r).isSome) &&
    calleeSaved.all (fun r => ctx.frame.savedRegs.contains r || mach.regs r == frameAt.entryRegs r)

/-- Run the machine until `rip` is `target`, at most `fuel` steps. -/
def runTo (env : MachEnv) (target : BitVec 64) : Nat → MachState → Option MachState
  | 0, _ => none
  | fuel + 1, state =>
    if state.rip = target then some state else (step env state).bind (runTo env target fuel)

/-- `CalleesRealise.realiseC` at Lin's next instruction: a call of a symbol at a C entry means
in `simCalls` what a call of the entry means. -/
def realiseCAt (fn : Lin.Fn (Lin.Loc Reg)) (env : MachEnv) (lin : Lin.State (Lin.Loc Reg) 64) :
    Bool :=
  match fn.code[lin.pc]? with
  | some (.call sym args _) =>
    match (simPlacement.symbolAddr sym).bind (cEntryAt env) with
    | some entry =>
      realiseCHolds simCalls entry sym lin.world (Lin.Operand.evalList lin.vals args) lin.mem
    | none => true
  | _ => true

/-- Step Lin and the machine in lockstep for at most `fuel` Lin steps, checking `Agrees` after
each and `CalleesRealise.realiseC` at each call, until Lin returns and the machine reaches the
return address. -/
def lockstep (fn : Lin.Fn (Lin.Loc Reg)) (asm : AsmOut) (env : MachEnv) (frameAt : FrameAt)
    (setting : Lin.Setting (Lin.Loc Reg) 64) : Nat → Lin.State (Lin.Loc Reg) 64 → MachState → Bool
  | 0, _, _ => false
  | fuel + 1, lin, mach =>
    agreesB fn frameAt lin mach && realiseCAt fn env lin &&
      match Lin.step setting fn.code lin with
      | some (.running lin') =>
        match runTo env (patternAddr simPlacement asm fn lin'.pc) 400 mach with
        | some mach' => lockstep fn asm env frameAt setting fuel lin' mach'
        | none => false
      | some (.returned _) => (runTo env retAddr 400 mach).isSome
      | none => false

/-- The entry state with the argument words after the sixth on the stack above the return
address. -/
def simEntry (bytes : List UInt8) (args : List (BitVec 64)) : MachState :=
  let state := entryState bytes args
  { state with mem := ((args.drop argRegs.length).zipIdx.foldl (fun mem (arg, i) =>
      mem.writeNat (entryRsp.toNat + 8 * (i + 1)) 8 arg.toNat) state.mem) }

/-- The lockstep check of one sample called with `args`. -/
def simHolds (fn : Lin.Fn (Lin.Loc Reg)) (args : List (BitVec 64)) : Bool :=
  match assembled fn with
  | none => false
  | some (asm, bytes) =>
    let entry := simEntry bytes args
    let frame := Frame.ofFn fn
    let frameAt := FrameAt.ofEntry frame entry entryRsp (stackNeed simPlacement fn) callerHidden
    let setting := frameSetting (simEnv bytes) simCalls fn frameAt (fun _ _ => 0)
    let linStart := fn.entry setting args
      (withMachineBlock (linMem bytes) entry.mem setting.dataAddr frame.dataBytes) []
    match linStart, runTo (simEnv bytes) (patternAddr simPlacement asm fn 0) 100 entry with
    | some lin, some mach => lockstep fn asm (simEnv bytes) frameAt setting 300 lin mach
    | _, _ => false

#guard simHolds add3 [1, 2, 3]
#guard simHolds divrem [100, 7]
#guard simHolds divrem [100, 0]
#guard simHolds shifts [0x1234, 3]
#guard simHolds sum8 [1, 2, 3, 4, 5, 6, 7, 8]
#guard simHolds rotate [1, 2, 3]
#guard simHolds memops [0x3000, 0xDEADBEEF01020304]
#guard simHolds compare [3, 5]
#guard simHolds loop [5]
#guard simHolds imm [77]
#guard simHolds call8 [10]
#guard simHolds callSaved [4, 9]

end Millipede.X64.Tests.SelectSim
