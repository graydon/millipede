module

public import Millipede.Target.X64.SelectCorrect
public import Millipede.Target.X64.Target
public import Millipede.Tests.SelectSamples
meta import Millipede.Target.X64.SelectCorrect
meta import Millipede.Target.X64.Target
meta import Millipede.Tests.SelectSamples

/-!
# `SelectCorrect` on real examples

The premises and the conclusion of `Backend.SelTarget.SelectCorrect` for `X64.target`, which
`select_correct` proves, evaluated on two sample functions: `mp_rotate`, which calls the C function `c_triple` with its arguments in a cycle, and
`mp_memops`, which writes its data block and the memory its pointer argument points at. Each is
selected, assembled and patched, placed in the memory of a machine whose `c_triple` is a C entry
answered by the oracle, and run from an entry under the C convention until it returns. The checks
compare the machine's return with Lin's run of the same function under `linMeaning`, field by
field of `ExitOk`, and check `SpWithin` along the machine's run. Every premise is evaluated:
`CodeIn` for the function's code, each field of `EntryOk` and of `MemView`, and the Lin run of
`linMeaning`. The premise `CalleesRealise` asks of `c_triple`, a symbol at a C entry, that Lin's
call environment means what `cCallMeaning` gives, which the checks evaluate on sample calls. Selecting `mp_memops` with a four-byte store widened to eight bytes, or
`mp_rotate` without the cycle-breaking move, makes a check fail.
-/

@[expose] public section

namespace Millipede.X64.Tests.SelectExample

open Millipede.Tests.SelectSamples
open Millipede.Backend (Placement CodePiece MemView inRange withMachineBlock callSyms)

/-- Where the examples place their code and `c_triple`. -/
def placement : Placement :=
  { codeBase := 0x1000, symbolAddr := fun sym => if sym == "c_triple" then some 0x5000 else none,
    symbolStack := fun _ => 64 }

/-- The oracle: every extern call answers the sum of its argument words plus 1000. -/
def oracle : Oracle := fun _ call => { result := call.args.foldl (· + ·) 1000, bytesOut := [] }

/-- The C entry of `c_triple`, which touches no memory. -/
def cTriple : CEntry :=
  { addr := 0x5000, symbol := "c_triple", arity := 3, buffers := fun _ => { inputs := [], output := none } }

/-- Lin's call environment, matching the C entry: `c_triple` with three argument words is one
event answered by the oracle. -/
def calls : CallEnv 64 := fun sym world args mem =>
  if sym == "c_triple" && args.length == 3 then
    let outcome := World.callExtern oracle world
      { name := .cfn sym, args := args.map (·.toNat), bytesIn := [] }
    some { results := [BitVec.ofNat 64 outcome.answer.result], mem, world := outcome.world }
  else none

/-- The patched bytes of a sample function. -/
def placedBytes (fn : Lin.Fn (Lin.Loc Reg)) : Option (List UInt8) :=
  match select fn >>= assemble with
  | .ok asm => patchedBytes placement asm
  | .error _ => none

/-- The entry `rsp`, so that `rsp + 8` is a multiple of 16. -/
def entryRsp : BitVec 64 := 0x7FF8

/-- The return address. -/
def retAddr : BitVec 64 := 0x9999

/-- The stack region, the code region and the region the pointer argument points into. -/
def stackRegion : Region := { base := 0x7000, size := 0x1100, writable := true }
@[inherit_doc stackRegion] def codeRegion (bytes : List UInt8) : Region :=
  { base := 0x1000, size := bytes.length, writable := false }
@[inherit_doc stackRegion] def heapRegion : Region := { base := 0x3000, size := 16, writable := true }

/-- The machine memory at entry: the code, the return address on the stack, and a heap word. -/
def entryMem (bytes : List UInt8) : Memory :=
  let base : Memory :=
    { bytes := fun a => if 0x1000 ≤ a ∧ a < 0x1000 + bytes.length then bytes.getD (a - 0x1000) 0
        else 0,
      regions := [codeRegion bytes, stackRegion, heapRegion] }
  (base.writeNat entryRsp.toNat 8 retAddr.toNat).writeNat 0x3000 8 0x1122334455667788

/-- The machine environment of the examples. -/
def env (bytes : List UInt8) : MachEnv :=
  { code := [codeRegion bytes], cEntries := [cTriple], syscalls := SyscallSpec.linux, oracle }

/-- The entry state: the arguments in the argument registers, every other register defined. -/
def entryState (bytes : List UInt8) (args : List (BitVec 64)) : MachState :=
  { regs := fun r =>
      if r = .rsp then some entryRsp
      else match argRegs.idxOf? r with
        | some i => some (args.getD i 0)
        | none => some (BitVec.ofNat 64 (0x5000 + r.num)),
    rip := BitVec.ofNat 64 placement.codeBase, flags := Flags.undefined, mem := entryMem bytes,
    world := [] }

/-- Step the machine until `rip` is the return address, at most `fuel` steps. -/
def runToReturn (env : MachEnv) : Nat → MachState → Option MachState
  | 0, _ => none
  | fuel + 1, state =>
    if state.rip = retAddr then some state else (step env state).bind (runToReturn env fuel)

/-- Whether every state up to the return address has `rsp` in `[low, high]`, at most `fuel`
steps, as `SpWithin` asks. -/
def rspWithin (env : MachEnv) (low high : Nat) : Nat → MachState → Bool
  | 0, _ => false
  | fuel + 1, state =>
    (match state.regs .rsp with
     | some rsp => low ≤ rsp.toNat && rsp.toNat ≤ high
     | none => false) &&
      (state.rip = retAddr || ((step env state).map (rspWithin env low high fuel)).getD false)

/-- Lin's view of the entry memory: the machine's bytes, with only the heap accessible. -/
def linMem (bytes : List UInt8) : Memory := { entryMem bytes with regions := [heapRegion] }

/-- Lin's run of a sample function under the setting `linMeaning` uses, with zero junk words. -/
def linRun (fn : Lin.Fn (Lin.Loc Reg)) (bytes : List UInt8) (args : List (BitVec 64)) :
    Option (Lin.Config (Lin.Loc Reg) 64) :=
  let frame := Frame.ofFn fn
  let dataAddr := target.dataAddrAt frame entryRsp
  Lin.Fn.run { oracle, syscalls := SyscallSpec.linux, calls, dataAddr, junk := fun _ _ => 0,
               clobbered := X64.regConv.callClobbers } fn args
    (withMachineBlock (linMem bytes) (entryMem bytes) dataAddr frame.dataBytes) [] 200

/-- The checks of the premises and the conclusion on one sample and its arguments. -/
def exampleHolds (fn : Lin.Fn (Lin.Loc Reg)) (args : List (BitVec 64)) : Bool :=
  match placedBytes fn with
  | none => false
  | some bytes =>
    let entry := entryState bytes args
    let need := target.stackNeed placement fn
    let stackLow := entryRsp.toNat + 8 - need
    let hidden : Nat → Bool := fun a => inRange stackLow need a
    -- premises: the code is placed, the entry is under the C convention, Lin's view is a view
    -- `CodeIn` for the one piece of code, which is `placement.code` once the bytes are known
    let placed := entry.mem.readBytes placement.codeBase bytes.length == bytes &&
      executable (env bytes) placement.codeBase bytes.length &&
      (List.range bytes.length).all (fun i => !entry.mem.writable (placement.codeBase + i) 1) &&
      decide (placement.codeBase + bytes.length < 2 ^ 64)
    -- every field of `EntryOk`; the samples here have no stack arguments
    let entryOk := entry.rip == BitVec.ofNat 64 placement.codeBase && entry.exitStatus == none &&
      entry.regs .rsp == some entryRsp && (entryRsp.toNat + 8) % 16 == 0 &&
      entry.load 8 (Sel.slotMem 0) == some retAddr &&
      (List.range (min argRegs.length args.length)).all (fun i =>
        entry.regs (argRegs.getD i .rax) == args[i]?) &&
      args.length ≤ argRegs.length &&
      (Reg.rbp :: calleeSaved).all (fun r => (entry.regs r).isSome) &&
      need ≤ entryRsp.toNat && entry.mem.writable stackLow need && entryRsp.toNat + 8 < 2 ^ 64
    -- every field of `MemView`
    let view := (List.range 0x9000).all fun a =>
      (hidden a || entry.mem.bytes a == (linMem bytes).bytes a) &&
        (!(linMem bytes).readable a 1 || (entry.mem.readable a 1 && !hidden a)) &&
        (!(linMem bytes).writable a 1 || entry.mem.writable a 1)
    -- the two runs
    match runToReturn (env bytes) 400 entry, linRun fn bytes args with
    | some final, some (.returned out) =>
      let outcome := out.outcome
      placed && entryOk && view && rspWithin (env bytes) stackLow (entryRsp.toNat + 8) 400 entry &&
        final.regs .rsp == some (entryRsp + 8) &&
        ([Reg.rbp] ++ calleeSaved).all (fun r => final.regs r == entry.regs r) &&
        final.regs .rax == outcome.results.head? &&
        final.world == outcome.world &&
        (List.range 0x9000).all (fun a =>
          (hidden a || final.mem.bytes a == outcome.mem.bytes a) && !entry.undef a &&
            !final.undef a && (!outcome.mem.readable a 1 || final.mem.readable a 1) &&
            (!outcome.mem.writable a 1 || final.mem.writable a 1)) &&
        final.mem.regions == entry.mem.regions
    | _, _ => false

-- `calls` only appends to the world it starts from and keeps the regions, as
-- `CalleesRealise.appends` and `keepsRegions` ask.
#guard
  let world := (World.callExtern oracle [] { name := .cfn "c_sum8", args := [7], bytesIn := [] }).world
  ((calls "c_triple" world [1, 2, 3] (linMem [])).map fun out =>
    world.isPrefixOf out.world && out.mem.regions == (linMem []).regions) == some true

/-- Whether two outcomes of a call agree on the result words, the events, the regions and the
bytes below `0x9000`. -/
def outcomeAgrees (one two : CallOutcome 64) : Bool :=
  one.results == two.results && one.world == two.world && one.mem.regions == two.mem.regions &&
    (List.range 0x9000).all fun a => one.mem.bytes a == two.mem.bytes a

/-- `CalleesRealise.realiseC` at one call: when Lin's call environment gives an outcome, the call
of the C entry at the symbol's address gives the same one. -/
def realiseCHolds (calls : CallEnv 64) (entry : CEntry) (sym : String) (world : World)
    (args : List (BitVec 64)) (mem : Memory) : Bool :=
  match calls sym world args mem with
  | some out => match cCallMeaning oracle entry world args mem with
    | some out' => outcomeAgrees out out'
    | none => false
  | none => true

-- `calls` means at `c_triple` what a call of its C entry means, as `CalleesRealise.realiseC`
-- asks, and gives nothing for a call with the wrong number of words.
#guard realiseCHolds calls cTriple "c_triple" [] [1, 2, 3] (linMem [])
#guard realiseCHolds calls cTriple "c_triple" [] [1, 2] (linMem [])
#guard (cEntryAt (env []) 0x5000).map (·.symbol) == some "c_triple"

-- `mp_rotate(1, 2, 3)` returns `c_triple(3, 1, 2)`, which the oracle answers as 1006.
#guard exampleHolds rotate [1, 2, 3]

-- `mp_memops(0x3000, x)` writes the heap and its data block and returns the same word on the
-- machine as in Lin.
#guard exampleHolds memops [0x3000, 0xDEADBEEF01020304]

end Millipede.X64.Tests.SelectExample
