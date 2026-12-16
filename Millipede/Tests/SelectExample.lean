module

public import Millipede.Target.X64.SelectCorrect
public import Millipede.Target.X64.Target
public import Millipede.Tests.SelectSamples
meta import Millipede.Target.X64.SelectCorrect
meta import Millipede.Target.X64.Target
meta import Millipede.Tests.SelectSamples
public import Millipede.Target.X64.Select
public import Millipede.Compile.Syscall
meta import Millipede.Target.X64.Select
meta import Millipede.Compile.Syscall
public import Millipede.Backend.Os
public import Millipede.Target.X64.Kit
meta import Millipede.Backend.Os
meta import Millipede.Target.X64.Kit

@[expose] public section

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


/-! ### Select -/

/-!
# Tests of instruction selection

The checks below cover what `select_correct` does not: the frame layout of the samples, that the
selector and the assembler accept every sample, and the refusals of the selector, each with the
construct its message names. `scripts/test-select.sh` runs the selected samples natively.
Accepting a parameter in a reserved register in `select` makes the first refusal check fail.
-/


namespace Millipede.X64.Tests.Select

open Millipede.Lin (Loc)
open Millipede.Tests.SelectSamples

-- The frames of the samples keep `rsp` 16-byte aligned at calls and the data block aligned.
#guard sampleModule.fns.all fun fn =>
  let frame := Frame.ofFn fn
  frame.stackBytes % 16 == 0 && frame.dataOffset % 16 == 0

-- `mp_add3` saves `rbx` and has a spill slot: the frame is 48 bytes from the return address
-- down.
#guard (Frame.ofFn add3).stackBytes == 48 && (Frame.ofFn add3).savedRegs == [.rbx]

-- `mp_call8` passes two words on the stack.
#guard (Frame.ofFn call8).outArgWords == 2

-- Every sample selects and assembles.
#guard sampleModule.fns.all fun fn => (select fn >>= assemble).toBool

-- The sample module emits an object with one symbol per function and extern, and one
-- relocation per call.
#guard match emitModule sampleModule with
  | .ok obj => obj.symbols.length == 14 && obj.relocs.length == 4
  | .error _ => false

/-- Whether a selection is refused with a message that contains `text`. -/
def refusedWith (result : Except String (List Instr)) (text : String) : Bool :=
  match result with
  | .error message => (message.splitOn text).length > 1
  | .ok _ => false

-- A location in a scratch register is refused.
#guard refusedWith (select { add3 with params := [.reg .r11, .reg .rax, .stack 0] }) "reserved"

-- A spill slot beyond the frame's is refused.
#guard refusedWith (select { add3 with stackSlots := 0 }) "outside the spill slots"

-- Three result words are refused.
#guard refusedWith (select { add3 with results := 3 }) "result words"

-- A caller-saved register live across a call is refused.
#guard refusedWith
  (select { callSaved with code := [.call "f" [] [], .ret [.loc (.reg .rsi)]],
                           params := [.reg .rsi, .reg .r13] })
  "destroys"

-- A location read before it is written, other than a parameter, is refused.
#guard refusedWith (select { add3 with code := [.ret [.loc (.reg .rcx)]] }) "live at entry"

-- A call of an undeclared symbol is refused when the module is emitted.
#guard match emitModule { sampleModule with externs := ["c_sum8"] } with
  | .error message => (message.splitOn "neither defined nor").length > 1
  | .ok _ => false

-- An indexed store of a register word takes one store instruction; an immediate takes `lea` first.
#guard (Sel.selectStoreIdx (Sel.kit.ctxOf add3) .w8 (.loc (.reg .rdi)) (.loc (.reg .rsi)) 3 8
    (.loc (.reg .rax))).toOption ==
  some [.store64 { base := .rdi, disp := 8, index := some (.rsi, 3) } .rax]
#guard (Sel.selectStoreIdx (Sel.kit.ctxOf add3) .w8 (.loc (.reg .rdi)) (.loc (.reg .rsi)) 3 8
    (.imm 7)).toOption ==
  some [.lea .r11 { base := .rdi, disp := 0, index := some (.rsi, 3) },
        .movRI .r10 7, .store64 { base := .r11, disp := 8 } .r10]

end Millipede.X64.Tests.Select


/-! ### BulkSyscall -/

/-!
# The system calls that move buffers

`SyscallSpec.linuxAgrees` accepts a system call's signature exactly when its byte slices are the
buffers `linuxBufferSlots` lists for the call's number, each exclusive where the call writes it.
The guards accept `read` with an exclusive slice, `write`, `bind` and `sendto` with shared ones,
and `close` and `exit` with none, and refuse `read` with a shared slice, `write` with an exclusive
one, `sendto` with its address before its data, and a slice passed to `exit` or to a call the
table does not list. Making `linuxAgrees` accept any signature of a listed call fails the guards
of refusal.

x86-64 passes a system call's fourth argument in the scratch register `r10`, which a parallel
move refuses. The guards select the setup of `sendto` with its six arguments in the registers of
the C convention, which must succeed and end with the copy from `rcx` into `r10`. Selecting the
setup as one parallel move into `r10` makes the first guard fail.
-/


namespace Millipede.Tests.BulkSyscall

open Millipede.Core

/-- A word, a shared byte slice and an exclusive one. -/
def word : Ty := .scalar .u64
def shared : Ty := .slice false (.scalar .u8)
def exclusive : Ty := .slice true (.scalar .u8)

/-- Whether the signature with parameters `params` agrees with the model of system call
`number` at the width of 64 bits. -/
def agrees (number : Nat) (params : List Ty) : Bool :=
  SyscallSpec.linuxAgrees .w64 number { params, result := .scalar .usize }

#guard agrees 0 [word, exclusive]
#guard agrees 1 [word, shared]
#guard agrees 49 [word, shared]
#guard agrees 44 [word, shared, word, shared]
#guard agrees 3 [word]
#guard agrees 60 [word]
#guard !agrees 0 [word, shared]
#guard !agrees 1 [word, exclusive]
#guard !agrees 44 [word, word, shared, shared]
#guard !agrees 60 [shared]
#guard !agrees 257 [word, shared, word, word]

open Millipede.X64 Millipede.X64.Sel
open Millipede.Lin (Loc)

/-- A function that makes the system call `sendto` with its six arguments where it receives them,
in the argument registers of the C convention. -/
def send : Lin.Fn (Loc Reg) :=
  { name := "send", params := [.reg .rdi, .reg .rsi, .reg .rdx, .reg .rcx, .reg .r8, .reg .r9],
    results := 1, dataBytes := 0, stackSlots := 0,
    code := [.syscall [.imm 44, .loc (.reg .rdi), .loc (.reg .rsi), .loc (.reg .rdx),
      .loc (.reg .rcx), .loc (.reg .r8), .loc (.reg .r9)] (.reg .rax), .ret [.loc (.reg .rax)]] }

/-- The sources of the system call of `send`. -/
def sendArgs : List Src :=
  [.imm 44, .loc (.reg .rdi), .loc (.reg .rsi), .loc (.reg .rdx), .loc (.reg .rcx),
    .loc (.reg .r8), .loc (.reg .r9)]

#guard match syscallSetup (kit.ctxOf send) sendArgs with
  | .ok code => code.getLast? == some (.movRR .r10 .rcx)
  | .error _ => false

end Millipede.Tests.BulkSyscall
