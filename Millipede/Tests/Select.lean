module

public import Millipede.Target.X64.Select
public import Millipede.Target.X64.SelRun
public import Millipede.Compile.Syscall
public import Millipede.Tests.SelectSamples
meta import Millipede.Target.X64.Select
meta import Millipede.Target.X64.SelRun
meta import Millipede.Compile.Syscall
meta import Millipede.Tests.SelectSamples

/-!
# Tests of instruction selection

The checks below run the patterns of the selector in the machine model with `runAll` and compare
the result with the meaning Lin gives: every binary operation over every combination of
registers, spill slots and immediates as destination and operands, aliasing included, and the
parallel moves of every permutation of a set of spots. They also check the frame layout of the
samples and the refusals of the selector. `scripts/test-select.sh` runs the selected samples
natively. Turning `sub` into `add` in `selectAlu`, or dropping the move that breaks a cycle
in `parallelMoveGo`, makes `binOpsAgree` or `parallelMovesAgree` fail.
-/

@[expose] public section

namespace Millipede.X64.Tests.Select

open Millipede.Lin (Loc)
open Millipede.Flat (BinOp)
open Millipede.Tests.SelectSamples

/-- The address `rsp` holds in the test states. -/
def testRsp : Nat := 0x10000

/-- The value every register starts with in the test states, distinct per register. -/
def regStart (r : Reg) : BitVec 64 := BitVec.ofNat 64 (0x1000 + 0x1111 * r.num)

/-- A frame with save slots and two spill slots, as a function that divides has. -/
def testFrame : Frame :=
  { savedRegs := [], outArgWords := 0, saveSlots := saveOrder.length, spillSlots := 2,
    dataBytes := 0 }

/-- A machine state with every register defined, `rsp` at `testRsp`, and a writable stack whose
two spill slots hold given words. -/
def testState (slot0 slot1 : Nat) : MachState :=
  let stack : Region := { base := testRsp - 0x100, size := 0x200, writable := true }
  let mem : Memory := { bytes := (fun _ => 0), regions := [stack] }
  let mem := (mem.writeNat (testRsp + testFrame.spillOffset 0) 8 slot0).writeNat
    (testRsp + testFrame.spillOffset 1) 8 slot1
  { regs := fun r => if r = .rsp then some (BitVec.ofNat 64 testRsp) else some (regStart r),
    rip := 0, flags := Flags.undefined, mem, world := [] }

/-- A selection context over `testFrame` whose liveness has every register live after the
instruction at index 0, so every pattern gives back what it borrows. -/
def liveCtx : SelCtx :=
  { name := "test", frame := testFrame, freshBase := 100,
    live := { code := [.tick 0, .tick 0],
              before := [[], (List.range 16) ++ [16, 17]] } }

/-- The same context with nothing live after the instruction. -/
def deadCtx : SelCtx := { liveCtx with live := { code := [.tick 0], before := [[]] } }

/-- The spots of the tests: registers that patterns borrow and that they do not, and the two
spill slots. -/
def testSpots : List Spot :=
  [.reg .rax, .reg .rcx, .reg .rdx, .reg .rbx, .reg .rdi] ++
    [.mem (testFrame.spillMem 0), .mem (testFrame.spillMem 1)]

/-- The sources of the tests: every test spot, and immediates at the edges of each encoding. -/
def testSrcs : List Src :=
  testSpots.map .loc ++
    [0, 1, 65, 0xFFFFFFFF, 2 ^ 63, 2 ^ 64 - 1].map .imm

/-- The words the spill slots start with. -/
def slotStarts : List (Nat × Nat) := [(5, 3), (2 ^ 64 - 2, 64)]

/-- Every binary operation of Lin. -/
def allBinOps : List BinOp :=
  [.add, .sub, .mul, .udiv, .urem, .band, .bor, .bxor, .shl, .shr, .eq, .ne, .ult, .ule]

/-- Whether the pattern of `dst := lhs op rhs` run from `start` leaves in `dst` what Lin's
`BinOp.eval` gives, and, under `liveCtx`, leaves every other test spot as it was. -/
def binOpAgrees (ctx : SelCtx) (start : MachState) (op : BinOp) (dst : Spot) (lhs rhs : Src) :
    Bool :=
  match start.srcValue lhs, start.srcValue rhs,
      runAll (selectBin ctx 0 dst op lhs rhs) start with
  | some lhsValue, some rhsValue, some final =>
    final.spotValue dst == some (op.eval lhsValue rhsValue) &&
      (ctx.live.before.length == 1 ||
        testSpots.all fun spot => spot == dst || final.spotValue spot == start.spotValue spot) &&
      final.regs .rsp == start.regs .rsp
  | _, _, _ => false

/-- Every binary operation over every combination of test destinations and sources, with every
starting slot contents, with everything live and with nothing live. -/
def binOpsAgree : Bool :=
  [liveCtx, deadCtx].all fun ctx => slotStarts.all fun (slot0, slot1) =>
    let start := testState slot0 slot1
    allBinOps.all fun op => testSpots.all fun dst => testSrcs.all fun lhs =>
      testSrcs.all fun rhs => binOpAgrees ctx start op dst lhs rhs

#guard binOpsAgree

/-- Whether the parallel move of `srcs` into `dsts`, through `r10` and `r11`, leaves each
destination holding the starting value of its source. -/
def parallelMoveAgrees (dsts : List Spot) (srcs : List Src) : Bool :=
  let start := testState 0xAAAA 0xBBBB
  match parallelMove .r10 .r11 ((dsts.zip srcs).map fun (dst, src) => { dst, src }) with
  | .error _ => false
  | .ok code =>
    match runAll code start with
    | none => false
    | some final => (dsts.zip srcs).all fun (dst, src) =>
        final.spotValue dst == start.srcValue src

/-- The spots that the parallel move tests permute. -/
def moveSpots : List Spot :=
  [.reg .rdi, .reg .rsi, .reg .rdx, .mem (testFrame.spillMem 0), .mem (testFrame.spillMem 1)]

/-- Every permutation of a list. -/
def permutations {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: rest => (permutations rest).flatMap fun perm =>
      (List.range (perm.length + 1)).map fun i => perm.take i ++ a :: perm.drop i

/-- Every permutation of the move spots, as a move of each spot to its image, and the same with
one source replaced by an immediate or by a repeated source. -/
def parallelMovesAgree : Bool :=
  (permutations moveSpots).all fun perm =>
    let srcs : List Src := perm.map .loc
    parallelMoveAgrees moveSpots srcs &&
      parallelMoveAgrees moveSpots (srcs.set 0 (.imm 77)) &&
      parallelMoveAgrees moveSpots (srcs.set 1 (srcs.getD 0 (.imm 0)))

#guard parallelMovesAgree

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

end Millipede.X64.Tests.Select
