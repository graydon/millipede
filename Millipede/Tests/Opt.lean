module

public import Millipede.Tests.Backend
public import Millipede.Target.A64.Frame
public import Millipede.Target.RV64.Frame
meta import Millipede.Tests.Backend
meta import Millipede.Target.A64.Frame
meta import Millipede.Target.RV64.Frame

/-!
# Tests of the optimiser's passes

Hand-written Lin functions go through the optimiser and `Backend.runFn`, and each test checks
that a pass fires and that the result computes what the source computes, with the helpers of
`Millipede.Tests.Backend`.

The suite catches seeded bugs: the framework refuses code that drops a tick or grows without
leave and falls back to its input when a checker refuses, and a constant folder that subtracts
without wrapping computes a wrong result, which the comparison of runs shows.
-/

@[expose] public section

namespace Millipede.Tests.Opt

open Millipede.Lin
open Millipede.Backend
open Millipede.Tests.Backend

/-! ## The framework -/

-- Code that drops a tick, or grows without leave, is refused; a `tick 0` may replace anything.
#guard !isOk (Opt.checkShape false [.tick 1, .ret []] [.tick 0, .ret []])
#guard !isOk (Opt.checkShape false [.ret []] [.tick 0, .ret []])
#guard isOk (Opt.checkShape true [.ret []] [.tick 0, .ret []])
#guard isOk (Opt.checkShape false [.jnz (s 0) 1, .tick 2, .label 1, .ret []]
  [.tick 0, .tick 2, .label 1, .ret []])

/-- A validated pass whose checker refuses everything. -/
def refusing : Opt.Pass 64 where
  name := "refusing"
  run := fun _ => []
  trust := .validated (fun _ _ => .error "refused") fun _ _ h => nomatch h

-- A refused pass leaves the function as it was, and the report says why.
#guard (Opt.optimise [refusing] addFn).code.length == addFn.code.length
#guard Opt.report [refusing] addFn == ["refusing refused: refused"]

/-! ## Constant folding -/

/-- The folded code of a function after the branch pass. -/
def folded (fn : Fn Nat) : List (Instr Nat) := ConstFold.foldCode 64 (branchFn fn).code

/-- `last(a)` reads byte `len - 1` of a buffer of the constant length 32 after checking the index,
as `k[keyLen - 1]` does: the index and the check fold, and the check's jump is gone. -/
def lastFn : Fn Nat := mkFn "last" [0] 1
  [.mov 1 (im 32), .bin 2 .sub (s 1) (im 1), .bin 3 .ult (s 2) (s 1), .jnz (s 3) 1, .tick 5,
   .ret [im 0], .label 1, .bin 4 .add (s 0) (s 2), .ret [s 4]]

#guard folded lastFn == [.mov 1 (im 32), .mov 2 (im 31), .mov 3 (im 1), .jmp 1, .tick 5,
  .ret [im 0], .label 1, .bin 4 .add (s 0) (im 31), .ret [s 4]]
#guard agrees lastFn [[0], [10]]

/-- Subtraction wraps, and a signed division reads its operands as negative. -/
def wrapFn : Fn Nat := mkFn "wrap" [] 2
  [.mov 1 (im 0), .bin 2 .sub (s 1) (im 7), .bin 3 .sdiv (s 2) (im 2), .ret [s 2, s 3]]

#guard folded wrapFn == [.mov 1 (im 0), .mov 2 (im (2 ^ 64 - 7)), .mov 3 (im (2 ^ 64 - 3)),
  .ret [s 2, s 3]]
#guard agrees wrapFn [[]]

/-- A jump on a known false comparison becomes `tick 0`, and the ticks of both paths stay. -/
def neverFn : Fn Nat := mkFn "never" [0] 1
  [.mov 1 (im 3), .jcmp .ugt (s 1) (im 4) 1, .tick 1, .ret [s 0], .label 1, .tick 2, .ret [im 0]]

#guard folded neverFn == [.mov 1 (im 3), .tick 0, .tick 1, .ret [s 0], .label 1, .tick 2,
  .ret [im 0]]
#guard agrees neverFn [[7]]

/-- Both arms of a branch set slot 1 to 4, so after they join it is known to be 4, while slot 2,
set to different constants, is not known. -/
def joinFn : Fn Nat := mkFn "join" [0] 1
  [.jnz (s 0) 1, .mov 1 (im 4), .mov 2 (im 5), .jmp 2, .label 1, .mov 1 (im 4), .mov 2 (im 6),
   .label 2, .bin 3 .add (s 1) (s 2), .ret [s 3]]

#guard folded joinFn == joinFn.code.set 8 (.bin 3 .add (im 4) (s 2))
#guard agrees joinFn [[0], [1]]

-- Facts at a label a later jump reaches, the head of a loop, are none, and facts end at a call.
#guard folded sumFn == (branchFn sumFn).code
#guard folded acrossFn == acrossFn.code
#guard agrees sumFn [[0], [1], [10]]

-- Seeded bug: facts at a label that a jump to it does not have are refused by the check.
#guard ConstFold.hintsOk 64 (ConstFold.guess 64 joinFn.code) joinFn.code
#guard !ConstFold.hintsOk 64 (fun l => if l = 2 then [(2, 5)] else []) joinFn.code

/-- `0 - 1`, which wraps to the largest word. -/
def minusOneFn : Fn Nat := mkFn "minusOne" [] 1 [.bin 1 .sub (im 0) (im 1), .ret [s 1]]

/-- Seeded bug: a folder that subtracts numbers without wrapping, so `0 - 1` is `0`. -/
def unwrapped (code : List (Instr Nat)) : List (Instr Nat) :=
  code.map fun
    | .bin dst .sub (.imm 0) (.imm _) => .mov dst (im 0)
    | instr => instr

#guard runSrc { minusOneFn with code := folded minusOneFn } [] == runSrc minusOneFn []
#guard runSrc { minusOneFn with code := unwrapped minusOneFn.code } [] != runSrc minusOneFn []

/-! ## Target-gated indexed addressing -/

/-- A function that computes `base + index * 8` and loads through it. -/
def idxLoadFn : Fn Nat := mkFn "idxLoad" [0, 1] 1
  [.bin 2 .mul (s 1) (im 8), .bin 3 .add (s 0) (s 2), .load 4 .w8 (s 3) 0, .ret [s 4]]

-- `Backend.passes` runs `fuseIndexPass` on x86-64, drops the dead address computation in
-- allocation, and skips `fuseIndexPass` on AArch64 and RISC-V.
#guard ((Opt.optimise (passes X64.regConv 64) idxLoadFn).code.any fun
  | .loadIdx .. => true | _ => false)
#guard !((Opt.optimise (passes A64.regConv 64) idxLoadFn).code.any fun
  | .loadIdx .. => true | _ => false)
#guard !((Opt.optimise (passes RV64.regConv 64) idxLoadFn).code.any fun
  | .loadIdx .. => true | _ => false)
#guard (backend idxLoadFn).code.any fun | .loadIdx .. => true | _ => false
#guard !(backend idxLoadFn).code.any fun | .bin .. => true | _ => false
#guard (optReport X64.regConv 64 idxLoadFn).length == 6
#guard (optReport RV64.regConv 64 idxLoadFn).length == 5

/-- Constant folding forgets a slot overwritten by `loadIdx` and substitutes small constants in
its operands. -/
def foldIdxFn : Fn Nat := mkFn "foldIdx" [0, 1] 1
  [.mov 2 (im 3), .mov 4 (im 5), .loadIdx 2 .w8 (s 0) (s 4) 3 0, .bin 3 .add (s 2) (im 1),
   .ret [s 3]]

#guard folded foldIdxFn ==
  [.mov 2 (im 3), .mov 4 (im 5), .loadIdx 2 .w8 (s 0) (im 5) 3 0, .bin 3 .add (s 2) (im 1),
   .ret [s 3]]

/-! ## Loop unrolling -/

/-- Return the result words and charged tick cost of running a Lin function on slots. -/
def runSrcCost (fn : Fn Nat) (args : List Nat) : Option (List Nat × Nat) :=
  match fn.run srcSetting (args.map (BitVec.ofNat 64)) emptyMem [] 10000 with
  | some (.returned out) => some (out.outcome.results.map BitVec.toNat, out.cost)
  | _ => none

/-- Return the result words and charged tick cost of running a compiled Lin function. -/
def runDstCost (fn : Fn (Loc X64.Reg)) (args : List Nat) : Option (List Nat × Nat) :=
  match fn.run dstSetting (args.map (BitVec.ofNat 64)) emptyMem [] 10000 with
  | some (.returned out) => some (out.outcome.results.map BitVec.toNat, out.cost)
  | _ => none

/-- Build a constant-bound `for` loop in the shape lowered by `Linearize` and `Branch`, with optional
early exit to `lExit` or continue to `lCont` inside `body`. -/
def mkForLoop (bound? : Option Nat) (counter test lo hi lHead lThen lExit : Nat)
    (lAfter? : Option Nat := some (lThen + 1)) (body : List (Instr Nat)) : List (Instr Nat) :=
  (match bound? with | some b => [.mov b (im hi)] | none => []) ++
  [.mov counter (im lo), .label lHead, .bin test .ult (s counter) (match bound? with | some b => s b | none => im hi),
   .jcmp .ult (s counter) (match bound? with | some b => s b | none => im hi) lThen, .jmp lExit] ++
  (match lAfter? with | some la => [.jmp la, .label lThen, .label la] | none => [.label lThen]) ++
  body ++ [.bin counter .add (s counter) (im 1), .jmp lHead]

/-- A 4-iteration `for` loop summing `acc += i + x` with a dynamic `continue` and a `tick 3`
inside the loop. -/
def unrollSumFn : Fn Nat := mkFn "unrollSum" [0] 1 <|
  [.mov 1 (im 0)] ++
  mkForLoop (some 10) 2 3 0 4 0 1 2 (some 3)
    [.tick 3, .jcmp .eq (s 2) (im 1) 4, .bin 1 .add (s 1) (s 2), .bin 1 .add (s 1) (s 0), .label 4] ++
  [.label 2, .ret [s 1]]

-- `Unroll` fires on `unrollSumFn`, passes validation, preserves results and exact tick cost (4 * 3 = 12),
-- and lets later passes eliminate the loop control flow.
#guard Unroll.unrollCode 64 unrollSumFn.code != unrollSumFn.code
#guard Opt.ticksOf (Unroll.unrollCode 64 unrollSumFn.code) == [3, 3, 3, 3]
#guard isOk (Unroll.checkUnroll 64 unrollSumFn (Unroll.unrollCode 64 unrollSumFn.code))
#guard isOk ((Unroll.pass 64).result unrollSumFn)
#guard runSrcCost unrollSumFn [5] == some ([20], 12)
#guard runSrcCost ((Unroll.pass 64).apply unrollSumFn) [5] == runSrcCost unrollSumFn [5]
#guard agrees unrollSumFn [[0], [5], [100]]
#guard runDstCost (backend unrollSumFn) [5] == runSrcCost unrollSumFn [5]
#guard !(Opt.optimise (passes X64.regConv 64) unrollSumFn).code.any fun
  | .jcmp .ult .. => true | _ => false

/-- A `wordLoop`-shaped loop (`bound = none`) with nonzero start `lo = 2` and `hi = 5`. -/
def wordRangeFn : Fn Nat := mkFn "wordRange" [0] 1 <|
  [.mov 1 (s 0)] ++
  mkForLoop none 2 3 2 5 10 11 12 none
    [.tick 5, .bin 1 .add (s 1) (s 2)] ++
  [.label 12, .ret [s 1]]

#guard isOk (Unroll.checkUnroll 64 wordRangeFn (Unroll.unrollCode 64 wordRangeFn.code))
#guard runSrcCost wordRangeFn [10] == some ([19], 15)
#guard runSrcCost ((Unroll.pass 64).apply wordRangeFn) [10] == some ([19], 15)
#guard agrees wordRangeFn [[0], [10]]
#guard runDstCost (backend wordRangeFn) [10] == some ([19], 15)
#guard !(Opt.optimise (passes X64.regConv 64) wordRangeFn).code.any fun
  | .jmp _ | .jcmp .. => true | _ => false

/-- A 0-trip constant loop unrolls to zero iterations and keeps zero tick cost. -/
def zeroTripFn : Fn Nat := mkFn "zeroTrip" [0] 1 <|
  [.mov 1 (s 0)] ++
  mkForLoop (some 10) 2 3 4 2 0 1 2 (some 3) [.tick 7, .bin 1 .add (s 1) (im 99)] ++
  [.label 2, .ret [s 1]]

#guard (Unroll.unrollCode 64 zeroTripFn.code).length < zeroTripFn.code.length
#guard isOk (Unroll.checkUnroll 64 zeroTripFn (Unroll.unrollCode 64 zeroTripFn.code))
#guard runSrcCost ((Unroll.pass 64).apply zeroTripFn) [42] == some ([42], 0)
#guard runDstCost (backend zeroTripFn) [42] == some ([42], 0)

/-- Loops over the trip-count cap (`17 > 16`) or body non-tick cap (`65 > 64`) are left unchanged. -/
def tooManyItersFn : Fn Nat := mkFn "tooManyIters" [0] 1 <|
  [.mov 1 (im 0)] ++
  mkForLoop (some 10) 2 3 0 17 0 1 2 none [.bin 1 .add (s 1) (s 2)] ++
  [.label 2, .ret [s 1]]

def hugeBodyFn : Fn Nat := mkFn "hugeBody" [0] 1 <|
  [.mov 1 (im 0)] ++
  mkForLoop (some 10) 2 3 0 2 0 1 2 none (List.replicate 65 (.bin 1 .add (s 1) (im 1))) ++
  [.label 2, .ret [s 1]]

#guard Unroll.unrollCode 64 tooManyItersFn.code == tooManyItersFn.code
#guard Unroll.unrollCode 64 hugeBodyFn.code == hugeBodyFn.code

/-- `maxGrowth` rejects a pass that exceeds `1024` added instructions, while `Unroll.unrollCode`
keeps cumulative expansion across loops within `maxTotalGrowth`. -/
def unrollOverCapPass : Opt.Pass 64 :=
  { Unroll.pass 64 with maxGrowth := some 4 }

def threeLoopsFn : Fn Nat :=
  let body := List.replicate 30 (.bin 1 .add (s 1) (im 1))
  mkFn "threeLoops" [0] 1 <|
    [.mov 1 (s 0)] ++
    mkForLoop (some 10) 2 3 0 16 0 1 2 none body ++ [.label 2] ++
    mkForLoop (some 11) 4 5 0 16 10 11 12 none body ++ [.label 12] ++
    mkForLoop (some 12) 6 7 0 16 20 21 22 none body ++ [.label 22, .ret [s 1]]

#guard (Unroll.unrollCode 64 threeLoopsFn.code).length ≤ threeLoopsFn.code.length + Unroll.maxTotalGrowth
#guard isOk (Unroll.checkUnroll 64 threeLoopsFn (Unroll.unrollCode 64 threeLoopsFn.code))
#guard !isOk (unrollOverCapPass.result unrollSumFn)
#guard !isOk (Opt.checkPassShape true false (some Unroll.maxTotalGrowth)
  unrollSumFn.code (unrollSumFn.code ++ List.replicate (Unroll.maxTotalGrowth + 1) (.tick 0)))

-- Seeded bugs: skipping the last iteration, passing a wrong counter immediate, clashing labels,
-- or writing the loop counter inside the body are all refused by `checkUnroll`.
def unrollBugShort : List (Instr Nat) :=
  let good := Unroll.unrollCode 64 unrollSumFn.code
  good.dropLast.dropLast ++ [.ret [s 1]]

def unrollBugBadIter : List (Instr Nat) :=
  (Unroll.unrollCode 64 unrollSumFn.code).map fun
    | .mov 2 (.imm 3) => .mov 2 (im 9)
    | i => i

def unrollMutateCounterFn : Fn Nat := mkFn "mutateCtr" [0] 1 <|
  [.mov 1 (s 0)] ++
  mkForLoop (some 10) 2 3 0 3 0 1 2 none [.mov 2 (im 2)] ++
  [.label 2, .ret [s 1]]

#guard !isOk (Unroll.checkUnroll 64 unrollSumFn unrollBugShort)
#guard !isOk (Unroll.checkUnroll 64 unrollSumFn unrollBugBadIter)
#guard runSrcCost { unrollSumFn with code := unrollBugBadIter } [5] != runSrcCost unrollSumFn [5]
#guard Unroll.unrollCode 64 unrollMutateCounterFn.code == unrollMutateCounterFn.code
#guard !isOk (Unroll.checkUnroll 64 unrollMutateCounterFn
  (unrollMutateCounterFn.code.drop 1))

end Millipede.Tests.Opt
