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

-- `Backend.passes` runs `fuseIndexPass` on x86-64 and AArch64, drops the dead address
-- computation in allocation, and skips `fuseIndexPass` on RISC-V, which runs strength reduction.
#guard ((Opt.optimise (passes X64.regConv 64) idxLoadFn).code.any fun
  | .loadIdx .. => true | _ => false)
#guard ((Opt.optimise (passes A64.regConv 64) idxLoadFn).code.any fun
  | .loadIdx .. => true | _ => false)
#guard !((Opt.optimise (passes RV64.regConv 64) idxLoadFn).code.any fun
  | .loadIdx .. => true | _ => false)
#guard (backend idxLoadFn).code.any fun | .loadIdx .. => true | _ => false
#guard !(backend idxLoadFn).code.any fun | .bin .. => true | _ => false
#guard (optReport X64.regConv 64 idxLoadFn).length == 4
#guard (optReport A64.regConv 64 idxLoadFn).length == 4
#guard (optReport RV64.regConv 64 idxLoadFn).length == 4

/-- A function that computes `base + index * 8` and stores through it. -/
def idxStoreFn : Fn Nat := mkFn "idxStore" [0, 1, 2] 0
  [.bin 3 .mul (s 1) (im 8), .bin 4 .add (s 0) (s 3), .store .w8 (s 4) 0 (s 2), .ret []]

#guard ((Opt.optimise (passes X64.regConv 64) idxStoreFn).code.any fun
  | .storeIdx .. => true | _ => false)
#guard ((Opt.optimise (passes A64.regConv 64) idxStoreFn).code.any fun
  | .storeIdx .. => true | _ => false)
#guard !((Opt.optimise (passes RV64.regConv 64) idxStoreFn).code.any fun
  | .storeIdx .. => true | _ => false)
#guard (backend idxStoreFn).code.any fun | .storeIdx .. => true | _ => false
#guard !(backend idxStoreFn).code.any fun | .bin .. => true | _ => false

/-- Constant folding forgets a slot overwritten by `loadIdx` and substitutes small constants in
its operands. -/
def foldIdxFn : Fn Nat := mkFn "foldIdx" [0, 1] 1
  [.mov 2 (im 3), .mov 4 (im 5), .loadIdx 2 .w8 (s 0) (s 4) 3 0, .bin 3 .add (s 2) (im 1),
   .ret [s 3]]

#guard folded foldIdxFn ==
  [.mov 2 (im 3), .mov 4 (im 5), .loadIdx 2 .w8 (s 0) (im 5) 3 0, .bin 3 .add (s 2) (im 1),
   .ret [s 3]]

/-! ## Strength reduction -/

/-- `addrs(base, n)` sums the addresses `base + i * 8` for `i` below `n`, computed in the loop
as an index into an array of words is. -/
def addrsFn : Fn Nat := mkFn "addrs" [0, 1] 1
  [.mov 2 (im 0), .mov 3 (im 0), .label 1, .jcmp .uge (s 3) (s 1) 0, .tick 1,
   .bin 4 .mul (s 3) (im 8), .bin 5 .add (s 0) (s 4), .bin 2 .add (s 2) (s 5),
   .bin 3 .add (s 3) (im 1), .jmp 1, .label 0, .ret [s 2]]

/-- The address is computed before the loop and stepped by 8 before each step of the index, and
the multiply and add in the loop are gone. -/
def addrsReduced : List (Instr Nat) :=
  [.mov 2 (im 0), .mov 3 (im 0), .bin 5 .mul (s 3) (im 8), .bin 5 .add (s 0) (s 5), .label 1,
   .jcmp .uge (s 3) (s 1) 0, .tick 1, .tick 0, .tick 0, .bin 2 .add (s 2) (s 5),
   .bin 5 .add (s 5) (im 8), .bin 3 .add (s 3) (im 1), .jmp 1, .label 0, .ret [s 2]]

#guard Strength.reduceCode addrsFn.code == addrsReduced
#guard isOk (Strength.check addrsFn addrsReduced)
#guard [[1000, 0], [1000, 5], [2 ^ 64 - 8, 3]].all fun args =>
  (runSrc addrsFn args).isSome && runSrc { addrsFn with code := addrsReduced } args == runSrc addrsFn args
-- Not on x86-64 and AArch64, whose selection reads indexed loads and stores, and on RISC-V, which does not.
#guard (Opt.optimise (passes X64.regConv 64) addrsFn).code.contains (.bin 4 .mul (s 3) (im 8))
#guard (Opt.optimise (passes A64.regConv 64) addrsFn).code.contains (.bin 4 .mul (s 3) (im 8))
#guard !(Opt.optimise (passes RV64.regConv 64) addrsFn).code.contains (.bin 4 .mul (s 3) (im 8))

-- Seeded bugs: a step by the wrong amount, and a loop without the address computed before it,
-- are refused by the checker, and each computes a wrong sum.
def addrsWrongStep : List (Instr Nat) := addrsReduced.set 10 (.bin 5 .add (s 5) (im 4))
def addrsNoInit : List (Instr Nat) := (addrsReduced.eraseIdx 2).eraseIdx 2
#guard !isOk (Strength.check addrsFn addrsWrongStep)
#guard !isOk (Strength.check addrsFn addrsNoInit)
#guard runSrc { addrsFn with code := addrsWrongStep } [1000, 5] != runSrc addrsFn [1000, 5]

/-- `addrsIdx` combines strength reduction with `loadIdx` and `storeIdx` in the same loop. -/
def addrsIdxFn : Fn Nat := mkFn "addrsIdx" [0, 1] 1
  [.mov 2 (im 0), .mov 3 (im 0), .label 1, .jcmp .uge (s 3) (s 1) 0, .tick 1,
   .bin 4 .mul (s 3) (im 8), .bin 5 .add (s 0) (s 4), .loadIdx 6 .w8 (s 0) (s 3) 3 0,
   .storeIdx .w8 (s 0) (s 3) 3 0 (s 6), .bin 2 .add (s 2) (s 5), .bin 2 .add (s 2) (s 6),
   .bin 3 .add (s 3) (im 1), .jmp 1, .label 0, .ret [s 2]]

#guard isOk (Strength.check addrsIdxFn (Strength.reduceCode addrsIdxFn.code))
#guard Strength.reduceCode addrsIdxFn.code != addrsIdxFn.code

end Millipede.Tests.Opt
