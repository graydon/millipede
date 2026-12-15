module

public import Millipede.Tests.Backend
meta import Millipede.Tests.Backend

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
def folded (fn : Fn Nat) : List (Instr Nat) := ConstFold.foldCode (branchFn fn).code

/-- `last(a)` reads byte `len - 1` of a buffer of the constant length 32 after checking the index,
as `k[keyLen - 1]` does: the index folds and reaches the label the check jumps to. The check
compares different numbers, whose order depends on the width, so it stays. -/
def lastFn : Fn Nat := mkFn "last" [0] 1
  [.mov 1 (im 32), .bin 2 .sub (s 1) (im 1), .bin 3 .ult (s 2) (s 1), .jnz (s 3) 1, .tick 5,
   .ret [im 0], .label 1, .bin 4 .add (s 0) (s 2), .ret [s 4]]

#guard folded lastFn == [.mov 1 (im 32), .mov 2 (im 31), .bin 3 .ult (im 31) (im 32),
  .jcmp .ult (s 2) (s 1) 1, .tick 5, .ret [im 0], .label 1, .bin 4 .add (s 0) (im 31), .ret [s 4]]
#guard agrees lastFn [[0], [10]]

/-- A subtraction that wraps gives a word that depends on the width, so it is not folded, nor is
the signed division of its result; a product is. -/
def wrapFn : Fn Nat := mkFn "wrap" [] 2
  [.mov 1 (im 0), .bin 2 .sub (s 1) (im 7), .bin 3 .sdiv (s 2) (im 2), .bin 4 .mul (im 6) (im 7),
   .ret [s 3, s 4]]

#guard folded wrapFn == [.mov 1 (im 0), .bin 2 .sub (im 0) (im 7), .bin 3 .sdiv (s 2) (im 2),
  .mov 4 (im 42), .ret [s 3, im 42]]
#guard agrees wrapFn [[]]

/-- A jump on `3 < 3`, which is false at every width, becomes `tick 0`, and the ticks of both
paths stay. -/
def neverFn : Fn Nat := mkFn "never" [0] 1
  [.mov 1 (im 3), .jcmp .ult (s 1) (im 3) 1, .tick 1, .ret [s 0], .label 1, .tick 2, .ret [im 0]]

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
#guard ConstFold.hintsOk (ConstFold.guess joinFn.code) joinFn.code
#guard !ConstFold.hintsOk (fun l => if l = 2 then [(2, 5)] else []) joinFn.code

/-- `0 - 1`, which wraps to the largest word. -/
def minusOneFn : Fn Nat := mkFn "minusOne" [] 1 [.bin 1 .sub (im 0) (im 1), .ret [s 1]]

/-- Seeded bug: a folder that subtracts numbers without wrapping, so `0 - 1` is `0`. -/
def unwrapped (code : List (Instr Nat)) : List (Instr Nat) :=
  code.map fun
    | .bin dst .sub (.imm 0) (.imm _) => .mov dst (im 0)
    | instr => instr

#guard runSrc { minusOneFn with code := folded minusOneFn } [] == runSrc minusOneFn []
#guard runSrc { minusOneFn with code := unwrapped minusOneFn.code } [] != runSrc minusOneFn []

end Millipede.Tests.Opt
