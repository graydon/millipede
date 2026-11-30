module

public import Tests.Top
meta import Tests.Top

@[expose] public section

/-!
# The stack bounds against the stack a run uses

Two theorems bound the machine's stack. `compile_sound` bounds it by the source bound
`p.stackBytes t.frameModel`, and `compile_stack_tight` by the stack size that the image asks for.
This suite holds the second close to the stack that a run of the image that `compile` writes uses,
on the target's machine model, for x64 and arm64 Linux. Tests/Top.lean checks that runs stay within
the bounds, so together the suites pin the image's stack size between the stack used and
`stackFactor` times it. It also checks the frame slots that the source bound charges.
-/

namespace Millipede.Tests.StackRatio

open Millipede Millipede.Tests.Top Millipede.Tests.Core

/-! ## Frame slots

A binder of a byte array lives in the static data region and takes no frame slot, a binder of a
word takes one, and the binders of two branches share their slots. A callee is charged a slot for
each word parameter and for its result, and one for an array parameter, which holds the array's
address when the array is passed by reference. -/

/-- A byte array of 1024 bytes. -/
abbrev Buf : Ty := .arr ⟨UInt8⟩ 1024

/-- The word 7. -/
def w7 {varTypes : List Ty} : Exp [] varTypes .u64 := .atom (.lit (7 : UInt64))

/-- `let x := 7; x`. -/
def oneWord {varTypes : List Ty} : Exp [] varTypes .u64 := .let_ w7 (.atom (.var .here))

#guard (Exp.let_ (.atom (.lit (Vector.replicate 1024 (0 : UInt8)) : Atom [] Buf)) w7).slotWords == 0
#guard (oneWord : Exp [] [] .u64).slotWords == 1
#guard (Exp.let_ w7 oneWord : Exp [] [] .u64).slotWords == 2
#guard (Exp.ite (.lit true) oneWord oneWord : Exp [] [] .u64).slotWords == 1
#guard calleeWords (w7 : Exp [] [Buf, .u64] .u64) == 3

/-- The most that a stack bound may exceed the deepest stack of a run, as a factor. -/
def stackFactor : Nat := 3

/-- The deepest stack of a run of `p` compiled for `t` with options `o`, under the oracle `oracle`.
-/
def depthWith (o : Compile.Options) (t : Target) (p : Program) (oracle : Oracle := oracle0) : Option Nat := do
  let b ← (compileWith o p t).toOption
  let s₀ ← t.fmt.load b.data.toList
  let (_, d, _) ← runTrack t oracle (t.isa.sp s₀.regs) 20000 (s₀, 0) 0 []
  pure d

/-- Whether the stack size of the image that `compile` writes for `p` on `t` is within
`stackFactor` times the deepest stack of its run. -/
def imageOk (t : Target) (p : Program) (oracle : Oracle := oracle0) : Bool :=
  match (compile p t).toOption.bind (imageStack t), depthWith {} t p oracle with
  | some n, some d => 0 < d && n ≤ stackFactor * d
  | _, _ => false

/-- The programs checked, each with an oracle under which its run reaches its deepest call: those of
Tests/Top.lean and `pooltally`, which calls the pool's functions, under `oracle0`, and `revchunks`,
which calls a helper loop through a slice of a buffer in its root only after a read delivers bytes,
under `Tests.Top.abcOracle`. -/
def programs : List (Program × Oracle) :=
  (Tests.Top.programs.map (·.2) ++ [Examples.PoolTally.prog]).map (·, oracle0) ++
    [(Examples.revProg, Tests.Top.abcOracle)]

#guard programs.all fun (p, oracle) => imageOk x64Linux p oracle
#guard programs.all fun (p, oracle) => imageOk arm64Linux p oracle

end Millipede.Tests.StackRatio
