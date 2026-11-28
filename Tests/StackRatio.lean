module

public import Tests.Top
meta import Tests.Top

@[expose] public section

/-!
# The stack bounds against the stack a run uses

Two theorems bound the machine's stack. `compile_sound` bounds it by the source bound
`p.stackBytes t.φ`, and `compile_stack_tight` by the stack size that the image asks for. This
suite holds both close to the stack that a run uses, on the target's machine model, for x64 and
arm64 Linux. Tests/Top.lean checks that runs stay within the bounds, so together the suites pin
each bound between the stack used and `stackFactor` times it.

The source bound charges every activation the scratch slots of the lowering, which register
allocation removes, so it is compared with a run of the program compiled with allocation and the
Core passes off, whose frames hold those slots. The image's stack size is compared with a run of
the image that `compile` writes.

A source bound that charges the root's words twice to the main frame, as one that kept the root
in the frame would, breaks the ratio for `pooltally` on both targets.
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
def w7 {Γ : List Ty} : Exp [] Γ .u64 := .atom (.lit (7 : UInt64))

/-- `let x := 7; x`. -/
def oneWord {Γ : List Ty} : Exp [] Γ .u64 := .let_ w7 (.atom (.var .here))

#guard (Exp.let_ (.atom (.lit (Vector.replicate 1024 (0 : UInt8)) : Atom [] Buf)) w7).slotWords == 0
#guard (oneWord : Exp [] [] .u64).slotWords == 1
#guard (Exp.let_ w7 oneWord : Exp [] [] .u64).slotWords == 2
#guard (Exp.ite (.lit true) oneWord oneWord : Exp [] [] .u64).slotWords == 1
#guard calleeWords (w7 : Exp [] [Buf, .u64] .u64) == 3

/-- The most that a stack bound may exceed the deepest stack of a run, as a factor. -/
def stackFactor : Nat := 3

/-- The deepest stack of a run of `p` compiled for `t` with options `o`, under the oracle `ω`. -/
def depthWith (o : Compile.Options) (t : Target) (p : Program) (ω : Oracle := ω0) : Option Nat := do
  let b ← (compileWith o p t).toOption
  let s₀ ← t.fmt.load b.data.toList
  let (_, d, _) ← runTrack t ω (t.isa.sp s₀.regs) 20000 (s₀, 0) 0 []
  pure d

/-- The options under which the frames hold the slots that the source bound charges. -/
def slotsOnly : Compile.Options := { regalloc := false, opt := Opt.Config.none }

/-- Whether the source bound `bound` of `p` is within `stackFactor` times the deepest stack of a
run compiled with `slotsOnly` on `t`. -/
def sourceOk (t : Target) (p : Program) (bound : Nat) (ω : Oracle := ω0) : Bool :=
  match depthWith slotsOnly t p ω with
  | some d => 0 < d && bound ≤ stackFactor * d
  | none => false

/-- Whether the stack size of the image that `compile` writes for `p` on `t` is within
`stackFactor` times the deepest stack of its run. -/
def imageOk (t : Target) (p : Program) (ω : Oracle := ω0) : Bool :=
  match (compile p t).toOption.bind (imageStack t), depthWith {} t p ω with
  | some n, some d => 0 < d && n ≤ stackFactor * d
  | _, _ => false

/-- The programs checked, each with an oracle under which its run reaches its deepest call: those
of Tests/Top.lean and `pooltally`, which calls the pool's functions, under `ω0`, and `revchunks`,
which calls a helper loop through a slice of a buffer in its root only after a read delivers
bytes, under `Tests.Top.ωabc`. -/
def programs : List (Program × Oracle) :=
  (Tests.Top.programs.map (·.2) ++ [Examples.PoolTally.prog]).map (·, ω0) ++
    [(Examples.revProg, Tests.Top.ωabc)]

#guard programs.all fun (p, ω) => sourceOk x64Linux p (p.stackBytes x64Linux.φ) ω
#guard programs.all fun (p, ω) => sourceOk arm64Linux p (p.stackBytes arm64Linux.φ) ω
#guard programs.all fun (p, ω) => imageOk x64Linux p ω
#guard programs.all fun (p, ω) => imageOk arm64Linux p ω

/-- A seeded loosening of `Program.stackBytes`, which also charges the root's words twice to the
main frame. -/
def rootInFrame (p : Program) (φ : FrameModel) : Nat :=
  φ.frame (frameWords (2 * ctxWords [p.State] + max p.init.slotWords p.step.slotWords)) +
    max (p.init.stackBytes φ) (p.step.stackBytes φ)

#guard !sourceOk x64Linux Examples.PoolTally.prog (rootInFrame Examples.PoolTally.prog x64Linux.φ)
#guard !sourceOk arm64Linux Examples.PoolTally.prog
  (rootInFrame Examples.PoolTally.prog arm64Linux.φ)

end Millipede.Tests.StackRatio
