import Millipede.Top.Statement

/-!
# Step bounds from the steps a source run takes

`compile_sound` bounds the machine instructions of reactor step `k` by `p.stepCost k ω t.κ`, the
static cost of `init` or `step`, which charges every loop its full count and every branch its
dearer arm. The steps that the source semantics actually takes in step `k`, `p.stepSteps ω t.κ k`,
can be far fewer, and a bound `B` on them can be proved from contracts on the costs of the
functions that the step calls (Millipede/Core/CostContract.lean). `CompilePath.Statement` says
that such a bound carries to the machine: the image of a program whose steps stay within `B`
executes at most `B k` instructions in reactor step `k`. `compileWith_path_noOpt` proves it for
the compiler without Core passes, on both targets.
-/

namespace Millipede

/-- For a program that compiled to the bytes `b`, is `Safe`, and whose reactor steps take at most
`B k` steps of the source semantics under the target's cost model for every oracle, the machine
run from the loaded state executes at most `B k` instructions in reactor step `k`. -/
def CompilePath.Statement (compile : Program → Target → Except String ByteArray)
    (t : Target) : Prop :=
  ∀ (p : Program) (b : ByteArray) (B : Nat → Nat), compile p t = .ok b → p.Safe →
    (∀ ω k, p.stepSteps ω t.κ k ≤ B k) →
    ∃ s₀, t.fmt.load b.data.toList = some s₀ ∧
      ∀ ω : Oracle, (Machine.run t s₀ ω).StepsWithin (p.events ω) B

end Millipede
