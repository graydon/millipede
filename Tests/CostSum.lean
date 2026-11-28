module

public import Tests.CostSurface
public import Millipede.Core.CostSum
meta import Tests.CostSurface
meta import Millipede.Core.CostSum

@[expose] public section

/-!
# Cost summaries across modules

`addOne` is defined in Tests/CostSurface.lean, which this module imports without its private part,
so the term of `addOne` cannot be unfolded here. A caller charges its call of `addOne` the bound
of `addOne.cost` through a summary, so `Exp.costSum` of the caller evaluates without that term,
and `Exp.exec_steps_le_costSum` turns it into a bound on every run of the caller.
-/

namespace Millipede.Tests.CostSum

open Millipede Millipede.Tests.CostSurface

/-- `addOne` twice. -/
mp def addOneTwice (x : UInt64) : UInt64 := addOne (addOne x)

/-- The summary that charges each call of `addOne` the bound of its contract. -/
def σ (κ : CostModel) : CostSummary :=
  .at id "Millipede.Tests.CostSurface.addOne" (addOne.exp.cost κ .nil .copy)

/-- A cost model with every weight 1. -/
def κ₁ : CostModel := ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, .std⟩

/-- The summary's cost of the caller evaluates without the callee's term. -/
example : addOneTwice.exp.costSum κ₁ .nil (σ κ₁) .copy = 2 * addOne.exp.cost κ₁ .nil .copy + 7 := by
  have : (Data.shape UInt64).words = 1 := rfl
  simp [addOneTwice.exp, Exp.costSum, σ, κ₁, ctxWords]
  omega

/-- `addOne.cost` meets the summary's condition, so every run of the caller stays within the
summary's cost. -/
theorem addOneTwice_steps (κ : CostModel) (ω : Oracle) (x : UInt64) (w : World) :
    (addOneTwice.exp.exec ω .nil κ .nil .copy (.cons x .nil) w).steps ≤
      addOneTwice.exp.costSum κ .nil (σ κ) .copy := by
  refine Exp.exec_steps_le_costSum ω κ (σ κ) _ ?_ _ _ _ ?_
  · simp only [addOneTwice.exp, Exp.SumWithin, σ, CostSummary.at, id, ite_true]
    have h : ∀ (env : Env [Ty.u64]) (w : World),
        (addOne.exp.exec ω .nil κ .nil .copy env w).steps ≤ addOne.exp.cost κ .nil .copy :=
      fun env w => by cases env with | cons x e => cases e; exact addOne.cost κ ω w x
    exact ⟨h, h⟩
  · refine Exp.safe_of_safeWf ω FEnv.wfOut_nil _ addOneTwice.wfOk _ _ (by simp) ?_
    simp only [addOneTwice.exp, Exp.safeWf, Args.denote, Atom.denote, Env.get]
    exact ⟨fun _ => addOne.safe ω w x, fun _ => addOne.safe ω _ _⟩

end Millipede.Tests.CostSum
