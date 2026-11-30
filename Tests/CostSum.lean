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
def symTab (costModel : CostModel) : CostSummary :=
  .at id "Millipede.Tests.CostSurface.addOne" (addOne.exp.cost costModel .nil .copy)

/-- A cost model with every weight 1. -/
def costModel₁ : CostModel := ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, .std⟩

/-- The summary's cost of the caller evaluates without the callee's term. -/
example : addOneTwice.exp.costSum costModel₁ .nil (symTab costModel₁) .copy = 2 * addOne.exp.cost costModel₁ .nil .copy + 7 := by
  have : (Data.shape UInt64).words = 1 := rfl
  simp [addOneTwice.exp, Exp.costSum, symTab, costModel₁, ctxWords]
  omega

/-- `addOne.cost` meets the summary's condition, so every run of the caller stays within the
summary's cost. -/
theorem addOneTwice_steps (costModel : CostModel) (oracle : Oracle) (x : UInt64) (w : World) :
    (addOneTwice.exp.exec oracle .nil costModel .nil .copy (.cons x .nil) w).steps ≤
      addOneTwice.exp.costSum costModel .nil (symTab costModel) .copy := by
  refine Exp.exec_steps_le_costSum oracle costModel (symTab costModel) _ ?_ _ _ _ ?_
  · simp only [addOneTwice.exp, Exp.SumWithin, symTab, CostSummary.at, id, ite_true]
    have h : ∀ (env : Env [Ty.u64]) (w : World),
        (addOne.exp.exec oracle .nil costModel .nil .copy env w).steps ≤ addOne.exp.cost costModel .nil .copy :=
      fun env w => by cases env with | cons x e => cases e; exact addOne.cost costModel oracle w x
    exact ⟨h, h⟩
  · refine Exp.safe_of_safeWf oracle FEnv.wfOut_nil _ addOneTwice.wfOk _ _ (by simp) ?_
    simp only [addOneTwice.exp, Exp.safeWf, Args.denote, Atom.denote, Env.get]
    exact ⟨fun _ => addOne.safe oracle w x, fun _ => addOne.safe oracle _ _⟩

end Millipede.Tests.CostSum
