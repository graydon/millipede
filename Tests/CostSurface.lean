module

public import Millipede.Meta.Cost
meta import Millipede.Meta.Cost

@[expose] public section

/-!
# `mp cost`

`mp cost f ≤ C := proof` proves `f.cost`, a bound on the steps of every run of `f`'s Core term. A
bound at least the static cost is proved by `mp_cost_static`, and a bound below the steps of a
run is refused. A bound may mention the parameters, the cost model `costModel` and `result`.
-/

namespace Millipede.Tests.CostSurface

open Millipede

/-- `x + 1`. -/
mp def addOne (x : UInt64) : UInt64 := x +% 1

mp cost addOne ≤ addOne.exp.cost costModel .nil .copy := by mp_cost_static

/-- `x + 2`. -/
mp def addTwo (x : UInt64) : UInt64 := x +% 2

/-- A bound may mention the parameters and the result. -/
mp cost addTwo ≤ costModel.prim * (x.toNat + 1) + result.toNat - result.toNat := by
  intro costModel oracle w x
  simp only [addTwo.exp, Exp.exec, Prim.cost]
  have := Nat.le_mul_of_pos_right costModel.prim (show 0 < x.toNat + 1 by omega)
  omega

/-- `x + 3`. -/
mp def addThree (x : UInt64) : UInt64 := x +% 3

/-! A bound below the steps of a run under some cost model is false and refused, and so is a
second contract for a function. -/

/--
error: mp cost: the proof does not establish `Millipede.Tests.CostSurface.addThree.cost`, which is
  ∀ (costModel : CostModel) (oracle : Oracle) (w : World) (x : UInt64),
    (Exp.exec oracle FEnv.nil costModel CostEnv.nil Hb.copy addThree.exp (Env.cons x Env.nil) w).steps ≤ 0
-/
#guard_msgs in
mp cost addThree ≤ 0 := by mp_cost_static

/--
error: mp cost: `Millipede.Tests.CostSurface.addOne.cost` is already stated; a function has one cost contract
-/
#guard_msgs in
mp cost addOne ≤ 1000 := by mp_cost_static

example : ¬ ∀ (costModel : CostModel) (oracle : Oracle) (w : World) (x : UInt64),
    (Exp.exec oracle FEnv.nil costModel CostEnv.nil Hb.copy addThree.exp (Env.cons x Env.nil) w).steps ≤ 0 := fun h => by
  have := h ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, .std⟩ ⟨fun _ _ => ⟨0, [], 0⟩⟩ World.init 0
  simp [addThree.exp, Exp.exec, Prim.cost] at this


end Millipede.Tests.CostSurface
