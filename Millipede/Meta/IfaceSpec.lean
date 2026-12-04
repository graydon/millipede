module

public import Millipede.Meta.Spec
public import Millipede.Core.Iface
public import Millipede.Core.LibProgram

@[expose] public section

/-!
# The default contract

A function declared without `ensures` has the default contract, whose postcondition holds of every
result. `mp def` states it as `f.dspec`, so a caller's `vcgen` is given it at a call of a function of
another module instead of unfolding the function, and the call's result is then any value. The two
theorems below prove the default contract of a pure and of an effectful function.
-/

namespace Millipede

open Std.WP

/-- A pure program meets the postcondition that holds of every result, under any precondition. -/
theorem Spec.triple_true {α : Type} (pre : Prop) (prog : Id α) : ⦃pre⦄ prog ⦃fun _ => True⦄ :=
  ⟨fun _ => trivial⟩

/-- A program over the world meets the postcondition that holds of every result and world, under
any precondition. -/
theorem Spec.triple_trueM {α : Type} (pre : World → Prop) (prog : StateM World α) :
    ⦃pre⦄ prog ⦃fun _ _ => True⦄ :=
  ⟨fun _ _ => trivial⟩


/-! ## The safety of a term without calls -/

/-- A term over no callee signatures is its own closure under the empty closure. -/
theorem Exp.close_nil_self {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    e.close .nil = e := by
  induction e <;> first | (cases ‹FMem _ []›) | simp_all [Exp.close]

/-- The obligations of a term without calls hold under every meaning of its (no) callees, when it
closes to a term `exp` that is `WfOk` and meets its obligations at well-formed arguments that meet
`req`. This is how `mp def` proves `f.lsafe` from `f.Safe` for a function that calls nothing: the
closure of `f.lexp` is `f.exp` by `f.close_eq`, and `Exp.safe_of_safeWf` turns the obligations of
`Exp.safeWf` into those of `Exp.safe`. -/
theorem MpDef.lsafe_of_closed {varTypes : List Ty} {t : Ty} {lexp exp : Exp [] varTypes t}
    {K : Closure []} (hclose : lexp.close K = exp) (hok : exp.WfOk) (req : Env varTypes → Prop)
    (hwf : ∀ env, req env → env.wf)
    (hsafe : ∀ oracle env w, req env → exp.safeWf oracle .nil env w) :
    MpDef.LSafe.Statement lexp req .nil := by
  intro oracle calleeSems _ env w h
  cases K
  cases calleeSems
  rw [Exp.close_nil_self] at hclose
  subst hclose
  exact Exp.safe_of_safeWf (calleeSems := .nil) oracle FEnv.wfOut_nil lexp hok env w (hwf env h) (hsafe oracle env w h)

end Millipede
