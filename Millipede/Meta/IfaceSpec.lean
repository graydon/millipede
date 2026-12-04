module

public import Millipede.Meta.Spec
public import Millipede.Core.Iface
public import Millipede.Core.LibProgram
public import Millipede.Core.StackSig
public import Millipede.Target.X64.Select

@[expose] public section

/-!
# The default contract and the bounds of an interface

A function declared without `ensures` has the default contract, whose postcondition holds of every
result. `mp def` states it as `f.dspec`, so a caller's `vcgen` is given it at a call of a function of
another module instead of unfolding the function, and the call's result is then any value. The two
theorems below prove the default contract of a pure and of an effectful function.

An interface also bounds the steps and the stack bytes of one call. `mp def` rounds an inferred
bound up with `roundBound`, and a bound written over the arguments is at least its value at zero
words (`CostExp.floorAt_le_evalArgs`), which is how `mp_cost_static` proves a written bound that
the static cost does not exceed at zero words.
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

/-! ## Bounds -/

/-- The bound `v` rounded up to the grid on which a module records its bounds, whose step is 8 or
an eighth of a power of two near `v`. It is `Mod.slack` on natural numbers, which
Tests/IfaceGen.lean checks, so an edit that keeps a bound below the next grid point keeps the
rounded value. -/
def roundBound (v : Nat) : Nat :=
  let step := max 8 (2 ^ (Nat.log2 v - 3))
  (v + step - 1) / step * step

/-- The value of a bound when every word argument is 0, for arguments of types `ps`. -/
def CostExp.floorAt (ps : List Ty) : CostExp → Nat
  | .const n => n
  | .word _ _ => 0
  | .len j _ => Ty.cellsAt ps j
  | .add a b => a.floorAt ps + b.floorAt ps
  | .mul a b => a.floorAt ps * b.floorAt ps

/-- A bound at any arguments is at least its value at zero words, because every word enters it
through sums and products of natural numbers. -/
theorem CostExp.floorAt_le_evalArgs {ps : List Ty} (env : Env ps) (c : CostExp) :
    c.floorAt ps ≤ c.evalArgs env := by
  induction c with
  | mul a b iha ihb => exact Nat.mul_le_mul iha ihb
  | _ => simp_all [floorAt, CostExp.evalArgs] <;> omega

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
