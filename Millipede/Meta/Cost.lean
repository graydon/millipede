module

public import Lean
public import Millipede.Meta.MpDef
public import Millipede.Core.CostContract
public meta import Millipede.Meta.MpDef
public meta import Millipede.Core.CostContract

@[expose] public meta section

/-!
# `mp cost`, a function's cost contract

`mp cost f ≤ C := proof` states and proves the theorem `f.cost`: for every cost model `costModel`, oracle,
world and arguments that meet `f`'s precondition, a run of `f`'s Core term takes at most `C` steps
of the instrumented semantics `Exp.exec`. `C` may mention `f`'s parameters by name, the cost model
`costModel`, and `result`, the value that the run returns, so a contract can charge a search for the bytes
it covers rather than for the bytes it may search. A caller cites `f.cost` with
`Exp.call_costWithin` or `Exp.callRef_steps_le` for the steps of a call.

The statement is read off `f.exp_denote`, whose binders are the variables of a generic `f`, the
oracle, the world and `f`'s parameters in the order of its Core environment.

`mp_cost_static` proves a contract that is at least the static cost `(f.exp).cost costModel .copy`.
-/

namespace Millipede.Meta

open Lean Elab Command Term Meta

/-- `mp cost f ≤ C := proof` proves `f.cost`, as the module doc describes. -/
syntax (name := mpCostContract) (docComment)? mpKw &"cost " ident " ≤ " term " := " term : command

/-- The statement of `f.cost` for the bound `C`, built from the type of `f.exp_denote`. -/
def costStatement (expDenote : Name) (reqName : Name) (bound : Syntax) : TermElabM Expr := do
  let ty := (← getConstInfo expDenote).type
  forallTelescopeReducing ty fun xs body => do
    let some iω ← xs.findIdxM? fun x => return (← inferType x).isConstOf ``Oracle
      | throwError "mp cost: `{expDenote}` has no oracle binder"
    let gens := xs.extract 0 iω
    let oracle := xs[iω]!
    let w := xs[iω + 1]!
    let params := xs.extract (iω + 2) xs.size
    -- `Exp.denote oracle e env w = rhs`
    let some (_, lhs, _) := body.eq? | throwError "mp cost: `{expDenote}` is not an equation"
    let args := lhs.getAppArgs
    let e := args[args.size - 3]!
    let env := args[args.size - 2]!
    withLocalDeclD `costModel (mkConst ``CostModel) fun costModel => do
      let val ← mkAppM ``Prod.fst #[← mkAppM ``Exp.denote #[oracle, fenvNil, e, env, w]]
      withLetDecl `result (← inferType val) val fun result => do
        let C ← elabTermEnsuringType bound (mkConst ``Nat)
        synthesizeSyntheticMVarsNoPostponing
        let C ← instantiateMVars C
        let ex ← mkAppM ``Exp.exec #[oracle, fenvNil, costModel, mkConst ``CostEnv.nil, mkConst ``Hb.copy, e, env, w]
        let steps ← mkAppM ``Out.steps #[ex]
        let le ← mkAppM ``LE.le #[steps, ← mkLetFVars #[result] C]
        let concl ← if (← getEnv).contains reqName then
            mkArrow (mkAppN (mkConst reqName) (gens.push env)) le
          else pure le
        mkForallFVars (gens ++ #[costModel, oracle, w] ++ params) concl

@[command_elab mpCostContract] def elabMpCostContract : CommandElab := fun stx => do
  let fid := stx[3]
  let bound := stx[5]
  let prf := stx[7]
  let base ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo (mkIdentFrom fid (fid.getId ++ `exp_denote))
  let f := base.getPrefix
  let thm := f ++ `cost
  if (← getEnv).contains thm then
    throwErrorAt fid "mp cost: `{thm}` is already stated; a function has one cost contract"
  liftTermElabM do
    let stmt ← costStatement base (f ++ `req) bound
    let stmt ← instantiateMVars stmt
    let pf ← try withoutErrToSorry do
        let pf ← elabTermEnsuringType prf stmt
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars pf
      catch _ => throwErrorAt prf "mp cost: the proof does not establish `{thm}`, which is{indentExpr stmt}"
    if pf.hasMVar || stmt.hasMVar then
      throwErrorAt prf "mp cost: the proof of `{thm}` leaves goals"
    addDecl <| .thmDecl { name := thm, levelParams := [], type := stmt, value := pf }

/-- Proves a cost contract that is at least the static cost of the function's term: each run
takes at most `Exp.cost`, and the rest is arithmetic. -/
macro "mp_cost_static" : tactic =>
  `(tactic| (intros; first
    | exact Nat.le_trans (Exp.exec_steps_le _ _ _ _ _) (by simp_all [Exp.cost]; omega)
    | exact Nat.le_trans (Exp.exec_steps_le _ _ _ _ _) (by decide)
    | exact Nat.le_trans (Exp.exec_steps_le _ _ _ _ _) (Nat.le_refl _)))

end Millipede.Meta
