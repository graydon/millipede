module

public import Millipede.Meta.Elab.MpDef
public meta import Millipede.Meta.Elab.MpDef

@[expose] public meta section

/-! # Elaborator of `mp def`: `mp program` and `#mp_cost`. -/

namespace Millipede.Meta

open Lean Elab Command Term Meta

/-! ## `mp program` -/

/-- The error for an `init` or `step` that is not a registered `mp def`, which names an earlier
failure of its `mp def`, such as a generated theorem that the kernel rejected. -/
def throwNotMpDef {α : Type} (id : Syntax) : TermElabM α := do
  let n := id.getId
  let failed ← failedDefs.get
  if failed.contains ((← getCurrNamespace) ++ n) || failed.contains n then
    throwErrorAt id "`{n}` was not defined because of the error at its `mp def`"
  throwErrorAt id "`{n}` is not an `mp def`"

/-- Define the program `name` of `mp program name (root : T) init f step g` and its `wf_eq`, and
return the program's name and the `FnInfo`s of `f` and `g`, which `mp program … invariant` in
`Millipede.Meta.Program` also uses. -/
def mpProgramBase (stx : Syntax) : TermElabM (Name × FnInfo × FnInfo) := do
  let doc? : Option (TSyntax ``Parser.Command.docComment) :=
    if stx[0].getNumArgs == 1 then some ⟨stx[0][0]⟩ else none
  let nameStx := stx[3]
  let declName := (← getCurrNamespace) ++ nameStx.getId
  let T ← (elabTy stx[7]).run' 0
  let some (.fn fi) ← (resolveEntry stx[10]).run' 0 | throwNotMpDef stx[10]
  -- An `init` that takes tokens is called by the generated `p.init`, which mints them.
  let (fi, granted) ← if fi.params.isEmpty then pure (fi, []) else do
    let cls ← fi.params.toList.mapM fun (x, t, m) => do
      let some c ← capClassOf? t
        | throwErrorAt stx[10] "`init` must take no parameter, or only tokens of capability \
            classes, and return the root type {T}: its parameter `{x}` is not a token"
      unless m == .own do
        throwErrorAt stx[10] "`init` takes its tokens by value: `{x}` is a reference"
      pure c
    let wrapId := mkIdentFrom nameStx (nameStx.getId ++ `init)
    let fId : Ident := ⟨stx[10]⟩
    let mints ← cls.toArray.mapM fun c => `(($(mkIdent ``Millipede.Lib.Cap.mint) $(quote c)))
    let cmd ← `(command| mp def $wrapId : $(⟨stx[7]⟩) := $fId $mints*)
    grantRef.set cls
    try elabMpDefCore cmd finally grantRef.set []
    let some (.fn w) ← (resolveEntry wrapId).run' 0
      | throwErrorAt stx[10] "internal error: the `init` wrapper `{wrapId.getId}`"
    pure (w, cls)
  let some (.fn fs) ← (resolveEntry stx[12]).run' 0 | throwNotMpDef stx[12]
  -- A generic `init` or `step` of this section is taken at its variables, and the program takes
  -- theirs.
  let fi ← fi.inScope
  let fs ← fs.inScope
  if !(← genVarsRef.get).isEmpty then
    let inv := if stx[13].getNumArgs == 0 then #[] else #[stx[13][1]]
    genVarsRef.set (← includedGenVars (identsOf stx[7] ++ inv.flatMap identsOf)
      (fi.genArgs ++ fs.genArgs))
  unless fi.params.isEmpty && fi.ret == T do
    throwErrorAt stx[10] "`init` must take no parameter and return the root type {T}"
  unless fs.params.size == 1 && fs.params[0]!.2 == (T, .mut) && fs.ret == .unit do
    throwErrorAt stx[12] "`step` must take one parameter `&mut {T.fmtArg}` and return Unit"
  let nil := mkApp (mkConst ``List.nil [1]) (mkConst ``Ty)
  let one := tyList [T]
  let initName ← siteNameExpr fi.declName fi.genArgs
  let initE := if fi.isRef then
      mkAppN (mkConst ``Exp.callRefB) #[fsigNil, nil, nil, nil, T.toTy, T.toTy, initName,
        wfReqExpr nil (fi.const `req), fi.const `exp, mkApp (mkConst ``RArgs.nil) nil,
        mkApp4 (mkConst ``Exp.atom) fsigNil one T.toTy (mkApp3 (mkConst ``Atom.var) one T.toTy (memExpr [T] 0))]
    else fi.const `exp
  let ctx2 := [STy.unit, T]
  let stepE := mkAppN (mkConst ``Exp.callRefB) #[fsigNil, one, one, one, STy.unit.toTy, T.toTy,
    ← siteNameExpr fs.declName fs.genArgs, wfReqExpr one (fs.const `req), fs.const `exp,
    mkAppN (mkConst ``RArgs.mut) #[one, T.toTy, nil, nil,
      mkApp3 (mkConst ``Place.var) one T.toTy (memExpr [T] 0), mkApp (mkConst ``RArgs.nil) one],
    mkApp4 (mkConst ``Exp.atom) fsigNil (tyList ctx2) T.toTy
      (mkApp3 (mkConst ``Atom.var) (tyList ctx2) T.toTy (memExpr ctx2 1))]
  addDef declName (mkConst ``Program) (mkApp3 (mkConst ``Program.mk) T.toTy initE stepE)
  Term.addTermInfo' nameStx (mkConst declName) (isBinder := true)
  addDocString' declName Syntax.missing doc?
  -- For a generic program `Program.wf` is decided at each instance, when `compile` checks it.
  unless (← genVarsRef.get).isEmpty do return (declName, fi, fs)
  -- `init` and `step` pass the checker by the `wf` theorems of their functions, and the kernel
  -- evaluates the fast checker on the calls that wrap them.
  let P := Lean.mkConst declName
  let fast? : Option Expr ← do
    let some hSs ← sitesProof stepE `wf | pure none
    let hi? ← if fi.isRef then do
        let some hSi ← sitesProof initE `wf | pure none
        let (_, h) ← decideProof (mkApp4 (mkConst ``Exp.chkWf) fsigNil nil T.toTy initE)
        pure (some (mkAppN (mkConst ``Exp.wf_of_chk) #[fsigNil, nil, T.toTy, initE, h, hSi]))
      else if (← getEnv).contains (fi.declName ++ `wf) then
        pure (some (mkAppN (mkConst ``Exp.wf_of_checkBody) #[fsigNil, nil, T.toTy, initE, fi.const `wf]))
      else pure none
    let some hi := hi? | pure none
    let (_, hs) ← decideProof (mkApp (mkConst ``Program.stepChk) P)
    pure (some (mkApp4 (mkConst ``Program.wf_of_chk) P hi hs hSs))
  let (wfProp, wfPrf) ← match fast? with
    | some prf => pure ((← mkEq (mkApp (mkConst ``Program.wf) P) (mkConst ``Bool.true)), prf)
    | none =>
      let some r ← decideTrue (mkApp (mkConst ``Program.wf) P)
        | throwErrorAt nameStx "the program does not pass the checker (`Program.wf`)"
      pure r
  addThm (declName ++ `wf_eq) wfProp wfPrf
  addDocStringCore (declName ++ `wf_eq) "The program passes the checker (kernel `decide`)."
  addProgramLib declName initE stepE
  -- The capability classes that `init` is not granted, whose externs no trace contains.
  let what := m!"the program `{nameStx.getId}`"
  let nc (Γ e : Expr) : MetaM (Option (Expr × Expr)) := do
    match ← symsProof Γ T.toTy e with
    | some (L, prf) => noCallsOfSyms what nameStx Γ T.toTy e granted L prf
    | none => noCallsProof what nameStx Γ T.toTy e granted
  if let some (tyI, hi) ← nc nil initE then
    let some (_, hs) ← nc one stepE
      | throwError "internal error: capability classes"
    let S := tyI.appArg!
    let P := Lean.mkConst declName
    addThm (declName ++ `noCalls) (mkApp2 (mkConst ``Program.NoCalls) P S)
      (mkApp4 (mkConst ``Program.noCalls_of) P S hi hs)
    addDocStringCore (declName ++ `noCalls) "No trace of the program contains a call of an extern \
      symbol of a capability class that its `init` does not take (generated by `mp program`)."
  return (declName, fi, fs)

/-! ## `#mp_cost` -/

/-- The `exp` constants of all registered functions reachable from the function `n` through
callees, transitively. -/
partial def reachableExps (env : Environment) (n : Name) (acc : NameSet := {}) : NameSet := Id.run do
  if acc.contains n then return acc
  let mut acc := acc.insert n
  let some ci := env.find? n | return acc
  let some v := ci.value? | return acc
  for c in v.getUsedConstants do
    if c.isStr && c.getString! == "exp" then
      if let some (.fn _) := lookupEntry env c.getPrefix then
        acc := reachableExps env c acc
  return acc

@[command_elab mpCost] def elabMpCost : CommandElab := fun stx => liftTermElabM do
  let fStx := stx[1]
  let some (.fn info) ← (resolveEntry fStx).run' 0
    | throwErrorAt fStx "`{fStx.getId}` is not an `mp def`"
  let expName := info.declName ++ `exp
  let varTypes := tyList info.psOs.1
  let expT := info.expTyExpr
  let exps := (reachableExps (← getEnv) expName).toList
  -- the mode in which callers charge the body: `split` when it hands back `&mut` parameters
  let hb := Lean.mkConst (if info.isRef && !info.psOs.2.isEmpty then ``Hb.split else ``Hb.copy)
  if stx[2].getNumArgs == 2 then
    let costModel ← Term.elabTermEnsuringType stx[2][1] (mkConst ``CostModel)
    Term.synthesizeSyntheticMVarsNoPostponing
    let costModel ← instantiateMVars costModel
    let c := mkAppN (mkConst ``Exp.cost) #[fsigNil, costModel, mkConst ``CostEnv.nil, varTypes, expT, hb, mkConst expName]
    let v ← withTransparency .all <| reduce c
    logInfo m!"cost {fStx.getId} ≤ {v}"
  else
    withLocalDeclD `costModel (mkConst ``CostModel) fun costModel => do
      let c := mkAppN (mkConst ``Exp.cost) #[fsigNil, costModel, mkConst ``CostEnv.nil, varTypes, expT, hb, mkConst expName]
      let mut thms : SimpTheorems := {}
      for n in [``Exp.cost, ``Prim.cost, ``EArgs.cost, ``EArgs.depth, ``EArgs.slices, ``Hb.up,
          ``Hb.of, ``Hb.atomW, ``Hb.mkW] ++ exps do
        thms ← thms.addDeclToUnfold n
      for n in [``Nat.max_self, ``Nat.add_zero, ``Nat.zero_add, ``Nat.mul_one, ``Nat.one_mul,
          ``Nat.zero_mul, ``Nat.mul_zero, ``Ty.words_u64, ``Ty.words_bool, ``Ty.words_unit, ``Ty.words_result,
          ``ctxWords_nil, ``ctxWords_cons, ``List.isEmpty_nil, ``List.isEmpty_cons, ``Bool.not_true,
          ``Bool.not_false, ``Bool.false_eq_true, ``Hb.up_copy, ``Hb.up_split, ``Hb.up_whole] do
        thms ← thms.addConst n
      let sctx ← Simp.mkContext (config := { arith := true }) (simpTheorems := #[thms])
        (congrTheorems := ← getSimpCongrTheorems)
      let (r, _) ← simp c sctx (simprocs := #[← Simp.getSimprocs])
      -- Closed widths and place depths are numerals.
      let e ← Meta.transform r.expr (post := fun e => do
        if (e.isAppOfArity ``Ty.words 1 || e.isAppOfArity ``Place.depth 3) && !e.hasFVar then
          let v ← withTransparency .all <| reduce e
          if v.isRawNatLit || v.nat?.isSome then return .done v
        return .continue)
      let (r, _) ← simp e sctx (simprocs := #[← Simp.getSimprocs])
      logInfo m!"cost {fStx.getId} ≤ {r.expr}"

/-- Outside `mp def` and its parameter types, a reference is an error. -/
@[term_elab mpRefMut] def elabMpRefMutTerm : TermElab := fun stx _ =>
  throwErrorAt stx "`&mut p` is only available inside `mp def`"

@[term_elab mpRefShr] def elabMpRefShrTerm : TermElab := fun stx _ =>
  throwErrorAt stx "`&p` is only available inside `mp def`"


end Millipede.Meta
