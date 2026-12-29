module

public import Millipede.Meta.Unit
public import Millipede.Meta.ProgramSurj
public import Millipede.Link.Program
public import Millipede.Link.ProgramBridge
public meta import Millipede.Meta.Unit
public meta import Millipede.Meta.ProgramSurj
public meta import Millipede.Link.Program
public meta import Millipede.Link.ProgramBridge

/-!
# Program obligation assembly

`buildProgramBridge` assembles `p.contracts`, `p.meaning`, `p.specs`, `p.coreInvariant`,
`p.programSpecs`, `p.sources`, `p.contracts_eq`, and `p.sourceObligations_of` from the proved unit
bridges of a program's units, connecting `mp def` contracts to `Link.SourceObligations`.
-/

namespace Millipede.Meta

open Millipede.Core

/-- Transport `Core.Contract.requires` backward along a contract equality. -/
public theorem contract_requires_cast {c₁ c₂ : Contract} {w : Width} {args : List Val} (h : c₁ = c₂)
    (hreq : c₂.requires w args) : c₁.requires w args := by
  rw [h]
  exact hreq

/-- Transport `Core.Contract.ensures` forward along a contract equality. -/
-- readability-allow: binders (fixed mkApp8 ABI constructed in buildReactorEns)
public theorem contract_ensures_cast {c₁ c₂ : Contract} {w : Width} {args : List Val}
    {world : Millipede.World} {res : CallResult} (h : c₁ = c₂)
    (hens : c₁.ensures w args world res) : c₂.ensures w args world res := by
  rw [← h]
  exact hens

/-- Package a Lean root value `r` and precondition `hp : P r` into the existential precondition
shape produced by `contractSpecExpr`. -/
public theorem exists_singleton_self {R : Type} [Data R] {P : R → Prop} (r : R) (hp : P r) :
    ∃ x : R, [Data.toVal r] = [Data.toVal x] ∧ P x :=
  ⟨r, rfl, hp⟩

/-- Transport a binary predicate along two equalities. -/
-- readability-allow: binders (fixed mkAppN ABI constructed in buildSourcesStepProof)
public theorem subst_binary {α β : Type} {P : α → β → Prop} {a₁ a₂ : α} {b₁ b₂ : β} (ha : a₁ = a₂)
    (hb : b₁ = b₂) (h : P a₁ b₁) : P a₂ b₂ := by
  rw [← ha, ← hb]
  exact h

/-- The empty Core contract map used as the base of `p.contracts`. -/
@[expose]
public def emptyContractMap : String → Contract := fun _ =>
  Contract.mk (fun _ _ => False) (fun _ _ _ _ => False)

/-- The empty Core environment map used as the base of `p.meaning`. -/
@[expose]
public def emptyMeaningEnv : Millipede.Oracle → Core.Env := fun _ _ _ _ => none

/-- The empty Core spec table used as the base of `p.specs`. -/
@[expose]
public def emptySpecsMap : Core.Specs := fun _ => none

end Millipede.Meta

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Command Term Meta
open Millipede.Core
open Millipede.Link.ProgramBridge

/-- Program metadata needed to assemble `p.sources` and `p.sourceObligations_of`. This is data. -/
structure ProgramBridgeInput where
  /-- the program's name, root, and entry symbols -/
  entry : Link.ProgramEntry
  /-- the modules whose units the program links, in link order -/
  units : List Name
  /-- the Millipede root type -/
  root : MTy
  /-- the Lean name of the initialization function -/
  initName : Name
  /-- the Lean name of the step function -/
  stepName : Name

/-- Step in a multi-unit `Sources` assembly: its generated bridge prefix, export symbol list,
private prefix, and imported Millipede signatures. This is data. -/
structure UnitStep where
  /-- namespace prefix carrying `extendMeaning`, `extendSpecs`, `contracts`, `Covers`, etc. -/
  prefixName : Name
  /-- expression of type `List String` naming the unit's public exports -/
  exportsExpr : Expr
  /-- the unit's public export symbol names -/
  exportSyms : List String
  /-- prefix `_private.<module>.0.` of the unit's private symbols -/
  privPrefix : String
  /-- imported Millipede signatures required by `unit_realizes` -/
  imports : List (String × Core.Sig)
  deriving Inhabited

/-- Generated bridge definitions and per-step proof accumulators for one program. This is data. -/
structure ProgramBridgeDefs where
  /-- constant `p.contracts` -/
  finalContracts : Expr
  /-- constant name `p.meaning` -/
  meaningName : Name
  /-- constant name `p.specs` -/
  specsName : Name
  /-- constant name `p.programSpecs` -/
  progSpecsName : Name
  /-- elaborated Lean root type -/
  rootTy : Expr
  /-- synthesized `Data` instance for `rootTy` -/
  dataInst : Expr
  /-- constant `p.Invariant` -/
  invConst : Expr
  /-- cumulative spec tables before each unit step -/
  specAccs : List Expr
  /-- per-unit `Covers` proofs against `finalContracts` -/
  coversList : List Expr

/-- Find a conjunct proof inside a right-nested `And` tree whose type satisfies `pred`. -/
partial def findConjProof? (proof : Expr) (pred : Expr → TermElabM Bool) :
    TermElabM (Option Expr) := do
  let ty ← inferType proof
  if ty.and?.isSome then
    if let some hit← findConjProof? (← mkAppM ``And.left #[proof]) pred then
      return some hit
    findConjProof? (← mkAppM ``And.right #[proof]) pred
  else if ← pred ty then
    return some proof
  else
    return none

/-- Build `(!List.contains xs s) = true` as a proposition. -/
def mkNotContainsProp (xs s : Expr) : TermElabM Expr := do
  mkEq (mkApp (tc ``Bool.not) (← mkAppM ``List.contains #[xs, s])) (tc ``Bool.true)

/-- Build `(!hasCharPrefix pref s) = true` as a proposition. -/
def mkNotHasPrefixProp (pref s : Expr) : TermElabM Expr := do
  mkEq (mkApp (tc ``Bool.not) (← mkAppM ``hasCharPrefix #[pref, s])) (tc ``Bool.true)

/-- Prove `(xs.all fun s => !(pred s)) = true` by kernel decision. -/
def proveAllNot (xs : Expr) (mkPred : Expr → TermElabM Expr) : TermElabM Expr := do
  let pred ←
    withLocalDeclD `__mp_s (tc ``String) fun s => do
        mkLambdaFVars #[s] (mkApp (tc ``Bool.not) (← mkPred s))
  kernelDecideTrue (← mkEq (← mkAppM ``List.all #[xs, pred]) (tc ``Bool.true))

/-- Eliminate a disjunction `hDisj : lhs ∨ rhs` into `retTy`. -/
def mkOrElim (lhs rhs retTy hDisj : Expr) (mkL mkR : Expr → TermElabM Expr) : TermElabM Expr := do
  let lamL ←
    withLocalDeclD `__mp_lp lhs fun h => do
        mkLambdaFVars #[h] (← mkL h)
  let lamR ←
    withLocalDeclD `__mp_rp rhs fun h => do
        mkLambdaFVars #[h] (← mkR h)
  return mkApp6 (tc ``Or.elim) lhs rhs retTy hDisj lamL lamR

/-- Prove `steps[idx].Covers finalContracts` by peeling later units' `contracts_preserves` over
symbols in `steps[idx]`'s exports or private prefix. -/
def proveStepCovers (steps : List UnitStep) (accs : List Expr) (idx : Nat) (finalContracts : Expr) :
    TermElabM Expr := do
  let step := steps[idx]!
  let n := steps.length
  let pLit := mkStrLit step.privPrefix
  let agreeProof ←
    withLocalDeclD `__mp_sym (tc ``String) fun sym => do
        let inPub ← mkEq (← mkAppM ``List.contains #[step.exportsExpr, sym]) (tc ``Bool.true)
        let inPriv ← mkEq (← mkAppM ``hasCharPrefix #[pLit, sym]) (tc ``Bool.true)
        withLocalDeclD `__mp_h (mkOr inPub inPriv) fun hDisj => do
            let mut eqProof ← kernelEqRefl (mkApp finalContracts sym) (mkApp accs[n]! sym)
            for jRev in List.range (n - 1 - idx) do
              let j := n - 1 - jRev
              let stepJ := steps[j]!
              let qLit := mkStrLit stepJ.privPrefix
              let notPubTy ← mkNotContainsProp stepJ.exportsExpr sym
              let notPrivTy ← mkNotHasPrefixProp qLit sym
              let hNotPub ←
                mkOrElim inPub inPriv notPubTy hDisj
                    (fun hInPub => do
                      let hAll ←
                        proveAllNot step.exportsExpr
                            (fun s => mkAppM ``List.contains #[stepJ.exportsExpr, s])
                      return mkApp5 (tc ``contains_false_of_disjoint) step.exportsExpr
                          stepJ.exportsExpr sym hAll hInPub)
                    (fun hInPriv => do
                      let hAllJ ←
                        proveAllNot stepJ.exportsExpr (fun s => mkAppM ``hasCharPrefix #[pLit, s])
                      return mkApp5 (tc ``not_contains_of_hasCharPrefix) stepJ.exportsExpr pLit sym
                          hAllJ hInPriv)
              let hNotPriv ←
                mkOrElim inPub inPriv notPrivTy hDisj
                    (fun hInPub => do
                      let hAll ←
                        proveAllNot step.exportsExpr (fun s => mkAppM ``hasCharPrefix #[qLit, s])
                      return mkApp5 (tc ``not_hasCharPrefix_of_mem_all) step.exportsExpr qLit sym
                          hAll hInPub)
                    (fun hInPriv => do
                      let pBytes := mkApp (tc ``strBytes) pLit
                      let qBytes := mkApp (tc ``strBytes) qLit
                      let minExpr ←
                        mkAppM ``Min.min
                            #[← mkAppM ``List.length #[pBytes], ← mkAppM ``List.length #[qBytes]]
                      let hDisjPref ←
                        kernelDecideTrue
                            (←
                              mkEq
                                  (←
                                    mkAppM ``bne
                                        #[← mkAppM ``List.take #[minExpr, pBytes],
                                          ← mkAppM ``List.take #[minExpr, qBytes]])
                                  (tc ``Bool.true))
                      return mkApp5 (tc ``not_hasCharPrefix_of_disjoint) pLit qLit sym hDisjPref
                          hInPriv)
              let presStep :=
                mkApp4 (tc (stepJ.prefixName ++ `contracts_preserves)) accs[j]! sym hNotPub hNotPriv
              eqProof ← mkEqTrans eqProof presStep
            mkLambdaFVars #[sym, hDisj] eqProof
  return mkApp3 (tc (step.prefixName ++ `covers_of)) finalContracts accs[idx]! agreeProof

/-- Prove `specAccs[targetIdx] symStr = some { sig := expectedSig, contract := ... }`
from `steps[defIdx].extendSpecs_self` and peeling `extendSpecs_preserves` across
`steps[defIdx + 1 .. targetIdx - 1]`. -/
def proveSpecsAt (steps : List UnitStep) (specAccs : List Expr) (finalContracts : Expr)
    (defIdx targetIdx : Nat) (symStr : String) (expectedSig : Expr) : TermElabM (Option Expr) := do
  let stepK := steps[defIdx]!
  let selfConj :=
    mkApp2 (tc (stepK.prefixName ++ `extendSpecs_self)) finalContracts specAccs[defIdx]!
  let symLit := mkStrLit symStr
  let some selfHit ←
    findConjProof? selfConj fun ty => do
        let some (_, lhs, _) := ty.eq? | return false
        return lhs ==
            mkApp3 (tc (stepK.prefixName ++ `extendSpecs)) finalContracts specAccs[defIdx]!
              symLit | return none
  let some (_, _, rhsOpt) := (← inferType selfHit).eq? | return none
  let targetOpt ←
    mkAppM ``Option.some #[mkApp2 (tc ``Core.Spec.mk) expectedSig (mkApp finalContracts symLit)]
  let mut eqProof ← mkEqTrans selfHit (← kernelEqRefl rhsOpt targetOpt)
  for j in [defIdx + 1:targetIdx] do
    let stepJ := steps[j]!
    let hNotPub ← kernelDecideTrue (← mkNotContainsProp stepJ.exportsExpr symLit)
    let hNotPriv ← kernelDecideTrue (← mkNotHasPrefixProp (mkStrLit stepJ.privPrefix) symLit)
    let pres :=
      mkApp5 (tc (stepJ.prefixName ++ `extendSpecs_preserves)) finalContracts specAccs[j]! symLit
        hNotPub hNotPriv
    eqProof ← mkEqTrans pres eqProof
  return some eqProof

/-- Prove `finalContracts symStr = declCoreSpec.contract` from `stepK.covers_self`. -/
def proveContractEqFromCovers (stepK : UnitStep) (finalContracts hCovK : Expr) (symStr : String) :
    TermElabM (Option Expr) := do
  let selfConj := mkApp2 (tc (stepK.prefixName ++ `covers_self)) finalContracts hCovK
  let symLit := mkStrLit symStr
  findConjProof? selfConj fun ty => do
      let some (_, lhs, _) := ty.eq? | return false
      return lhs == mkApp finalContracts symLit

/-- Build `∀ r : R, preFn r → (finalContracts decl.sym).requires w [Data.toVal r]` from
`hContractEq : finalContracts decl.sym = decl.coreSpec.contract`. -/
def buildCoreRequiresFn (rootTy dataInst finalContracts w : Expr) (decl : FnDecl)
    (hContractEq preFn : Expr) : TermElabM Expr :=
  withLocalDeclD `__mp_r rootTy fun r =>
    withLocalDeclD `__mp_hp (mkApp preFn r) fun hp => do
      let listV ← mkListLit (tc ``Core.Val) [mkApp3 (tc ``Data.toVal) rootTy dataInst r]
      let exTerm := mkApp5 (tc ``exists_singleton_self) rootTy dataInst preFn r hp
      let inFinal :=
        mkApp6 (tc ``contract_requires_cast) (mkApp finalContracts (mkStrLit decl.sym))
          (mkApp (tc ``Core.Spec.contract) (tc (decl.name ++ `coreSpec))) w listV hContractEq exTerm
      mkLambdaFVars #[r, hp] inFinal

/-- Adapt a pure or effectful reactor function's `coreSpec.contract.ensures` into the postcondition
witness expected by `initEstablishes_*` or `stepPreserves_*`. -/
def buildReactorEns (entryExpr finalContracts w : Expr) (projName : Name) (decl : FnDecl)
    (hContractEq : Expr) : TermElabM Expr :=
  withLocalDeclD `__mp_root (tc ``Core.Val) fun root =>
    withLocalDeclD `__mp_world (tc ``Millipede.World) fun world =>
      withLocalDeclD `__mp_res (tc ``Core.CallResult) fun res => do
        let listRoot ← mkListLit (tc ``Core.Val) [root]
        let hensTy :=
          mkApp5 (tc ``Core.Contract.ensures) (mkApp finalContracts (mkApp (tc projName) entryExpr))
            w listRoot world res
        withLocalDeclD `__mp_hens hensTy fun hens => do
            let stepB :=
              mkApp8 (tc ``contract_ensures_cast) (mkApp finalContracts (mkStrLit decl.sym))
                (mkApp (tc ``Core.Spec.contract) (tc (decl.name ++ `coreSpec))) w listRoot world res
                hContractEq hens
            let body ←
              if !decl.effectful && decl.hasEnsures then
                let cEnsWhnf ← withTransparency .all (whnf (← inferType stepB))
                let some (a, b) := cEnsWhnf.and?
                  | throwError "expected conjunction in `coreSpec.contract.ensures` for `{decl.name}`"
                pure (mkApp3 (tc ``And.left) a b stepB)
              else
                pure stepB
            mkLambdaFVars #[root, world, res, hens] body

/-- Build `fun x₁ … xₙ => True.intro` matching the binder telescope of a `∀ …, True` type. -/
def proveTrivialForall (ty : Expr) : TermElabM Expr :=
  withTransparency .all <| forallTelescope ty fun xs _ => mkLambdaFVars xs (tc ``True.intro)

/-- Introduce obligation hypotheses `rem` in context before running `mkBody`. -/
partial def withObligationHyps (tcVar : Expr) (rem : List (Name × (Expr → TermElabM Expr)))
    (bound : Std.HashMap Name Expr) (fvars : Array Expr)
    (mkBody : Std.HashMap Name Expr → Array Expr → TermElabM (Expr × Expr)) :
    TermElabM (Expr × Expr) := do
  match rem with
  | (hName, mkTy) :: rest =>
    withLocalDeclD hName (← mkTy tcVar) fun hv =>
        withObligationHyps tcVar rest (bound.insert hName hv) (fvars.push hv) mkBody
  | [] =>
    mkBody bound fvars

/-- Build a `UnitStep` for an already-published unit `uMod` in `env`. -/
def publishedUnitStep (env : Environment) (uMod : Name) : CommandElabM UnitStep := do
  let some uPub := findUnit? env uMod
    | throwError "module `{uMod}` publishes no `mp unit`"
  unless env.contains (uMod ++ `unit_realizes) do
    throwError "unit `{uMod}` has no proved `unit_realizes` bridge (it may have unproved functions \
      or unsupported generics)"
  let exportsExpr ←
    liftTermElabM do
        mkAppM ``List.map
            #[tc ``Core.Decl.name, mkApp (tc ``Core.Interface.exports) (tc (uMod ++ `interface))]
  return {
      prefixName := uMod, exportsExpr
      exportSyms := uPub.interface.exports.map (·.name)
      privPrefix := s!"_private.{uMod}.0.", imports := uPub.sourceImports }

/-- Collect `UnitStep` metadata for every listed unit and the current module. -/
def collectProgramSteps (name : Name) (input : ProgramBridgeInput) : CommandElabM (List UnitStep) :=
  do
  let env ← getEnv
  unless input.units.eraseDups.length == input.units.length do
    throwError "`{name}` lists duplicate units in `units [...]`"
  let steps ← input.units.dropLast.mapM (publishedUnitStep env)
  let curStep ←
    if env.contains (env.mainModule ++ `unit_realizes) then
      publishedUnitStep env env.mainModule
    else
      unless (unprovedFns env).isEmpty do
        throwError "current module still has unproved functions: {unprovedFns env}"
      let curFns := moduleFns env
      let curPubSyms := curFns.filter (!isPrivateName ·.name) |>.map (·.sym)
      let coreModule ← liftCoreM currentModule
      let (curPrefix, exportsName) := (name ++ `_cur, name ++ `_curExports)
      liftTermElabM do
          unless (← getEnv).contains exportsName do
            addMpDef exportsName (mkApp (tc ``List [.zero]) (tc ``String)) (toExpr curPubSyms)
                (expose := true)
      let (exportsExpr, curPriv) := (tc exportsName, s!"_private.{env.mainModule}.0.")
      let some bridge ←
        liftTermElabM (publishUnitBridge curPrefix exportsExpr coreModule curFns curPriv) |
        throwError "cannot build unit bridge for current module `{env.mainModule}` \
            (check that all functions are proved and non-generic)"
      pure {
            prefixName := curPrefix, exportsExpr, exportSyms := curPubSyms
            privPrefix := curPriv, imports := bridge.imports }
  return steps ++ [curStep]

/-- Define `contracts`, `meaning`, `specs`, `coreInvariant`, and `programSpecs` for `name`, and
compute the per-step `specAccs` and contract-cover proofs. -/
def defineProgramBridgeDefs (name : Name) (input : ProgramBridgeInput) (steps : List UnitStep) :
    TermElabM ProgramBridgeDefs := do
  let widthTy := tc ``Core.Width
  let envFnTy := fnArrow (tc ``Millipede.Oracle) (tc ``Core.Env)
  let contractMapTy := fnArrow (tc ``String) (tc ``Core.Contract)
  let mut contractAccs : List Expr := [tc ``emptyContractMap]
  for step in steps do
    contractAccs :=
      contractAccs ++ [mkApp (tc (step.prefixName ++ `contracts)) contractAccs.getLast!]
  let contractsName := name ++ `contracts
  addStatement contractsName contractMapTy contractAccs.getLast! (expose := false)
      (noncomputable_ := true)
  let finalContracts := tc contractsName
  let meaningName := name ++ `meaning
  let meaningVal ←
    withLocalDeclD `__mp_w widthTy fun w => do
        let m :=
          steps.foldl (init := tc ``emptyMeaningEnv) fun acc step =>
            mkApp2 (tc (step.prefixName ++ `extendMeaning)) w acc
        mkLambdaFVars #[w] m
  addStatement meaningName (fnArrow widthTy envFnTy) meaningVal (expose := false) (noncomputable_ :=
      true)
  let mut specAccs : List Expr := [tc ``emptySpecsMap]
  for step in steps do
    specAccs :=
      specAccs ++ [mkApp2 (tc (step.prefixName ++ `extendSpecs)) finalContracts specAccs.getLast!]
  let specsName := name ++ `specs
  addStatement specsName (tc ``Core.Specs) specAccs.getLast! (expose := false) (noncomputable_ :=
      true)
  let rootTy ← mtyLeanExpr input.root
  let dataInst ← synthInstance (mkApp (tc ``Data) rootTy)
  let invConst := tc (name ++ `Invariant)
  let coreInvName := name ++ `coreInvariant
  let coreInvVal ←
    withLocalDeclD `__mp_val (tc ``Core.Val) fun val =>
        mkLambdaFVars #[val] (mkApp4 (tc ``coreInvariant) rootTy dataInst invConst val)
  addStatement coreInvName (fnArrow (tc ``Core.Val) (mkSort .zero)) coreInvVal (expose := true)
      (noncomputable_ := false)
  let progSpecsName := name ++ `programSpecs
  let progSpecsVal :=
    mkApp3 (tc `Millipede.Link.ProgramSpecs.mk) finalContracts (tc specsName) (tc coreInvName)
  addStatement progSpecsName (tc `Millipede.Link.ProgramSpecs) progSpecsVal (expose := true)
      (noncomputable_ := true)
  let coversList ←
    (List.range steps.length).mapM fun i => proveStepCovers steps contractAccs i finalContracts
  return {
      finalContracts, meaningName, specsName, progSpecsName
      rootTy, dataInst, invConst, specAccs, coversList }

/-- Build `∀ fns sp, UnitFnsRealize w finalContracts sp fns → FnsRealize w finalContracts sp fns`
by list recursion. -/
def buildFnsRealizeConv (w finalContracts : Expr) : TermElabM Expr := do
  let coreFnTy := tc ``Core.Fn
  let listFnTy := mkApp (tc ``List [.zero]) coreFnTy
  let specsTy := tc ``Core.Specs
  let motiveFn ←
    withLocalDeclD `__mp_fns listFnTy fun fns =>
        withLocalDeclD `__mp_sp specsTy fun sp => do
          mkLambdaFVars #[fns]
              (←
                mkForallFVars #[sp]
                    (fnArrow (mkApp4 (tc ``UnitFnsRealize) w finalContracts sp fns)
                      (mkApp4 (tc `Millipede.Link.FnsRealize) w finalContracts sp fns)))
  let hNil ←
    withLocalDeclD `__mp_sp specsTy fun sp => do
        let nilList ← mkListLit coreFnTy []
        withLocalDeclD `__mp_h (mkApp4 (tc ``UnitFnsRealize) w finalContracts sp nilList) fun h =>
            mkLambdaFVars #[sp, h] (tc ``True.intro)
  let hCons ←
    withLocalDeclD `__mp_f coreFnTy fun f =>
        withLocalDeclD `__mp_rest listFnTy fun rest =>
          withLocalDeclD `__mp_ih (mkApp motiveFn rest) fun ih =>
            withLocalDeclD `__mp_sp specsTy fun sp => do
              let consList ← mkAppM ``List.cons #[f, rest]
              withLocalDeclD `__mp_h (mkApp4 (tc ``UnitFnsRealize) w finalContracts sp consList)
                  fun h => do
                  let h1 ← mkAppM ``And.left #[h]
                  let h2 ← mkAppM ``And.right #[h]
                  let stepSp :=
                    mkApp3 (tc `Millipede.Link.extendSpecs) finalContracts sp
                      (← mkListLit coreFnTy [f])
                  let pairPrf ← mkAppM ``And.intro #[h1, mkApp2 ih stepSp h2]
                  mkLambdaFVars #[f, rest, ih, sp, h] pairPrf
  return mkApp4 (tc ``List.rec [.zero, .zero]) coreFnTy motiveFn hNil hCons

/-- Advance `Sources` across one `UnitStep`. -/
def buildSourcesStepProof (w convFn : Expr) (defs : ProgramBridgeDefs) (steps : List UnitStep)
    (idx : Nat) (step : UnitStep) (curMeaning srcProof : Expr) : TermElabM (Expr × Expr) := do
  let hCov := defs.coversList[idx]!
  let nextMeaning := mkApp2 (tc (step.prefixName ++ `extendMeaning)) w curMeaning
  let argsBase := #[w, defs.finalContracts, curMeaning, defs.specAccs[idx]!, hCov]
  let hEx ←
    if step.imports.isEmpty then
      pure <| mkAppN (tc (step.prefixName ++ `unit_realizes)) argsBase
    else
      let mut impSpecsList : List Expr := []
      let mut impContractsList : List Expr := []
      for (impSym, impSig) in step.imports do
        let some defIdx := (steps.take idx).findIdx? (·.exportSyms.contains impSym)
          | throwError "import `{impSym}` of `{step.prefixName}` was not found in earlier units"
        let some spProof ←
          proveSpecsAt steps defs.specAccs defs.finalContracts defIdx idx impSym
              (toExpr
                impSig) | throwError "cannot resolve spec of imported `{impSym}` in `{step.prefixName}`"
        let some hcProof ←
          proveContractEqFromCovers steps[defIdx]! defs.finalContracts defs.coversList[defIdx]!
              impSym | throwError "cannot resolve contract of imported `{impSym}` in `{step.prefixName}`"
        impSpecsList := impSpecsList ++ [spProof]
        impContractsList := impContractsList ++ [hcProof]
      pure <|
          mkAppN (tc (step.prefixName ++ `unit_realizes))
            (argsBase ++ #[← conjIntro impSpecsList, ← conjIntro impContractsList])
  let exTy ← inferType hEx
  unless exTy.isAppOfArity ``Exists 2 do
    throwError "unexpected `unit_realizes` conclusion"
  let exPred := exTy.appArg!
  let goalNext :=
    mkApp4 (tc `Millipede.Link.Sources) w defs.finalContracts nextMeaning defs.specAccs[idx + 1]!
  let envFnTy := fnArrow (tc ``Millipede.Oracle) (tc ``Core.Env)
  let stepFn ←
    withLocalDeclD `__mp_mod (tc ``Core.Module) fun mod => do
        withLocalDeclD `__mp_hconj (exPred.beta #[mod]) fun hConj => do
            let #[hEqM, hEqS, hImp, hFns] := ← conjProjs hConj 4 | unreachable!
            let modFns := mkApp (tc ``Core.Module.fns) mod
            let impSpecsMod :=
              mkApp2 (tc `Millipede.Link.importSpecs) defs.finalContracts
                (mkApp (tc ``Core.Module.imports) mod)
            let rawAdd :=
              mkAppN (tc `Millipede.Link.Sources.add)
                #[w, defs.finalContracts, curMeaning, defs.specAccs[idx]!, mod, srcProof, hImp,
                  mkApp3 convFn modFns impSpecsMod hFns]
            let hEqMSym ← mkEqSymm hEqM
            let hEqSSym ← mkEqSymm hEqS
            let stepBody :=
              mkAppN (tc ``subst_binary)
                #[envFnTy, tc ``Core.Specs,
                  mkApp2 (tc `Millipede.Link.Sources) w defs.finalContracts, ← eqLhsOf hEqMSym,
                  nextMeaning,
                  mkApp3 (tc `Millipede.Link.extendSpecs) defs.finalContracts defs.specAccs[idx]!
                    modFns,
                  defs.specAccs[idx + 1]!, hEqMSym, hEqSSym, rawAdd]
            mkLambdaFVars #[mod, hConj] stepBody
  let nextProof ←
    mkAppOptM ``Exists.elim
        #[some (tc ``Core.Module), some exPred, some goalNext, some hEx, some stepFn]
  return (nextMeaning, nextProof)

/-- Build and register `p.sources`. -/
def buildSourcesTheorem (name : Name) (defs : ProgramBridgeDefs) (steps : List UnitStep) :
    TermElabM Unit := do
  let widthTy := tc ``Core.Width
  let sourcesTy ←
    withLocalDeclD `__mp_w widthTy fun w =>
        mkForallFVars #[w]
          (mkApp4 (tc `Millipede.Link.Sources) w defs.finalContracts (mkApp (tc defs.meaningName) w)
            (tc defs.specsName))
  let sourcesVal ←
    withLocalDeclD `__mp_w widthTy fun w => do
        let convFn ← buildFnsRealizeConv w defs.finalContracts
        let mut curMeaning := tc ``emptyMeaningEnv
        let mut srcProof ←
          mkAppOptM `Millipede.Link.Sources.empty #[some w, some defs.finalContracts]
        for (step, idx) in steps.zipIdx do
          (curMeaning, srcProof) ←
            buildSourcesStepProof w convFn defs steps idx step curMeaning srcProof
        mkLambdaFVars #[w] srcProof
  addPublicTheorem (name ++ `sources) sourcesTy sourcesVal

/-- Build the raw `∀ …` type of `initEstablishes` (`isStep = false`) or `stepPreserves`
(`isStep = true`). -/
def transitionHypType (isStep : Bool) (rootTy invConst preExpr tcVar : Expr) (decl : FnDecl) :
    TermElabM Expr := do
  if !decl.effectful then
    let pTy := mkApp2 (tc ``Prod [.zero, .zero]) (tc ``Unit) rootTy
    return ←
        withLocalDeclD `__mp_r rootTy fun r =>
            withLocalDeclD `__mp_r' pTy fun r' => do
              let hEq ← mkEq (mkApp (tc decl.name) r) (← mkAppM ``Option.some #[r'])
              let snd ← mkAppOptM ``Prod.snd #[some (tc ``Unit), some rootTy, some r']
              let body :=
                if isStep then fnArrow (mkApp invConst r) (fnArrow hEq (mkApp invConst snd))
                else fnArrow hEq (mkApp invConst snd)
              mkForallFVars #[r, r'] body
  let postFn := tc (decl.name ++ `Post)
  withLocalDeclD `__mp_r rootTy fun r =>
      withLocalDeclD `__mp_r' rootTy fun r' =>
        withLocalDeclD `__mp_world (tc ``Millipede.World) fun world =>
          withLocalDeclD `__mp_ev (mkApp (tc ``List [.zero]) (tc ``Millipede.Event)) fun ev => do
            let hGuard := if isStep then mkApp invConst r else mkApp preExpr r
            let hPost :=
              mkAppN postFn #[r, tc ``Unit.unit, r', world, ev, mkApp (tc ``Toolchain.width) tcVar]
            let cutSnd ←
              mkAppM ``Prod.snd
                  #[mkApp2 (tc ``Link.Reactor.cutAtExit) (mkApp (tc ``Toolchain.exits) tcVar) ev]
            let hCont ← mkEq cutSnd (tc ``Bool.false)
            mkForallFVars #[r, r', world, ev]
                (fnArrow hGuard (fnArrow hPost (fnArrow hCont (mkApp invConst r'))))

/-- Build the `initRequires` or `stepRequires` obligation type. -/
def preHypType (isStep : Bool) (rootTy invConst preExpr : Expr) : TermElabM Expr :=
  withLocalDeclD `__mp_r rootTy fun r =>
    mkForallFVars #[r]
      (if isStep then fnArrow (mkApp invConst r) (mkApp preExpr r) else mkApp preExpr r)

/-- Collect the non-trivial user obligation hypotheses for `sourceObligations_of`. -/
def buildObligationHyps (name : Name) (envNow : Environment)
    (rootTy invConst initPre stepPre : Expr) (initDecl stepDecl : FnDecl)
    (initPreTrivial stepPreTrivial invTrivial : Bool) :
    TermElabM (List (Name × (Expr → TermElabM Expr))) := do
  let mut hyps : List (Name × (Expr → TermElabM Expr)) := []
  unless initPreTrivial do
    let ty ← preHypType false rootTy invConst initPre
    hyps := hyps ++ [(`initRequires, fun (_ : Expr) => pure ty)]
  unless stepPreTrivial do
    let ty ← preHypType true rootTy invConst stepPre
    hyps := hyps ++ [(`stepRequires, fun (_ : Expr) => pure ty)]
  unless invTrivial do
    let pairs : List (Bool × Expr × FnDecl) :=
      [(false, initPre, initDecl), (true, stepPre, stepDecl)]
    for (isStep, preExpr, decl) in pairs do
      let hypName := if isStep then `stepPreserves else `initEstablishes
      let thmName := if isStep then name ++ `StepPreserves else name ++ `InitEstablishes
      let mkTy : Expr → TermElabM Expr :=
        if !decl.effectful && envNow.contains thmName then fun _ => pure (tc thmName)
        else fun tcVar => transitionHypType isStep rootTy invConst preExpr tcVar decl
      hyps := hyps ++ [(hypName, mkTy)]
  return hyps

/-- Build the `initEstablishes` (`isStep = false`) or `stepPreserves` (`isStep = true`) proof term
for `Link.SourceObligations.mk`. -/
def buildReactorTransitionProof (isStep : Bool)
    (rootTy dataInst entryExpr finalContracts tcVar invConst preExpr surjProof : Expr)
    (decl : FnDecl) (hContract hPre : Expr) (bound : Std.HashMap Name Expr) : TermElabM Expr := do
  let w := mkApp (tc ``Toolchain.width) tcVar
  let exits := mkApp (tc ``Toolchain.exits) tcVar
  let projName := if isStep then ``Link.ProgramEntry.step else ``Link.ProgramEntry.init
  let hypName := if isStep then `stepPreserves else `initEstablishes
  let hEns ← buildReactorEns entryExpr finalContracts w projName decl hContract
  let hUser ←
    match bound.get? hypName with
    | some v =>
      pure v
    | none =>
      proveTrivialForall (← transitionHypType isStep rootTy invConst preExpr tcVar decl)
  if !decl.effectful then
    let hSpec ←
      withLocalDeclD `__mp_r rootTy fun r =>
          withLocalDeclD `__mp_hp (mkApp preExpr r) fun hp => do
            mkLambdaFVars #[r, hp]
                (← mkAppM ``spec_is_some #[mkApp (tc (decl.name ++ `spec)) r, hp])
    let thmName := if isStep then ``stepPreserves_pure else ``initEstablishes_pure
    let preArgs := if isStep then #[hPre] else #[surjProof, hPre]
    return mkAppN (tc thmName)
        (#[w, exits, entryExpr, rootTy, dataInst, finalContracts, invConst, preExpr,
            tc decl.name] ++
          preArgs ++
          #[hSpec, hEns, hUser])
  let thmName := if isStep then ``stepPreserves_effect else ``initEstablishes_effect
  let preArgs := if isStep then #[hPre] else #[surjProof, hPre]
  return mkAppN (tc thmName)
      (#[w, exits, entryExpr, rootTy, dataInst, finalContracts, invConst, preExpr,
          tc (decl.name ++ `Post)] ++
        preArgs ++
        #[hEns, hUser])

/-- Build and register `p.sourceObligations_of`. -/
def buildSourceObligationsTheorem (name : Name) (input : ProgramBridgeInput)
    (initDecl stepDecl : FnDecl) (steps : List UnitStep) (defs : ProgramBridgeDefs)
    (initDefIdx stepDefIdx : Nat) (surjProof hInitContract hStepContract : Expr) : TermElabM Unit :=
  do
  let envNow ← getEnv
  let entryExpr := tc name
  let reactorSigExpr := mkApp (tc ``Link.ProgramEntry.reactorSig) entryExpr
  let some hInitSpec ←
    proveSpecsAt steps defs.specAccs defs.finalContracts initDefIdx steps.length input.entry.init
        reactorSigExpr | throwError "cannot resolve `{input.entry.init}` in `{defs.specsName}`"
  let some hStepSpec ←
    proveSpecsAt steps defs.specAccs defs.finalContracts stepDefIdx steps.length input.entry.step
        reactorSigExpr | throwError "cannot resolve `{input.entry.step}` in `{defs.specsName}`"
  let trivialPred ← withLocalDeclD `__mp_r defs.rootTy fun r => mkLambdaFVars #[r] (tc ``True)
  let (initPre, stepPre) := (tc (initDecl.name ++ `Pre), tc (stepDecl.name ++ `Pre))
  let initPreTrivial ← withTransparency .all (isDefEq initPre trivialPred)
  let stepPreTrivial ← withTransparency .all (isDefEq stepPre trivialPred)
  let invTrivial ← withTransparency .all (isDefEq defs.invConst trivialPred)
  let hyps ←
    buildObligationHyps name envNow defs.rootTy defs.invConst initPre stepPre initDecl stepDecl
        initPreTrivial stepPreTrivial invTrivial
  let obProof ←
    withLocalDecl `toolchain .implicit (tc ``Millipede.Toolchain) fun tcVar =>
        withObligationHyps tcVar hyps {} #[] fun bound fvars => do
          let w := mkApp (tc ``Toolchain.width) tcVar
          let hFunctions := mkApp (tc (name ++ `sources)) w
          let hInitPre ←
            match bound.get? `initRequires with
            | some v =>
              pure v
            | none =>
              proveTrivialForall (← preHypType false defs.rootTy defs.invConst initPre)
          let hStepPre ←
            match bound.get? `stepRequires with
            | some v =>
              pure v
            | none =>
              proveTrivialForall (← preHypType true defs.rootTy defs.invConst stepPre)
          let hInitReqFn ←
            buildCoreRequiresFn defs.rootTy defs.dataInst defs.finalContracts w initDecl
                hInitContract initPre
          let hStepReqFn ←
            buildCoreRequiresFn defs.rootTy defs.dataInst defs.finalContracts w stepDecl
                hStepContract stepPre
          let hInitRequires :=
            mkAppN (tc ``initRequires_of)
              #[w, entryExpr, defs.rootTy, defs.dataInst, defs.finalContracts, initPre, surjProof,
                hInitReqFn, hInitPre]
          let hStepRequires :=
            mkAppN (tc ``stepRequires_of)
              #[w, entryExpr, defs.rootTy, defs.dataInst, defs.finalContracts, defs.invConst,
                stepPre, hStepReqFn, hStepPre]
          let hInitEstablishes ←
            buildReactorTransitionProof false defs.rootTy defs.dataInst entryExpr
                defs.finalContracts tcVar defs.invConst initPre surjProof initDecl hInitContract
                hInitPre bound
          let hStepPreserves ←
            buildReactorTransitionProof true defs.rootTy defs.dataInst entryExpr defs.finalContracts
                tcVar defs.invConst stepPre surjProof stepDecl hStepContract hStepPre bound
          let body :=
            mkAppN (tc `Millipede.Link.SourceObligations.mk)
              #[tcVar, mkApp (tc defs.meaningName) w, entryExpr, tc defs.progSpecsName, hFunctions,
                hInitSpec, hStepSpec, hInitRequires, hInitEstablishes, hStepRequires,
                hStepPreserves]
          let concl :=
            mkApp4 (tc `Millipede.Link.SourceObligations) tcVar (mkApp (tc defs.meaningName) w)
              entryExpr (tc defs.progSpecsName)
          return (← mkForallFVars (#[tcVar] ++ fvars) concl,
              ← mkLambdaFVars (#[tcVar] ++ fvars) body)
  addPublicTheorem (name ++ `sourceObligations_of) obProof.1 obProof.2

/-- Build the unit-level `Sources` bridges, `meaning`, `contracts`, `specs`, `programSpecs`,
`sources`, `contracts_eq`, and `sourceObligations_of` for the declared program `name`. Throws an
explicit error if any obligation or unit bridge is missing. -/
def buildProgramBridgeFor (name : Name) (input : ProgramBridgeInput) : CommandElabM Unit := do
  let env ← getEnv
  if env.contains (name ++ `sourceObligations_of) then
    return ()
  let linkRequired :=
    [`Millipede.Link.ProgramSpecs, `Millipede.Link.ProgramSpecs.mk, `Millipede.Link.Sources,
      `Millipede.Link.Sources.empty, `Millipede.Link.Sources.add, `Millipede.Link.FnsRealize,
      `Millipede.Link.extendSpecs, `Millipede.Link.importSpecs, `Millipede.Link.calleeSpecs,
      `Millipede.Link.fnSpec, `Millipede.Link.SourceObligations,
      `Millipede.Link.SourceObligations.mk]
  unless linkRequired.all env.contains do
    throwError "cannot build `{name}` obligations: import `Millipede.Link.Headline` \
      (e.g. via `Millipede.Link.Traces` or `Millipede.Link.Compose`)"
  let some initDecl := findFn? env input.initName
    | throwError "`{input.initName}` is not a Millipede function"
  let some stepDecl := findFn? env input.stepName
    | throwError "`{input.stepName}` is not a Millipede function"
  let steps ← collectProgramSteps name input
  let some initDefIdx := steps.findIdx? (·.exportSyms.contains input.entry.init)
    | throwError "`{input.entry.init}` is not a public export of `{name}`'s units"
  let some stepDefIdx := steps.findIdx? (·.exportSyms.contains input.entry.step)
    | throwError "`{input.entry.step}` is not a public export of `{name}`'s units"
  let some surjProof ← liftTermElabM (proveRootSurj input.root (toExpr input.entry.root)) |
    throwError "cannot automatically prove core-value surjectivity (`DataSurj`) for root type \
        `{input.root.display}`"
  liftTermElabM do
      let defs ← defineProgramBridgeDefs name input steps
      buildSourcesTheorem name defs steps
      let some hInitContract ←
        proveContractEqFromCovers steps[initDefIdx]! defs.finalContracts
            defs.coversList[initDefIdx]!
            input.entry.init | throwError "cannot prove `contracts` equality for `{input.entry.init}`"
      let some hStepContract ←
        proveContractEqFromCovers steps[stepDefIdx]! defs.finalContracts
            defs.coversList[stepDefIdx]!
            input.entry.step | throwError "cannot prove `contracts` equality for `{input.entry.step}`"
      let contractsEqVal ← conjIntro [hInitContract, hStepContract]
      addPublicTheorem (name ++ `contracts_eq) (← inferType contractsEqVal) contractsEqVal
      buildSourceObligationsTheorem name input initDecl stepDecl steps defs initDefIdx stepDefIdx
          surjProof hInitContract hStepContract

/-- Attempt `buildProgramBridgeFor` automatically during `mp program`, rolling back all state if
any unit bridge or obligation is missing or unsupported. -/
def tryBuildProgramBridgeFor (name : Name) (input : ProgramBridgeInput) : CommandElabM Unit := do
  let savedCmd ← get
  let savedTerm ← liftTermElabM saveState
  try
    modify fun s => { s with messages := {} }
    buildProgramBridgeFor name input
    let ok := !(← get).messages.hasErrors
    modify fun s => { s with messages := savedCmd.messages }
    unless ok do
      liftTermElabM (restoreState savedTerm)
      set savedCmd
  catch _ =>
    liftTermElabM (restoreState savedTerm)
    set savedCmd

end Millipede.Meta
