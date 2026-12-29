module

public import Millipede.Meta.Sealed
public import Millipede.Meta.MonitorStep
public import Millipede.Meta.Carry
public import Millipede.Meta.Frame
public meta import Millipede.Meta.Sealed
public meta import Millipede.Meta.MonitorStep

/-!
# The proofs that `mp def` and `mp prove` make

`mp def` tries to prove `f.spec` with `vcgen` and `grind`, through the tactic `autoTactic`.
When it succeeds it also proves `f.safe : f.SafeGoal` and `f.contract : f.Contract` from `f.spec`
and `f.denote_eq`, and when it fails it reports the goals left, which `mp prove f by tac` proves.
`f.safe` also follows from the interval analysis, or from a triple that says only that the normal
form gives a result. `tryProve` runs a tactic on a statement and adds the theorem through
`addProof`, which `checkSealed` checks and which records it as a contract theorem.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Command Term Meta
open Millipede.Core

/-- Reduce projections of opaque structure setters `T.set_<f>` in O(1) without unfolding them:
`(T.set_f s v).f` reduces to `v`, and `(T.set_f s v).g` (`g ≠ f`) reduces to `s.g`. -/
dsimproc [simp]setterProj (_) := fun e => do
  let .const fn us := e.getAppFn | return .continue
  let some info ← getProjectionFnInfo? fn | return .continue
  let args := e.getAppArgs
  if args.size != info.numParams + 1 then
    return .continue
  let arg := args.back!
  let .const setterName _ := arg.getAppFn | return .continue
  let structName := info.ctorName.getPrefix
  let some setField := parseSetterName? structName setterName | return .continue
  let env ← getEnv
  unless isStructure env structName && (getStructureFields env structName).contains setField do
    return .continue
  let argArgs := arg.getAppArgs
  if argArgs.size != info.numParams + 2 then
    return .continue
  let (base, val) := (argArgs[info.numParams]!, argArgs[info.numParams + 1]!)
  if fn == structName ++ setField then
    return .visit val
  return .visit (mkAppN (.const fn us) (args.set! info.numParams base))

/-- Collect data from loops in `b` in pre-order according to `onLoop`. -/
partial def collectLoops {α : Type} (onLoop : Name → List St → MetaM (Option α)) (b : List St) :
    MetaM (List α) :=
  b.foldlM (init := []) fun acc st => do
    -- each arm gives its value with `pure`, since a `return` in an arm would leave the fold's step
    let loops ←
      match st with
      | .ite _ t e =>
        pure ((← collectLoops onLoop t) ++ (← collectLoops onLoop e))
      | .matchEnum _ arms =>
        arms.foldlM (init := []) fun a (.mk _ _ _ _ armBody) =>
            return a ++ (← collectLoops onLoop armBody)
      | .loop _ name _ _ _ _ body =>
        let inner ← collectLoops onLoop body
        pure ((← onLoop name body).elim inner (· :: inner))
      | _ =>
        pure []
    return acc ++ loops

/-- The loops of a block without an `invariant` clause, in the order `vcgen` meets them, each with
whether it carries the world, as a loop of an effectful function that calls the world does. A loop
with a clause carries its invariant in the normal form, so `vcgen` asks for none. -/
def loopWorlds (effectful : Bool) (b : List St) : MetaM (List Bool) :=
  collectLoops (b := b) fun name body =>
    if LoopClause.hasClause name then pure none
    else some <$> (if effectful then (blockCallees body).anyM isEffectful else pure false)

/-- The field path from the root of `p`, stopping at any array index. -/
def fieldPath : Pl → List Name
  | .var .. => []
  | .deref base _ => fieldPath base
  | .field base _ f _ => fieldPath base ++ [f]
  | .index base _ _ => fieldPath base

/-- The variable names and field paths mutated in `b`, directly or via `&mut`. -/
def mutatedPaths (b : List St) : Array (Name × List Name) :=
  Translate.mutatedPlaces b fun p => (p.root.1, fieldPath p)

/-- For each loop in `b` without an `invariant` clause, in pre-order, the variable names and
field paths mutated in its body. -/
def collectAutoLoopMuts (b : List St) : MetaM (List (Array (Name × List Name))) :=
  collectLoops (b := b) fun name body =>
    pure (if LoopClause.hasClause name then none else some (mutatedPaths body))

/-- Encode `collectAutoLoopMuts` output into a compact string for `mp_auto_loops`. -/
def encodeAutoLoopMuts (loops : List (Array (Name × List Name))) : String :=
  String.intercalate "|" <|
    loops.map fun muts =>
      String.intercalate ";" <|
        muts.toList.map fun (v, path) =>
          let p := if path.isEmpty then "*" else String.intercalate "." (path.map (·.toString))
          s!"{v}:{p}"

/-- Decode the string produced by `encodeAutoLoopMuts`. -/
def decodeAutoLoopMuts (s : String) : List (Array (Name × List Name)) :=
  if s.isEmpty then []
  else
    (s.splitOn "|").map fun loopStr =>
      if loopStr.isEmpty then #[]
      else
        (loopStr.splitOn ";").toArray.filterMap fun entry =>
          match entry.splitOn ":" with
          | [v, p] =>
            some (Name.mkSimple v, if p == "*" then [] else (p.splitOn ".").map Name.mkSimple)
          | _ => none

def nonUserStructNames : List Name :=
  [``Prod, ``Millipede.Arr, ``Vector, ``Millipede.Slice, ``Millipede.Window, ``Subtype, ``PUnit,
    ``Unit]

/-- Equalities `eS.f = eInit.f` for every non-ghost field (or nested field) `f` of `ty` that is
not mutated in `varMuts`. -/
partial def unmutatedFieldEqs (varMuts : Array (List Name)) (eS eInit ty : Expr)
    (path : List Name := []) : MetaM (Array Expr) := do
  if varMuts.any (· == path) then
    return #[]
  let ty ← whnfR (← instantiateMVars ty)
  if ← isProp ty then
    return #[]
  let .const structName _ := ty.getAppFn | return #[]
  let env ← getEnv
  unless isStructure env structName && !nonUserStructNames.contains structName do
    return #[]
  let fields ←
    try
      structFieldTypesAt structName ty.getAppArgs
    catch _ =>
      return #[]
  let mut eqs := #[]
  for (f, fTy) in fields do
    let fPath := path ++ [f]
    if varMuts.any (· == fPath) then
      continue
    let (sProj, initProj) := (← mkProjection eS f, ← mkProjection eInit f)
    if varMuts.any (fPath.isPrefixOf ·) then
      eqs := eqs ++ (← unmutatedFieldEqs varMuts sProj initProj fTy fPath)
    else
      unless ← isProp fTy do
        eqs := eqs.push (← mkEq sProj initProj)
  return eqs

/-- Extract `(varName, projOfSt)` bindings from the top of a loop body `b`. -/
def carriedOfBody (st b : Expr) : Array (Name × Expr) :=
  Id.run do
    let mut b := b
    let mut out := #[]
    repeat
      let .letE n _ v rest _ := b | break
      let v' := (LoopClause.named? v).elim v (·.2)
      unless LoopClause.isProjOf st v' do
        break
      out := out.push (n.eraseMacroScopes, v')
      b := rest.instantiate1 v'
    return out

/-- Build the synthesized invariant `fun pref suff s => ...` for a `Loop.run` without an
`invariant` clause, carrying `Guarded.rel` from loop entry for `guardedParams`, unmutated field
equalities from `muts`, and world extension/admission when `worldWidth?` is given. -/
def buildAutoInv (muts : Array (Name × List Name)) (guardedParams : List Name)
    (worldWidth? : Option (Expr × Expr)) (α ρ β init body : Expr) : MetaM Expr := do
  let listTy ← mkAppM ``List #[α]
  let sTy ← mkAppM ``Prod #[← mkAppM ``Option #[ρ], β]
  let lam := (LoopClause.named? body).elim body (·.2)
  withLocalDeclD `pref listTy fun pref =>
      withLocalDeclD `suff listTy fun suff =>
        withLocalDeclD `s sTy fun sVar => do
          let .lam _ _ (.lam _ _ b _) _ := lam
            | return ← mkLambdaFVars #[pref, suff, sVar] (Lean.mkConst ``True)
          withLocalDeclD `i α fun i => do
              let sSnd ← mkAppM ``Prod.snd #[sVar]
              let mut conjuncts : Array Expr := #[]
              if let some (world, width) := worldWidth? then
                let wCur ← mkAppM ``Prod.fst #[sSnd]
                let evEq ←
                  withLocalDeclD `__mp_ev (Lean.mkConst ``Millipede.World) fun ev => do
                      let wApp ← mkAppM ``HAppend.hAppend #[world, ev]
                      mkAppM ``Exists #[← mkLambdaFVars #[ev] (← mkEq wCur wApp)]
                let holds ← mkAppM ``Millipede.Guard.Tracks.holds #[width, sSnd]
                conjuncts := conjuncts.push evEq |>.push holds
              for (varName, projS) in carriedOfBody sSnd (b.instantiateRev #[i, sSnd]) do
                let projInit := projS.replace fun e => if e == sSnd then some init else none
                let varTy ← inferType projS
                if guardedParams.contains varName then
                  try
                    conjuncts :=
                      conjuncts.push (← mkAppM ``Millipede.Guarded.rel #[projInit, projS])
                  catch _ =>
                    pure ()
                let varMuts := muts.filter (·.1 == varName) |>.map (·.2)
                conjuncts := conjuncts ++ (← unmutatedFieldEqs varMuts projS projInit varTy)
              let invBody ←
                if conjuncts.isEmpty then
                  pure (Lean.mkConst ``True)
                else
                  conjuncts.pop.foldrM (init := conjuncts.back!) fun h acc => mkAppM ``And #[h, acc]
              mkLambdaFVars #[pref, suff, sVar] invBody

partial def rewriteLoopAutoExpr (guardedParams : List Name) (worldWidth? : Option (Expr × Expr))
    (e : Expr) : StateT (List (Array (Name × List Name)) × List Bool) MetaM Expr := do
  let recExpr := rewriteLoopAutoExpr guardedParams worldWidth?
  match e with
  | .lam n t b bi =>
    withLocalDecl n bi t fun x => return .lam n t ((← recExpr (b.instantiate1 x)).abstract #[x]) bi
  | .letE n t v b nondep =>
    let v' ← recExpr v
    withLetDecl n t v' fun x =>
        return .letE n t v' ((← recExpr (b.instantiate1 x)).abstract #[x]) nondep
  | .mdata d b =>
    return .mdata d (← recExpr b)
  | .proj s i b =>
    return .proj s i (← recExpr b)
  | .app .. =>
    match e.getAppFnArgs with
    | (``Millipede.Loop.run, #[α, ρ, β, inst, range, limit, init, body]) =>
      let (mutsList, worldsList) ← get
      let (muts, restMuts) :=
        match mutsList with
        | h :: t => (h, t)
        | [] => (#[], [])
      let (hasWorld, restWorlds) :=
        match worldsList with
        | h :: t => (h, t)
        | [] => (false, [])
      set (restMuts, restWorlds)
      let (range', init', body') := (← recExpr range, ← recExpr init, ← recExpr body)
      let inv ←
        buildAutoInv muts guardedParams (if hasWorld then worldWidth? else none) α ρ β init' body'
      return mkAppN (mkConst ``Millipede.Loop.runAuto)
          #[α, ρ, β, inst, range', limit, init', body', inv]
    | _ =>
      e.withApp fun f args => return mkAppN (← recExpr f) (← args.mapM recExpr)
  | _ =>
    return e

/-- `mp_auto_loops muts worlds [guarded...]` rewrites every `Loop.run` in the goal into
`Loop.runAuto` with an automatically synthesized invariant carrying `Guarded.rel` from loop entry,
unmutated field equalities, and (when `world` and `width` are given) world extension/admission. -/
syntax (name := mpAutoLoops)
  "mp_auto_loops " ident str str (" (" ident ident ")")? (" [" ident,* "]")? : tactic

@[tactic mpAutoLoops]
def evalMpAutoLoops : Tactic.Tactic := fun stx => do
  let fnName ← realizeGlobalConstNoOverload stx[1]
  let mutsList := decodeAutoLoopMuts (stx[2].isStrLit?.getD "")
  let worldsStr := stx[3].isStrLit?.getD ""
  let worldsList := if worldsStr.isEmpty then [] else (worldsStr.splitOn ",").map (· == "1")
  let guardedParams : List Name :=
    if stx[5].isNone then [] else (stx[5][1].getSepArgs.map (·.getId)).toList
  Tactic.liftMetaTactic fun goal =>
      goal.withContext do
        let worldWidth? ←
          if stx[4].isNone then
            pure none
          else
            let lctx ← getLCtx
            match lctx.findFromUserName? stx[4][1].getId,
              lctx.findFromUserName? stx[4][2].getId with
            | some wd, some cd =>
              pure (some (wd.toExpr, ← mkAppM ``Millipede.Core.Ctx.width #[cd.toExpr]))
            | _, _ =>
              pure none
        let target ← instantiateMVars (← goal.getType)
        let unfolded ← Core.betaReduce (← Meta.deltaExpand target (· == fnName))
        let (target', _) ←
          (rewriteLoopAutoExpr guardedParams worldWidth? unfolded).run (mutsList, worldsList)
        if target' != target then
          return [← goal.replaceTargetDefEq target']
        return [goal]

/-- The `simp` arguments naming `names`. -/
def simpArgs (names : Array Name) : MetaM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :=
  names.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkCIdent n):ident)

def grindParams (ids : Array Ident) : MetaM (Array (TSyntax ``Lean.Parser.Tactic.grindParam)) :=
  ids.mapM fun i => `(Lean.Parser.Tactic.grindParam| $i:ident)

def toValTerms (ys : Array Ident) : TermElabM (Array Term) :=
  ys.mapM fun y => `(Millipede.Data.toVal $y:ident)

def mkTuple (xs : Array Term) : TermElabM Term :=
  if xs.isEmpty then `(())
  else if xs.size == 1 then pure xs[0]! else `(($(xs[0]!), $(xs[1:].toArray),*))

def foldTuple (xs : Array Term) (init : Term) : TermElabM Term :=
  xs.foldrM (fun w acc => `(⟨$w, $acc⟩)) init

/-- Take apart every hypothesis that is a conjunction or an existential. -/
partial def splitHyps : Tactic.TacticM Unit := do
  let goal ← Tactic.getMainGoal
  let found ←
    goal.withContext do
        for decl in ← getLCtx do
          if decl.isImplementationDetail then
            continue
          let ty ← whnfR (← instantiateMVars decl.type)
          if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Exists 2 then
            return some decl.fvarId
        return none
  let some fvar := found | return
  let subgoals ← goal.cases fvar
  Tactic.setGoals (subgoals.toList.map (·.mvarId) ++ (← Tactic.getGoals).tail)
  splitHyps

/-- `mp_split_hyps` takes apart every hypothesis that is a conjunction or an existential. -/
elab "mp_split_hyps" : tactic => splitHyps

/-- `mp_same_ty` proves `a = b` of two terms equal by unfolding any definition, such as the Core
type `Data.ty T` and the literal type that a signature holds, with a proof whose type is the goal
itself. It discharges `Data.admits_of_fits` in `simp`, which refuses a proof of another type, and
it fails, without logging an error, on any goal that is not such an equation. -/
elab "mp_same_ty" : tactic => do
  let goal ← Tactic.getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  let some (_, a, b) := ty.eq? | throwError "`mp_same_ty` proves an equation"
  unless ← withTransparency .all (isDefEq a b) do
    throwError "`mp_same_ty`: the sides differ"
  goal.assign (← mkExpectedTypeHint (← mkEqRefl a) ty)
  Tactic.replaceMainGoal []

/-- The lemmas that instantiate the Core term of a generic function at the arguments its
statements are about, which replace each placeholder by a parameter's Lean variable. -/
def instLemmas : Array Name :=
  #[``Millipede.Core.Fn.inst, ``Millipede.Core.Sig.inst, ``Millipede.Core.Exp.inst,
    ``Millipede.Core.ExpList.inst, ``Millipede.Core.Place.inst, ``Millipede.Core.Atom.inst,
    ``Millipede.Core.Ty.inst, ``Millipede.Core.TyList.inst, ``Millipede.Core.Generic.natInst,
    ``Millipede.Core.Generic.typeHole, ``Millipede.Core.Generic.sizeHole,
    ``Millipede.Core.Generic.holeBase, ``List.map_cons, ``List.map_nil, ``List.getElem?_cons_zero,
    ``List.getElem?_cons_succ, ``Nat.add_sub_cancel_left, ``Nat.sub_self, ``and_true, ``true_and,
    ``and_false, ``false_and, ``ite_true, ``ite_false, ``and_self, ``reduceCtorEq]

/-- Shared lemmas reading admitted results and final values of a Core signature. -/
def admitsCoreLemmas : Array Name :=
  #[``Millipede.Core.Sig.admitsResult, ``Millipede.Core.admitsFinalList,
    ``Millipede.Core.Ty.isExclusive, ``Millipede.Core.Ty.admitsPassed, ``Bool.and_eq_true]

/-- The lemmas that show a callee's arguments admitted and its precondition met, and read the
result it gives back. -/
def calleeLemmas : Array Name :=
  admitsCoreLemmas ++
    #[``Millipede.Core.Sig.admitsArgs, ``Millipede.Core.admitsArgList, ``Millipede.Core.Scalar.size,
      ``Millipede.Core.Ty.admits_scalar_iff, ``Millipede.Data.toVal_i64,
      ``Millipede.Core.Ty.admits_unit_iff, ``Millipede.Data.toVal_u64, ``Millipede.Effect.spec,
      ``Millipede.Effect.exists_eq_toNat_u64_and, ``Millipede.Effect.exists_eq_toNat_u64,
      ``Prod.exists, ``Millipede.Effect.exists_eq_toNat_i64, ``List.cons.injEq,
      ``Millipede.Core.Val.scalar.injEq, ``List.isEmpty_iff, ``decide_eq_true_eq, ``beq_iff_eq,
      ``Millipede.toNat_lt_u64, ``Nat.mod_lt]

/-- Shared list-append, existential, and trace lemmas for `effectLemmas` and `worldLemmas`. -/
def worldAppendLemmas : Array Name :=
  #[``List.cons_append, ``List.nil_append, ``List.append_cancel_left_eq, ``exists_eq_left',
    ``exists_eq', ``exists_eq_left, ``and_true, ``true_and, ``List.length_cons, ``List.length_nil,
    ``Millipede.Trace.Calls]

/-- The lemmas that evaluate an extern call that passes and returns scalars, at a width that is
known, and read what the specification of an effectful function says of the world. -/
def effectLemmas : Array Name :=
  #[``Millipede.Core.Ctx.callExtern, ``Millipede.Core.Sig.syscallForm,
      ``Millipede.Core.externParams, ``Millipede.Core.externParam_scalar,
      ``Millipede.Core.externResult_scalar, ``Nat.reducePow, ``Millipede.Core.externFinals,
      ``List.getElem?_cons_zero, ``List.getElem?_cons_succ, ``Nat.mod_lt,
      ``Millipede.Core.Exp.eval.eq_19, ``Millipede.toNat_lt_u64,
      ``Millipede.Effect.externResult_unit, ``Millipede.Core.scalarWords,
      ``Millipede.Core.Scalar.size, ``Millipede.World.callExtern, ``Millipede.Core.Scalar.bytes,
      ``Millipede.Core.Width.bytes, ``Millipede.Core.Width.w32, ``Millipede.Core.Width.w64,
      ``Millipede.Data.toVal_u64, ``Millipede.Data.toVal_u8, ``Millipede.Data.toVal_bool,
      ``Millipede.Data.toVal_unit, ``Prod.mk.injEq, ``List.append_assoc, ``Option.some.injEq,
      ``ite_true, ``ite_false, ``Nat.reduceDiv, ``Nat.reduceLT, ``Nat.reduceLeDiff,
      ``Millipede.Effect.exists_toNat_u64, ``UInt64.toNat_inj, ``Millipede.Effect.exists_toNat_u8,
      ``Millipede.Data.toVal_i64, ``Millipede.Effect.exists_toNat_i64,
      ``Millipede.Effect.exists_eq_toNat_i64, ``Millipede.Core.Val.scalar.injEq] ++
    worldAppendLemmas

/-- The lemmas that read a goal about the world after a call, once its appends are regrouped to
the right: the events that a world extends another by found. -/
def worldLemmas : Array Name :=
  worldAppendLemmas ++
    #[``List.self_eq_append_right, ``List.append_right_eq_self, ``exists_eq, ``List.length_append,
      ``Millipede.Trace.always_append, ``Millipede.Trace.always_cons, ``Millipede.Trace.always_nil]

/-- The lemmas that read the fit of what an effectful call gives back, `Sig.admitsResult` of the
callee's signature, as the fit of each final value at its parameter's type. -/
def admittedLemmas : Array Name :=
  admitsCoreLemmas ++
    #[``ite_true, ``ite_false, ``List.isEmpty_nil, ``and_true, ``true_and, ``Bool.false_eq_true,
      ``Bool.and_true, ``reduceIte]

/-- `n` numbered identifiers with prefix `stem`. -/
def numberedIdents (stem : String) (n : Nat) : Array Ident :=
  (Array.range n).map fun k => mkIdent (.mkSimple s!"{stem}{k}")

/-- Right-associated product type `t₀ × t₁ × …`. -/
def foldProd (tys : Array Term) : TermElabM Term :=
  tys.pop.foldrM (init := tys.back!) fun t acc => `($t × $acc)

/-- Right-associated conjunction of `ps`, terminated by `dflt?` or `True` when empty. -/
def foldAnd (ps : Array Term) (dflt? : Option Term := none) : TermElabM Term :=
  match dflt? with
  | some d => ps.foldrM (init := d) fun p acc => `($p ∧ $acc)
  | none =>
    if ps.isEmpty then `(True) else ps.pop.foldrM (init := ps.back!) fun p acc => `($p ∧ $acc)

/-- Parameter binders `($y : ty)` as `bracketedBinder`s. -/
def paramBinders (g : FnDecl) (ys : Array Ident) :
    TermElabM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) :=
  (g.params.toArray.zip ys).mapM fun ((_, ty), y) => do
    `(bracketedBinder| ($y : $(← ty.lean)))

/-- Parameter binders `($y : ty)` as `funBinder`s. -/
def externBinders (g : FnDecl) (ys : Array Ident) :
    TermElabM (Array (TSyntax ``Lean.Parser.Term.funBinder)) :=
  (g.params.toArray.zip ys).mapM fun ((_, ty), y) => do
    `(Lean.Parser.Term.funBinder| ($y : $(← ty.lean)))

/-- The output type and `Data.toVal` result/finals encoding lambda for an effectful call. -/
def callEncoding (resTy : Term) (finalTys : Array Term) (b : Ident) : TermElabM (Term × Term) := do
  let outTy ← foldProd (#[resTy] ++ finalTys)
  let outs ← tupleParts b finalTys.size
  let finalVals ← outs[1:].toArray.mapM fun t => `(Millipede.Data.toVal $t)
  return (outTy, ← `(fun ($b : $outTy) => (Millipede.Data.toVal $(outs[0]!), [$finalVals,*])))

/-- Metadata and syntax terms used to build `Effect.extern_triple` for one extern declaration.
This is data. -/
structure ExternSetup where
  /-- syntax term for the `Core.Callee` of the extern -/
  calleeTerm : Term
  /-- syntax term for the `ExternName` of the extern -/
  name : Term
  /-- whether the extern reads all bytes of its slice arguments, which holds for C externs and not
  syscalls -/
  readsAll : Bool
  /-- encoded argument value terms `Data.toVal y` -/
  vals : Array Term
  /-- parameter identifiers for exclusive byte-slice arguments -/
  finals : Array Ident
  /-- encoding lambda mapping the Lean return tuple to Core result and final values -/
  enc : Term
  /-- instantiated `Effect.extern_triple` proof term -/
  generic : Term

/-- Build the generic `Effect.extern_triple` term and call metadata for extern `c`. -/
def externSetup? (c : Name) (g : FnDecl) (ys : Array Ident) (ctx : Ident) :
    TermElabM (Option ExternSetup) := do
  let some callee := g.extern? | return none
  let (calleeTerm, name, readsAll) ←
    match callee with
    | .externC sym =>
      pure
          (← `(Millipede.Core.Callee.externC $(quote sym)),
            ← `(Millipede.ExternName.cfn $(quote sym)), true)
    | .syscall n =>
      pure
          (← `(Millipede.Core.Callee.syscall $(quote n)),
            ← `(Millipede.ExternName.syscall $(quote n)), false)
    | .fn _ =>
      return none
  let vals ← toValTerms ys
  let finals :=
    if g.params.any (·.2 matches .slice ..) then
      (g.params.toArray.zip ys).filterMap fun ((_, ty), y) =>
        if ty matches .slice true _ then some y else none
    else #[]
  let (_, enc) ←
    callEncoding (← g.result.lean) (← finals.mapM fun _ => `(Millipede.Slice UInt8))
        (mkIdent `__mp_b)
  let generic ←
    `(@Millipede.Effect.extern_triple _ $ctx $calleeTerm $(mkCIdent (c ++ `sig)) [$vals,*] __mp_w
          $enc $name (fun _ _ => rfl))
  return some { calleeTerm, name, readsAll, vals, finals, enc, generic }

/-- Build the postcondition facts, precondition tactic, evaluation tactic, and optional final-value
encoder for an extern taking byte slices. -/
def externSlicePlan (c : Name) (g : FnDecl) (ys finals : Array Ident) (vOuts : Array Term)
    (readsAll : Bool) (e : Ident) (result : Term) (split : TSyntax `tactic)
    (baseExtra : Array Name) :
    TermElabM (Term × TSyntax `tactic × TSyntax `tactic × Option Term) := do
  let readBytes ← ((g.params.toArray.zip ys).filterMap fun ((_, ty), y) =>
    if ty matches .slice false _ || (readsAll && ty matches .slice true _) then some y else none)
    |>.mapM fun y => `(($y).toList)
  let bytesIn ← if readBytes.isEmpty then `([])
    else readBytes.pop.foldrM (init := readBytes.back!) fun t acc => `($t ++ $acc)
  let mut out ← `(($e).answer.bytesOut)
  let mut facts := #[← `(($e).call.bytesIn = $bytesIn)]
  for (y, k) in finals.zipIdx do
    facts := facts.push (← `(($(vOuts[k + 1]!)).toList = Millipede.Core.layBytes ($y).toList $out))
    out ← `(List.drop ($y).toList.length $out)
  -- `externFinals` is read by the lemmas of byte slices rather than unfolded
  let evalExtern ← simpArgs ((effectLemmas.filter (· != ``Millipede.Core.externFinals)).push
    (c ++ `sig) ++ baseExtra ++ #[``Millipede.Data.toVal_slice,
      ``Millipede.Effect.exists_slice_toList, ``Millipede.Slice.bounded,
      ``Millipede.Effect.map_toVal_u8])
  let pre ← `(tactic| ($split <;> subst __mp_h <;>
    simp (disch := first | omega | decide) [$evalExtern,*] at *))
  let sliceBody ← `(tactic| ($split:tactic <;> subst __mp_h <;> intro __mp_hr __mp_he __mp_hw <;>
    simp (disch := first | omega | decide) [$evalExtern,*] at __mp_hr <;> subst __mp_hr <;>
    simp [Millipede.Data.toVal_slice, Millipede.Effect.map_toVal_u8] at __mp_he <;>
    exact ⟨_, __mp_hw, rfl, by simp_all⟩))
  let finParts ← (← tupleParts (mkIdent `__mp_x) (finals.size - 1)).mapM fun t =>
    `(Millipede.Data.toVal $t)
  let finEnc? ← if finals.isEmpty then pure none else some <$> `(fun __mp_x => [$finParts,*])
  return (← foldAnd facts (some result), pre, sliceBody, finEnc?)

/-- The triple of a call of the extern `c`, whose declaration is `g`, at the run's context
`__mp_ctx`, the arguments `__mp_y0 …` and the world `__mp_w`: the statement and proof that a call
gives back one event of the extern's name, and for a word or a byte the answer's number modulo its
size, when the result has one of those types, and `Effect.extern_triple` in any case. -/
def externTriple (c : Name) (g : FnDecl) : TermElabM (Option (Option (Term × Term) × Term)) := do
  let ys := numberedIdents "__mp_y" g.params.length
  let (ctx, v, e) := (mkIdent `__mp_ctx, mkIdent `__mp_v, mkIdent `__mp_e)
  let some { calleeTerm, name, readsAll, vals, finals, enc, generic } ← externSetup? c g ys ctx
    | return none
  let hasSlices := g.params.any (·.2 matches .slice ..)
  let vOuts ← tupleParts (← `(($v).1)) finals.size
  let res := vOuts[0]!
  let result? : Option Term ← match g.result with
    | .scalar .u64 => some <$> `(($res).toNat = ($e).answer.result % 2 ^ 64)
    | .scalar .u8 => some <$> `(($res).toNat = ($e).answer.result % 2 ^ 8)
    | .scalar .i64 => some <$> `(($res).toBitVec.toNat = ($e).answer.result % 2 ^ 64)
    | .scalar .usize =>
      if hasSlices then some <$> `($res = ($e).answer.result % 2 ^ ($ctx).width.bits) else pure none
    | .unit => some <$> `(True)
    | _ => pure none
  let some result := result? | do
    if hasSlices then
      throwError "an extern that passes a byte slice returns a word, an Int64, a byte, a size \
        or `Unit`"
    return some (none, generic)
  let split ← `(tactic| rcases $ctx:ident with ⟨⟨_, __mp_h | __mp_h⟩, _, _⟩)
  let baseExtra := #[``Millipede.toNat_lt_u8, ``Millipede.toNat_le_255_u8,
    ``Millipede.Core.Layout.bytesToNat_natBytes, ``Nat.pow_one]
  let (resultPost, preTac, evalTac, finEnc?) ←
    if hasSlices then
      externSlicePlan c g ys finals vOuts readsAll e result split baseExtra
    else
      let result ← if g.params.all (·.2 matches .scalar .u8) then
          `($result ∧ ($e).call.args = [$(← ys.mapM fun y => `(UInt8.toNat $y:ident)),*])
        else pure result
      let evalExtern ← simpArgs (effectLemmas.push (c ++ `sig) ++ baseExtra)
      let atWidths ← `(tactic| ($split <;> subst __mp_h <;>
        simp (disch := first | omega | decide) [$evalExtern,*] at * <;> grind))
      pure (result, atWidths, atWidths, none)
  let contract := (← getEnv).contains (c ++ `Assumption)
  let post ← `(∃ $e:ident : Millipede.Event,
    ($v).2 = __mp_w ++ [$e] ∧ ($e).call.name = $name ∧ $resultPost)
  let contracted ← `($post ∧ ∀ $e:ident : Millipede.Event, ($v).2 = __mp_w ++ [$e] →
    $(mkCIdent (c ++ `Assumption)) $e → $(mkCIdent (c ++ `Post)) $ys* $res)
  let stmt ← `(∀ ($ctx : Millipede.Core.Ctx) $(← paramBinders g ys)* (__mp_w : Millipede.World),
    Std.WP.Triple
      (Millipede.Effect.call $ctx $calleeTerm $(mkCIdent (c ++ `sig)) [$vals,*] __mp_w $enc)
      True (fun $v:ident => $(if contract then contracted else post)) Lean.Order.bot)
  let event ← `(by
    obtain ⟨__mp_r, __mp_hr, __mp_he, __mp_hw⟩ := __mp_hv
    show $post; revert __mp_hr __mp_he __mp_hw; $evalTac:tactic)
  let proved ← if !contract then pure event else
    let ans ← match finEnc? with
      | some fin => `(Millipede.Effect.answers_of_called_finals
          ⟨$ctx, $name, $(mkCIdent (c ++ `sig)), [$vals,*], __mp_w⟩
          ⟨fun __mp_x => Millipede.Data.toVal __mp_x, $fin⟩
          __mp_hv $e __mp_he __mp_ha $ys* rfl)
      | none => `(Millipede.Effect.answers_of_called
          ⟨$ctx, $name, $(mkCIdent (c ++ `sig)), [$vals,*], __mp_w⟩
          (enc := fun __mp_x => Millipede.Data.toVal __mp_x) __mp_hv $e __mp_he __mp_ha $ys* rfl)
    `(⟨$event, fun $e:ident __mp_he __mp_ha => $ans⟩)
  let proof ← `(fun ($ctx : Millipede.Core.Ctx) $(← externBinders g ys)*
      (__mp_w : Millipede.World) =>
    Millipede.Effect.triple_weaken (pre' := True) $generic
      (fun _ => by $preTac:tactic) (fun $v:ident __mp_hv => $proved))
  return some (some (stmt, proof), generic)

/-- Downward `simp` lemmas for `Data.admits` before unfolding `Ty.admits`. -/
def downAdmitsLemmas : MetaM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :=
  #[``Millipede.Data.admits_of_fits, ``Millipede.Data.admits_of_admitted,
        ``Millipede.Effect.admitsPassed_slice].mapM
    fun n => `(Lean.Parser.Tactic.simpLemma| ↓ $(mkCIdent n):ident)

/-- Tactic step splitting conjuncts and closing each admitted-argument obligation. -/
def closeAdmittedTac : CoreM (TSyntax `tactic) :=
  `(tactic|
    ( mp_split_hyps; repeat' apply And.intro
      all_goals (refine Millipede.Data.admitted_of_same ?_ (by assumption); mp_same_ty)))

/-- The `simp` arguments that show the arguments of the calls of effectful functions among
`callees` admitted, as the arguments of `info` are, with the discharger `mp_admits_disch`. -/
def admitLemmas (info : FnDecl) (callees : List Name) :
    MetaM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) := do
  let env ← getEnv
  let sigs := (callees.eraseDups.filter fun c => (findFn? env c).any (·.effectful)).map (· ++ `sig)
  return (← downAdmitsLemmas) ++
      (←
        simpArgs
            (calleeLemmas ++
              #[info.name ++ `sig, ``Millipede.Data.ty, ``Millipede.Core.Ty.admits,
                ``Millipede.Data.toVal_usize, ``Millipede.Data.toVal_u8,
                ``Millipede.Data.toVal_bool, ``Millipede.toNat_lt_u8, ``Millipede.toNat_le_u64,
                ``Millipede.Effect.lt_pow_bits] ++
              sigs.toArray))

/-- `mp_admits_disch` discharges the side conditions of the lemmas that `admitLemmas` gives: an
arithmetic bound, a hypothesis `Data.Admitted` of a value an earlier call gave back, or the
equation of a Lean type's Core type with the literal type a signature holds. -/
macro "mp_admits_disch" : tactic =>
  `(tactic|
    first
    | omega
    | (with_reducible assumption)
    | mp_same_ty)

/-- Collect the closed arguments of `Millipede.Data.toVal` appearing in `e`. -/
def collectToValArgs (e : Expr) : MetaM (Array Expr) := do
  let ref ← IO.mkRef #[]
  e.forEach' fun x => do
      if x.isAppOfArity ``Millipede.Data.toVal 3 then
        let arg := x.getArg! 2
        if !arg.hasLooseBVars && !arg.hasMVar then
          ref.modify (·.push arg)
      return true
  ref.get

/-- Find an argument `e` of an enum or `Result` type inside `Data.toVal e` in `ty` that is not
already a constructor, so `mp_split_admits` splits only values left unclosed by `Data.Fits`. -/
def findSplitTarget? (ty : Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  for arg in ← collectToValArgs ty do
    if arg.getAppFn.constName?.any (env.find? · matches some (.ctorInfo _)) then
      continue
    let .const indName _ := (← whnf (← inferType arg)).getAppFn | continue
    if indName == ``Bool then
      continue
    if let some (.inductInfo info) := env.find? indName then
      if info.numCtors > 1 then
        return some arg
  return none

/-- One step reducing or splitting an unclosed enum/`Result` `Data.toVal` in `goal`, or `none`
when no such subterm remains. -/
def splitAdmitsGoal? (goal : MVarId) : MetaM (Option (List MVarId)) :=
  goal.withContext do
    let ty ← instantiateMVars (← goal.getType)
    if let some arg← findSplitTarget? ty then
      if let .fvar fv := arg then
        return some ((← goal.cases fv).toList.map (·.mvarId))
      let (fvs, g2) ←
        goal.generalize #[{ expr := arg, xName? := some `_mp_e, hName? := some `_mp_he }]
      return some ((← g2.cases fvs[0]!).toList.map (·.mvarId))
    if (ty.find? (·.isAppOfArity ``Millipede.Data.toVal 3)).isNone then
      return none
    if ty.isAppOfArity ``And 2 then
      return some (← goal.applyConst ``And.intro)
    if ty.isForall then
      return some [(← goal.intro1P).2]
    return none

/-- Split any unreduced enum or `Result` values remaining in `Data.toVal` after `simp`, re-running
`simpStep` after each split. Returns immediately when `Data.admits_of_fits` already closed them. -/
partial def splitAdmitsLoop (simpStep : TSyntax `tactic) (fuel : Nat := 16) : Tactic.TacticM Unit :=
  do
  if fuel == 0 then
    return
  let mut (progress, nextGoals) := (false, [])
  for goal in ← Tactic.getGoals do
    if ← goal.isAssigned then
      continue
    if let some gs← splitAdmitsGoal? goal then
      progress := true
      nextGoals := nextGoals ++ gs
    else
      nextGoals := nextGoals.concat goal
  Tactic.setGoals nextGoals
  if progress then
    Tactic.evalTactic (← `(tactic| all_goals (try $simpStep:tactic)))
    splitAdmitsLoop simpStep (fuel - 1)

/-- `mp_split_admits tac` repeatedly splits any enum or `Result` inside an unreduced
`Millipede.Data.toVal` and runs `tac` on the resulting subgoals. -/
elab "mp_split_admits " tac:tactic : tactic => splitAdmitsLoop tac

/-- Whether `Guard.Admits.holds width x` reduces to `Data.Admitted ...`. -/
def admitsIsAdmitted (width x : Expr) : MetaM Bool := do
  let e ← withReducibleAndInstances <| whnf (← mkAppM ``Millipede.Guard.Admits.holds #[width, x])
  return e.isAppOf ``Millipede.Data.Admitted

/-- What the fact about a call's result asks of the argument `y` of a parameter of type `ty`, at
the run's context `ctx`, so that the call's admission follows: a size is below `2^32`, and a value
that `Guard.Admits` reads as `Data.Admitted` is admitted. -/
def argCondition (ctx y : Ident) (ty : MTy) : TermElabM (Option Term) := do
  let target :=
    match ty with
    | .ref _ target => target
    | ty => ty
  if target matches .scalar .usize then
    return some (← `($y < 2 ^ 32))
  let some _ := target.guardType? | return none
  let width ← mkAppM ``Millipede.Core.Ctx.width #[← mkFreshExprMVar (mkConst ``Millipede.Core.Ctx)]
  unless ← admitsIsAdmitted width (← mkFreshExprMVar (← elabType (← target.lean))) do
    return none
  return some (← `(Millipede.Data.Admitted ($ctx).width $y))

/-- Build the `have` setup and forward `grind` fact for a non-extern effectful callee `c`. -/
def effectCalleeHyp (info g : FnDecl) (c : Name) (ys : Array Ident) (hyp : Ident)
    (exactTac : TSyntax `tactic) (admitArgs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma))
    (mkFact : Ident → TermElabM (TSyntax `tactic × TSyntax ``Lean.Parser.Tactic.grindParam)) :
    TermElabM (TSyntax `tactic × TSyntax `tactic × TSyntax ``Lean.Parser.Tactic.grindParam) := do
  let (b, v, ctx) := (mkIdent `__mp_b, mkIdent `__mp_v, mkIdent `__mp_ctx)
  let (meets, specs) := (mkIdent `__mp_meets, mkCIdent (info.name ++ `specs))
  let (binders, vals) := (← paramBinders g ys, ← toValTerms ys)
  let finals := (finalsOf g.params).map (·.2)
  let (outTy, enc) ← callEncoding (← g.result.lean) (← finals.toArray.mapM (·.lean)) b
  let vOuts ← tupleParts (← `(($v).1)) finals.length
  let tuple ← mkTuple (ys.map (⟨·.raw⟩))
  let pre ← appIdents (mkCIdent (c ++ `Pre)) ys
  let admitted ← ((g.result :: finals).toArray.zip vOuts).filterM fun (ty, _) => do
    if ty matches .final .. | .unit then return false
    return (← try some <$> synthInstance (← mkAppM ``Millipede.Data.Fits #[← elabType (← ty.lean)])
      catch _ => pure none).isNone
  let admittedProps ← admitted.mapM fun (_, t) => `(Millipede.Data.Admitted ($ctx).width $t)
  let post ← `(∃ __mp_ev, ($v).2 = __mp_w ++ __mp_ev ∧
    $(mkCIdent (c ++ `Post)) $ys* $vOuts* __mp_w __mp_ev ($ctx).width)
  let post ← if admittedProps.isEmpty then pure post else `($post ∧ $(← foldAnd admittedProps))
  let sigId := mkCIdent (c ++ `sig)
  let call ← `(Millipede.Effect.call $ctx (Millipede.Core.Callee.fn $(quote g.sym)) $sigId
    [$vals,*] __mp_w $enc)
  let stmt ← `(∀ $binders* (__mp_w : Millipede.World), Std.WP.Triple $call
    ($pre ∧ Millipede.Core.Sig.admitsArgs $sigId ($ctx).width [$vals,*] = true)
    (fun $v => $post) Lean.Order.bot)
  let holds ← `($meets $(quote g.sym) $(mkCIdent (c ++ `coreSpec)) (by simp [$specs:ident]))
  let tripleFn := mkCIdent (if admitted.isEmpty then ``Millipede.Effect.call_triple
    else ``Millipede.Effect.call_triple_admits)
  let base ← `($tripleFn (vals := fun _ => _) $holds (by skip; $exactTac:tactic) $tuple __mp_w)
  let proof ← if admitted.isEmpty then pure base else
    let (sigLemmas, closeTac) := (← simpArgs (admittedLemmas.push (c ++ `sig)), ← closeAdmittedTac)
    `(Millipede.Effect.triple_weaken $base id (fun _ __mp_hv => by
      refine ⟨__mp_hv.1, ?_⟩; have __mp_fits := __mp_hv.2
      simp only [$sigLemmas,*] at __mp_fits; $closeTac:tactic))
  let conds ← (ys.zip g.params.toArray).filterMapM fun (y, (_, ty)) => argCondition ctx y ty
  let condTy ← foldAnd conds
  let factStmt ← `(∀ $binders* (__mp_w : Millipede.World) ($v : $outTy × Millipede.World),
    $call = some $v → $pre → $condTy → $post)
  let (old, param) ← mkFact hyp
  let new ← `(tactic| have $(mkIdent (hyp.getId.appendAfter "_post")) : $factStmt := by
    intro $ys* __mp_w $v __mp_hx __mp_hp __mp_ha
    refine Millipede.Triple.post_of_eq_some $v ($hyp $ys* __mp_w) (fun _ => ⟨__mp_hp, ?_⟩) __mp_hx
    mp_split_hyps; try simp (disch := mp_admits_disch) only [$admitArgs,*]
    repeat' apply And.intro
    all_goals first | trivial | (with_reducible assumption) |
      (apply Millipede.Effect.lt_pow_bits; assumption))
  return (← `(tactic| have $hyp:ident : $stmt := fun $ys* __mp_w => $proof),
    ← `(tactic| first | $new:tactic | $old:tactic), param)

/-- The hypotheses of the proof of an effectful function's specification about its calls of the
world, with the tactics that make them: for each effectful callee `g` among `callees`, the triple
`Effect.call_triple` of a call of `g` in the normal form, from the fact that the run's environment
meets `g.coreSpec`. The postcondition of a call that gives back a value of a type without
`Data.Fits`, such as a structure that holds a `usize`, also says that the value is
`Data.Admitted`, from `Effect.call_triple_admits`, so a later call may be passed it. Each triple
also gives a fact for `grind`, last, that a result of the call meets the triple's postcondition
where its precondition holds, which reads the hypothesis of `Spec.bind_ite` as `joinFacts`
does. -/
def effectHyps (info : FnDecl) (callees : List Name) :
    TermElabM (Array (TSyntax `tactic) × Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ×
      Array Ident × Array (TSyntax ``Lean.Parser.Tactic.grindParam)) := do
  let env ← getEnv
  let ctx := mkIdent `__mp_ctx
  let exactTac ← `(tactic| (intro __a __b __h; first
    | exact Subsingleton.elim __a __b
    | (simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and, Millipede.Data.toVal_u64,
        Millipede.Data.toVal_u8, Millipede.Data.toVal_bool, Millipede.Data.toVal_usize] at __h
       grind [UInt64.toNat_inj, UInt8.toNat_inj])
    | (simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at __h
       simp_all [Prod.ext_iff])))
  let mut (admitArgs, setup, hyps, externs, facts) := (#[], #[], #[], #[], #[])
  for c in callees.eraseDups do
    let some g := findFn? env c | continue
    let ys := numberedIdents "__mp_y" g.params.length
    let hyp := mkIdent (.mkSimple s!"__mp_fx{hyps.size}")
    let mkFact (h : Ident) :
        TermElabM (TSyntax `tactic × TSyntax ``Lean.Parser.Tactic.grindParam) := do
      let d := mkIdent (h.getId.appendAfter "_post")
      return (← `(tactic| have $d := fun $ys* __mp_w __mp_a __mp_hx __mp_hp =>
          Millipede.Triple.post_of_eq_some __mp_a ($h $ys* __mp_w) (fun _ => __mp_hp) __mp_hx),
        ← `(Lean.Parser.Tactic.grindParam| → ($d)))
    if g.extern?.isSome then
      let triple ← if env.contains (c ++ `triple) then `($(mkCIdent (c ++ `triple)) $ctx)
        else match ← externSetup? c g ys ctx with
          | some s => `(fun $(← externBinders g ys)* (__mp_w : Millipede.World) => $(s.generic))
          | none => continue
      setup := setup.push (← `(tactic| have $hyp:ident := $triple))
      facts := facts.push (← mkFact hyp)
    else
      unless g.effectful && g.generic.isEmpty && g.hasEnsures do continue
      if admitArgs.isEmpty then admitArgs ← admitLemmas info callees
      let (hTac, fTac, fParam) ← effectCalleeHyp info g c ys hyp exactTac admitArgs mkFact
      setup := setup.push hTac
      facts := facts.push (fTac, fParam)
    hyps := hyps.push (← `(Lean.Parser.Tactic.simpLemma| $hyp:ident))
    externs := externs.push hyp
  return (setup ++ facts.map (·.1), hyps, externs, facts.map (·.2))

/-- `grind` parameters for non-reducible `Millipede.Op` constants in `fnName`'s body. -/
def pureOpsGrindParams (env : Environment) (fnName : Name)
    (extra : Array Name := #[``Option.bind_eq_some_iff]) :
    MetaM (Array (TSyntax ``Lean.Parser.Tactic.grindParam)) := do
  let used := ((env.find? (hiddenName env fnName)).bind (·.value?)).map (·.getUsedConstants)
  -- `grind` unfolds a reducible operation by itself and refuses it as a parameter
  let ops ←
    (used.getD #[]).filterM fun n =>
        return (`Millipede.Op).isPrefixOf n && (← getReducibilityStatus n) != .reducible
  grindParams ((ops ++ extra).map mkCIdent)

/-- What `grind` needs to read the hypothesis `x = some r` that `Spec.bind_ite` gives about the
result `r` of an `if` `x`: the checked operations of `f`'s body, unfolded, and for each callee `g`
of `callees` with a specification, a local fact that `g`'s result meets `g.Post`, which `grind`
uses forward from an equation `g … = some _`. The facts cite only `g.spec` and `g.pre_of_isSome`. -/
def joinFacts (info : FnDecl) (callees : List Name) :
    TermElabM (Array (TSyntax `tactic) × Array (TSyntax ``Lean.Parser.Tactic.grindParam)) := do
  let env ← getEnv
  let mut params ← pureOpsGrindParams env info.name
  let mut haves := #[]
  for c in callees.eraseDups do
    unless env.contains (c ++ `spec) && env.contains (c ++ `pre_of_isSome) &&
      (findFn? env c).any (·.generic.isEmpty) do continue
    let xs := numberedIdents "__mp_x" (((findFn? env c).map (·.params.length)).getD 0)
    let h := mkIdent (.mkSimple s!"__mp_post{haves.size}")
    haves := haves.push (← `(tactic| have $h := fun $xs* __mp_a =>
      Millipede.Triple.post_of_eq_some __mp_a $(← appIdents (mkCIdent (c ++ `spec)) xs)
        $(← appIdents (mkCIdent (c ++ `pre_of_isSome)) xs)))
    params := params.push (← `(Lean.Parser.Tactic.grindParam| → ($h)))
  return (haves, params)

/-- The arguments of the hypothesis `h`, when it says that arguments fit a signature,
`sig.admitsArgs width [Data.toVal x, …] = true`: the signature, the width and each argument `x`. -/
def admitsArgs? (h : Expr) : Option (Expr × Expr × List Expr) := do
  let some (_, lhs, rhs) := h.eq? | none
  guard (rhs.isConstOf ``Bool.true)
  let (``Millipede.Core.Sig.admitsArgs, #[sig, width, vals]) := lhs.getAppFnArgs | none
  let rec elems : Expr → Option (List Expr)
    | .app (.app (.app (.const ``List.cons _) _) v) rest => do
      let (``Millipede.Data.toVal, #[_, _, x]) := v.getAppFnArgs | none
      return x :: (← elems rest)
    | .app (.const ``List.nil _) _ => some []
    | _ => none
  return (sig, width, ← elems vals)

/-- `mp_admitted_args` adds the hypothesis `mp_admitted`, that each argument of an effectful
function whose type `Guard.Admits` reads as `Data.Admitted` is admitted at the run's width, read
from the hypothesis that the arguments fit the function's signature. A join or a loop that calls
the world carries that fact, so the arguments it passes on unchanged meet it. -/
elab "mp_admitted_args" : tactic => Tactic.withMainContext do
  let some (h, sig, width, xs) ← (← getLCtx).findDeclM? fun d => do
      if d.isImplementationDetail then return none
      return (admitsArgs? (← instantiateMVars d.type)).map fun (s, w, xs) => (d, s, w, xs)
    | return
  let some sigName := sig.constName? | return
  -- the arguments that a join or a loop would carry as `Data.Admitted`
  let facts ← xs.filterMapM fun x => do
    -- a slice is admitted element by element, which no fact names
    if (← whnfR (← inferType x)).isAppOf `Millipede.Slice then return none
    if ← admitsIsAdmitted width x then some <$> mkAppM ``Millipede.Data.Admitted #[width, x]
    else pure none
  if facts.isEmpty then return
  let conj := facts.dropLast.foldr mkAnd facts.getLast!
  let proof ← mkFreshExprMVar conj
  let (_, g) ← (← proof.mvarId!.assert `__mp_args h.type h.toExpr).intro1P
  let lemmas ← simpArgs #[``Millipede.Core.Sig.admitsArgs, ``Millipede.Core.admitsArgList,
    ``Millipede.Core.Ty.admitsPassed, ``Bool.and_eq_true, sigName]
  let (args, closeTac) := (mkIdent `__mp_args, ← closeAdmittedTac)
  let left ←
    try
      Term.withoutErrToSorry <| Tactic.run g <| withReader ({ · with recover := false }) do
        Tactic.evalTactic (← `(tactic| (simp only [$lemmas,*] at $args:ident; $closeTac:tactic)))
    catch _ => return
  unless left.isEmpty do return
  let (_, main) ← (← (← Tactic.getMainGoal).assert `mp_admitted conj proof).intro1P
  Tactic.replaceMainGoal [main]

/-- Whether a hypothesis is a fact about the result of a join, `x = some r`, which `Spec.bind_ite`
and `Guard.bindJoin_world_tracks` give. -/
def isJoinFact (ty : Expr) : Bool :=
  match ty.eq? with
  | some (_, _, rhs) => rhs.isAppOfArity ``Option.some 2
  | none => false

/-- `mp_simp_facts [names]` rewrites the goal and every hypothesis but the facts about the results
of joins with the lemmas and definitions `names`, and regroups appends to the right, as
`simp only [↓ List.append_assoc, names] at *` would. A goal after the `n`-th join of a body holds
`n` such facts, which `grind` reads as they are, so rewriting them in every goal would cost time
cubic in the number of joins. The world after the `n`-th join appends `n` lists, and regrouping
them from the outside in takes `n` rewrites, where regrouping them from the inside out, as
`List.append_assoc` does by default, takes `n²`. -/
elab "mp_simp_facts " "[" names:ident,* "]" : tactic => do
  let goal ← Tactic.getMainGoal
  let mut thms : SimpTheorems ← ({} : SimpTheorems).addConst ``List.append_assoc (post := false)
  for n in names.getElems do
    let name ← realizeGlobalConstNoOverload n
    thms ←
      if ← isProp (← getConstInfo name).type then
        thms.addConst name
      else
        thms.addDeclToUnfold name
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let fvars ←
    goal.withContext do
        (← getLCtx).foldlM (init := #[]) fun acc decl => do
            if
                decl.isImplementationDetail || !(← isProp decl.type) ||
                  isJoinFact (← instantiateMVars decl.type) then
              return acc
            return acc.push decl.fvarId
  match ← simpGoal goal ctx (fvarIdsToSimp := fvars) with
  | (none, _) =>
    Tactic.replaceMainGoal []
  | (some (_, goal), _) =>
    Tactic.replaceMainGoal [goal]

/-- `mp_first_error tac` runs `tac` without error recovery, so that `all_goals` and `<;>` in it stop
at the first goal that fails, with its error, rather than trying the remaining goals. -/
elab "mp_first_error " tac:tactic : tactic =>
  withReader ({ · with recover := false }) (Lean.Elab.Tactic.evalTactic tac)

/-- Add `structName` and all parent structures from `extends` to `acc`. -/
partial def addStructParents (env : Environment) (structName : Name) (acc : Array Name) :
    Array Name :=
  let acc := if acc.contains structName then acc else acc.push structName
  match getStructureInfo? env structName with
  | some info => info.parentInfo.foldl (init := acc) fun a p => addStructParents env p.structName a
  | none => acc

/-- The Lean structure declarations reachable inside `ty`, collected for `grind`'s extensionality
when an `atomic` function lends a field of an exclusive parameter. -/
partial def collectStructDecls (env : Environment) (ty : MTy) (acc : Array Name := #[]) :
    Array Name :=
  match ty with
  | .ref _ target => collectStructDecls env target acc
  | .arr elem _ | .slice _ elem => collectStructDecls env elem acc
  | .result a b | .pair a b => collectStructDecls env b (collectStructDecls env a acc)
  | .struct head fields =>
    fields.foldl (init := addStructParents env head.decl acc) fun a (_, fty) =>
      collectStructDecls env fty a
  | .enum _ ctors =>
    ctors.foldl (init := acc) fun a (_, payload?) => payload?.elim a (collectStructDecls env · a)
  | .window _ | .final _ (.ref _ (.window _)) =>
    if acc.contains ``Millipede.Window then acc else acc.push ``Millipede.Window
  | .unit | .scalar _ | .param _ _ | .final _ _ => acc

/-- Structure declarations reachable from `params` (only `&mut` params when `exclOnly`). -/
def paramsStructDecls (env : Environment) (params : List (Name × MTy)) (exclOnly : Bool := false) :
    Array Name :=
  params.foldl (init := #[]) fun acc (_, ty) =>
    if !exclOnly || (ty matches .ref true _) then collectStructDecls env ty acc else acc

/-- The `grind` parameters for structure extensionality on the exclusive parameters of an
`atomic` function. -/
def atomicStructParams (env : Environment) (params : List (Name × MTy)) :
    TermElabM (Array (TSyntax ``Lean.Parser.Tactic.grindParam)) :=
  grindParams ((paramsStructDecls env params (exclOnly := true)).map mkCIdent)

/-- Whether any parameter type reaches a structure with generated opaque field setters (`≥ 20`
fields), which needs `setterProj` reduction and higher `grind` generation depth. -/
def paramsHaveSetters (env : Environment) (params : List (Name × MTy)) : Bool :=
  (paramsStructDecls env params).any fun s =>
    match getStructureInfo? env s with
    | some si => si.fieldNames.any fun f => env.contains (structSetterName s f)
    | none => false

/-- `Pre` and `Post` contract names among `callees` present in `env`. -/
def calleeContracts (env : Environment) (callees : List Name) : List Name :=
  callees.eraseDups.flatMap fun c => [c ++ `Pre, c ++ `Post].filter env.contains

/-- Build `mp_auto_loops` tactic syntax shared by `autoTactic` and `keepsTactic`. -/
def autoLoopRewriteTac (f : Ident) (autoMuts : List (Array (Name × List Name)))
    (worldsStr : String) (worldCtx? : Option (Ident × Ident) := none)
    (guardedNames : Option (Array Ident) := none) : TermElabM (TSyntax `tactic) := do
  let mutsLit := Syntax.mkStrLit (encodeAutoLoopMuts autoMuts)
  let worldsLit := Syntax.mkStrLit worldsStr
  match worldCtx?, guardedNames with
  | some (w, ctx), some gs =>
    `(tactic| mp_auto_loops $f:ident $mutsLit:str $worldsLit:str ($w $ctx) [$gs,*])
  | some (w, ctx), none => `(tactic| mp_auto_loops $f:ident $mutsLit:str $worldsLit:str ($w $ctx))
  | none, some gs => `(tactic| mp_auto_loops $f:ident $mutsLit:str $worldsLit:str [$gs,*])
  | none, none => `(tactic| mp_auto_loops $f:ident $mutsLit:str $worldsLit:str)

/-- Build `admitLemmas` and the initial `mp_admitted_args` + `simp` setup shared by effectful
proofs in `autoTactic` and `keepsTactic`. -/
def effectAdmitSetup (info : FnDecl) (callees : List Name) (atAll : Bool) :
    TermElabM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma) × Array (TSyntax `tactic)) := do
  let admitArgs ← admitLemmas info callees
  let simpTac ← if atAll then
      `(tactic| (try simp (disch := mp_admits_disch) only [$admitArgs,*] at *))
    else
      let adm := mkIdent `__mp_admits
      `(tactic| try simp (disch := mp_admits_disch) only [$admitArgs,*] at $adm:ident)
  return (admitArgs, #[← `(tactic| mp_admitted_args), simpTac])

/-- Whether `e` contains any constant in `names`, visiting each shared DAG node at most once. -/
def exprHasAnyConst (e : Expr) (names : Array Name) : MetaM Bool := do
  let found ← IO.mkRef false
  e.forEach' fun sub => do
      if ← found.get then
        return false
      if let .const n _ := sub then
        if names.contains n then
          found.set true
          return false
      return true
  found.get

/-- Run `tac` only when the main goal's target mentions at least one of the listed constants. -/
syntax (name := mpIfGoalHas) "mp_if_goal_has " "[" ident,* "]" tactic : tactic

@[tactic mpIfGoalHas]
def evalMpIfGoalHas : Tactic.Tactic := fun stx => do
  let goal ← Tactic.getMainGoal
  let names ← stx[2].getSepArgs.mapM fun id => realizeGlobalConstNoOverload id
  let has ←
    goal.withContext do
        let ty ← instantiateMVars (← goal.getType)
        exprHasAnyConst ty names
  if has then
    Tactic.evalTactic stx[4]

/-- Close `goal` in pure `MetaM` if it is `True`, a syntactic reflexivity `a = a`, a conjunction
of such trivial goals, or matched by a local assumption — at near-zero heartbeat cost on failure,
so it never erodes `grind`'s heartbeat budget on hard verification conditions. -/
partial def tryCloseTrivialExpr (ty : Expr) : MetaM (Option Expr) := do
  let ty ← instantiateMVars ty
  if ty.isConstOf ``True then
    return some (Lean.mkConst ``True.intro)
  if let some (_, lhs, rhs) := ty.eq? then
    if lhs == rhs then
      return some (← mkEqRefl lhs)
  if ty.isAppOfArity ``And 2 then
    let (a, b) := (ty.appFn!.appArg!, ty.appArg!)
    if let some pa← tryCloseTrivialExpr a then
      if let some pb← tryCloseTrivialExpr b then
        return some (mkApp4 (Lean.mkConst ``And.intro) a b pa pb)
  return none

/-- Close a trivial verification condition (`True`, syntactic `rfl`, conjunctions thereof, or a
local assumption) in pure `MetaM` without invoking `grind`. -/
syntax (name := mpFastClose) "mp_fast_close" : tactic

@[tactic mpFastClose]
def evalMpFastClose : Tactic.Tactic := fun _ => do
  let goal ← Tactic.getMainGoal
  let closed ←
    goal.withContext do
        if let some prf← tryCloseTrivialExpr (← goal.getType) then
          goal.assign prf
          return true
        goal.assumptionCore
  if closed then
    Tactic.replaceMainGoal []
  else
    throwError "`mp_fast_close` did not close the goal"

/-- Build the effectful closing tactic sequence for `autoTactic`. -/
def effectAutoTactic (info : FnDecl) (callees : List Name) (post joinW loopW : Ident)
    (fxIds : Array Ident) (invTerms : Array Term)
    (fxSetup haves carry autoLoopTacs : Array (TSyntax `tactic))
    (vc finish : TSyntax `tactic) : TermElabM (TSyntax `tactic) := do
  let env ← getEnv
  let worldArgs ← simpArgs worldLemmas
  let calleePosts := (callees.eraseDups.filter fun c =>
    (findFn? env c).any (·.effectful) && env.contains (c ++ `Post)).map (mkCIdent <| · ++ `Post)
  let errIds :=
    #[``forall_const, ``Millipede.Result.err.injEq, ``forall_eq', ``forall_eq].map mkCIdent
  let worldIds := worldLemmas.map mkCIdent ++ calleePosts.toArray ++ errIds
  let (admitArgs, admitSetup) ← effectAdmitSetup info callees (atAll := true)
  let invChecks ← invTerms.toList.reverse.mapM fun t => `(tactic| all_goals (try exact $t:term))
  let close ← `(tactic| all_goals (
    (try clear $fxIds* $joinW $loopW $(mkIdent `__mp_meets)) <;>
    (first
      | mp_fast_close
      | (mp_split_hyps <;>
          (first
            | mp_fast_close
            | ((try mp_simp_facts [$post:ident, Millipede.Guard.Tracks.holds,
                  Millipede.Guard.Admits.holds, $worldIds,*]) <;>
               (try subst_vars) <;> (try mp_simp_facts [$errIds,*]) <;>
               (try simp only [↓ List.append_assoc, $worldArgs,*]) <;>
               (try mp_if_goal_has [Millipede.Trace.Monitor.run, Millipede.Trace.Monitor.step,
                  Millipede.Trace.Always] monitor_step) <;>
               (try mp_if_goal_has [Millipede.Core.Sig.admitsArgs, Millipede.Core.Sig.admitsResult,
                  Millipede.Core.Ty.admits, Millipede.Core.Ty.admitsPassed, Millipede.Data.Admitted,
                  Millipede.Guard.Tracks.holds, Millipede.Guard.Admits.holds]
                  (simp (disch := mp_admits_disch) only [$admitArgs,*])) <;>
               (first | mp_fast_close | $finish:tactic)))))))
  let introCtx ←
    `(tactic| intro $(mkIdent `__mp_ctx) $(mkIdent `__mp_meets) $(mkIdent `__mp_world))
  let tacs := #[introCtx, ← `(tactic| intros)] ++ admitSetup ++ fxSetup ++ haves ++ carry ++
    autoLoopTacs ++ #[vc] ++ invChecks.toArray ++ #[close]
  `(tactic| mp_first_error ($tacs;*))

/-- The tactic that `mp def` tries on a specification, stated of the definition that holds the
body: `decide` for a function without parameters, else `vcgen` with the invariant `True` for each
of the `loops` loops, or with `invariants?` when it is given, then a fast local/arithmetic
discharger before falling back to `grind` with the contracts of the function and of its `callees`.
`vcgen` reads each `if` followed by more statements with `Spec.bind_ite`, so the conditions grow
linearly with the number of `if`s in sequence, and `grind` gets `joinFacts` and the facts of
`effectHyps`. The tactic stops at the first condition that `grind` cannot prove. `grind` leaves its
proofs in place rather than in auxiliary theorems, whose statements would name the callees of an
`if`'s result, which `checkSealed` refuses. A loop that carries the world carries it first. -/
def autoTactic (info : FnDecl) (loops : List Bool) (callees : List Name)
    (invariants? : Option (Array Term) := none)
    (autoMuts : List (Array (Name × List Name)) := []) : TermElabM (TSyntax `tactic) := do
  let env ← getEnv
  let f := mkCIdent (hiddenName env info.name)
  let (pre, post) := (mkCIdent (info.name ++ `Pre), mkCIdent (info.name ++ `Post))
  let contracts := (calleeContracts env callees).map mkCIdent
  let baseLemmas ← grindParams (#[pre, post] ++ contracts.toArray ++
    #[``Millipede.Range.bounds_of_split, ``Millipede.length_range_usize,
      ``Millipede.sizeMax, ``Millipede.Effect.pow_bits_ge, ``Millipede.toNat_le_u64,
      ``List.append_assoc, ``List.append_nil].map mkCIdent)
  let width ← `($(mkIdent `__mp_ctx).width)
  let useAutoLoops := invariants?.isNone && !loops.isEmpty
  let invTerms ← if useAutoLoops then pure #[]
    else invariants?.getDM <| loops.toArray.mapM fun
      | false => `(fun _ _ _ => True)
      | true => `(fun _ _ __mp_s => (∃ __mp_ev, __mp_s.2.1 = $(mkIdent `__mp_world) ++ __mp_ev) ∧
          Millipede.Guard.Tracks.holds $width __mp_s.2)
  let invs ← invTerms.mapM fun t => `(Lean.Parser.Tactic.invariantDotAlt| · $t:term)
  let autoLoopTacs ← if useAutoLoops then
      let worldsStr := String.intercalate "," (loops.map fun b => if b then "1" else "0")
      let worldCtx? :=
        if info.effectful then some (mkIdent `__mp_world, mkIdent `__mp_ctx) else none
      pure #[← autoLoopRewriteTac f autoMuts worldsStr worldCtx?]
    else pure #[]
  let (fxSetup, fxHyps, fxIds, fxFacts) ←
    if info.effectful then effectHyps info callees else pure (#[], #[], #[], #[])
  let bindIte ← `(Lean.Parser.Tactic.simpLemma| Millipede.Spec.bind_ite)
  let (joinW, loopW) := (mkIdent `__mp_joinW, mkIdent `__mp_loopW)
  let (vcArgs, carry) ← if info.effectful then
      let erase ← `(Lean.Parser.Tactic.simpErase| -$(mkCIdent ``Millipede.Loop.runWith_spec):ident)
      pure (fxHyps ++ #[bindIte, ← `(Lean.Parser.Tactic.simpLemma| $joinW:ident),
          ← `(Lean.Parser.Tactic.simpLemma| $loopW:ident), ⟨erase.raw⟩],
        #[← `(tactic| have $joinW := @Millipede.Guard.bindJoin_world_tracks _ $width),
          ← `(tactic| have $loopW := @Millipede.Guard.runWith_tracks _ $width)])
    else pure (#[bindIte], #[])
  let (haves, joinParams) ← joinFacts info callees
  let extStructs ← if info.atomic then atomicStructParams env info.params else pure #[]
  let lemmas := baseLemmas ++ joinParams ++ fxFacts ++ extStructs
  let hasSetters := paramsHaveSetters env info.params
  let grind ← if hasSetters then
      `(tactic| grind (abstractProof := true) (gen := 64) (verbose := false) [$lemmas,*])
    else `(tactic| grind (abstractProof := true) (gen := 32) (verbose := false) [$lemmas,*])
  let finish ← if hasSetters then
      `(tactic| (try dsimp only [Millipede.Meta.setterProj] at *) <;> $grind:tactic)
    else pure grind
  let vc ← if invTerms.isEmpty then `(tactic| vcgen [$f:ident, $pre:ident, $post:ident, $vcArgs,*])
    else `(tactic| vcgen [$f:ident, $pre:ident, $post:ident, $vcArgs,*] invariants $invs*)
  if info.effectful then
    return ← effectAutoTactic info callees post joinW loopW fxIds invTerms
      fxSetup haves carry autoLoopTacs vc finish
  let pureFinish ← `(tactic| first | mp_fast_close | $finish:tactic)
  let tacs := haves ++ autoLoopTacs ++ #[← `(tactic| ($vc <;> $pureFinish:tactic))]
  if info.params.isEmpty && info.generic.isEmpty then
    `(tactic| (intros; first | (simp only [$f:ident, $pre:ident, $post:ident]; decide) |
      mp_first_error ($tacs;*)))
  else
    `(tactic| (intros; mp_first_error ($tacs;*)))

/-- Run `x` with the scoped instances of `Std.WP` active, which make `Prop` the assertion lattice
of triples, as `open Std.WP` would. -/
def withStdWP {α : Type} (x : CommandElabM α) : CommandElabM α := do
  pushScope
  activateScoped `Std.WP
  try
    x
  finally
    popScope

/-- Like `keepNewConstantsPrivate`, but qualifies each `_mp` copy with `owner` so parallel async
proof snapshots never collide in `env.checked` on shared realized lemmas or match splitters. -/
def keepNewConstantsPrivateFor (owner : Name) (before : Environment) (value : Expr) :
    MetaM (Expr × NameSet) := do
  let some (_, order) :=
    newConstants (before.setExporting false) ((← getEnv).setExporting false) value
    | return (value, {})
  setEnv before
  let rename (copies : NameMap Name) (e : Expr) : Expr :=
    e.replace fun
      | .const n us => (copies.find? n).map (mkConst · us)
      | _ => none
  let mut (copies, auxThms) : NameMap Name × NameSet := ({}, {})
  for info in order do
    let base := mkPrivateName before (privateToUserName info.name ++ `_mp ++ owner)
    let type := ShareCommon.shareCommon (rename copies info.type)
    let val := ShareCommon.shareCommon (rename copies (info.value? (allowOpaque := true)).get!)
    let mut k := 1
    let mut copy := base
    repeat
      copy := if k == 1 then base else base.appendIndexAfter k
      match (← getEnv).setExporting false |>.find? copy with
      | some old =>
        if old.type == type && old.value? (allowOpaque := true) == some val then
          break
        k := k + 1
      | none =>
        addDecl <|
            match info with
            | .defnInfo d =>
              .defnDecl
                { d with
                  name := copy, type, value := val }
            | _ => .thmDecl { name := copy, levelParams := info.levelParams, type, value := val }
        break
    copies := copies.insert info.name copy
    if info matches .thmInfo _ then
      auxThms := auxThms.insert copy
  return (ShareCommon.shareCommon (rename copies value), auxThms)

/-- Add the theorem `name` of type `ty` with the proof `value`, which `checkSealed` checks, and
record it as a contract theorem of its function unless `record` is false. Constants that the
proof made since `env` stay private. On refusal, return why and restore `env`. -/
def addProof (name : Name) (ty value : Expr) (env : Environment) (record := true) (tactic := true) :
    TermElabM (Option MessageData) := do
  let owner := currentAsyncOwnerExt.getState env
  let (value, auxThms) ←
    if inAsyncProofExt.getState env && owner != .anonymous then
      keepNewConstantsPrivateFor owner env value
    else
      keepNewConstantsPrivate env value
  let value := ShareCommon.shareCommon value
  if let some why← checkSealed name.getPrefix ty value auxThms tactic then
    setEnv env
    return some m!"`{name}` is refused: {why}"
  addDecl <| .thmDecl { name, levelParams := [], type := ty, value := ← withStandardAxioms value }
  if record then
    enableRealizationsForConst name
    modifyEnv (recordContract · name name.getPrefix)
  return none

/-- `set_option mp.proofHeartbeats n` bounds each proof that `mp def` and `mp prove` attempt to
`n` thousand heartbeats; a proof that runs out leaves its theorem unproved. -/
register_option mp.proofHeartbeats : Nat :=
  { defValue := 400000
    descr := "the heartbeats, in thousands, of each proof that `mp def` attempts" }

/-- Refuse overwriting an existing non-`mp` declaration reserved for `name`. -/
def checkReservedName (name : Name) : CoreM (Option MessageData) := do
  if (← getEnv).contains name then
    return some
        m!"`{name}` is refused: a declaration that `mp` did not make has its name, which \
      is reserved for a contract theorem of `{name.getPrefix}`"
  return none

/-- Register `specName` in `VCGen.SpecAttr` with the right module export visibility: public
specifications are exported so importing modules' `vcgen` sees them, and private specifications
stay private to the current module. -/
def registerSpecAttr (specName : Name) : CommandElabM Unit :=
  withStdWP <|
    liftTermElabM <|
    withExporting (isExporting := !isPrivateName specName) do
      Lean.Elab.Tactic.VCGen.SpecAttr.specAttr.addSpecTheoremFromConst specName (eval_prio default)
          .global

/-- Transitive closure of `roots` over local callees currently pending in `pendingProofsExt`,
returned in module definition order so every callee is installed before any caller whose proof
references it. -/
def pendingClosureOrdered (env : Environment) (roots : List Name) : List Name :=
  let pending := pendingProofsExt.getState env
  let needed :=
    Id.run do
      let mut seen : NameSet := {}
      let mut stack := roots
      while !stack.isEmpty do
        match stack with
        | [] =>
          break
        | fn :: rest =>
          stack := rest
          if seen.contains fn || !pending.contains fn then
            continue
          seen := seen.insert fn
          let callees := (findLocal? env fn).map (·.callees) |>.getD []
          stack := callees ++ stack
      return seen
  if needed.isEmpty then []
  else
    let ordered :=
      (moduleFns env).filterMap fun info =>
        if needed.contains info.name then some info.name else none
    let inOrdered := ordered.foldl (·.insert ·) ({} : NameSet)
    ordered ++ roots.filter fun fn => needed.contains fn && !inOrdered.contains fn

/-- Install one constant `ci` produced by an async proof snapshot into the current environment
via `addDecl`, preserving public/private visibility and keeping `env.checked` monotonically
extended. -/
def installPendingConst (ci : ConstantInfo) : CommandElabM Bool := do
  if ((← getEnv).setExporting false).contains ci.name then
    return false
  let decl? : Option Declaration :=
    match ci with
    | .defnInfo d => some (.defnDecl d)
    | .thmInfo t => some (.thmDecl t)
    | _ => none
  let some decl := decl? | return false
  liftTermElabM <|
      withExporting (isExporting := !isPrivateName ci.name) do
        addDecl decl
        enableRealizationsForConst ci.name
  return true

/-- Exact subset of topologically ordered `consts` needed inside an async caller worker: the
transitive dependencies of `keeps`, `atomic`, and `spec`, excluding `safe`, `contract`, and their
private helpers unless referenced by `keeps`, `atomic`, or `spec`. -/
def workerNeededNames (fn : Name) (consts : Array ConstantInfo) : NameSet :=
  Id.run do
    let mut need : NameSet :=
      ({} : NameSet) |>.insert (fn ++ `keeps) |>.insert (fn ++ `atomic) |>.insert (fn ++ `spec)
    for ci in consts.reverse do
      if need.contains ci.name then
        for n in ci.type.getUsedConstants do
          need := need.insert n
        if let some v := ci.value? (allowOpaque := true) then
          for n in v.getUsedConstants do
            need := need.insert n
    return need

/-- Wait for any pending async proofs of `fns` (and their transitive pending local callees, in
definition order) and install their proved constants, auxiliary private lemmas, `@[spec]` tags,
`contractExt` records, and proof status into the current environment. Inside an async worker for
a different function, only the transitive dependencies of `keeps`, `atomic`, and `spec` are
installed, and `contractExt` records only constants present in `env`. -/
def commitPendingFor (fns : List Name) : CommandElabM Unit := do
  let ordered := pendingClosureOrdered (← getEnv) fns
  if ordered.isEmpty then
    return
  let inWorker := inAsyncProofExt.getState (← getEnv)
  let owner := currentAsyncOwnerExt.getState (← getEnv)
  for fn in ordered do
    let some task := (pendingProofsExt.getState (← getEnv)).find? fn | continue
    let pending := task.get
    let need? : Option NameSet :=
      if inWorker && fn != owner then some (workerNeededNames fn pending.consts) else none
    for ci in pending.consts do
      if let some need := need? then
        if !need.contains ci.name then
          continue
      let added ← installPendingConst ci
      if added && ci.name == fn ++ `spec then
        registerSpecAttr ci.name
    for (thm, thmOwner) in pending.contracts do
      let envNow := (← getEnv).setExporting false
      if
          envNow.contains thm &&
            ((contractExt.getState (asyncMode := .local) envNow).find? thm).isNone then
        modifyEnv (recordContract · thm thmOwner)
    if !inWorker then
      if let some (proved, openClaims) := pending.status? then
        modifyEnv (proofStatusExt.addEntry · (fn, proved, openClaims))
    modifyEnv (pendingProofsExt.modifyState · (·.erase fn))

/-- Wait for all pending async proofs on the main environment. -/
def commitPendingAll : CommandElabM Unit := do
  let pending := (pendingProofsExt.getState (← getEnv)).toList.map (·.1)
  unless pending.isEmpty do
    commitPendingFor pending

/-- Flush pending async proofs (when outside an async proof) and verify `name` is unreserved. -/
def prepareProof (name : Name) : CommandElabM (Option MessageData) := do
  if !inAsyncProofExt.getState (← getEnv) then
    commitPendingAll
  liftCoreM (checkReservedName name)

/-- Run a tactic on a statement and add the theorem `name` of the function `f` when it proves it,
where `name` is `f.spec`, `f.safe` or another theorem of `f`. The tactic proves `goal?` when it is
given, a statement that equals `stmt` by unfolding `f`. On failure, return the errors or the goals
left as a message and add nothing. The lemmas that the tactic realizes stay private to the module
either way, and the proof is refused when it relies on the body of another function of the
module. -/
def tryProve (name : Name) (stmt : TermElabM Expr) (tac : TSyntax `tactic)
    (goal? : Option (TermElabM Expr) := none) (record := true) :
    CommandElabM (Option MessageData) := do
  if let some msg← prepareProof name then
    return some msg
  withStdWP <|
      liftTermElabM <|
      withCurrHeartbeats <|
      -- the tactic's own bound is below, and what follows it, such as the checks of the proof, has
      -- as much again
      withTheReader Core.Context
        (fun c => { c with maxHeartbeats := 2 * mp.proofHeartbeats.get c.options * 1000 }) do
        let ty ← stmt
        let goal ← mkFreshExprMVar (← goal?.getD (pure ty))
        let env ← getEnv
        let before ← Core.getMessageLog
        Core.resetMessageLog
        let budget := mp.proofHeartbeats.get (← getOptions)
        let attempt :=
          withCurrHeartbeats <|
            withTheReader Core.Context (fun c => { c with maxHeartbeats := budget * 1000 }) <|
            Tactic.run goal.mvarId! (Tactic.evalTactic tac)
        let fail (msg : MessageData) : TermElabM (Option MessageData) := do
          setEnv env;
          return some msg
        let remaining ←
          match
            ←
              tryCatchRuntimeEx (Except.ok <$> attempt)
                  (pure ∘ Except.error ∘ (·.toMessageData)) with
          | .ok r =>
            r.filterM fun g => return !(← g.isAssigned)
          | .error msg =>
            Core.setMessageLog before;
            return ← fail m!"`{name}` is not proved: {msg}"
        let logged ← Core.getMessageLog
        Core.setMessageLog before
        let value ← instantiateMVars goal
        if logged.hasErrors then
          let errs := logged.toList.filter (·.severity == .error) |>.map (·.data)
          return ← fail m!"`{name}` is not proved:\n{MessageData.joinSep errs "\n"}"
        if !remaining.isEmpty then
          let goals ←
            remaining.mapM fun g => do
                pure m!"{← Meta.ppGoal g}"
          return ← fail m!"`{name}` is not proved; goals left:\n{MessageData.joinSep goals "\n\n"}"
        if value.hasSyntheticSorry || value.hasMVar then
          return ← fail m!"`{name}` is not proved"
        addProof name ty value env record

/-- Add the theorem `name` of a function with the proof term that `proof` builds of `stmt`, as
`tryProve` adds one that a tactic proves, and return why it is refused, if it is. -/
def proveByTerm (name : Name) (stmt : Expr) (proof : TermElabM Expr) :
    CommandElabM (Option MessageData) := do
  if let some msg← prepareProof name then
    return some msg
  liftTermElabM do
      addProof name stmt (← proof) (← getEnv) (tactic := false)

/-- Whether `mp def` or `mp prove` has made the contract theorem `name`. A theorem of the same name
made any other way does not count. -/
def hasTheorem (name : Name) : CommandElabM Bool :=
  return (contractFn? (← getEnv) name).isSome

/-- Whether a type holds an enum, a `Result`, or a generic type parameter anywhere inside it. -/
partial def hasEnumOrResult : MTy → Bool
  | .enum .. | .result .. | .param .. => true
  | .ref _ t | .arr t _ => hasEnumOrResult t
  | .pair a b => hasEnumOrResult a || hasEnumOrResult b
  | .struct _ fields => fields.any fun (_, t) => hasEnumOrResult t
  | _ => false

/-- The tactic that proves that the arguments `ys` of a call of `callee` fit its Core types, from
`this`, which says that they meet its precondition: a size among them fits because the precondition
or the invariant of a value that holds it bounds it. `inst` holds the lemmas that instantiate a
generic callee's types. -/
def admitsTactic (callee : FnDecl) (_ys : Array Ident)
    (inst : Array (TSyntax ``Lean.Parser.Tactic.simpLemma))
    (callArgs? : Option (Array MArg) := none) : CommandElabM (TSyntax `tactic) := do
  let calleePre := mkCIdent (callee.name ++ `Pre)
  let tys : List MTy := match callArgs? with
    | some args => callee.params.map (MTy.instArgs args ·.2)
    | none => callee.params.map (·.2)
  let base := (← liftTermElabM <| simpArgs (#[callee.name ++ `coreSpec, callee.name ++ `sig,
    ``Millipede.Core.Sig.admitsArgs, ``Millipede.Core.admitsArgList,
    ``Millipede.Core.Ty.admitsPassed, ``Millipede.Core.Ty.admits, ``Millipede.Core.TyList.admitsAll,
    ``Millipede.Core.TyList.admitsAt, ``Millipede.Core.TyList.ofList, ``Millipede.Core.Scalar.size,
    ``List.length_map, ``Vector.length_toList, ``List.all_map, ``List.all_eq_true,
    ``Millipede.toNat_lt_u64, ``Millipede.toNat_lt_u8, ``Millipede.Data.ty])) ++ inst
  let (out, fin) ← liftTermElabM do
    let down ← downAdmitsLemmas
    let extra ← simpArgs #[``Bool.and_eq_true, ``Bool.and_true, ``Bool.true_and,
      ``decide_eq_true_eq, ``Millipede.toNat_le_u64]
    let simpStep ← `(tactic| simp (disch := mp_admits_disch) [$down,*, $base,*, $extra,*])
    let fin ← `(tactic| all_goals
      grind [Millipede.Effect.lt_pow_bits, Millipede.Core.Ty.isByRef, $calleePre:ident])
    let combined ← `(tactic|
      ((try $simpStep:tactic); mp_split_admits (try $simpStep:tactic); $fin:tactic))
    return (combined, fin)
  if tys.any hasEnumOrResult then return out
  `(tactic| (simp [$base,*] <;> $fin:tactic))

/-- The private theorem of the current module that arguments of the function `callee` that meet
its precondition fit its signature, `∀ width ys, g.Pre ys → g.sig.admitsArgs width (vals ys)`,
proved by `admitsTactic` the first time a proof of the module needs it, so that the proofs of every
caller in the module cite it rather than prove it again at each call. It mentions only the
callee's precondition and signature, so `checkSealed` checks it with the bodies of every function
of the module sealed. A generic callee, whose signature an instance's arguments fill in, has none,
and neither has a callee whose theorem fails, whose callers prove the fit at the call. -/
def calleeAdmits? (callee : FnDecl) (caller? : Option Name := none) : CommandElabM (Option Name) :=
  do
  unless callee.generic.isEmpty && !callee.effectful do
    return none
  let env ← getEnv
  let baseName := mkPrivateName env (callee.name ++ `admits_mp)
  if (env.setExporting false).contains baseName then
    return some baseName
  let name :=
    match caller? with
    | some caller =>
      if inAsyncProofExt.getState env then mkPrivateName env (callee.name ++ `admits_mp ++ caller)
      else baseName
    | none => baseName
  if (env.setExporting false).contains name then
    return some name
  let ys := numberedIdents "__mp_y" callee.params.length
  let tac ← `(tactic| (intro __mp_width $ys* this; $(← admitsTactic callee ys #[]):tactic))
  let stmt :=
    withParamsOf callee <|
      withParamVars callee.params fun xs =>
        withLocalDeclD `width (Lean.mkConst ``Millipede.Core.Width) fun width => do
          let fits ←
            mkEq
                (mkApp3 (Lean.mkConst ``Millipede.Core.Sig.admitsArgs)
                  (Lean.mkConst (callee.name ++ `sig)) width (← valsExpr xs))
                (toExpr true)
          let pre ← appExpr (Lean.mkConst (callee.name ++ `Pre)) xs
          mkForallFVars (#[width] ++ xs) (← mkImp pre fits)
  -- the theorem's name is no function's, so `checkSealed` seals the body of every function
  return if (← tryProve name stmt tac (record := false)).isNone then some name else none

/-- The tactic step that proves `hyp : g.Agrees (setting.env "g")` for a callee `g` of `f` in the
proof of `f.safe` or `f.contract`, from the hypothesis that the environment meets `g`'s spec,
`g.coreSpec`. Where the normal form `g` gives a result, `g.pre_of_isSome` says that `g`'s
precondition held, so the spec says that the environment's meaning gives a result, which
`g.coreSpec`'s postcondition says is the normal form's. The spec applies to arguments that fit
`g`'s Core types, and a size among them fits because `g`'s precondition or the invariant of a value
that holds it bounds it. Nothing of `g`'s body is read. For a call of an instance of a generic `g`,
the agreement and the spec are `g`'s at the instance's arguments, under the instance's symbol. -/
def calleeAgreement (info callee : FnDecl) (call? : Option InstanceCall) (hyp : Ident) :
    CommandElabM (TSyntax `tactic) := do
  let ys := numberedIdents "__mp_y" callee.params.length
  let vals ← liftTermElabM <| toValTerms ys
  let named ← liftTermElabM <| call?.elim (pure #[]) (instanceNamedArgs callee ·)
  let sym := call?.elim callee.sym (·.request.symbol)
  let (agrees, coreSpecId) :=
    (appNamed (mkCIdent (callee.name ++ `Agrees)) named, mkCIdent (callee.name ++ `coreSpec))
  let (coreSpec, specs) := (appNamed coreSpecId named, mkCIdent (info.name ++ `specs))
  let preOfSome ← appIdents (mkCIdent (callee.name ++ `pre_of_isSome)) ys
  let held ← liftTermElabM <| foldTuple (ys.map (⟨·.raw⟩)) (← `(⟨rfl, $preOfSome __mp_some⟩))
  let admits? ←
    if call?.isSome then
      pure none
    else
      calleeAdmits? callee (some info.name)
  let admits ←
    match admits? with
    | some lemma =>
      `(tactic| exact $(mkCIdent lemma) _ $ys* this)
    | none =>
      admitsTactic callee ys (← liftTermElabM <| simpArgs instLemmas) (call?.map (·.args.toArray))
  let agree ←
    if callee.hasEnsures then
      `(__mp_ens.1)
    else
      `(__mp_ens)
  let agree ←
    if ys.isEmpty then
      `($agree rfl __mp_res __mp_hres)
    else
      `($agree $ys* rfl __mp_res __mp_hres)
  `(tactic|
      have $hyp:ident : $agrees (setting.env $(quote sym)) := by
        intro $ys* __mp_w __mp_some
        obtain ⟨__mp_res, __mp_hres⟩ := Option.isSome_iff_exists.mp __mp_some
        obtain ⟨__mp_r, __mp_hr, -, __mp_ens⟩ :=
          setting.meets $(quote sym) $coreSpec (by simp [$specs:ident]) [$vals,*] __mp_w
            (by
              have := $preOfSome __mp_some; $admits:tactic)
            (by
              dsimp only [$coreSpecId:ident]; exact $held)
        dsimp only [$coreSpecId:ident] at __mp_ens; rw [__mp_hr, __mp_hres, Option.map_some]
        exact congrArg some $agree)

/-- What a proof by `bridgeTactic` proves: `f.safe` from the normal form's specification `f.spec`,
`f.safe` from a triple that says only that the normal form gives a result, proved by the tactic
given, or `f.contract`. -/
inductive BridgeGoal where
  /-- `f.safe` from `f.spec` -/
  | safeBySpec
  /-- `f.safe` from a triple without a postcondition, proved by the tactic -/
  | safeByTriple (tac : TSyntax `tactic)
  /-- `f.contract` -/
  | contract

/-- Intro and precondition-peeling steps for `bridgeTactic`. -/
def bridgeIntroTacs (info : FnDecl) (stmt coreSpec : Ident) (generic xs : Array Ident)
    (contract : Bool) : CommandElabM (Array (TSyntax `tactic)) := do
  let mut tacs : Array (TSyntax `tactic) := #[← `(tactic| unfold $stmt:ident)]
  if info.effectful && contract then
    let introArgs ←
      if xs.isEmpty then
        `(tactic| intro _ hargs hpre)
      else
        `(tactic| intro $xs* hargs hpre)
    return tacs ++
        #[← `(tactic| intro width setting res hres),
          ← `(tactic| simp only [$coreSpec:ident, Millipede.Effect.spec, Prod.forall]), introArgs]
  tacs :=
    tacs.push
      (←
        if contract then
          `(tactic| (intro $generic* width setting res hres; have hreq := setting.«requires»))
        else
          `(tactic| (intro $generic* width setting; have hreq := setting.«requires»)))
  if info.effectful then
    tacs :=
      tacs.push
        (← `(tactic| simp only [$coreSpec:ident, Millipede.Effect.spec, Prod.exists] at hreq))
  let ids := if info.effectful && xs.isEmpty then #[mkIdent `__mp_unit] else xs
  return tacs ++
      (← ids.mapM fun x => `(tactic| obtain ⟨$x:ident, hreq⟩ := hreq)).push
        (← `(tactic| obtain ⟨hargs, hpre⟩ := hreq))

/-- Body tactics for `bridgeTactic` on effectful functions. -/
def bridgeEffectTacs (info : FnDecl) (xs : Array Ident) (coreSpec spec : Ident)
    (simpHres : Array Ident → Term → Term → CommandElabM (TSyntax `tactic))
    (safeEnd : TSyntax `tactic → CommandElabM (TSyntax `tactic)) (contract : Bool) :
    CommandElabM (Array (TSyntax `tactic)) := do
  let r := mkIdent `__mp_nf
  let adm ←
    `(tactic|
        ( have hadm := setting.admits
          simp only [$coreSpec:ident, Millipede.Effect.spec, hargs] at hadm))
  if contract then
    let outs := (← liftTermElabM (tupleParts r (info.finals.length + 1))).pop
    let b ← liftTermElabM <| mkTuple outs
    let simpTac ← simpHres xs (← `(hr)) (← `(hargs))
    return #[adm,
        ←
          `(tactic|
              ( obtain ⟨$r:ident, hr, events, hev, hpost⟩ :=
                  Millipede.Triple.option_some
                    ($spec setting.ctx setting.meets setting.world $xs* hadm) hpre
                simp only [Millipede.Core.Fn.Setting.ctx] at hr hpost
                $simpTac:tactic
                subst hres
                exact ⟨$b, events, rfl, hev, hpost⟩))]
  return #[←
        safeEnd
            (←
              `(tactic|
                  ( $adm:tactic
                    obtain ⟨$r:ident, hr, -⟩ :=
                      Millipede.Triple.option_some
                        ($spec setting.ctx setting.meets setting.world $xs* hadm) hpre
                    simp only [Millipede.Core.Fn.Setting.ctx] at hr)))]

/-- Body tactics for `bridgeTactic` on pure functions. -/
def bridgePureTacs (info : FnDecl) (xs : Array Ident) (f spec : Ident)
    (simpHres : Array Ident → Term → Term → CommandElabM (TSyntax `tactic))
    (safeEnd : TSyntax `tactic → CommandElabM (TSyntax `tactic)) (goal : BridgeGoal) :
    CommandElabM (Array (TSyntax `tactic)) := do
  match goal with
  | .contract =>
    let ys := numberedIdents "__mp_x" xs.size
    let simpAgree ← simpHres ys (← `(hres')) (← `(hy))
    let agree ← `(tactic| (intro $ys* hy res' hres'; $simpAgree:tactic; exact hres.symm))
    if !info.hasEnsures then
      return #[agree]
    let sp ← appIdents spec xs
    let witnesses ←
      liftTermElabM <| foldTuple (xs.map (⟨·.raw⟩) ++ #[← `(hargs)]) (← `(⟨r, hres.symm, hpost⟩))
    let simpPost ← simpHres xs (← `(hr)) (← `(hargs))
    let meetsPost ←
      `(tactic|
          ( obtain ⟨r, hr, hpost⟩ := Millipede.Triple.option_some $sp hpre
            $simpPost:tactic
            exact $witnesses))
    return #[← `(tactic| refine ⟨?_, ?_⟩), agree, meetsPost]
  | .safeBySpec | .safeByTriple _ =>
    let triple ←
      match goal with
      | .safeByTriple tac =>
        let pre ← appIdents (mkCIdent (info.name ++ `Pre)) xs
        `((show Std.WP.Triple $(← appIdents f xs) $pre (fun _ => True) Lean.Order.bot by
              simp only [$f:ident]; $tac:tactic))
      | _ =>
        appIdents spec xs
    return #[←
          safeEnd (← `(tactic| obtain ⟨r, hr, -⟩ := Millipede.Triple.option_some $triple hpre))]

/-- The tactic that proves `f.safe` or `f.contract` of a function (pure or effectful) from the
normal form's specification and `f.denote_eq`. -/
def bridgeTactic (info : FnDecl) (callees : List (FnDecl × Option InstanceCall))
    (goal : BridgeGoal) : CommandElabM (TSyntax `tactic) := do
  let (denote, spec) := (mkCIdent (info.name ++ `denote_eq), mkCIdent (info.name ++ `spec))
  let coreSpec := mkCIdent (info.name ++ `coreSpec)
  let (xs, f, contract) := (info.paramIdents, mkCIdent info.name, goal matches .contract)
  let hyps := numberedIdents "__mp_callee" callees.length
  let stmt := mkCIdent (info.name ++ if contract then `Contract else `SafeGoal)
  let generic := if info.effectful then #[] else genericBinderNames info ++ genericHypNames info
  let evalMeaning (ys : Array Ident) (r : Term) : CommandElabM (TSyntax `tactic) :=
    `(tactic|
      ( have hm :=
          @$denote $generic* width setting.env setting.oracle $hyps* $ys* setting.world
            (by simp only [$r:term, Option.isSome_some])
        rw [$r:term, Option.map_some] at hm))
  let simpHres (ys : Array Ident) (r harg : Term) : CommandElabM (TSyntax `tactic) := do
    let ev ← evalMeaning ys r
    `(tactic|
        ( $ev:tactic
          simp only [Millipede.Core.Fn.Setting.ctx, $harg:term, hm, Option.some.injEq] at hres))
  let safeEnd (rTac : TSyntax `tactic) : CommandElabM (TSyntax `tactic) := do
    let ev ← evalMeaning xs (← `(hr))
    `(tactic|
        ( $rTac:tactic; $ev:tactic
          simp only [Millipede.Core.Fn.Setting.ctx, hargs]; rw [hm]; simp))
  let mut tacs ← bridgeIntroTacs info stmt coreSpec generic xs contract
  for ((callee, call?), hyp) in callees.zip hyps.toList do
    tacs := tacs.push (← calleeAgreement info callee call? hyp)
  let body ←
    if info.effectful then
      bridgeEffectTacs info xs coreSpec spec simpHres safeEnd contract
    else
      bridgePureTacs info xs f spec simpHres safeEnd goal
  `(tactic| ($(tacs ++ body);*))

/-- Prove `f.pre_of_isSome` of a function with a normal form: by the test the normal form starts
with when the function has a `requires` clause, and trivially otherwise. -/
def provePreOfSome (info : LocalFn) : CommandElabM Unit := do
  let name := info.name ++ `pre_of_isSome
  if info.effectful || (← hasTheorem name) then return
  let xs := info.generic.toArray.map (mkIdent ·.1) ++ info.paramIdents
  let nf ← liftTermElabM <| simpArgs #[info.name, hiddenName (← getEnv) info.name]
  -- unification reaches the test without walking the body, which `simp` does within a step limit
  let tac ← if info.hasRequires then
      `(tactic| (intro $xs* h; first
        | exact Millipede.pre_of_isSome_guard h
        | (simp only [$nf,*] at h
           split at h <;> first | assumption | simp [Millipede.isSome_throw] at h)))
    else `(tactic| (intro $xs* _; trivial))
  if let some msg ← tryProve name (preOfSomeStatement info.toFnDecl) tac then logError msg

/-- Attempt to prove `f.safe` via interval analysis, `f.spec`, or `triple?`. -/
def proveSafe (info : LocalFn) (calleeDecls : List (FnDecl × Option InstanceCall))
    (denoteProved specProved : Bool) (triple? : Option (TSyntax `tactic)) :
    CommandElabM (List MessageData) := do
  let (safeName, env) := (info.name ++ `safe, ← getEnv)
  let mut left : List MessageData := []
  if !(← hasTheorem safeName) && info.generic.isEmpty && Core.Fn.check info.body then
    let core := Lean.mkConst (coreName env info.name)
    let msg? ←
      proveByTerm safeName (Lean.mkConst (info.name ++ `SafeGoal)) do
          let hsig ← mkEqRefl (mkApp (Lean.mkConst ``Millipede.Core.Fn.sig) core)
          let checked ← mkEqRefl (Lean.mkConst ``Bool.true)
          withLocalDeclD `width (Lean.mkConst ``Millipede.Core.Width) fun width =>
              mkLambdaFVars #[width]
                (mkAppN (Lean.mkConst ``Millipede.Core.Fn.safe_of_check)
                  #[core, width, Lean.mkConst (info.name ++ `specs),
                    Lean.mkConst (info.name ++ `coreSpec), hsig, checked])
    if let some m := msg? then
      left := left ++ [m]
  if !(← hasTheorem safeName) then
    let mut tacs := #[]
    if denoteProved && specProved then
      tacs := tacs.push (← bridgeTactic info.toFnDecl calleeDecls .safeBySpec)
    if let (true, some triple) := (denoteProved && !info.effectful && info.hasEnsures, triple?) then
      tacs := tacs.push (← bridgeTactic info.toFnDecl calleeDecls (.safeByTriple triple))
    if tacs.isEmpty then
      let why :=
        if info.generic.isEmpty then m!"the interval analysis does not show it"
        else m!"the interval analysis does not read a generic function"
      left := left ++ [m!"`{safeName}` is not proved: {why}"]
    else
      let tac ←
        tacs[1:].foldlM (init := tacs[0]!) fun acc t =>
            `(tactic|
              first
              | $acc:tactic
              | $t:tactic)
      if let some m← tryProve safeName (pure (Lean.mkConst (info.name ++ `SafeGoal))) tac then
        left := left ++ [m]
  return left

/-- Attempt to prove `f.contract` from `f.denote_eq` and `f.spec`, or trivially when effectful
without a normal form or `ensures`. -/
def proveContract (info : LocalFn) (calleeDecls : List (FnDecl × Option InstanceCall))
    (denoteProved specProved : Bool) : CommandElabM (Option MessageData) := do
  let contractName := info.name ++ `contract
  let contractStmt := Lean.mkConst (info.name ++ `Contract)
  if ← hasTheorem contractName then
    return none
  let canBridge :=
    denoteProved &&
      (if info.effectful then info.hasNormalForm && specProved else specProved || !info.hasEnsures)
  if canBridge then
    return ←
        tryProve contractName (pure contractStmt)
            (← bridgeTactic info.toFnDecl calleeDecls .contract)
  if info.effectful && !info.hasNormalForm && !info.hasEnsures then
    return ←
        proveByTerm contractName contractStmt do
            forallTelescopeReducing contractStmt fun xs _ => mkLambdaFVars xs (mkConst ``True.intro)
  let reason :=
    if !info.hasNormalForm then m!"a function without a normal form has no proof of it yet"
    else
      if !info.effectful && !denoteProved then m!"`{info.name ++ `denote_eq}` is not proved"
      else m!"`{info.name}.spec` is not proved"
  return some m!"`{contractName}` is not proved, because {reason}"

/-- Prove what `mp def` can of a function once its normal-form specification `f.spec` is proved
or given up on: `f.denote_eq`, then `f.safe` by the interval analysis, from `f.spec` and
`f.denote_eq`, or from `f.denote_eq` and a triple that `triple?` proves, which says only that the
normal form gives a result, then `f.contract`. Returns the messages of what is left. -/
def proveCore (info : LocalFn) (callees : List Name) (triple? : Option (TSyntax `tactic) := none) :
    CommandElabM (List MessageData) := do
  let env ← getEnv
  let calleeDecls : List (FnDecl × Option InstanceCall) :=
    (pureCallees env callees).flatMap fun c =>
      match findFn? env c with
      | some decl =>
        if decl.generic.isEmpty then [(decl, none)]
        else (info.instanceCalls.filter (·.fn == c)).map (decl, some ·)
      | none => []
  let specProved ← hasTheorem (info.name ++ `spec)
  let denoteProved := info.hasNormalForm && (← hasTheorem (info.name ++ `denote_eq))
  let mut left ← proveSafe info calleeDecls denoteProved specProved triple?
  if let some m← proveContract info calleeDecls denoteProved specProved then
    left := left ++ [m]
  let proved := (← hasTheorem (info.name ++ `safe)) && (← hasTheorem (info.name ++ `contract))
  let claims :=
    if info.hasNormalForm then [`spec, `denote_eq, `safe, `contract] else [`safe, `contract]
  let openClaims ← claims.filterM fun c => return !(← hasTheorem (info.name ++ c))
  modifyEnv fun env =>
      updateLocalFn env
        { info with
          proved, openClaims }
  return left

/-- Whether `f.safe` is left unproved while `f.spec` is proved, for a function with a normal form.
`f.safe` follows from `f.spec` and `f.denote_eq`, so this is an error rather than a goal left for
`mp prove`, which proves only the specification. -/
def safeLeftWithSpec (info : LocalFn) : CommandElabM Bool := do
  return !info.effectful && coreStated (← getEnv) info && (← hasTheorem (info.name ++ `spec)) &&
      !(← hasTheorem (info.name ++ `safe))

/-- Prove the specification `f.spec` of the normal form with `tac` and tag it `@[spec]`. -/
def proveSpec (info : FnDecl) (tac : TSyntax `tactic) : CommandElabM (Option MessageData) := do
  let specName := info.name ++ `spec
  if let some msg←
      tryProve specName (specStatement info) tac
        (some (specStatement info (hiddenName (← getEnv) info.name))) then
    return some msg
  registerSpecAttr specName
  return none

/-- Prove `f.denote_eq` of a function with a typed body: `Typed.Exp.agrees` at the body, which
`checkSealed` and the kernel check as any other proof. -/
def proveTypedDenote (info : LocalFn) (b : Translate.Body) : CommandElabM Unit := do
  let msg? ←
    liftTermElabM do
        let env ← getEnv
        let some (.defnInfo stmt) := (env.setExporting false).find? (info.name ++ `DenoteEq)
          | throwError "`{info.name ++ `DenoteEq}` is not defined"
        addProof (info.name ++ `denote_eq) (mkConst (info.name ++ `DenoteEq))
            (← Translate.denoteProof b stmt.value) env (tactic := false)
  if let some msg := msg? then
    logError msg

/-- Elaborate `t` as a number known before the program runs, or refuse it; `what` names the number
in the refusal. -/
def elabStaticNat (t : Term) (what : String) (own : List FnDecl := []) : CommandElabM Nat :=
  liftTermElabM <|
    withSealedBodies do
      let e ← elabTermEnsuringType t (some (mkConst ``Nat))
      synthesizeSyntheticMVarsNoPostponing
      let e ← withRef t <| reduceStatic e own
      let some n := e.nat? <|> e.rawNatLit?
        | throwErrorAt t "{what} is a number known before the program runs"
      pure n

/-- Infer the bound on the instructions of one call of a function from its Core term, with the
callees' declared bounds for their calls, a C function's being what its `cost` clause declares,
and check a written bound against it. Defines `f.cost`, the declared bound, and `f.CostLe`, the
statement that the inferred bound is at most the declared one, returning the statement so
`proveCostLe` can prove `f.cost_le` asynchronously without stalling the main thread. -/
def declareCost (info : LocalFn) (written? : Option Term) : CommandElabM (LocalFn × Expr) := do
  let env ← getEnv
  let calleeCost (sym : String) : Nat :=
    ((findSym? env sym).map (·.costBound) <|>
          (findCSym? env sym).bind (·.declaredCost?) <|> instanceCost? env info.instances sym).getD
      0
  let bound := Core.Fn.costBound Millipede.declaredCostModel Core.Width.w64 info.body
  let inferred := bound.eval calleeCost
  let declared ←
    match written? with
    | none =>
      pure (roundCost inferred)
    | some t =>
      let n ← elabStaticNat t "a cost bound" [info.toFnDecl]
      unless inferred ≤ n do
        throwErrorAt t "the declared cost {n} is below the inferred bound {inferred}"
      pure n
  liftTermElabM (addMpDef (info.name ++ `cost) (mkConst ``Nat) (mkNatLit declared) (expose := true))
  let costLe := info.name ++ `CostLe
  let stmt ←
    liftTermElabM do
        let stmt ←
          costStatement info (bound.terms.toArray.map fun (sym, _) => (sym, calleeCost sym))
        addStatement costLe (mkSort .zero) stmt (expose := false)
        return stmt
  return ({ info with costBound := declared }, stmt)

/-- Prove `f.cost_le` from the `CostLe` statement returned by `declareCost`. -/
def proveCostLe (name : Name) (stmt : Expr) : CommandElabM Unit := do
  if let some msg←
      proveByTerm (name ++ `cost_le) (mkConst (name ++ `CostLe)) (mkDecideProof stmt) then
    logError msg

end Millipede.Meta
