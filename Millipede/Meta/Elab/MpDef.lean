module

public import Millipede.Meta.Elab.Invariants
public meta import Millipede.Meta.Elab.Invariants
public import Millipede.Meta.DebugLines
public meta import Millipede.Meta.DebugLines
public import Millipede.Meta.Elab.IfaceGen
public meta import Millipede.Meta.Elab.IfaceGen

@[expose] public meta section

/-! # Elaborator of `mp def`: the options of `mp def` and the command itself. -/

namespace Millipede.Meta

open Lean Elab Command Term Meta

/-! ## Options of `mp def`

Most of the time of `mp def` goes to the normal form and to the automatic attempt at the
obligations, so code that does not use them can turn them off. The callers of a function without
a normal form have none either. -/

register_option mp.normalForm : Bool := {
  defValue := true
  descr := "`mp def` defines the normal form `f` and proves `f.lexp_run` / `f.lexp_denoteM` / \
    `f.lexp_denote` (callers with a normal form need it)"
}

register_option mp.autoSafe : Bool := {
  defValue := true
  descr := "`mp def` tries to discharge the obligations (`f.safe`) with `mp_safe`; when false \
    only `f.SafeGoal` is defined (a term without partial operations still gets `f.safe`)"
}

register_option mp.autoSafe.kernelHeartbeats : Nat := {
  defValue := 10000
  descr := "heartbeat budget (in thousands) of the kernel's check of a proof found by `mp def`'s \
    automatic attempt (obligations or contract); a proof over it is dropped, the goal left to \
    `mp prove`"
}

register_option mp.autoSafe.maxHeartbeats : Nat := {
  defValue := 200000
  descr := "heartbeat budget (in thousands, like `maxHeartbeats`) of the automatic `mp_safe` \
    attempt of `mp def`; a failing attempt gives up after it (`mp prove` is not limited)"
}

/-- The identifiers of a syntax tree. -/
partial def identsOf (stx : Syntax) : Array Name :=
  match stx with
  | .ident _ _ n _ => #[n]
  | .node _ _ args => args.flatMap identsOf
  | _ => #[]

/-- Run a command under the section's `variable`s. If the command mentions one of them, or
`force` is set, every section variable is in scope while it is elaborated, and `mp def` then
narrows them to those the definition takes. Otherwise the definition is closed. -/
def withGenVars {α : Type} (stx : Syntax) (k : TermElabM α) (force := false) :
    CommandElabM α := do
  let sc ← getScope
  if sc.varDecls.isEmpty then return ← liftTermElabM k
  -- A command that mentions no variable is elaborated outside them, so it is closed.
  let ids := identsOf stx
  let names ← runTermElabM fun vars => vars.mapM fun v => return (← v.fvarId!.getDecl).userName
  unless force || sc.includedVars.length > 0 ||
      ids.any (fun i => names.any fun n => i == n || i.getRoot == n) do
    return ← liftTermElabM k
  runTermElabM fun vars => do
    let used ← vars.anyM fun v => do
      let n := (← v.fvarId!.getDecl).userName
      return ids.any fun i => i == n || i.getRoot == n
    let inc := (vars.zip sc.varUIds).filterMap fun (v, u) =>
      if sc.includedVars.contains u then some v else none
    genVarsRef.set (if used || force || !inc.isEmpty then vars else #[])
    genIncludedRef.set inc
    try k finally genVarsRef.set #[]; genIncludedRef.set #[]

/-- Run `k` with the section variables `drop` and their instances removed from the local context,
because the attempts at a definition's obligations and contract, and its theorems, cannot use a
variable the definition does not take. -/
def withoutVars {α : Type} (drop : Array Expr) (k : TermElabM α) : TermElabM α := do
  if drop.isEmpty then return ← k
  let ids := drop.map (·.fvarId!)
  let lctx := ids.foldl (fun l i => l.erase i) (← getLCtx)
  let insts := (← getLocalInstances).filter fun li => !ids.contains li.fvar.fvarId!
  withLCtx lctx insts k

/-- Run `k` with the section variables narrowed to those the generic function `info` takes, for a
command about an existing function such as `mp prove` or `ensures`. -/
def withFnGenVars {α : Type} (info : FnInfo) (k : TermElabM α) : TermElabM α := do
  let all ← genVarsRef.get
  let sel := info.genIdx.filterMap (all[·]?)
  unless sel.size == info.nGen do
    throwError "`{info.declName}` takes {info.nGen} variables of its section, not in scope here"
  genVarsRef.set sel
  try withoutVars (all.filter (!sel.contains ·)) k finally genVarsRef.set all

/-- The variables a generic definition takes, by Lean's inclusion rule for `variable`s with
`include` read as for a definition's theorems. They are the variables it mentions in `ids`, the
identifiers of the command, or whose free variables occur in `es`, its Core term and types, which
can hold a generic callee's hypothesis found in context. To these are added the variables their
types mention, and the instance binders and `include`d variables whose types mention only taken
variables. An `include`d variable whose type mentions no variable is always taken. The result is
in section order. A definition that uses no variable of an `include`d hypothesis such as
`h4 : 4 ≤ A.cap` is not generic over it, so its callers need not supply `A`. -/
def includedGenVars (ids : Array Name) (es : Array Expr) : TermElabM (Array Expr) := do
  let vars ← genVarsRef.get
  let occ := es.foldl (fun s e => collectFVars s e) {}
  let inc0 ← genIncludedRef.get
  let mut inc : Array Expr ← vars.filterM fun v => do
    let n := (← v.fvarId!.getDecl).userName
    let closedInc := inc0.contains v &&
      !(← instantiateMVars (← inferType v)).hasAnyFVar (fun f => vars.any (·.fvarId! == f))
    return ids.any (fun i => i == n || i.getRoot == n) || occ.fvarSet.contains v.fvarId! ||
      closedInc
  let mut changed := true
  while changed do
    changed := false
    for v in vars do
      if inc.contains v then continue
      let d ← v.fvarId!.getDecl
      let ty ← instantiateMVars d.type
      let dep ← inc.anyM fun w => return (← instantiateMVars (← inferType w)).containsFVar v.fvarId!
      let tyF := (collectFVars {} ty).fvarIds
      let inst := (d.binderInfo.isInstImplicit || inc0.contains v) && !tyF.isEmpty &&
        tyF.all fun f => inc.any (·.fvarId! == f)
      if dep || inst then
        inc := inc.push v; changed := true
  return vars.filter inc.contains

/-- A registered function as seen from its own section, so a generic one is taken at the
section's variables it takes and a closed one as it is. -/
def FnInfo.inScope (f : FnInfo) : TermElabM FnInfo := do
  if f.nGen == 0 || !f.genArgs.isEmpty then return f
  let all ← genVarsRef.get
  let sel := f.genIdx.filterMap (all[·]?)
  unless sel.size == f.nGen do
    throwError "`{f.declName}` is generic over variables not in scope here"
  return f.instantiate sel

/-- The `ensures` clause of the `mp def … ensures` being elaborated, from which the automatic
attempt at the obligations takes loop invariants. -/
initialize ensuresStxRef : IO.Ref (Option Syntax) ← IO.mkRef none

/-- Loop invariants for the automatic attempt at the obligations of a function whose loops have
the states `loops`. They are the `requires` clause, the `ensures` clause unless it mentions
`result`, and both together, each stated at every loop's state as `fun _ _ (acc, x, …, _) => …`
with the components named after the variables. A `&mut` parameter `p` among `muts` is read as
`p'`. -/
def invCandidates (loops : Array (Array String)) (muts : Array String) (req? ens? : Option Syntax)
    (cursors : Array (String × String × String) := #[]) : TermElabM (Array Syntax) := do
  if loops.isEmpty then return #[]
  -- The bounds of each cursor `x` over a slice parameter `s` that a loop carries:
  -- `x.lo ≤ x.hi ∧ x.hi ≤ s.len`, or `x.lo ≤ s.len` when the loop does not change `x.hi`.
  let cursorInv (ns : Array String) : TermElabM (Option Term) := do
    let id (x : String) : Ident := mkIdent (Name.mkSimple x)
    let mut out : Option Term := none
    for (lo, hi, r) in cursors do
      unless ns.contains lo || ns.contains hi do continue
      let rl := mkIdent (lenParamName r.toName)
      let c ← if ns.contains lo && ns.contains hi then `($(id lo) ≤ $(id hi) ∧ $(id hi) ≤ $rl)
        else if ns.contains lo then `($(id lo) ≤ $rl) else `($(id hi) ≤ $rl)
      out := some (← match out with | some o => `($o ∧ $c) | none => pure c)
    return out
  let flags := ["returned", "returned value", "left the loop", "_"]
  let pat (ns : Array String) (prime : Bool) : TermElabM Term := do
    let ps : Array Term ← (ns.push "_").mapM fun x =>
      if flags.contains x then `(_) else
        pure (mkIdent (Name.mkSimple (if prime && muts.contains x then x ++ "'" else x)))
    `(($(ps[0]!), $(ps.extract 1 ps.size),*))
  let alts (body : Syntax) (prime : Bool) : TermElabM Syntax := do
    let ts ← loops.mapM fun ns => do
      let p ← pat ns prime
      let body : Term ← match ← cursorInv ns with
        | some c => if body.isMissing then pure c else `($c ∧ $(⟨body⟩))
        | none => pure ⟨body⟩
      `(Lean.Parser.Tactic.invariantDotAlt| · fun _ _ $p => $body)
    `(Lean.Parser.Tactic.invariantAlts| invariants $ts*)
  let ens? := ens?.filter fun e => (e.find? (·.getId == `result)).isNone
  let mut out := #[]
  if !cursors.isEmpty then
    if let some _ ← loops.findSomeM? cursorInv then
      out := out.push (← alts .missing false)
  if let some r := req? then out := out.push (← alts r false)
  if let some e := ens? then out := out.push (← alts e true)
  if let (some r, some e) := (req?, ens?) then
    -- `requires` at the state, where each `&mut` parameter `p` is read as the component `p'`.
    let r' ← muts.foldrM (fun x (acc : Term) => do
      let p := mkIdent (Name.mkSimple x)
      `(let $p := $(mkIdent (Name.mkSimple (x ++ "'"))); $acc)) ⟨r⟩
    out := out.push (← alts (← `(($r' ∧ $(⟨e⟩)))) true)
  return out

/-- `f.exp_denoteM` and `f.exp_denote` of a function that calls no extern. They are derived from
its normal-form equation `runEq : f.exp.run env = f xs` at the parameters `xs` and from
`isPurePrf : f.exp.isPure = true`, and state `f.exp.denoteM oracle env = pure (f xs).run`, for
effectful callers, and `f.exp.denote oracle env w = ((f xs).run, w)`. `expC` is the Core term at the
variables over which the theorems are abstracted. `mp interface` uses it for each operation. -/
def addPureDenotes (declName : Name) (short : String) (expC isPurePrf runEq : Expr)
    (xs : Array Expr) : TermElabM Unit := do
  let gvs ← genVarsRef.get
  let some (_, lhs, fApp) := (← instantiateMVars (← inferType runEq)).eq?
    | throwError "internal error: the normal-form equation of `{short}`"
  let ty ← whnfR (← inferType expC)
  let (varTypes, expT, env) := (ty.appFn!.appArg!, ty.appArg!, lhs.appArg!)
  -- The result's carrier, expanded, as the normal form states it.
  let resTy ← instantiateMVars (← inferType fApp)
  let retCarrier := resTy.appArg!
  withLocalDeclD `oracle (mkConst ``Oracle) fun oracle => do
    let lhsM := mkAppN (mkConst ``Exp.denoteM) #[fsigNil, oracle, fenvNil, varTypes, expT, expC, env]
    let stId := mkApp2 (mkConst ``StateT [0, 0]) (mkConst ``World) (mkConst ``Id [0])
    let pureFn := mkApp3 (mkConst ``Pure.pure [0, 0]) stId
      (← synthInstance (mkApp (mkConst ``Pure [0, 0]) stId)) retCarrier
    let runF := mkApp2 (mkConst ``Id.run [0]) retCarrier fApp
    let p₁ := mkAppN (mkConst ``Exp.denoteM_of_isPure) #[fsigNil, mkConst ``PEnv.nil, oracle, varTypes, expT, expC, isPurePrf, env]
    let motive ← withLocalDeclD `v resTy fun v =>
      mkLambdaFVars #[v] (mkApp pureFn (mkApp2 (mkConst ``Id.run [0]) retCarrier v))
    let prfM ← mkEqTrans p₁ (← mkCongrArg motive runEq)
    let nameM := declName ++ `exp_denoteM
    addThm nameM (← mkForallFVars (#[oracle] ++ xs) (← mkEq lhsM (mkApp pureFn runF)))
      (← mkLambdaFVars (#[oracle] ++ xs) prfM)
    addDocStringCore nameM s!"`{short}` viewed in `StateM World` (for effectful callers)."
    withLocalDeclD `w (mkConst ``World) fun w => do
      let den := mkAppN (mkConst ``Exp.denote) #[fsigNil, oracle, fenvNil, varTypes, expT, expC, env, w]
      let rhsD ← mkAppM ``Prod.mk #[runF, w]
      let prfD ← mkCongrFun (mkAppN (mkAppN (mkConst nameM) gvs) (#[oracle] ++ xs)) w
      let dName := declName ++ `exp_denote
      addThm dName (← mkForallFVars (#[oracle, w] ++ xs) (← mkEq den rhsD))
        (← mkLambdaFVars (#[oracle, w] ++ xs) prfD)
      addDocStringCore dName s!"The denotation of `{short}.exp` is `{short}`; \
        the world is unchanged."

/-- Add `f.Safe'`, the form that callers' `mp_safe` uses as a simp lemma and a closer, which states
`∀ oracle env w, env.wf → f.req env → f.exp.safeWf oracle env w`, without `f.req env` when `req?` is
`none`. It is proved by `safeOf oracle env w hw h`. Both `mp def` and `mp interface` use it. -/
def addSafeSimp (declName : Name) (expC : Expr) (req? : Option Expr)
    (safeOf : Expr → Expr → Expr → Expr → Expr → Expr) : TermElabM Unit := do
  let ty ← whnfR (← inferType expC)
  let (varTypes, expT) := (ty.appFn!.appArg!, ty.appArg!)
  withLocalDeclD `oracle (mkConst ``Oracle) fun oracle =>
  withLocalDeclD `env (mkApp (mkConst ``Env) varTypes) fun env =>
  withLocalDeclD `w (mkConst ``World) fun w => do
    let body := mkAppN (mkConst ``Exp.safeWf) #[fsigNil, oracle, fenvNil, varTypes, expT, expC, env, w]
    withLocalDeclD `hw (mkApp2 (mkConst ``Env.wf) varTypes env) fun hw => do
    match req? with
    | some req =>
      withLocalDeclD `h (mkApp req env) fun h => do
        addThm (declName ++ `Safe') (← mkForallFVars #[oracle, env, w, hw, h] body)
          (← mkLambdaFVars #[oracle, env, w, hw, h] (safeOf oracle env w hw h))
    | none =>
      addThm (declName ++ `Safe') (← mkForallFVars #[oracle, env, w, hw] body)
        (← mkLambdaFVars #[oracle, env, w, hw] (safeOf oracle env w hw (mkConst ``True.intro)))

/-- The two-place borrows `(a[i], a[j])` in `stx`, as source text. -/
partial def pairBorrows (stx : Syntax) : Array String :=
  let isElem (z : Syntax) : Bool := match z with
    | `($_[$_]) | `($_[$_]!) => true
    | _ => false
  let here : Array String := match stx with
    | `(($x, $y)) => if isElem x && isElem y then #[stx.prettyPrint.pretty] else #[]
    | _ => #[]
  here ++ stx.getArgs.flatMap pairBorrows

/-- A hint after obligations left unproved in a function with two-place borrows, whose obligations
include that the two indices differ. A goal `False` is what is left of that obligation when the
indices may be equal. -/
def pairHint (stx : Syntax) (left : String) : String :=
  let pairs := pairBorrows stx
  let target := (left.splitOn "⊢ ").getLast!
  if pairs.isEmpty || !((target.splitOn "False").length > 1 || (target.splitOn "≠").length > 1)
  then ""
  else s!"\nhint: the borrow {", ".intercalate (pairs.toList.map (s!"`{·}`"))} takes two \
    cells of one array, so its obligations include that the two indices differ; a goal `False` \
    here usually means that they may be equal. State it in `requires` (as `i ≠ j`) or test it \
    before the borrow"

/-- The tactic that proves that a default value is well formed: a structure's fields and an
array's elements are taken apart, and each is trivially well formed or a size that is zero. -/
def wfDefaultTac : TermElabM Syntax :=
  `(tactic| first
    | trivial
    | ((repeat' apply And.intro) <;>
        (try simp only [Millipede.Field.get, Millipede.Data.word_wf]) <;>
        first | trivial | exact Nat.zero_le _)
    | ((repeat' (first | trivial | exact Nat.zero_le _ | apply And.intro | intro _)); done))

register_option mp.wfOk.explain : Bool := {
  defValue := false
  descr := "`mp def` logs why it adds no `f.wfOk`"
}

/-- The tactic that proves `Exp.WfOk` of a term: it unfolds the term and the definitions of
`Exp.WfOk`, rewrites each call by the callee's `g.wfOk` theorem in `wfOks`, and closes what is
left, which is loop caps, literals and tuple constructors. A callee's `g.wfOk` may have
hypotheses on sizes, which `omega` proves at an instance. With `leave`, a goal that nothing closes
is left instead of failing. -/
def wfOkTac (unfold : Array Name) (wfOks : Array Name) (leave : Bool := false) :
    TermElabM Syntax := do
  let ls ← wfOks.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkCIdent n):ident)
  -- The terms are unfolded by `delta`, which needs no equation lemma.
  let ds := unfold.map mkCIdent
  let dflt ← wfDefaultTac
  -- `simp` may leave a callee's goal when its implicit arguments differ from the theorem's
  -- syntactically, or when the theorem has hypotheses, and `apply` closes it up to definitional
  -- unfolding.
  let calls ← wfOks.foldrM (fun n acc => `(tactic| first
      | (apply $(mkCIdent n):ident <;> try (have := Millipede.Word.le_max; omega))
      | $acc:tactic))
    (← `(tactic| fail))
  let last ← if leave then `(tactic| skip) else `(tactic| fail)
  `(tactic| (delta $ds*; simp [Millipede.Exp.WfOk, Millipede.Place.WfOk, Millipede.Place.DfltWf,
    Millipede.RArgs.WfOk, Millipede.EArgs.WfOk, Millipede.Atom.litWf, Millipede.Args.litWf,
    Millipede.Prim.keepsWf, $ls,*] <;> (repeat' with_reducible apply And.intro) <;>
    first
      | $calls:tactic
      | (have := Millipede.Word.le_max; omega)
      | exact $(mkCIdent `Millipede.Ctor.tupBuild_wfLaw) _ _ _ _ _
      | (show Millipede.Data.wf _; $(⟨dflt⟩):tactic)
      | $last:tactic))

/-- Whether `e` is a comparison `a ≤ b` or `a < b` of naturals. -/
def isNatCmp (e : Expr) : Bool :=
  (e.isAppOfArity ``LE.le 4 || e.isAppOfArity ``LT.lt 4) && e.getArg! 0 == Lean.mkConst ``Nat

/-- A proof of `stmt` from hypotheses: the goals that `tac` leaves, when each is a comparison of
naturals over the generic variables `gvs` alone. The result is the hypotheses and the proof, as a
function of them. -/
def proveUnderSizes (stmt : Expr) (tac : Syntax) (gvs : Array Expr) :
    TermElabM (Option (Array Expr × Expr × Expr)) := do
  let s ← saveState
  let attempt : TermElabM (Option (Array Expr × Expr × Expr)) := do
    let mv ← mkFreshExprMVar stmt
    let remaining ← Elab.Term.withoutErrToSorry <|
      Elab.Tactic.run mv.mvarId! (Elab.Tactic.evalTactic tac)
    let mut hyps : Array Expr := #[]
    for g in remaining do
      let t ← instantiateMVars (← g.getType)
      unless isNatCmp t && !t.hasMVar && !t.hasAnyFVar (fun f => !gvs.contains (.fvar f)) do
        return none
      unless hyps.contains t do hyps := hyps.push t
    let decls := hyps.mapIdx fun i t => (Name.mkSimple s!"h{i}", fun _ => pure t)
    withLocalDeclsD decls fun hs => do
      for g in remaining do
        let t ← instantiateMVars (← g.getType)
        g.assign hs[hyps.idxOf t]!
      let prf ← instantiateMVars mv
      if prf.hasMVar || prf.hasSorry then return none
      return some (hyps, ← mkForallFVars hs stmt, ← mkLambdaFVars hs prf)
  let r ← tryCatchRuntimeEx attempt fun _ => pure none
  if r.isNone then s.restore
  return r

/-- Add `f.wfOk : f.exp.WfOk`, which says that `f`'s Core term keeps values well formed. The proof
unfolds `f.exp` and cites each callee's `g.wfOk`, so it never unfolds a callee. When a callee has
no such theorem or the proof fails, nothing is added, and neither do `f`'s callers get one. In a
definition generic over sizes, `f.wfOk` assumes the comparisons of sizes that the proof cannot
show for every size, such as `n ≤ Word.max + 1` for a loop that runs `n` times, and each instance
of `f` proves them. -/
def addWfOk (declName : Name) (stmt : Expr) (unfold : Name) (callees : List FnInfo) :
    TermElabM Unit := do
  let env ← getEnv
  let explain (m : String) : TermElabM Unit := do
    if mp.wfOk.explain.get (← getOptions) then
      logInfo m!"`{declName}.wfOk` is not added: {m}"
  if let some g := callees.find? fun g => !env.contains (g.declName ++ `wfOk) then
    explain s!"the callee `{g.declName}` has no `wfOk`"
    return
  let wfOks := (callees.map (·.declName ++ `wfOk)).toArray
  match ← tryProveE stmt (← wfOkTac #[unfold] wfOks) with
  | .ok p =>
    addThm (declName ++ `wfOk) stmt p
    addDocStringCore (declName ++ `wfOk) "The Core term keeps values well formed."
  | .error m =>
    let gvs ← genVarsRef.get
    if !gvs.isEmpty then
      if let some (_, ty, p) ← proveUnderSizes stmt (← wfOkTac #[unfold] wfOks true) gvs then
        addThm (declName ++ `wfOk) ty p
        addDocStringCore (declName ++ `wfOk)
          "The Core term keeps values well formed when the sizes satisfy the hypotheses."
        return
    explain m

/-- What the `mp def` being elaborated is, as the elaborator's phases read it. It is data the
elaborator computes with: the header and body that `elabHeaderBody` returns, the generic variables
the definition takes, and the facts about the signature that the phases branch on. -/
structure DefSite where
  /-- The `mp def` command. -/
  stx : Syntax
  /-- The identifier that names the function. -/
  nameStx : Syntax
  /-- The doc comment of the command, when it has one. -/
  doc? : Option (TSyntax ``Parser.Command.docComment)
  /-- The full name of the function. -/
  declName : Name
  /-- The name as written. -/
  short : Name
  /-- Each parameter with its type, passing mode and syntax. -/
  params : Array (Name × STy × PMode × Syntax)
  /-- The result type. -/
  ret : STy
  /-- The body in A-normal form. -/
  body : AExp
  /-- The `requires` clause, when there is one. -/
  req? : Option Syntax
  /-- The generic variables that the definition takes. -/
  gvs : Array Expr
  /-- Whether the body has no effect. -/
  isPure : Bool
  /-- Whether a parameter is a reference or the definition has a `requires`. -/
  isRef : Bool
  /-- The context of the parameters, last parameter first. -/
  ctx : Ctx
  /-- The Core types of that context. -/
  varTypes : Expr
  /-- The signature record that the registry will hold, before `hasSafe` is known. -/
  info0 : FnInfo
  /-- The name of `f.exp`. -/
  expName : Name
  /-- Whether the definition has a normal form. -/
  doNf : Bool

/-- A constant of the definition's generic variables applied to them. -/
def DefSite.gcn (d : DefSite) (n : Name) : Expr := mkAppN (mkConst n) d.gvs
/-- The Core type of the result of `f.exp`. -/
def DefSite.expT (d : DefSite) : Expr := d.info0.expTyExpr
/-- The source type of the result of `f.exp`, as a Core type. -/
def DefSite.expX (d : DefSite) : Expr := d.info0.expTyX.toTy
/-- The source type of the result of `f.exp`. -/
def DefSite.expSTy (d : DefSite) : STy := d.info0.expTy
/-- The parameters as local declarations. -/
def DefSite.paramDecls (d : DefSite) : List (Name × Expr) :=
  d.params.toList.map fun (x, t, _, _) => (x, t.carrier)
/-- The type of environments of the parameters. -/
def DefSite.envTy (d : DefSite) : Expr := mkApp (mkConst ``Env) d.varTypes
/-- The positions of the slice parameters that are views, whose length parameter follows. -/
def DefSite.viewIdx (d : DefSite) : List Nat :=
  let pms := d.params.map fun (x, t, m, _) => (x, t, m)
  (List.range d.params.size).filter fun k => isLenParam pms (k + 1)
/-- Whether the definition has a `requires`, written or implied by a slice parameter. -/
def DefSite.hasReq (d : DefSite) : Bool := d.req?.isSome || !d.viewIdx.isEmpty

/-- Add `f.exp`, `f.lexp`, `f.closure`, `f.close_eq` and `f.lexp_named`, and give the term of the
body and the term that calls by signature. -/
def addExpTerms (d : DefSite) : TermElabM (Expr × ByNameTerm) := do
  let declName := d.declName
  let short := d.short
  let body := d.body
  let ctx := d.ctx
  let varTypes := d.varTypes
  let info0 := d.info0
  let gcn := d.gcn
  loopNamesRef.set #[]
  let (expVal, _) ← emit ctx body
  -- One copy of each repeated subterm, such as the context `varTypes` that every node of a depth carries,
  -- so that the kernel and `simp` compare them by pointer.
  let expVal := ShareCommon.shareCommon' expVal
  modifyEnv (loopNamesExt.addEntry · (declName, ← loopNamesRef.get))
  recordNodeLines declName body
  let expName := declName ++ `exp
  let expTy := mkApp3 (mkConst ``Exp) fsigNil varTypes info0.expTyExpr
  -- An `inline` function's term is in the interface, so importers may inline it.
  addDef expName expTy expVal (expose := info0.isInline)
  addDocStringCore expName s!"The core term of `{short}` (generated by `mp def`)."
  -- The term that calls by name, its closure, and the proofs that the closure gives `f.exp` and
  -- that the term carries no callee body.
  let bn ← emitByName ctx body
  let lexpName := declName ++ `lexp
  -- A generic function's term is visible to its callers too, which evaluate its bounds at their
  -- instance.
  addDef lexpName (mkApp3 (mkConst ``Exp) bn.delta varTypes info0.expTyExpr)
    (ShareCommon.shareCommon' bn.term) (expose := info0.isInline || info0.nGen != 0) (eqns := false)
  addDocStringCore lexpName s!"The core term of `{short}` that calls each callee by name \
    (generated by `mp def`)."
  let closName := declName ++ `closure
  addDef closName (mkApp (mkConst ``Closure) bn.delta) bn.closure (compile := false)
  addDocStringCore closName s!"The site name and core term of each callee of `{short}` \
    (generated by `mp def`)."
  let closeE := mkAppN (mkConst ``Exp.close)
    #[bn.delta, gcn closName, varTypes, info0.expTyExpr, gcn lexpName]
  let expTyFull := mkApp3 (mkConst ``Exp) fsigNil varTypes info0.expTyExpr
  addThm (declName ++ `close_eq) (mkApp3 (mkConst ``Eq [2]) expTyFull closeE (gcn expName))
    (mkApp2 (mkConst ``Eq.refl [2]) expTyFull (gcn expName))
  addDocStringCore (declName ++ `close_eq) s!"The term of `{short}` that calls by name, closed \
    under its callees' terms, is `{short}.exp` (generated by `mp def`)."
  let boolT := Lean.mkConst ``Bool
  addThm (declName ++ `lexp_named) (mkApp3 (mkConst ``Eq [1]) boolT
      (mkAppN (mkConst ``Exp.named) #[bn.delta, varTypes, info0.expTyExpr, gcn lexpName])
      (mkConst ``Bool.true))
    (mkApp2 (mkConst ``Eq.refl [1]) boolT (mkConst ``Bool.true))
  addDocStringCore (declName ++ `lexp_named) s!"The term `{short}.lexp` calls only by name \
    (generated by `mp def`)."
  return (expVal, bn)

/-- The meanings of the callees of `f.lexp`, in the order of its signatures, from their normal
forms `fns`: a `PEnv` for a pure definition and, given the oracle, an `FEnv` for an effectful one.
The entry of a callee `g` takes the argument environment apart into `g`'s parameters. -/
def calleeEnvTerm (d : DefSite) (bn : ByNameTerm) (fns : Array Expr) (oracle? : Option Expr) :
    MetaM Expr := do
  let some sigs := fsigListElems bn.delta | throwError "internal error: the signatures of `{d.short}`"
  let tails := (List.range (sigs.size + 1)).toArray.map fun i =>
    sigs.toList.drop i |>.foldr (fun s acc => mkApp3 (mkConst ``List.cons [1]) (mkConst ``FSig) s acc)
      (mkApp (mkConst ``List.nil [1]) (mkConst ``FSig))
  let mut acc := Lean.mkConst (if oracle?.isSome then ``FEnv.nil else ``PEnv.nil)
  for i' in [0:sigs.size] do
    let i := sigs.size - 1 - i'
    let some g ← d.body.callees.findM? (fun g => return (← instantiateMVars (g.const `exp)) == bn.bodies[i]!)
      | throwError "internal error: a callee of `{d.short}`"
    let ps := g.psOs.1
    let n := ps.length
    let entry ← withLocalDeclD `env (mkApp (mkConst ``Env) (tyList ps)) fun envV => do
      let args := (List.range n).toArray.map fun k =>
        let j := n - 1 - k
        mkApp4 (Lean.mkConst ``Env.get) (ps[j]!.toTy) (tyList ps) envV (memExpr ps j)
      let call := mkAppN fns[i]! ((if g.isPure then #[] else oracle?.toArray) ++ args)
      let val ← if oracle?.isSome && g.isPure then do
          let ty ← inferType call
          let c := if ty.isAppOfArity ``Id 1 then ty.appArg! else ty
          let stId := mkApp2 (mkConst ``StateT [0, 0]) (mkConst ``World) (mkConst ``Id [0])
          pure (mkApp4 (mkConst ``Pure.pure [0, 0]) stId
            (← synthInstance (mkApp (mkConst ``Pure [0, 0]) stId)) c
            (mkApp2 (mkConst ``Id.run [0]) c call))
        else pure call
      mkLambdaFVars #[envV] val
    acc := mkAppN (Lean.mkConst (if oracle?.isSome then ``FEnv.cons else ``PEnv.cons))
      #[sigs[i]!, tails[i+1]!, entry, acc]
  return acc

/-- Add `f.syms` and `f.noCalls`, which tell a caller the extern symbols the function can call. -/
def addSymsDecls (d : DefSite) (expVal : Expr) : TermElabM Unit := do
  let nameStx := d.nameStx
  let declName := d.declName
  let short := d.short
  let params := d.params
  let gvs := d.gvs
  let varTypes := d.varTypes
  let info0 := d.info0
  let expName := d.expName
  let gcn := d.gcn
  -- The capability classes that `short` does not hold, whose externs it must not reach.
  if gvs.isEmpty then
    let held := (← params.toList.mapM fun (_, t, _, _) => tokenClasses t).flatten ++
      (← grantRef.get)
    -- The extern symbols that `short` can call, as `f.syms`, which callers use in place of the
    -- body.
    let syms? ← symsProof varTypes info0.expTyExpr (mkConst expName) expVal
    if let some (L, prf) := syms? then
      addThm (declName ++ `syms) (← symsStmt varTypes info0.expTyExpr (mkConst expName) L) prf
      addDocStringCore (declName ++ `syms) s!"The extern symbols `{short}` can call, callees \
        included (generated by `mp def`)."
    let what := m!"`{short}`"
    let (eE, sE) := (Lean.mkConst expName, Lean.mkConst (declName ++ `syms))
    let nc ← match syms? with
      | some (L, _) => noCallsOfSyms what nameStx varTypes info0.expTyExpr eE held L sE
      | none => noCallsProof what nameStx varTypes info0.expTyExpr eE held
    if let some (ty, prf) := nc then
      addThm (declName ++ `noCalls) ty prf
      addDocStringCore (declName ++ `noCalls) s!"No run of `{short}` calls an extern symbol of a \
        capability class it holds no token of (generated by `mp def`)."
  else
    -- A generic function's `f.syms` holds for every value of its variables, so that a caller in
    -- another module, which does not see the body, cites it at its instance.
    if let some (L, prf) ← symsProof varTypes info0.expTyExpr (gcn expName) expVal then
      addThm (declName ++ `syms) (← symsStmt varTypes info0.expTyExpr (gcn expName) L) prf
      addDocStringCore (declName ++ `syms) s!"The extern symbols `{short}` can call, callees \
        included (generated by `mp def`)."

/-- The `requires` of the definition on the parameters `xs`, followed by what every caller guarantees of a slice argument `a[lo...<hi]`, which is that its length is at most the array's and that the cells below `s.len` are full. -/
def requiresOf (d : DefSite) (xs : Array Expr) (warn : Bool := false) : TermElabM Expr := do
  let params := d.params
  let req? := d.req?
  let viewIdx := d.viewIdx
  let user ← match req? with
    | none => pure none
    | some r => some <$> elabContract r (warn := warn)
  let views ← viewIdx.mapM fun k => do
    let sv := xs[k]!; let lv := xs[k + 1]!
    let .slice _ n := params[k]!.2.1 | throwError "internal error: slice parameter"
    let lenN := mkApp (mkConst ``UInt64.toNat) lv
    let bound ← mkAppM ``LE.le #[lenN, n]
    let full ← withLocalDeclD `k (mkConst ``Nat) fun kv => do
      let lt ← mkAppM ``LT.lt #[kv, lenN]
      let isF ← mkEq (← mkAppM ``Slots.isFull #[sv, kv]) (mkConst ``Bool.true)
      mkForallFVars #[kv] (← mkArrow lt isF)
    mkAppM ``And #[bound, full]
  let all := user.toList ++ views
  match all.reverse with
  | [] => return mkConst ``True
  | last :: rest => rest.foldlM (fun acc p => mkAppM ``And #[p, acc]) last

/-- The `requires` as a predicate on environments. -/
def requiresFun (d : DefSite) : TermElabM Expr := do
  let params := d.params
  let ctx := d.ctx
  let varTypes := d.varTypes
  let paramDecls := d.paramDecls
  let envTy := d.envTy
  let reqFun ← withLocalDeclsDND paramDecls.toArray fun xs => do
    let p ← requiresOf d xs (warn := true)
    let lam ← mkLambdaFVars xs p
    withLocalDeclD `env envTy fun env => do
      let n := params.size
      let gets := (List.range n).map fun i =>
        -- Parameter `i` in source order is at de Bruijn index `n - 1 - i`.
        mkApp4 (mkConst ``Env.get) ctx[n - 1 - i]!.ty.toTy varTypes env (memExpr ctx.tys (n - 1 - i))
      mkLambdaFVars #[env] (lam.beta gets.toArray).headBeta
  return reqFun

/-- Add the function bundle `f.fn` or `f.fnRef`, with `f.req` for a function with references, and give the bundle's name and the statement that it passes the linearity checker. -/
def addBundle (d : DefSite) (reqFun : Expr) : TermElabM (Name × Expr) := do
  let declName := d.declName
  let short := d.short
  let params := d.params
  let ret := d.ret
  let gvs := d.gvs
  let isRef := d.isRef
  let varTypes := d.varTypes
  let info0 := d.info0
  let expName := d.expName
  let gcn := d.gcn
  let envTy := d.envTy
  -- The bundle and linearity.
  let modes := params.toList.reverse.map (·.2.2.1)
  let (bundleName, wfLhs) ← if isRef then do
      let reqName := declName ++ `req
      addDef reqName (← mkArrow envTy (mkSort .zero)) reqFun
      addDocStringCore reqName s!"The `requires` of `{short}`, on environments."
      let (_, os) := info0.psOs
      let fnRefName := declName ++ `fnRef
      addDef fnRefName (mkApp4 (mkConst ``FnRef) fsigNil varTypes (tyList os) ret.toTy)
        (mkAppN (mkConst ``FnRef.mk) #[fsigNil, varTypes, tyList os, ret.toTy, ← siteNameExpr declName gvs,
          gcn expName, gcn reqName])
      addDocStringCore fnRefName s!"The function bundle of `{short}` (reference parameters), \
        for callers and proofs."
      let msE := modes.foldr (fun m acc => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Mode)
        m.toExpr acc) (mkApp (mkConst ``List.nil [0]) (mkConst ``Mode))
      -- A slice parameter is a view binder, since every caller passes a view place for it.
      let vsE := toExpr (params.toList.reverse.map fun (_, t, m, _) =>
        m != PMode.own && t matches .slice _ _)
      pure (fnRefName, mkAppN (mkConst ``FnRef.wf) #[fsigNil, varTypes, tyList os, ret.toTy, gcn fnRefName, msE,
        vsE])
    else do
      let fnName := declName ++ `fn
      addDef fnName (mkApp3 (mkConst ``Fn) fsigNil varTypes ret.toTy)
        (mkAppN (mkConst ``Fn.mk) #[fsigNil, varTypes, ret.toTy, toExpr short.toString, gcn expName,
          mkLambda `_ .default envTy (mkConst ``True)])
      addDocStringCore fnName s!"The function bundle of `{short}`, for callers and the compiler."
      pure (fnName, mkApp4 (mkConst ``Fn.wf) fsigNil varTypes ret.toTy (gcn fnName))
  return (bundleName, wfLhs)

/-- The first type in the carrier `carrier` that a module outside the library declares with a
hand-written `Data` instance, not one from `deriving Data`. The types of Lean's core and of the
library, such as `Except` and `Slots`, are searched through their type arguments. -/
partial def handWritten? (carrier : Expr) : MetaM (Option Expr) := do
  let some c := carrier.getAppFn.constName? | return none
  let env ← getEnv
  let lib := match env.getModuleIdxFor? c with
    | some i => let m := env.header.moduleNames[i.toNat]!
                [`Init, `Std, `Lean, `Millipede].any (·.isPrefixOf m)
    | none => false
  unless lib do
    return if env.contains (c ++ `instData) then none else some carrier
  for a in carrier.getAppArgs do
    if (← whnfR (← inferType a)).isType then
      if let some r ← handWritten? (← whnfR a) then return some r
  return none

/-- Add `f.built`, the proof that each parameter type, `&mut` referent type and the result type
of `f` is built (`Ty.Built`), which instance
search over `Data.Built` finds. A function with a type that is not built gets no `f.built`, and a
warning names the type when a module outside the library gives it a hand-written `Data` instance,
whose `repr` may read padding. A type that holds a type parameter of a generic definition is
checked where `mp program` uses an instance. -/
def addBuilt (d : DefSite) : TermElabM Unit := do
  let (_, os) := d.info0.psOs
  let ret := d.ret.toTy
  let sigTy := mkApp3 (mkConst ``Sig.Built) d.varTypes (tyList os) ret
  let prf? ← try
      some <$> mkAppOptM ``Sig.Built.ofInst #[d.varTypes, tyList os, ret, none, none, none]
    catch _ => pure none
  if let some prf := prf? then
    let n := d.declName ++ `built
    addThm n sigTy prf
    addDocStringCore n s!"The parameter, `&mut` referent and result types of `{d.short}` are built \
      (generated by `mp def`)."
    return
  -- the first type that is not built and names a type with a hand-written instance
  let tys := d.params.toList.reverse.map (·.2.1) ++ [d.ret]
  for t in tys do
    let tE := t.toTy
    if tE.hasFVar then continue
    let ok ← try
        discard <| mkAppOptM ``Sig.Built.ofInst #[tyList [t], tyList [], Lean.mkConst ``Ty.unit, none, none, none]
        pure true
      catch _ => pure false
    if ok then continue
    let some c ← handWritten? (← whnfR (mkApp (mkConst ``Ty.carrier) tE)) | continue
    -- The seeded bug `built-silent` drops the warning.
    if ← doMutant "built-silent" then return
    logWarningAt d.nameStx m!"`{d.short}` takes or returns `{c}`, which is not a built type \
      (`Ty.Built`): its `Data` instance is not derived, so its `repr` may read padding, and `mp def` \
      declares no `{d.short}.built`"
    return

/-- Add `f.wf`, the proof that the definition passes the linearity and borrow checker. -/
def addWf (d : DefSite) (expVal : Expr) (bundleName : Name) (wfLhs : Expr) : TermElabM Unit := do
  let declName := d.declName
  let short := d.short
  let ret := d.ret
  let gvs := d.gvs
  let isRef := d.isRef
  let varTypes := d.varTypes
  let info0 := d.info0
  let expName := d.expName
  let gcn := d.gcn
  -- Checked only by the kernel, in the background, since theorems are checked asynchronously.
  -- The elaborator's own checks make a rejection an internal error, so a `whnf` pre-check would
  -- only add the cost of a second evaluation.
  let (wfProp, wfPrf) ← decideProof wfLhs
  let wfName := declName ++ `wf
  -- The kernel evaluates the fast checker `Exp.chk` on the body alone, and each call site takes
  -- the callee's `wf` theorem.
  let fast? ← match ← sitesProof expVal `wf with
    | some hS =>
      if isRef then do
        let args := wfLhs.getAppArgs
        let st := mkApp3 (mkConst ``fRef) varTypes args[5]! args[6]!
        let (_, h) ← decideProof (mkAppN (mkConst ``Exp.chkBody) #[fsigNil, varTypes, info0.expTyExpr, gcn expName, st])
        pure (some (mkAppN (mkConst ``FnRef.wf_of_chk) (args ++ #[h, hS])))
      else do
        let (_, h) ← decideProof (mkAppN (mkConst ``Exp.chkBody) #[fsigNil, varTypes, info0.expTyExpr, gcn expName,
          mkApp (mkConst ``St.ofCtx) varTypes])
        pure (some (mkAppN (mkConst ``Fn.wf_of_chk) #[fsigNil, varTypes, ret.toTy, gcn bundleName, h, hS]))
    | none => pure none
  if gvs.isEmpty then addThm wfName wfProp (fast?.getD wfPrf)
  else
    -- A generic function evaluates the whole checker on its term, callees included, unless a
    -- callee's body is not visible here, when it cites the callees' `wf` theorems.
    let prf := if ← Analyse.deepFor expName then wfPrf else fast?.getD wfPrf
    if let some prf ← genericWf wfProp prf gvs then addThm wfName wfProp prf
  addDocStringCore wfName s!"`{short}` passes the linearity and borrow checker (kernel `decide`)."

/-- The callees of the definition `d` that are generic functions at an implementation, each with
the term that calls its specialisation, which replaces the call in the normal form. -/
def calleeAts (d : DefSite) : TermElabM (Array (FnInfo × Expr)) := do
  let env1 ← getEnv
  let mut seen : Array Expr := #[]
  let mut atCount : NameMap Nat := {}
  let mut ats : Array (FnInfo × Expr) := #[]
  for g in d.body.callees do
    unless env1.contains g.declName do continue
    let e ← instantiateMVars (g.const `exp)
    if seen.contains e then continue
    seen := seen.push e
    if ← atImplementation g then
      let k := (atCount.find? g.declName).getD 0 + 1
      atCount := atCount.insert g.declName k
      ats := ats.push (g, ← specialiseCallee d.declName g (g.const .anonymous) k)
  return ats

/-- The callee of `d` named by each signature of its term by name, in the order of the signatures. -/
def sigCallees (d : DefSite) (bn : ByNameTerm) : TermElabM (Array FnInfo) :=
  bn.bodies.mapM fun b => do
    let some g ← d.body.callees.findM? (fun g => return (← instantiateMVars (g.const `exp)) == b)
      | throwError "internal error: a callee of `{d.short}`"
    pure g

/-- Add `f.isPure`, which says that the Core term of the pure definition `d` calls no extern. -/
def addPureFacts (d : DefSite) (expVal : Expr) : TermElabM Unit := do
  let declName := d.declName
  let short := d.short
  let nameStx := d.nameStx
  let varTypes := d.varTypes
  let gvs := d.gvs
  let expName := d.expName
  let body := d.body
  let expT := d.expT
  let gcn := d.gcn
  do
    let isPureEq ← mkEq (mkApp4 (mkConst ``Exp.isPure) fsigNil varTypes expT (gcn expName))
      (mkConst ``Bool.true)
    let nilB := mkApp (mkConst ``List.nil [0]) (mkConst ``Bool)
    -- The kernel evaluates the shallow fold on the body alone, and each call site takes the
    -- callee's `isPure` theorem.
    let sitesPure? ← if gvs.isEmpty then sitesProof expVal `isPure else pure none
    let pureNow ← if gvs.isEmpty then pure (Lean.mkConst ``Bool.false) else
      withTransparency .all <| whnf (mkApp4 (mkConst ``Exp.isPure) fsigNil varTypes expT (gcn expName))
    discard <| if let some hS := sitesPure? then do
        let (_, h) ← decideProof (mkApp4 (mkConst ``Exp.isPureS) fsigNil varTypes expT (gcn expName))
        addThm (declName ++ `isPure) isPureEq
          (mkAppN (mkConst ``Exp.isPure_of_sites) #[fsigNil, varTypes, expT, gcn expName, nilB, h, hS])
        pure (Lean.mkConst (declName ++ `isPure))
      else if gvs.isEmpty || pureNow.isConstOf ``Bool.true then do
        -- `f.isPure` for callers, which do not see the body of `f.exp`.
        addThm (declName ++ `isPure) isPureEq (← mkExpectedTypeHint (mkApp2
          (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)) isPureEq)
        pure (gcn (declName ++ `isPure))
      else do
        -- Generic over an implementation, a callee's body is opaque, so its `g.isPure` lemma
        -- from the interface is used and the other terms are unfolded. Then `f.isPure` is
        -- added for callers.
        let env ← getEnv
        let ds := (#[expName] ++ (body.callees.filter fun (g : FnInfo) =>
            !env.contains (g.declName ++ `isPure)).map (·.declName ++ `exp)).map mkCIdent
        let ls ← (body.callees.filter fun (g : FnInfo) =>
            env.contains (g.declName ++ `isPure)).mapM fun g =>
          `(Lean.Parser.Tactic.simpLemma| $(mkCIdent (g.declName ++ `isPure)):ident)
        let cl ← (body.callees.filter fun (g : FnInfo) =>
            env.contains (g.declName ++ `isPure)).foldrM (fun g acc =>
            `(tactic| first | apply $(mkCIdent (g.declName ++ `isPure)) | $acc:tactic))
          (← `(tactic| fail))
        let dls ← ds.mapM fun d => `(Lean.Parser.Tactic.simpLemma| $d:ident)
        let tac ← `(tactic| (simp (config := { decide := true })
          [$dls,*, Millipede.Exp.isPure, $(ls.toArray),*] <;> (repeat' apply And.intro) <;> $cl))
        match ← tryProveE isPureEq tac with
        | .ok p =>
          addThm (declName ++ `isPure) isPureEq p
          pure (gcn (declName ++ `isPure))
        | .error m => throwErrorAt nameStx "`{short}` is not shown pure generically:\n{m}"


/-- The tactic that proves `f.closure_sem`: the meaning of each closed callee body, read off the
callee's `g.exp_denote` at the components of the argument environment, is the callee's entry.
Each entry's proof ends at a term headed by the callee's normal form `g`, as the entry is, so that
the kernel compares the arguments of `g` and never unfolds `g`, whose loops it would run. -/
def closureSemTac (callerPure : Bool) (callees : Array FnInfo) : TermElabM Syntax := do
  let mut tac ← `(tactic| intro oracle)
  for g in callees do
    let n := g.psOs.1.length
    let names : List (TSyntax `term) :=
      (List.range n).map fun i => ⟨(mkIdent (Name.mkSimple s!"x{i}")).raw⟩
    let pat ← names.foldlM (fun acc x => `(Millipede.Env.cons $x $acc)) (← `(Millipede.Env.nil))
    let den ← exprToSyntax (g.const `exp_denote)
    let args := names.toArray
    let entry ← if !g.isPure then
        `(fun env w => by match env with
          | $pat:term => exact ($den oracle w $args*).trans (Millipede.StateT.run_eq_app _ _))
      else if callerPure then
        `(fun env w => by match env with
          | $pat:term => exact ($den oracle w $args*).trans (Millipede.Id.run_pair _ _))
      else `(fun env w => by match env with | $pat:term => exact $den oracle w $args*)
    let step ← `(tactic| refine Millipede.FEnv.cons_congr $entry ?_)
    tac ← `(tactic| ($tac; $step))
  `(tactic| ($tac; rfl))

/-- Add the simp-normal form `f` of the definition, computed from `f.lexp` under the normal forms
of its callees, with `f.calleeVals` or `f.calleeSems`, the equations `f.lexp_run` or
`f.lexp_denoteM` and `f.lexp_denote`, and the facts about `f.exp` derived from them through
`f.close_eq`: `f.closure_sem`, `f.exp_denote` and, for a pure definition, `f.isPure` and
`f.exp_run`. -/
def addNormalForm (d : DefSite) (expVal : Expr) (bn : ByNameTerm) : TermElabM Unit := do
  let delta ← instantiateMVars bn.delta
  let term ← instantiateMVars bn.term
  let sigs ← bn.sigs.mapM instantiateMVars
  let bodies ← bn.bodies.mapM instantiateMVars
  let bn : ByNameTerm := { bn with delta, term, sigs, bodies }
  let opts ← getOptions
  let nameStx := d.nameStx
  let doc? := d.doc?
  let declName := d.declName
  let short := d.short
  let params := d.params
  let body := d.body
  let isPure := d.isPure
  let varTypes := d.varTypes
  let info0 := d.info0
  let expName := d.expName
  let doNf := d.doNf
  let expSTy := d.expSTy
  let gcn := d.gcn
  let paramDecls := d.paramDecls
  let dataConsts := body.dataTerms.filterMap fun e => e.getAppFn.constName?
  -- The split chain of a `match` on an enum folds into `E.mpMatch`, which stays folded and is
  -- then delta-expanded to a `match`.
  let env0 ← getEnv
  let isSplit (n : Name) : Bool := match n with
    | .str _ s => (s.startsWith "split" || s.startsWith "test") &&
        (lookupAdt env0 n.getPrefix).isSome
    | _ => false
  let isTest (n : Name) : Bool := match n with
    | .str _ s => s.startsWith "test" && (lookupAdt env0 n.getPrefix).isSome
    | _ => false
  let enums := (dataConsts.filter isSplit).map (·.getPrefix) |>.eraseDups
  let lemmas := commonLemmas ++ (if isPure then runLemmas else denoteMLemmas) ++
    enums.map (· ++ `mpMatch_eq) ++ ((dataConsts.filter isTest).eraseDups.map (· ++ `fold))
  let unfolds := commonUnfolds ++ body.externs ++ dataConsts.filter (!isSplit ·)
  let retCarrier := expSTy.carrier
  let stateM (α : Expr) := mkApp2 (mkConst ``StateM [0]) (mkConst ``World) α
  let resTy := if isPure then mkApp (mkConst ``Id [0]) retCarrier else stateM retCarrier
  let expT := info0.expTyExpr
  let expX := info0.expTyX.toTy
  let oracleDecls : List (Name × Expr) := if isPure then [] else [(`oracle, mkConst ``Oracle)]
  if doNf then withLocalDeclsDND (oracleDecls ++ paramDecls).toArray fun xs => do
    let oracleVar? := if isPure then none else some xs[0]!
    let pxs := if isPure then xs else xs.extract 1 xs.size
    let env := envExpr (pxs.toList.zip (params.toList.map (·.2.1)))
    let ats ← calleeAts d
    -- The callee environment, whose entry for a callee `g` is `g` at the arguments.
    let callees ← sigCallees d bn
    let fns := callees.map (·.const .anonymous)
    let envName := declName ++ (if isPure then `calleeVals else `calleeSems)
    let lexpC := gcn (declName ++ `lexp)
    let envVal ← match oracleVar? with
      | none => calleeEnvTerm d bn fns none
      | some _ => withLocalDeclD `oracle (mkConst ``Oracle) fun o => do
          mkLambdaFVars #[o] (← calleeEnvTerm d bn fns (some o))
    let envTy := if isPure then mkApp (mkConst ``PEnv) bn.delta else
      mkForall `oracle .default (mkConst ``Oracle) (mkApp (mkConst ``FEnv) bn.delta)
    addDef envName envTy envVal (compile := false)
    addDocStringCore envName s!"The meanings of the callees of `{short}.lexp`, from their normal \
      forms (generated by `mp def`)."
    let viewOf (t e F : Expr) : Expr := match oracleVar? with
      | none => mkAppN (mkConst ``Exp.run) #[bn.delta, F, varTypes, t, e, env]
      | some oracle => mkAppN (mkConst ``Exp.denoteM) #[bn.delta, oracle, F, varTypes, t, e, env]
    let lexpVal := ShareCommon.shareCommon' bn.term
    let uniq := fns.foldl (fun acc f => if acc.contains f then acc else acc.push f) #[]
    -- The callee environments over the locals that stand for the callees' normal forms.
    let envFor (gFs : Array Expr) : MetaM Expr := do
      let gs := fns.map fun f => gFs[(uniq.idxOf? f).getD 0]!
      calleeEnvTerm d bn gs oracleVar?
    -- `f` and `f.lexp_run` or `f.lexp_denoteM`.
    let (nf, prf) ← normalFormOfLexp lexpVal uniq
      (fun e gFs => do return viewOf expX e (← envFor gFs))
      (fun e gFs => do return viewOf expT e (← envFor gFs))
      lemmas unfolds fun nf => do if enums.isEmpty then pure nf else
        Core.betaReduce (← deltaExpand nf fun n => enums.any (· ++ `mpMatch == n))
    if mentionsCore nf then
      throwErrorAt nameStx "internal error: the denotation of `{short}` did not reach a \
        normal form:{indentExpr nf}"
    let nf := ats.foldl (fun nf (g, gAt) => callAt g gAt nf) nf
    addDef declName (← mkForallFVars xs resTy) (← mkLambdaFVars xs nf)
      (expose := mp.inlineDef.get opts)
    Term.addTermInfo' nameStx (gcn declName) (isBinder := true)
    addDocString' declName Syntax.missing doc?
    let fApp := mkAppN (gcn declName) xs
    let envC := match oracleVar? with
      | none => gcn envName
      | some oracle => mkApp (gcn envName) oracle
    let lEqName := declName ++ (if isPure then `lexp_run else `lexp_denoteM)
    addThm lEqName (← mkForallFVars xs (← mkEq (viewOf expT lexpC envC) fApp))
      (← mkLambdaFVars xs prf)
    addDocStringCore lEqName s!"The monadic view of `{short}.lexp`, under the normal forms of its \
      callees, is `{short}`."
    -- `f.lexp_denote`: the denotation of `f.lexp` under the callees' meanings is `f`.
    withLocalDeclD `oracle (mkConst ``Oracle) fun oracleL => withLocalDeclD `w (mkConst ``World) fun w => do
      let oracleD := oracleVar?.getD oracleL
      let (F, rhs, prf) ← match oracleVar? with
        | some oracle =>
          let rhs := mkAppN (mkConst ``StateT.run [0, 0])
            #[mkConst ``World, mkConst ``Id [0], retCarrier, fApp, w]
          pure (envC, rhs, mkAppN (mkConst ``Exp.denote_of_denoteM_eq)
            #[bn.delta, envC, oracle, varTypes, expT, lexpC, env, fApp, mkAppN (gcn lEqName) xs, w])
        | none => do
          let (_, hPure) ← decideProof (mkApp4 (mkConst ``Exp.isPure) bn.delta varTypes expT lexpC)
          let F := mkApp2 (mkConst ``PEnv.toF) bn.delta envC
          let runF := mkApp2 (mkConst ``Id.run [0]) retCarrier fApp
          let h₁ := mkAppN (mkConst ``Exp.denote_of_isPure)
            #[bn.delta, envC, oracleD, varTypes, expT, lexpC, hPure, env, w]
          let motive ← withLocalDeclD `v resTy fun v => do
            mkLambdaFVars #[v] (← mkAppM ``Prod.mk #[mkApp2 (mkConst ``Id.run [0]) retCarrier v, w])
          let h₂ ← mkCongrArg motive (mkAppN (gcn lEqName) xs)
          pure (F, ← mkAppM ``Prod.mk #[runF, w], ← mkEqTrans h₁ h₂)
      let den := mkAppN (mkConst ``Exp.denote) #[bn.delta, oracleD, F, varTypes, expT, lexpC, env, w]
      let binders := #[oracleD, w] ++ pxs
      let dName := declName ++ `lexp_denote
      addThm dName (← mkForallFVars binders (← mkEq den rhs)) (← mkLambdaFVars binders prf)
      addDocStringCore dName s!"The denotation of `{short}.lexp` under the normal forms of its \
        callees is `{short}`."
      -- `f.closure_sem`: the closed callee bodies mean the callees' entries, so that the facts
      -- about `f.lexp` carry to `f.exp`, which callers and `mp program` still read.
      let semTy ← withLocalDeclD `oracle (mkConst ``Oracle) fun o => do
        let FO := if isPure then F else mkApp (gcn envName) o
        mkForallFVars #[o] (← mkEq (mkAppN (mkConst ``Closure.sem)
          #[o, bn.delta, gcn (declName ++ `closure)]) FO)
      let semName := declName ++ `closure_sem
      match ← tryProveE semTy (← closureSemTac isPure callees) with
      | .ok p => addThm semName semTy p
      | .error m => throwErrorAt nameStx "internal error: `{short}.closure_sem`:\n{m}"
      addDocStringCore semName s!"The closed callee bodies of `{short}` mean what its callees' \
        normal forms mean (generated by `mp def`)."
      -- `f.exp_denote`, through `f.close_eq` and `f.closure_sem`.
      let denE := mkAppN (mkConst ``Exp.denote) #[fsigNil, oracleD, fenvNil, varTypes, expT, gcn expName, env, w]
      let names : List (TSyntax `term) :=
        (List.range pxs.size).map fun i => ⟨(mkIdent (Name.mkSimple s!"x{i}")).raw⟩
      let args := names.toArray
      let c (n : Name) : TermElabM Term := exprToSyntax (gcn (declName ++ n))
      let (closeEq, closSem, lexpDen) := (← c `close_eq, ← c `closure_sem, ← c `lexp_denote)
      let rwT ← `(tactic| rw [← Millipede.Exp.denote_of_close $closeEq, $closSem:term])
      let exT ← `(tactic| exact $lexpDen oracle w $args*)
      let eTac ← `(tactic| (intro oracle w $args*; $rwT; $exT))
      let eTy ← mkForallFVars binders (← mkEq denE rhs)
      let eName := declName ++ `exp_denote
      match ← tryProveE eTy eTac with
      | .ok p => addThm eName eTy p
      | .error m => throwErrorAt nameStx "internal error: `{short}.exp_denote`:\n{m}"
      addDocStringCore eName s!"The denotation of `{short}.exp` is `{short}`."
    if isPure then
      addPureFacts d expVal
      -- `f.exp_run`, read off `f.exp_denote` at one oracle and world, since a pure term's
      -- denotation is its evaluation.
      let lhs := mkAppN (mkConst ``Exp.run) #[fsigNil, mkConst ``PEnv.nil, varTypes, expT, gcn expName, env]
      let rTy ← mkForallFVars xs (← mkEq lhs (mkAppN (gcn declName) xs))
      let names : List (TSyntax `term) :=
        (List.range xs.size).map fun i => ⟨(mkIdent (Name.mkSimple s!"x{i}")).raw⟩
      let args := names.toArray
      let c (n : Name) : TermElabM Term := exprToSyntax (gcn (declName ++ n))
      let (isPureT, expDen) := (← c `isPure, ← c `exp_denote)
      let pf ← `(Millipede.Exp.run_of_denote (calleeVals := Millipede.PEnv.nil) _ $isPureT _
          ⟨fun _ _ => ⟨0, [], 0⟩⟩ ⟨[], false⟩ _ ($expDen ⟨fun _ _ => ⟨0, [], 0⟩⟩ ⟨[], false⟩ $args*))
      let rTac ← if args.isEmpty then `(tactic| exact $pf) else `(tactic| (intro $args*; exact $pf))
      match ← tryProveE rTy rTac with
      | .ok p => addThm (declName ++ `exp_run) rTy p
      | .error m => throwErrorAt nameStx "internal error: `{short}.exp_run`:\n{m}"
      addDocStringCore (declName ++ `exp_run) s!"The `Id` view of `{short}.exp` is `{short}`."

/-- The statement of `f.SafeGoal`, the obligations of the definition under its `requires`. -/
def safeGoalType (d : DefSite) : TermElabM Expr := do
  let params := d.params
  let varTypes := d.varTypes
  let expName := d.expName
  let expX := d.expX
  let gcn := d.gcn
  let paramDecls := d.paramDecls
  let hasReq := d.hasReq
  let goalTy ← withLocalDeclD `oracle (mkConst ``Oracle) fun oracle =>
    withLocalDeclD `w (mkConst ``World) fun w =>
    withLocalDeclsDND paramDecls.toArray fun xs => do
      let env := envExpr (xs.toList.zip (params.toList.map (·.2.1)))
      let safe := mkAppN (mkConst ``Exp.safeWf) #[fsigNil, oracle, fenvNil, varTypes, expX, gcn expName, env, w]
      -- The arguments are well formed, stated only when `simp` turns that into a bound by
      -- `Word.max`, so that the goal of a function without sizes keeps its binders.
      let wf := mkApp2 (mkConst ``Env.wf) varTypes env
      let wfTriv ← do
        let s ← saveState
        let mv ← mkFreshExprMVar (← mkForallFVars xs wf)
        let tac ← `(tactic| (intros; simp))
        let rem ← try
            Term.withoutErrToSorry <| Lean.Elab.Tactic.run mv.mvarId! (Lean.Elab.Tactic.evalTactic tac)
          catch _ => pure []
        let bounds ← rem.anyM fun g => do
          return ((← instantiateMVars (← g.getType)).find? (·.isConstOf ``Word.max)).isSome
        s.restore
        pure !bounds
      let withWf (k : Array Expr → TermElabM Expr) : TermElabM Expr :=
        if wfTriv then k #[] else withLocalDeclD `hwf wf fun hw => k #[hw]
      match hasReq with
      | false => withWf fun hw => mkForallFVars (#[oracle, w] ++ xs ++ hw) safe
      | true => do
        let p ← requiresOf d xs
        withLocalDeclD `h p fun h => withWf fun hw => mkForallFVars (#[oracle, w] ++ xs ++ #[h] ++ hw) safe
  return goalTy

/-- A proof of `f.SafeGoal` from the totality of the body, when the body has no partial operation. -/
def totalProof (d : DefSite) (expVal goalTy : Expr) : TermElabM (Option Expr) := do
  let declName := d.declName
  let short := d.short
  let params := d.params
  let gvs := d.gvs
  let varTypes := d.varTypes
  let expName := d.expName
  let expX := d.expX
  let gcn := d.gcn
  -- Without generic variables, the kernel evaluates the shallow fold on the body alone and each
  -- call site takes the callee's `total` theorem. A callee without one is not total.
  let totalEq? : Option Expr ← if gvs.isEmpty then do
      match ← sitesProof expVal `total with
      | none => pure none
      | some hS =>
        let b := mkApp4 (Lean.mkConst ``Exp.totalS) fsigNil varTypes expX (gcn expName)
        if (← kernelWhnf b).isConstOf ``Bool.true then do
          let (_, h) ← decideProof b
          let totalEq ← mkEq (mkApp4 (Lean.mkConst ``Exp.total) fsigNil varTypes expX (gcn expName))
            (Lean.mkConst ``Bool.true)
          addThm (declName ++ `total) totalEq (mkAppN (Lean.mkConst ``Exp.total_of_sites)
            #[fsigNil, varTypes, expX, gcn expName, mkApp (Lean.mkConst ``List.nil [0]) (Lean.mkConst ``Bool), h,
              hS])
          addDocStringCore (declName ++ `total) s!"`{short}` has no partial operation, callees \
            included (generated by `mp def`)."
          pure (some (Lean.mkConst (declName ++ `total)))
        else pure none
    else pure ((·.2) <$> (← decideTrue (mkApp4 (mkConst ``Exp.total) fsigNil varTypes expX (gcn expName))))
  let totalPrf? ← do
    match totalEq? with
    | none => pure none
    | some tp =>
      some <$> forallTelescope goalTy fun ys _ => do
        let oracle := ys[0]!; let w := ys[1]!
        let pxs := ys.extract 2 (2 + params.size)
        let env := envExpr (pxs.toList.zip (params.toList.map (·.2.1)))
        mkLambdaFVars ys (mkAppN (mkConst ``Exp.safeWf_of_safe) #[fsigNil, fenvNil, oracle, varTypes, expX,
          gcn expName, env, w, mkAppN (mkConst ``Exp.safe_of_total)
            #[fsigNil, fenvNil, oracle, varTypes, expX, gcn expName, tp, env, w]])
  return totalPrf?

/-- The outcome of the automatic attempt at the obligations of a definition. -/
structure SafeAttempt where
  /-- The proof of `f.SafeGoal`, or the goal the attempt left (empty when none was tried). -/
  prf : Except String Expr
  /-- Whether the proof came from a tactic, so that the kernel has not yet checked it. -/
  viaTactic : Bool
  /-- The goal that the tactic attempts, with the analyser's part removed. -/
  mpGoal : Expr

/-- Try to prove `f.SafeGoal` with the analyser and then the automation tactics, within their heartbeat budget. -/
def attemptSafe (d : DefSite) (expVal goalTy : Expr) (totalPrf? : Option Expr) : TermElabM SafeAttempt := do
  let opts ← getOptions
  let declName := d.declName
  let params := d.params
  let body := d.body
  let req? := d.req?
  let gvs := d.gvs
  let varTypes := d.varTypes
  let expName := d.expName
  let expX := d.expX
  let hasReq := d.hasReq
  let env0 ← getEnv
  let autoSafe := mp.autoSafe.get opts
  let autoSafe := mp.autoSafe.get opts
  tac64Ref.set none
  -- The verified analyser runs first, and `mp_safe` gets what it leaves. The analyser evaluates
  -- a closed term, so it does not run on a generic definition.
  let an ← if totalPrf?.isNone && autoSafe && gvs.isEmpty then
      Analyse.analyse declName goalTy varTypes expX expName params.size hasReq
    else pure .none
  let totalPrf? := totalPrf? <|> an.full?
  let (mpGoal, mpExp) := an.mpGoal goalTy expName
  let (prfE, viaTactic) ← match totalPrf? with
    | some p => pure (Except.ok p, false)
    | none => if !autoSafe then pure (.error "", false) else (·, true) <$> do
      -- The contract's predicates, as in `requires BrInv r`, are unfolded.
      let preds ← (← contractPreds goalTy).mapM fun n =>
        `(Lean.Parser.Tactic.grindParam| $(mkCIdent n):ident)
      let tac ← safeCall body.callees.toArray mpExp (extraGrind := preds)
      tac64Ref.set (some tac)
      -- The attempt has a budget of its own, so that a failing attempt gives up early.
      let budget := mp.autoSafe.maxHeartbeats.get opts * 1000
      let attempt (tac : Syntax) := (·.map an.convert) <$> (withCurrHeartbeats <|
        withTheReader Core.Context (fun c => { c with maxHeartbeats := budget }) <|
          tryProveE mpGoal tac)
      -- When a callee has a contract, the attempt cites it. If that fails, `mp_auto` runs with
      -- the libraries' `@[mp_auto]` facts, and then the first attempt is repeated with the
      -- callees' terms, since a contract may say less than the term. `mp_auto` comes first
      -- because it proves most of the functions that the first attempt leaves, while the callees'
      -- terms rarely help. It is elaborated by name because it is defined later, and the message
      -- shows the first attempt's goal.
      let viaTerms ← if body.callees.any (fun g => (env0.contains (g.declName ++ `post))) then
          pure (some (← safeCall body.callees.toArray mpExp (extraGrind := preds)
            (contracts := false)))
        else pure none
      match ← attempt tac with
      | .ok p => pure (.ok p)
      | .error left =>
        match ← attempt mpAutoSyntax with
        | .ok p => pure (.ok p)
        | .error _ =>
        match ← (match viaTerms with
            | some t => attempt t
            | none => pure (.error "")) with
        | .ok p => pure (.ok p)
        | .error _ =>
        -- Then `mp_auto_calls`, for a function with many calls or branches.
        match ← attempt mpAutoCallsSyntax with
        | .ok p => pure (.ok p)
        | .error _ =>
          -- Then loop invariants from the contract are tried at each loop's state: `requires`,
          -- `ensures` with `p'` the current value of a `&mut` parameter `p`, and both.
          let loops := ((loopNamesExt.getState (← getEnv)).find? declName).getD #[]
          let muts := params.filterMap fun (x, _, m, _) => if m == .mut then some x.toString else none
          let ens? ← ensuresStxRef.get
          let mut r := .error left
          let paramNames := params.map fun (x, _, _, _) => x.toString
          let cursors := (← cursorsRef.get).filter fun (_, _, r) => paramNames.contains r
          for alts in ← invCandidates loops muts req? ens? cursors do
            if let .ok p ← attempt (Syntax.node .none `Millipede.Meta.mpAutoTac
                #[Syntax.atom .none "mp_auto", mkNullNode, mkNullNode #[alts]]) then
              r := .ok p; break
          pure r
  return { prf := prfE, viaTactic, mpGoal }

/-- Tell the user that the obligations were not discharged, with the goal left and hints that fit it. -/
def reportUnproved (d : DefSite) (att : SafeAttempt) (prfE : Except String Expr) : TermElabM Unit := do
  let mpGoal := att.mpGoal
  let opts ← getOptions
  let stx := d.stx
  let nameStx := d.nameStx
  let declName := d.declName
  let short := d.short
  let autoSafe := mp.autoSafe.get opts
  if autoSafe then
    let left := match prfE with | .error m => if m.isEmpty then "" else s!"; left:\n{m}" | _ => ""
    -- Lean's advice to raise `maxHeartbeats` does not apply to the attempt's own budget, which
    -- `budgetHint` names.
    let left := (left.replace "\n\nNote: Use `set_option maxHeartbeats <num>` to set the limit." "").replace
      "\n\nHint: Additional diagnostic information may be available using the `set_option diagnostics true` command." ""
    let loops := ((loopNamesExt.getState (← getEnv)).find? declName).getD #[]
    let flags := ["returned", "returned value", "left the loop"]
    let pat (ns : Array String) : String :=
      "(" ++ ", ".intercalate ((ns.push "_").toList.map fun x => if flags.contains x then "_" else x) ++ ")"
    -- Only when the goal left is about a loop's state.
    let aboutLoop := loops.any fun ns => ns.any fun x => !flags.contains x && x != "_" &&
      ((left.splitOn s!"\n{x} :").length > 1 || (left.splitOn s!"\n{x}' :").length > 1)
    let invHint := if !aboutLoop then "" else
      s!"\n(if they depend on the state of a loop, give an invariant per loop, in source order: \
      `mp prove {short}.safe := by mp_auto invariants" ++
      String.join (loops.toList.map fun ns => s!" · fun _ _ {pat ns} => …") ++ "`)"
    -- When an obligation left is about `Word.max`, the first attempt is repeated with the
    -- assumption that sizes are 64-bit, and the message suggests that `requires`.
    let hint64 ← if (left.splitOn "Word.max").length ≤ 1 then pure "" else
      match ← tac64Ref.get with
      | none => pure ""
      | some tac => do
        let budget := mp.autoSafe.maxHeartbeats.get opts * 1000
        let g64 := mkForall `hW64 .default (← mkEq (mkConst ``Word.max)
          (toExpr (2 ^ 64 - 1 : Nat))) mpGoal
        match ← withCurrHeartbeats <| withTheReader Core.Context
            (fun c => { c with maxHeartbeats := budget }) <| tryProveE g64 tac with
        | .ok _ => pure s!"\nthe obligations hold when sizes are 64-bit: if `{short}` needs \
            that, add `Word.max = 2^64 - 1` to its `requires`"
        | .error _ => pure ""
    logInfoAt nameStx m!"the obligations of `{short}` were not discharged automatically; prove \
    them with `mp prove {short}.safe := …` (the goal is `{short}.SafeGoal`){left}\
    {keyStackHint left}{budgetHint short left}{pairHint stx[9] left}{invHint}{hint64}"

/-- Add `f.safe`, `f.Safe` and the simp form `f.Safe'` used by callers. -/
def addSafeDecls (declName short : Name) (info : FnInfo) (goalTy prf : Expr) (added := false) :
    TermElabM Unit := do
  let safeName := declName ++ `safe
  unless added do addThm safeName goalTy prf
  addDocStringCore safeName s!"The obligations of `{short}` hold (under its `requires`)."
  -- `f.Safe : f.fn.Safe` or `f.fnRef.Safe`, by matching the environment.
  let gvs ← genVarsRef.get
  let gcn (n : Name) : Expr := mkAppN (mkConst n) gvs
  let bundle := if info.isRef then declName ++ `fnRef else declName ++ `fn
  let noEnv := mkLambda `_ .default (mkConst ``Oracle) fenvNil
  let safeTy ← if info.isRef then do
      let (_, os) := info.psOs
      pure (mkAppN (mkConst ``FnRef.Safe) #[fsigNil, tyList info.psOs.1, tyList os, info.ret.toTy,
        gcn bundle, noEnv])
    else pure (mkAppN (mkConst ``Fn.Safe) #[fsigNil, tyList info.psOs.1, info.ret.toTy,
      gcn bundle, noEnv])
  let n := info.params.size
  let names : List (TSyntax `term) :=
    (List.range n).map fun i => ⟨(mkIdent (Name.mkSimple s!"x{i}")).raw⟩
  -- The pattern `.cons xₙ₋₁ (… (.cons x₀ .nil))`.
  let pat ← names.foldlM (fun acc x => `(Millipede.Env.cons $x $acc)) (← `(Millipede.Env.nil))
  let args : Array (TSyntax `term) := names.toArray
  let safeS ← exprToSyntax (gcn safeName)
  let tac ← `(tactic| (intro ω env w hw h; match env with | $pat:term => first
    | exact $safeS ω w $args* h hw | exact $safeS ω w $args* hw | exact $safeS ω w $args* h
    | exact $safeS ω w $args*))
  match ← tryProveE safeTy tac with
  | .ok p =>
    addThm (declName ++ `Safe) safeTy p
    addDocStringCore (declName ++ `Safe) s!"`{short}`'s bundle is safe under its `requires` \
      (cited by callers)."
    -- The form that callers' `mp_safe` uses as a simp lemma.
    addSafeSimp declName (gcn (declName ++ `exp))
      (if info.isRef then some (gcn (declName ++ `req)) else none)
      fun ω env w hw h => mkAppN (gcn (declName ++ `Safe)) #[ω, env, w, hw, h]
  | .error m => throwError "internal error: could not derive `{short}.Safe` from \
    `{short}.safe`:\n{m}"


/-- Elaborate `mp def`. -/
def elabMpDefCore (stx : Syntax) : TermElabM Unit := do
  withDeepRecursion do
  let doc? : Option (TSyntax ``Parser.Command.docComment) :=
    if stx[0].getNumArgs == 1 then some ⟨stx[0][0]⟩ else none
  let nameStx := stx[3]
  -- The source range of the command, which debug line tables and go-to-definition read.
  addDeclarationRangesFromSyntax ((← getCurrNamespace) ++ nameStx.getId) stx nameStx
  let ns ← getCurrNamespace
  let declName := ns ++ nameStx.getId
  let short := nameStx.getId
  if (← getEnv).contains declName then
    throwErrorAt nameStx "`{declName}` is already declared"
  flagRolesRef.set {}
  cursorsRef.set #[]
  viewRetRef.set none
  let (params, ret, body, req?) ← (elabHeaderBody stx).run' 0
  let view? := (← viewRetRef.get).map (·.1)
  viewRetRef.set none
  let ctx0 : Ctx := params.toList.reverse.map fun (x, t, _, _) => { name := x, ty := t }
  -- A generic definition takes the variables it uses.
  let allVars ← genVarsRef.get
  if !allVars.isEmpty then
    let (e0, _) ← emit ctx0 body
    let tys := params.map (·.2.1.toTy) |>.push ret.toTy
    genVarsRef.set (← includedGenVars (identsOf stx) (tys.push e0))
  let gvs ← genVarsRef.get
  withoutVars (allVars.filter (!gvs.contains ·)) do
  let gIdx := gvs.filterMap allVars.idxOf?
  let gcn (n : Name) : Expr := mkAppN (mkConst n) gvs
  let opts ← getOptions
  let doNf := mp.normalForm.get opts
  if doNf then
    if let some g := body.callees.find? (!·.hasNf) then
      throwErrorAt nameStx "`{g.declName}` has no normal form (declared under \
        `set_option mp.normalForm false`), so `{short}` cannot have one: set the option for \
        `{short}` too"
  let isPure := body.isPure
  let isRef := params.any (·.2.2.1 != .own) || req?.isSome
  let ctx : Ctx := params.toList.reverse.map fun (x, t, _, _) => { name := x, ty := t }
  let varTypes := tyList ctx.tys
  let info0 : FnInfo :=
    { declName, params := params.map (fun (x, t, m, _) => (x, t, m)), ret, isPure, isRef,
      hasSafe := false, hasNf := doNf, nGen := gvs.size, genArgs := gvs, genIdx := gIdx, view?,
      isInline := mp.inlineDef.get opts }
  let d : DefSite :=
    { stx, nameStx, doc?, declName, short, params, ret, body, req?, gvs, isPure, isRef, ctx, varTypes,
      info0, expName := declName ++ `exp, doNf }
  let expName := d.expName
  let gcn := d.gcn
  let expT := d.expT
  let (expVal, bn) ← addExpTerms d
  addSymsDecls d expVal
  let (bundleName, wfLhs) ← addBundle d (← requiresFun d)
  addWf d expVal bundleName wfLhs
  addBuilt d
  addNormalForm d expVal bn
  addWfOk declName (mkApp4 (mkConst ``Exp.WfOk) fsigNil varTypes expT (gcn expName)) expName body.callees
  -- The obligations, as `f.SafeGoal`, `f.safe` and `f.Safe`.
  let goalTy ← safeGoalType d
  let goalName := declName ++ `SafeGoal
  addDef goalName (mkSort .zero) goalTy (compile := false)
  addDocStringCore goalName s!"The obligations of `{short}` (doc/design/obligations.md), under its \
    `requires`."
  let totalPrf? ← totalProof d expVal goalTy
  let att ← attemptSafe d expVal goalTy totalPrf?
  let prfE := att.prf
  let viaTactic := att.viaTactic
  -- A proof found by `mp_safe` is checked by the kernel now, within its budget. What follows
  -- gets a fresh heartbeat count, since the attempts may have used most of the command's budget.
  let checked ← match prfE, viaTactic with
    | .ok prf, true => withCurrHeartbeats (addThmBudget (declName ++ `safe) goalTy prf
        (mp.autoSafe.kernelHeartbeats.get opts))
    | _, _ => pure false
  let prfE := if viaTactic && !checked && prfE matches .ok _ then
    .error "(the proof found is too expensive for the kernel, `mp.autoSafe.kernelHeartbeats`)"
    else prfE
  let prf? := match prfE with | .ok p => some p | .error _ => none
  let info := { info0 with hasSafe := prf?.isSome }
  match prf? with
  | some prf =>
    withCurrHeartbeats <| addSafeDecls declName short info goalTy prf (added := checked)
  | none =>
    reportUnproved d att prfE
  -- A generic function is registered with its variables abstracted, and instantiated at a use.
  let infoAt := info
  let info := info.abstractGen gvs
  modifyEnv (registry.addEntry · (.fn info))
  -- The bounds of one call, the safety of the term that calls by signature, and without
  -- `ensures` the default contract and the interface, which `addContractDecls` adds otherwise
  -- once the contract is proved.
  addCallBounds infoAt
  addLSafe infoAt
  if (← ensuresStxRef.get).isNone then withCurrHeartbeats do
    if doNf then addDefaultSpec infoAt
    addIface infoAt none

/-- The slice and cursor parameters of an `mp def` command, each with whether it is a cursor and
the syntax of its element type. -/
def sliceParamsOf (stx : Syntax) : Array (Name × Bool × Syntax) :=
  stx[4].getArgs.flatMap fun b =>
    let t := b[3]
    let inner := if t.getKind == ``mpRefMut || t.getKind == ``mpRefShr then t[1] else t
    let elem? : Option (Bool × Syntax) := match cursorTy? inner with
      | some st => some (true, st[1])
      | none =>
        if inner.getKind == ``mpSliceTy then some (false, inner[1])
        else if inner.getKind == ``Lean.Parser.Term.app && inner[0].isIdent &&
            inner[0].getId == `Slice && inner[1].getNumArgs == 2 then some (false, inner[1][0])
        else none
    match elem? with
    | some (c, e) => b[1].getArgs.map fun x => (x.getId, c, e)
    | none => #[]

/-- Whether an `mp def` command has a cursor parameter or a `view` result, which give it a
contract. -/
def hasCursorContract (stx : Syntax) : Bool :=
  let retIdx := if stx.getKind == ``mpDef then 7 else 9
  (sliceParamsOf stx).any (·.2.1) || (viewTy? stx[retIdx]).isSome

/-- `mp def … ensures` with the contract of its cursors and its view result, and with the lists
and lengths of its slices, cursors and view written out. A cursor parameter `c` requires
`c.lo ≤ c.hi ∧ c.hi ≤ c.root.len` and ensures `c.lo ≤ c.lo' ∧ c.lo' ≤ c.hi' ∧ c.hi' ≤ c.hi`, so it
only narrows. A result `view s` ensures that its bounds lie inside `s`. In `requires` and
`ensures`, `x.toList` of a byte slice is its bytes, and of a cursor, its parameter's final value
`x'` or a view `result` the bytes of the slice under it between its bounds, while `x.len` of a
cursor or a view is the difference of its bounds. A user `ensures` of `True` is dropped, which is
how `elabMpDef` passes on a function with a cursor and no `ensures`. -/
def cursorContract (stx : Syntax) : CommandElabM Syntax := do
  let ps := sliceParamsOf stx
  if ps.isEmpty then return stx
  let view? := viewTy? stx[9]
  let id (n : Name) : Ident := mkIdent n
  let prime (n : Name) : Ident := mkIdent (.mkSimple (n.toString ++ "'"))
  let bytes := mkCIdent `Millipede.Format.Slots.bytes
  let res := mkIdent `result
  let isByte (t : Syntax) : Bool := t.isIdent && (t.getId == `UInt8 || t.getId == `U8)
  let window (root lo hi : Term) : CommandElabM Syntax :=
    return (← `(($bytes $root ($hi).toNat).drop ($lo).toNat)).raw
  let rw1 (s : Syntax) (c f : Name) : CommandElabM (Option Syntax) := do
    let (.str .anonymous c, .str .anonymous f) := (c, f) | return none
    unless f == "toList" || f == "len" do return none
    let (base, primed) := if c.endsWith "'" then ((c.dropEnd 1).toString, true) else (c, false)
    let bN := Name.mkSimple base
    let needByte (el : Syntax) : CommandElabM Unit := do
      unless isByte el do
        throwErrorAt s "`{c}.toList` is the list of a byte slice's elements; `{base}` is a slice \
          of {el}"
    if base == "result" && !primed then
      if let some v := view? then
        let some (_, cur, el) := ps.find? (·.1 == v.getId) | return none
        let root := if cur then id (.str v.getId "root") else id v.getId
        let (lo, hi) := (← `(Prod.fst $res), ← `(Prod.snd $res))
        if f == "len" then return some (← `(($hi - $lo))).raw
        needByte el
        return some (← window root lo hi)
      return none
    match ps.find? (·.1 == bN) with
    | some (_, true, el) =>
      let (lo, hi) := if primed then (prime (.str bN "lo"), prime (.str bN "hi"))
        else (id (.str bN "lo"), id (.str bN "hi"))
      if f == "len" then return some (← `(($hi - $lo))).raw
      needByte el
      return some (← window (id (.str bN "root")) lo hi)
    | some (_, false, el) =>
      unless f == "toList" do return none
      needByte el
      let sl := if primed then prime bN else id bN
      return some (← `($bytes $sl ($(id (lenParamName bN))).toNat)).raw
    | none => return none
  let rw (t : Syntax) : CommandElabM Syntax := t.replaceM fun s => do
    unless s.isIdent do return none
    -- `x.toList.f…` is the field access `f…` on the list of `x`.
    let c :: f :: more := s.getId.components | return none
    let some r ← rw1 s c f | return none
    some <$> more.foldlM (init := r) fun e g =>
      return (← `(($(⟨e⟩)).$(mkIdentFrom s g):ident)).raw
  let conj (a : Array Term) : CommandElabM (Option Term) :=
    a.foldrM (init := none) fun c acc => match acc with
      | some r => some <$> `($c ∧ $r)
      | none => pure (some c)
  let mut reqs : Array Term := #[]
  let mut enss : Array Term := #[]
  for (c, cur, _) in ps do
    unless cur do continue
    let (lo, hi) := (id (.str c "lo"), id (.str c "hi"))
    let (lo', hi') := (prime (.str c "lo"), prime (.str c "hi"))
    reqs := reqs.push (← `($lo ≤ $hi ∧ $hi ≤ $(id (lenParamName (.str c "root")))))
    enss := enss.push (← `($lo ≤ $lo' ∧ $lo' ≤ $hi' ∧ $hi' ≤ $hi))
  if let some v := view? then
    let (lo, hi) := (← `(Prod.fst $res), ← `(Prod.snd $res))
    if ps.any fun (c, cur, _) => cur && c == v.getId then
      enss := enss.push (← `($(id (.str v.getId "lo")) ≤ $lo ∧ $lo ≤ $hi ∧
        $hi ≤ $(id (.str v.getId "hi"))))
    else enss := enss.push (← `($lo ≤ $hi ∧ $hi ≤ $(id (lenParamName v.getId))))
  let user? (o : Syntax) : CommandElabM (Option Term) := do
    if o.isIdent && o.getId == `True then return none
    return some ⟨← rw o⟩
  if let some r ← user? (if stx[5].getNumArgs == 2 then stx[5][1] else mkIdent `True) then
    reqs := reqs.push r
  if let some e ← user? stx[7] then enss := enss.push e
  let stx := match ← conj reqs with
    | some r => stx.setArg 5 (mkNullNode #[mkAtom "requires", r])
    | none => stx
  return stx.setArg 7 (← match ← conj enss with
    | some e => pure e.raw
    | none => `(True))

@[command_elab mpDef] def elabMpDef : CommandElab := fun stx => do
  -- A function with a cursor parameter or a `view` result has a contract.
  if hasCursorContract stx then
    let a := stx.getArgs
    return ← elabCommand (Syntax.node stx.getHeadInfo `Millipede.Meta.mpDefEns
      ((a.extract 0 6) ++ #[mkAtom "ensures", mkIdent `True] ++ (a.extract 6 10)))
  try withGenVars stx (elabMpDefCore stx)
  catch e =>
    failedDefs.modify (·.insert ((← getCurrNamespace) ++ stx[3].getId))
    throw e

/-- Elaborate `mp prove f.safe := proof`. The dispatcher of `mp prove` is `elabMpProveCmd` in
`Millipede.Meta.Prove`. -/
def elabMpProveSafe (stx : Syntax) : CommandElabM Unit := do
  let target := stx[3].getId
  let fId := mkIdentFrom stx[3] target.getPrefix
  let some (.fn info0) ← withGenVars stx ((resolveEntry fId).run' 0) (force := true)
    | throwErrorAt stx[3] "`{target.getPrefix}` is not an `mp def`"
  -- A generic function is proved under the same `variable`s.
  withGenVars stx (force := info0.nGen > 0) do
  withFnGenVars info0 do
  let some (.fn info) ← (resolveEntry fId).run' 0
    | throwErrorAt stx[3] "`{target.getPrefix}` is not an `mp def`"
  if info.hasSafe then throwErrorAt stx[3] "`{info.declName}.safe` is already proved"
  let some ci := (← getEnv).find? (info.declName ++ `SafeGoal) | throwError "no SafeGoal"
  let some goalTy := ci.value? | throwError "no SafeGoal"
  let gvs ← genVarsRef.get
  let info := if info.nGen > 0 then info.instantiate gvs else info
  let goalTy := goalTy.beta gvs
  let prf ← Term.elabTermEnsuringType stx[5] goalTy
  Term.synthesizeSyntheticMVarsNoPostponing
  let prf ← instantiateMVars prf
  if prf.hasMVar || prf.hasSorry then throwErrorAt stx[5] "the proof is incomplete"
  let info := { info with hasSafe := true }
  addSafeDecls info.declName info.declName info goalTy prf
  modifyEnv (registry.addEntry · (.fn (info.abstractGen gvs)))

/-- Whether a type is that of a byte slice parameter, `[U8]` or `[UInt8]`. -/
def isByteSliceTy (t : Syntax) : Bool :=
  match t with
  | `([U8]) | `([UInt8]) => true
  | _ => false

/-- The `Option CExt` term of a C extern's assumptions. -/
def cExtExpr (x : CExt) : Expr :=
  let optE (ty : Expr) : Option Expr → Expr
    | some e => mkApp2 (mkConst ``Option.some [0]) ty e
    | none => mkApp (mkConst ``Option.none [0]) ty
  mkApp2 (mkConst ``Option.some [0]) (mkConst ``CExt)
    (mkApp2 (mkConst ``CExt.mk) (optE (mkConst ``CostExp) (x.cost.map costExpExpr))
      (optE (mkConst ``Nat) (x.stack.map toExpr)))

/-- The `CostExp` of the declared cost of a C extern with parameters `ps`. A word parameter `x`
stands for its argument and `s.len` for the length of a buffer `s` the function reads. -/
partial def elabCostExp (ps : Array (Name × EPTy)) (stx : Syntax) : TermElabM CostExp := do
  match stx with
  | `(mpCostE| $n:num) => pure (.const n.getNat)
  | `(mpCostE| ($e)) => elabCostExp ps e
  | `(mpCostE| $a + $b) => pure (.add (← elabCostExp ps a) (← elabCostExp ps b))
  | `(mpCostE| $a * $b) => pure (.mul (← elabCostExp ps a) (← elabCostExp ps b))
  | `(mpCostE| $x:ident) =>
    let words := ps.filter (·.2 == .word)
    let bufs := ps.filter (·.2 == .bytes)
    let n := x.getId
    if let some i := words.findIdx? (·.1 == n) then return .word i (toString n)
    if n.getString! == "len" && !n.getPrefix.isAnonymous then
      let s := n.getPrefix
      if let some j := bufs.findIdx? (·.1 == s) then return .len j (toString s)
      if ps.any (·.1 == s) then
        throwErrorAt x "the cost may use the length of a buffer that the function reads \
          (`Bytes` or `&[U8]`), and `{s}` is not one"
    throwErrorAt x "the cost is written over the word parameters and the lengths `s.len` of the \
      buffers the function reads, and `{n}` is neither"
  | _ => throwErrorAt stx "unexpected cost expression"

/-- The system calls that the compiler translates, whose symbols a C function cannot take. -/
def sysCallSyms : List String := ["read", "write", "exit"]

/-- Elaborate `mp extern`. -/
def elabMpExternCore (stx : Syntax) : TermElabM Unit := do
  let doc? : Option (TSyntax ``Parser.Command.docComment) :=
    if stx[0].getNumArgs == 1 then some ⟨stx[0][0]⟩ else none
  let noreturn := stx[3].getNumArgs == 1
  let isC := stx[4].getNumArgs == 1
  let some sym := stx[5].isStrLit? | throwErrorAt stx[5] "expected the symbol as a string"
  let nameStx := stx[6]
  let declName := (← getCurrNamespace) ++ nameStx.getId
  let mut params : Array (Name × EPTy) := #[]
  let mut caps : Array (Name × String) := #[]
  for b in stx[7].getArgs do
    -- A leading parameter `(c : &C)` of a token type `C` makes the extern require a token.
    if params.isEmpty && b[3].getKind == ``mpRefShr && !isByteSliceTy b[3][1] then
      let some t ← (exprToSTy (← Term.elabType b[3][1]) : MetaM _)
        | throwErrorAt b[3] "unknown parameter type"
      if let some cls ← capClassOf? t then
        for x in b[1].getArgs do caps := caps.push (x.getId, cls)
        continue
    let k ← match b[3] with
      | `(UInt64) | `(U64) => pure EPTy.word
      | `(Bytes) => pure EPTy.bytes
      | `(OutByte) =>
        if isC then throwErrorAt b[3] "a C function takes no `OutByte` buffer: pass a \
          `&mut [U8]` slice"
        pure EPTy.outByte
      | t =>
        if t.getKind == ``mpRefShr && isByteSliceTy t[1] then pure EPTy.bytes
        else if t.getKind == ``mpRefMut && isByteSliceTy t[1] then pure EPTy.sliceOut
        else if t.getKind == ``mpRefMut && (match t[1] with
            | `(UInt64) | `(U64) => true
            | _ => false) then
          unless isC do throwErrorAt t "only a C function (`mp extern c`) returns a second word \
            through a `&mut UInt64` parameter"
          pure EPTy.wordOut
        else throwErrorAt t "extern parameters are `UInt64` words, `Bytes` or `&[U8]` input \
          buffers, an `OutByte` buffer, a `&mut [U8]` output buffer or, for a C function, a \
          `&mut UInt64` second result"
    for x in b[1].getArgs do params := params.push (x.getId, k)
  let costStx := stx[10]
  let stackStx := stx[11]
  let mut cExt : Option CExt := none
  if isC then
    if sysCallSyms.contains sym then
      throwErrorAt stx[5] "\"{sym}\" is a system call that the compiler translates, so a C \
        function cannot have this symbol"
    -- A word parameter is passed in one argument word and a buffer in two, its address and its
    -- length.
    -- The second result word comes back in a register, so its parameter takes no argument word.
    let words : Nat := params.foldl (fun (n : Nat) (_, k) =>
      n + if k == .word then 1 else if k == .wordOut then 0 else 2) 0
    if (params.filter (·.2 == .wordOut)).size > 1 then
      throwErrorAt nameStx "a C function returns at most two words, so it has at most one \
        `&mut UInt64` parameter"
    if params.any (·.2 == .wordOut) && params.any (·.2 == .sliceOut) then
      throwErrorAt nameStx "a C function with a `&mut UInt64` second result writes no `&mut [U8]` \
        buffer"
    if words > 6 then
      throwErrorAt nameStx "a C function takes at most 6 argument words, and `{nameStx.getId}` \
        takes {words}: a word parameter takes one and a buffer two, its address and its length"
    match stx[9] with
    | `(UInt64) | `(U64) => pure ()
    | `(($a × $b)) =>
      let isWord (t : Syntax) : Bool := match t with
        | `(UInt64) | `(U64) => true
        | _ => false
      unless isWord a && isWord b do
        throwErrorAt stx[9] "a C function returns one or two `UInt64` words"
      throwErrorAt stx[9] "a C function returning two words declares a `UInt64` result, the \
        first word, and a `&mut UInt64` parameter, which receives the second"
    | t => throwErrorAt t "a C function returns one or two `UInt64` words"
    let cost ← if costStx.getNumArgs == 0 then pure none
      else some <$> elabCostExp params costStx[1]
    let stack := if stackStx.getNumArgs == 0 then none else some stackStx[1].toNat
    cExt := some { cost, stack }
  else
    if costStx.getNumArgs != 0 || stackStx.getNumArgs != 0 then
      throwErrorAt stx "only a C function (`mp extern c`) declares a `cost` or a `stack`"
    match stx[9] with
    | `(UInt64) | `(U64) => pure ()
    | t => throwErrorAt t "phase-1 externs return one `UInt64` word"
  -- Every declaration of a symbol makes the same assumptions, so the cost and stack of a symbol
  -- are those of any of its externs.
  for (_, e) in (registry.getState (← getEnv)).toList do
    if let .ext i := e then
      if i.sym == sym && i.cExt != cExt then
        throwErrorAt stx[5] "the extern `{i.declName}` declares the symbol \"{sym}\" with \
          other assumptions (C function, cost or stack)"
  let cE := match cExt with
    | some x => cExtExpr x
    | none => mkApp (mkConst ``Option.none [0]) (mkConst ``CExt)
  let val := mkApp4 (mkConst ``ExtSig.mk) (toExpr sym) (extParamsExpr (params.toList.map (·.2)))
    (toExpr noreturn) cE
  addDef declName (mkConst ``ExtSig) val
  Term.addTermInfo' nameStx (mkConst declName) (isBinder := true)
  addDocString' declName Syntax.missing doc?
  for (_, cls) in caps do
    let some c := (capClasses (← getEnv)).find? (·.cls == cls)
      | throwErrorAt nameStx "the token class `{cls}` is not declared with `mp capability`"
    unless c.syms.contains sym do
      throwErrorAt nameStx "the extern symbol \"{sym}\" does not belong to the capability \
        `{c.declName}`, whose symbols are {c.syms}"
  modifyEnv (registry.addEntry · (.ext ⟨declName, sym, params, noreturn, caps, cExt⟩))

@[command_elab mpExtern] def elabMpExtern : CommandElab := fun stx => do
  liftTermElabM (elabMpExternCore stx)


end Millipede.Meta
