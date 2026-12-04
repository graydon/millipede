module

public import Millipede.Meta.Elab.Emit
public meta import Millipede.Meta.Elab.Emit
-- The equation lemmas of a definition whose body is private are generated as Lean does, without
-- the realization that would export them.
meta import all Lean.Elab.PreDefinition.Eqns

@[expose] public meta section

/-! # Elaborator of `mp def`: the declarations an `mp def` adds. -/

namespace Millipede.Meta

open Lean Elab Command Term Meta

/-! ## Declarations -/

open Lean.Elab.Eqns in
/-- Adds the equation lemmas `n.eq_1`, … and `n.eq_def` of the definition `n`, whose body is
private, as private theorems, the same lemmas that Lean generates when a proof first unfolds `n`.
Lean generates them on demand as realized constants and puts realized constants in the module's
public part, where their statements would show the body, so that an edit of the body would rebuild
the importers. Added here, they are found by every later unfolding and stay private. -/
@[no_expose] def addPrivateEqns (n : Name) : MetaM Unit := do
  let info ← getConstInfoDefn n
  let lvls := info.levelParams
  -- The equation that states the whole body, which is `n.eq_def` and, for a Core term, `n.eq_1`.
  let whole (name : Name) : MetaM Unit := do
    let type ← lambdaTelescope (cleanupAnnotations := true) info.value fun xs body => do
      mkForallFVars xs (← mkEq (mkAppN (mkConst n (lvls.map mkLevelParam)) xs) body)
    let value ← lambdaTelescope (cleanupAnnotations := true) info.value fun xs _ => do
      mkLambdaFVars xs (← mkEqRefl (mkAppN (mkConst n (lvls.map mkLevelParam)) xs))
    addDecl (← mkThmOrUnsafeDef { name, type, value, levelParams := lvls })
    inferDefEqAttr name
  -- A Core term has no `match` of Lean's to split, so its one equation is the whole body.
  if n.componentsRev.head? == some `exp then
    whole (mkEqLikeNameFor (← getEnv) n eqn1ThmSuffix)
  else withOptions (tactic.hygienic.set · false) do
    let target ← unfoldThmType n
    let eqnTypes ← withNewMCtxDepth <|
      forallTelescope (cleanupAnnotations := true) target fun _ target => do
        let goal ← mkFreshExprSyntheticOpaqueMVar target
        withReducible do mkEqnTypes #[] goal.mvarId!
    for h : i in *...eqnTypes.size do
      let name := mkEqLikeNameFor (← getEnv) n s!"{eqnThmSuffixBasePrefix}{i+1}"
      let value ← mkEqnProof n eqnTypes[i]
      let (type, value) ← removeUnusedEqnHypotheses eqnTypes[i] value
      addDecl (← mkThmOrUnsafeDef { name, type, value, levelParams := lvls })
      inferDefEqAttr name
  -- `unfold n` uses `n.eq_def`.
  whole (mkEqLikeNameFor (← getEnv) n unfoldThmSuffix)

/-- Add a definition checked by the kernel, enable realizations for it, and compile it. With
`expose` its body is part of the module's interface, which importers may unfold; without it an
importer sees only its type, and a change of its body does not rebuild them, and `eqns` adds its
equation lemmas as private theorems, so that no proof that unfolds it exports them. -/
def addDef (n : Name) (type value : Expr) (compile := true) (expose := true) (eqns := true) :
    TermElabM Unit := do
  -- A generic definition is abstracted over its variables.
  let gvs ← genVarsRef.get
  let type ← publicBinders
    (← inlinePrivate (← instantiateMVars (← mkForallFVars gvs type (usedOnly := false))))
  let value ← instantiateMVars (← mkLambdaFVars gvs value (usedOnly := false))
  let value ← if expose then publicBinders (← inlinePrivate value) else pure value
  -- The height is the one Lean's own `def` gives: one more than the constants in the value. The
  -- kernel unfolds the higher of two definitions first, so `f x` against its own unfolded body
  -- unfolds `f`, not the loops inside the body.
  let decl := Declaration.defnDecl
    { name := n, levelParams := [], type := type, value := value,
      hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe }
  addDecl decl (forceExpose := expose)
  unless expose || !eqns || mp.selftest.publicEqns.get (← getOptions) do
    try addPrivateEqns n catch _ => pure ()
  enableRealizationsForConst n
  if compile then
    try compileDecl decl (logErrors := false)
    catch _ => pure ()

/-- Add a theorem checked by the kernel, with `addThmChecked`, so that a theorem the kernel
rejects is an error of the command that generates it, which then stops before it registers the
function. -/
def addThm (n : Name) (type value : Expr) : TermElabM Unit := do
  let gvs ← genVarsRef.get
  let type ← instantiateMVars (← mkForallFVars gvs type (usedOnly := false))
  let value ← instantiateMVars (← mkLambdaFVars gvs value (usedOnly := false))
  let value := if n.componentsRev.head? == some (.mkSimple (mp.selftest.badProof.get
      (← getOptions))) then mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
    else value
  addThmChecked n type value

/-- `e` with each projection of an implementation that reduces reducibly to a structure value
replaced by the field, so that `(Impl.impl 64).A` becomes the implementation's type. A projection
of a class instance, such as `Monad.toBind`, is kept. -/
def reduceAtInstance (e : Expr) : MetaM Expr := do
  let e ← Meta.transform e (post := fun e => do
    let .const c _ := e.getAppFn | return .done e
    let some pi ← getProjectionFnInfo? c | return .done e
    if pi.fromClass then return .done e
    let args := e.getAppArgs
    let some s := args[pi.numParams]? | return .done e
    let s ← whnfR s
    unless s.isAppOfArity pi.ctorName (pi.numParams + (getStructureFields (← getEnv)
        (pi.ctorName.getPrefix)).size) do return .done e
    return .visit (mkAppN (s.getArg! (pi.numParams + pi.i)) (args.extract (pi.numParams + 1))).headBeta)
  Core.betaReduce e

/-- Whether a call of the generic `g` is at an implementation of an interface, which is a
generic argument that is a structure value and not a variable. -/
def atImplementation (g : FnInfo) : MetaM Bool := do
  let env ← getEnv
  if g.nGen == 0 || env.isProjectionFn g.declName then return false
  g.genArgs.anyM fun a => do
    if a.isFVar then return false
    let some C := (← whnfR (← inferType a)).getAppFn.constName? | return false
    return isStructure env C && !Lean.isClass env C

/-- `e` with every call `g gs xs` of the generic `g` at its arguments `gs` replaced by `fn xs`. -/
def callAt (g : FnInfo) (fn e : Expr) : Expr :=
  e.replace fun e =>
    if e.getAppNumArgs ≥ g.genArgs.size && e.getAppFn.isConstOf g.declName &&
        e.getAppArgs.extract 0 g.genArgs.size == g.genArgs then
      some (mkAppN fn (e.getAppArgs.extract g.genArgs.size))
    else none

/-- A callee `g` at an implementation, as the function `f.g_at` whose types are the
implementation's own, with the contract `f.g_at.spec` of `g` there, tagged `@[spec]`.

The caller's normal form calls `f.g_at`. `vcgen` applies a contract to a call only when the
result type it infers for the call is the type the caller binds, without reducing a projection.
In the caller the result of `g` has the implementation's type, such as a struct, while the type
of `g` at the implementation is the interface's field of it, so `g.spec` does not apply and the
contract of `f.g_at` does. A second callee at an implementation of the same name `g` gets
`f.g_at_2`, and so on. -/
def specialiseCallee (f : Name) (g : FnInfo) (gApp : Expr) (k : Nat) : TermElabM Expr := do
  let short := g.declName.componentsRev.head!.toString
  let gAt := f ++ Name.mkSimple (if k == 1 then s!"{short}_at" else s!"{short}_at_{k}")
  addDef gAt (← reduceAtInstance (← inferType gApp)) gApp
  addDocStringCore gAt s!"`{g.declName}` at the implementation that `{f.componentsRev.head!}` \
    calls it with."
  let fn ← gc gAt
  -- The contract, with the program `g gs xs` replaced by `f.g_at xs`.
  if let some sc := (← getEnv).find? (g.declName ++ `spec) then
    if sc.levelParams.isEmpty then
      let ty := callAt g fn (← instantiateForall sc.type g.genArgs)
      addThm (gAt ++ `spec) (← reduceAtInstance ty) (mkAppN (mkConst (g.declName ++ `spec)) g.genArgs)
      addDocStringCore (gAt ++ `spec) s!"The contract of `{g.declName}` at the implementation."
      Lean.Elab.Tactic.VCGen.SpecAttr.specAttr.addSpecTheoremFromConst (gAt ++ `spec)
        (eval_prio default) .global
  return fn

/-- Add a theorem found by an automatic attempt, checked by the kernel now within `budget`
thousands of heartbeats. It returns `false` and adds nothing if the kernel gives up. A proof that
is cheap to find can be very expensive to check, for example when the kernel unfolds a long loop
over a large array, so an automatic attempt must not hand it unbounded to the asynchronous
check. -/
def addThmBudget (n : Name) (type value : Expr) (budget : Nat) : TermElabM Bool := do
  let s ← saveState
  try
    withOptions (fun o => maxHeartbeats.set (Elab.async.set o false) budget) do
      addThm n type value
    return true
  catch _ =>
    s.restore
    return false

/-- The environment `Env.cons xₙ (… (Env.cons x₁ Env.nil))` for the parameters `x₁ … xₙ`, in which
the last parameter is index 0. -/
def envExpr (params : List (Expr × STy)) : Expr :=
  let rec go : List (Expr × STy) → Expr × List STy
    | [] => (mkConst ``Env.nil, [])
    | (x, t) :: rest =>
      let (e, ts) := go rest
      (mkApp4 (mkConst ``Env.cons) t.toTy (tyList ts) x e, t :: ts)
  (go params.reverse).1

/-- The statement `b = true` and its proof by kernel evaluation with `decide`, not yet checked. -/
def decideProof (b : Expr) : MetaM (Expr × Expr) := do
  let prop ← mkEq b (mkConst ``Bool.true)
  return (prop, mkApp3 (mkConst ``of_decide_eq_true) prop
    (mkApp2 (mkConst ``instDecidableEqBool) b (mkConst ``Bool.true))
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)))

/-- The borrow checker of a generic definition. `Exp.wf` reads a type only through its
linearity, so every `Data T` variable whose `T` is copyable, with `[Data.Copy T]`, is replaced by
`Data.copyInst T`, the same instance with `linear := false`, which reduces. The kernel decides the
result, `prf` being the `decide` proof at the replaced proposition, and `Data.copyInst_eq` carries
it back. The result is `none` when a type variable's linearity is unknown because it has no
`Data.Copy`, and then `wf` is decided per instance when `compile` checks it. -/
def genericWf (prop prf : Expr) (gvs : Array Expr) : MetaM (Option Expr) := do
  -- The `Data` instance variables of copyable types, each with its `Data.Copy` variable.
  let mut insts : Array (Expr × Expr × Expr) := #[]
  -- An implementation parameter such as `A : Alloc V` makes its callees' bodies opaque, so there is
  -- no generic `wf`.
  for v in gvs do
    let ty ← whnfR (← instantiateMVars (← inferType v))
    unless ty.isSort || ty.isConstOf ``Nat || ty.isAppOfArity ``Data 1 ||
        ty.isAppOfArity ``Data.Copy 2 || ty.isAppOfArity ``Inhabited 1 || (← isProp ty) do
      return none
  for v in gvs do
    let ty ← whnfR (← inferType v)
    if ty.isAppOfArity ``Data 1 then
      let α := ty.appArg!
      let deps ← gvs.filterM fun u => do
        return u != v && (← instantiateMVars (← inferType u)).containsFVar v.fvarId!
      let [c] := deps.toList | return none
      unless (← instantiateMVars (← inferType c)).isAppOfArity ``Data.Copy 2 do return none
      insts := insts.push (v, α, c)
  let cpy (α : Expr) := mkApp2 (mkConst ``Data.copyInst) α
  let at_ (k : Nat) (e : Expr) : Expr :=
    -- The instances from `k` on, replaced by their copies, with the copy's `Data.Copy` by `rfl`.
    let rest := insts.extract k insts.size
    e.replaceFVars (rest.flatMap fun (v, _α, c) => #[v, c])
      (rest.flatMap fun (v, α, _) => #[cpy α v, mkApp3 (mkConst ``Data.Copy.mk) α (cpy α v)
        (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false))])
  -- The `decide` proof at the fully replaced proposition.
  let mut p := at_ 0 prf
  -- Carry the proof back one instance at a time, through
  -- `(fun d => ∀ c : Data.Copy α d, P d c)` from the copy to `v`.
  for k in [0:insts.size] do
    let (v, α, c) := insts[k]!
    let next := at_ (k + 1) prop
    let motive ← withLocalDeclD `d (mkApp (mkConst ``Data) α) fun d =>
      withLocalDeclD `c (mkApp2 (mkConst ``Data.Copy) α d) fun c' => do
        mkLambdaFVars #[d] (← mkForallFVars #[c'] ((next.replaceFVar c c').replaceFVar v d))
    let atCopy ← withLocalDeclD `c (mkApp2 (mkConst ``Data.Copy) α (cpy α v)) fun c' => do
      mkLambdaFVars #[c'] p
    let h := mkApp3 (mkConst ``Data.copyInst_eq) α v c
    p := mkApp (← mkEqNDRec motive atCopy h) c
  return some p

/-- The callee bodies at the call sites of an emitted Core term, in the order of `Exp.sites`, or
`none` for a term of a form the walk does not know. -/
partial def siteBodies (e : Expr) (acc : Array Expr := #[]) : Option (Array Expr) := do
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``Exp.atom | some ``Exp.prim | some ``Exp.ok | some ``Exp.err | some ``Exp.ext
  | some ``Exp.mk | some ``Exp.read | some ``Exp.guard => pure acc
  | some ``Exp.let_ | some ``Exp.ite => siteBodies args[5]! (← siteBodies args[4]! acc)
  | some ``Exp.callB => pure (acc.push args[5]!)
  | some ``Exp.match_ => siteBodies args[7]! (← siteBodies args[6]! acc)
  | some ``Exp.extMut => siteBodies args[5]! acc
  | some ``Exp.assign => siteBodies args[6]! acc
  | some ``Exp.case => siteBodies args[9]! (← siteBodies args[8]! acc)
  | some ``Exp.put | some ``Exp.take => siteBodies args[8]! acc
  | some ``Exp.borrowShr | some ``Exp.borrowMut | some ``Exp.borrowMut2 =>
    siteBodies args[7]! (← siteBodies args[6]! acc)
  | some ``Exp.callRefB => siteBodies args[10]! (acc.push args[8]!)
  | some ``Exp.loop => siteBodies args[10]! (← siteBodies args[9]! (← siteBodies args[8]! acc))
  | _ => none

/-- The proof of the conjunction of `ps`, ending in `True`, which is how `Sites.All` unfolds. -/
def andProof (ps : Array Expr) : MetaM Expr := do
  let mut p := Lean.mkConst ``True.intro
  let mut t := Lean.mkConst ``True
  for q in ps.reverse do
    let tq ← inferType q
    p := mkApp4 (mkConst ``And.intro) tq t q p
    t := mkApp2 (mkConst ``And) tq t
  return p

/-- Whether `c` is the term `g.exp` of a function `g` that has a closure. -/
def isFnExp (env : Environment) (c : Name) : Bool :=
  c.isStr && c.getString! == "exp" && env.contains (c.getPrefix ++ `closure)

/-- The weak head normal form of a Core term that stops at a function's term `g.exp a…`, which it
does not unfold, so that a field of an instance of a generic interface becomes the term of the
implementation's function. -/
def whnfToFn (e : Expr) : MetaM Expr := do
  let env ← getEnv
  withCanUnfoldPred (fun cfg info =>
      if isFnExp env info.name then pure false else canUnfoldDefault cfg info) (whnf e)

/-- The function whose term `g.exp a…` the Core term `e` is, after `whnfToFn`, as the name `g` and
the arguments `a…`. -/
def fnTermOf (e : Expr) : MetaM (Option (Name × Array Expr)) := do
  let v ← whnfToFn e
  let .const c _ := v.getAppFn | return none
  return if isFnExp (← getEnv) c then some (c.getPrefix, v.getAppArgs) else none

/-- A call site as `mp program` reads it: the string its name stands for, the name's term, the
callee's signature and the callee's term. -/
structure LibSite where
  str : String
  name : Expr
  sig : Expr
  body : Expr
  deriving Inhabited

/-- A function that a program reaches, as an entry of the program's library: its call site, the
function `g` and the arguments `a…` of its term `g.exp a…`, the callee list of `g.lexp a…` and the
strings of its callees' names, in the order of the list. -/
structure LibFn where
  site : LibSite
  fn : Name
  args : Array Expr
  delta : Expr
  callees : Array String
  deriving Inhabited

/-- The state of the walk over closures: the entries in the order they are placed, callees first,
and the position of each name. -/
structure LibWalk where
  fns : Array LibFn := #[]
  pos : Std.HashMap String Nat := {}

/-- The members of the closure of the function `g` at the arguments `args`, each as a call site,
with the closure's callee list. The closure's value is in `g`'s interface. -/
def closureSites (g : Name) (args : Array Expr) : MetaM (Option (Expr × Array LibSite)) := do
  let some v := ((← getEnv).find? (g ++ `closure)).bind (·.value?) | return none
  let K0 := v.beta args
  let delta := if K0.isAppOfArity ``Closure.cons 5 then K0.getArg! 1 |> fun tl =>
      mkApp3 (mkConst ``List.cons [1]) (mkConst ``FSig) (K0.getArg! 0) tl
    else mkApp (mkConst ``List.nil [1]) (mkConst ``FSig)
  let mut K := K0
  let mut acc := #[]
  while K.isAppOfArity ``Closure.cons 5 do
    let some str ← siteNameStr? (K.getArg! 2) | return none
    acc := acc.push { str, name := K.getArg! 2, sig := K.getArg! 0, body := K.getArg! 3 }
    K := K.getArg! 4
  unless K.isConstOf ``Closure.nil do return none
  return some (delta, acc)

/-- Places the function of a call site in the library after its callees, unless it is there
already. It fails when a term has a form the walk does not know, and when two sites of one name
carry different functions. -/
partial def libVisit (site : LibSite) : StateT LibWalk (OptionT MetaM) Unit := do
  if let some i := (← get).pos[site.str]? then
    let b := (← get).fns[i]!.site.body
    -- Two sites of one instance may differ in their proof arguments, which are equal. The seeded
    -- bug `lib-clash` accepts a second site of a name without comparing the callees.
    unless b == site.body || (← doMutant "lib-clash") || (← withReducible <| isDefEq b site.body) do
      failure
    return
  let some (g, args) ← fnTermOf site.body | failure
  let some (delta, members) ← closureSites g args | failure
  for m in members do libVisit m
  modify fun w => { fns := w.fns.push { site, fn := g, args, delta, callees := members.map (·.str) },
                    pos := w.pos.insert site.str w.fns.size }

/-- The call site of a wrapper `callRefB name req (g.exp a…) args k`, such as a program's `step`. -/
def wrapperSite (e : Expr) : MetaM (Option LibSite) := do
  unless e.isAppOfArity ``Exp.callRefB 11 do return none
  let a := e.getAppArgs
  let some str ← siteNameStr? a[6]! | return none
  let r := mkApp2 (mkConst ``Ty.pair) a[4]! (mkApp (mkConst ``Ty.tup) a[3]!)
  return some { str, name := a[6]!, sig := mkApp3 (mkConst ``FSig.mk) a[2]! r a[7]!, body := a[8]! }

register_option mp.lib : Bool := {
  defValue := true
  descr := "`mp program` builds the library of the program's named functions (`p.lib`, \
    `p.libProg`, `p.compLib`), with which the frontend lowers each of them once"
}

/-- The signatures of the functions of a program's library, which the library's entries are named
by. It is data the elaborator computes with. -/
structure LibSigs where
  /-- The functions the walk found, in the order they are declared. -/
  w : LibWalk
  /-- `pre[i]` is the list of the signatures of the entries before `i`, the newest first. -/
  pre : Array Expr

/-- The member of entry `j` in the signatures of the entries before `i`. -/
def LibSigs.memAt (sg : LibSigs) (j i : Nat) : Expr := Id.run do
  let s := sg.w.fns[j]!.site.sig
  let mut m := mkApp2 (mkConst ``FMem.here) s sg.pre[j]!
  for k in [j+1:i] do
    m := mkApp4 (mkConst ``FMem.there) s sg.w.fns[k]!.site.sig sg.pre[k]! m
  return m

/-- The renaming of a callee list into the entries before `i`, or `none` when the list's shape is
not the one the callees have. -/
def LibSigs.renAt (sg : LibSigs) (delta : Expr) (callees : Array String) (i : Nat) : Option Expr := do
  let mut tails : Array Expr := #[delta]
  for _ in callees do
    let tl := tails.back!
    guard (tl.isAppOfArity ``List.cons 3)
    tails := tails.push tl.appArg!
  let mut ρ := mkApp (mkConst ``FRen.nil) sg.pre[i]!
  for k' in [0:callees.size] do
    let k := callees.size - 1 - k'
    let j ← sg.w.pos[callees[k]!]?
    ρ := mkAppN (mkConst ``FRen.cons) #[tails[k]!.appFn!.appArg!, tails[k+1]!, sg.pre[i]!,
      sg.memAt j i, ρ]
  return ρ

/-- The roots of a program's library walk: the call site of `step` and the call site or function
term that `init` is. It is data the elaborator computes with. -/
structure LibRoots where
  /-- The call site of `step`. -/
  stepSite : LibSite
  /-- The call site of `init`, when it is a wrapper. -/
  initSite? : Option LibSite
  /-- The function term `init` is, when it is not a wrapper, with its arguments. -/
  initFn? : Option (Name × Array Expr)
  /-- The library members of that function's closure. -/
  initMembers? : Option (Expr × Array LibSite)

/-- The library as a term, its closure and the proof that the one is the other. It is data the
elaborator computes with, with the proof terms as fields. -/
structure LibChain where
  /-- The signatures of the entries. -/
  sigs : LibSigs
  /-- The empty list of signatures. -/
  nilSig : Expr
  /-- The list of the signatures of all entries. -/
  fnSigs : Expr
  /-- The library. -/
  L : Expr
  /-- The closure of the library. -/
  K : Expr
  /-- The proof that the closure of the library is `K`. -/
  h : Expr
  /-- The proof that every entry calls only by name. -/
  named : Expr

/-- `init` and `step` rewritten to call by name, with the proofs about them. It is data the
elaborator computes with, with the proof terms as fields. -/
structure LibEntries where
  /-- `step`, calling by name. -/
  stepL : Expr
  /-- `init`, calling by name. -/
  initL : Expr
  /-- The proof that `init` closes to the original. -/
  hi : Expr
  /-- The proof that `init` calls only by name. -/
  initNamed : Expr

/-- Walks the call sites of `init` and `step` and returns their roots with the functions found, or
`none` when the walk finds nothing to build or two instances share a name. -/
def libRoots (initE stepE : Expr) : TermElabM (Option (LibRoots × LibWalk)) := do
  let some stepSite ← wrapperSite stepE | return none
  let initSite? ← wrapperSite initE
  -- An `init` that is not a wrapper is a function's term, whose callees are in the library.
  let initFn? ← if initSite?.isSome then pure none else fnTermOf initE
  let initMembers? ← match initFn? with
    | some (g, args) => closureSites g args
    | none => pure none
  if initSite?.isNone && initMembers?.isNone then return none
  let walk : StateT LibWalk (OptionT MetaM) Unit := do
    if let some s := initSite? then libVisit s
    if let some (_, ms) := initMembers? then for m in ms do libVisit m
    libVisit stepSite
  let some ((), w) ← (walk.run {}).run
    | logInfo m!"the program has no library: its call sites name two instances of a generic \
        definition alike, or have a form the walk does not know, so the frontend lowers every \
        call at its site"
      return none
  return some ({ stepSite, initSite?, initFn?, initMembers? }, w)

/-- Builds the library of the functions the walk found, declares `declName.lib` and its closure
theorem, and returns the library with its closure. -/
def addLibChain (declName : Name) (w : LibWalk) : TermElabM (Option LibChain) := do
  let fns := w.fns
  let n := fns.size
  let fsig := Lean.mkConst ``FSig
  let nilSig := mkApp (mkConst ``List.nil [1]) fsig
  -- `pre[i]` is the list of the signatures of the entries before `i`, the newest first.
  let mut pre : Array Expr := #[nilSig]
  for f in fns do
    pre := pre.push (mkApp3 (mkConst ``List.cons [1]) fsig f.site.sig pre.back!)
  let fnSigs := pre[n]!
  let sigs : LibSigs := { w, pre }
  let renAt := sigs.renAt
  let fnC (f : LibFn) (s : Name) : Expr := mkAppN (mkConst (f.fn ++ s)) f.args
  -- The library, its closure and the proof that the one is the other, entry by entry.
  let mut L := mkApp (mkConst ``FLib.nil) nilSig
  let mut K := Lean.mkConst ``Closure.nil
  let mut h := mkApp2 (mkConst ``Eq.refl [2]) (mkApp (mkConst ``Closure) nilSig) K
  let mut named := Lean.mkConst ``True.intro
  for _h : i in [0:n] do
    let f := fns[i]!
    let some ρ := renAt f.delta f.callees i | return none
    let L' := mkAppN (mkConst ``FLib.cons) #[nilSig, pre[i]!, f.delta, L, f.site.name, f.site.sig, ρ,
      fnC f `lexp]
    h := mkAppN (mkConst ``FLib.closure_cons_of) #[pre[i]!, f.delta, L, K, h, f.site.name,
      f.site.sig, ρ, fnC f `closure, mkApp2 (mkConst ``Eq.refl [2])
        (mkApp (mkConst ``Closure) f.delta) (fnC f `closure), fnC f `lexp, fnC f `exp, fnC f `close_eq]
    named := mkApp4 (mkConst ``And.intro) (mkApp3 (mkConst ``FLib.Named) nilSig pre[i]! L)
      (← inferType (fnC f `lexp_named)) named (fnC f `lexp_named)
    K := mkAppN (mkConst ``Closure.cons) #[f.site.sig, pre[i]!, f.site.name, fnC f `exp, K]
    L := L'
  let libName := declName ++ `lib
  addDef libName (mkApp2 (mkConst ``FLib) nilSig fnSigs) L
  addDocStringCore libName "The library of the program's named functions, each called by name \
    and placed after its callees (generated by `mp program`)."
  let lib := Lean.mkConst libName
  let closureName := declName ++ `lib_closure
  addThm closureName (← mkEq (mkApp2 (mkConst ``FLib.closure) fnSigs lib) K) h
  addDocStringCore closureName "The closure of the library holds each function's term (generated by \
    `mp program`)."
  return some { sigs, nilSig, fnSigs, L, K, h, named }

/-- Rewrites `init` and `step` to call by name, with the proofs about the rewritten terms. -/
def libEntries (c : LibChain) (initE stepE : Expr) (roots : LibRoots) :
    TermElabM (Option LibEntries) := do
  let w := c.sigs.w
  let n := c.sigs.w.fns.size
  let fnSigs := c.fnSigs
  let K := c.K
  let memAt := c.sigs.memAt
  let renAt := c.sigs.renAt
  let initSite? := roots.initSite?
  let initFn? := roots.initFn?
  let initMembers? := roots.initMembers?
  let stepSite := roots.stepSite
  -- `init` and `step` by name.
  let byName (e : Expr) (site : LibSite) : Expr :=
    let a := e.getAppArgs
    let k := a[10]!
    let k' := if k.isAppOf ``Exp.atom then mkAppN k.getAppFn (k.getAppArgs.set! 0 fnSigs) else k
    mkAppN (mkConst ``Exp.callRef) #[fnSigs, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[7]!,
      memAt w.pos[site.str]! n, a[9]!, k']
  unless (stepE.getArg! 10).isAppOf ``Exp.atom do return none
  let stepL := byName stepE stepSite
  let tru := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let (initL, hi, initNamed) ← match initSite?, initFn?, initMembers? with
    | some s, _, _ =>
      unless (initE.getArg! 10).isAppOf ``Exp.atom do return none
      pure (byName initE s, mkApp2 (mkConst ``Eq.refl [2]) (← inferType initE) initE, tru)
    | none, some (g, args), some (delta, ms) =>
      let some ρ := renAt delta (ms.map (·.str)) n | return none
      let lexp := mkAppN (mkConst (g ++ `lexp)) args
      let .app (.app (.app _ _) varTypes) t ← whnfR (← inferType initE) | return none
      let initL := mkAppN (mkConst ``Exp.rename) #[delta, fnSigs, ρ, varTypes, t, lexp]
      let clo := mkAppN (mkConst (g ++ `closure)) args
      let hi := mkAppN (mkConst ``Exp.close_rename_of) #[delta, fnSigs, K, ρ, clo,
        mkApp2 (mkConst ``Eq.refl [2]) (mkApp (mkConst ``Closure) delta) clo, varTypes, t, lexp, initE,
        mkAppN (mkConst (g ++ `close_eq)) args]
      let hn ← mkEqTrans (mkAppN (mkConst ``Exp.named_rename) #[delta, fnSigs, ρ, varTypes, t, lexp])
        (mkAppN (mkConst (g ++ `lexp_named)) args)
      pure (initL, hi, hn)
    | _, _, _ => return none
  return some { stepL, initL, hi, initNamed }

/-- Declares the program over its library and the theorem that it closes to the program. -/
def addLibProgram (declName : Name) (c : LibChain) (initE stepE : Expr) (ent : LibEntries) :
    TermElabM Unit := do
  let fnSigs := c.fnSigs
  let lib := Lean.mkConst (declName ++ `lib)
  let K := c.K
  let closureName := declName ++ `lib_closure
  let nilSig := c.nilSig
  let initL := ent.initL
  let stepL := ent.stepL
  let hi := ent.hi
  let T := stepE.getArg! 5
  let lpName := declName ++ `libProg
  addDef lpName (mkConst ``LibProgram) (mkAppN (mkConst ``LibProgram.mk) #[fnSigs, lib, T, initL, stepL])
  addDocStringCore lpName "The program over its library, which calls each named function by name \
    (generated by `mp program`)."
  let P := Lean.mkConst declName
  let lp := Lean.mkConst lpName
  let ceName := declName ++ `closed_eq
  let one := (stepE.getArg! 1)
  addThm ceName (← mkEq (mkApp (mkConst ``LibProgram.closed) lp) P)
    (mkAppN (mkConst ``LibProgram.closed_eq_of) #[fnSigs, lib, T, initL, stepL, K, Lean.mkConst closureName,
      initE, stepE, hi, mkApp2 (mkConst ``Eq.refl [2]) (mkAppN (mkConst ``Exp) #[nilSig, one, T]) stepE])
  addDocStringCore ceName "The program over the library closes to the program, so `compile_sound_lib` \
    applies to it (generated by `mp program`)."

/-- Declares `p.lib_built`, that the parameter and result types of every function of the library
are built, from each function's `f.built`, or from instance search over the signature of an
instance of a generic function, whose types are closed in the library. A library with a function
whose types are not built gets no `p.lib_built`. -/
def addLibBuilt (declName : Name) (c : LibChain) : TermElabM Unit := do
  let fns := c.sigs.w.fns
  let pre := c.sigs.pre
  -- `FSig.AllBuilt pre[i]` for each prefix of the signatures, the oldest first
  let mut acc := Lean.mkConst ``True.intro
  -- one search per distinct signature, since a library repeats signatures
  let mut found : Std.HashMap (Expr × Expr) Expr := {}
  for i in [0:fns.size] do
    let f := fns[i]!
    let sig := f.site.sig
    let (ps, r) := if sig.isAppOfArity ``FSig.mk 3 then (sig.getArg! 0, sig.getArg! 1)
      else (mkApp (mkConst ``FSig.params) sig, mkApp (mkConst ``FSig.ret) sig)
    let nilTy := mkApp (mkConst ``List.nil [1]) (mkConst ``Ty)
    let hs? ← match (← getEnv).find? (f.fn ++ `built), found[(ps, r)]? with
      | some ci, _ =>
        -- the function's own `f.built`, whose result for a reference function is the result
        -- with the final values of its `&mut` parameters
        let h := mkAppN (mkConst (f.fn ++ `built)) f.args
        let isRef := match lookupEntry (← getEnv) f.fn with
          | some (.fn fi) => fi.isRef
          | _ => false
        if isRef then
          let a := (← instantiateForall ci.type f.args).getAppArgs
          pure (some (mkAppN (mkConst ``Sig.Built.toRef) #[a[0]!, a[1]!, a[2]!, h]))
        else pure (some h)
      | none, some h => pure (some h)
      | none, none => try some <$> mkAppOptM ``Sig.Built.ofInst #[ps, nilTy, r, none, none, none]
          catch _ => pure none
    let some hs := hs? | return
    found := found.insert (ps, r) hs
    acc := mkApp4 (mkConst ``And.intro) (mkApp (mkConst ``FSig.Built) sig)
      (mkApp (mkConst ``FSig.AllBuilt) pre[i]!) hs acc
  let P := Lean.mkConst declName
  let lib := Lean.mkConst (declName ++ `compLib)
  let n := declName ++ `lib_built
  try addThm n (mkApp2 (mkConst ``Compile.Lib.Built) P lib)
        (mkApp3 (mkConst ``Compile.Lib.built_of) P lib acc)
    catch _ => return
  addDocStringCore n "The parameter and result types of every function of the library are built \
    (generated by `mp program`)."

/-- Declares that the library's names are distinct and that its calls are by name, and the
`Compile.Lib` that bundles the facts. -/
def addLibFacts (declName : Name) (c : LibChain) (stepE : Expr) (ent : LibEntries) :
    TermElabM Unit := do
  let fns := c.sigs.w.fns
  let fnSigs := c.fnSigs
  let K := c.K
  let lib := Lean.mkConst (declName ++ `lib)
  let closureName := declName ++ `lib_closure
  let L := c.L
  let named := c.named
  let initL := ent.initL
  let stepL := ent.stepL
  let initNamed := ent.initNamed
  let tru := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let nilTy := mkApp (mkConst ``List.nil [1]) (mkConst ``Ty)
  let nilSig := c.nilSig
  let T := stepE.getArg! 5
  let one := stepE.getArg! 1
  let lp := Lean.mkConst (declName ++ `libProg)
  let P := Lean.mkConst declName
  let ceName := declName ++ `closed_eq
  -- The library's names are distinct by their code points, and every call is by name.
  let Tc := mkApp2 (mkConst ``Closure.table) fnSigs K
  let codes (s : String) : List Nat := s.toList.map Char.toNat
  let natList (l : List Expr) : Expr :=
    l.foldr (fun x e => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) x e) (mkApp (mkConst ``List.nil [0]) (mkConst ``Nat))
  let lnat := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  let cs := fns.toList.foldl (fun e f => mkApp3 (mkConst ``List.cons [0]) lnat
    (natList ((codes f.site.str).map mkRawNatLit)) e) (mkApp (mkConst ``List.nil [0]) lnat)
  let fd := Lean.mkConst ``FnDef
  let names := mkAppN (mkConst ``List.map [1, 0]) #[fd, mkConst ``String,
    .lam `f fd (mkApp (mkConst ``FnDef.name) (.bvar 0)) .default, Tc]
  let hn := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``List [0]) (mkConst ``String)) names
  let (_, hc) ← decideProof (mkApp (mkConst ``codesDistinct) cs)
  let dName := declName ++ `lib_distinct
  try addThm dName (mkApp (mkConst ``FnTable.Distinct) (mkApp2 (mkConst ``Closure.table) fnSigs
        (mkApp2 (mkConst ``FLib.closure) fnSigs lib)))
        (mkAppN (mkConst ``FLib.distinct_of_closure) #[fnSigs, lib, K, Lean.mkConst closureName, cs, hn, hc])
    catch _ => return
  addDocStringCore dName "The names of the library are distinct (generated by `mp program`)."
  let hNamed := mkAppN (mkConst ``And.intro) #[mkApp3 (mkConst ``FLib.Named) nilSig fnSigs L,
    mkAnd (← mkEq (mkAppN (mkConst ``Exp.named) #[fnSigs, nilTy, T, initL]) (mkConst ``Bool.true))
      (← mkEq (mkAppN (mkConst ``Exp.named) #[fnSigs, one, T, stepL]) (mkConst ``Bool.true)),
    named, mkAppN (mkConst ``And.intro) #[
      ← mkEq (mkAppN (mkConst ``Exp.named) #[fnSigs, nilTy, T, initL]) (mkConst ``Bool.true),
      ← mkEq (mkAppN (mkConst ``Exp.named) #[fnSigs, one, T, stepL]) (mkConst ``Bool.true),
      initNamed, tru]]
  let namedName := declName ++ `lib_named
  try addThm namedName (mkApp (mkConst ``LibProgram.Named) lp) hNamed
    catch _ => return
  addDocStringCore namedName "The library program calls only by name (generated by `mp program`)."
  let clName := declName ++ `compLib
  addDef clName (mkApp (mkConst ``Compile.Lib) P) (mkAppN (mkConst ``Compile.Lib.mk)
    #[P, lp, Lean.mkConst ceName, Lean.mkConst namedName, Lean.mkConst dName])
  addDocStringCore clName "The program over its library with the facts the frontend needs, which \
    the driver's entry passes to the frontend (generated by `mp program`)."
  addLibBuilt declName c


/-- The library of a program's named functions. `mp program p` places the by-name term `g.lexp a…`
of every function that `init` and `step` reach in `p.lib`, each after its callees, and proves
`p.lib_closure`, that the library's closure holds each function's term `g.exp a…`, from each
function's `g.close_eq`. `p.libProg` calls the library by name, and `p.closed_eq` proves that its
closed program is `p`. `p.lib_distinct` proves the library's names distinct and `p.lib_named` that
every call is by name, and `p.compLib` bundles them for the frontend, which lowers each function
of the library once. A call site of an instance of a generic definition names the instance, so
two instances are two functions. Inside a generic definition an argument of a call that is
neither a natural number nor closed has no key in the site's name, and when two instances then
share a name the program gets no library, a message names it, and the frontend lowers every call
at its site. The walk reads each function's closure, which is in its module's interface, and
never a body. Nothing is added when a term has a form the walk does not know, and the driver's
entry then builds the library where the program is emitted. -/
def addProgramLib (declName : Name) (initE stepE : Expr) : TermElabM Unit := do
  unless mp.lib.get (← getOptions) do return
  let some (roots, w) ← libRoots initE stepE | return
  let some c ← addLibChain declName w | return
  let some ent ← libEntries c initE stepE roots | return
  addLibProgram declName c initE stepE ent
  addLibFacts declName c stepE ent

/-- The proof of `Sites.All Site.Ok` for the call sites of `e`, from the theorem `thm` of each
callee, or `none` when a callee has none. Each callee body is a constant `g.exp`, whose theorem
`g.thm` takes the same arguments. -/
def sitesProof (e : Expr) (thm : Name) : MetaM (Option Expr) := do
  let some bs := siteBodies e | return none
  let env ← getEnv
  let some prfs := bs.mapM (fun b => do
      let n ← b.getAppFn.constName?
      guard (n.isStr && n.getString! == "exp" && env.contains (n.getPrefix ++ thm))
      pure (mkAppN (mkConst (n.getPrefix ++ thm)) b.getAppArgs))
    | return none
  some <$> andProof prfs

/-- The strings of a list literal. -/
partial def strList? (e : Expr) : Option (List String) :=
  if e.isAppOfArity ``List.cons 3 then
    match e.appFn!.appArg! with
    | .lit (.strVal s) => (s :: ·) <$> strList? e.appArg!
    | _ => none
  else if e.isAppOfArity ``List.nil 1 then some [] else none

/-- The kernel's weak head normal form of a closed term, which evaluates with the kernel's
arithmetic and without the elaborator's recursion bound, or the term itself when the kernel
fails. -/
def kernelWhnf (e : Expr) : MetaM Expr := do
  match Kernel.whnf (← getEnv) {} e with
  | .ok v => pure v
  | .error _ => pure e

/-- The strings of a closed list term, evaluated by the kernel. -/
partial def kernelStrList (e : Expr) (fuel : Nat := 100000) : MetaM (Option (List String)) := do
  if fuel == 0 then return none
  let v ← kernelWhnf e
  if v.isAppOfArity ``List.cons 3 then
    let .lit (.strVal s) ← kernelWhnf v.appFn!.appArg! | return none
    return (s :: ·) <$> (← kernelStrList v.appArg! (fuel - 1))
  else if v.isAppOfArity ``List.nil 1 then return some []
  else return none

/-- `L.contains`, as a function on strings. -/
def containsFn (L : List String) : MetaM Expr := mkAppM ``List.contains #[toExpr L]

/-- The statement that every extern symbol of `e` is in `L`. -/
def symsStmt (Γ t e : Expr) (L : List String) : MetaM Expr := do
  mkEq (mkApp3 (Lean.mkConst ``List.all [0]) (Lean.mkConst ``String)
    (mkApp4 (Lean.mkConst ``Exp.syms) fsigNil Γ t e) (← containsFn L)) (Lean.mkConst ``Bool.true)

/-- A list `L` without repeats of the extern symbols that `e` can call, callees included, and the
proof of `symsStmt varTypes t e L`, where `e` is the term or a constant whose value is `v`. The
kernel decides the symbols outside the callees, and each call site takes the callee's `syms`
theorem. It is `none` when a callee has none. -/
def symsProof (Γ t e : Expr) (v : Expr := e) : MetaM (Option (List String × Expr)) := do
  let some bs := siteBodies v | return none
  let env ← getEnv
  let mut calls : Array (Expr × Expr × Expr × List String) := #[]
  for b in bs do
    let some n := b.getAppFn.constName? | return none
    let thm := n.getPrefix ++ `syms
    unless n.isStr && n.getString! == "exp" && env.contains thm do return none
    let p := mkAppN (Lean.mkConst thm) b.getAppArgs
    let some (_, lhs, _) := (← instantiateMVars (← inferType p)).eq? | return none
    let lg := lhs.appArg!.appArg!
    let some Lg := strList? lg | return none
    calls := calls.push (p, lhs.appFn!.appArg!, lg, Lg)
  let some ownL ← kernelStrList (mkApp4 (Lean.mkConst ``Exp.symsS) fsigNil Γ t e) | return none
  let L := (ownL ++ calls.toList.flatMap (·.2.2.2)).eraseDups
  let cL ← containsFn L
  let all (l : Expr) := mkApp3 (Lean.mkConst ``List.all [0]) (Lean.mkConst ``String) l cL
  let (_, h) ← decideProof (all (mkApp4 (Lean.mkConst ``Exp.symsS) fsigNil Γ t e))
  let sites ← calls.mapM fun (p, l, lg, _) => do
    let (_, hL) ← decideProof (all lg)
    pure (mkAppN (Lean.mkConst ``syms_all_mono) #[l, lg, toExpr L, p, hL])
  let hS ← andProof sites
  return some (L, mkAppN (Lean.mkConst ``Exp.syms_sub_of_sites)
    #[fsigNil, Γ, t, toExpr L, e, mkApp (Lean.mkConst ``List.nil [0]) (Lean.mkConst ``Bool), h, hS])

/-- The statement `e.NoCalls S` and its proof from `symsStmt varTypes t e L`, for the symbols `S` of
the capability classes outside `held`, as `noCallsProof` gives them. -/
def noCallsOfSyms (what : MessageData) (ref : Syntax) (Γ t e : Expr) (held : List String)
    (L : List String) (symsPrf : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (S, Sv) ← forbiddenSyms held | return none
  if let some s := L.find? Sv.contains then
    let some c ← classOfSym held s | throwErrorAt ref "{what} calls `{s}` without its capability"
    throwErrorAt ref "{what} calls the extern symbol \"{s}\", which needs the capability \
      `{c.declName}`, but holds no `{c.declName}` token: take one as a parameter, such as \
      `(c : &{c.declName})`"
  let notIn ← withLocalDeclD `s (Lean.mkConst ``String) fun s => do
    mkLambdaFVars #[s] (mkApp (Lean.mkConst ``not) (← mkAppM ``List.contains #[S, s]))
  let (_, hL) ← decideProof (mkApp3 (Lean.mkConst ``List.all [0]) (Lean.mkConst ``String)
    (toExpr L) notIn)
  return some (mkAppN (Lean.mkConst ``Exp.NoCalls) #[fsigNil, Γ, t, e, fenvNil, S],
    mkAppN (Lean.mkConst ``Exp.noCalls_of_sub)
      #[fsigNil, fenvNil, Lean.mkConst ``FEnv.silent_nil, Γ, t, e, S, toExpr L, symsPrf, hL])

/-- A proof of `b = true` by kernel evaluation, after checking it with `whnf`. -/
def decideTrue (b : Expr) : MetaM (Option (Expr × Expr)) := do
  let v ← withTransparency .all <| whnf b
  unless v.isConstOf ``Bool.true do return none
  decideProof b

/-- The `Slots` components of a loop state of type `ty`, which is nested pairs, as projections. -/
partial def slotsComps (ty : Expr) (proj : Expr → MetaM Expr) (fuel : Nat := 16) :
    MetaM (List (Expr → MetaM Expr)) := do
  if fuel == 0 then return []
  let ty0 := mkSort Level.one
  let A ← mkFreshExprMVar ty0; let B ← mkFreshExprMVar ty0
  if ← isDefEq ty (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) A B) then
    let l ← slotsComps (← instantiateMVars A) (fun e => do mkAppM ``Prod.fst #[← proj e]) (fuel - 1)
    let r ← slotsComps (← instantiateMVars B) (fun e => do mkAppM ``Prod.snd #[← proj e]) (fuel - 1)
    return l ++ r
  let α ← mkFreshExprMVar ty0; let n ← mkFreshExprMVar (mkConst ``Nat)
  if ← isDefEq ty (mkApp2 (mkConst ``Slots) α n) then return [proj]
  return []

/-- Split the obligations of a loop whose state has `Slots` components, which are carried slice
views, with `loopSafe_of_inv_cond` and the invariant that each such component has the same full
cells as at the loop's start. A slice view is written only through its cells, which stay full, so
the obligation of an element `s[i]` that cell `i` is full follows from the function's `requires`.
It fails on a state without such a component. -/
def loopInvSlots (g : MVarId) : MetaM (Option (List MVarId)) := do
  let tgt ← whnfR (← instantiateMVars (← g.getType))
  unless tgt.isAppOfArity ``loopSafe 9 do return none
  let symTab := tgt.getArg! 0
  let acc := tgt.getArg! 7
  let comps ← slotsComps symTab pure
  if comps.isEmpty then return none
  let P ← withLocalDeclD `st symTab fun st => do
    let conjs ← comps.mapM fun pr => do
      let a ← pr st; let b ← pr acc
      withLocalDeclD `k (mkConst ``Nat) fun k => do
        mkForallFVars #[k] (← mkEq (← mkAppM ``Slots.isFull #[a, k]) (← mkAppM ``Slots.isFull #[b, k]))
    let body := conjs.dropLast.foldr (fun c acc => mkApp2 (mkConst ``And) c acc) conjs.getLast!
    mkLambdaFVars #[st] body
  let thm ← mkAppOptM ``loopSafe_of_inv_cond #[some symTab, some P]
  return some (← g.apply thm)

elab "mp_loop_inv" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some gs ← loopInvSlots g | throwError "mp_loop_inv: not the obligations of a loop with a \
    slice view in its state"
  Lean.Elab.Tactic.replaceMainGoal gs


end Millipede.Meta
