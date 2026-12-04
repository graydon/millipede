module

public import Millipede.Meta.Elab.Invariants
public import Millipede.Meta.IfaceSpec
public meta import Millipede.Meta.Elab.Invariants
public meta import Millipede.Meta.IfaceSpec

@[expose] public meta section

/-!
# The interface of an `mp def`

`mp def f` declares `f.iface : IfaceDecl`, everything that a module importing `f` knows of it: the
symbol, the signature with the precondition that call sites carry, the postcondition, the calling
convention of the types, and the declaration with its hash. The postcondition is the `ensures` of
`f` read over the argument environment, and a function without `ensures` gets the default contract,
which holds of every result. The interface is declared when the contract is proved, so a function
whose `ensures` is still open has none until `mp prove f.spec`. A function without `ensures` also
gets `f.dspec`, the default contract as a `vcgen` specification, which a caller in another module
cites instead of unfolding `f`.

`f.lsafe` proves `MpDef.LSafe.Statement` for `f.lexp`, the term of `f` that calls each callee by its
signature: its obligations hold for every meaning of the callees that meets their interfaces'
postconditions. A term without calls takes it from `f.safe`. A term with calls is proved by
`mp_safe` with each callee's postcondition as a hypothesis about the unknown callee, so the proof
reads no callee body. When that fails `f` has no `f.lsafe`, and the option `mp.autoLSafe false`
skips the attempt.
-/

namespace Millipede.Meta

open Lean Elab Term Meta

register_option mp.autoLSafe : Bool := {
  defValue := true
  descr := "`mp def` tries to prove `f.lsafe`, the obligations of the term that calls by signature \
    under the callees' postconditions"
}

/-- The declaration that the function of table name `n` was built from, with a hash of its
interface: its type, its `requires` on environments `f.req`, the statement of its contract
(`f.spec`, or `f.SpecGoal` while the contract is unproved) and, for an `mp def inline` function,
its Core term and normal form. The body of any other function is left out, so an edit of that body
that keeps the interface keeps the hash. The terms are hashed with the function's own name and the
names generated from it replaced by one fixed name, so the hash does not depend on the name, which
the declaration records on its own. -/
def ifaceDeclOf (env : Environment) (n : String) : Option Mod.Decl := do
  let d := (siteBase n).toName
  let ci ← env.find? d
  let anon (e : Expr) : UInt64 := hash <| e.replace fun
    | .const m ls => if d.isPrefixOf m then some (.const (m.replacePrefix d `_self) ls) else none
    | _ => none
  let valueOf (m : Name) : UInt64 := ((env.find? m).bind (·.value?)).map anon |>.getD 0
  let typeOf (m : Name) : UInt64 := ((env.find? m).map (anon ·.type)).getD 0
  let contract := if env.contains (d ++ `spec) then typeOf (d ++ `spec) else valueOf (d ++ `SpecGoal)
  let inline := match lookupEntry env d with
    | some (.fn i) => i.isInline
    | _ => false
  let body := if inline then mixHash (valueOf d) (valueOf (d ++ `exp)) else 0
  some { name := d.toString,
         hash := [valueOf (d ++ `req), contract, body].foldl mixHash (anon ci.type) }

/-- Whether a caller's `vcgen` unfolds the callee `g`: only when `g` has no written contract and
is declared in the module being elaborated, so a callee of another module is known by its contract
`g.spec` or its default contract `g.dspec`. -/
def unfoldableCallee (env : Environment) (g : Name) : Bool :=
  !env.contains (g ++ `spec) && (env.getModuleIdxFor? g).isNone

/-- What a caller's `vcgen` is given for the callee `g`: `g` itself to unfold, when
`unfoldableCallee` allows it, its default contract `g.dspec` when `g` is declared in another module
without a written contract, and nothing when `g.spec`, tagged `@[spec]`, applies. -/
def vcgenCalleeArg (env : Environment) (g : Name) : Option Name :=
  if unfoldableCallee env g then some g
  else if !env.contains (g ++ `spec) && env.contains (g ++ `dspec) then some (g ++ `dspec)
  else none

/-- The parameter types of `f` as a Core context, last parameter first, as call sites pass them. -/
def ifaceParams (info : FnInfo) : List STy :=
  if info.isRef then info.psOs.1 else info.params.toList.reverse.map (·.2.1)

/-- The signature that a call site of `f` carries: the parameter types, the result type (with the
final values of the `&mut` parameters for a function with references) and the precondition, which
is `True` for a function whose parameters are all owned and otherwise well-formed arguments that
meet `f.req`. It is the signature that `emit` gives a call by name. -/
def ifaceFSig (info : FnInfo) : Expr :=
  let ps := tyList (ifaceParams info)
  if info.isRef then
    let (_, os) := info.psOs
    mkApp3 (Lean.mkConst ``FSig.mk) ps
      (mkApp2 (Lean.mkConst ``Ty.pair) info.ret.toTy (mkApp (Lean.mkConst ``Ty.tup) (tyList os)))
      (wfReqExpr ps (info.const `req))
  else
    mkApp3 (Lean.mkConst ``FSig.mk) ps info.ret.toTy
      (.lam `env (mkApp (Lean.mkConst ``Env) ps) (Lean.mkConst ``True) .default)

/-- The modes of `f`'s parameters as an `RModes` term, last parameter first. -/
def ifaceModes (info : FnInfo) : Expr := Id.run do
  let mut e := Lean.mkConst ``RModes.nil
  let mut ps : List STy := []
  let mut os : List STy := []
  for (_, t, m) in info.params do
    let con := match m with | .own => ``RModes.own | .shr => ``RModes.shr | .mut => ``RModes.mut
    e := mkApp4 (Lean.mkConst con) t.toTy (tyList ps) (tyList os) e
    ps := t :: ps
    if m == .mut then os := t :: os
  return e

/-- The calling convention of `f`, from its types and modes alone. -/
def ifaceConv (info : FnInfo) : Expr :=
  if info.isRef then
    let (ps, os) := info.psOs
    mkApp4 (Lean.mkConst ``SigConv.ofModes) (tyList ps) (tyList os) (ifaceModes info) info.ret.toTy
  else mkApp2 (Lean.mkConst ``SigConv.ofTypes) (tyList (ifaceParams info)) info.ret.toTy

/-- The postcondition of an interface, `fun env w res => …`, from the contract `specTy` of `f`
(the type of `f.spec` before its event form), or the default `True` when there is none. The
`requires` `R` and `ensures` `Q` of the contract are read at the arguments `env` and at the value
`res.1`, as `R → Q`. A contract about events, or one that the reading cannot express, gives the
default. -/
def ifacePost (info : FnInfo) (specTy? : Option Expr) : TermElabM Expr := do
  let ps := ifaceParams info
  let psE := tyList ps
  let fsig := ifaceFSig info
  let retE := (fsig.getAppArgs)[1]!
  let resTy := mkApp2 (Lean.mkConst ``Prod [0, 0]) (mkApp (Lean.mkConst ``Ty.carrier) retE) (Lean.mkConst ``World)
  withLocalDeclD `env (mkApp (Lean.mkConst ``Env) psE) fun env =>
  withLocalDeclD `w (Lean.mkConst ``World) fun w =>
  withLocalDeclD `res resTy fun res => do
    let dflt := Lean.mkConst ``True
    -- The seeded bug `iface-post` gives every interface the default postcondition.
    let specTy? := if ← doMutant "iface-post" then none else specTy?
    let readPost : TermElabM Expr := match specTy? with
      | none => pure dflt
      | some specTy =>
        forallTelescope specTy fun fArgs tri => do
          let a := tri.getAppArgs
          unless tri.isAppOf ``Std.WP.Triple && a.size ≥ 5 do return dflt
          let (pre, post) := (a[a.size - 3]!, a[a.size - 2]!)
          -- A contract about events states `∀ Q, ⦃…⦄ prog ⦃Q⦄`, whose postcondition is a variable.
          if post.isFVar then return dflt
          let xs := if info.isPure then fArgs else fArgs.extract 1 fArgs.size
          let val ← mkAppM ``Prod.fst #[res]
          let wOut ← mkAppM ``Prod.snd #[res]
          let (R, Q) := if info.isPure then (pre, (mkApp post val).headBeta)
            else ((mkApp pre w).headBeta, (mkApp2 post val wOut).headBeta)
          let body := if R.isConstOf ``True then Q else mkForall `h .default R Q
          -- Parameter `i` is position `n - 1 - i` of the environment, last parameter first.
          let n := xs.size
          let gets := (List.range n).toArray.map fun i =>
            let k := n - 1 - i
            mkAppN (Lean.mkConst ``Env.get) #[(ps[k]!).toTy, psE, env, memExpr ps k]
          let body := body.replaceFVars xs gets
          if fArgs.any (body.containsFVar ·.fvarId!) then return dflt
          pure body
    let body ← tryCatchRuntimeEx readPost fun _ => pure dflt
    let lam ← mkLambdaFVars #[env, w, res] body
    -- The reading is checked, and a contract it cannot read gives the default.
    let ok ← withCurrHeartbeats <| tryCatchRuntimeEx (do check lam; pure true) fun _ => pure false
    if ok then pure lam else mkLambdaFVars #[env, w, res] dflt

/-- Add `f.iface`, the interface of `f`, from its contract `specTy?` (none for the default). -/
def addIface (info : FnInfo) (specTy? : Option Expr) : TermElabM Unit := do
  let declName := info.declName
  let short := declName.componentsRev.head!
  let some decl := ifaceDeclOf (← getEnv) declName.toString | return
  let declE := mkApp2 (Lean.mkConst ``Mod.Decl.mk) (toExpr decl.name) (toExpr decl.hash)
  let noBound := mkApp (Lean.mkConst ``Option.none [0]) (Lean.mkConst ``CostExp)
  let value := mkAppN (Lean.mkConst ``IfaceDecl.mk)
    #[← siteNameExpr declName info.genArgs, ifaceFSig info, ← ifacePost info specTy?, ifaceConv info,
      declE, noBound, noBound]
  addDef (declName ++ `iface) (Lean.mkConst ``IfaceDecl) value (compile := false)
  addDocStringCore (declName ++ `iface) s!"The interface of `{short}`, which is all that a module \
    importing it knows of it (generated by `mp def`)."

/-- Add `f.dspec`, the default contract of a function without `ensures` as a `vcgen`
specification: under its `requires`, every result is allowed. It is not tagged `@[spec]`, which
would hide the body of `f` from a `vcgen` in its own module; a caller in another module passes it
to `vcgen` by name (`vcgenCalleeArg`). -/
def addDefaultSpec (info : FnInfo) : TermElabM Unit := do
  let declName := info.declName
  let some goalTy := ((← getEnv).find? (declName ++ `SafeGoal)).bind (·.value?) | return
  let goalTy := goalTy.beta (← genVarsRef.get)
  let n := info.params.size
  let (ty, prf) ← forallTelescope goalTy fun ys _ => do
    let xs := ys.extract 2 (2 + n)
    let R ← match ys[2 + n]? with
      | some h => if (← h.fvarId!.getUserName) == `hwf then pure (Lean.mkConst ``True) else inferType h
      | none => pure (Lean.mkConst ``True)
    let fArgs := if info.isPure then xs else #[ys[0]!] ++ xs
    let prog := mkAppN (← gc declName) fArgs
    let α := (← inferType prog).appArg!
    let prf := if info.isPure then mkApp3 (Lean.mkConst ``Spec.triple_true) α R prog
      else mkApp3 (Lean.mkConst ``Spec.triple_trueM) α (.lam `_ (Lean.mkConst ``World) R .default) prog
    pure (← mkForallFVars fArgs (← inferType prf), ← mkLambdaFVars fArgs prf)
  let name := declName ++ `dspec
  addThm name ty prf
  addDocStringCore name s!"The default contract of `{declName.componentsRev.head!}`, which allows \
    every result (generated by `mp def`)."

/-- The callees of `f.lexp` in the order of its signatures, each as its interface's constant
applied to the callee's generic arguments, read from `f.closure`. `none` when a callee has no
interface. -/
def lexpCalleeIfaces (declName : Name) : TermElabM (Option (Array Expr)) := do
  let env ← getEnv
  let some K := (env.find? (declName ++ `closure)).bind (·.value?) | return none
  let mut K := K.beta (← genVarsRef.get)
  let mut out := #[]
  while K.isAppOf ``Closure.cons do
    let a := K.getAppArgs
    let body := a[3]!
    let some c := body.getAppFn.constName? | return none
    let g := c.getPrefix
    unless env.contains (g ++ `iface) do return none
    out := out.push (mkAppN (Lean.mkConst (g ++ `iface)) body.getAppArgs)
    K := a[4]!
  return some out

/-- The tactic that proves `f.lsafe` for a term without calls from `f.Safe` by
`MpDef.lsafe_of_closed`, since the closure of `f.lexp` is `f.exp`. -/
def lsafeNoCallsTac (declName : Name) : TermElabM Syntax := do
  let c (x : Name) : TermElabM Term := do exprToSyntax (← gc (declName ++ x))
  `(tactic| exact Millipede.MpDef.lsafe_of_closed $(← c `close_eq) $(← c `wfOk) _
    (fun _ h => by first | exact h | exact h.1)
    (fun oracle env w h => by
      first | exact $(← c `Safe) oracle env w h trivial | exact $(← c `Safe) oracle env w h.1 h.2))

/-- The tactic that proves `f.lsafe` for a term with calls: each callee's postcondition becomes a
hypothesis about the unknown callee, and `mp_safe` runs on the term as for `f.safe`, with those
hypotheses for `grind`. -/
def lsafeCallsTac (info : FnInfo) (members : Array Expr) (ifaces : Array Expr) : TermElabM Syntax := do
  let declName := info.declName
  let hs := (List.range members.size).toArray.map fun i => mkIdent (Name.mkSimple s!"hpost{i}")
  let mut haves : Array (TSyntax `tactic) := #[]
  for h in hs, m in members do
    let mS ← exprToSyntax m
    haves := haves.push (← `(tactic| have $h:ident := hp $mS))
  let unf ← (ifaces.filterMap (·.getAppFn.constName?)).mapM fun n =>
    `(Lean.Parser.Tactic.simpLemma| $(mkCIdent n):ident)
  let names : List (TSyntax `term) :=
    (List.range info.params.size).map fun i => ⟨(mkIdent (Name.mkSimple s!"x{i}")).raw⟩
  let pat ← names.foldlM (fun acc x => `(Millipede.Env.cons $x $acc)) (← `(Millipede.Env.nil))
  let lexp ← `(Lean.Parser.Tactic.simpLemma| $(mkCIdent (declName ++ `lexp)):ident)
  let reqL ← `(Lean.Parser.Tactic.simpLemma| $(mkCIdent (declName ++ `req)):ident)
  let extra := if info.isRef then #[lexp, reqL] else #[lexp]
  let hsT : Array (TSyntax ``Lean.Parser.Tactic.grindParam) ←
    hs.mapM fun h => `(Lean.Parser.Tactic.grindParam| $h:ident)
  let mpSafe ← `(tactic| mp_safe [$extra,*] grind [$hsT,*])
  let start ← `(tactic| (intro oracle K hm env w h; obtain ⟨_, hp⟩ := hm))
  let unfold ← `(tactic| simp only [Millipede.PostEnv.get, Millipede.IfaceDecl.post, $unf,*] at *)
  let finish ← `(tactic| match env, h with | $pat:term, h => $mpSafe:tactic)
  let tac ← (haves.push unfold |>.push finish).foldlM
    (fun (acc : TSyntax `tactic) t => `(tactic| ($acc; $t))) start
  return tac.raw

/-- The elements of a literal list of signatures. -/
partial def fsigListElems (l : Expr) : Option (Array Expr) :=
  if l.isAppOfArity ``List.nil 1 then some #[]
  else if l.isAppOfArity ``List.cons 3 then (fsigListElems l.appArg!).map (#[l.appFn!.appArg!] ++ ·)
  else none

/-- Add `f.lsafe : MpDef.LSafe.Statement f.lexp req posts`, where `req` is well-formed arguments
that meet `f.req` and `posts` are the callees' interfaces' postconditions, when one of the two
tactics above proves it. -/
def addLSafe (info : FnInfo) : TermElabM Unit :=
  withCurrHeartbeats <| tryCatchRuntimeEx (addLSafeCore info) fun _ => pure ()
where addLSafeCore (info : FnInfo) : TermElabM Unit := do
  let declName := info.declName
  let env ← getEnv
  unless mp.autoLSafe.get (← getOptions) && env.contains (declName ++ `lexp) &&
    env.contains (declName ++ `Safe) && env.contains (declName ++ `wfOk) do return
  let some ifaces ← lexpCalleeIfaces declName | return
  let lexp ← gc (declName ++ `lexp)
  let lexpTy ← whnfR (← inferType lexp)
  let #[delta, varTypes, retT] := lexpTy.getAppArgs | return
  -- The members of the signatures and the postconditions, from the last signature back.
  let some sigs := fsigListElems delta | return
  unless sigs.size == ifaces.size do return
  let tails := (List.range (sigs.size + 1)).toArray.map fun i =>
    sigs.toList.drop i |>.foldr (fun s acc => mkApp3 (Lean.mkConst ``List.cons [1]) (Lean.mkConst ``FSig) s acc)
      (mkApp (Lean.mkConst ``List.nil [1]) (Lean.mkConst ``FSig))
  let mut posts := Lean.mkConst ``PostEnv.nil
  for i' in [0:sigs.size] do
    let i := sigs.size - 1 - i'
    posts := mkAppN (Lean.mkConst ``PostEnv.cons)
      #[sigs[i]!, tails[i+1]!, mkApp (Lean.mkConst ``IfaceDecl.post) ifaces[i]!, posts]
  let members := (List.range sigs.size).toArray.map fun i => Id.run do
    let mut m := mkApp2 (Lean.mkConst ``FMem.here) sigs[i]! tails[i+1]!
    for j in (List.range i).reverse do
      m := mkApp4 (Lean.mkConst ``FMem.there) sigs[i]! sigs[j]! tails[j+1]! m
    return m
  let reqC ← gc (declName ++ `req)
  let req := if info.isRef then wfReqExpr varTypes reqC
    else .lam `env (mkApp (Lean.mkConst ``Env) varTypes) (mkApp2 (Lean.mkConst ``Env.wf) varTypes (.bvar 0)) .default
  let stmt := mkAppN (Lean.mkConst ``MpDef.LSafe.Statement) #[delta, varTypes, retT, lexp, req, posts]
  let tac ← if sigs.isEmpty then lsafeNoCallsTac declName else lsafeCallsTac info members ifaces
  let opts ← getOptions
  let budget := opts.get (α := Nat) `mp.autoSafe.maxHeartbeats 200000 * 100
  let .ok prf ← withCurrHeartbeats <| withTheReader Core.Context
      (fun c => { c with maxHeartbeats := budget }) <| tryProveE stmt tac | return
  let name := declName ++ `lsafe
  addThm name stmt prf
  addDocStringCore name s!"The obligations of `{declName.componentsRev.head!}` hold when it calls \
    its callees by signature, for every meaning of them that meets their interfaces' \
    postconditions (generated by `mp def`)."

end Millipede.Meta
