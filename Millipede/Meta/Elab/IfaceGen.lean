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

The interface also bounds one call of `f`. `f.callCost` charges it the static cost of `f.lexp` under
the x64 cost model, with each callee charged its own `g.callCost`, rounded up to the grid of `Mod.slack`, and
`f.callStack` gives its stack bytes, `Exp.callStack` of `f.lexp` with each callee counting its own
`g.callStack`, rounded the same way, so an edit of `f`'s body that stays below the
next grid point keeps the interface. A bound written as `mp cost f ≤ C := proof` before `mp def f`
waits in `ifaceCostExt` until `f` is defined, when `addWrittenCost` proves it as `f.cost` and it
becomes the charge at the arguments and the interface's cost bound.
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
    hs.mapM fun h => `(Lean.Parser.Tactic.grindParam| $h:ident _ _)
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

/-- The `CostExp` term of a cost expression. -/
def costExpExpr : CostExp → Expr
  | .const n => mkApp (mkConst ``CostExp.const) (toExpr n)
  | .word i x => mkApp2 (mkConst ``CostExp.word) (toExpr i) (toExpr x)
  | .len j x => mkApp2 (mkConst ``CostExp.len) (toExpr j) (toExpr x)
  | .add a b => mkApp2 (mkConst ``CostExp.add) (costExpExpr a) (costExpExpr b)
  | .mul a b => mkApp2 (mkConst ``CostExp.mul) (costExpExpr a) (costExpExpr b)

/-- A bound written with `mp cost f ≤ C := proof` before `mp def f`, kept as syntax until `f` is
defined. This is data of the elaborator. -/
structure PendingCost where
  /-- the bound `C` -/
  bound : Syntax
  /-- the proof of `f.cost` -/
  proof : Syntax

/-- The interface bounds of the module being elaborated. This is data of the elaborator. -/
structure IfaceCostState where
  /-- bounds written before their function is defined, by the function's name -/
  pending : NameMap PendingCost := {}
  /-- the written bound of each function that has one, by the function's name -/
  written : NameMap CostExp := {}
deriving Inhabited

/-- The interface bounds of the module being elaborated. -/
initialize ifaceCostExt : EnvExtension IfaceCostState ← registerEnvExtension (pure {})

/-- The value of a closed natural-number term, computed by the kernel, or `none` when it does not
reduce to a numeral. -/
def kernelNat? (e : Expr) : MetaM (Option Nat) := do
  match Kernel.whnf (← getEnv) (← getLCtx) e with
  | .ok (.lit (.natVal n)) => pure (some n)
  | _ => pure none

/-- The mode in which a call charges the body of `f`: `split` when it hands back `&mut`
parameters, and `copy` otherwise. -/
def callHb (info : FnInfo) : Expr :=
  Lean.mkConst (if info.isRef && !info.psOs.2.isEmpty then ``Hb.split else ``Hb.copy)

/-- Whether syntax `stx` has the shape of an interface bound: numerals, names, sums, products and
parentheses. -/
partial def costShaped (stx : Syntax) : Bool :=
  match stx with
  | `($_:num) | `($_:ident) => true
  | `(($e)) => costShaped e
  | `($a + $b) | `($a * $b) => costShaped a && costShaped b
  | _ => false

/-- The `CostExp` of a written interface bound of `f`. A word parameter `x` stands for its
magnitude and `a.len` for the number of elements of an array parameter `a`; each is numbered by its
position in the argument environment, last parameter first. -/
partial def termCostExp (info : FnInfo) (stx : Syntax) : TermElabM CostExp := do
  match stx with
  | `($n:num) => pure (.const n.getNat)
  | `(($e)) => termCostExp info e
  | `($a + $b) => pure (.add (← termCostExp info a) (← termCostExp info b))
  | `($a * $b) => pure (.mul (← termCostExp info a) (← termCostExp info b))
  | `($x:ident) =>
    let n := x.getId
    let size := info.params.size
    let pos (m : Name) : Option Nat := (info.params.findIdx? (·.1 == m)).map (size - 1 - ·)
    let tyOf (i : Nat) : STy := info.params[size - 1 - i]!.2.1
    if let some i := pos n then
      if tyOf i matches .u64 | .usize then return .word i (toString n)
    if n.getString! == "len" && !n.getPrefix.isAnonymous then
      if let some j := pos n.getPrefix then
        if tyOf j matches .arr .. | .slots .. then return .len j (toString n.getPrefix)
    throwErrorAt x "an interface bound is written over the word parameters and the lengths \
      `a.len` of the array parameters, and `{n}` is neither"
  | _ => throwErrorAt stx "an interface bound is a sum of products of numerals, word parameters \
      and array lengths"

/-- The statement of `f.cost` for the interface bound `bound` (a `CostExp` term): from arguments
that meet `f`'s precondition, a run of `f`'s Core term under the x64 cost model takes at most the
bound read at the arguments. It is built from the type of `f.exp_denote`, whose binders are the
oracle, the world and the parameters in the order of the Core environment. -/
def ifaceCostStatement (info : FnInfo) (bound : Expr) : TermElabM Expr := do
  let declName := info.declName
  let ty := (← getConstInfo (declName ++ `exp_denote)).type
  forallTelescopeReducing ty fun xs body => do
    let some iω ← xs.findIdxM? fun x => return (← inferType x).isConstOf ``Oracle
      | throwError "mp cost: `{declName}.exp_denote` has no oracle binder"
    let (oracle, w) := (xs[iω]!, xs[iω + 1]!)
    let some (_, lhs, _) := body.eq? | throwError "mp cost: `{declName}.exp_denote` is not an equation"
    let args := lhs.getAppArgs
    let (e, env) := (args[args.size - 3]!, args[args.size - 2]!)
    let ex ← mkAppM ``Exp.exec #[oracle, fenvNil, Lean.mkConst ``X64.costModel,
      Lean.mkConst ``CostEnv.nil, callHb info, e, env, w]
    let le ← mkAppM ``LE.le #[← mkAppM ``Out.steps #[ex], ← mkAppM ``CostExp.evalArgs #[env, bound]]
    let concl ← if (← getEnv).contains (declName ++ `req) then
        mkArrow (mkApp (Lean.mkConst (declName ++ `req)) env) le
      else pure le
    mkForallFVars (#[oracle, w] ++ xs.extract (iω + 2) xs.size) concl

/-- Prove `f.cost` for the bound written before `f` was defined, when there is one, and record the
bound as `f`'s interface bound. A bound that is not linear in the arguments is refused. -/
def addWrittenCost (info : FnInfo) : TermElabM (Option CostExp) := do
  let declName := info.declName
  let some p := (ifaceCostExt.getState (← getEnv)).pending.find? declName | return none
  modifyEnv (ifaceCostExt.modifyState · fun s => { s with pending := s.pending.erase declName })
  unless info.nGen == 0 && !info.isRef do
    throwErrorAt p.bound "an interface bound is written only for a function without generic \
      variables or references"
  let c ← termCostExp info p.bound
  unless c.isLinear do
    throwErrorAt p.bound "an interface bound is linear in the arguments: every product has a \
      factor that names no argument"
  let stmt ← ifaceCostStatement info (costExpExpr c)
  let thm := declName ++ `cost
  let pf ← try withoutErrToSorry do
      let pf ← elabTermEnsuringType p.proof stmt
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars pf
    catch _ => throwErrorAt p.proof "mp cost: the proof does not establish `{thm}`, which is\
      {indentExpr stmt}"
  -- A failed tactic leaves `sorry` in the proof after logging its error.
  if pf.hasMVar || pf.hasSorry then throwErrorAt p.proof "mp cost: `{thm}` is not proved"
  addDecl <| .thmDecl { name := thm, levelParams := [], type := stmt, value := pf }
  modifyEnv (ifaceCostExt.modifyState · fun s => { s with written := s.written.insert declName c })
  return some c

/-- The bounds of one call of a function that `mp def` infers, as terms over the function's
generic variables. This is data: the closed numbers of a function without generic variables, and
for a generic function terms that a caller evaluates at its instance. -/
structure InferredBounds where
  /-- the most steps of one call -/
  ceil : Expr
  /-- the stack bytes of one call, its return address included -/
  stack : Expr
  /-- the unrounded stack term, which `stack` bounds -/
  stackTerm : Expr

/-- The inferred bounds of one call of `f`, in steps and in stack bytes, each its static value
rounded up to the grid of `Mod.slack`. The static cost is `Exp.cost` of `f.lexp` under the x64 cost
model, with each callee charged the ceiling of its own `g.callCost`, and the stack is `Exp.callStack`
of `f.lexp` under the x64 frame model, with each callee counting its own `g.callStack`. So neither reads a callee's
body, and an edit of `f`'s body that stays below the next grid point keeps both. A generic
function's bounds are the static values themselves, unrounded terms over its generic variables,
which a caller evaluates at the instance it calls. `none` for a callee without bounds. -/
def inferCallBounds (info : FnInfo) : TermElabM (Option InferredBounds) := do
  let declName := info.declName
  let some ifaces ← lexpCalleeIfaces declName | return none
  let lexp ← gc (declName ++ `lexp)
  let #[delta, varTypes, retT] := (← whnfR (← inferType lexp)).getAppArgs | return none
  let some sigs := fsigListElems delta | return none
  unless sigs.size == ifaces.size do return none
  let env ← getEnv
  let mut costs := Lean.mkConst ``CostEnv.nil
  let mut stacks := Lean.mkConst ``StackEnv.nil
  let mut tail := mkApp (Lean.mkConst ``List.nil [1]) (Lean.mkConst ``FSig)
  for i' in [0:sigs.size] do
    let i := sigs.size - 1 - i'
    let g := ifaces[i]!.getAppFn.constName!.getPrefix
    unless env.contains (g ++ `callCost) && env.contains (g ++ `callStack) do return none
    let gArgs := ifaces[i]!.getAppArgs
    costs := mkAppN (Lean.mkConst ``CostEnv.cons) #[sigs[i]!, tail,
      mkAppN (Lean.mkConst (g ++ `callCost)) gArgs, costs]
    stacks := mkAppN (Lean.mkConst ``StackEnv.cons) #[sigs[i]!, tail,
      mkAppN (Lean.mkConst (g ++ `callStack)) gArgs, stacks]
    tail := mkApp3 (Lean.mkConst ``List.cons [1]) (Lean.mkConst ``FSig) sigs[i]! tail
  let costE := mkAppN (Lean.mkConst ``Exp.cost)
    #[delta, Lean.mkConst ``X64.costModel, costs, varTypes, retT, callHb info, lexp]
  let sigE := mkApp3 (Lean.mkConst ``FSig.mk) varTypes retT
    (.lam `env (mkApp (Lean.mkConst ``Env) varTypes) (Lean.mkConst ``True) .default)
  let stackE := mkAppN (Lean.mkConst ``Exp.callStack)
    #[delta, sigE, Lean.mkConst ``X64.frameModel, stacks, lexp]
  unless info.nGen == 0 do return some { ceil := costE, stack := stackE, stackTerm := stackE }
  let some cost ← kernelNat? costE | return none
  let some stack ← kernelNat? stackE | return none
  -- The seeded bug `iface-cost` charges one step less than the static cost.
  let round (v : Nat) : Nat := (Mod.slack v).toNat
  let ceil := if ← doMutant "iface-cost" then cost - 1 else round cost
  return some { ceil := toExpr ceil, stack := toExpr (round stack), stackTerm := stackE }

/-- The first callee of `f`'s term, read from its closure `f.closure`, that is declared in the
module being elaborated and has an `ensures` contract that is not proved yet, so that it has no
interface `g.iface` yet. -/
def calleeWithoutIface (declName : Name) : TermElabM (Option Name) := do
  let env ← getEnv
  let some K := (env.find? (declName ++ `closure)).bind (·.value?) | return none
  let mut K := K.beta (← genVarsRef.get)
  while K.isAppOf ``Closure.cons do
    let a := K.getAppArgs
    let some c := a[3]!.getAppFn.constName? | return none
    let g := c.getPrefix
    if (env.getModuleIdxFor? g).isNone && env.contains (g ++ `SpecGoal) && !env.contains (g ++ `iface) then
      return some g
    K := a[4]!
  return none

/-- Add the bounds of one call of `f`: `f.cost` for a bound written before `f`, and `f.callCost`
and `f.callStack`, the charge and the stack bytes that a caller counts for a call of `f`. The
charge's ceiling is the inferred bound, and at the arguments it is the written bound, or the
ceiling when none is written. -/
def addCallBounds (info : FnInfo) : TermElabM Unit := do
  let written ← addWrittenCost info
  let declName := info.declName
  let short := declName.componentsRev.head!
  if let some g ← calleeWithoutIface declName then
    throwError "`{short}` calls `{g}`, which has no interface yet, so `{short}` would get no bounds: \
      prove the contract of `{g}` (`mp prove {g}.spec`) before `{short}` is defined"
  let some bounds ← withCurrHeartbeats <| tryCatchRuntimeEx (inferCallBounds info)
    fun _ => pure none | return
  let ps := tyList (ifaceParams info)
  let envTy := mkApp (Lean.mkConst ``Env) ps
  let atArgs := match written with
    | some c => .lam `env envTy (mkApp3 (Lean.mkConst ``CostExp.evalArgs) ps (.bvar 0) (costExpExpr c)) .default
    | none => .lam `env envTy bounds.ceil .default
  addDef (declName ++ `callCost) (mkApp (Lean.mkConst ``CallCost) ps)
    (mkApp3 (Lean.mkConst ``CallCost.mk) ps bounds.ceil atArgs) (compile := false)
  addDocStringCore (declName ++ `callCost) s!"The charge for one call of `{short}` that a caller \
    counts in place of its body (generated by `mp def`)."
  addDef (declName ++ `callStack) (Lean.mkConst ``Nat) bounds.stack (compile := false)
  addDocStringCore (declName ++ `callStack) s!"The stack bytes of one call of `{short}`, its \
    return address included (generated by `mp def`)."
  -- `f.callStack_le`, by kernel evaluation of the unrounded stack term, or for a generic function
  -- by reflexivity, since its `callStack` is that term
  let stackE := bounds.stackTerm
  let callStackE ← gc (declName ++ `callStack)
  let stackLe := mkApp4 (Lean.mkConst ``LE.le [0]) (Lean.mkConst ``Nat) (Lean.mkConst ``instLENat)
    stackE callStackE
  let stackPf := if info.nGen == 0 then
      mkApp3 (Lean.mkConst ``of_decide_eq_true) stackLe
        (mkApp2 (Lean.mkConst ``Nat.decLe) stackE callStackE)
        (mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
    else mkApp (Lean.mkConst ``Nat.le_refl) stackE
  addThm (declName ++ `callStack_le) stackLe stackPf
  addDocStringCore (declName ++ `callStack_le) s!"One call of `{short}` uses at most     `{short}.callStack` bytes of stack: `Exp.callStack` of its term, with each callee counting its     own `callStack`, is at most it (generated by `mp def`)."

/-- The inline body of `f`'s interface with signature `fsigE`: for a function declared `inline`,
its term `f.lexp` over its callees, each named by its interface's symbol, and `none` otherwise. -/
def ifaceInlineBody (info : FnInfo) (fsigE : Expr) : TermElabM Expr := do
  let declName := info.declName
  let ty := mkApp2 (Lean.mkConst ``InlineBody) (mkApp (Lean.mkConst ``FSig.params) fsigE)
    (mkApp (Lean.mkConst ``FSig.ret) fsigE)
  let noneE := mkApp (Lean.mkConst ``Option.none [1]) ty
  unless info.isInline && (← getEnv).contains (declName ++ `lexp) do return noneE
  let some ifaces ← lexpCalleeIfaces declName | return noneE
  let lexp ← gc (declName ++ `lexp)
  let #[delta, _, _] := (← whnfR (← inferType lexp)).getAppArgs | return noneE
  let names ← mkListLit (Lean.mkConst ``String) (ifaces.toList.map (mkApp (Lean.mkConst ``IfaceDecl.name)))
  let body := mkAppN (Lean.mkConst ``InlineBody.mk) #[mkApp (Lean.mkConst ``FSig.params) fsigE,
    mkApp (Lean.mkConst ``FSig.ret) fsigE, delta, names, lexp]
  return mkApp2 (Lean.mkConst ``Option.some [1]) ty body

/-- Add `f.iface`, the interface of `f`, from its contract `specTy?` (none for the default). Its
cost bound is the bound written for `f`, or else the ceiling of `f.callCost` as a constant, and its
stack bound is `f.callStack`. Its ceiling is the ceiling of `f.callCost` and its stack ceiling is
`f.callStack`, each 0 when `f` has none. The bounds and ceilings enter the hash of the declaration,
so a change of any of them is a change of the interface. -/
def addIface (info : FnInfo) (specTy? : Option Expr) : TermElabM Unit := do
  let declName := info.declName
  let short := declName.componentsRev.head!
  let env ← getEnv
  let some decl := ifaceDeclOf env declName.toString | return
  let ps := tyList (ifaceParams info)
  -- The ceilings as numbers for a closed function, and as terms over the generic variables,
  -- which a caller evaluates at its instance, for a generic one
  let ceilT ← gc (declName ++ `callCost)
  let stackT ← gc (declName ++ `callStack)
  let ceilT := mkApp2 (Lean.mkConst ``CallCost.ceil) ps ceilT
  let numOr (t : Expr) : TermElabM (Option Expr) := do
    if info.nGen == 0 then return (← kernelNat? t).map toExpr else return some t
  let ceil? ← if env.contains (declName ++ `callCost) then numOr ceilT else pure none
  let stack? ← if env.contains (declName ++ `callStack) then numOr stackT else pure none
  let constE (c : Expr) : Expr := mkApp (Lean.mkConst ``CostExp.const) c
  let some' (e : Expr) : Expr := mkApp2 (Lean.mkConst ``Option.some [0]) (Lean.mkConst ``CostExp) e
  let noneE := mkApp (Lean.mkConst ``Option.none [0]) (Lean.mkConst ``CostExp)
  let costE := match (ifaceCostExt.getState env).written.find? declName, ceil? with
    | some b, _ => some' (costExpExpr b)
    | none, some c => some' (constE c)
    | none, none => noneE
  let stackE := (stack?.map (some' ∘ constE)).getD noneE
  let zero := toExpr (0 : Nat)
  let (ceil, stackCeil) := (ceil?.getD zero, stack?.getD zero)
  -- the bounds enter the hash with the generic variables abstracted, so the hash is the same in
  -- every elaboration
  let gvs ← genVarsRef.get
  let declE := mkApp2 (Lean.mkConst ``Mod.Decl.mk) (toExpr decl.name)
    (toExpr (mixHash decl.hash (hash (costE.abstract gvs, stackE.abstract gvs, ceil.abstract gvs, stackCeil.abstract gvs))))
  let fsigE := ifaceFSig info
  let value := mkAppN (Lean.mkConst ``IfaceDecl.mk)
    #[← siteNameExpr declName info.genArgs, fsigE, ← ifacePost info specTy?, ifaceConv info,
      declE, costE, stackE, ceil, stackCeil, ← ifaceInlineBody info fsigE]
  addDef (declName ++ `iface) (Lean.mkConst ``IfaceDecl) value (compile := false)
  addDocStringCore (declName ++ `iface) s!"The interface of `{short}`, which is all that a module \
    importing it knows of it (generated by `mp def`)."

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
