module

public import Millipede.Translate.Term
public import Millipede.Meta.Registry
public import Millipede.Meta.LoopInvariant
public meta import Millipede.Meta.Registry
public meta import Millipede.Meta.Check
public meta import Millipede.Meta.LoopClause
public meta import Millipede.Meta.Branch

/-!
# The typed term of a body and its normal form

`mp def` writes the typed term of a body (`Millipede.Typed.Exp`) next to its Core term, node for
node as `coreOfBody` builds the Core term, so that the Core term is the typed term's erasure by
definition. The normal form is the typed term's denotation, partially evaluated by unfolding the
denotation and the functions on type codes, and `f.denote_eq` is `Typed.Exp.agrees` at the typed
term: one theorem, proved once, whose premises are the callees' agreements.

The translation covers straight-line code over scalars, `()`, arrays, structures with or without
ghost data, refinements and enums at any indices, with reads and assignments of their fields and
elements, `if`, `match`, loops over a range, parameters passed by shared or exclusive reference,
slices of arrays and of slices with their lengths and elements, slice parameters, readers and
their windows, and calls of functions, instances of generic functions and externs that pass
arguments by reference, places whose indices are atoms and, when there are several, without
elements, which Core borrows next to the call after it computes the other arguments. `mp def`
refuses a body with anything else. The term of a generic body takes its types with their `Data`,
its sizes and what they fit as parameters, and a size stands for its placeholder in the Core
term. The normal form of an effectful function takes the context of a run and the world before
the call, and `f.denote_eq` is `Typed.Exp.agreesFx` at its term.

An `if` with nothing after it in its block, or with a branch that always leaves the block by
`return`, `break` or `continue`, copies what follows it into each branch, where it appears once in
the normal form all the same. Any other `if` is a join: its branches give back its value and the
variables of the scope they assign, and what follows runs once. A loop carries the variables of
the scope its body assigns, and a join or a loop whose branches or body call the world gives the
world back too, first. A joined branch may `return`, and the join then gives back either
the value returned or its own, which `Loop.afterIf` tells apart. A joined branch inside a loop
may `break` or `continue` too, and the join then gives back how the branch left the block or its
value, which `Loop.afterLeave` tells apart. A `requires` clause or an accessor's precondition is a
guard, which runs no code and which the normal form tests with `if`.
-/

@[expose] public meta section

namespace Millipede.Meta.Translate

open Lean Meta

/-- `set_option trace.mp.translate true` reports the normal form of each body, or why it has no
typed term. -/
initialize
  registerTraceClass `mp.translate

/-- The constant `n` of the typed terms, with no universe levels. -/
def tc (n : Name) : Expr :=
  .const n []

/-- `Typed.Code`. -/
def codeTy : Expr :=
  tc ``Typed.Code

def listNil (ty : Expr) : Expr :=
  mkApp (.const ``List.nil [Level.one]) ty

def listCons (ty x xs : Expr) : Expr :=
  mkApp3 (.const ``List.cons [Level.one]) ty x xs

def codeNil : Expr :=
  listNil codeTy

def codeList (cs : List Expr) : Expr :=
  cs.foldr (listCons codeTy) codeNil

def scalarCode (s : Core.Scalar) : Expr :=
  mkApp (tc ``Core.Scalar.code) (toExpr s)

def winCode (lo hi : Expr) : Expr :=
  mkApp2 (tc ``Typed.Code.window) lo hi

/-- `Eq.refl true`, a proof that a Boolean test the kernel evaluates holds. -/
def reflTrue : MetaM Expr :=
  mkEqRefl (toExpr true)

/-- The Lean type of a code. -/
def leanOf (c : Expr) : MetaM Expr :=
  whnfD (mkApp (tc ``Typed.Code.lean) c)

/-- The local of the size that the placeholder `n` stands for, and the hypothesis that it is below
`2^32`, when `n` is a placeholder of a generic body. -/
def sizeOf? (n : Nat) : MetaM (Option (Expr × Expr)) := do
  let some name ← sizeParamName? n | return none
  let lctx ← getLCtx
  let some x := lctx.findFromUserName? name | throwError "the size `{name}` is not in scope"
  let some h := lctx.findFromUserName? (name.appendAfter "_fits")
    | throwError "the size `{name}` has no bound in scope"
  return some (x.toExpr, h.toExpr)

/-- The number `n` as a term: a numeral, or the local of the size it stands for. -/
def natOf (n : Nat) : MetaM Expr :=
  return ((← sizeOf? n).map (·.1)).getD (mkNatLit n)

/-- The code of a type that typed terms cover: a scalar, `()`, an array of such, or a structure or
refinement type whose data fields are such, at any indices, and a generic body's type parameter. -/
partial def codeOf : MTy → MetaM Expr
  | .unit => pure (tc ``Typed.Code.unit)
  | .scalar s => pure (scalarCode s)
  | .arr elem n => return mkApp2 (tc ``Typed.Code.arr) (← codeOf elem) (← natOf n)
  | .param name _ => do
    let some t := (← getLCtx).findFromUserName? name
      | throwError "the type `{name}` is not in scope"
    mkData t.toExpr
  | .struct head fields => do
    -- the payload of a constructor of several fields is the store of their values
    if (← getEnv).isConstructor head.decl then
      return mkApp (tc ``Typed.Code.fields) (codeList (← fields.mapM (codeOf ·.2)))
    unless isStructure (← getEnv) head.decl || (← refinementBase? head.decl).isSome do
      throwError "`{head.decl}` is not a structure"
    discard <| fields.mapM (codeOf ·.2)
    mkData (← head.typeIn)
  | .enum head _ => do
    mkData (← head.typeIn)
  | .result errTy okTy => do
    mkData (mkApp2 (tc ``Millipede.Result) (← leanOf (← codeOf errTy)) (← leanOf (← codeOf okTy)))
  | .slice _ elem => return mkApp (tc ``Typed.Code.slice) (← codeOf elem)
  | .window _ => throwError "a window's code is the code of its place"
  | _ =>
    throwError "a typed term covers only scalars, `()`, arrays, structures, enums, slices \
      and readers"
where mkData (t : Expr) : MetaM Expr := do
    return mkApp2 (tc ``Typed.Code.mk) t (← synthInstance (mkApp (tc ``Millipede.Data) t))

/-- The `Typed.Param` of a parameter of type `ty` of a callee, as a caller passes it: the code of
its value, the target's for a reference, and how it is passed. A reader's window has the code
`window?` of the caller's window. -/
def paramOf (ty : MTy) (window? : Option Expr := none) : MetaM Expr :=
  match ty, window? with
  | .ref ex (.window _), some w => pure (mkApp2 (tc ``Typed.Param.byRef) (toExpr ex) w)
  | .ref ex target, _ => return mkApp2 (tc ``Typed.Param.byRef) (toExpr ex) (← codeOf target)
  | .slice ex elem, _ => return mkApp2 (tc ``Typed.Param.bySlice) (toExpr ex) (← codeOf elem)
  | _, _ => return mkApp (tc ``Typed.Param.val) (← codeOf ty)

/-- A premise of `f.DenoteEq`: the agreement of the callee `fn`, at the instance `inst?` when it
is generic. This is data. -/
structure Premise where
  /-- Lean declaration name of the callee -/
  fn : Name
  /-- concrete generic instantiation arguments, or `none` for monomorphic callees -/
  inst? : Option InstanceCall := none
  deriving Inhabited

/-- The parameters of the function `fn`, at the instance `inst?` when it is generic, as
`Typed.Param`s with their types, as a caller passes them whose windows lent to reader parameters
have the codes `windows`, in order. -/
def paramsOf (fn : Name) (windows : List Expr := []) (inst? : Option InstanceCall := none) :
    MetaM (List (Expr × MTy)) := do
  let some decl := findFn? (← getEnv) fn | throwError "`{fn}` has no record"
  unless decl.generic.isEmpty || inst?.isSome do
    throwError "a typed term calls a generic function only at an instance"
  let args := (inst?.map (·.args.toArray)).getD #[]
  let (ps, _) ←
    decl.params.foldlM (init := (#[], windows)) fun (ps, ws) (_, ty) => do
        let ty := ty.instArgs args
        match ty, ws with
        | .ref _ (.window _), w :: ws =>
          return (ps.push (← paramOf ty w, ty), ws)
        | .ref _ (.window _), [] =>
          throwError "a reader passed without its window"
        | _, _ =>
          return (ps.push (← paramOf ty, ty), ws)
  return ps.toList

/-- The constructor of the structure type `t`, at its arguments. -/
def ctorOf (t : Expr) : MetaM Expr := do
  let ctor := getStructureCtor (← getEnv) t.getAppFn.constName!
  return mkAppN (.const ctor.name t.getAppFn.constLevels!) t.getAppArgs

/-- Fail early, with `msg`, where the kernel would reject evidence that holds by evaluation. -/
def checkEvidence (e : Expr) (msg : MessageData) : MetaM Expr := do
  unless ← isTypeCorrect e do throwError msg
  return e

/-- The `Typed.Var` of the `k`-th of the codes `cs`, which selects a value of a store of them. -/
def storeVar (cs : List Expr) (k : Nat) : MetaM Expr := do
  let c := cs[k]!
  let mut tail := codeList (cs.drop (k + 1))
  let mut v := mkApp2 (tc ``Typed.Var.zero) c tail
  tail := listCons codeTy c tail
  for d in (cs.take k).reverse do
    v := mkApp4 (tc ``Typed.Var.succ) c d tail v
    tail := listCons codeTy d tail
  return v

/-- Elaborate `stx` against the type `expected`, in the local context, and fail, logging nothing,
where it does not elaborate to a term without `sorry` or metavariables. -/
def elabAt (stx : Term) (expected : Expr) : MetaM Expr := do
  let saved := (← getThe Lean.Core.State).messages
  modifyThe Lean.Core.State fun st => { st with messages := {} }
  let e ←
    (Elab.Term.withoutErrToSorry do
            instantiateMVars (← Elab.Term.elabTermAndSynthesize stx expected) :
          Elab.Term.TermElabM _).run'
  let failed := (← getThe Lean.Core.State).messages.hasErrors
  modifyThe Lean.Core.State fun st => { st with messages := saved }
  if failed || e.hasSorry || e.hasMVar then
    throwError "a typed term could not elaborate {stx}"
  return e

/-- The type `Σ x₁, Σ x₂, … Unit` of the values `xs`, each of whose types may name those before. -/
def sigmaOf : List Expr → MetaM Expr
  | [] => pure (mkConst ``Unit)
  | x :: rest => do
    mkAppM ``Sigma #[← mkLambdaFVars #[x] (← sigmaOf rest)]

/-- The value `⟨v₁, ⟨v₂, … ()⟩⟩` of the type `ty` that `sigmaOf` gives. -/
partial def sigmaMk (ty : Expr) : List Expr → MetaM Expr
  | [] => pure (mkConst ``Unit.unit)
  | v :: vs => do
    let #[α, β] := (← whnf ty).getAppArgs | throwError "a value of a type that is not a `Sigma`"
    mkAppOptM ``Sigma.mk #[α, β, v, ← sigmaMk (β.beta #[v]) vs]

/-- The first `n` components of a value of a type that `sigmaOf` gives, or of a store. -/
partial def partsOf (first second : Name) (y : Expr) : Nat → MetaM (List Expr)
  | 0 => pure []
  | n + 1 => return (← mkAppM first #[y]) :: (← partsOf first second (← mkAppM second #[y]) n)

/-- The `k` components of a tuple `Typed.Tuple`, of which the last is not a pair. -/
partial def tupleOf (t : Expr) : Nat → MetaM (List Expr)
  | 0 | 1 => pure [t]
  | k + 1 => return (← mkAppM ``Prod.fst #[t]) :: (← tupleOf (← mkAppM ``Prod.snd #[t]) k)

/-- The tuple of the components `cs`, the last not paired. -/
def tupleMk : List Expr → MetaM Expr
  | [] => pure (mkConst ``Unit.unit)
  | [c] => pure c
  | c :: cs => do
    mkAppM ``Prod.mk #[c, ← tupleMk cs]

/-- The constant `n` of the function `decl`, at the arguments of the instance `inst?` when it is
generic: each implicit binder of a parameter takes its argument, the type or the number, and each
instance binder the instance found. -/
def instApp (decl : FnDecl) (n : Name) (inst? : Option InstanceCall) : MetaM Expr := do
  let some call := inst? | return mkConst n
  let vals ←
    (decl.generic.zip call.args).mapM fun ((name, _), arg) => do
        match arg with
        | .type ty =>
          return (name, ← leanOf (← codeOf ty))
        | .size k =>
          return (name, ← natOf k)
  let mut e := mkConst n
  let mut ty ← inferType e
  for _ in [0:2 * vals.length] do
    let .forallE name d b bi := ty | break
    if bi.isExplicit then
      break
    let v ←
      if bi.isInstImplicit then
        synthInstance d
      else
        match vals.lookup name with
        | some v =>
          pure v
        | none =>
          throwError "`{n}` binds `{name}`, which is not a parameter of `{decl.name}`"
    e := mkApp e v
    ty := b.instantiate1 v
  return e

/-- The proof that each of the parameters `params` passed by value has a type Core passes by value:
by evaluation, or, when they name the parameters of a generic body, from what its types fit. -/
def wfProof (generic : Bool) (params : Expr) : MetaM Expr := do
  unless generic do
    return ← reflTrue
  let ty ← mkEq (mkApp (tc ``Typed.Param.wf) params) (tc ``Bool.true)
  elabAt
      (←
        `(by
            simp_all [Millipede.Typed.Param.wf, Millipede.Typed.Param.byValueOk,
              Millipede.Typed.Code.ty, Millipede.Core.Ty.isByRef]))
      ty

/-- Whether a callee's types name its arguments, so that a body calls it through a view of
conversions, `Typed.Fun.via`: it takes an exclusive slice, whose final value has the slice's
length, or a reader, whose window lies inside the window passed. -/
def needsView (decl : FnDecl) : Bool :=
  decl.params.any fun (_, ty) => ty matches .slice true _ | .ref _ (.window _)

/-- Wrap `f` in `Window.recastK` for window `v` at target window type `ty`. -/
def recastStep (v ty : Expr) (f : Expr → MetaM Expr) : MetaM Expr :=
  withLocalDeclD `w ty fun w => do
    mkAppM ``Millipede.Window.recastK #[v, ← mkLambdaFVars #[w] (← f w)]

/-- Build `readR` and `post` for `viewCallee`, converting final slices to `Slice` and recasting
final windows back to the caller's bounds. -/
def viewPost (xs parts : Array Expr) (world readF y rY outT : Expr) (params : List Expr)
    (finals : List ((Name × MTy) × Nat)) : MetaM (Expr × Expr) :=
  withLocalDeclD `r rY fun r =>
    withLocalDeclD `w (tc ``World) fun w => do
      let readR ←
        mkLambdaFVars #[y, r, w]
            (mkApp ((← mkLambdaFVars (xs.push world) readF).beta (parts.push w)) r)
      let comps ← tupleOf r (finals.length + 1)
      let rec convert : List (Expr × Option ((Name × MTy) × Nat)) → Array Expr → MetaM Expr
        | [], acc => do
          mkAppOptM ``Pure.pure #[mkConst ``Option [0], none, outT, ← tupleMk acc.toList]
        | (c, some ((_, .slice true _), i)) :: rest, acc => do
          let s ← mkAppOptM ``Millipede.Slice.ofVector #[none, some parts[i]!, some c]
          convert rest (acc.push s)
        | (c, some ((_, .ref _ (.window _)), i)) :: rest, acc => do
          let wTy ← leanOf (← whnfD (mkApp (tc ``Typed.Param.code) params[i]!))
          recastStep c wTy fun w => convert rest (acc.push w)
        | (c, _) :: rest, acc => convert rest (acc.push c)
      let post ← mkLambdaFVars #[y, r] (← convert (comps.zip (none :: finals.map some)) #[])
      return (readR, post)

/-- Build `pre` for `viewCallee`, recasting lent windows to the callee's bounds and packing
arguments into `Sigma`. -/
def viewPre (cs yTy kTy : Expr) (xs : Array Expr) (params : List (Name × MTy)) : MetaM Expr :=
  withLocalDeclD `xs (mkApp (tc ``Typed.Store) cs) fun st =>
    withLocalDeclD `k kTy fun k => do
      let given := (← partsOf ``Prod.fst ``Prod.snd st params.length).zip (params.map (·.2))
      let rec recast : List (Expr × MTy) → Array Expr → MetaM Expr
        | [], acc => return mkApp k (← sigmaMk yTy acc.toList)
        | (v, .ref _ (.window _)) :: rest, acc => do
          let wTy := (← mkLambdaFVars xs[:acc.size] (← inferType xs[acc.size]!)).beta acc
          recastStep v wTy fun w => recast rest (acc.push w)
        | (v, _) :: rest, acc => recast rest (acc.push v)
      mkLambdaFVars #[st, k] (← recast given #[])

/-- The `Typed.Callee` of `decl` seen through a view of conversions, and the proof of the view's
agreement as a function of a meaning `m` and of `decl.Agrees m`: the arguments convert to the
callee's by `Sigma`, the final value of an exclusive slice converts from the array of its
length to a slice, and a window lent, of the code in `windows`, converts to the callee's bounds and
back by `Window.recastK`. The view's agreement is `Typed.Fun.via_agree`, from the callee's
`Agrees` at the converted arguments. A generic callee is viewed at the instance `inst?`, whose
`Agrees` is applied to its arguments first. -/
def viewCallee (decl : FnDecl) (windows : List Expr) (inst? : Option InstanceCall := none) :
    MetaM (Expr × Expr) := do
  let params := (← paramsOf decl.name windows inst?).map (·.1)
  let paramsE ← mkListLit (tc ``Typed.Param) params
  let args := (inst?.map (·.args.toArray)).getD #[]
  let result ← codeOf (decl.result.instArgs args)
  let cs := mkApp (tc ``Typed.Param.codes) paramsE
  let outT := mkApp2 (tc ``Typed.Out) result paramsE
  let read := mkApp2 (tc `Millipede.Typed.outRead) result paramsE
  let n := decl.params.length
  let finals := decl.params.zipIdx.filter fun ((_, ty), _) => ty matches .ref true _ | .slice true _
  withLocalDeclD `m (tc ``Core.FnMeaning) fun m => do
      let agreesTy := mkApp (← instApp decl (decl.name ++ `Agrees) inst?) m
      withLocalDeclD `h agreesTy fun h => do
          forallBoundedTelescope (← whnfD agreesTy) (some (n + 2)) fun zs concl => do
              let (xs, world, hs) := (zs[:n].toArray, zs[n]!, zs[n + 1]!)
              let some (_, lhs, rhs) := concl.eq?
                | throwError "the agreement of `{decl.name}` is not an equation"
              let vals := lhs.appFn!.appArg!
              let #[rTy, _, readF, nf] :=
                rhs.getAppArgs | throwError "the agreement of `{decl.name}`"
              let yTy ← sigmaOf xs.toList
              withLocalDeclD `y yTy fun y => do
                  let parts := (← partsOf ``Sigma.fst ``Sigma.snd y n).toArray
                  let atY (e : Expr) : MetaM Expr := return (← mkLambdaFVars xs e).beta parts
                  let call ← mkLambdaFVars #[y] (← atY nf)
                  let enc ← mkLambdaFVars #[y] (← atY vals)
                  let rY ← atY rTy
                  let rFam ← mkLambdaFVars #[y] rY
                  let (readR, post) ← viewPost xs parts world readF y rY outT params finals
                  let hcall ←
                    withLocalDeclD `w (tc ``World) fun w => do
                        let hsTy :=
                          (← mkLambdaFVars (xs.push world) (← inferType hs)).beta (parts.push w)
                        withLocalDeclD `hs hsTy fun hs' =>
                            mkLambdaFVars #[y, w, hs'] (mkAppN h (parts ++ #[w, hs']))
                  let kTy ← mkArrow yTy (← mkAppM ``Option #[outT])
                  let pre ← viewPre cs yTy kTy xs decl.params
                  let hpreTy ←
                    withLocalDeclD `xs (mkApp (tc ``Typed.Store) cs) fun st =>
                        withLocalDeclD `k kTy fun k =>
                          withLocalDeclD `o outT fun o => do
                            let ex ←
                              withLocalDeclD `y yTy fun y => do
                                  let eq1 ← mkEq (mkApp enc y) (← mkAppM ``Typed.Store.cells #[st])
                                  mkLambdaFVars #[y]
                                      (mkAnd eq1 (← mkEq (mkApp k y) (← mkSome outT o)))
                            mkForallFVars #[st, k, o]
                                (←
                                  mkArrow (← mkEq (mkApp2 pre st k) (← mkSome outT o))
                                      (← mkAppM ``Exists #[ex]))
                  let hpre ←
                    elabAt
                        (←
                          `(by
                              intro xs k o h
                              (repeat obtain ⟨_, h⟩ := Millipede.Window.recastK_eq_some h)
                              exact ⟨_, rfl, h⟩))
                        hpreTy
                  let hpostTy ←
                    withLocalDeclD `y yTy fun y =>
                        withLocalDeclD `r (rFam.beta #[y]) fun r =>
                          withLocalDeclD `o outT fun o =>
                            withLocalDeclD `w (tc ``World) fun w => do
                              mkForallFVars #[y, r, o, w]
                                  (←
                                    mkArrow (← mkEq (mkApp2 post y r) (← mkSome outT o))
                                        (← mkEq (mkApp2 read o w) (mkApp3 readR y r w)))
                  let hpost ←
                    elabAt
                        (←
                          `(by
                              intro y r o w h
                              (repeat obtain ⟨_, h⟩ := Millipede.Window.recastK_eq_some h)
                              cases h; rfl))
                        hpostTy
                  let fn ← mkAppM ``Typed.Fun.via #[pre, call, post]
                  let sym := (inst?.map (·.request.symbol)).getD decl.sym
                  let callee :=
                    mkApp5 (tc ``Typed.Callee.mk) paramsE result fn (mkStrLit sym)
                      (← wfProof (inst?.any (!·.request.closed)) paramsE)
                  let agree ←
                    mkLambdaFVars #[m, h]
                        (←
                          mkAppM `Millipede.Typed.Fun.via_agree
                              #[pre, call, post, enc, readR, hcall, hpre, hpost])
                  return (callee, agree)

/-- The evidence `∀ …, upd … = some z → …` that a checked constructor `upd`, a structure's `mk?` or
`Op.refine`, gives the value of its data fields where it gives one: each proposition is taken off,
and what is left holds by evaluation. -/
def ghostEvidence (decl : Name) (ty : Expr) : MetaM Expr := do
  let n := ((← fieldKinds? decl).map fun ks => (ks.filter (·.ghost)).length).getD 1
  let peel ← `(tactic| obtain ⟨_, h⟩ := Millipede.Op.ghost_eq_some.mp h)
  elabAt
      (←
        `(by
            intros; rename_i h; try simp only [Millipede.Typed.Fun.apply] at h
            $[$(Array.replicate n peel)]*; have e := Option.some.inj h; subst e; rfl))
      ty

/-- Apply `partialVal` to its `ghostEvidence` proof for `decl`. -/
def applyGhostEvidence (decl : Name) (partialVal : Expr) : MetaM Expr := do
  let .forallE _ ty _ _ ← whnf (← inferType partialVal) | throwError "the evidence of a typed term"
  return mkApp partialVal (← ghostEvidence decl ty)

/-- Cached `Typed.Field` evidence keyed by `(structCode, fieldIdx, readOnly)`. -/
initialize fieldCacheRef : IO.Ref (Std.HashMap (Expr × Nat × Bool) Expr) ←
  IO.mkRef {}

/-- Cached `Typed.Ctor` evidence keyed by `(enumCode, tag)`. -/
initialize ctorCacheRef : IO.Ref (Std.HashMap (Expr × Nat) (Expr × Expr)) ←
  IO.mkRef {}

/-- Field `k`, named `fname` and of type `fieldTy`, of the structure type `ty`, as a `Typed.Field`:
its projection, its update and the evidence that they are Core's, which holds by evaluation. A
field of the payload of a constructor of several fields is a value of the store of them. A field
that a proposition of ghost data mentions is updated by the checked constructor, which fails where
the proposition does; any other field keeps the proofs as they are. When `readOnly` is set, the
update is `Field.readOnlyK`, avoiding constructor and `Core.Val.set` synthesis. -/
def fieldOf (ty : MTy) (k : Nat) (fname : Name) (fieldTy : MTy) (readOnly : Bool := false) :
    MetaM Expr := do
  let .struct head fields := ty | throwError "a field of a value that is not a structure"
  let (c, d) := (← codeOf ty, ← codeOf fieldTy)
  let cache ← fieldCacheRef.get
  if let some hit := cache[(c, k, readOnly)]? then
    return hit
  if readOnly then
    if let some hit := cache[(c, k, false)]? then
      return hit
  let (t, dLean) := (← leanOf c, ← leanOf d)
  let payload := (← getEnv).isConstructor head.decl
  let (cs, idx) := (← fields.mapM (codeOf ·.2), mkNatLit k)
  let get ←
    if payload then
      mkAppM ``Typed.Var.get #[← storeVar cs k]
    else
      withLocalDeclD `x t fun x => do
          mkLambdaFVars #[x] (← mkProjection x fname)
  let (val, sel) := (fun c x => mkApp2 (tc ``Typed.Code.val) c x, toExpr [k])
  let getVal ←
    withLocalDeclD `x t fun x => do
        mkLambdaFVars #[x] (← mkEqRefl (mkApp2 (tc ``Core.Val.get) (val c x) sel))
  let field (setK setVal : Expr) := do
    let res ←
      checkEvidence (mkAppN (tc ``Typed.Field.mk) #[c, d, idx, get, setK, getVal, setVal])
          m!"the encoding of `{head.decl}` is not its fields'"
    fieldCacheRef.modify (·.insert (c, k, readOnly) res)
    return res
  if readOnly then
    return ←
        field (mkApp2 (tc ``Typed.Field.readOnlyK) c d)
            (mkApp3 (tc ``Typed.Field.readOnlyK_val) c d idx)
  let withXY {α : Type} (k : Expr → Expr → MetaM α) :=
    withLocalDeclD `x t fun x => withLocalDeclD `y dLean fun y => k x y
  let upd? ←
    withXY fun x y => do
        let some upd ← ghostUpdate? ty fname (mkIdent `x) (mkIdent `y) | pure none
        return some (← mkLambdaFVars #[x, y] (← elabAt upd (← mkAppM ``Option #[t])))
  if let some upd := upd? then
    return ←
        field (mkApp3 (tc ``Typed.Field.partialK) c d upd)
            (← applyGhostEvidence head.decl (mkApp4 (tc ``Typed.Field.partialK_val) c d idx upd))
  let set ←
    if payload then
      mkAppM ``Typed.Var.set #[← storeVar cs k]
    else
      let setter := structSetterName head.decl fname
      if (← getEnv).contains setter then
        withXY fun x y => do
            mkLambdaFVars #[x, y] (← mkAppM setter #[x, y])
      else
        withXY fun x y => do
            let names := getStructureFields (← getEnv) head.decl
            let fVals ← names.mapM fun f => if f == fname then pure y else mkProjection x f
            mkLambdaFVars #[x, y] (mkAppN (← ctorOf t) fVals)
  let setVal ←
    withXY fun x y => do
        mkLambdaFVars #[x, y] (← mkEqRefl (mkApp3 (tc ``Core.Val.set) (val c x) sel (val d y)))
  field (mkApp3 (tc ``Typed.Field.totalK) c d set)
      (mkApp5 (tc ``Typed.Field.totalK_val) c d idx set setVal)

/-- The shape of a structure or an array type: its constructor, curried, and the evidence that its
encoding is the aggregate of its parts', which holds by evaluation. A structure with ghost data,
or a refinement, is built by its checked constructor, which fails where a proposition does. -/
def shapeOf (ty : MTy) : MetaM Expr := do
  let (c, fail) := (← codeOf ty, m!"the encoding of a {ty.display} is not its parts'")
  let (cs, build) ← match ty with
    | .struct head fields => do
      let cs ← fields.mapM (codeOf ·.2)
      let tys ← cs.mapM leanOf
      if ← hasGhost head.decl then
        let csE := codeList cs
        let mk ← withLocalDeclsDND (tys.toArray.zipIdx.map fun (t, i) => (.mkSimple s!"x{i}", t))
          fun xs => do
            let some stx ← ghostBuild? head.decl ((List.range xs.size).toArray.map
              fun i => mkIdent (.mkSimple s!"x{i}")) | throwError fail
            mkLambdaFVars xs (← elabAt stx (← mkAppM ``Option #[← leanOf c]))
        return ← checkEvidence (mkAppN (tc ``Typed.Shape.mk) #[csE, c,
          mkApp3 (tc ``Typed.Shape.partialK) csE c mk,
          ← applyGhostEvidence head.decl (mkApp3 (tc ``Typed.Shape.partialK_val) csE c mk)]) fail
      if !(← getEnv).isConstructor head.decl then pure (cs, ← ctorOf (← head.typeIn))
      else
        let build ← withLocalDeclsDND (tys.toArray.map (`x, ·)) fun xs => do
          let tup ← xs.foldrM (init := tc ``Unit.unit) fun x acc => mkAppM ``Prod.mk #[x, acc]
          mkLambdaFVars xs tup
        pure (cs, build)
    | .arr elem n => do
      if n ≥ Core.Generic.holeBase then
        throwError "an array of a size that is a parameter is not built"
      let d ← codeOf elem; let lean ← leanOf d
      let build ← withLocalDeclsDND ((List.range n).toArray.map fun _ => (`x, lean)) fun xs => do
        let vec ← mkAppM ``Vector.mk #[← mkArrayLit lean xs.toList, ← mkEqRefl (mkNatLit n)]
        mkLambdaFVars xs vec
      pure (List.replicate n d, build)
    | _ => throwError "a typed term builds only structures and arrays"
  let csE := codeList cs
  let buildVal ← withLocalDeclD `s (mkApp (tc ``Typed.Store) csE) fun s => do
    mkLambdaFVars #[s] (← mkEqRefl (mkApp (tc ``Core.Val.agg) (← mkAppM ``Typed.Store.cells #[s])))
  checkEvidence (mkAppN (tc ``Typed.Shape.mk) #[csE, c,
    mkApp3 (tc ``Typed.Shape.totalK) csE c build,
    mkApp4 (tc ``Typed.Shape.totalK_val) csE c build buildVal]) fail

/-- The `Typed.FxCallee` of an extern or effectful function `fn`, which a call names as `callee`,
with the evidence that its signature's parameters are its parameters' types and that those passed
by value have types Core passes by value. -/
def fxCalleeOf (fn : Name) (callee : Core.Callee) : MetaM Expr := do
  let some decl := findFn? (← getEnv) fn | throwError "`{fn}` has no record"
  let params ← mkListLit (tc ``Typed.Param) ((← paramsOf fn).map (·.1))
  let sig := mkConst (fn ++ `sig)
  let sigParams ← mkEqRefl (mkApp (tc ``Core.Sig.params) sig)
  checkEvidence
      (mkAppN (tc ``Typed.FxCallee.mk)
        #[params, ← codeOf decl.result, toExpr callee, sig, sigParams, ← reflTrue])
      m!"`{fn}` takes a parameter that a typed term does not pass"

/-- The constructors of an enum type, each with the type of its field when it has one. -/
def enumCtors : MTy → Option (List (Name × Option MTy))
  | .enum _ ctors => some ctors
  | .result errTy okTy =>
    some [(``Millipede.Result.ok, some okTy), (``Millipede.Result.err, some errTy)]
  | _ => none

/-- Elaborate the `case` matcher and `build` constructor for enum constructor `tag`. -/
def ctorCaseAndBuild (ctors : List (Name × Option MTy)) (ctor : Name) (field? : Option MTy)
    (tag : Nat) (names : List (Option Name)) (cLean dLean : Expr) :
    Elab.Term.TermElabM (Expr × Expr) := do
  let nameOf (k : Nat) (dflt : Name) : Name := ((names[k]?).bind id).getD dflt
  let several := (field?.bind (ctorFields? ctor)).map (·.length)
  let (t, dt) := (← Elab.Term.exprToSyntax cLean, ← Elab.Term.exprToSyntax dLean)
  let (p, k) := (mkIdent (nameOf tag `p), mkCIdent ctor)
  let (pat, arm, build) ←
    if let some n := several then
      let ys := (List.range n).toArray.map fun i => mkIdent (.mkSimple s!"y{i}")
      let tuple ← ys.foldrM (init := ← `(())) fun y acc => `(($y, $acc))
      let parts ←
        (List.range n).toArray.mapM fun i => do
            `($(← (List.range i).foldlM (init := (p : Term)) fun acc _ => `($acc |>.2)) |>.1)
      pure (← `($k $ys*), ← `(f $tuple), ← `(fun ($p : $dt) => ($k $parts* : $t)))
    else if field?.isSome then
      pure (← `($k $p), ← `(f $p), ← `(fun ($p : $dt) => ($k $p : $t)))
    else
      pure (← `($k), ← `(f ()), ← `(fun (_ : $dt) => ($k : $t)))
  let others ←
    (ctors.zipIdx.eraseIdx tag).toArray.mapM fun ((other, _), k) => do
        let (n, ko) := ((← getConstInfoCtor other).numFields, mkCIdent other)
        let ys :=
          (List.range n).toArray.map fun i =>
            mkIdent (if n == 1 then nameOf k `y else .mkSimple s!"y{i}")
        if n == 0 then
          `(Lean.Parser.Term.matchAltExpr| | $ko => g $ko)
        else
          `(Lean.Parser.Term.matchAltExpr| | $ko $ys* => g ($ko $ys*))
  let elabIn (stx : Term) : Elab.Term.TermElabM Expr := do
    instantiateMVars (← Elab.Term.elabTermAndSynthesize stx none)
  let case ←
    elabIn
        (←
          `(fun {A : Type} (x : $t) (f : $dt → A) (g : $t → A) =>
              match x with
              | $pat => $arm
              $others:matchAlt*))
  return (case, ← elabIn build)

/-- The `Typed.Ctor` of constructor `tag` of the enum type `ty`, with the code of its payload.
Its `case` is a `match` whose matcher is named after `declName`, and which binds the payload as
`payload`; the evidence of its `split` is a proof by cases, which the kernel checks. -/
def ctorRecord (declName : Name) (ty : MTy) (tag : Nat) (names : List (Option Name) := []) :
    MetaM (Expr × Expr) := do
  let some ctors := enumCtors ty | throwError "a constructor of a type that is not an enum"
  let some (ctor, field?) := ctors[tag]? | throwError "an enum without constructor {tag}"
  let c ← codeOf ty
  let d ← field?.elim (pure (tc ``Typed.Code.unit)) codeOf
  if let .enum head _ := ty then
    let cachedName := head.decl ++ Name.appendIndexAfter `typedCtor tag
    if let some info := (← getEnv).find? cachedName then
      let (mvars, _, conTy) ← forallMetaTelescopeReducing info.type
      let conExpr := mkAppN (← mkConstWithLevelParams cachedName) mvars
      if ← isDefEq conTy (mkApp2 (tc ``Typed.Ctor) c d) then
        let conExpr ← instantiateMVars conExpr
        unless conExpr.hasExprMVar do
          return (conExpr, d)
  if let some hit := (← ctorCacheRef.get)[(c, tag)]? then
    return hit
  let (cLean, dLean) := (← leanOf c, ← leanOf d)
  let runTerm {α} (x : Elab.Term.TermElabM α) : MetaM α := x.run' { declName? := declName }
  let (case, build) ← runTerm (ctorCaseAndBuild ctors ctor field? tag names cLean dLean)
  let buildVal ←
    withLocalDeclD `p dLean fun p => do
        mkLambdaFVars #[p] (← mkEqRefl (mkApp2 (tc ``Typed.Code.val) c (mkApp build p)))
  let partialRec := mkAppN (tc ``Typed.Ctor.mk) #[c, d, mkNatLit tag, case, build, buildVal]
  let .forallE _ splitTy _ _ ←
    whnf (← inferType partialRec) | throwError "the evidence of a constructor"
  let split ←
    runTerm do
        instantiateMVars
            (←
              Elab.Term.elabTermAndSynthesize
                  (←
                    `(by
                        intro x A f g
                        cases x <;>
                          first
                          | exact Or.inl ⟨_, rfl, rfl⟩
                          | (refine Or.inl ⟨_, ?_, rfl⟩; rfl)
                          | exact Or.inr ⟨_, _, by decide, rfl, rfl⟩))
                  splitTy)
  let res ← checkEvidence (mkApp partialRec split) m!"the encoding of `{ctor}` is not its payload's"
  ctorCacheRef.modify (·.insert (c, tag) (res, d))
  return (res, d)

/-- A callee as the list of a body's callees holds it: its `Typed.Callee`, the proof that it is in
the list, which is a metavariable until the list is known, the number of the premise of `DenoteEq`
that is its `Agrees`, and the proof of its agreement as a function of a meaning `m` and of that
premise at `m`. This is data. -/
structure Entry where
  /-- `Typed.Callee` expression representing the callee -/
  callee : Expr
  /-- membership proof metavariable resolved once the callee list is finalized -/
  mem : Expr
  /-- index of the corresponding callee `Agrees` premise in `DenoteEq` -/
  premise : Nat
  /-- proof term translating the premise into `Typed.Callee.Agrees` -/
  agree : Expr

/-- What the translation of one body reads: the callees, a metavariable for their list until it is
known, the result's code, the callees in the order of the premises of `DenoteEq`, and the callees
the body calls, as the translation meets them. -/
structure Ctx where
  /-- the list of callees, a `List Typed.Callee` -/
  callees : Expr
  /-- the code of the function's result -/
  result : Expr
  /-- the callees without effects and the instances of generic ones, in the order of the
  premises of `DenoteEq` -/
  premises : List Premise
  /-- the callees that the body calls -/
  entries : IO.Ref (Array Entry)
  /-- the name the matchers of the body's `match`es are named after -/
  declName : Name

/-- The expression `Core.Path.mk root sel`. -/
def pathExpr (path : Core.Path) : Expr :=
  mkApp2 (tc ``Core.Path.mk) (mkNatLit path.root) (toExpr path.sel)

/-- The array cell and field chain a slice variable views. -/
structure SpanTarget where
  /-- the level of the cell that holds the root value -/
  level : Nat
  /-- the field indices from the root cell to the array -/
  sel : List Nat
  /-- the path expression `Core.Path.mk level sel` -/
  path : Expr
  /-- the `Typed.Fields root (Code.arr c n)` expression -/
  fields : Expr
  /-- the code `Code.arr c n` of the array -/
  arrCode : Expr

/-- Root `SpanTarget` for the array cell at `level` with code `arrCode`. -/
def SpanTarget.root (level : Nat) (arrCode : Expr) : SpanTarget :=
  { level, sel := [], path := pathExpr ⟨level, []⟩, fields := mkApp (tc ``Typed.Fields.nil) arrCode,
    arrCode }

/-- The scope at one point of a body: the code of each variable by level, the scope as a list at
each depth, the level of each variable of the program by unique id, the level of the target cell
of each reference parameter and whether the reference is exclusive, the array target of each slice
variable by level, whether a `return` here leaves the function, which it does outside a joined
branch, and whether a `break` or `continue` leaves a loop, which it does in a loop's body outside a
joined branch. This is data. -/
structure Env where
  /-- `Typed.Code` expression for each bound variable, indexed by de Bruijn level -/
  codes : Array Expr := #[]
  /-- `List Typed.Code` scope expression at each depth -/
  scopes : Array Expr
  /-- map from source variable unique id to de Bruijn level -/
  levels : Std.HashMap Nat Nat := {}
  /-- map from reference variable unique id to target cell level and exclusivity flag -/
  targets : Std.HashMap Nat (Nat × Bool) := {}
  /-- map from slice variable level to the backing array target -/
  spans : Std.HashMap Nat SpanTarget := {}
  /-- whether `return` exits the enclosing function at this point -/
  canRet : Bool := true
  /-- whether `break` and `continue` exit the enclosing loop at this point -/
  canBrk : Bool := false

namespace Env

/-- The number of variables in scope. -/
def depth (g : Env) : Nat :=
  g.codes.size

/-- The scope, innermost first, as a `List Code`. -/
def scope (g : Env) : Expr :=
  g.scopes.back!

/-- Extend `g` with one binder of code `c`, optionally named by `id?` and backed by slice `st?`. -/
def addVar (g : Env) (id? : Option Nat) (c : Expr) (st? : Option SpanTarget := none) : Env :=
  let l := g.depth
  { g with
    codes := g.codes.push c
    scopes := g.scopes.push (listCons codeTy c g.scope)
    levels := id?.elim g.levels (g.levels.insert · l)
    spans := st?.elim g.spans (g.spans.insert l ·) }

/-- The scope inside one more binder, of a variable of code `c`. -/
def push (g : Env) (c : Expr) : Env :=
  g.addVar none c

/-- The scope inside one more slice variable binder, recording its array target `st`. -/
def pushSpan (g : Env) (c : Expr) (st : SpanTarget) : Env :=
  g.addVar none c (some st)

/-- The scope inside the binder of the variable with unique id `id`. -/
def bind (g : Env) (id : Nat) (c : Expr) : Env :=
  g.addVar (some id) c

/-- The scope inside the binder of a slice variable `id`, recording its array target `st`. -/
def bindSpan (g : Env) (id : Nat) (c : Expr) (st : SpanTarget) : Env :=
  g.addVar (some id) c (some st)

/-- The level of the variable with unique id `id`. -/
def level (g : Env) (id : Nat) : Nat :=
  g.levels.getD id 0

/-- The level of the target cell of a reference parameter `id`. -/
def derefLevel (g : Env) (id : Nat) : MetaM Nat := do
  let some (l, _) := g.targets.get? id
    | throwError "a typed term dereferences only a reference parameter"
  return l

/-- The level of the cell that holds the value of the variable with unique id `id`: the target
cell of a reference parameter, and the variable's own cell otherwise. -/
def valueLevel? (g : Env) (id : Nat) : Option Nat :=
  (g.targets.get? id).map (·.1) <|> g.levels.get? id

/-- `valueLevel?` of a variable in scope. -/
def valueLevel (g : Env) (id : Nat) : Nat :=
  (g.valueLevel? id).getD 0

/-- The `Typed.Var` of the variable at level `l`. -/
def var (g : Env) (l : Nat) : MetaM Expr := do
  let c := g.codes[l]!
  let mut v := mkApp2 (tc ``Typed.Var.zero) c g.scopes[l]!
  for k in [l + 1:g.depth] do
    v := mkApp4 (tc ``Typed.Var.succ) c g.codes[k]! g.scopes[k]! v
  return v

/-- The atom of the variable at level `l`, with its code. -/
def varAtom (g : Env) (l : Nat) : MetaM (Expr × Expr) := do
  return (mkApp3 (tc ``Typed.Atom.var) g.scope g.codes[l]! (← g.var l), g.codes[l]!)

end Env

/-- A term and its code. -/
abbrev TExp :=
  Expr × Expr

abbrev TM :=
  ReaderT Ctx MetaM

/-- The constructor `ctor` of `Typed.Exp` at the callees, the result and the explicit arguments
`args`, whose implicit arguments Lean infers from the types of `args`. -/
def exp (ctor : Name) (args : Array Expr) : TM Expr := do
  let ctx ← read
  mkAppM' (mkApp2 (tc ctor) ctx.callees ctx.result) args

/-- `exp` with the arguments `args` by position, implicit ones too, of which Lean infers those
that are none. -/
def expOpt (ctor : Name) (args : Array (Option Expr)) : TM Expr := do
  let ctx ← read
  mkAppOptM' (mkApp2 (tc ctor) ctx.callees ctx.result) args

/-- An atom as it is written at a point of the body: an atom of a variable names it by its index,
which depends on the point. -/
abbrev AtomAt :=
  Env → MetaM TExp

/-- The atom of a numeral, which fits its type on a 32-bit target, as `trAtom` checks, or of the
size that a placeholder of a generic body stands for. -/
def litAtom (s : Core.Scalar) (n : Nat) : AtomAt := fun g => do
  let (nE, fits) ←
    match ← sizeOf? n with
    | some size =>
      pure size
    | none =>
      let size := mkApp2 (tc ``Core.Scalar.size) (tc ``Core.Width.w32) (toExpr s)
      pure (mkRawNatLit n, ← mkDecideProof (← mkLT (mkRawNatLit n) size))
  return (mkApp4 (tc ``Typed.Atom.lit) g.scope (toExpr s) nE fits, scalarCode s)

/-- The atom `()`. -/
def unitAtom : AtomAt := fun g => pure (mkApp (tc ``Typed.Atom.unit) g.scope, tc ``Typed.Code.unit)

/-- The term of an atom. -/
def atomExp (g : Env) (a : AtomAt) : TM TExp := do
  let (a, c) ← a g
  return (← exp ``Typed.Exp.atom #[a], c)

/-- `let` of a term of code `c` around a body of code `d`. -/
def letIn (name : Option String) (bound body : TExp) : TM TExp := do
  return (← exp ``Typed.Exp.letIn #[toExpr name, bound.1, body.1], body.2)

/-- The code of two terms of one code, such as the branches of an `if`: a branch that leaves has a
metavariable for its code, which takes the other's. -/
def joinCodes (a b : Expr) (what : String) : MetaM Expr := do
  unless ← isDefEq a b do
    throwError "the {what} have different types"
  instantiateMVars a

/-- The variables of `ids` in scope, which a joined branch or a loop assigns, as `Typed.Vars`, in
the order of their levels. -/
def varsOf (g : Env) (ids : List (Nat × String)) : MetaM Expr := do
  let vars := ids.filterMap fun (id, n) => (g.valueLevel? id).map (·, n)
  let vars := (vars.toArray.qsort (·.1 < ·.1)).toList.eraseDups
  vars.foldrM (init := mkApp (tc ``Typed.Vars.nil) g.scope) fun (l, n) rest => do
      mkAppM ``Typed.Vars.cons #[mkStrLit n, ← g.var l, rest]

/-- The join of the term `body` with branches, which gives back the variables of `ids` in scope,
of branches that may return when `returns` holds, may `break` or `continue` when `leaves` holds,
and call the world when `world` holds. -/
def joinExp (g : Env) (ids : List (Nat × String)) (returns leave world : Bool) (body : TExp) :
    TM TExp := do
  let e ← exp ``Typed.Exp.join #[← varsOf g ids, toExpr returns, toExpr leave, toExpr world, body.1]
  return (e, body.2)

/-- Whether a block calls the world, with a call of an extern or an effectful function. -/
def callsWorld (b : List St) : MetaM Bool :=
  (blockCallees b).anyM isEffectful

/-- The root of a place, by unique id and name. -/
def rootOf (p : Pl) : Nat × String :=
  (p.root.2, p.root.1.toString)

/-- Collect `f p` for every place `p` mutated in `b`, directly or via `&mut`. -/
def mutatedPlaces {α : Type} (b : List St) (f : Pl → α) : Array α :=
  let pushEx (acc : Array α) : Ex → Array α
    | .borrow true p | .slice true p .. => acc.push (f p)
    | _ => acc
  let pushSt (acc : Array α) : St → Array α
    | .assign p _ => acc.push (f p)
    | .require _ args => args.foldl (Ex.fold pushEx (fun a _ => a)) acc
    | _ => acc
  blockFold #[] b pushSt pushEx

/-- The variables a block assigns, by unique id and name, directly or through a call. -/
def assignedIn (b : List St) : List (Nat × String) :=
  (mutatedPlaces b rootOf).toList

/-- Run `k` under the inner branch scope and wrap in `Typed.Exp.join` unless `copy` holds. -/
def withJoin (g : Env) (copy : Bool) (assigned : List (Nat × String)) (returns leave world : Bool)
    (k : Env → TM TExp) : TM TExp := do
  let body ←
    k
        (if copy then g
        else
          { g with
            canRet := returns, canBrk := leave })
  if copy then
    return body
  joinExp g assigned returns leave world body

/-- Whether a block always ends by leaving it, with `return`, `break` or `continue`, so that an
`if` with such a branch passes what follows it to the other branch alone, and copies it without
doubling the normal form. -/
partial def leaves (b : List St) : Bool :=
  match b.getLast? with
  | some (.ret _) | some .brk | some .cont => true
  | some (.ite _ t e) => leaves t && leaves e
  | some (.matchEnum _ arms) =>
    arms.all fun
      | .mk _ _ _ _ b => leaves b
  | _ => false

/-- Whether a block may `break` or `continue` the loop around it. -/
partial def hasLeave (b : List St) : Bool :=
  b.any fun
    | .brk | .cont => true
    | .ite _ t e => hasLeave t || hasLeave e
    | .matchEnum _ arms =>
      arms.any fun
        | .mk _ _ _ _ b => hasLeave b
    | _ => false

/-- `withJoin` with `assigned`, `returns`, `leaves`, and `world` computed from `bodies`. -/
def withBlockJoin (g : Env) (copy : Bool) (bodies : List St) (k : Env → TM TExp) : TM TExp := do
  if copy then
    k g
  else
    withJoin g false (assignedIn bodies) (g.canRet && hasReturn bodies)
        (g.canBrk && hasLeave bodies) (← callsWorld bodies) k

/-- Build the `Typed.Exp.ite` body for branches translated under `inner`. -/
def mkIte (g inner : Env) (cond : AtomAt) (thenB elseB : Env → TM TExp) : TM TExp := do
  let ((t, ct), (e, ce)) := (← thenB inner, ← elseB inner)
  let c ← joinCodes ct ce "branches of an `if`"
  return (← exp ``Typed.Exp.ite #[(← cond g).1, t, e], c)

/-- An `if` on `cond` whose branches assign no outer variables and do not return or leave. -/
def ite (g : Env) (copy : Bool) (cond : AtomAt) (thenB elseB : Env → TM TExp) : TM TExp :=
  withJoin g copy [] false false false (mkIte g · cond thenB elseB)

/-- The bounds of a loop at the point of the loop: its counter's first value and bound, and for a
bound `min e n` the variable that holds `e`, at which the loop leaves. -/
structure LoopBounds where
  /-- the first value -/
  lo : AtomAt
  /-- the bound -/
  hi : AtomAt
  /-- the value at which the loop leaves early -/
  stop? : Option AtomAt := none

/-- `break` or `continue`, of any code. -/
def leaveExp (g : Env) (ctor : Name) : TM TExp := do
  unless g.canBrk do
    throwError "a `break` or `continue` outside a loop"
  let c ← mkFreshExprMVar codeTy
  return (← expOpt ctor #[g.scope, c], c)

/-- A place as it is written at a point of the body, with its code. -/
abbrev PlaceAt :=
  Env → MetaM TExp

/-- The place of the field `f`, of code `d`, of the place `base`. -/
def fieldPlace (base : PlaceAt) (f d : Expr) : PlaceAt := fun g => do
  return (← mkAppM ``Typed.Place.field #[(← base g).1, f], d)

/-- An argument of a call as it is written at a point of the body: an atom passed by value, or a
place passed by reference, exclusive when `exclusive` holds. -/
inductive ArgAt where
  | val (a : AtomAt)
  | ref (exclusive : Bool) (p : PlaceAt)
  /-- the slice variable at level `l`, viewing `target`, passed to an exclusive slice when
  `exclusive` holds -/
  | span (exclusive : Bool) (l : Nat) (target : SpanTarget)

/-- The path expression and the element code of a slice variable's code `Code.span e path c`. -/
def spanParts? (c : Expr) : Option (Expr × Expr) :=
  match c.getAppFnArgs with
  | (``Typed.Code.span, #[_, path, elem]) => some (path, elem)
  | _ => none

/-- The target array, the element code and the number of elements of the slice variable at level
`l`. -/
def spanAt (g : Env) (l : Nat) : MetaM (SpanTarget × Expr × Expr) := do
  let some (_, c) := g.codes[l]?.bind spanParts? | throwError "a slice that is not a variable"
  let some target := g.spans.get? l | throwError "a slice without its array"
  return (target, c, target.arrCode.getArg! 1)

/-- The place of element `i` of the slice variable at level `l`, which names its array `name`. -/
def spanPlace (g0 : Env) (l : Nat) (name : String) (i : AtomAt) : MetaM PlaceAt := do
  let (target, c, _) ← spanAt g0 l
  return fun g => do
    let pl ←
      mkAppM ``Typed.Place.span
          #[mkStrLit name, ← g.var l, ← g.var target.level, target.fields, ← reflTrue, (← i g).1]
    return (pl, c)

/-- The code of the window of the reader place `p`, a variable or a reader parameter's target. -/
def windowCode (g : Env) : Pl → MetaM Expr
  | .var id _ _ => instantiateMVars g.codes[g.level id]!
  | .deref (.var id _ _) _ => do
    instantiateMVars g.codes[← g.derefLevel id]!
  | _ => throwError "a window that is not a variable"

/-- The bounds `lo₀` and `hi₀` of the window code `Code.window lo₀ hi₀`. -/
def windowBounds (c : Expr) : MetaM (Expr × Expr) := do
  let (``Typed.Code.window, #[lo, hi]) := c.getAppFnArgs | throwError "a window of no window code"
  return (lo, hi)

/-- The codes of the windows that the arguments `args` lend, in order. -/
def windowsLent (g : Env) (args : List Ex) : MetaM (List Expr) :=
  args.filterMapM fun
    | .borrow _ p => if p.ty matches .window _ then some <$> windowCode g p else pure none
    | _ => pure none

/-- The `Typed.Args` of the arguments `as`. -/
def argsExp (g : Env) (as : List ArgAt) : MetaM Expr :=
  as.foldrM (init := mkApp (tc ``Typed.Args.nil) g.scope) fun a rest => do
    match a with
    | .val a =>
      mkAppM ``Typed.Args.val #[(← a g).1, rest]
    | .ref exclusive pl =>
      mkAppM ``Typed.Args.ref #[toExpr exclusive, (← pl g).1, rest]
    | .span exclusive l target =>
      mkAppM ``Typed.Args.span
          #[toExpr exclusive, ← g.var l, ← g.var target.level, target.fields, ← reflTrue, rest]

/-- The `Typed.Callee` of a function without effects, at the instance `inst?` when it is
generic, whose arguments may name the parameters of the generic body that calls it. -/
def calleeOf (decl : FnDecl) (inst? : Option InstanceCall) : MetaM Expr := do
  let params ← mkListLit (tc ``Typed.Param) ((← paramsOf decl.name [] inst?).map (·.1))
  let args := (inst?.map (·.args.toArray)).getD #[]
  let sym := (inst?.map (·.request.symbol)).getD decl.sym
  return mkApp5 (tc ``Typed.Callee.mk) params (← codeOf (decl.result.instArgs args))
      (← instApp decl decl.name inst?) (mkStrLit sym)
      (← wfProof (inst?.any (!·.request.closed)) params)

/-- The premise matching callee `fn` and symbol `sym`. -/
def findPremise? (ps : List Premise) (fn : Name) (sym : String) : Option (Nat × Premise) :=
  (ps.zipIdx.find? fun (p, _) => p.fn == fn && p.inst?.all (·.request.symbol == sym)).map
    fun (p, i) => (i, p)

/-- The callee `fn` without effects as the body calls it, with the proof that it is in the list of
callees, which records it the first time the body calls it with the windows `windows` lent; none
for a function with effects. A call of the symbol `sym` of an instance of a generic function is
of that instance. -/
def calleeEntry (fn : Name) (sym : String) (windows : List Expr) : TM (Option (Expr × Expr)) := do
  let ctx ← read
  let some (premise, { inst?, .. }) := findPremise? ctx.premises fn sym | return none
  let some decl := findFn? (← getEnv) fn | throwError "`{fn}` has no record"
  let (callee, agree) ←
    if needsView decl then
      viewCallee decl windows inst?
    else
      let agrees ← instApp decl (fn ++ `Agrees) inst?
      let agree ←
        withLocalDeclD `m (tc ``Core.FnMeaning) fun m =>
            withLocalDeclD `h (mkApp agrees m) fun h => mkLambdaFVars #[m, h] h
      pure (← calleeOf decl inst?, agree)
  let entries ← ctx.entries.get
  if let some e := entries.find? (·.callee == callee) then
    return some (callee, e.mem)
  let mem ← mkFreshExprMVar (← mkAppM ``Membership.mem #[ctx.callees, callee])
  ctx.entries.set (entries.push { callee, mem, premise, agree })
  return some (callee, mem)

/-- Whether an expression is its own atom, which Core binds to nothing. -/
def isAtomic : Ex → Bool
  | .var .. | .lit .. | .unit => true
  | _ => false

/-- Whether the indices of a place are atoms. -/
def atomicPlace : Pl → Bool
  | .var .. => true
  | .field base .. | .deref base _ => atomicPlace base
  | .index base i _ => atomicPlace base && isAtomic i

/-- Whether a place has no element, so that it resolves to the same path whatever cells the
borrows next to a call push. -/
def staticPlace : Pl → Bool
  | .var .. => true
  | .field base .. | .deref base _ => staticPlace base
  | .index .. => false

/-- The array cell and field chain of a static array place `p` in `g`. -/
partial def spanTargetOf (g : Env) : Pl → MetaM SpanTarget
  | .var id _ _ => mkRoot (g.level id) "unknown variable"
  | .deref (.var id _ _) _ => do mkRoot (← g.derefLevel id) "unknown reference target"
  | .field base idx fname ty => do
    let t ← spanTargetOf g base
    let (f, d, sel) := (← fieldOf base.ty idx fname ty, ← codeOf ty, t.sel ++ [idx])
    return { level := t.level, sel, path := pathExpr ⟨t.level, sel⟩,
             fields := ← mkAppM ``Typed.Fields.cons #[t.fields, f], arrCode := d }
  | _ => throwError "a typed term slices only a static array place or a slice"
where
  mkRoot (l : Nat) (what : String) : MetaM SpanTarget := do
    let some rootCode := g.codes[l]? | throwError what
    return SpanTarget.root l rootCode

/-- The target of an expression that denotes a slice, if it is a slice literal or slice variable. -/
def spanTarget? (g : Env) : Ex → MetaM (Option SpanTarget)
  | .slice _ p .. =>
    match p.ty with
    | .arr .. => some <$> spanTargetOf g p
    | .slice .. =>
      match p with
      | .var id _ _ => some <$> (·.1) <$> spanAt g (g.level id)
      | _ => throwError "a typed term slices only a slice variable"
    | _ => throwError "only an array or a slice is sliced"
  | .var id _ _ => return g.spans.get? (g.level id)
  | _ => return none

mutual
/-- The typed term of an expression, as `genExp` builds its Core term. -/
partial def trExp (g : Env) (tail : Bool) (e : Ex) : TM TExp := do
  let binExp (ctor : Name) (op : Expr) (s : Core.Scalar) (a b : Ex) : TM TExp := do
    let c ← codeOf e.ty
    trAtom g a fun g a => trAtom g b fun g b => do
      return (← exp ctor #[op, toExpr s, (← a g).1, (← b g).1], c)
  match e with
  | .var .. | .lit .. | .unit => trAtom g e atomExp
  | .bin op s a b => binExp ``Typed.Exp.bin (toExpr op) s a b
  | .checked op s a b => binExp ``Typed.Exp.checked (toExpr op) s a b
  | .un op s _ a =>
    let c ← codeOf e.ty
    trAtom g a fun g a => do return (← exp ``Typed.Exp.un #[toExpr op, toExpr s, (← a g).1], c)
  | .and a b => trAtom g a fun g a => ite g tail a (trExp · tail b) (atomExp · (litAtom .bool 0))
  | .or a b => trAtom g a fun g a => ite g tail a (atomExp · (litAtom .bool 1)) (trExp · tail b)
  | .read p => trPlace g p (fun g p => do
      let (p, c) ← p g; return (← exp ``Typed.Exp.read #[p], c)) true
  | .mk (.window _) args =>
    let (lo, hi) := (← mkFreshExprMVar (tc ``Nat), ← mkFreshExprMVar (tc ``Nat))
    trAtoms g args fun _ as =>
      return (← exp ``Typed.Exp.mk #[mkApp2 (tc ``Typed.Shape.window) lo hi, as], winCode lo hi)
  | .mk ty args =>
    let (shape, c) := (← shapeOf ty, ← codeOf ty)
    trAtoms g args fun _ as => return (← exp ``Typed.Exp.mk #[shape, as], c)
  | .proj (.var id name ty) k fname fty =>
    trExp g tail (.read (.field (.var id name ty) k fname fty))
  | .proj e k fname fty => withTemp g e fun g' l => do
    let base : PlaceAt := fun h => do
      return (← mkAppM ``Typed.Place.var #[mkStrLit "_", ← h.var l], g'.codes[l]!)
    let (p, c) ← fieldPlace base (← fieldOf e.ty k fname fty true) (← codeOf fty) g'
    return (← exp ``Typed.Exp.read #[p], c)
  | .call fn callee _ args res =>
    let (c, windows) := (← codeOf res, ← windowsLent g args)
    let sym := match callee with | .fn sym => sym | _ => ""
    let inst? := (findPremise? (← read).premises fn sym).bind (·.2.inst?)
    let tys := (← paramsOf fn windows inst?).map (·.2)
    if let some (g', mem) ← calleeEntry fn sym windows then
      return ← trArgs g tys args fun _ as => return (← exp ``Typed.Exp.call #[g', mem, as], c)
    unless ← isEffectful fn do throwError "`{fn}` is not a callee"
    let fx ← fxCalleeOf fn callee
    trArgs g tys args fun _ as => return (← exp ``Typed.Exp.callFx #[fx, as], c)
  | .ite c a b _ => trAtom g c fun g c => ite g tail c (trExp · tail a) (trExp · tail b)
  | .ctor ty tag _ payload =>
    let (c, (con, _)) := (← codeOf ty, ← ctorRecord (← read).declName ty tag)
    trAtom g payload fun g a => return (← exp ``Typed.Exp.ctor #[con, (← a g).1], c)
  | .slice x p lo hi => trSlice g x p lo hi fun _ s _ => pure s
  | .len (.var id _ _) =>
    return (← exp ``Typed.Exp.lenOf #[← g.var (g.level id)], scalarCode Core.Scalar.usize)
  | .elem e i _ =>
    trSpanVar g e fun g l => trAtom g i fun g i => do
      let (p, c) ← (← spanPlace g l "_" i) g
      return (← exp ``Typed.Exp.read #[p], c)
  | _ => throwError "a typed term does not cover this expression"

/-- Evaluate `e` and bind a fresh temporary around `k`, passing the new scope and level. -/
partial def withTemp (g : Env) (e : Ex) (k : Env → Nat → TM TExp) : TM TExp := do
  let bound ← trExp g false e
  letIn none bound (← k (g.push bound.2) g.depth)

/-- Evaluate `e` as a slice (binding a fresh variable when it is not already one) and pass
its level to `pass`. -/
partial def trSpanVar (g : Env) (e : Ex) (pass : Env → Nat → TM TExp) : TM TExp :=
  match e with
  | .var id _ _ => pass g (g.level id)
  | .slice x p lo hi =>
    trSlice g x p lo hi fun g s st => do letIn none s (← pass (g.pushSpan s.2 st) g.depth)
  | _ => do
    let bound ← trExp g false e
    letIn none bound (← pass (g.addVar none bound.2 (← spanTarget? g e)) g.depth)

/-- The typed term of a slice, as `genExp` builds its Core term, given to `fin` inside the `let`s
of its bounds together with its array target. -/
partial def trSlice (g : Env) (x : Bool) (p : Pl) (lo hi : Ex)
    (fin : Env → TExp → SpanTarget → TM TExp) : TM TExp := do
  let wrap (g : Env) (st : SpanTarget) (c : Expr) (build : Env → Expr → Expr → TM Expr) :=
    trAtom g lo fun g lo => trAtom g hi fun g hi => do
      fin g (← build g (← lo g).1 (← hi g).1, mkApp3 (tc ``Typed.Code.span) (toExpr x) st.path c) st
  match p.ty with
  | .arr elem _ =>
    let (st, c) := (← spanTargetOf g p, ← codeOf elem)
    trPlace g p (fun g b => wrap g st c fun g lo hi => do
      expOpt ``Typed.Exp.sliceOf
        #[none, none, none, st.path, toExpr x, (← b g).1, ← reflTrue, lo, hi]) true
  | .slice .. =>
    let .var id _ _ := p | throwError "a typed term slices only a slice variable"
    let l := g.level id
    let (st, c, _) ← spanAt g l
    wrap g st c fun g lo hi => do exp ``Typed.Exp.subspan #[toExpr x, ← g.var l, lo, hi]
  | _ => throwError "only an array or a slice is sliced"

/-- Bind an expression to an atom, as `genAtom` does: a variable or numeral is its own atom, a
slice is bound by a `let` of a temporary inside the `let`s of its bounds, and anything else is
bound by a `let` of a temporary around what `k` builds. -/
partial def trAtom (g : Env) (e : Ex) (k : Env → AtomAt → TM TExp) : TM TExp := do
  match e with
  | .var id _ _ =>
    if g.targets.contains id && (g.codes[g.level id]?.bind spanParts?).isNone then
      throwError "a typed term passes a reference only to a call"
    k g (·.varAtom (g.level id))
  | .lit s n =>
    if (← sizeOf? n).isSome then
      unless s == .usize do throwError "a size parameter that is not a `usize`"
    else unless n < s.size .w32 do throwError "the numeral {n} does not fit on a 32-bit target"
    k g (litAtom s n)
  | .unit => k g unitAtom
  | .slice x p lo hi =>
    trSlice g x p lo hi fun g s st => do letIn none s (← k (g.pushSpan s.2 st) (·.varAtom g.depth))
  | _ => withTemp g e fun g l => k g (·.varAtom l)

/-- Build the typed place of a place, binding its indices to atoms, as `genPlace` does. -/
partial def trPlace (g : Env) (p : Pl) (k : Env → PlaceAt → TM TExp) (readOnly : Bool := false) :
    TM TExp := do
  match p with
  | .var id name ty =>
    let c ← if ty matches .window _ then windowCode g p else codeOf ty
    k g fun g => do
      return (← mkAppM ``Typed.Place.var #[mkStrLit name.toString, ← g.var (g.level id)], c)
  | .field base n fname ty =>
    let f ← if base.ty matches .window _ then
        let (lo, hi) ← windowBounds (← windowCode g base)
        pure (mkApp3 (tc ``Typed.Field.window) lo hi (toExpr (n == 1)))
      else fieldOf base.ty n fname ty readOnly
    let d ← codeOf ty
    trPlace g base (fun g b => k g (fieldPlace b f d)) readOnly
  | .index base i ty =>
    unless i.ty == .usize do throwError "an index that is not a `usize`"
    match base with
    | .var id name (.slice ..) =>
      trAtom g i fun g i => do k g (← spanPlace g (g.level id) name.toString i)
    | _ =>
      unless base.ty matches .arr .. do throwError "an element of a value that is not an array"
      let c ← codeOf ty
      trPlace g base (fun g b => trAtom g i fun g i => k g fun g => do
        return (← mkAppM ``Typed.Place.elem #[(← b g).1, (← i g).1], c)) readOnly
  | .deref (.var id name _) ty =>
    let target ← g.derefLevel id
    let c ← if ty matches .window _ then windowCode g p else codeOf ty
    k g fun g => return (← mkAppM ``Typed.Place.deref
      #[mkStrLit name.toString, ← g.var (g.level id), ← g.var target, ← reflTrue], c)
  | .deref .. => throwError "a typed term dereferences only a reference parameter"

/-- The value in a store of a place without elements, which a precondition reads, as a function of
the store. -/
partial def peek (g : Env) : Pl → MetaM (Expr → MetaM Expr)
  | .var id _ _ => return fun s => do mkAppM ``Typed.Var.get #[← g.var (g.level id), s]
  | .deref (.var id _ _) _ => do
    let l ← g.derefLevel id
    return fun s => do mkAppM ``Typed.Var.get #[← g.var l, s]
  | .field base n fname ty => do
    let (f, b) := (← fieldOf base.ty n fname ty true, ← peek g base)
    return fun s => do mkAppM ``Typed.Field.get #[f, ← b s]
  | _ => throwError "a typed term does not cover a precondition of an expression"

/-- Bind the arguments of a call of a callee whose parameters have the types `tys`, as `genArgs`
does: an argument passed by value to an atom, and an argument passed by reference to its place,
whose indices are atoms, so that Core computes the arguments first and borrows the places next to
the call. Several places are covered when none has an element. -/
partial def trArgs (g : Env) (tys : List MTy) (es : List Ex) (k : Env → Expr → TM TExp) :
    TM TExp := do
  unless tys.length == es.length do throwError "a call with another number of arguments"
  let borrows := es.filterMap fun | .borrow x p => some (x, p) | _ => none
  let spanMut := es.any fun | .slice true .. => true | _ => false
  let borrow2Ok := !spanMut && (borrows matches [(true, _), (true, _)])
  unless borrows.length ≤ 1 || borrows.all (fun (_, p) => staticPlace p) || borrow2Ok do
    throwError "a typed term covers several arguments passed by reference only without elements"
  go g tys es []
where
  go (g : Env) : List MTy → List Ex → List ArgAt → TM TExp
    | _, [], as => do k g (← argsExp g as.reverse)
    | [], _ :: _, _ => throwError "a call with another number of arguments"
    | ty :: tys, e :: es, as =>
      match e, ty with
      | .borrow exclusive p, .ref exclusive' _ => do
        unless exclusive == exclusive' do throwError "a borrow of another kind than the parameter"
        unless atomicPlace p do
          throwError "a typed term does not cover a borrow of a computed index"
        trPlace g p (fun g p => go g tys es (.ref exclusive p :: as)) (!exclusive)
      | .borrow .., _ | _, .ref .. => throwError "a typed term does not cover this argument"
      | _, .slice exclusive _ => trSpanVar g e fun g l => do
        go g tys es (.span exclusive l (← spanAt g l).1 :: as)
      | _, _ => trAtom g e fun g a => go g tys es (.val a :: as)

/-- Bind a list of expressions to atoms, left to right, as `Typed.Atoms`. -/
partial def trAtoms (g : Env) (es : List Ex) (k : Env → Expr → TM TExp) : TM TExp :=
  go g es []
where
  go (g : Env) : List Ex → List AtomAt → TM TExp
    | [], as => do
      k g (← as.foldlM (init := mkApp (tc ``Typed.Atoms.nil) g.scope)
        fun rest a => do mkAppM ``Typed.Atoms.cons #[(← a g).1, rest])
    | e :: es, as => trAtom g e fun g a => go g es (a :: as)
end

/-- The decidability of the predicate `p` at each argument, as a function of the arguments: an
instance of its definition unfolded where `unfold?` names it, and classical where none is found. -/
def decOf (p : Expr) (unfold? : Option Name := none) : MetaM Expr := do
  forallTelescope (← inferType p) fun xs _ => do
      let prop := mkAppN p xs
      let shown ← unfold?.elim (pure prop) fun n => deltaExpand prop (· == n)
      let dec ←
        try
          synthInstance (mkApp (.const ``Decidable []) shown)
        catch _ =>
          pure (mkApp (.const ``Classical.propDecidable []) prop)
      -- `id` keeps the instance's type as the predicate's for `split` after partial evaluation
      mkLambdaFVars xs (← mkExpectedTypeHint dec (mkApp (.const ``Decidable []) prop))

/-- The constant `c` applied to its leading implicit arguments, each the local of its name, which
the parameters of a generic body are: a precondition of a generic function takes them first. -/
def appScope (c : Name) : MetaM Expr := do
  let mut e := mkConst c
  let mut ty ← inferType e
  while true do
    let .forallE name _ b bi := ty | break
    unless bi.isImplicit do
      break
    let some x := (← getLCtx).findFromUserName? name | break
    e := mkApp e x.toExpr
    ty := b.instantiate1 x.toExpr
  return e

/-- The obligation that the predicate `p`, decided by `dec`, holds of the atoms `args`, around
the term `body`. -/
def guardOn (g : Env) (p dec : Expr) (args : List (Expr → MetaM Expr)) (body : TExp) : TM TExp := do
  let ofStore (f : Expr) : MetaM Expr :=
    withLocalDeclD `s (mkApp (tc ``Typed.Store) g.scope) fun s => do
      mkLambdaFVars #[s] (mkAppN f (← args.mapM (· s)).toArray)
  return (← exp ``Typed.Exp.guard #[← ofStore p, ← ofStore dec, body.1], body.2)

mutual
/-- The typed term of a block, as `genBlock` builds its Core term. -/
partial def trBlock (g : Env) (tail : Bool) : List St → TM TExp
  | [] => atomExp g unitAtom
  | .require pre args :: rest => do
    unless (← getConstInfo pre).levelParams.isEmpty do
      throwError "a precondition with universes"
    let atomDen (a : AtomAt) (s : Expr) : MetaM Expr := do
      mkAppM ``Typed.Atom.den #[(← a g).1, s]
    let vals ←
      args.mapM fun
          | .var id _ _ => pure (atomDen (·.varAtom (g.valueLevel id)))
          | .lit s n => pure (atomDen (litAtom s n))
          | .unit => pure (atomDen unitAtom)
          | .borrow _ p => peek g p
          | _ => throwError "a typed term does not cover a precondition of an expression"
    let p ← appScope pre
    guardOn g p (← decOf p pre) vals (← trBlock g tail rest)
  | .letDecl id name ty _ (.replace p rhs) :: rest =>
    -- the old value, then the place assigned under it, as `genBlock` builds its Core term
    trPlace g p fun g p => do
      let (pl, c) ← p g
      let g' := g.bind id c
      let ((pl', _), (r, c')) := (← p g', ← trExp g' false rhs)
      unless c == c' && c == (← codeOf ty) do
        throwError "a `replace` of another type"
      let (body, d) ← trBlock g' tail rest
      letIn (some name.toString) (← exp ``Typed.Exp.read #[pl], c)
          (← exp ``Typed.Exp.seq #[← exp ``Typed.Exp.assign #[pl', r], body], d)
  | .letDecl id name _ _ (.slice x p lo hi) :: rest =>
    trSlice g x p lo hi fun g s st => do
      letIn (some name.toString) s (← trBlock (g.bindSpan id s.2 st) tail rest)
  | .letDecl id name ty _ rhs :: rest => do
    let bound ← trExp g false rhs
    let expectedWin? ←
      match ty, rhs with
      | .window _, .mk _ [_, .len (.var data _ _)] =>
        pure (some (winCode (mkNatLit 0) (← spanAt g (g.level data)).2.2))
      | .window _, .mk _ [_, .lit .usize n] =>
        pure (some (winCode (mkNatLit 0) (← natOf n)))
      | _, _ =>
        pure none
    if let some w := expectedWin? then
      unless ← isDefEq bound.2 w do
        throwError "a window of another type"
    else
      unless ty matches .slice .. || bound.2 == (← codeOf ty) do
        throwError "a `let` of another type"
    letIn (some name.toString) bound
        (← trBlock (g.addVar (some id) bound.2 (← spanTarget? g rhs)) tail rest)
  | [s] => trStmt g tail s
  | s :: rest => do
    let ((first, _), (second, d)) := (← trStmt g false s, ← trBlock g tail rest)
    return (← exp ``Typed.Exp.seq #[first, second], d)
/-- The typed term of a statement other than a `let`, as `genStmt` builds its Core term. -/
partial def trStmt (g : Env) (tail : Bool) : St → TM TExp
  | .letDecl .. | .require .. => atomExp g unitAtom
  | .assign p rhs =>
    trPlace g p fun g p => do
      let ((p, c), (r, c')) := (← p g, ← trExp g false rhs)
      unless ← isDefEq c c' do
        throwError "an assignment of another type"
      return (← exp ``Typed.Exp.assign #[p, r], tc ``Typed.Code.unit)
  | .ite c t e =>
    trAtom g c fun g c =>
      withBlockJoin g (tail || leaves t || leaves e) (t ++ e)
        (mkIte g · c (trBlock · tail t) (trBlock · tail e))
  | .ret e => do
    unless g.canRet do
      throwError "a typed term does not cover a `return` in a joined branch"
    let result := (← read).result
    trAtom g e fun g a => do
        let (a, code) ← a g
        unless code == result do
          throwError "a `return` of another type"
        let c ← mkFreshExprMVar codeTy
        return (← expOpt ``Typed.Exp.ret #[none, c, a], c)
  | .expr e => trExp g tail e
  | .brk => leaveExp g ``Typed.Exp.brk
  | .cont => leaveExp g ``Typed.Exp.cont
  | .matchEnum scrut arms => do
    -- the scrutinee is bound to a temporary, whose value the arms take apart, as `genStmt` does
    let bound ← trExp g false scrut
    let g' := g.push bound.2
    let bodies :=
      arms.flatMap fun
        | .mk _ _ _ _ b => b
    let copy :=
      tail ||
        (arms.filter fun
              | .mk _ _ _ _ b => !leaves b).length ≤
          1
    let name := (← read).declName
    let names :=
      arms.map fun
        | .mk _ _ n? _ _ => n?.map (·.eraseMacroScopes)
    let rec chain (inner : Env) (tag : Nat) : List MatchArm → TM TExp
      | [] => do
        let e ← mkFreshExprMVar codeTy
        return (← expOpt ``Typed.Exp.armsNil #[none, none, e, ← g'.var g.depth], e)
      | .mk _ id _ _ body :: rest => do
        let (con, d) ← ctorRecord name scrut.ty tag names
        let ((first, e), (later, e')) :=
          (← trBlock (inner.bind id d) tail body, ← chain inner (tag + 1) rest)
        let e ← joinCodes e e' "arms of a `match`"
        return (← exp ``Typed.Exp.armsCons #[← g'.var g.depth, con, first, later], e)
    letIn none bound (← withBlockJoin g' copy bodies (chain · 0 arms))
  | loop@(.loop _ _ s lo (.minLit e _ n) _ _) =>
    -- the bound `e` is read once before the loop, which runs to `n` and leaves at `e`
    trAtom g lo fun g lo =>
      withTemp g e fun g' l => trLoop g' loop { lo, hi := litAtom s n, stop? := some (·.varAtom l) }
  | loop@(.loop _ _ _ lo hi _ _) =>
    trAtom g lo fun g lo => trAtom g hi fun g hi => trLoop g loop { lo, hi }
/-- The typed term of a loop with the bounds `bounds`. -/
partial def trLoop (g : Env) (loop : St) (bounds : LoopBounds) : TM TExp := do
  let .loop id name s _ _ limit body := loop | throwError "not a loop"
  let gb := { g.bind id (scalarCode s) with canBrk := true }
  let (b, _) ← trBlock gb true body
  let b ←
    match bounds.stop? with
    | none =>
      pure b
    | some stop =>
      let boolCode := scalarCode Core.Scalar.bool
      let test :=
        (←
            exp ``Typed.Exp.bin
                #[toExpr Core.BinOp.le, toExpr s, (← stop gb).1, (← gb.varAtom g.depth).1],
          boolCode)
      let leave ←
        ite (gb.push boolCode) true (·.varAtom gb.depth) (leaveExp · ``Typed.Exp.brk)
            (atomExp · unitAtom)
      exp ``Typed.Exp.seq #[(← letIn none test leave).1, b]
  let head ←
    mkAppM ``Typed.LoopHead.mk
        #[toExpr s, (← bounds.lo g).1, (← bounds.hi g).1, ← natOf limit, mkStrLit name.toString,
          toExpr (hasReturn body), toExpr (← callsWorld body)]
  return (← exp ``Typed.Exp.loop #[head, ← varsOf g (assignedIn body), b], tc ``Typed.Code.unit)
end

/-- The definitions that the partial evaluation of a denotation unfolds. -/
def unfoldNames : Array Name :=
  #[``Typed.normalForm, ``Typed.Fun.collect, ``Typed.Fun.apply, ``Typed.Exp.den, ``Typed.entryStore,
    ``Typed.entryScope, ``Typed.exitK, ``Typed.Store.revOnto, ``Typed.Store.unrevK, ``Typed.Out,
    ``Typed.Param.codes, ``Typed.Param.code, ``Typed.Param.finals, ``Typed.Param.cellCodes,
    ``Typed.Fun, ``Typed.Param.targetCodes, ``Typed.Param.cellsOf, ``Typed.Param.targetsOf,
    ``Typed.Param.finalsOf, ``Typed.Code.ref, ``Typed.Args.storeK, ``Typed.Args.writeK,
    ``Typed.Out.result, ``Typed.Out.finals, ``Typed.OutFx, ``Typed.OutFx.mk, ``Typed.Store.cells,
    ``Typed.Kont.body, ``Typed.Kont.under, ``Typed.Kont.withNext, ``Typed.Kont.join,
    ``Typed.Kont.loop, ``Typed.Tuple, ``Typed.Tuple.ofStore, ``Typed.Tuple.toStore, ``Typed.retCode,
    ``Typed.retStep, ``Typed.afterLoop, ``Typed.normalFormFx, ``Typed.Carried, ``Typed.Carried.mk,
    ``Typed.Carried.val, ``Typed.Carried.world, ``Typed.joinThen, ``Typed.Code.val, ``Typed.joinVal,
    ``Typed.joinRet, ``Typed.joinLeave, ``Typed.joinNext, ``Typed.unK, ``Typed.afterJoin,
    ``Typed.Code.empty, ``Core.Scalar.counter, ``Typed.Atom.den, ``Typed.Var.get, ``Typed.Var.set,
    ``Typed.Vars.pick, ``Typed.Vars.unpick, ``Typed.binK, ``Typed.checkedK, ``Typed.checkedResult,
    ``Typed.bindName, ``Typed.ofNat, ``Typed.Store, ``Typed.Code.unit, ``Core.Scalar.code,
    ``Core.Scalar.lean, ``Typed.binResult, ``Typed.unResult, ``List.reverseAux, ``Typed.Code.arr,
    ``Typed.Code.fields, ``Typed.Build, ``Typed.Build.apply, ``Typed.Atoms.store,
    ``Typed.Place.getK, ``Typed.Place.setK, ``Typed.Fields.get, ``Typed.Fields.setK,
    ``Typed.Fun.via, ``Typed.Field.totalK, ``Typed.Field.partialK, ``Typed.Shape.totalK,
    ``Typed.Shape.partialK, ``Typed.Code.slice, ``Typed.Code.span, ``Typed.Param.bySlice,
    ``Typed.Param.byRef, ``Typed.Code.window, ``Typed.Field.window, ``Typed.Shape.window,
    ``Millipede.Window.recastK, ``Typed.Args.disjointOk, ``Typed.Args.isBorrow2,
    ``Typed.Args.borrow2Paths, ``Typed.Place.path, ``Typed.Place.static, ``Typed.Args.static,
    ``Typed.Args.countExcl2, ``Typed.Args.withDisjoint, ``Core.Path.disjoint, ``List.isPrefixOf,
    ``List.length, ``Typed.Var.idx]

/-- First constant in `Millipede.Typed` appearing in `e`, if any. -/
def typedConst? (e : Expr) : Option Expr :=
  e.find? fun
    | .const n _ => (`Millipede.Typed).isPrefixOf n
    | _ => false

/-- Cached `SimpTheorems` for `partialEval`. -/
initialize unfoldThmsRef : IO.Ref (Option SimpTheorems) ←
  IO.mkRef none

/-- Partially evaluate `e` by unfolding the denotation, without `zeta`, so that each `let` of the
denotation stays a `let`. -/
def partialEval (e : Expr) : MetaM Expr := do
  let thms ←
    match ← unfoldThmsRef.get with
    | some thms =>
      pure thms
    | none =>
      let thms ← unfoldNames.foldlM (init := {}) SimpTheorems.addDeclToUnfold
      unfoldThmsRef.set (some thms)
      pure thms
  let config : Simp.Config :=
    { zeta := false, beta := true, proj := true, iota := true, eta := true, instances := true }
  let ctx ←
    Simp.mkContext config (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  -- the denotation of a long body nests as deep as the body is long
  withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth 100000 }) do
      let e := (← dsimp e ctx).1
      if (typedConst? e).isNone then
        return e
      -- `dsimp` does not enter proofs, and the proof of ghost data that an update keeps projects
      -- the structure from the store, so the structure under such a projection is evaluated too
      Meta.transform e (pre := fun x => do
          let .const f _ := x.getAppFn | return .continue
          let some info ← getProjectionFnInfo? f | return .continue
          let args := x.getAppArgs
          unless args.size == info.numParams + 1 && (typedConst? args.back!).isSome do
            return .continue
          return .visit (mkAppN x.getAppFn (args.set! info.numParams (← dsimp args.back! ctx).1)))

/-- The typed term of a function's body and what its theorem names: the parameters, first
parameter first, the code of the result, the callees, the term, and for each callee the number of
its premise and the proof of its agreement from that premise, each a function of the values of the
parameters; the number of parameters, and whether the function is effectful. This is data. -/
structure Body where
  /-- `List Typed.Param` expression for the function's parameters -/
  params : Expr
  /-- `Typed.Code` expression for the return type -/
  result : Expr
  /-- `List Typed.Callee` expression for the body's callees -/
  callees : Expr
  /-- translated `Typed.Exp` term for the body -/
  term : Expr
  /-- pairs `(premiseIdx, agreeProof)` linking each callee to its `DenoteEq` premise -/
  agrees : List (Nat × Expr)
  /-- number of value/reference/slice parameters -/
  arity : Nat
  /-- whether the function is effectful -/
  fx : Bool
  /-- number of generic parameters abstracted over the expressions above -/
  generics : Nat := 0

/-- What a body's theorem names, at the values `xs` of its generic parameters, what they fit and
its parameters. -/
def Body.at (b : Body) (xs : Array Expr) : Body :=
  { b with
    params := b.params.beta xs, result := b.result.beta xs, callees := b.callees.beta xs,
    term := b.term.beta xs, agrees := b.agrees.map fun (i, a) => (i, a.beta xs) }

/-- Build `Typed.normalForm` or `Typed.normalFormFx` applied to `b` at `ctx`, `w`, and `store`. -/
def Body.mkNormalForm (b : Body) (ctx w store : Expr) : MetaM Expr :=
  if b.fx then mkAppM ``Typed.normalFormFx #[b.params, b.term, ctx, w, store]
  else mkAppM ``Typed.normalForm #[ctx, w, b.params, b.term, store]

/-- The code of the target cell of a parameter of type `ty` whose value is `x`, which the body
reads and writes: a reference's target, and the array of a slice's elements. -/
def targetOf (ty : MTy) (x : Expr) : MetaM (Option Expr) :=
  match ty with
  | .ref _ (.window _) => do
    let (lo, hi) := (← mkAppM ``Millipede.Window.lo #[x], ← mkAppM ``Millipede.Window.hi #[x])
    return some (winCode lo hi)
  | .ref _ target => return some (← codeOf target)
  | .slice _ elem =>
    return some (mkApp2 (tc ``Typed.Code.arr) (← codeOf elem) (← mkAppM ``Millipede.Slice.len #[x]))
  | _ => return none

/-- Run `k` under a local for the value of each of the parameters `params`, named as they are, of
the type of the values of its code, with their `Typed.Param`s: a slice enters its body as the
array of its elements, and a reader's window, between 0 and the length of its slice, as the
window between its own bounds. -/
def withParams {α : Type} (params : List (Name × MTy)) (k : Array Expr → Array Expr → MetaM α) :
    MetaM α :=
  go params #[] #[]
where go : List (Name × MTy) → Array Expr → Array Expr → MetaM α
    | [], xs, ps => k xs ps
    | (n, ty) :: rest, xs, ps => do
      let p ←
        match ty with
        | .ref e (.window d) =>
          let some i := params.findIdx? (·.1 == d) | throwError "a reader without its slice"
          let some x := xs[i]? | throwError "a reader before its slice"
          pure
              (mkApp2 (tc ``Typed.Param.byRef) (toExpr e)
                (winCode (mkNatLit 0) (← mkAppM ``Millipede.Slice.len #[x])))
        | _ =>
          paramOf ty
      let t ← partialEval (mkApp (tc ``Typed.Code.lean) (mkApp (tc ``Typed.Param.code) p))
      withLocalDeclD n t fun x => do
          let mkEnter (fn : Name) :=
            withLocalDeclD `v t fun v => do
              mkLambdaFVars #[v] (← mkAppM fn #[x])
          let p ←
            match ty, ← targetOf ty x with
            | .slice e elem, some inner =>
              pure
                  (mkApp4 (tc ``Typed.Param.slice) (toExpr e) (← codeOf elem) inner
                    (← mkEnter ``Millipede.Slice.toVector))
            | .ref e (.window _), some inner =>
              pure
                  (mkApp4 (tc ``Typed.Param.ref) (toExpr e) (mkApp (tc ``Typed.Param.code) p) inner
                    (← mkEnter ``Millipede.Window.start))
            | _, _ =>
              pure p
          go rest (xs.push x) (ps.push p)

/-- What a body's typed term is written from: the unique ids, names and types of its parameters, its
result's type, its statements, its callees without effects in the order of the premises of its
`DenoteEq`, its precondition when it has a `requires` clause, and whether it is effectful.
This is data. -/
structure Source where
  /-- Lean declaration name of the function being translated -/
  name : Name
  /-- parameter `(uniqueId, name, type)` triples in declaration order -/
  params : List (Nat × Name × MTy)
  /-- return type of the function -/
  result : MTy
  /-- statement list comprising the function body -/
  body : List St
  /-- pure callees and generic instances ordered to match `DenoteEq` premises -/
  callees : List Premise
  /-- optional declaration name of the function's `Pre` predicate -/
  pre? : Option Name := none
  /-- whether the function is effectful -/
  fx : Bool := false
  /-- generic type and size parameters in declaration order -/
  generic : List (Name × Core.GenericParam) := []

/-- Run `k` under a local for each generic parameter of `generic`, a type with its `Data` or a
size, and then for what an instance's arguments fit, as `forallGeneric` binds them. -/
def withGenerics {α : Type} (generic : List (Name × Core.GenericParam)) (k : Array Expr → MetaM α) :
    MetaM α :=
  go generic #[] #[]
where go : List (Name × Core.GenericParam) → Array Expr → Array (Name × Expr) → MetaM α
    | [], vs, fits =>
      fits.toList.foldr (fun (n, t) acc hs => withLocalDeclD n t fun h => acc (hs.push h))
        (fun hs => k (vs ++ hs)) #[]
    | (name, .type _) :: rest, vs, fits =>
      withLocalDecl name .implicit (mkSort Level.one) fun t =>
        withLocalDecl (name.appendAfter "_data") .instImplicit (mkApp (tc ``Millipede.Data) t)
          fun i => do
          go rest (vs.push t |>.push i) (fits ++ (← typeParamHyps name t i))
    | (name, .size _) :: rest, vs, fits =>
      withLocalDecl name .implicit (tc ``Nat) fun n => do
        let fit ← mkAppM ``LT.lt #[n, mkNatLit (2 ^ 32)]
        go rest (vs.push n) (fits.push (name.appendAfter "_fits", fit))

/-- Assign the callee list metavariable and each entry's `List.Mem` proof metavariable. -/
def assignCalleeMems (calleeTy list : Expr) (entries : Array Entry) : MetaM Unit := do
  let all := entries.toList.map (·.callee)
  let tails :=
    (all.foldr (fun c acc => listCons calleeTy c acc.head! :: acc) [listNil calleeTy]).toArray
  list.mvarId!.assign tails[0]!
  for (e, i) in entries.toList.zipIdx do
    let mut mem := mkApp3 (.const ``List.Mem.head [Level.one]) calleeTy e.callee tails[i + 1]!
    for j in (List.range i).reverse do
      mem := mkApp5 (.const ``List.Mem.tail [Level.one]) calleeTy e.callee all[j]! tails[j + 1]! mem
    e.mem.mvarId!.assign mem

/-- The typed term of a body. -/
def translate (src : Source) : MetaM Body := do
  let { params, result, body, callees, pre?, fx, generic, .. } := src
  withGenerics generic fun gs =>
      withParams (params.map (·.2)) fun xs ps => do
        let params := params.map fun (id, _, ty) => (id, ty)
        let (calleeTy, resultCode) := (tc ``Typed.Callee, ← codeOf result)
        let list ← mkFreshExprMVar (← mkAppM ``List #[calleeTy])
        let ctx : Ctx :=
          { callees := list, result := resultCode, declName := src.name ++ `case,
            premises := callees, entries := ← IO.mkRef #[] }
        -- the target cells of reference and slice parameters at levels 0.., then the parameter cells
        let mut g : Env := { scopes := #[codeNil] }
        for ((id, ty), x) in params.zip xs.toList do
          if let some target← targetOf ty x then
            g :=
              { g.push target with
                targets := g.targets.insert id (g.depth, ty matches .ref true _ | .slice true _) }
        for (id, ty) in params do
          let level := (g.targets.get? id).elim 0 (·.1)
          g ←
            match ty with
            | .ref ex _ =>
              let code := mkApp3 (tc ``Typed.Code.ref) (toExpr ex) (mkNatLit level) g.codes[level]!
              pure (g.bind id code)
            | .slice ex elem =>
              let st := SpanTarget.root level g.codes[level]!
              let code := mkApp3 (tc ``Typed.Code.span) (toExpr ex) st.path (← codeOf elem)
              pure (g.bindSpan id code st)
            | _ =>
              pure (g.bind id (← codeOf ty))
        let (term, c) ←
          (do
                  let b ← trBlock g true body
                  let some pre := pre? | pure b
                  let p ← appScope pre
                  guardOn g p (← decOf p pre) (xs.toList.map fun x _ => pure x) b).run
              ctx
        discard <| joinCodes c resultCode "body and the result"
        let entries ← ctx.entries.get
        assignCalleeMems calleeTy list entries
        let term ← instantiateMVars term
        for m in ← getMVars term do
          m.assign (tc ``Typed.Code.unit)
        let abs (e : Expr) := do
          mkLambdaFVars (gs ++ xs) (← instantiateMVars e)
        return { params := ← abs (← mkListLit (tc ``Typed.Param) ps.toList),
                 result := ← abs resultCode, callees := ← abs list, term := ← abs term,
                 agrees := ← entries.toList.mapM fun e => return (e.premise, ← abs e.agree),
                 arity := xs.size, fx, generics := gs.size }

/-- `e` with each `let y := named n x` written `let n := x`, and each `named n (fun x => b)`, the
body of a loop, written `fun n => b`. -/
partial def dropNamed (e : Expr) : Expr :=
  e.replace fun
    | .letE _ t v b nd =>
      match v.getAppFnArgs with
      | (``Typed.named, #[_, .lit (.strVal n), x]) =>
        some (.letE (.mkSimple n) (dropNamed t) (dropNamed x) (dropNamed b) nd)
      | _ => none
    | e =>
      match e.getAppFnArgs with
      | (``Typed.named, #[_, .lit (.strVal n), .lam _ t b bi]) =>
        some (.lam (.mkSimple n) (dropNamed t) (dropNamed b) bi)
      | _ => none

/-- The raw literal of a `Nat` numeral `OfNat.ofNat n`. -/
def rawNat? (e : Expr) : Option Expr :=
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[.const ``Nat [], l@(.lit (.natVal _)), _]) => some l
  | _ => none

/-- `e` with each numeral of another type written over a raw literal, as the elaborator writes
it, where `dsimp` wrote a `Nat` numeral, and each size of a generic body written as itself. -/
def rawNumerals (e : Expr) : Expr :=
  e.replace fun e =>
    match e.getAppFnArgs with
    | (``OfNat.ofNat, #[.const ``Nat [], n@(.fvar _), _]) => some n
    | (``OfNat.ofNat, #[ty, n, inst]) =>
      rawNat? n |>.map fun l => mkApp3 e.getAppFn ty l (inst.replace rawNat?)
    | _ => none

/-- `e` with its first binders named `names`. -/
def nameBinders : List Name → Expr → Expr
  | n :: ns, .lam _ t b bi => .lam n t (nameBinders ns b) bi
  | n :: ns, .forallE _ t b bi => .forallE n t (nameBinders ns b) bi
  | _, e => e

/-- `e` with each `@inferInstance α i` written `i`, as the elaborator writes an instance. -/
def dropInferInstance (e : Expr) : Expr :=
  e.replace fun e =>
    match e.getAppFnArgs with
    | (``inferInstance, #[_, i]) => some i
    | _ => none

/-- The store of the values `xs` of the parameters, first parameter first. -/
def storeOf (xs : Array Expr) : MetaM Expr :=
  xs.foldrM (init := tc ``Unit.unit) fun x acc => mkAppM ``Prod.mk #[x, acc]

/-- The proof of `Typed.Param.Enters params xs` at the store `xs` of the values of the
parameters: each conjunct is an equation that holds by definition. -/
partial def entersProof (params xs : Expr) : MetaM Expr :=
  go (mkApp2 (tc ``Typed.Param.Enters) params xs)
where go (p : Expr) : MetaM Expr := do
    let p ← whnfD p
    match p.getAppFnArgs with
    | (``And, #[a, c]) =>
      mkAppM ``And.intro #[← go a, ← go c]
    | (``Eq, #[_, l, _]) =>
      mkEqRefl l
    | (``True, #[]) =>
      return mkConst ``True.intro
    | _ =>
      throwError "a parameter does not enter a body by definition: {p}"

/-- The normal form of a typed body, its type and its value over the parameters `names`: the
denotation partially evaluated at the values of the parameters, which mentions nothing of the
typed terms. The normal form of an effectful body takes the context of a run and the world first,
and that of any other body mentions neither. -/
def normalForm (b : Body) (names : List Name) : Elab.Term.TermElabM (Expr × Expr) := do
  lambdaBoundedTelescope b.term (b.generics + b.arity) fun ys _ => do
      let (b, xs) := (b.at ys, ys[b.generics:].toArray)
      let gs ←
        ys[:b.generics].toArray.filterM fun y => return (← y.fvarId!.getBinderInfo).isImplicit
      let names := (← gs.mapM (·.fvarId!.getUserName)).toList ++ names
      let store ← storeOf xs
      withLocalDeclD `__mp_ctx (tc ``Core.Ctx) fun ctx =>
          withLocalDeclD `__mp_world (tc ``World) fun w => do
            let value ← b.mkNormalForm ctx w store
            let type ← partialEval (← inferType value)
            let annotated ← LoopClause.annotate (gs ++ xs) names (← partialEval value)
            let value := rawNumerals (← Branch.label (dropNamed annotated))
            let (value, type, names) ←
              if b.fx then
                pure
                    (dropInferInstance (← mkLambdaFVars (#[ctx, w] ++ xs) value),
                      ← mkForallFVars (#[ctx, w] ++ xs) type, [`__mp_ctx, `__mp_world] ++ names)
              else
                if value.containsFVar ctx.fvarId! || value.containsFVar w.fvarId! then
                  throwError "the normal form of a body without effects reads the world"
                if
                    ys[:b.generics].toArray.any fun y =>
                      !gs.contains y && value.containsFVar y.fvarId! then
                  throwError "the normal form of a generic body names the `Data` of a type"
                pure (← mkLambdaFVars (gs ++ xs) value, ← mkForallFVars (gs ++ xs) type, names)
            let (value, type) := (nameBinders names value, nameBinders names type)
            for e in [value, type] do
              if let some c := typedConst? e then
                throwError "the partial evaluation left {c}"
            return (type, value)

/-- The proof of `f.DenoteEq`, whose statement is `stmt`: `Typed.Exp.agrees` at the typed term
and at the values of the parameters, in the setting of the statement's width, environment and
oracle and with its premises, the callees' agreements, as the callees' agreement. The Core term the
statement names, a generic function's instance at its parameters, is the erasure, and the normal
form the denotation, by definition. -/
def denoteProof (b : Body) (stmt : Expr) : MetaM Expr :=
  forallTelescope stmt fun hs concl => do
    let g := b.generics
    let ctx := mkApp3 (tc ``Core.Ctx.mk) hs[g]! hs[g + 1]! hs[g + 2]!
    let (hyps, core) := (hs[g + 3:].toArray, concl.appArg!.appArg!)
    let proof ←
      forallBoundedTelescope (← whnfD concl) (some (b.arity + 2)) fun ys _ => do
          let (xs, world, defined) := (ys[:b.arity].toArray, ys[b.arity]!, ys[b.arity + 1]!)
          let b := b.at (hs[:g].toArray ++ xs)
          let agree ←
            b.agrees.foldrM (init := tc ``True.intro) fun (i, a) acc => do
                mkAppM ``And.intro #[a.beta #[(← inferType hyps[i]!).appArg!, hyps[i]!], acc]
          let setting := mkApp3 (tc `Millipede.Typed.Setting.mk) b.callees ctx agree
          let erases :=
            mkAppN (tc `Millipede.Typed.Erases.mk)
              #[b.callees, b.result, core, b.params, b.term,
                ← mkEqRefl (mkApp (tc ``Core.Fn.body) core),
                ← mkEqRefl (mkApp (tc ``Core.Sig.params) (mkApp (tc ``Core.Fn.sig) core)),
                ← wfProof (g > 0) b.params, ← reflTrue]
          let store ← storeOf xs
          let falseArg ←
            if b.fx then
              pure #[]
            else
              pure #[← mkEqRefl (toExpr false)]
          let nfApp ← b.mkNormalForm ctx world store
          let defTy ← whnf (← inferType defined)
          let head := if b.fx then `Millipede.Typed.Exp.agreesFx else `Millipede.Typed.Exp.agrees
          let baseArgs :=
            #[b.callees, b.result, setting, b.params, b.term, core, erases] ++ falseArg ++
              #[store, ← entersProof b.params store, world]
          if let some (_, isSomeLhs, _) := defTy.eq? then
            if isSomeLhs.isAppOfArity ``Option.isSome 2 then
              let nfArg := isSomeLhs.appArg!
              -- Equate `Typed.normalForm` and `f` directly before `Option.isSome` / `Option.map`
              -- so kernel `whnf` compares `Loop.seq` / `Loop.run` arguments instead of unrolling.
              let hNorm ← mkExpectedTypeHint (← mkEqRefl nfApp) (← mkEq nfApp nfArg)
              let nfTy ← inferType nfApp
              let defined' ←
                withLocalDeclD `x nfTy fun x => do
                    let motive ←
                      mkLambdaFVars #[x] (← mkEq (← mkAppM ``Option.isSome #[x]) (toExpr true))
                    mkEqNDRec motive defined (← mkEqSymm hNorm)
              let agreesProof := mkAppN (tc head) (baseArgs ++ #[defined'])
              if let some (_, meaningLhs, mapRhs) := (← inferType agreesProof).eq? then
                let callFn := mapRhs.appFn!.appArg!
                let outProof ←
                  withLocalDeclD `x nfTy fun x => do
                      let rhs ← mkAppM ``Option.map #[callFn, x]
                      mkEqNDRec (← mkLambdaFVars #[x] (← mkEq meaningLhs rhs)) agreesProof hNorm
                return ← mkLambdaFVars ys outProof
          mkLambdaFVars ys (mkAppN (tc head) (baseArgs ++ #[defined]))
    mkLambdaFVars hs proof

end Millipede.Meta.Translate
