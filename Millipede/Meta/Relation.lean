module

public import Millipede.Meta.Slice
public import Millipede.Meta.Registry
public import Millipede.Meta.Guard
public meta import Millipede.Meta.Slice
public meta import Millipede.Meta.Registry

/-!
# The checks of guarded places

A place is lent when a function reaches it through an `&mut` parameter. A lent place of a guarded
type changes only in the ways its guard declares, so the checks of a body refuse every other write
to it. A place inside a place of a type with operations, such as the word inside a `Mono`, is never
written, and a place that holds guarded data is never written whole. An assignment to a place of
an enum with a transition relation becomes a `require` of the relation between the old value and
the new one, followed by the assignment, so the normal form tests the relation and `f.spec`
carries it as an obligation. A frozen field is written freely, but the function then publishes
that it writes a frozen field. A place that holds guarded data is lent only to a function that
publishes `keeps` for it, or that writes a frozen field, which its caller then does too.

A function's own locals are not lent places, and it builds them as it likes, since a value reaches
a lent place only through a write that these checks see.

`guardedAssign?` checks an assignment as the checker of a body meets it, and `scanGuarded` checks
the typed body after it, for the borrows, `replace`s and slices that the assignment check does
not see, and finds whether the function writes a frozen field. `keepsStatement` states the
theorem `f.keeps`, which an effectful function publishes when it has a normal form, and a generic
one when it calls no extern.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Term Meta

/-- How the places of a type change, as the guards in scope declare. This is data. -/
inductive GuardKind where
  /-- the type is not guarded and holds no guarded data -/
  | free
  /-- the type is not guarded but holds guarded data, which needs a guard of its own -/
  | holds
  /-- the type changes only through the operations its guard lists -/
  | leaf
  /-- the type is an enum whose places move along the transition relation `step` -/
  | transitions (step : Name)
  /-- the type is a structure or an array guarded field by field or element by element -/
  | derived
  deriving Inhabited, BEq

/-- The Lean type of a structure, an enum or an array of them, the types that a guard may cover. -/
partial def MTy.guardType? : MTy → Option Expr
  | .struct head _ | .enum head _ => some head.type
  | .arr elem n => (elem.guardType?).map fun e => mkApp2 (mkConst ``Millipede.Arr) e (mkNatLit n)
  | _ => none

/-- An instance of the class `cls` for the type `ty`, when one is in scope. -/
def instanceOf? (cls : Name) (args : Array Expr) : MetaM (Option Expr) := do
  try
    synthInstance? (mkAppN (mkConst cls) args)
  catch _ =>
    pure none

/-- The transition relation of the enum `ty`, a constant, when it has one. -/
def transitionStep? (ty : Expr) : MetaM (Option Name) := do
  let some inst ← instanceOf? ``Millipede.Guard.Transitions #[ty] | return none
  let step ← whnfR (mkApp2 (mkConst ``Millipede.Guard.Transitions.step) ty inst)
  let step ←
    if step.isConst then
      pure step
    else
      whnf step
  return step.constName?

mutual
/-- How the places of the type `ty` change. -/
partial def guardKind (ty : MTy) : MetaM GuardKind := do
  let some e := ty.guardType? | return if ← holdsGuarded ty then .holds else .free
  if (← instanceOf? ``Millipede.Guarded #[e]).isNone then
    return if ← holdsGuarded ty then .holds else .free
  if let some step← transitionStep? e then
    return .transitions step
  if (← instanceOf? ``Millipede.Guard.Leaf #[e]).isSome then
    return .leaf
  return .derived
  /-- Whether a part of a value of type `ty` is guarded. -/
  partial def holdsGuarded (ty : MTy) : MetaM Bool := do
    let parts : List MTy :=
      match ty with
      | .struct _ fields => fields.map (·.2)
      | .enum _ ctors => ctors.filterMap (·.2)
      | .arr elem _ => [elem]
      | .pair a b | .result a b => [a, b]
      | _ => []
    parts.anyM fun t => return (← guardKind t) != .free
end

/-- Whether the field `field` of the structure `σ` is frozen. -/
def isFrozenField (σ : Expr) (field : Name) : MetaM Bool :=
  return (← instanceOf? ``Millipede.Guard.Frozen #[σ, mkStrLit field.toString]).isSome

/-- How a place is written. This is data. -/
inductive WriteKind where
  /-- a place the guards say nothing of -/
  | free
  /-- a frozen field or a place inside one -/
  | frozen
  /-- a place of an enum with the transition relation `step` -/
  | transitions (step : Name)
  /-- a place that holds guarded data, written only by its own guard's means -/
  | guarded
  /-- a place inside a place that changes only by its operations, never written -/
  | inside (why : MessageData)

/-- The place `p` as the source writes it. -/
def placeText : Pl → String
  | .var _ name _ => name.toString
  | .field base _ fname _ => s!"{placeText base}.{fname}"
  | .index base _ _ => s!"{placeText base}[…]"
  | .deref base _ => placeText base

/-- The places from the target of the reference `p` is reached through to `p` itself, when `p` is
reached through a reference, or none for a place of a local. -/
def lentChain : Pl → Option (List Pl)
  | p@(.deref ..) => some [p]
  | .var .. => none
  | p@(.field base ..) | p@(.index base ..) => (lentChain base).map (· ++ [p])

/-- How the place `p` is written, when it is lent. -/
def writeKind (p : Pl) : MetaM WriteKind := do
  let some chain := lentChain p | return .free
  let mut frozen := false
  for (q, next) in chain.zip chain.tail do
    if (← guardKind q.ty) matches .leaf | .transitions _ then
      return .inside
          m!"`{placeText p}` lies inside `{placeText q}` of type {q.ty.display}, \
        which changes only through the operations its guard lists"
    if let (.field _ _ fname _, some σ) := (next, q.ty.guardType?) then
      if ← isFrozenField σ fname then
        frozen := true
  if frozen then
    return .frozen
  match ← guardKind p.ty with
  | .free =>
    return .free
  | .transitions step =>
    return .transitions step
  | _ =>
    return .guarded

/-- Check an assignment `p := e` to a lent place that a guard covers: refuse it, or, for an enum
with a transition relation, give the statements that test the relation and assign. Any other
assignment is left to the checker. `refuse` is the checker's refusal of a place that is read
only. -/
def guardedAssign? (k : SliceChecker) (refuse : Term → SliceM Unit) (stx : Syntax) :
    SliceM (Option (List St)) := do
  let (p, e) ← match stx with
    | `(doElem| $x:ident := $e) => pure (⟨x.raw⟩, e)
    | `(doElem| $p:term := $e) => pure (p, e)
    | _ => return none
  let place ← k.place p
  match ← writeKind place with
  | .free | .frozen => return none
  | .inside why => throwErrorAt p why
  | .guarded => throwErrorAt p "`{placeText place}` holds guarded data, so it is never written \
      whole; its guarded parts change only by their guards' means"
  | .transitions step =>
    refuse p
    unless (k.var? place.root.1).any (·.mutable) do return none
    let new ← k.expr e (some place.ty)
    let (oldId, newId) := (← modifyGet fun n => (n, n + 1), ← modifyGet fun n => (n, n + 1))
    let old := Name.mkSimple s!"__mp_old{oldId}"
    let next := Name.mkSimple s!"__mp_new{newId}"
    return some [.letDecl oldId old place.ty false (.read place),
      .letDecl newId next place.ty false new,
      .require step [.var oldId old place.ty, .var newId next place.ty],
      .assign place (.var newId next place.ty)]

/-! ## The typed body -/

/-- What the scan of a body finds. This is data. -/
structure GuardScan where
  /-- whether the body writes a frozen field, directly or through a callee -/
  writesFrozen : Bool := false

/-- Lend the place `p` to the function `fn` by `&mut`: refuse it when the place lies inside a
guarded place or holds guarded data that `fn` publishes no relation for. -/
def lendTo (fn : Name) (p : Pl) : StateT GuardScan MetaM Unit := do
  match ← writeKind p with
  | .free =>
    pure ()
  | .frozen =>
    modify ({ · with writesFrozen := true })
  | .inside why =>
    throwError "{why}, so it is not lent by `&mut`"
  | .guarded | .transitions _ =>
    let env ← getEnv
    let some decl := findFn? env fn | throwError "`{fn}` is not a Millipede function"
    if decl.writesFrozen then
      modify ({ · with writesFrozen := true })
    else
      let pendingKeeps :=
        (pendingProofsExt.getState env).contains fn &&
          (findLocal? env fn).any (·.hasKeeps)
      unless env.contains (fn ++ `keeps) || pendingKeeps do
        throwError "`{placeText p}` holds guarded data, but `{fn}` publishes no relation for it: \
        it is not one of the operations of the guard of {p.ty.display}, and its declaration \
        has no `keeps`"

mutual
/-- Scan an expression for the places it lends, cuts exclusive slices of or replaces. -/
partial def scanExpr (e : Ex) : StateT GuardScan MetaM Unit := do
  match e with
  | .call fn _ _ args _ =>
    for a in args do
      if let .borrow true p := a then lendTo fn p else scanExpr a
  | .replace p rhs =>
    match ← writeKind p with
    | .free => scanExpr rhs
    | .frozen => modify ({ · with writesFrozen := true }); scanExpr rhs
    | .inside why => throwError why
    | _ => throwError "`{placeText p}` holds guarded data, so `replace` does not write it"
  | .slice true p lo hi =>
    if (lentChain p).isSome && (← holdsGuarded p.ty) then
      throwError "`{placeText p}` holds guarded data, so no exclusive slice of it is cut"
    scanExpr lo; scanExpr hi
  | .bin _ _ a b | .checked _ _ a b | .and a b | .or a b | .elem a b _ => scanExpr a; scanExpr b
  | .un _ _ _ a | .minLit a .. | .proj a .. | .ctor _ _ _ a => scanExpr a
  | .ite c a b _ => scanExpr c; scanExpr a; scanExpr b
  | .mk _ args => args.forM scanExpr
  | _ => pure ()

/-- Scan a block. An assignment to a place of an enum with a transition relation must follow the
`require` of the relation that `guardedAssign?` puts before it. -/
partial def scanBlock (b : List St) : StateT GuardScan MetaM Unit := do
  let mut prev : Option St := none
  for st in b do
    match st with
    | .assign p rhs =>
      match ← writeKind p with
      | .free => pure ()
      | .frozen => modify ({ · with writesFrozen := true })
      | .transitions step =>
        let tested := match prev with
          | some (.require s _) => s == step
          | _ => false
        unless tested do
          throwError "`{placeText p}` moves along a transition relation, which its assignment tests"
      | .inside why => throwError why
      | .guarded => throwError "`{placeText p}` holds guarded data, so it is never written whole"
      scanExpr rhs
    | .letDecl _ _ _ _ rhs | .expr rhs | .ret rhs => scanExpr rhs
    | .ite c t e => scanExpr c; scanBlock t; scanBlock e
    | .loop _ _ _ lo hi _ body => scanExpr lo; scanExpr hi; scanBlock body
    | .matchEnum scrut arms =>
      scanExpr scrut
      for arm in arms do
        let .mk _ _ _ _ body := arm
        scanBlock body
    | .require _ args => args.forM scanExpr
    | .brk | .cont => pure ()
    prev := some st
end

/-- Scan the typed body of a function for the writes the guards refuse, and find whether it
writes a frozen field. -/
def scanGuarded (body : List St) : MetaM GuardScan := do
  let ((), scan) ← (scanBlock body).run {}
  return scan

/-! ## The statement of `keeps` -/

/-- The final values of a function's `&mut` parameters that are guarded, each with its position
among the final values and its parameter's name. -/
def guardedFinals (params : List (Name × MTy)) : MetaM (List (Nat × Name)) := do
  let finals := finalsOf params
  let indexed := finals.zipIdx
  indexed.filterMapM fun ((x, ty), k) => do
      if ty matches .final .. then
        return none
      match ← guardKind ty with
      | .free | .holds =>
        return none
      | _ =>
        return some (k, x)

/-- Whether a function publishes `keeps`: it writes no frozen field, has a normal form, and is lent
a guarded place. An effectful function has one when it is not generic and states its trace
contract, which `mp def` gives it as `ensures True` when it states none. -/
def publishesKeeps (decl : FnDecl) : MetaM Bool := do
  if decl.writesFrozen || (decl.effectful && !decl.hasEnsures) then
    return false
  return !(← guardedFinals decl.params).isEmpty

/-- The relation `Guarded.rel x x'` between the first and final values of each guarded place lent
to `decl`, a conjunction over the parameters `xs` and the final values that `part k` gives. -/
def keepsRels (decl : FnDecl) (xs : Array Expr) (part : Nat → MetaM Expr) : MetaM Expr := do
  let rels ←
    (← guardedFinals decl.params).mapM fun (k, x) => do
        let some (_, i) := (decl.params.map (·.1)).zipIdx.find? (·.1 == x)
          | throwError "`mp` lost the parameter `{x}`"
        mkAppM ``Millipede.Guarded.rel #[xs[i]!, ← part k]
  rels.dropLast.foldrM (init := rels.getLast!) fun a acc => mkAppM ``And #[a, acc]

/-- The statement `f.keeps` of the function `decl`, stated of the definition `fn` that holds its
normal form: where it gives a result, the final value of each guarded place it was lent is
related to the place's first value. An effectful function's holds of every run whose callees meet
their contracts, from every world, for arguments that fit its signature and meet its
precondition, since an effectful callee's relation is part of its postcondition, which holds only
there. A pure function's binds first what `overGeneric` binds, the parameters of a generic one. -/
def keepsStatement (decl : FnDecl) (fn : Name := decl.name)
    (overGeneric : (Array Expr → TermElabM Expr) → TermElabM Expr := (· #[])) : TermElabM Expr := do
  let finals := finalsOf decl.params
  -- the components of what the normal form gives back after the result: the final values, and
  -- the world last for an effectful function
  let tail := finals.length + if decl.effectful then 1 else 0
  let conclusion (lead xs : Array Expr) : TermElabM Expr := do
    -- the types name the parameters of a generic function, which are in scope only here
    let tys ← (#[decl.result] ++ (finals.map (·.2)).toArray).mapM MTy.leanExpr
    let tys := if decl.effectful then tys.push (mkConst ``Millipede.World) else tys
    let resTy ← tys.pop.foldrM (init := tys.back!) fun t acc => mkAppM ``Prod #[t, acc]
    withLocalDeclD `r resTy fun r => do
        let mut parts : Array Expr := #[]
        let mut rest := r
        for _ in [0:tail] do
          rest ← mkAppM ``Prod.snd #[rest]
          parts := parts.push rest
        let part (k : Nat) : MetaM Expr :=
          if k + 1 == tail then pure parts[k]! else mkAppM ``Prod.fst #[parts[k]!]
        let eq ← mkEq (← mkAppM fn (lead ++ xs)) (← mkAppM ``Option.some #[r])
        mkForallFVars #[r] (.forallE `h eq (← keepsRels decl xs part) .default)
  let rec overParams (k : Array Expr → TermElabM Expr) :
    List (Name × MTy) → Array Expr → TermElabM Expr
    | [], xs => k xs
    | (x, ty) :: rest, xs => do
      withLocalDeclD x (← MTy.leanExpr ty) fun v => overParams k rest (xs.push v)
  -- a generic function's holds for every value of its parameters
  unless decl.effectful do
    return ←
        overGeneric fun gs =>
            overParams
              (fun xs => do
                mkForallFVars (gs ++ xs) (← conclusion #[] xs))
              decl.params #[]
  withLocalDeclD `__mp_ctx (mkConst ``Millipede.Core.Ctx) fun ctx => do
      let width ← mkAppM ``Millipede.Core.Ctx.width #[ctx]
      let meets ←
        mkAppM ``Millipede.Core.Env.Meets
            #[← mkAppM ``Millipede.Core.Ctx.env #[ctx], width, mkConst (decl.name ++ `specs)]
      withLocalDeclD `__mp_world (mkConst ``Millipede.World) fun world => do
          let overArgs (xs : Array Expr) : TermElabM Expr := do
            let vals ←
              mkListLit (mkConst ``Millipede.Core.Val)
                  (← xs.toList.mapM (mkAppM ``Millipede.Data.toVal #[·]))
            let admits ←
              mkEq
                  (←
                    mkAppM ``Millipede.Core.Sig.admitsArgs
                        #[mkConst (decl.name ++ `sig), width, vals])
                  (mkConst ``Bool.true)
            let pre := mkAppN (mkConst (decl.name ++ `Pre)) xs
            let inner ← conclusion #[ctx, world] xs
            let body := Expr.forallE `h admits (.forallE `h pre inner .default) .default
            mkForallFVars xs body
          let stmt ← overParams overArgs decl.params #[]
          mkForallFVars #[ctx] (.forallE `h meets (← mkForallFVars #[world] stmt) .default)

end Millipede.Meta
