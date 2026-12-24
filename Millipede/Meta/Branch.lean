module

public import Millipede.Meta.LoopInvariant
public meta import Millipede.Meta.Registry
public meta import Lean

/-!
# Branches named in the normal form

A proof of a function with `match` and `if` gets one goal for each path through the branches, and
`mp_vcgen` names each goal by the branches its path takes, so that a proof addresses a goal by its
path and a branch added inside another arm leaves the name alone. `label` wraps each branch of the normal
form, the Lean function that `mp def` derives from the body, in `Branch.arm name`, which is the branch itself by definition, so the normal
form stays the denotation and the compiled code does not change.

A branch's name comes from the source. An arm of a `match` on the result of a call is named by the
callee and the constructor, as `find_ok` for the arm `ok` of a `match` on a call of `Map.find`, and
an arm of a `match` on any other value by the constructor alone. The branches of an `if` are named
`then` and `else`. A `match` with one arm and the test of a precondition are not branches, and an
arm whose pattern is not a constructor has no name.
-/

@[expose] public meta section

namespace Millipede.Meta.Branch

open Lean Meta

/-- The constructor that each arm of the matcher `matcher` takes apart, if it is one, in the order
of the arms. -/
def armCtors (matcher : Name) (info : MatcherInfo) : MetaM (Array (Option Name)) := do
  let ci ← getConstInfo matcher
  forallBoundedTelescope ci.type (some info.arity) fun xs _ => do
      let alts := xs[info.numParams + 1 + info.numDiscrs:].toArray
      alts.mapM fun alt => do
          forallTelescope (← inferType alt) fun _ body => do
              let .const c _ := body.appArg!.getAppFn | return none
              return if (← getEnv).find? c matches some (.ctorInfo _) then some c else none

/-- The last part of the name `n`, as a branch's name spells it. -/
def short (n : Name) : String :=
  match n with
  | .str _ s => s
  | _ => n.toString

/-- The callee whose result `x` is, when `x` is a call of a Millipede function. -/
def calleeOf (env : Environment) (x : Expr) : Option String :=
  match x.getAppFn with
  | .const c _ => if (findFn? env c).isSome then some (short c) else none
  | _ => none

/-- `x` bound by `bind`, with the continuation `k`, when `e` is a `bind`. -/
def bind? (e : Expr) : Option (Expr × Expr) :=
  match e.getAppFnArgs with
  | (``Bind.bind, #[_, _, _, _, x, k]) => some (x, k)
  | (``Option.bind, #[_, _, x, k]) => some (x, k)
  | _ => none

/-- The binder of de Bruijn index `i` when `e` is it or a projection of it. -/
partial def binderOf? (e : Expr) : Option Nat :=
  match e with
  | .bvar i => some i
  | .proj _ _ b => binderOf? b
  | .mdata _ b => binderOf? b
  | _ =>
    match e.getAppFnArgs with
    | (``Prod.fst, #[_, _, b]) | (``Prod.snd, #[_, _, b]) => binderOf? b
    | _ => none

/-- The type `α` when `ty` is `Option α`. -/
def optionArg? (ty : Expr) : Option Expr :=
  match ty.getAppFnArgs with
  | (``Option, #[α]) => some α
  | _ => none

/-- `x`, a branch of type `Option α`, named `name`. -/
def arm (α : Expr) (name : String) (x : Expr) : Expr :=
  mkApp3 (mkConst ``Millipede.Branch.arm) α (mkStrLit name) x

/-- `body` under its first `n` binders wrapped by `f`, which takes the number of binders. -/
def under (n : Nat) (f : Nat → Expr → Expr) (body : Expr) : Option Expr :=
  go n 0 body
where go : Nat → Nat → Expr → Option Expr
    | 0, k, b => some (f k b)
    | n + 1, k, .lam x t b bi => do
      return .lam x t (← go n (k + 1) b) bi
    | _, _, _ => none

/-- What the traversal keeps: the constructors of the arms of each matcher it met. -/
abbrev LabelM :=
  StateT (Std.HashMap Name (Array (Option Name))) MetaM

/-- The constructors of the arms of `matcher`, computed once. -/
def ctorsOf (matcher : Name) (info : MatcherInfo) : LabelM (Array (Option Name)) := do
  if let some cs := (← get)[matcher]? then
    return cs
  let cs ← armCtors matcher info
  modify (·.insert matcher cs)
  return cs

/-- `e` with each branch named. `callees` holds, for each binder around `e`, innermost first, the
callee whose result it binds, if it binds one. -/
partial def visit (env : Environment) (callees : List (Option String)) (e : Expr) : LabelM Expr :=
  do
  match e with
  | .lam n t b bi =>
    return .lam n t (← visit env (none :: callees) b) bi
  | .letE n t v b nd =>
    return .letE n t (← visit env callees v) (← visit env (none :: callees) b) nd
  | .mdata d b =>
    return .mdata d (← visit env callees b)
  | .proj s i b =>
    return .proj s i (← visit env callees b)
  | .app .. =>
    if let some (x, k) := bind? e then
      let x' ← visit env callees x
      let k' ←
        match k with
        | .lam n t b bi =>
          pure (.lam n t (← visit env (calleeOf env x :: callees) b) bi)
        | _ =>
          visit env callees k
      return mkApp2 e.appFn!.appFn! x' k'
    match e.getAppFnArgs with
    | (``ite, #[ty, c, inst, t, f]) =>
      let t ← visit env callees t
      let f ← visit env callees f
      -- a branch of the program tests a `Bool`; a precondition's test is any proposition
      match optionArg? ty, c.getAppFnArgs with
      | some α, (``Eq, #[_, _, .const ``Bool.true _]) =>
        return mkApp5 e.getAppFn ty c inst (arm α "then" t) (arm α "else" f)
      | _, _ =>
        return mkApp5 e.getAppFn ty c inst t f
    | _ =>
      visitMatch env callees e
  | _ =>
    return e
where
  /-- An application, with the arms of a `match` named when it is one. -/
  visitMatch (env : Environment) (callees : List (Option String)) (e : Expr) : LabelM Expr := do
    let args ← e.getAppArgs.mapM (visit env callees)
    let f := e.getAppFn
    let plain := mkAppN (← visit env callees f) args
    let .const matcher _ := f | return plain
    let some info ← getMatcherInfo? matcher | return plain
    unless info.numAlts ≥ 2 && info.numDiscrs == 1 && args.size ≥ info.arity do
      return plain
    -- the result of each arm is the motive's, which does not depend on the value matched
    let .lam _ _ result _ := args[info.numParams]! | return plain
    if result.hasLooseBVar 0 then
      return plain
    let some α := optionArg? (result.lowerLooseBVars 1 1) | return plain
    let callee := (binderOf? args[info.numParams + 1]!).bind fun i => (callees[i]?).join
    let ctors ← ctorsOf matcher info
    let mut args := args
    for k in [0:info.numAlts] do
      let some (some c) := ctors[k]? | continue
      let name :=
        match callee with
        | some g => s!"{g}_{short c}"
        | none => short c
      let alt := info.altInfos[k]!
      let pos := info.numParams + 1 + info.numDiscrs + k
      let binders := alt.numFields + (if alt.hasUnitThunk then 1 else 0)
      if let some a := under binders (fun n b => arm (α.liftLooseBVars 0 n) name b) args[pos]! then
        args := args.set! pos a
    return mkAppN f args

/-- The normal form `e` with each branch wrapped in `Branch.arm` and its name. -/
def label (e : Expr) : MetaM Expr := do
  (visit (← getEnv) [] e).run' {}

end Millipede.Meta.Branch
