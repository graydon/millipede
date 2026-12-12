module

public import Millipede.Meta.Registry
public import Millipede.Meta.Cap
public meta import Millipede.Meta.Registry

/-!
# Effect sets and capabilities

Every function has an effect set, the classes of the externs it calls directly or through its
callees, which its declaration publishes so that a caller's check reads it one module at a time.
An extern declares its classes with `effects [c, …]`, and an extern that declares none has the
class of its own name. A function may declare its effect set with the same clause, and then
`effectSet` refuses a call of a callee with a class that no declared class covers. A function
that reaches no extern has the empty effect set, whatever it declares, because its meaning does
not depend on the world. `Core.Fn.meaning_appendsOnly` is what an effect set means: a function
whose effect set excludes a class adds no event of that class to the trace.

An extern that declares its classes is gated: a function calls it only when it holds a capability
token `Cap c` whose class covers each of them, as a parameter of type `Cap c` or `&Cap c`. A body
never builds a token, and `Cap.narrow t` derives one of a narrower class from a token it borrows,
which `capNarrow` checks. So every token a function holds comes from its caller, and in the end
from `mp program`, which grants `init` and `step` the tokens they take.

`eraseCaps` runs after the linearity check, which treats tokens as the linear values they are. It
removes the capability parameters, the tokens bound by `let`, the capability arguments of calls and
the reads of a token's field, keeps each call that gives a token as a statement of its own, and
gives a capability result as `Unit`. The Core term, the normal form and the contract are made from
what is left, so tokens reach neither Core nor a signature's calling convention. The erasure
refuses a token kept in a structure, an array, a pair, an enum or behind `&mut`, and a token built
by a body, and it checks that the function holds a capability for each gated extern it calls.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Meta
open Millipede.Core

/-- `effects [c, …]`, the effect set a function declares, or the classes of an extern. -/
syntax mpEffects := &" effects " "[" ident,* "]"

/-- The classes an optional `effects` clause names. -/
def declaredEffects (clause? : Option (TSyntax ``mpEffects)) : Option (List Name) :=
  clause?.map fun
    | `(mpEffects| effects [$classes,*]) => classes.getElems.toList.map (·.getId)
    | _ => []

/-- The constant `Cap.narrow`, which a call names in the checked body before the erasure. -/
def narrowName : Name := ``Millipede.Cap.narrow

/-- Whether `ty` is a capability token type `Cap c`. -/
def MTy.isCap : MTy → Bool
  | .struct head _ => head.decl == ``Millipede.Cap
  | _ => false

/-- Whether `ty` is a token type `Cap c` or a shared reference to one, which a parameter, a local
or an argument may have. -/
def MTy.holdsCap : MTy → Bool
  | .ref false target => target.isCap
  | ty => ty.isCap

/-- Whether a token type occurs anywhere in `ty`. -/
partial def MTy.mentionsCap : MTy → Bool
  | .struct head fields => head.decl == ``Millipede.Cap || fields.any (·.2.mentionsCap)
  | .enum _ ctors => ctors.any (·.2.any MTy.mentionsCap)
  | .arr elem _ | .ref _ elem => elem.mentionsCap
  | .result a b | .pair a b => a.mentionsCap || b.mentionsCap
  | _ => false

/-- The class of the token type `Cap c` or `&Cap c`, from its index. -/
def capClass (ty : MTy) : MetaM Name := do
  match ty with
  | .struct { indices := [.lit (.strVal cls)], .. } _ | .ref _ (.struct { indices := [.lit (.strVal cls)], .. } _) =>
    return cls.toName
  | _ => throwError "the class of the capability {ty.display} is not a string known before the program runs"

/-- The message for a token where none may be. -/
def capPlacement : MessageData :=
  m!"a capability is passed as `Cap c` or `&Cap c`, bound by `let` or returned; it is not kept in a \
    structure, an array, a pair, an enum or behind `&mut`"

/-- Check `Cap.narrow t`, of the checked argument `arg`: a token or a reference to one, which it
borrows, whose class covers the class of the token the context expects. -/
def capNarrow (stx : Syntax) (arg : Ex) (expected : Option MTy) : MetaM Ex := do
  let some target := expected.filter MTy.isCap
    | throwErrorAt stx "the class of the capability that `Cap.narrow` derives must be known from its \
        context"
  let place ← match arg with
    | .read p => pure p
    | .var id name ty => pure (Pl.var id name ty)
    | _ => throwErrorAt stx "`Cap.narrow` takes a capability that is a variable or a parameter"
  unless place.ty.isCap do
    throwErrorAt stx "`Cap.narrow` takes a capability, but this has type {place.ty.display}"
  let (held, wanted) := (← capClass place.ty, ← capClass target)
  unless held.isPrefixOf wanted do
    throwErrorAt stx "a capability of class `{held}` does not cover the class `{wanted}`, so \
      `Cap.narrow` cannot derive it"
  return .call narrowName (.fn "") { params := [], result := .unit } [.borrow false place] target

/-! ## The erasure -/

/-- Whether a token argument of a call passes no value: a token, a reference to one, or
`Cap.narrow`. -/
def capArgOk : Ex → Bool
  | .var .. | .read _ | .borrow .. => true
  | .call fn .. => fn == narrowName
  | _ => false

/-- The erasure's state: the gated externs the body calls, each with its classes. -/
abbrev EraseM := StateT (List (Name × List Name)) MetaM

/-- Refuse a token that the erasure meets where the body could still read it. -/
def capLeak {α : Type} : EraseM α :=
  throwError "a capability is used here as a value; it is only passed to a call, bound by `let`, \
    returned, or dropped with `let ⟨_⟩ := t`"

/-- Refuse a token that a body builds. -/
def capForged {α : Type} : EraseM α :=
  throwError "a capability is never built; `mp program` grants it and `Cap.narrow` derives it"

mutual
/-- An expression with its tokens erased. -/
partial def eraseEx : Ex → EraseM Ex
  | .var id name ty => if ty.mentionsCap then capLeak else pure (.var id name ty)
  | .bin op s a b => return .bin op s (← eraseEx a) (← eraseEx b)
  | .checked op s a b => return .checked op s (← eraseEx a) (← eraseEx b)
  | .un op s res a => return .un op s res (← eraseEx a)
  | .and a b => return .and (← eraseEx a) (← eraseEx b)
  | .or a b => return .or (← eraseEx a) (← eraseEx b)
  | .minLit a s n => return .minLit (← eraseEx a) s n
  | .read p => match p with
    | .field base .. => if base.ty.isCap then pure .unit else erasePlainRead p
    | _ => erasePlainRead p
  | .mk ty args => do
    if ty.isCap then capForged
    if ty.mentionsCap then throwError capPlacement
    return .mk ty (← args.mapM eraseEx)
  | .call fn callee sig args res => do
    if fn == narrowName then capLeak
    if let some g := findFn? (← getEnv) fn then
      if g.caps.gated then modify ((fn, g.effects) :: ·)
    -- a capability argument is a token or a reference to one, which passes no value
    for a in args do
      if a.ty.holdsCap && !capArgOk a then capLeak
    let args ← (args.filter (!·.ty.holdsCap)).mapM eraseEx
    return .call fn callee sig args (if res.isCap then .unit else res)
  | .ite c a b ty => do
    if ty.mentionsCap then capLeak
    return .ite (← eraseEx c) (← eraseEx a) (← eraseEx b) ty
  | .ctor ty tag ctor payload => do
    if ty.mentionsCap then throwError capPlacement
    return .ctor ty tag ctor (← eraseEx payload)
  | .borrow x p => do
    if p.ty.mentionsCap then capLeak
    return .borrow x (← erasePl p)
  | .proj e k f ty => do
    if e.ty.mentionsCap then capLeak
    return .proj (← eraseEx e) k f ty
  | .replace p e => do
    if p.ty.mentionsCap then capLeak
    return .replace (← erasePl p) (← eraseEx e)
  | e => pure e

/-- A read of a place that is not a token's field. -/
partial def erasePlainRead (p : Pl) : EraseM Ex := do
  if p.ty.mentionsCap then capLeak
  return .read (← erasePl p)

/-- A place with the expressions of its indices erased. -/
partial def erasePl : Pl → EraseM Pl
  | .field base k f ty => return .field (← erasePl base) k f ty
  | .index base i ty => return .index (← erasePl base) (← eraseEx i) ty
  | .deref base ty => return .deref (← erasePl base) ty
  | p => pure p

/-- What is left of an expression whose value is a token: the call that gives it, which runs as a
statement of its own, or nothing for a token that is a variable, a parameter or `Cap.narrow`. -/
partial def capResidual : Ex → EraseM (List St)
  | .var .. | .read _ | .borrow .. => pure []
  | e@(.call fn ..) => if fn == narrowName then pure [] else return [.expr (← eraseEx e)]
  | .mk .. => capForged
  | _ => capLeak

/-- A statement with its tokens erased. -/
partial def eraseSt : St → EraseM (List St)
  | .letDecl id name ty mutable rhs => do
    if ty.isCap then return ← capResidual rhs
    if ty.mentionsCap then throwError capPlacement
    return [.letDecl id name ty mutable (← eraseEx rhs)]
  | .assign p rhs => do
    if p.ty.mentionsCap then throwError "a capability is not assigned; bind a new one with `let`"
    return [.assign (← erasePl p) (← eraseEx rhs)]
  | .ite c t e => return [.ite (← eraseEx c) (← eraseBlock t) (← eraseBlock e)]
  | .loop id name s lo hi limit body =>
    return [.loop id name s (← eraseEx lo) (← eraseEx hi) limit (← eraseBlock body)]
  | .ret e => do
    if e.ty.isCap then return (← capResidual e) ++ [.ret .unit]
    return [.ret (← eraseEx e)]
  | .expr e => do
    if e.ty.isCap then return (← capResidual e) ++ [.expr .unit]
    return [.expr (← eraseEx e)]
  | .matchEnum scrut arms => do
    let arms ← arms.mapM fun | .mk c id x ty body => return .mk c id x ty (← eraseBlock body)
    return [.matchEnum (← eraseEx scrut) arms]
  | .switch scrut cases dflt => do
    let cases ← cases.mapM fun (v, body) => return (v, ← eraseBlock body)
    return [.switch (← eraseEx scrut) cases (← eraseBlock dflt)]
  | st => pure [st]

/-- A block with its tokens erased. -/
partial def eraseBlock (b : List St) : EraseM (List St) := return (← b.mapM eraseSt).flatten
end

/-- A function with its tokens erased, which its Core term, normal form and contract are made
from. This is data. -/
structure Erased where
  /-- the parameters that are not tokens, each with its unique id -/
  params : List (Nat × Name × MTy)
  /-- the result, `Unit` in place of a token -/
  result : MTy
  /-- the body without tokens -/
  body : List St
  /-- the tokens, which callers check -/
  caps : CapSig

/-- Erase the tokens of the function `name`, whose parameters with their unique ids are `params`,
and check that it holds a capability for each gated extern it calls: a token parameter whose class
covers each of the extern's classes. -/
def eraseCaps (name : Name) (params : List (Nat × Name × MTy)) (result : MTy) (body : List St) :
    MetaM Erased := do
  for (_, _, ty) in params do
    if ty.mentionsCap && !ty.holdsCap then throwError capPlacement
  if result.mentionsCap && !result.isCap then throwError capPlacement
  let caps := params.zipIdx.filterMap fun ((_, x, ty), k) => if ty.holdsCap then some (k, x, ty) else none
  let (body, gated) ← (eraseBlock body).run []
  let held ← caps.mapM fun (_, _, ty) => capClass ty
  for (g, classes) in gated do
    for c in classes do
      unless held.any (·.isPrefixOf c) do
        throwError "`{name}` calls `{g}`, an extern of class `{c}`, without a capability of that \
          class; a function holds the capabilities it takes as parameters `Cap c` or `&Cap c`"
  return { params := params.filter (!·.2.2.holdsCap), body,
           result := if result.isCap then .unit else result,
           caps := { params := caps, result := if result.isCap then some result else none } }

/-- The effect set of the function `name`, whose body calls `callees`: the classes of the callees,
or the declared set `declared?` when it is given, which must cover each of them. A function that
reaches no extern has none. -/
def effectSet (name : Name) (callees : List Name) (declared? : Option (List Name)) :
    CoreM (List Name) := do
  let env ← getEnv
  let reached := callees.filterMap (findFn? env) |>.flatMap (·.effects) |>.eraseDups
  let some declared := declared? | return reached
  for g in callees do
    for c in ((findFn? env g).map (·.effects)).getD [] do
      unless declared.any (·.isPrefixOf c) do
        throwError "`{name}` calls `{g}`, of effect `{c}`, which is outside the effect set \
          {declared} that `{name}` declares"
  return if reached.isEmpty then [] else declared

end Millipede.Meta
