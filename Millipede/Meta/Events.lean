module

public import Millipede.Meta.Proofs
public import Millipede.Compile.Events
public meta import Millipede.Meta.Proofs
public meta import Millipede.Compile.Events

/-!
# Event budgets in `mp def`

Every function publishes its event budgets in its declaration record: for each class, the most
events of that class one call appends. A function may declare budgets with a clause such as
`events [stdio.out ≤ 4]`, and `declareEvents` refuses a declared budget below the one it infers
from the Core term. A declared budget is what the record publishes for its class, so an edit of
the body that keeps it within the budget changes nothing an importer reads.

The classes of an extern are those it declares and each class they begin with, so a budget of
`stdio` counts the events of `stdio.out` and `stdio.in`. An extern that declares no class has the
class of its own name. A call of a generic function that reaches the world has no budget, so its
callers publish none and refuse a declared one.

`declareEvents` defines `f.budgets`, the published budgets, and states `f.EventsLe`, that
`Events.Scope.check` accepts them for the Core term against the scope it was inferred in, and proves it by the kernel's evaluation as
`f.events_le`. `Events.fn_within` turns such a check into the trace contract of each class, and
`Link.Headline.events_within` into a bound per reactor step of the machine.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Command Term Meta
open Millipede.Core

deriving instance ToExpr for Millipede.ExternName

/-- One budget of an `events` clause: a class and the most events of it that one call appends. -/
syntax mpEventBudget := ident " ≤ " term

/-- `events [c ≤ n, …]`, the event budgets a function declares. -/
syntax mpEvents := &" events " "[" mpEventBudget,* "]"

/-- The classes of an extern for its budgets: those it declares and each class they begin with,
or the class of its own name when it declares none. -/
def externClasses (extern : FnDecl) : List String :=
  if extern.caps.gated then (extern.effects.flatMap fun c => Events.prefixes (toString c)).eraseDups
  else extern.effects.map toString

def sameClassSet (a b : List String) : Bool :=
  a.all (b.contains ·) && b.all (a.contains ·)

def externModuleName (env : Environment) (decl : FnDecl) : Name :=
  match env.getModuleIdxFor? (decl.name ++ `sig) with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => env.mainModule

/-- Check that two extern declarations with the same `Callee` from different modules agree on
their event-budget classes and, for C functions, their declared cost and stack bounds. -/
def checkExternPair (env : Environment) (ref : Syntax) (d1 d2 : FnDecl) : CommandElabM Unit := do
  let some c1 := d1.extern? | return ()
  let some c2 := d2.extern? | return ()
  unless c1 == c2 do
    return ()
  unless externModuleName env d1 != externModuleName env d2 do
    return ()
  if let .externC csym := c1 then
    if d1.declaredCost? != d2.declaredCost? || d1.declaredStack? != d2.declaredStack? then
      throwErrorAt ref "the C function `{csym}` is declared with conflicting bounds across \
        modules (`{d1.name}` and `{d2.name}`); a C symbol has one pair of bounds"
  let cls1 := externClasses d1
  let cls2 := externClasses d2
  unless sameClassSet cls1 cls2 do
    throwErrorAt ref "the extern `{d1.sym}` is declared with conflicting event-budget classes \
      across modules (`{d1.name}` has {cls1} and `{d2.name}` has {cls2})"

/-- Check that all extern declarations in `units` across different modules agree on event-budget
classes and C symbol bounds. -/
def checkExternAgreement (env : Environment) (ref : Syntax) (units : List Name) :
    CommandElabM Unit := do
  let externs :=
    (declExt.getState env).toList.filterMap fun (_, d) =>
      if d.extern?.isSome && units.contains (externModuleName env d) then some d else none
  let rec go : List FnDecl → CommandElabM Unit
    | [] => pure ()
    | d :: rest => do
      for other in rest do
        checkExternPair env ref d other
      go rest
  go externs

/-- The scope of a function's budgets: the classes of the externs it calls and the budgets of the
Millipede functions and instances it calls. It is none when a callee has no budget, which is the
case of a generic function that reaches the world, so the function has none either. -/
def eventScope (env : Environment) (info : LocalFn) : Option Events.Scope := do
  let decls ← info.callees.mapM (findFn? env)
  let externs := decls.filterMap fun d => (d.extern?.bind (·.extern?)).map (·, externClasses d)
  let fns ←
    (decls.filter fun d => d.extern?.isNone && d.generic.isEmpty).mapM fun d =>
        d.budgets?.map (d.sym, ·)
  let instances ←
    info.instanceCalls.mapM fun call => do
        let generic ← findFn? env call.fn
        if generic.effects.isEmpty then
          some (call.request.symbol, [])
        else
          none
  let scope : Events.Scope := { externs, callees := fns ++ instances }
  -- every function the Core term calls has its budgets in the scope
  guard (info.body.body.callees.all fun sym => scope.callees.any (·.1 == sym))
  return scope

/-- The budgets an `events` clause declares, each with its class and its syntax. -/
def declaredBudgets (clause : TSyntax ``mpEvents) (own : FnDecl) :
    CommandElabM (List (String × Nat × Syntax)) := do
  let `(mpEvents| events [$budgets,*]) := clause | throwUnsupportedSyntax
  budgets.getElems.toList.mapM fun (budget : TSyntax ``mpEventBudget) =>
      match budget with
      | `(mpEventBudget| $cls:ident ≤ $n) => do
        return (toString cls.getId, ← elabStaticNat n "an event budget" [own], cls.raw)
      | _ => throwUnsupportedSyntax

/-- Infer the event budgets of a function from its Core term and its callees' budgets, check the
budgets its `events` clause declares against them, and publish the declared budget of each class
it declares and the inferred one of every other. Defines `f.budgets`, the published budgets, and
`f.EventsLe`, the statement that `Events.Scope.check` accepts them, returning the statement so
`proveEventsLe` can prove `f.events_le` asynchronously without stalling the main thread. -/
def declareEvents (info : LocalFn) (clause? : Option (TSyntax ``mpEvents)) :
    CommandElabM (LocalFn × Option Expr) := do
  let env ← getEnv
  let some scope := if info.generic.isEmpty then eventScope env info else none
    |
    if let some clause := clause? then
      throwErrorAt clause "`{info.name}` has no event budget, because it is generic or calls a \
          generic function that reaches the world"
    return ({ info with budgets? := if info.effects.isEmpty then some [] else none }, none)
  let body : Exp := info.body.body
  let declared ←
    match clause? with
    | some clause =>
      declaredBudgets clause info.toFnDecl
    | none =>
      pure []
  for (cls, n, stx) in declared do
    let inferred := body.eventBound (scope.weight cls)
    unless inferred ≤ n do
      throwErrorAt stx "the declared budget {n} of `{cls}` events is below the inferred bound \
        {inferred}"
  let budgets : Events.Budgets :=
    declared.map (fun (cls, n, _) => (cls, n)) ++
      (scope.infer body).filter fun (cls, _) => !declared.any (·.1 == cls)
  -- the published budgets, which callers' inference reads from the record
  let budgetsName := info.name ++ `budgets
  liftTermElabM (addMpDef budgetsName (toTypeExpr Events.Budgets) (toExpr budgets) (expose := true))
  -- the kernel decides the check, which holds because each budget is at least the inferred one
  let eventsLe := info.name ++ `EventsLe
  let stmt ←
    liftTermElabM do
        let scopeExpr :=
          mkApp2 (mkConst ``Events.Scope.mk) (toExpr scope.externs) (toExpr scope.callees)
        let coreBody := mkApp (mkConst ``Core.Fn.body) (mkConst (coreName env info.name))
        let stmt ←
          mkEq (mkApp3 (mkConst ``Events.Scope.check) scopeExpr coreBody (mkConst budgetsName))
              (toExpr true)
        addStatement eventsLe (mkSort .zero) stmt (expose := false)
        return stmt
  return ({ info with budgets? := some budgets }, some stmt)

/-- Prove `f.events_le` from the `EventsLe` statement returned by `declareEvents`. -/
def proveEventsLe (name : Name) (stmt : Expr) : CommandElabM Unit := do
  if let some msg←
      proveByTerm (name ++ `events_le) (mkConst (name ++ `EventsLe)) (mkDecideProof stmt) then
    logError msg

end Millipede.Meta
