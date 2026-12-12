module

public import Millipede.Meta.Registry
public import Millipede.Meta.Data
public meta import Millipede.Meta.Registry
public meta import Millipede.Meta.Data

/-!
# Generic functions in `mp def`

A function is generic over the section variables its parameters' types mention, each a type,
declared `variable {T : Type}`, or a size, declared `variable {n : Nat}`. `mp def` checks the body
once, with each variable standing for its placeholder: a type variable is the type
`MTy.param`, whose Core type is `Core.Generic.typeHole`, and a size variable is the number
`Core.Generic.sizeHole`. The Core term is then the generic function's body, which the unit of the
module holds, while the normal form is an ordinary Lean function under the section variables, so
its specification is proved once for every value of them.

A call of a generic function binds its parameters by matching the parameters' types against the
arguments' types, and calls the instance under those arguments by its symbol. `mp def` records the
instances a body calls, which the module's unit lists for the driver.

`genericScopeExt` holds the Lean names of the parameters while a generic function is checked, so
the checks and the normal form see the section variables as parameters. It is not persistent.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Command Term Meta
open Millipede.Core

/-! ## The parameters of a generic function -/

/-- The identifiers a piece of syntax names. -/
partial def identsIn (stx : Syntax) : List Name :=
  if stx.isIdent then [stx.getId] else stx.getArgs.toList.flatMap identsIn

/-- The parameters of the function whose binders and result type are `signature`: the section
variables of type `Type` or `Nat` that the signature names, in the order they are declared. -/
def genericVars (signature : Array Syntax) : CommandElabM (List (Name × GenericParam)) := do
  let named := signature.toList.flatMap identsIn
  let mut params := #[]
  for binder in (← getScope).varDecls do
    let some (xs, ty) := match binder with
        | `(bracketedBinder| {$xs* : $ty}) | `(bracketedBinder| ($xs* : $ty)) => some (xs, ty)
        | _ => none
      | continue
    let kind? : Option (String → GenericParam) ← match ty with
      | `(Type) => pure (some .type)
      | `($n:ident) => do
        let n ← try liftCoreM (resolveGlobalConstNoOverload n) catch _ => pure .anonymous
        pure (if n == ``Nat then some .size else none)
      | _ => pure none
    let some kind := kind? | continue
    for x in xs do
      if x.raw.isIdent && named.contains x.raw.getId then
        params := params.push (x.raw.getId, kind (toString x.raw.getId))
  return params.toList

/-- Run `x` with the Lean names of the parameters `params` in scope, and without any after. -/
def withGenericScope {α : Type} (params : List (Name × GenericParam)) (x : CommandElabM α) :
    CommandElabM α := do
  modifyEnv (genericScopeExt.setState · (params.map (·.1)).toArray)
  try x finally modifyEnv (genericScopeExt.setState · #[])

/-- The instances that the body being checked calls, which `mp def` records. -/
initialize instanceScratchExt : EnvExtension (List InstanceCall) ← registerEnvExtension (pure [])

/-- Set the Lean names of the parameters of the function `mp def` is defining; `mp def` sets
them at its start, so no command sees those of an earlier function. -/
def setGenericScope (params : List (Name × GenericParam)) : CommandElabM Unit := do
  modifyEnv (genericScopeExt.setState · (params.map (·.1)).toArray)
  modifyEnv (instanceScratchExt.setState · [])

/-- Run `x` with the section variables in its local context when the function is generic, so its
types and contracts may name them. -/
def runTerm {α : Type} (generic : Bool) (x : TermElabM α) : CommandElabM α :=
  if generic then runTermElabM fun _ => x else liftTermElabM x

/-- `e` as a function of the section variables it names, each bound as it was declared, so that
it can be added as a definition. -/
def generalizeVars (e : Expr) : MetaM Expr := do
  let vars := (← getLCtx).getFVars.filter fun v => e.containsFVar v.fvarId!
  mkLambdaFVars vars e

/-- The index of the parameter that the section variable `e` is, if it is one. -/
def paramIndex? (e : Expr) : MetaM (Option (Name × Nat)) := do
  unless e.isFVar do return none
  let name := (← e.fvarId!.getDecl).userName
  return ((genericScopeExt.getState (← getEnv)).idxOf? name).map (name, ·)

/-- The Millipede type that a type variable stands for, if `e` is one. -/
def paramTy? (e : Expr) : MetaM (Option MTy) := do
  return (← paramIndex? e).map fun (name, k) => .param name k

/-- The placeholder that a size variable stands for, if `e` is one. -/
def sizeHole? (e : Expr) : MetaM (Option Nat) := do
  return (← paramIndex? e).map fun (_, k) => Generic.sizeHole k

/-- Run `x` with the parameters of the function `info` in scope, so that the types of its
declaration name them, and with the scope as it was after. -/
def withParamsOf {α : Type} (info : FnDecl) (x : TermElabM α) : TermElabM α := do
  let saved := genericScopeExt.getState (← getEnv)
  modifyEnv (genericScopeExt.setState · (info.generic.map (·.1)).toArray)
  try x finally modifyEnv (genericScopeExt.setState · saved)

/-- `stmt` for every value of the parameters of the function `info`, each bound as an implicit
variable, so that a statement about a generic function names no section variable. -/
def forallParams (info : FnDecl) (stmt : Term) : TermElabM Term :=
  info.generic.foldrM (init := stmt) fun (name, param) acc =>
    match param with
    | .type _ => `(∀ {$(mkIdent name) : Type}, $acc)
    | .size _ => `(∀ {$(mkIdent name) : Nat}, $acc)

/-! ## Calls of generic functions -/

/-- Record that parameter `k` is `arg`, which must agree with what is already recorded. -/
def bindParam (bound : Array (Option MArg)) (k : Nat) (arg : MArg) : Option (Array (Option MArg)) :=
  match bound[k]? with
  | some none => some (bound.set! k (some arg))
  | some (some old) => if old == arg then some bound else none
  | none => none

/-- Match a parameter's type against an argument's type, recording what each parameter it names
is, or `none` when they do not match. -/
partial def matchParams (bound : Array (Option MArg)) : MTy → MTy → Option (Array (Option MArg))
  | .param _ k, actual => bindParam bound k (.type actual)
  | .arr pattern len, .arr actual actualLen => do
    let bound ←
      if Generic.holeBase ≤ len then bindParam bound (len - Generic.holeBase) (.size actualLen)
      else if len == actualLen then some bound
      else none
    matchParams bound pattern actual
  | .ref x pattern, .ref y actual => if x == y then matchParams bound pattern actual else none
  | .result e o, .result e' o' | .pair e o, .pair e' o' => do
    matchParams (← matchParams bound e e') o o'
  | pattern, actual => if pattern == actual then some bound else none

/-- A parameter's type with each parameter replaced by its argument. -/
partial def MTy.instArgs (args : Array MArg) : MTy → MTy
  | .param name k => match args[k]? with
    | some (.type ty) => ty
    | _ => .param name k
  | .arr elem len =>
    let len := if Generic.holeBase ≤ len then
        match args[len - Generic.holeBase]? with
        | some (.size n) => n
        | _ => len
      else len
    .arr (elem.instArgs args) len
  | .ref x target => .ref x (target.instArgs args)
  | .result e o => .result (e.instArgs args) (o.instArgs args)
  | .pair a b => .pair (a.instArgs args) (b.instArgs args)
  | ty => ty

/-- Take the calls of instances recorded since the last call, one for each instance. -/
def takeInstances : CoreM (List InstanceCall) := do
  let calls := (instanceScratchExt.getState (← getEnv)).reverse
  modifyEnv (instanceScratchExt.setState · [])
  return calls.foldl (init := []) fun taken call =>
    if taken.any (·.request == call.request) then taken else taken ++ [call]

/-- Check a call of the generic function `info`. `check` checks one argument against an expected
type. The arguments whose parameter types name no parameter are checked against those types,
the others without an expected type, except numerals, which are checked last against their
parameter's type once the other arguments have bound the parameters. The call is of the instance
under the bound parameters, which is recorded. -/
def genericCall (stx : Syntax) (info : FnDecl) (args : Array Term)
    (check : Term → Option MTy → StateRefT Nat TermElabM Ex) : StateRefT Nat TermElabM Ex := do
  let isNumeral (a : Term) : Bool := a.raw.isNatLit?.isSome || a.raw.isCharLit?.isSome
  let mut bound : Array (Option MArg) := Array.replicate info.generic.length none
  let mut checked : Array (Option Ex) := Array.replicate args.size none
  -- the arguments that are not numerals bind the parameters
  for (a, i) in args.toList.zipIdx do
    let ty := info.params[i]!.2
    if isNumeral a && !ty.core.closed then continue
    let e ← check a (if ty.core.closed then some ty else none)
    let some next := matchParams bound ty e.ty
      | throwErrorAt a "this argument has type {e.ty.display}, which does not fit the parameter \
          type {ty.display} of `{info.name}`"
    bound := next
    checked := checked.set! i (some e)
  let args' ← bound.mapIdxM fun k arg? => match arg? with
    | some arg => pure arg
    | none => throwErrorAt stx "the call does not determine the parameter `{info.generic[k]!.1}` \
        of `{info.name}`"
  -- the numerals, against their parameters' types
  let exs ← (args.toList.zipIdx).mapM fun (a, i) => do
    match checked[i]! with
    | some e => pure e
    | none => check a (some (info.params[i]!.2.instArgs args'))
  let coreArgs : List GenericArg := args'.toList.map (·.core)
  unless Generic.argsFit (info.generic.map (·.2)) coreArgs do
    throwErrorAt stx "the arguments of this instance of `{info.name}` do not fit its parameters; \
      a type parameter stands for a type that is not linear and not a reference"
  let request : Instance := { generic := info.sym, args := coreArgs }
  modifyEnv (instanceScratchExt.modifyState ·
    ({ fn := info.name, request, args := args'.toList } :: ·))
  return .call info.name (.fn request.symbol) (info.sig.inst coreArgs) exs
    (info.result.instArgs args')

/-- The declared cost of the instance with symbol `sym` among `requests`, from the declaration
record of its generic function, or `none` when `sym` is not one of them. -/
def instanceCost? (env : Environment) (requests : List Instance) (sym : String) : Option Nat := do
  let request ← requests.find? (·.symbol == sym)
  let generic ← (declExt.getState env).toList.findSome? fun (_, info) =>
    if info.sym == request.generic && !info.generic.isEmpty then some info else none
  let value := Generic.quantity .w64 (generic.generic.map (·.2)) request.args
  return generic.genericCost.eval value

/-- The bound on the instructions of one call of an instance of the generic function `info`, in
the cost model of declared bounds, as a function of its parameters, with the declared costs of
the functions it calls. -/
def genericCostOf (env : Environment) (info : LocalFn) : LinExpr :=
  let ctx : Generic.BoundCtx :=
    { params := info.generic.map (·.2),
      node := .ofNat (Millipede.declaredCostModel.node .w64 info.body.body),
      callee := fun sym => .ofNat (((findSym? env sym).map (·.costBound)).getD 0) }
  .ofNat Millipede.declaredCostModel.entry + Generic.expBound ctx info.body.body

/-! ## The Core statements of generic functions and their callers

The Core statements of a generic function hold for every value of its parameters. A type
parameter `T` is bound with an instance of `Data T`, whose Core type `Data.ty T` is the argument
of the instance the statements are about, and a size parameter `n` is bound as a number, which is
its own argument. They are stated of the Core term of that instance, `Core.Fn.inst` of the
generic function's Core term under those arguments, and they assume what the arguments of every
instance fit: each type is passed by value, and each size is below `2^32`, as every size of a
normal form is. A caller's statements cite the callee's statements at the arguments of the
instance it calls, under the instance's symbol, and Lean instantiates them.
-/

/-- The binders of the parameters of the generic function `info`: `{T : Type} [Data T]` for a type
parameter and `{n : Nat}` for a size parameter. -/
def genericBinders (info : FnDecl) :
    TermElabM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) :=
  info.generic.toArray.flatMapM fun (name, param) => do
    let x := mkIdent name
    match param with
    | .type _ => return #[← `(bracketedBinder| {$x : Type}),
        ← `(bracketedBinder| [$(mkCIdent ``Millipede.Data) $x])]
    | .size _ => return #[← `(bracketedBinder| {$x : Nat})]

/-- The names that `intro` gives the binders of `genericBinders`, in order. -/
def genericBinderNames (info : FnDecl) : Array Ident :=
  info.generic.toArray.flatMap fun (name, param) =>
    match param with
    | .type _ => #[mkIdent name, mkIdent (name.appendAfter "_data")]
    | .size _ => #[mkIdent name]

/-- What the Core statements of the generic function `info` assume of the arguments of an
instance: the type of each type parameter is not passed by reference, and each size is below
`2^32`. -/
def genericHyps (info : FnDecl) : TermElabM (Array Term) :=
  info.generic.toArray.mapM fun (name, param) => do
    let x := mkIdent name
    match param with
    | .type _ => `(Millipede.Core.Ty.isByRef ($(mkCIdent ``Millipede.Data.ty) $x) = false)
    | .size _ => `($x < 2 ^ 32)

/-- The names that `intro` gives the hypotheses of `genericHyps`, in order. -/
def genericHypNames (info : FnDecl) : Array Ident :=
  info.generic.toArray.map fun (name, _) => mkIdent (name.appendAfter "_fits")

/-- `stmt` for every value of the parameters of the function `info`, bound by `genericBinders`,
under the hypotheses `genericHyps`, or `stmt` itself for a function that is not generic. -/
def forallGeneric (info : FnDecl) (stmt : Term) : TermElabM Term := do
  if info.generic.isEmpty then return stmt
  let body ← (← genericHyps info).foldrM (fun h acc => `($h → $acc)) stmt
  `(∀ $(← genericBinders info)*, $body)

/-- The arguments of the instance that the statements of the generic function `info` are about,
as a Lean term over its parameters: `Data.ty T` for a type parameter and `n` for a size. -/
def instArgsTerm (info : FnDecl) : TermElabM Term := do
  let args ← info.generic.toArray.mapM fun (name, param) =>
    match param with
    | .type _ => `(Millipede.Core.GenericArg.type ($(mkCIdent ``Millipede.Data.ty) $(mkIdent name)))
    | .size _ => `(Millipede.Core.GenericArg.size $(mkIdent name))
  `([$args,*])

/-- The Core term that the statements of the function `info` are about: the term `core` itself,
or for a generic function its instance under `instArgsTerm`. -/
def statedCore (info : FnDecl) (core : Term) : TermElabM Term := do
  if info.generic.isEmpty then return core
  let args ← instArgsTerm info
  `(Millipede.Core.Fn.inst (Millipede.Core.Generic.instanceSymbol $(quote info.sym) $args) $args
      $core)

/-- The named arguments that instantiate a statement of the generic function `generic` at the
arguments of `call`. -/
def instanceNamedArgs (generic : FnDecl) (call : InstanceCall) :
    TermElabM (Array (TSyntax ``Lean.Parser.Term.namedArgument)) :=
  (generic.generic.zip call.args).toArray.mapM fun ((name, _), arg) => do
    let value : Term ← match arg with
      | .type ty => ty.lean
      | .size n => pure (quote n)
    `(Lean.Parser.Term.namedArgument| ($(mkIdent name) := $value))

/-- `fn` applied to the named arguments `named`, or `fn` itself when there are none. -/
def appNamed (fn : Term) (named : Array (TSyntax ``Lean.Parser.Term.namedArgument)) : Term :=
  if named.isEmpty then fn
  else ⟨mkNode ``Lean.Parser.Term.app #[fn, mkNullNode (named.map (·.raw))]⟩

/-- The named arguments that pass the parameters of the generic function `info` on to one of its
own statements, as `(T := T)`. -/
def selfNamedArgs (info : FnDecl) : TermElabM (Array (TSyntax ``Lean.Parser.Term.namedArgument)) :=
  info.generic.toArray.mapM fun (name, _) =>
    `(Lean.Parser.Term.namedArgument| ($(mkIdent name) := $(mkIdent name)))

/-- The statement `part` of the callee `c` as a caller's statements cite it, with the symbol it
is called by: for a function that is not generic, `c.part` under `c`'s symbol, and for a generic
function, `c.part` at the arguments of each instance among `calls`, under the instance's
symbol. -/
def calleeStatements (env : Environment) (calls : List InstanceCall) (c : Name) (part : Name) :
    TermElabM (List (String × Term)) := do
  let some decl := findFn? env c | return [(toString c, mkCIdent (c ++ part))]
  if decl.generic.isEmpty then
    return [(decl.sym, mkCIdent (c ++ part))]
  (calls.filter (·.fn == c)).mapM fun call => do
    let named ← instanceNamedArgs decl call
    return (call.request.symbol, appNamed (mkCIdent (c ++ part)) named)

/-- Whether `mp def` states the Core statements of `info`: each function it calls that is not an
extern has them, the generic functions whose instances it calls among them. -/
def coreStated (env : Environment) (info : LocalFn) : Bool :=
  info.callees.all fun c =>
    (findFn? env c).any (·.extern?.isSome) || env.contains (c ++ `coreSpec)

/-- Record the function `info`, whose Core statements are not stated, with its theorems about its
Core term open, and say why. -/
def recordUnstated (info : LocalFn) : CommandElabM (List MessageData) := do
  let specProved := (contractFn? (← getEnv) (info.name ++ `spec)).isSome
  let openClaims := (if specProved then [] else [`spec]) ++ [`denote_eq, `safe, `contract]
  modifyEnv fun env => addLocalFn env { info with proved := false, openClaims }
  return [m!"the theorems of `{info.name}` about its Core term are not stated, because it calls \
    a function whose Core statements are not stated"]

end Millipede.Meta
