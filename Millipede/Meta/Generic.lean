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
instances a body calls, which the module's unit lists for the driver. In a generic function an
argument may be one of its own parameters, so the instance's arguments name placeholders, and
the driver renames the call when it compiles each instance of the caller. A user type matches
another of the same head field by field, so `&(Vec T n)` binds `T` and `n` against
`&(Vec UInt64 16)`.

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
variables that the signature names and whose types Lean elaborates to `Type` or `Nat`, in the
order they are declared. -/
def genericVars (signature : Array Syntax) : CommandElabM (List (Name × GenericParam)) := do
  let named := signature.toList.flatMap identsIn
  runTermElabM fun vars =>
      vars.toList.filterMapM fun x => do
        let decl ← x.fvarId!.getDecl
        unless named.contains decl.userName do
          return none
        let ty ← whnfR (← instantiateMVars decl.type)
        let name := toString decl.userName
        if ty.isType0 then
          return some (decl.userName, .type name)
        if ty.isConstOf ``Nat then
          return some (decl.userName, .size name)
        return none

/-- The instances that the body being checked calls, which `mp def` records. -/
initialize instanceScratchExt : EnvExtension (List InstanceCall) ←
  registerEnvExtension (pure [])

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
  unless e.isFVar do
    return none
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
  try
    x
  finally
    modifyEnv (genericScopeExt.setState · saved)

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
      if Generic.holeBase ≤ len then
        bindParam bound (len - Generic.holeBase) (.size actualLen)
      else if len == actualLen then
        some bound
      else
        none
    matchParams bound pattern actual
  | .ref x pattern, .ref y actual => if x == y then matchParams bound pattern actual else none
  | .slice x pattern, .slice y actual => if x == y then matchParams bound pattern actual else none
  -- a reader's window names the caller's slice, which the parameter's names the callee's
  | .window _, .window _ => some bound
  | .result e o, .result e' o' | .pair e o, .pair e' o' => do
    matchParams (← matchParams bound e e') o o'
  -- a type with type or size parameters binds them through the types of its fields
  | .struct head fields, .struct head' fields' => do
    unless head == head' && fields.length == fields'.length do
      none
    (fields.zip fields').foldlM (init := bound) fun bound ((_, p), (_, a)) => matchParams bound p a
  | .enum head ctors, .enum head' ctors' => do
    unless head == head' && ctors.length == ctors'.length do
      none
    (ctors.zip ctors').foldlM (init := bound) fun bound pair =>
        match pair with
        | ((_, some p), (_, some a)) => matchParams bound p a
        | ((_, none), (_, none)) => some bound
        | _ => none
  | pattern, actual => if pattern == actual then some bound else none

/-- The number `n` as a head's type records it: the loose bound variable of the size parameter
whose placeholder it is, or the numeral. -/
def sizePattern (n : Nat) : Expr :=
  if Generic.holeBase ≤ n && n < 2 * Generic.holeBase then .bvar (n - Generic.holeBase)
  else mkRawNatLit n

/-- The Lean type that a Millipede type given for a type parameter stands for, as a head's type
records it, with each parameter of the generic function in scope the loose bound variable of its
position. -/
partial def MTy.pattern : MTy → Expr
  | .unit => mkConst ``Unit
  | .scalar .u64 => mkConst ``UInt64
  | .scalar .u8 => mkConst ``UInt8
  | .scalar .bool => mkConst ``Bool
  | .scalar .usize => mkConst ``Nat
  | .scalar .i64 => mkConst ``Int64
  | .scalar .u32 => mkConst ``UInt32
  | .scalar .i32 => mkConst ``Int32
  | .arr elem len => mkApp2 (mkConst ``Millipede.Arr) elem.pattern (sizePattern len)
  | .struct head _ | .enum head _ => head.type
  | .result e o => mkApp2 (mkConst ``Millipede.Result) e.pattern o.pattern
  | .pair a b => mkApp2 (mkConst ``Prod [.zero, .zero]) a.pattern b.pattern
  | .param _ k => .bvar k
  | _ => mkConst ``Unit

/-- An argument as a head's type records it. -/
def MArg.pattern : MArg → Expr
  | .type ty => ty.pattern
  | .size n => sizePattern n

/-- A head whose type names the parameters, with each replaced by its argument. -/
def TyHead.instArgs (args : Array MArg) (head : TyHead) : TyHead :=
  { head with type := head.type.instantiate (args.map (·.pattern)) }

/-- A parameter's type with each parameter replaced by its argument. -/
partial def MTy.instArgs (args : Array MArg) : MTy → MTy
  | .param name k =>
    match args[k]? with
    | some (.type ty) => ty
    | _ => .param name k
  | .arr elem len =>
    let len :=
      if Generic.holeBase ≤ len then
        match args[len - Generic.holeBase]? with
        | some (.size n) => n
        | _ => len
      else len
    .arr (elem.instArgs args) len
  | .ref x target => .ref x (target.instArgs args)
  | .slice x elem => .slice x (elem.instArgs args)
  | .final name ty => .final name (ty.instArgs args)
  | .result e o => .result (e.instArgs args) (o.instArgs args)
  | .pair a b => .pair (a.instArgs args) (b.instArgs args)
  | .struct head fields =>
    .struct (head.instArgs args) (fields.map fun (f, ty) => (f, ty.instArgs args))
  | .enum head ctors =>
    .enum (head.instArgs args) (ctors.map fun (c, ty?) => (c, ty?.map (·.instArgs args)))
  | ty => ty

/-- The element type of a slice parameter of type `param` and that of an argument of type `arg`
lent to it as the slice of all of it: an array or a slice borrowed at least as the parameter is,
or an exclusive slice lent to a shared slice parameter. -/
def lentElem? (param arg : MTy) : Option (MTy × MTy) :=
  match param, arg with
  | .slice x p, .ref y (.arr a _) | .slice x p, .ref y (.slice _ a) | .slice x p, .slice y a =>
    if y || !x then some (p, a) else none
  | _, _ => none

/-- Take the calls of instances recorded since the last call, one for each instance. -/
def takeInstances : CoreM (List InstanceCall) := do
  let calls := (instanceScratchExt.getState (← getEnv)).reverse
  modifyEnv (instanceScratchExt.setState · [])
  return calls.foldl (init := []) fun taken call =>
      if taken.any (·.request == call.request) then taken else taken ++ [call]

/-- Check a call of the generic function `info`. `defer` identifies arguments that carry no type of
their own and are checked last against their parameter's instantiated type once the other arguments
have bound the parameters; `check` checks one argument against an expected type. The arguments
whose parameter types name no parameter are checked against those types, the others without an
expected type, except deferred arguments. The call is of the instance under the bound parameters,
which is recorded. -/
def genericCall (stx : Syntax) (info : FnDecl) (args : Array Term) (defer : Term → Bool)
    (check : Term → Option MTy → StateRefT Nat TermElabM Ex) : StateRefT Nat TermElabM Ex := do
  let mut bound : Array (Option MArg) := Array.replicate info.generic.length none
  let mut checked : Array (Option Ex) := Array.replicate args.size none
  -- the arguments that carry a type bind the parameters
  for (a, i) in args.toList.zipIdx do
    let ty := info.params[i]!.2
    if defer a && !ty.core.closed then
      continue
    let e ← check a (if ty.core.closed then some ty else none)
    if let some next := matchParams bound ty e.ty then
      bound := next
      checked := checked.set! i (some e)
    -- an array or slice lent to a slice parameter binds through its elements, and is checked
    -- again against the parameter's type once the parameters are bound, which lends all of it
    else if let some next := (lentElem? ty e.ty).bind fun (p, a) => matchParams bound p a then
      bound := next
    else
      throwErrorAt a "this argument has type {e.ty.display}, which does not fit the parameter \
        type {ty.display} of `{info.name}`"
  let args' ←
    bound.mapIdxM fun k arg? =>
        match arg? with
        | some arg => pure arg
        | none =>
          throwErrorAt stx "the call does not determine the parameter `{info.generic[k]!.1}` \
        of `{info.name}`"
  -- the numerals, against their parameters' types
  let exs ←
    (args.toList.zipIdx).mapM fun (a, i) => do
        match checked[i]! with
        | some e =>
          pure e
        | none =>
          check a (some (info.params[i]!.2.instArgs args'))
  let coreArgs : List GenericArg := args'.toList.map (·.core)
  unless Generic.argsFitOpen (info.generic.map (·.2)) coreArgs do
    throwErrorAt stx "the arguments of this instance of `{info.name}` do not fit its parameters; \
      a type parameter stands for a type that is not linear and holds no reference, slice or \
      `usize`"
  let request : Instance := { generic := info.sym, args := coreArgs }
  modifyEnv
      (instanceScratchExt.modifyState · ({ fn := info.name, request, args := args'.toList } :: ·))
  return .call info.name (.fn request.symbol) (info.sig.inst coreArgs) exs
      (info.result.instArgs args')

/-- The declared cost of the instance with symbol `sym` among `requests`, from the declaration
record of its generic function, or `none` when `sym` is not one of them. -/
def instanceCost? (env : Environment) (requests : List Instance) (sym : String) : Option Nat := do
  let request ← requests.find? (·.symbol == sym)
  let generic ←
    (declExt.getState env).toList.findSome? fun (_, info) =>
        if info.sym == request.generic && !info.generic.isEmpty then some info else none
  let value := Generic.quantity .w64 (generic.generic.map (·.2)) request.args
  return generic.genericCost.eval value

/-- The bound on the instructions of one call of an instance of the generic function `info`, in
the cost model of declared bounds, as a function of its parameters, with the declared costs of
the functions it calls; an instance it calls costs its generic function's bound with the
callee's parameters replaced by the arguments, which may name `info`'s own parameters. -/
def genericCostOf (env : Environment) (info : LocalFn) : LinExpr :=
  let params := info.generic.map (·.2)
  let instanceCost (call : InstanceCall) : LinExpr :=
    match findFn? env call.fn with
    | some callee =>
      Generic.substPoly .w64 params (callee.generic.map (·.2)) call.request.args callee.genericCost
    | none => .ofNat 0
  let ctx : Generic.BoundCtx :=
    { params, node := .ofNat (Millipede.declaredCostModel.node .w64 info.body.body),
      callee := fun sym =>
        match info.instanceCalls.find? (·.request.symbol == sym) with
        | some call => instanceCost call
        | none => .ofNat (((findSym? env sym).map (·.costBound)).getD 0) }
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

/-- The names that `intro` gives the binders of `genericBinders`, in order. -/
def genericBinderNames (info : FnDecl) : Array Ident :=
  info.generic.toArray.flatMap fun (name, param) =>
    match param with
    | .type _ => #[mkIdent name, mkIdent (name.appendAfter "_data")]
    | .size _ => #[mkIdent name]

/-- The names that `intro` gives the hypotheses of `genericHyps`, in order. -/
def genericHypNames (info : FnDecl) : Array Ident :=
  info.generic.toArray.flatMap fun (name, param) =>
    match param with
    | .type _ => #[mkIdent (name.appendAfter "_fits"), mkIdent (name.appendAfter "_admits")]
    | .size _ => #[mkIdent (name.appendAfter "_fits")]

/-- What the Core statements of a generic function assume of each type parameter `t`, given its
`Data` instance `data`: its Core type is not passed by reference, and the encoding of each of its
values is a value of that type at every width. `Core.Generic.argsFit` gives both of every type an
instance is compiled at, since such a type holds no reference and no `usize`. The second is what a
caller needs to pass a value of the type to a generic callee, whose contract applies to values of
its parameters' types. Each is named after the parameter. -/
def typeParamHyps (name : Name) (t data : Expr) : MetaM (Array (Name × Expr)) := do
  let ty := mkApp2 (mkConst ``Millipede.Data.ty) t data
  let byRef ← mkEq (mkApp (mkConst ``Millipede.Core.Ty.isByRef) ty) (mkConst ``Bool.false)
  let admits ←
    withLocalDeclD `width (mkConst ``Millipede.Core.Width) fun w => do
        withLocalDeclD `x t fun x => do
            let val := mkApp3 (mkConst ``Millipede.Data.toVal) t data x
            mkForallFVars #[w, x]
                (←
                  mkEq (mkApp3 (mkConst ``Millipede.Core.Ty.admits) w ty val) (mkConst ``Bool.true))
  return #[(name.appendAfter "_fits", byRef), (name.appendAfter "_admits", admits)]

/-- The named arguments that instantiate a statement of the generic function `generic` at the
arguments of `call`. -/
def instanceNamedArgs (generic : FnDecl) (call : InstanceCall) :
    TermElabM (Array (TSyntax ``Lean.Parser.Term.namedArgument)) :=
  (generic.generic.zip call.args).toArray.mapM fun ((name, _), arg) => do
    let value : Term ←
      match arg,
        ←
          (match arg with
            | .size n => sizeParamName? n
            | .type _ => pure none) with
      | .type ty, _ =>
        ty.lean
      | .size _, some name =>
        pure (mkIdent name)
      | .size n, none =>
        pure (quote n)
    `(Lean.Parser.Term.namedArgument| ($(mkIdent name) := $value))

/-- The value given for a size parameter as a term of the statements: the local of the size
parameter of the current function whose placeholder `n` is, or the numeral `n`. -/
def sizeArgExpr (n : Nat) : MetaM Expr := do
  let some name ← sizeParamName? n | return mkNatLit n
  let some d := (← getLCtx).findFromUserName? name
    | throwError "the size `{name}` is not in scope"
  return d.toExpr

/-- `fn` applied to the named arguments `named`, or `fn` itself when there are none. -/
def appNamed (fn : Term) (named : Array (TSyntax ``Lean.Parser.Term.namedArgument)) : Term :=
  if named.isEmpty then fn
  else ⟨mkNode ``Lean.Parser.Term.app #[fn, mkNullNode (named.map (·.raw))]⟩

/-- Whether `mp def` states the Core statements of `info`: each function it calls that is not an
extern has them, the generic functions whose instances it calls among them. -/
def coreStated (env : Environment) (info : LocalFn) : Bool :=
  info.callees.all fun c => (findFn? env c).any (·.extern?.isSome) || env.contains (c ++ `coreSpec)

/-- Record the function `info`, whose Core statements are not stated, with its theorems about its
Core term open, and say why. -/
def recordUnstated (info : LocalFn) : CommandElabM (List MessageData) := do
  let specProved := (contractFn? (← getEnv) (info.name ++ `spec)).isSome
  let openClaims := (if specProved then [] else [`spec]) ++ [`denote_eq, `safe, `contract]
  modifyEnv fun env =>
      addLocalFn env
        { info with
          proved := false, openClaims }
  return [m!"the theorems of `{info.name}` about its Core term are not stated, because it calls \
    a function whose Core statements are not stated"]

end Millipede.Meta
