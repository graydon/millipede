module

public import Millipede.Core.Syntax
public import Millipede.Core.Decl
public import Millipede.Core.Generic
public import Millipede.Compile.Unit
public import Millipede.Compile.Linearize
public import Millipede.Compile.Lower
public import Millipede.Compile.Inline
public import Millipede.Compile.Check
public import Millipede.Compile.Borrow
public import Millipede.Backend.Toolchain

/-!
# The driver

`compileUnit` compiles one Core module to a compiled unit, its relocatable object and the
declarations of its exports. Its inputs are the module and the declarations of the functions the
module imports, and nothing else, so the compiler works on one module at a time. It runs the
stages of DESIGN.md in order: the checks, the Core passes, `lower`, `linearize`, the target's
branch pass and register allocation, and the target's selection and encoding. It returns the unit
or refuses the module with a message that starts with the name of the stage that refused.

A call of a symbol the module does not define is checked against the symbol's declaration, and
the inliner sees only the bodies that `inline` declarations publish and those of the module's own
functions marked `inline`. The declaration of each function is computed from its own compiled
code and the declarations of the functions it calls: the cost from `Core.Fn.costBound`, under a
cost model chosen by the widest type the function names, with each callee's declared cost in
place of its name, and the stack from the function's frame and the largest declared stack of its
callees. So an edit of one function's body changes the declaration of no other function, unless
the function is marked `inline`. A function calls only functions before it in its module or
imports, so every callee's declaration is known when the function's is computed.

`compileFlat` runs the stages from `linearize` on, which lets a test compile a Flat module written
by hand.
-/

@[expose] public section

namespace Millipede.Driver

/-- Run one stage, prefixing its refusal with the stage's name. -/
def stage {α : Type} (name : String) (result : Except String α) : Except String α :=
  match result with
  | .ok value => .ok value
  | .error message => .error s!"{name}: {message}"

/-- The checks: the rules of types, signatures, assignment and linearity, then the borrow
checker. -/
def checkModule (width : Core.Width) (module : Core.Module) : Except String Core.Module := do
  Check.module width module
  Borrow.module width module
  return module

/-- The Core passes, which are the inliner alone: each call of a function marked `inline` is
replaced by the function's body, taking the bodies of imported functions from the declarations
that publish them. -/
def corePasses (imports : List Core.Decl) (module : Core.Module) : Except String Core.Module :=
  .ok (Inline.module imports module)

/-- `lower`, from Core to Flat for words of the given width. -/
def lowerModule (width : Core.Width) (module : Core.Module) : Except String Flat.Module :=
  Lower.lower width module

/-- Compile a Flat module: `linearize`, then the target's branch pass and register allocation,
then its selection and encoding. Gives the allocated module and the object. -/
def compileFlatParts (toolchain : Toolchain) (flatModule : Flat.Module) :
    Except String (Lin.Module (Lin.Loc toolchain.Reg) × Obj.Object) := do
  let linModule : Lin.Module Nat := linearize flatModule
  let allocated ← stage "allocate" (toolchain.allocate linModule)
  let object ← stage "emit" (toolchain.emit allocated)
  return (allocated, object)

/-- Compile a Flat module to a relocatable object. -/
def compileFlat (toolchain : Toolchain) (flatModule : Flat.Module) : Except String Obj.Object :=
  (compileFlatParts toolchain flatModule).map (·.2)

/-! ## Calls and declarations -/

mutual
/-- The calls of Millipede functions a term makes, with the signatures they are made at. -/
def expCalls : Core.Exp → List (String × Core.Sig)
  | .call (.fn sym) sig _ => [(sym, sig)]
  | .letIn _ bound body => expCalls bound ++ expCalls body
  | .assign _ rhs => expCalls rhs
  | .seq first second => expCalls first ++ expCalls second
  | .ite _ thenBranch elseBranch => expCalls thenBranch ++ expCalls elseBranch
  | .matchEnum _ arms => armCalls arms
  | .switch _ _ arms dflt => armCalls arms ++ expCalls dflt
  | .loop _ _ _ _ body => expCalls body
  | _ => []
/-- The calls of Millipede functions the arms of a `match` make. -/
def armCalls : Core.ExpList → List (String × Core.Sig)
  | .nil => []
  | .cons arm rest => expCalls arm ++ armCalls rest
end

/-! ## Instances -/

/-- The signature of an instance that a module calls, from its generic function, which is a
function of the module or a declaration it is compiled with, or `none` when neither declares
a generic function of that symbol or the arguments do not fit. -/
def instanceSig (imports : List Core.Decl) (module : Core.Module) (request : Core.Instance) :
    Option Core.Sig :=
  let generic : Option (List Core.GenericParam × Core.Sig) :=
    match module.fns.find? (·.name == request.generic) with
    | some fn => some (fn.params, fn.sig)
    | none => (Core.Decl.find? imports request.generic).bind fun decl =>
      decl.generic.map fun g => (g.params, decl.sig)
  generic.bind fun (params, sig) =>
    if !params.isEmpty && Core.Generic.argsFit params request.args then some (sig.inst request.args)
    else none

/-- The declaration of each instance among `requests` whose generic function is declared among
`imports`, which is what the compile of a caller reads of the instance. -/
def importedInstances (width : Core.Width) (imports : List Core.Decl)
    (requests : List Core.Instance) : Except String (List Core.Decl) :=
  requests.filterMapM fun request =>
    match Core.Decl.find? imports request.generic with
    | some decl => some <$> decl.instantiate width request.args
    | none => pure none

/-- The module the stages after the checks of imports compile: the functions that are not
generic, with each instance the module calls as an import. -/
def concreteModule (imports : List Core.Decl) (module : Core.Module) : Core.Module :=
  { module with
    fns := module.fns.filter (·.params.isEmpty),
    imports := module.imports ++ module.instances.filterMap fun request =>
      (instanceSig imports module request).map (request.symbol, ·) }

/-- Check the module's imports and its calls of symbols it does not define against the
declarations it is compiled with: each import and each such call must have a declaration of the
same signature. A call of a function of the module must come after the function, and an instance
of a generic function of the module comes after the generic function. Every instance the module
calls must have a generic function it defines or imports, under arguments that fit. -/
def checkImports (imports : List Core.Decl) (module : Core.Module) : Except String Unit := do
  for request in module.instances do
    if (instanceSig imports module request).isNone then
      throw s!"the module calls {request.symbol}, an instance of {request.generic}, which is not \
        a generic function it defines or imports, or whose arguments do not fit"
  for (sym, sig) in module.imports do
    match Core.Decl.find? imports sym with
    | none => throw s!"the module imports {sym}, which no declaration it is compiled with declares"
    | some decl =>
      if decl.sig ≠ sig then
        throw s!"the module imports {sym} at a signature that differs from its declaration's"
  let mut defined : List (String × Core.Sig) := []
  for fn in module.fns do
    for (sym, sig) in expCalls fn.body do
      match defined.lookup sym with
      | some own =>
        if own ≠ sig then
          throw s!"{fn.name} calls {sym} at a signature that differs from {sym}'s own"
      | none =>
        match Core.Decl.find? imports sym with
        | none =>
          throw s!"{fn.name} calls {sym}, which neither the module before it nor a declaration \
            it is compiled with defines"
        | some decl =>
          if decl.sig ≠ sig then
            throw s!"{fn.name} calls {sym} at a signature that differs from the declaration of \
              {sym}"
    if fn.params.isEmpty then
      defined := defined ++ [(fn.name, fn.sig)]
    else
      defined := defined ++ module.instances.filterMap fun request =>
        if request.generic == fn.name then
          (instanceSig imports module request).map (request.symbol, ·)
        else none

/-- The symbols a Lin function calls. -/
def calledSymbols {L : Type} (fn : Lin.Fn L) : List String :=
  fn.code.filterMap fun
    | .call sym _ _ => some sym
    | _ => none

/-- The least power of two at or above a number, to which declared bounds are rounded up so that
small edits of a body rarely change them. -/
def powerOfTwoAbove (n : Nat) : Nat := 2 ^ Nat.log2 (2 * n - 1)

/-- A linear function times a number. -/
def scaleLin (k : Nat) (e : Core.LinExpr) : Core.LinExpr :=
  { const := k * e.const, terms := e.terms.map fun term => (term.1, k * term.2) }

/-- The sum of two linear functions. -/
def addLin (a b : Core.LinExpr) : Core.LinExpr :=
  { const := a.const + b.const, terms := a.terms ++ b.terms }

/-- A linear function rounded up: its constant and each coefficient to a power of two. -/
def roundLin (e : Core.LinExpr) : Core.LinExpr :=
  { const := powerOfTwoAbove e.const,
    terms := e.terms.map fun term => (term.1, powerOfTwoAbove term.2) }

/-! ## Cost -/

mutual
/-- The number of nodes of a Core term. -/
def expNodes : Core.Exp → Nat
  | .letIn _ bound body => 1 + expNodes bound + expNodes body
  | .assign _ rhs => 1 + expNodes rhs
  | .seq first second => 1 + expNodes first + expNodes second
  | .ite _ thenBranch elseBranch => 1 + expNodes thenBranch + expNodes elseBranch
  | .matchEnum _ arms => 1 + armNodes arms
  | .switch _ _ arms dflt => 1 + armNodes arms + expNodes dflt
  | .loop _ _ _ _ body => 1 + expNodes body
  | _ => 1
/-- The number of nodes of the arms of a `match`. -/
def armNodes : Core.ExpList → Nat
  | .nil => 0
  | .cons arm rest => expNodes arm + armNodes rest
end

mutual
/-- The types a Core term names. -/
def expTypes : Core.Exp → List Core.Ty
  | .letIn ty bound body => ty :: (expTypes bound ++ expTypes body)
  | .mk ty _ | .ctor ty _ _ => [ty]
  | .call _ sig _ => sig.result :: sig.params
  | .assign _ rhs => expTypes rhs
  | .seq first second => expTypes first ++ expTypes second
  | .ite _ thenBranch elseBranch => expTypes thenBranch ++ expTypes elseBranch
  | .matchEnum _ arms => armTypes arms
  | .switch _ _ arms dflt => armTypes arms ++ expTypes dflt
  | .loop _ _ _ _ body => expTypes body
  | _ => []
/-- The types the arms of a `match` name. -/
def armTypes : Core.ExpList → List Core.Ty
  | .nil => []
  | .cons arm rest => expTypes arm ++ armTypes rest
end

/-- The most words of any type that one function names in its signature and its body, which
holds the bodies of the `inline` functions it calls once the Core passes have run. -/
def maxWords (width : Core.Width) (fn : Core.Fn) : Nat :=
  let tys : List Core.Ty := fn.sig.result :: fn.sig.params ++ expTypes fn.body
  (tys.map fun ty => (ty.size width + 7) / 8).foldl max 0

/-- The cost model of one function, chosen by the widest type it names, so that the declaration
of a function does not depend on the other functions of its module. -/
def fnCostModel (toolchain : Toolchain) (fn : Core.Fn) : Core.CostModel :=
  toolchain.costModel (maxWords toolchain.width fn)

/-- Check that the selected code of a function is no longer than its cost model allows for one
pass over its body: its node count times the cost of a node, and the call's entry and exit. A
longer function would show that the model undercounts. -/
def checkCodeLength (toolchain : Toolchain) (model : Core.CostModel) (core : Core.Fn)
    (allocated : Lin.Fn (Lin.Loc toolchain.Reg)) : Except String Unit := do
  let length ← toolchain.codeLength allocated
  let allowed : Nat := model.node toolchain.width core.body * expNodes core.body + model.entry
  if allowed < length then
    throw s!"the cost model allows {allowed} instructions for one pass over \
      {core.name}, whose code has {length}"

/-- One function as the compile gives it: the function as its module defines it, its Core term
after the Core passes, the cost model it is charged under, and its allocated code. This is
data. -/
structure CompiledFn (toolchain : Toolchain) where
  /-- the function as its module defines it, whose body an `inline` declaration publishes -/
  published : Core.Fn
  /-- the function after the Core passes -/
  core : Core.Fn
  /-- the cost model of the function, chosen by the widest type it names -/
  model : Core.CostModel
  /-- the function after the branch pass and register allocation -/
  allocated : Lin.Fn (Lin.Loc toolchain.Reg)

/-- The bounds of one compiled function before rounding. This is data. -/
structure Bounds where
  /-- the bound on the instructions of one call -/
  cost : Core.LinExpr
  /-- the bound on the stack bytes of one call -/
  stack : Nat
  /-- whether every function the function calls has known bounds -/
  bounded : Bool

/-- The bounds of one compiled function, from the declarations of the functions before it, which
hold every function it may call. Its cost is `Core.Fn.costBound` with each callee's declared cost
in place of the callee's name; its stack is its frame and the largest declared stack of a
function its code calls. A call of a symbol with no declaration is a call of C, whose cost and
stack Millipede does not know, and makes the bounds unbounded. -/
def bounds (toolchain : Toolchain) (known : List Core.Decl) (fn : CompiledFn toolchain) :
    Except String Bounds := do
  let bound : Core.LinExpr := fn.core.costBound fn.model toolchain.width
  let mut cost : Core.LinExpr := { const := bound.const, terms := [] }
  let mut bounded : Bool := true
  for (sym, count) in bound.terms do
    match Core.Decl.find? known sym with
    | none => throw s!"{fn.core.name} calls {sym}, which has no declaration"
    | some callee =>
      cost := addLin cost (scaleLin count callee.cost)
      bounded := bounded && callee.bounded
  let mut calleeStack : Nat := 0
  for sym in calledSymbols fn.allocated do
    match Core.Decl.find? known sym with
    | none => bounded := false
    | some callee =>
      calleeStack := max calleeStack callee.stack
      bounded := bounded && callee.bounded
  return { cost, stack := toolchain.frameBytes fn.allocated + calleeStack, bounded }

/-- The declaration of one compiled function: its bounds, with the cost rounded up, and the body
of a function marked `inline`. -/
def declare (toolchain : Toolchain) (known : List Core.Decl) (fn : CompiledFn toolchain) :
    Except String Core.Decl := do
  let bounds ← bounds toolchain known fn
  return { name := fn.core.name, sig := fn.core.sig, cost := roundLin bounds.cost,
           stack := bounds.stack, bounded := bounds.bounded,
           inlineBody := if fn.published.inline then some fn.published else none }

/-- The declaration of a generic function, from its body and the declarations of the functions
before it, which it may call if they are not generic. It holds the parameters, and its bounds are
functions of the parameters meant to hold for every instance: each node of the body may take the
instructions the cost model gives for the most words any type the body names may have, a loop
multiplies its body by its static bound, and a call adds the callee's declared cost. The stack
allows the frame a word for each node and two for each word of every type the body names, and
the largest declared stack of a callee. The compile of each instance checks its own bounds
against these. -/
def declareGeneric (toolchain : Toolchain) (known : List Core.Decl) (fn : Core.Fn) :
    Except String Core.Decl := do
  let width : Core.Width := toolchain.width
  let sample : List Core.GenericArg := fn.params.map fun
    | .type _ => .type .u64
    | .size _ => .size 1
  if fn.inline then throw s!"{fn.name} is generic, so it is not marked inline"
  unless (fn.inst fn.name sample).closed do
    throw s!"{fn.name} names a placeholder that is none of its parameters"
  let mut bounded : Bool := true
  let mut calleeStack : Nat := 0
  let mut calleeCost : List (String × Core.LinExpr) := []
  for sym in fn.body.callees.eraseDups do
    match Core.Decl.find? known sym with
    | none => throw s!"{fn.name} calls {sym}, which has no declaration"
    | some callee =>
      if callee.generic.isSome then
        throw s!"{fn.name} is generic and calls the generic function {sym}"
      bounded := bounded && callee.bounded
      calleeStack := max calleeStack callee.stack
      calleeCost := (sym, callee.cost) :: calleeCost
  let types : List Core.Ty := fn.sig.result :: fn.sig.params ++ expTypes fn.body
  let typeWords : List Core.LinExpr := types.map (Core.Generic.wordsPoly width fn.params)
  let widest : Core.LinExpr := typeWords.foldl Core.LinExpr.maxCw (.ofNat 0)
  let narrow : Core.CostModel := toolchain.costModel 0
  let perWord : Nat := (toolchain.costModel 1).node width fn.body - narrow.node width fn.body
  let ctx : Core.Generic.BoundCtx :=
    { params := fn.params, node := .ofNat (narrow.node width fn.body) + .ofNat perWord * widest,
      callee := fun sym => (calleeCost.lookup sym).getD (.ofNat 0) }
  let cost : Core.LinExpr := .ofNat narrow.entry + Core.Generic.expBound ctx fn.body
  let stack : Core.LinExpr := .ofNat (128 + 8 * expNodes fn.body + calleeStack) +
    .ofNat 16 * typeWords.foldl (· + ·) (.ofNat 0)
  return { name := fn.name, sig := fn.sig, cost := roundLin cost, stack := 0, bounded,
           generic := some { params := fn.params, stack := roundLin stack } }

/-- What compiling one module gives: the module after the Core passes, after register allocation,
and the relocatable object. This is data. -/
structure UnitParts (toolchain : Toolchain) where
  /-- the module after the Core passes -/
  rewritten : Core.Module
  /-- the module after the branch pass and register allocation -/
  allocated : Lin.Module (Lin.Loc toolchain.Reg)
  /-- the relocatable object -/
  object : Obj.Object

/-- Compile one module against the declarations of the functions it imports, up to its object,
or refuse it with a message naming the stage that refused. Only the functions that are not
generic are compiled, and each instance the module calls is called as an import. -/
def compileUnitParts (toolchain : Toolchain) (imports : List Core.Decl) (module : Core.Module) :
    Except String (UnitParts toolchain) := do
  let instances ← stage "instances" (importedInstances toolchain.width imports module.instances)
  stage "imports" (checkImports (imports ++ instances) module)
  let checked ← stage "check" (checkModule toolchain.width (concreteModule imports module))
  let rewritten ← stage "core passes" (corePasses imports checked)
  let flatModule ← stage "lower" (lowerModule toolchain.width rewritten)
  let (allocated, object) ← compileFlatParts toolchain flatModule
  return { rewritten, allocated, object }

/-- The compiled form of the function `published` of a module whose parts are `parts`, or a
refusal when the compile gave it no code. The code must fit its cost model. -/
def compiledFn (toolchain : Toolchain) (parts : UnitParts toolchain) (published : Core.Fn) :
    Except String (CompiledFn toolchain) := do
  let some core := parts.rewritten.fns.find? (·.name == published.name)
    | throw s!"declare: {published.name} has no Core term"
  let some allocated := parts.allocated.fns.find? (·.name = published.name)
    | throw s!"declare: {published.name} has no compiled code"
  let model : Core.CostModel := fnCostModel toolchain core
  stage "cost" (checkCodeLength toolchain model core allocated)
  return { published, core, model, allocated }

/-- Compile one module against the declarations of the functions it imports, or refuse it with a
message naming the stage that refused. The unit's interface declares every function of the
module, in order. The unit lists the instances the module calls and holds the bodies of the
module's generic functions. -/
def compileUnit (toolchain : Toolchain) (imports : List Core.Decl) (module : Core.Module) :
    Except String CompiledUnit := do
  let parts ← compileUnitParts toolchain imports module
  let mut exports : List Core.Decl := []
  let mut instances : List Core.Decl ←
    importedInstances toolchain.width imports module.instances
  for published in module.fns do
    let known : List Core.Decl := exports.reverse ++ imports ++ instances
    if published.params.isEmpty then
      let fn ← compiledFn toolchain parts published
      exports := (← stage "declare" (declare toolchain known fn)) :: exports
    else
      let decl ← stage "declare" (declareGeneric toolchain known published)
      exports := decl :: exports
      instances := instances ++
        (← stage "instances" (importedInstances toolchain.width [decl] module.instances))
  return { object := parts.object,
           interface := { name := module.name, exports := exports.reverse },
           instances := module.instances.eraseDups,
           generics := module.fns.filter (!·.params.isEmpty), imports }

/-! ## Compiling instances -/

/-- The module of one function that an instance is compiled as: the instance's function, under
its symbol, importing what it calls. -/
def instanceModule (fn : Core.Fn) : Core.Module :=
  { name := fn.name, fns := [fn], imports := (expCalls fn.body).eraseDups }

/-- Compile the instance `request` in the unit `owner` that defines its generic function, from
the body the unit holds, against `known`, the declarations of the functions of `owner`'s module
and of that module's imports. The instance is compiled as a module of one function under the
instance's symbol, and its unit declares it by the declaration its callers read,
`Core.Decl.instantiate`, once its own bounds are checked to be within that declaration's. The
declaration of the generic function must have the signature of the body the unit holds, so the
instance has the signature its declaration gives, as `InstanceBuild.sig` proves. -/
def compileInstance (toolchain : Toolchain) (known : List Core.Decl) (owner : CompiledUnit)
    (request : Core.Instance) : Except String CompiledUnit := do
  let some decl := Core.Decl.find? owner.interface.exports request.generic
    | throw s!"instance: {request.generic} has no declaration"
  let some generic := owner.generics.find? (·.name == request.generic)
    | throw s!"instance: the unit of {request.generic} holds no generic body of it"
  unless decl.sig = generic.sig do
    throw s!"instance: the declaration of {request.generic} differs from its body's signature"
  let promised ← stage "instance" (decl.instantiate toolchain.width request.args)
  let fn : Core.Fn := generic.inst promised.name request.args
  let parts ← compileUnitParts toolchain known (instanceModule fn)
  let actual ← stage "declare" (bounds toolchain known (← compiledFn toolchain parts fn))
  unless actual.cost.terms.isEmpty && actual.cost.const ≤ promised.cost.const do
    throw s!"instance: the cost of {promised.name} exceeds its generic declaration's bound"
  unless actual.stack ≤ promised.stack do
    throw s!"instance: the stack of {promised.name} exceeds its generic declaration's bound"
  unless actual.bounded || !promised.bounded do
    throw s!"instance: {promised.name} calls a function of unknown bounds"
  return { object := parts.object, interface := { name := promised.name, exports := [promised] } }

/-- The units of a program with the units of the instances they call: the driver collects the
instances each unit lists, removes duplicates, and compiles each once in the unit that defines
its generic function, against the declarations of that unit and those its module was compiled
against, which the unit records, and no others. Each
instance's unit follows the unit that defines its generic function, so it comes before every unit
that calls it in link order. An instance whose generic function no unit defines is refused. -/
def withInstances (toolchain : Toolchain) (units : List CompiledUnit) :
    Except String (List CompiledUnit) := do
  let compiled ← (units.flatMap (·.instances)).eraseDups.mapM fun request => do
    let defines (unit : CompiledUnit) : Bool := unit.generics.any (·.name == request.generic)
    let some owner := units.findIdx? defines
      | throw s!"instance: no unit defines the generic function {request.generic}, whose \
          instance {request.symbol} is called"
    -- the owner's own exports and the declarations its module was compiled against, and no
    -- other unit's, so an instance compiles alike whatever else the program links
    let unit := units[owner]!
    return (owner,
      ← compileInstance toolchain (unit.interface.exports ++ unit.imports) unit request)
  return units.zipIdx.flatMap fun (unit, i) =>
    unit :: compiled.filterMap fun (owner, inst) => if owner == i then some inst else none

end Millipede.Driver
