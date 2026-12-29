module

public import Millipede.Core.Decl
public import Millipede.Core.CostCalls
public import Millipede.Core.Generic
public import Millipede.Compile.Unit
public import Millipede.Compile.Linearize
public import Millipede.Compile.Lower
public import Millipede.Compile.Inline
public import Millipede.Compile.Check
public import Millipede.Compile.Borrow
public import Millipede.Compile.LabelCheck
public import Millipede.Compile.LowerCorrect
public import Millipede.Compile.LinCalls
public import Millipede.Backend.Toolchain
public import Millipede.Backend.Realise
public import Millipede.Object.Ledger

/-!
# The driver

`compileUnit` compiles one Core module, against the declarations of the functions it imports and
nothing else, to a compiled unit: its relocatable object and the declarations of its exports. It
runs the checks, the Core passes, `lower`, `linearize`, the target's branch pass and register
allocation, and the target's selection and encoding, and a refusal starts with the stage's name.

A call of a symbol the module does not define is checked against the symbol's declaration, and
the inliner sees only the bodies that `inline` declarations publish and those of the module's own
`inline` functions. A function's declaration is computed from its own code and its callees'
declarations: the cost from `Core.Fn.costBound`, with each callee's declared cost in place of its
name, and the stack from its frame and its callees' declared stacks. So an edit of one body
changes no other function's declaration unless the function is `inline`.
-/

namespace Millipede.Driver

/-- Run one stage, prefixing its refusal with the stage's name. -/
@[expose]
public def stage {α : Type} (name : String) (result : Except String α) : Except String α :=
  match result with
  | .ok v => .ok v
  | .error msg => .error s!"{name}: {msg}"

/-- The checks: types, signatures, assignment and linearity, then the borrow checker. -/
@[expose]
public def checkModule (width : Core.Width) (module : Core.Module) : Except String Core.Module := do
  Check.module width module
  Borrow.module width module
  return module

/-- The Core passes, which are the inliner alone: each call of an `inline` function or small
private function of the module is replaced by its body, which for an imported function comes
from its declaration. -/
@[expose]
public def corePasses (imports : List Core.Decl) (module : Core.Module) :
    Except String Core.Module :=
  .ok (Inline.module imports module)

/-- `lower`, from Core to Flat for words of the given width. -/
@[expose]
public def lowerModule (width : Core.Width) (module : Core.Module) : Except String Flat.Module :=
  Lower.lower width module

/-- Compile a Flat module to its allocated Lin module and its object: `linearize`, the target's
branch pass and register allocation, then its selection and encoding. -/
@[expose]
public def compileFlatParts (toolchain : Toolchain) (flatModule : Flat.Module) :
    Except String (Lin.Module (Lin.Loc toolchain.Reg) × Obj.Object) := do
  let linModule : Lin.Module Nat := linearize flatModule
  let allocated ← stage "allocate" (toolchain.allocate linModule)
  let object ← stage "emit" (toolchain.emit allocated)
  return (allocated, object)

/-! ## Instances -/

/-- The signature of an instance that a module calls, from its generic function in the module or
its imports, or `none` when there is no such generic function or the arguments do not fit. The
arguments of an instance that a generic function calls at its own parameters name their
placeholders. -/
@[expose]
public def instanceSig (imports : List Core.Decl) (module : Core.Module) (request : Core.Instance) :
    Option Core.Sig :=
  let generic : Option (List Core.GenericParam × Core.Sig) :=
    match module.fns.find? (·.name == request.generic) with
    | some fn => some (fn.params, fn.sig)
    | none =>
      (Core.Decl.find? imports request.generic).bind fun decl =>
        decl.generic.map fun g => (g.params, decl.sig)
  generic.bind fun (params, sig) =>
    if !params.isEmpty && Core.Generic.argsFitOpen params request.args then
      some (sig.inst request.args)
    else none

/-- The declaration of each instance among `requests` whose generic function `imports` declares
and whose arguments have no placeholder. -/
@[expose]
public def importedInstances (width : Core.Width) (imports : List Core.Decl)
    (requests : List Core.Instance) : Except String (List Core.Decl) :=
  requests.filterMapM fun request =>
    match Core.Decl.find? imports request.generic, request.closed with
    | some decl, true => some <$> decl.instantiate width request.args
    | _, _ => pure none

/-- The module compiled after the import checks: concrete functions, with the instances they may
call, those without placeholders, as imports. -/
@[expose]
public def concreteModule (imports : List Core.Decl) (module : Core.Module) : Core.Module :=
  { module with
    fns := module.fns.filter (·.params.isEmpty),
    imports :=
      module.imports ++
        (module.instances.filter (·.closed)).filterMap fun request =>
          (instanceSig imports module request).map (request.symbol, ·) }

/-- Whether a module is concrete: it defines no generic function and calls no instance of one. -/
public def concrete (module : Core.Module) : Bool :=
  module.instances.isEmpty && module.fns.all (·.params.isEmpty)

/-- Check that every instance the module calls has a generic function, under arguments that fit. -/
public def checkInstances (imports : List Core.Decl) (module : Core.Module) : Except String Unit :=
  match module.instances.find? fun request => (instanceSig imports module request).isNone with
  | some request =>
    .error
      s!"the module calls {request.symbol}, an instance of {request.generic}, which is not \
      a generic function it defines or imports, or whose arguments do not fit"
  | none => .ok ()

/-- Check that each import of the module has a declaration of the same signature. -/
public def checkImportSigs (imports : List Core.Decl) :
    List (String × Core.Sig) → Except String Unit
  | [] => .ok ()
  | (sym, sig) :: rest => do
    let some decl := Core.Decl.find? imports sym
      | throw s!"the module imports {sym}, which no declaration it is compiled with declares"
    if decl.sig ≠ sig then
      throw s!"the module imports {sym} at a signature that differs from its declaration's"
    checkImportSigs imports rest

/-- What the calls of one function are checked against, which is data: the imports, the module,
and the functions and instances of the module before the function. -/
public structure CallScope where
  /-- the declarations the module is compiled with -/
  imports : List Core.Decl
  /-- the module -/
  module : Core.Module
  /-- the functions of the module before the function that are not generic -/
  earlier : List Core.Fn
  /-- the instances of the generic functions of the module before the function -/
  instances : List (String × Core.Sig)

/-- Whether a symbol is a function or instance before the function or has a declaration. -/
public def CallScope.defines (scope : CallScope) (sym : String) : Bool :=
  scope.earlier.any (·.name == sym) || scope.instances.any (·.1 == sym) ||
    scope.imports.any (·.name == sym)

/-- The scope after `fn`: `fn` when it is not generic, and otherwise the instances of it. -/
@[expose]
public def CallScope.after (scope : CallScope) (fn : Core.Fn) : CallScope :=
  if fn.params.isEmpty then { scope with earlier := scope.earlier ++ [fn] }
  else
    { scope with
      instances :=
        scope.instances ++
          scope.module.instances.filterMap fun request =>
            if request.generic == fn.name then
              (instanceSig scope.imports scope.module request).map (request.symbol, ·)
            else none }

/-- Check that each call of a function is made at its callee's own signature, or at its
declaration's when the callee is not of the module. -/
@[expose]
public def checkCallSigs (scope : CallScope) (fn : Core.Fn) :
    List (String × Core.Sig) → Except String Unit
  | [] => .ok ()
  | (sym, sig) :: rest => do
    match ((scope.earlier.map fun f => (f.name, f.sig)) ++ scope.instances).lookup sym with
    | some own =>
      if own ≠ sig then
        throw s!"{fn.name} calls {sym} at a signature that differs from {sym}'s own"
    | none =>
      match Core.Decl.find? scope.imports sym with
      | none =>
        throw
            s!"{fn.name} calls {sym}, which neither the module before it nor a declaration \
          it is compiled with defines"
      | some decl =>
        if decl.sig ≠ sig then
          throw s!"{fn.name} calls {sym} at a signature that differs from the declaration of {sym}"
        if decl.generic.isSome then
          throw s!"{fn.name} calls the generic function {sym}, which is called only as an instance"
    checkCallSigs scope fn rest

/-- Check that each callee of a function is defined before it or declared, at its signature. -/
@[expose]
public def checkFnCalls (scope : CallScope) (fn : Core.Fn) : Except String Unit :=
  match fn.body.callees.filter (!scope.defines ·) with
  | sym :: _ =>
    .error
      s!"{fn.name} calls {sym}, which neither the module before it nor a declaration it is \
      compiled with defines"
  | [] => checkCallSigs scope fn (Lower.callSites fn.body)

/-- Check the calls of each function of a list, each against the functions before it. -/
@[expose]
public def checkFnsCalls (scope : CallScope) : List Core.Fn → Except String Unit
  | [] => .ok ()
  | fn :: rest =>
    match checkFnCalls scope fn with
    | .error message => .error message
    | .ok () => checkFnsCalls (scope.after fn) rest

/-- Check the module's imports and calls: each import and each call of a symbol the module does
not define has a declaration of the same signature, a call of a function or instance of the module
comes after it, and every instance the module calls has a generic function it defines or imports,
under arguments that fit. -/
@[expose]
public def checkImports (imports : List Core.Decl) (module : Core.Module) : Except String Unit :=
  -- the instances of imported generic functions with placeholders, which only generic functions
  -- call and which no declaration declares
  let opened : List (String × Core.Sig) :=
    (module.instances.filter fun request =>
          !request.closed && !module.fns.any (·.name == request.generic)).filterMap
      fun request => (instanceSig imports module request).map (request.symbol, ·)
  match checkInstances imports module, checkImportSigs imports module.imports with
  | .error message, _ => .error message
  | .ok (), .error message => .error message
  | .ok (), .ok () =>
    checkFnsCalls { imports, module, earlier := [], instances := opened } module.fns

/-- Check that each body an import publishes calls only functions the imports declare, and none
that is generic, so that the module is compiled against the declarations of every function a body
it may inline calls, whether or not the inliner can substitute it. -/
@[expose]
public def checkPublishedCalls (imports : List Core.Decl) : Except String Unit :=
  match
    ((imports.filterMap (·.inlineBody)).flatMap (·.body.callees)).find? fun sym =>
      !imports.any fun decl => decl.name == sym && decl.generic.isNone with
  | some sym =>
    .error
      s!"an inline function the module imports calls {sym}, which no \
      declaration the module is compiled with declares"
  | none => .ok ()

/-- The least power of two at or above a number, to which declared bounds are rounded up so that
small edits of a body rarely change them. -/
@[expose]
public def powerOfTwoAbove (n : Nat) : Nat :=
  2 ^ Nat.log2 (2 * n - 1)

/-- A linear function rounded up: its constant and each coefficient to a power of two. -/
@[expose]
public def roundLin (e : Core.LinExpr) : Core.LinExpr :=
  { const := powerOfTwoAbove e.const,
    terms := e.terms.map fun term => (term.1, powerOfTwoAbove term.2) }

/-- A linear function in the sizes of the arguments rounded up: its constant to a power of two,
and each coefficient that is not zero. -/
@[expose]
public def roundSized (b : Core.SizeLin) : Core.SizeLin :=
  ⟨powerOfTwoAbove b.const, b.perArg.map fun c => if c = 0 then 0 else powerOfTwoAbove c⟩

/-! ## Cost -/

/-- The functions a Core term calls in the body of a loop, each once for every call. -/
public def loopCallees : Core.Exp → List String
  | .letIn _ a b | .seq a b | .ite _ a b => loopCallees a ++ loopCallees b
  | .assign _ rhs => loopCallees rhs
  | .loop _ _ _ _ body => body.callees
  | .matchEnum _ arms => armCallees arms
  | .switch _ _ arms dflt => armCallees arms ++ loopCallees dflt
  | _ => []
where
  /-- The functions the arms of a `match` call in the body of a loop. -/
  armCallees : Core.ExpList → List String
    | .nil => []
    | .cons arm rest => loopCallees arm ++ armCallees rest

/-- The types a Core term names. -/
public def expTypes : Core.Exp → List Core.Ty
  | .letIn ty bound body => ty :: (expTypes bound ++ expTypes body)
  | .mk ty _ | .ctor ty _ _ => [ty]
  | .call _ sig _ => sig.result :: sig.params
  | .seq a b | .ite _ a b => expTypes a ++ expTypes b
  | .assign _ rhs | .loop _ _ _ _ rhs => expTypes rhs
  | .matchEnum _ arms => armTypes arms
  | .switch _ _ arms dflt => armTypes arms ++ expTypes dflt
  | _ => []
where
  /-- The types the arms of a `match` name. -/
  armTypes : Core.ExpList → List Core.Ty
    | .nil => []
    | .cons arm rest => expTypes arm ++ armTypes rest

/-- The most words of any type that a function names, in its signature or its inlined body. -/
public def maxWords (width : Core.Width) (fn : Core.Fn) : Nat :=
  let tys : List Core.Ty := fn.sig.result :: fn.sig.params ++ expTypes fn.body
  (tys.map fun ty => (ty.size width + width.bytes - 1) / width.bytes).foldl max 0

/-- The cost model of one function, chosen by the widest type it names and nothing else. -/
public def fnCostModel (toolchain : Toolchain) (fn : Core.Fn) : Core.CostModel :=
  toolchain.costModel (maxWords toolchain.width fn)

/-- Check that every cycle of a function's allocated code charges cost, so that a run takes at most
`Lin.tickSpan` steps for each unit of cost it charges, on which its declared cost rests, and that
its selected code is no longer than its cost model allows for one pass over its body, which the
bound a generic function declares for its instances rests on. -/
@[expose]
public def checkCodeLength (toolchain : Toolchain) (model : Core.CostModel) (core : Core.Fn)
    (allocated : Lin.Fn (Lin.Loc toolchain.Reg)) : Except String Unit := do
  if (Lin.tickSpan allocated.code).isNone then
    throw s!"the code of {core.name} has a cycle that charges no cost"
  let length ← toolchain.codeLength allocated
  let allowed : Nat :=
    model.node toolchain.width core.body * Inline.expNodes core.body + model.entry
  if allowed < length then
    throw
        s!"the cost model allows {allowed} instructions for one pass over \
      {core.name}, whose code has {length}"

/-- One function as the compile gives it, which is data, from its definition to its code. -/
public structure CompiledFn (toolchain : Toolchain) where
  /-- the function as its module defines it, whose body an `inline` declaration publishes -/
  published : Core.Fn
  /-- the function after the Core passes -/
  core : Core.Fn
  /-- the cost model of the function, chosen by the widest type it names -/
  model : Core.CostModel
  /-- the function after the branch pass and register allocation -/
  allocated : Lin.Fn (Lin.Loc toolchain.Reg)

/-- The bounds of one compiled function before rounding. This is data. -/
public structure Bounds where
  /-- the bound on the instructions of one call -/
  cost : Core.LinExpr
  /-- the bound on the stack bytes of one call -/
  stack : Nat
  /-- whether every function the function calls has known bounds -/
  bounded : Bool
  /-- the bound on the instructions of one call, linear in the sizes of its arguments, when
  every callee's cost is a number -/
  sizeCost : Core.SizeLin

/-- The stack bytes the call of a C function leaves, its return address, of which no target's call
leaves more than 16 bytes. It is charged for a C function without a declaration, and added to the
declared stack of one with a declaration. -/
@[expose]
public def cStack : Nat :=
  16

/-- The declaration a call of a C function is bounded by, from what its `mp extern c` declares:
the cost of one call and the stack the function uses besides its return address, both trusted. A
call of a function that declares only one of them, or neither, makes its caller unbounded, so the
declaration says that it does not bound a call. -/
public def cDecl (name : String) (sig : Core.Sig) (cost stack : Option Nat) : Core.Decl :=
  { name, sig, cost := { const := cost.getD 0, terms := [] }, stack := cStack + stack.getD 0,
    bounded := cost.isSome && stack.isSome }

/-- The machine steps of `Link.machineBound` as a linear function in the sizes of the arguments,
for units of cost `ticks` linear in them: twice the selected code's `length` instructions for the
prologue, plus `maxInstrLen` twice for one span, and for each unit of cost once more for each step
of its span, with the callees' `calls.perTick`. -/
@[expose]
public def sizedCost (ticks : Core.SizeLin) (span length maxInstrLen : Nat)
    (calls : Lin.CallBound) : Core.SizeLin :=
  .plus (2 * length + span * (2 * maxInstrLen) + calls.entry)
    (.scale (span * (2 * maxInstrLen) + calls.perTick) ticks)

/-- The Millipede functions that the term of a function calls with no declaration among
`known`. -/
public def undeclaredCalls {toolchain : Toolchain} (known : List Core.Decl)
    (fn : CompiledFn toolchain) : List String :=
  fn.core.body.callees.filter fun sym => (Core.Decl.find? known sym).isNone

/-- The declared cost of the callee `sym` among `known`, which a call of it takes at most. -/
@[expose]
public def declaredCost (known : List Core.Decl) (sym : String) : Nat :=
  ((Core.Decl.find? known sym).map (·.cost.const)).getD 0

/-- The charge of a call of `sym` from the function `core` in the sizes it passes: the most the
callee's cost in the sizes of its arguments gives at the bounds `Core.Fn.allowed` finds for the
calls of `core`, when it has such a cost, each call has such bounds and the most is less than its
declared cost. -/
@[expose]
public def sizedCharge (known : List Core.Decl) (core : Core.Fn) (sym : String) : Option Nat := do
  let callee ← Core.Decl.find? known sym
  let sized ← callee.sizeCost
  let each ← (core.allowed sym).mapM sized.evalWithin
  let charge := each.foldr max 0
  if charge < callee.cost.const then
    some charge
  else
    none

/-- The cost a call of `sym` from the function `core` is charged: `sizedCharge` when it is a
number, and the declared cost otherwise. -/
@[expose]
public def chargedCost (known : List Core.Decl) (core : Core.Fn) (sym : String) : Nat :=
  (sizedCharge known core sym).getD (declaredCost known sym)

/-- The bounds of one compiled function, from the declarations of the functions before it. The
cost is twice the selected code's length for the prologue, plus `(ticks + 1) * span` times twice
the longest selected pattern of any Lin instruction (`maxInstrLen`), plus what `Lin.callBound`
finds the callees may cost: the charge `chargedCost` of each callee called outside a loop once,
and of each callee called in a loop once for each unit of cost. This bounds the machine steps of a
call by `Link.machineBound`: a function charges at most `Lower.tickBound` units of cost, its code
at most `Lin.tickSpan` steps of Lin per unit, and each step of Lin at most twice `maxInstrLen`
machine steps. The stack is the frame and the callees' largest declared stack. A C function has a
declaration among them, which bounds a call only when it declares its cost and its stack. A call
of a callee that does not bound a call, or of a C function without a declaration, makes the bounds
unbounded, and charges `cStack` for the stack of a C function without one. The bound in the sizes
of the arguments is the same with `Lower.tickSized` for `Lower.tickBound`. -/
@[expose]
public def bounds (toolchain : Toolchain) (known : List Core.Decl) (fn : CompiledFn toolchain) :
    Except String Bounds := do
  if let sym :: _ := undeclaredCalls known fn then
    throw s!"{fn.core.name} calls {sym}, which has no declaration"
  let length ← toolchain.codeLength fn.allocated
  let maxLen : Nat := toolchain.maxInstrLen fn.allocated
  let flatFn ← Lower.lowerFn toolchain.width fn.core
  let some calls := Lin.callBound fn.allocated.code (chargedCost known fn.core)
    | throw s!"the calls of {fn.core.name} have no bound"
  let ticks : Nat := Lower.tickBound toolchain.width fn.core flatFn
  let span := (Lin.tickSpan fn.allocated.code).getD 0
  let callees : List (Option Core.Decl) :=
    (Backend.callSyms fn.allocated.code).map (Core.Decl.find? known)
  let calleeTerms : List Core.LinExpr :=
    callees.map fun callee => (callee.map (·.cost)).getD ⟨0, []⟩
  let calleeStack : Nat :=
    (callees.map fun callee => (callee.map (·.stack)).getD cStack).foldr max 0
  return {
      cost :=
        {
          const :=
            2 * length + (ticks + 1) * span * (2 * maxLen) + calls.entry + calls.perTick * ticks,
          terms := calleeTerms.flatMap fun c => c.terms.map fun t => (t.1, (ticks + 1) * t.2) },
      stack := toolchain.frameBytes fn.allocated + calleeStack,
      bounded := callees.all fun callee => callee.any (·.bounded),
      sizeCost := sizedCost (Lower.tickSized fn.core flatFn) span length maxLen calls }

/-- The C functions the units call, each with the cost and stack its declaration states, which the
ledger lists as trusted: a function the units were not compiled against a declaration of, or
whose declaration does not state both, has neither. -/
public def cFunctions (units : List CompiledUnit) : List Ledger.CFunction :=
  (units.flatMap fun unit =>
      unit.cImports.map fun sym =>
        let declared := (Core.Decl.find? unit.imports sym).filter (·.bounded)
        { symbol := sym, cost := declared.map (·.cost.const),
          stack := declared.map (·.stack - cStack) }).eraseDups

/-- The declaration of one compiled function: its bounds, rounded up, with the bound in the sizes
of its arguments when its cost is a number, and an `inline` body. -/
@[expose]
public def declare (toolchain : Toolchain) (known : List Core.Decl) (fn : CompiledFn toolchain) :
    Except String Core.Decl := do
  let bounds ← bounds toolchain known fn
  return { name := fn.core.name, sig := fn.core.sig, cost := roundLin bounds.cost,
           stack := bounds.stack, bounded := bounds.bounded,
           inlineBody := if fn.published.inline then some fn.published else none,
           labels := fn.published.labels.map (·.own),
           sizeCost :=
             if bounds.bounded && bounds.cost.terms.isEmpty then some (roundSized bounds.sizeCost)
             else none }

/-- The declared cost and stack of a callee of the generic function with parameters `params`, as
functions of them: a function's own, or for an instance among `requests`, which may name the
placeholders of `params`, its generic function's at the instance's arguments. -/
public def calleeBounds (width : Core.Width) (known : List Core.Decl)
    (requests : List Core.Instance) (params : List Core.GenericParam) (sym : String) :
    Except String (Core.Decl × Core.LinExpr) :=
  match Core.Decl.find? known sym, requests.find? (·.symbol == sym) with
  | some callee, _ =>
    if callee.generic.isSome then .error s!"{sym} is generic and is called only as an instance"
    else .ok (callee, .ofNat callee.stack)
  | none, some request =>
    match Core.Decl.find? known request.generic with
    | some { generic := some g, cost, sig, bounded, .. } =>
      let subst := Core.Generic.substPoly width params g.params request.args
      .ok ({ name := sym, sig, cost := subst cost, stack := 0, bounded }, subst g.stack)
    | _ => .error s!"{sym} is an instance of {request.generic}, which has no generic declaration"
  | none, none => .error s!"{sym} has no declaration"

/-- Largest machine-instruction count any single `Lin` instruction of a generic body's lowered code
may select to: `8` for scalar/memory instructions, `8 + 3 * (params + 2)` for calls, and `32`
for system calls. -/
@[expose]
public def expMaxInstrLen : Core.Exp → Nat
  | .call (.syscall _) _ _ => 32
  | .call _ sig _ => max 8 (8 + 3 * (sig.params.length + 2))
  | .letIn _ a b | .seq a b | .ite _ a b => max (expMaxInstrLen a) (expMaxInstrLen b)
  | .assign _ rhs | .loop _ _ _ _ rhs => expMaxInstrLen rhs
  | .matchEnum _ arms => armsMaxInstrLen arms
  | .switch _ _ arms dflt => max (armsMaxInstrLen arms) (expMaxInstrLen dflt)
  | _ => 8
where armsMaxInstrLen : Core.ExpList → Nat
    | .nil => 8
    | .cons arm rest => max (expMaxInstrLen arm) (armsMaxInstrLen rest)

/-- Whether a Core type is a scalar or a reference, whose values are at most one or two words and
never use a copy or zero word loop. -/
@[expose]
public def isWordOrRef : Core.Ty → Bool
  | .scalar _ | .ref _ _ => true
  | _ => false

/-- Bound on `flatFn.work` for a generic body: `64` per `div`/`mod` on 32-bit targets, plus the
words of each non-scalar, non-reference local or constructed type that is not a bare by-value
parameter type (which `Check.fn` bounds to one word). -/
@[expose]
public def expWorkBound (width : Core.Width) (fn : Core.Fn) : Core.LinExpr :=
  let divWork : Nat :=
    match width with
    | .w32 => 64 * countDivs fn.body
    | .w64 => 0
  let localTypes : List Core.Ty :=
    (expTypes fn.body).filter fun ty =>
      !isWordOrRef ty && !fn.sig.params.contains ty && !(ty.closed && ty.size width ≤ 64)
  let scale : Nat :=
    match width with
    | .w32 => 2
    | .w64 => 1
  let copyWork : Core.LinExpr :=
    (localTypes.map (Core.Generic.wordsPoly width fn.params)).foldl (· + ·) (.ofNat 0)
  .ofNat divWork + .ofNat scale * copyWork
where
  countDivs : Core.Exp → Nat
    | .bin op _ _ _ => if op == .div || op == .mod then 1 else 0
    | .letIn _ a b | .seq a b | .ite _ a b => countDivs a + countDivs b
    | .assign _ rhs | .loop _ _ _ _ rhs => countDivs rhs
    | .matchEnum _ arms => countDivsArms arms
    | .switch _ _ arms dflt => countDivsArms arms + countDivs dflt
    | _ => 0
  countDivsArms : Core.ExpList → Nat
    | .nil => 0
    | .cons arm rest => countDivs arm + countDivsArms rest

/-- The declaration of a generic function, from its body and the declarations of the functions
before it, which it may call if they are not generic, and of the instances among `requests` it
calls. Its bounds are functions of the parameters, meant to hold for every instance. Its cost is
the bound `bounds` gives an instance, with each quantity of the instance's code estimated from the
body: the length of the code by what the cost model allows for one pass over the body, which
`checkCodeLength` checks of every function, its span by the `Lin` instructions one node may emit
before the next tick, its `maxInstrLen` by `expMaxInstrLen`, its units of cost by
`Lower.tickBound` with `expWorkBound`, and its callees by the declared cost of each call, and of
each call in a loop once more for each unit; and the whole twice, since an instance's declaration
rounds its bound up to a power of two. Nothing trusts these estimates: the compile of each instance
checks its own declaration against this one. -/
@[expose]
public def declareGeneric (toolchain : Toolchain) (known : List Core.Decl)
    (requests : List Core.Instance) (fn : Core.Fn) : Except String Core.Decl := do
  let width : Core.Width := toolchain.width
  let sample : List Core.GenericArg :=
    fn.params.map fun
      | .type _ => .type .u64
      | .size _ => .size 1
  if fn.inline then
    throw s!"{fn.name} is generic, so it is not marked inline"
  unless (fn.inst fn.name sample).closed do
    throw s!"{fn.name} names a placeholder that is none of its parameters"
  let mut bounded : Bool := true
  let mut calleeStack : Core.LinExpr := .ofNat 0
  let mut calleeCost : List (String × Core.LinExpr) := []
  for sym in fn.body.callees.eraseDups do
    match calleeBounds width known requests fn.params sym with
    | .error message =>
      throw s!"{fn.name} calls {message}"
    | .ok (callee, stack) =>
      bounded := bounded && callee.bounded
      calleeStack := calleeStack.maxCw stack
      calleeCost := (sym, callee.cost) :: calleeCost
  let types : List Core.Ty := fn.sig.result :: fn.sig.params ++ expTypes fn.body
  let typeWords : List Core.LinExpr := types.map (Core.Generic.wordsPoly width fn.params)
  let widest : Core.LinExpr := typeWords.foldl Core.LinExpr.maxCw (.ofNat 0)
  let narrow : Core.CostModel := toolchain.costModel 0
  let perWord : Nat := (toolchain.costModel 1).node width fn.body - narrow.node width fn.body
  let wordScale : Nat :=
    match width with
    | .w32 => 2
    | .w64 => 1
  let node : Core.LinExpr :=
    .ofNat (narrow.node width fn.body) + .ofNat (perWord * wordScale) * widest
  let nodes : Nat := Inline.expNodes fn.body
  let length : Core.LinExpr := node * .ofNat nodes + .ofNat narrow.entry
  let hasLargeCopy : Bool :=
    (expTypes fn.body).any fun ty =>
      !isWordOrRef ty && !fn.sig.params.contains ty && !(ty.closed && ty.size width ≤ 8)
  let maxLen : Nat := expMaxInstrLen fn.body
  let span : Nat := max (if hasLargeCopy then 40 else 16) maxLen
  let steps : Core.LinExpr :=
    .ofNat 2 +
      Core.Generic.expBound { params := fn.params, node := .ofNat 1, callee := fun _ => .ofNat 0 }
        fn.body
  let ticks : Core.LinExpr := (expWorkBound width fn + .ofNat 1) * steps
  let sumCosts (syms : List String) : Core.LinExpr :=
    (syms.map fun sym => (calleeCost.lookup sym).getD (.ofNat 0)).foldl (· + ·) (.ofNat 0)
  let cost : Core.LinExpr :=
    .ofNat 2 *
      (.ofNat 2 * length + (ticks + .ofNat 1) * .ofNat (span * (2 * maxLen)) +
        sumCosts fn.body.callees +
        sumCosts (loopCallees fn.body) * ticks)
  let stack : Core.LinExpr :=
    .ofNat (128 + 8 * nodes) + calleeStack + .ofNat 16 * typeWords.foldl (· + ·) (.ofNat 0)
  return { name := fn.name, sig := fn.sig, cost := roundLin cost, stack := 0, bounded,
           generic := some { params := fn.params, stack := roundLin stack },
           labels := fn.labels.map (·.own) }

/-- Check that the code of a function calls only the functions its term after the Core passes
calls, of Millipede or of C, and the functions through which the system takes system calls, so
that its declaration accounts for the stack of every call of a Millipede function. -/
@[expose]
public def checkCodeCalls (toolchain : Toolchain) (core : Core.Fn)
    (code : List (Lin.Instr (Lin.Loc toolchain.Reg))) : Except String Unit :=
  let services : List String := (toolchain.os.serviceCalls.getD []).map (·.2)
  match
    (Backend.callSyms code).find? fun sym =>
      !(core.body.callees.contains sym || (Lower.externSites core.body).any (·.1 == sym) ||
          services.contains sym) with
  | some sym => .error s!"the code of {core.name} calls {sym}, which its Core term does not call"
  | none => .ok ()

/-- Check that the data block of each function of a Flat module needs an alignment that divides
16, which the frame gives it. -/
@[expose]
public def checkDataAlign (flatModule : Flat.Module) : Except String Unit :=
  match flatModule.fns.find? fun fn => 16 % fn.dataAlign != 0 with
  | some fn => .error s!"the data block of {fn.name} needs an alignment of {fn.dataAlign} bytes"
  | none => .ok ()

/-! ## The checks after the Core passes -/

/-- Check one function after the Core passes, as `lower` needs it: the rules of types with the
signatures its own calls are made at, the borrow checker, and the agreement of the target's model
of each system call it makes with Core's view of it. The Core passes rewrite bodies, so the checks
of the module as written do not cover the bodies `lower` sees. -/
@[expose]
public def recheckFn (toolchain : Toolchain) (fn : Core.Fn) : Except String Unit :=
  match Check.fn toolchain.width (Lower.callSites fn.body) fn, Borrow.fn toolchain.width fn with
  | .ok (), .ok () =>
    match (Lower.syscallSites fn.body).find? fun call => !toolchain.syscallAgrees call.1 call.2 with
    | some call =>
      .error
        s!"function {fn.name}: system call {call.1} at a signature whose \
        buffers the target's model of it does not pass"
    | none => .ok ()
  | .error message, _ => .error message
  | .ok (), .error message => .error message

/-- Check each function of a list after the Core passes. -/
@[expose]
public def recheckFns (toolchain : Toolchain) : List Core.Fn → Except String Unit
  | [] => .ok ()
  | fn :: rest =>
    match recheckFn toolchain fn with
    | .error message => .error message
    | .ok () => recheckFns toolchain rest

/-- The instances of the module's own generic functions it calls, with their signatures. -/
@[expose]
public def ownInstances (imports : List Core.Decl) (module : Core.Module) :
    List (String × Core.Sig) :=
  module.instances.filterMap fun request =>
    if module.fns.any (·.name == request.generic) then
      (instanceSig imports module request).map (request.symbol, ·)
    else none

/-- Check a module after the Core passes: each call is made at its callee's signature, of a
function before it, an instance of the module or a declaration the module is compiled with, and
each function passes the checks `lower` relies on. The inliner brings the calls of the bodies it
substitutes into the functions it substitutes them in, so their calls are checked again. -/
@[expose]
public def recheckModule (toolchain : Toolchain) (scope : CallScope) (rewritten : Core.Module) :
    Except String Unit :=
  match checkFnsCalls scope rewritten.fns with
  | .error message => .error message
  | .ok () => recheckFns toolchain rewritten.fns

/-! ## One module -/

/-- What compiling one module up to its object gives, which is data. -/
public structure UnitParts (toolchain : Toolchain) where
  /-- the module after the Core passes -/
  rewritten : Core.Module
  /-- the module after the branch pass and register allocation -/
  allocated : Lin.Module (Lin.Loc toolchain.Reg)
  /-- the relocatable object -/
  object : Obj.Object

/-- Compile one module up to its object. Only the functions that are not generic are compiled,
each instance the module calls is called as an import, and the module is checked as written and
again after the Core passes, as is each body an import publishes before the inliner uses it. -/
@[expose]
public def compileUnitParts (toolchain : Toolchain) (imports : List Core.Decl)
    (module : Core.Module) : Except String (UnitParts toolchain) := do
  let instances ← stage "instances" (importedInstances toolchain.width imports module.instances)
  let allImports := imports ++ instances
  stage "imports" (checkImports allImports module)
  stage "imports" (recheckFns toolchain (imports.filterMap (·.inlineBody)))
  stage "imports" (checkPublishedCalls imports)
  let checked ← stage "check" (checkModule toolchain.width (concreteModule imports module))
  stage "labels" (LabelCheck.module allImports module)
  let rewritten ← stage "core passes" (corePasses imports checked)
  stage "check after the core passes"
      (recheckModule toolchain
        { imports := allImports, module := rewritten, earlier := [],
          instances := ownInstances imports module }
        rewritten)
  let flatModule ← stage "lower" (lowerModule toolchain.width rewritten)
  stage "lower" (checkDataAlign flatModule)
  let (allocated, object) ← compileFlatParts toolchain flatModule
  return { rewritten, allocated, object }

/-- What the optimiser did to each function of a module, for the target `toolchain`: the counts of
Lin instructions before and after each pass, then the count after allocation and the count of
machine instructions, one line per function. It compiles the module again through `linearize`
without the checks of `compileUnitParts`, so it is for a module that compiled. -/
public def optReport (toolchain : Toolchain) (imports : List Core.Decl) (module : Core.Module) :
    Except String (List String) := do
  let rewritten ← corePasses imports (concreteModule imports module)
  let linModule : Lin.Module Nat := linearize (← lowerModule toolchain.width rewritten)
  let allocated ← toolchain.allocate linModule
  (linModule.fns.zip allocated.fns).mapM fun (fn, allocatedFn) => do
      let length ← toolchain.codeLength allocatedFn
      let passes : String := ", ".intercalate (toolchain.optReport fn)
      return s!"{fn.name}: {passes}, allocation {allocatedFn.code.length}, machine {length}"

/-- The compiled form of the function `published` among `parts`, whose code fits its cost model. -/
@[expose]
public def compiledFn (toolchain : Toolchain) (parts : UnitParts toolchain) (published : Core.Fn) :
    Except String (CompiledFn toolchain) := do
  let some core := parts.rewritten.fns.find? (·.name == published.name)
    | throw s!"declare: {published.name} has no Core term"
  let some allocated := parts.allocated.fns.find? (·.name = published.name)
    | throw s!"declare: {published.name} has no compiled code"
  let model : Core.CostModel := fnCostModel toolchain core
  stage "calls" (checkCodeCalls toolchain core allocated.code)
  stage "cost" (checkCodeLength toolchain model core allocated)
  return { published, core, model, allocated }

/-- What a module's declarations are computed against, which is data. -/
public structure DeclScope (toolchain : Toolchain) where
  /-- the compile up to the object -/
  parts : UnitParts toolchain
  /-- the declarations the module is compiled with -/
  imports : List Core.Decl
  /-- the module -/
  module : Core.Module

/-- The declarations known when a function is declared, which is data. -/
public structure KnownDecls where
  /-- the declarations of the functions before it -/
  exports : List Core.Decl
  /-- the declarations of the instances it may call -/
  instances : List Core.Decl

/-- Declare each function of a list against the declarations known before it, in order. -/
@[expose]
public def declareFns (toolchain : Toolchain) (scope : DeclScope toolchain) (known : KnownDecls) :
    List Core.Fn → Except String (List Core.Decl)
  | [] => .ok []
  | published :: rest => do
    let decls : List Core.Decl := known.exports ++ scope.imports ++ known.instances
    if published.params.isEmpty then
      let fn ← compiledFn toolchain scope.parts published
      let decl ← stage "declare" (declare toolchain decls fn)
      let later ← declareFns toolchain scope { known with exports := known.exports ++ [decl] } rest
      return decl :: later
    else
      let decl ← stage "declare" (declareGeneric toolchain decls scope.module.instances published)
      let more ← stage "instances" (importedInstances toolchain.width [decl] scope.module.instances)
      let later ←
        declareFns toolchain scope
            { exports := known.exports ++ [decl], instances := known.instances ++ more } rest
      return decl :: later

/-- The C functions the functions of a module call. -/
@[expose]
public def cImports (module : Core.Module) : List String :=
  module.fns.flatMap fun fn => (Lower.externSites fn.body).map (·.1)

/-- Check that an object defines as global symbols only the functions its module declares. -/
@[expose]
public def checkDefines (object : Obj.Object) (exports : List Core.Decl) : Except String Unit :=
  match object.definedGlobals.filter fun sym => !exports.any (·.name == sym) with
  | [] => .ok ()
  | sym :: _ => .error s!"emit: the object defines {sym}, which the module does not declare"

/-- For each generic function among `fns`, the instances among `instances` whose symbols its body
calls. -/
public def genericCallsOf (fns : List Core.Fn) (instances : List Core.Instance) :
    List (String × List Core.Instance) :=
  (fns.filter (!·.params.isEmpty)).map fun fn =>
    (fn.name, instances.filter fun request => fn.body.callees.contains request.symbol)

/-- Compile one module against the declarations of the functions it imports. The unit's interface
declares every function of the module, in order, and the unit lists the C functions and instances
the module calls, holds the bodies of its generic functions and records the instances each of
them calls. -/
@[expose]
public def compileUnit (toolchain : Toolchain) (imports : List Core.Decl) (module : Core.Module) :
    Except String CompiledUnit := do
  let parts ← compileUnitParts toolchain imports module
  let instances ← importedInstances toolchain.width imports module.instances
  let exports ←
    declareFns toolchain { parts, imports, module } { exports := [], instances } module.fns
  checkDefines parts.object exports
  let insts := module.instances.eraseDups
  return { object := parts.object, interface := { name := module.name, exports },
           cImports := cImports parts.rewritten, instances := insts,
           generics := module.fns.filter (!·.params.isEmpty),
           genericCalls := genericCallsOf module.fns insts, imports }

/-! ## Compiling instances -/

/-- The module of one function that an instance is compiled as: the instance's function, under
its symbol, importing what it calls. -/
@[expose]
public def instanceModule (fn : Core.Fn) : Core.Module :=
  { name := fn.name, fns := [fn], imports := (Lower.callSites fn.body).eraseDups }

/-- The symbol that an instance at `args` of a generic function of the unit `owner` calls in place
of `sym`: for an instance `request` that the unit lists, the symbol of `request.inst args`, whose
arguments have `args` in place of the placeholders of the generic function's parameters, and
otherwise `sym`. -/
@[expose]
public def instanceCallee (owner : CompiledUnit) (args : List Core.GenericArg) (sym : String) :
    String :=
  match owner.instances.find? (·.symbol == sym) with
  | some request => (request.inst args).symbol
  | none => sym

/-- The instance `request` of a generic function of the unit `owner`: the body the unit holds at
the instance's arguments, under the symbol `name`, calling each instance its body calls at the
same arguments. -/
@[expose]
public def instanceFn (owner : CompiledUnit) (generic : Core.Fn) (name : String)
    (request : Core.Instance) : Core.Fn :=
  (generic.inst name request.args).renameCalls (instanceCallee owner request.args)

/-- The instances that the instance `request` of a generic function of the unit `owner` calls: those
the unit records for the generic function, at the instance's arguments. -/
private def nestedInstances (owner : CompiledUnit) (request : Core.Instance) : List Core.Instance :=
  ((owner.genericCalls.lookup request.generic).getD []).map (·.inst request.args)

/-- Compile the instance `request` in the unit `owner` that defines its generic function, from
the body the unit holds, against `known`, the declarations of the functions of `owner`'s module,
of that module's imports and of the instances the body calls at the instance's arguments. The
public instance is compiled as a module of one function under the instance's symbol, and its unit
declares it by the declaration its callers read, `Core.Decl.instantiate`, once the declaration
`declare` computes from its code is checked to be within that one. The declaration of the generic
function must have the signature of the body the unit holds, so the instance has the signature its
declaration gives, as `InstanceBuild.sig` proves. -/
@[expose]
public def compileInstance (toolchain : Toolchain) (known : List Core.Decl) (owner : CompiledUnit)
    (request : Core.Instance) : Except String CompiledUnit := do
  let some decl := Core.Decl.find? owner.interface.exports request.generic
    | throw s!"instance: {request.generic} has no declaration"
  let some generic := owner.generics.find? (·.name == request.generic)
    | throw s!"instance: the unit of {request.generic} holds no generic body of it"
  unless decl.sig = generic.sig do
    throw s!"instance: the declaration of {request.generic} differs from its body's signature"
  let promised ← stage "instance" (decl.instantiate toolchain.width request.args)
  let fn : Core.Fn := instanceFn owner generic promised.name request
  let parts ← compileUnitParts toolchain known (instanceModule fn)
  let compiled ← compiledFn toolchain parts fn
  let own ← stage "declare" (declare toolchain known compiled)
  unless own.cost.terms.isEmpty && own.cost.const ≤ promised.cost.const do
    throw s!"instance: the cost of {promised.name} exceeds its generic declaration's bound"
  unless own.stack ≤ promised.stack do
    throw s!"instance: the stack of {promised.name} exceeds its generic declaration's bound"
  unless own.bounded || !promised.bounded do
    throw s!"instance: {promised.name} calls a function of unknown bounds"
  -- as for a module, the object defines only the instance and the unit lists the C functions its
  -- compiled body calls, so the linker tells its C calls from Millipede's by the declarations
  checkDefines parts.object [promised]
  return { object := parts.object, interface := { name := promised.name, exports := [promised] },
           cImports := cImports parts.rewritten }

/-- The declarations the instance `request` of a generic function of the unit `owner` is compiled
against: the owner's own exports, the declarations its module was compiled against, which the unit
records, and the instances the body calls at the instance's arguments, each instantiated from a
generic declaration among the first two. No other unit's are among them, so an instance compiles
alike whatever else the program links. -/
public def instanceKnown (toolchain : Toolchain) (owner : CompiledUnit) (request : Core.Instance) :
    Except String (List Core.Decl) := do
  let visible := owner.interface.exports ++ owner.imports
  let nested ←
    (nestedInstances owner request).filterMapM fun callee =>
        match Core.Decl.find? visible callee.generic with
        | some decl => some <$> decl.instantiate toolchain.width callee.args
        | none => pure none
  return visible ++ nested

/-- The unit among `units` that defines the generic function of `request`, by its position. -/
private def instanceOwner (units : List CompiledUnit) (request : Core.Instance) :
    Except String Nat :=
  match units.findIdx? (·.generics.any (·.name == request.generic)) with
  | some owner => .ok owner
  | none =>
    .error
      s!"instance: no unit defines the generic function {request.generic}, whose \
      instance {request.symbol} is called"

/-- The instances `found`, with those that the instances of `frontier` call at their arguments,
round after round until a round finds none, within `fuel` rounds. -/
public def closeInstances (units : List CompiledUnit) :
    Nat → List Core.Instance → List Core.Instance → Except String (List Core.Instance)
  | 0, _, _ =>
    .error
      "instance: the instances that generic functions call at their own \
      parameters do not close within one round per generic function"
  | fuel + 1, found, frontier => do
    let nested ←
      frontier.flatMapM fun request => do
          return nestedInstances units[← instanceOwner units request]! request
    match nested.eraseDups.filter (!found.contains ·) with
    | [] =>
      return found
    | next =>
      closeInstances units fuel (found ++ next) next

/-- The units of a program with the units of the instances they call: the driver collects the
instances each unit lists without placeholders, removes duplicates, and adds the instances that
those instances call at their arguments, round after round, reading only the lists the units
record. It compiles each instance once in the unit that defines its generic function, against the
declarations of that unit, those its module was compiled against, which the unit records, and the
instances the body calls, and no others. Each instance's unit follows the unit that defines its
generic function and the units of the instances it calls, so that the units are in link order. An
public instance whose generic function no unit defines is refused, and so are
instances that do not close within one round per generic function. -/
public def withInstances (toolchain : Toolchain) (units : List CompiledUnit) :
    Except String (List CompiledUnit) := do
  let called := ((units.flatMap (·.instances)).filter (·.closed)).eraseDups
  let rounds := (units.map (·.generics.length)).sum + 1
  let requests ← closeInstances units rounds called called
  let compiled ←
    requests.mapM fun request => do
        let owner ← instanceOwner units request
        let unit := units[owner]!
        return (owner, request,
            ← compileInstance toolchain (← instanceKnown toolchain unit request) unit request)
  -- the instances of one owner in the order of their generic functions, so that an instance
  -- follows those it calls, since a generic function calls only functions before it
  return units.zipIdx.flatMap fun (unit, i) =>
      unit ::
        ((compiled.filter (·.1 == i)).mergeSort fun a b =>
              unit.generics.findIdx (·.name == a.2.1.generic) ≤
                unit.generics.findIdx (·.name == b.2.1.generic)).map
          (·.2.2)

end Millipede.Driver
