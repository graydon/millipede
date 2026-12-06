module

public import Millipede.Core.Syntax
public import Millipede.Core.Decl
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

/-- Check the module's imports and its calls of symbols it does not define against the
declarations it is compiled with: each import and each such call must have a declaration of the
same signature. A call of a function of the module must come after the function. -/
def checkImports (imports : List Core.Decl) (module : Core.Module) : Except String Unit := do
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
    defined := defined ++ [(fn.name, fn.sig)]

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

/-- The declaration of one compiled function, from its Core term after the Core passes, its
allocated code, and the declarations of the functions before it, which hold every function it
may call. Its cost is `Core.Fn.costBound` with each callee's declared cost in place of the
callee's name, rounded up; its stack is its frame and the largest declared stack of a function
its code calls. A call of a symbol with no declaration is a call of C, whose cost and stack
Millipede does not know, and makes the declaration unbounded. `published` is the function as its
module defines it, whose body an `inline` declaration publishes. -/
def declare (toolchain : Toolchain) (model : Core.CostModel) (known : List Core.Decl)
    (published core : Core.Fn) (allocated : Lin.Fn (Lin.Loc toolchain.Reg)) :
    Except String Core.Decl := do
  let bound : Core.LinExpr := core.costBound model toolchain.width
  let mut cost : Core.LinExpr := { const := bound.const, terms := [] }
  let mut bounded : Bool := true
  for (sym, count) in bound.terms do
    match Core.Decl.find? known sym with
    | none => throw s!"{core.name} calls {sym}, which has no declaration"
    | some callee =>
      cost := addLin cost (scaleLin count callee.cost)
      bounded := bounded && callee.bounded
  let mut calleeStack : Nat := 0
  for sym in calledSymbols allocated do
    match Core.Decl.find? known sym with
    | none => bounded := false
    | some callee =>
      calleeStack := max calleeStack callee.stack
      bounded := bounded && callee.bounded
  return { name := core.name, sig := core.sig, cost := roundLin cost,
           stack := toolchain.frameBytes allocated + calleeStack, bounded,
           inlineBody := if published.inline then some published else none }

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
or refuse it with a message naming the stage that refused. -/
def compileUnitParts (toolchain : Toolchain) (imports : List Core.Decl) (module : Core.Module) :
    Except String (UnitParts toolchain) := do
  stage "imports" (checkImports imports module)
  let checked ← stage "check" (checkModule toolchain.width module)
  let rewritten ← stage "core passes" (corePasses imports checked)
  let flatModule ← stage "lower" (lowerModule toolchain.width rewritten)
  let (allocated, object) ← compileFlatParts toolchain flatModule
  return { rewritten, allocated, object }

/-- Compile one module against the declarations of the functions it imports, or refuse it with a
message naming the stage that refused. The unit's interface declares every function of the
module, in order. -/
def compileUnit (toolchain : Toolchain) (imports : List Core.Decl) (module : Core.Module) :
    Except String CompiledUnit := do
  let parts ← compileUnitParts toolchain imports module
  let mut exports : List Core.Decl := []
  for (published, core) in module.fns.zip parts.rewritten.fns do
    match parts.allocated.fns.find? (·.name = core.name) with
    | none => throw s!"declare: {core.name} has no compiled code"
    | some code =>
      let model : Core.CostModel := fnCostModel toolchain core
      stage "cost" (checkCodeLength toolchain model core code)
      let decl ← stage "declare" (declare toolchain model (exports.reverse ++ imports)
        published core code)
      exports := decl :: exports
  return { object := parts.object,
           interface := { name := module.name, exports := exports.reverse } }

end Millipede.Driver
