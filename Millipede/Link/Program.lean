module

public import Millipede.Core.Sem
public import Millipede.Core.Layout
public import Millipede.Compile.Driver
public import Millipede.Compile.InstanceProofs
public import Millipede.Link.Simulation

/-!
# Programs and the reactor

A program is a reactor: it holds one value, the root, which `init` sets up once, and then calls
`step` on it again and again. Both functions take the root by exclusive reference, and the root
starts as the value whose bytes are all zero. The program ends when it makes an extern call that
ends the process, such as Linux's `exit`.

This file gives the two things the headline theorem compares. `Reactor.semantics` is the
source's behaviour, a semantics whose every step is one call of `init` or `step`, built from the
meanings Core gives the program's functions. `linkUnits` links the units of separately compiled
modules with the target's reactor, which keeps the root in its frame, sets it to zero, calls
`init` and then calls `step` forever, and writes the executable. It reads the units' objects and
interfaces only. The reactor of x86-64 is `X64.reactorInstrs`, assembled by Millipede's own
assembler.

`Separate` says how the two are related: the program's modules are compiled one at a time by
`Driver.compileUnit`, each against the declarations of earlier units, and the source meanings
are extended one module at a time in the same order.
-/

@[expose] public section

namespace Millipede.Link

/-- What the linker needs to know of a program besides its units: its name, the type of the
root and the symbols of `init` and `step`. This is data. -/
structure ProgramEntry where
  /-- the program's name -/
  name : String
  /-- the type of the root -/
  root : Core.Ty
  /-- the symbol of `init`, whose signature is `(&mut root) → Unit` -/
  init : String
  /-- the symbol of `step`, whose signature is `(&mut root) → Unit` -/
  step : String

/-- The signature `init` and `step` must have. -/
def ProgramEntry.reactorSig (entry : ProgramEntry) : Core.Sig :=
  { params := [.ref true entry.root], result := .unit }

/-- The value the root starts as, the value whose bytes are all zero, if the root's type has
one. -/
def ProgramEntry.rootStart (width : Core.Width) (entry : ProgramEntry) : Option Core.Val :=
  entry.root.decode width (List.replicate (entry.root.size width) 0)

/-- The meanings of `before` extended by each function of a list, each function given the
meanings before it. -/
def extendEnv (width : Core.Width) (oracle : Oracle) (before : Core.Env) (fns : List Core.Fn) :
    Core.Env :=
  fns.foldl (fun before fn sym =>
    if sym = fn.name then fn.meaning { width, env := before, oracle } else before sym) before

/-- The meaning of each function of a list, each given the meanings of the functions before it.
A symbol that no function of the list defines has no meaning, so a call of it is stuck. -/
def fnEnv (width : Core.Width) (oracle : Oracle) (fns : List Core.Fn) : Core.Env :=
  extendEnv width oracle (fun _ _ _ => none) fns

/-- The meanings of `before` extended by one module's functions: each function of the module
sees the meanings of the earlier modules and of the module's functions before it. -/
def moduleEnv (width : Core.Width) (oracle : Oracle) (before : Core.Env) (module : Core.Module) :
    Core.Env :=
  extendEnv width oracle before module.fns

namespace Reactor

/-- The state of the source reactor: before `init`, between calls of `step`, or ended. This is
data. -/
inductive State where
  /-- `init` is next, and the root holds its starting value -/
  | beforeInit (root : Core.Val) (world : World)
  /-- `step` is next -/
  | running (root : Core.Val) (world : World)
  /-- an extern call has ended the process -/
  | ended (world : World)
  deriving DecidableEq, Repr

/-- What one call of `init` or `step` does to the reactor: the events it emits and the state it
leaves. This is data. -/
structure Transition where
  /-- the events of the call, up to and including the first that ends the process -/
  events : List Event
  /-- the state after the call -/
  next : State
  deriving DecidableEq, Repr

/-- The events up to and including the first that ends the process, and whether one does. -/
def cutAtExit (exits : ExternCall → Bool) : List Event → List Event × Bool
  | [] => ([], false)
  | event :: rest =>
    if exits event.call then ([event], true)
    else
      let cut := cutAtExit exits rest
      (event :: cut.1, cut.2)

/-- One call of the function `sym` on the root, in the meanings `env`, or `none` when the call is
stuck. -/
def call (exits : ExternCall → Bool) (env : Core.Env) (sym : String) (root : Core.Val)
    (world : World) : Option Transition :=
  match env sym [root] world with
  | some { result := .unit, finals := [root'], world := world' } =>
    let cut := cutAtExit exits (world'.drop world.length)
    some { events := cut.1,
           next := if cut.2 then .ended (world ++ cut.1) else .running root' world' }
  | _ => none

/-- The transition from a state, or `none` when the state is stuck or ended. -/
def transition (exits : ExternCall → Bool) (env : Core.Env) (entry : ProgramEntry) :
    State → Option Transition
  | .beforeInit root world => call exits env entry.init root world
  | .running root world => call exits env entry.step root world
  | .ended _ => none

/-- The source reactor's semantics, for the meanings `env` of the program's functions under one
oracle: each step is one call of `init` or `step`. -/
@[reducible] def semantics (exits : ExternCall → Bool) (env : Core.Env) (entry : ProgramEntry) :
    Sim.Semantics where
  State := State
  Step state events next := transition exits env entry state = some { events, next }
  Halted state := ∃ world, state = .ended world

/-- The reactor's first state, if the root's type has a starting value. -/
def start (width : Core.Width) (entry : ProgramEntry) : Option State :=
  (entry.rootStart width).map fun root => .beforeInit root []

end Reactor

/-- What `linkUnits` gives for a program. This is data. -/
structure Build where
  /-- the relocatable object of each unit, then of the entry stub -/
  objects : List Obj.Object
  /-- the linked image -/
  image : Obj.Image
  /-- the bytes of the executable -/
  executable : List UInt8
  /-- the C functions no object defines, with the addresses the link gave them -/
  cSymbols : List (String × Nat)
  /-- the bytes of stack the reactor's frame and the code of `init` and `step` need below the stack
  pointer it starts with, as their declarations state it, where a call of a C function that
  declares no stack is charged its return address only -/
  codeStack : Nat
  /-- the bytes of stack the program needs below the stack pointer it starts with, `codeStack`, when
  the declarations of `init` and `step` bound their stack -/
  stackBound : Option Nat
  /-- a bound on the instructions the machine runs for one call of `init` or `step`, the reactor's
  own instructions included, rounded up to a power of two, when the declarations of `init` and
  `step` bound their cost by a number -/
  stepBound : Option Nat

/-- The convention a call of `init` or `step` has: the root passed by reference, no result. -/
def reactorConvention : Lower.Convention := { params := [.ref], result := .none }

/-- Check that the root has a starting value, written as zero bytes, and is passed by reference
to `init` and `step`, or refuse with a message. -/
def checkRoot (width : Core.Width) (entry : ProgramEntry) : Except String Unit := do
  let some root := entry.rootStart width
    | throw "link: the root's type has no value whose bytes are all zero"
  if entry.root.encode width root ≠ some (List.replicate (entry.root.size width) 0) then
    throw "link: the root's starting value is not written as zero bytes"
  if (Lower.Convention.ofSig width entry.reactorSig).toOption ≠ some reactorConvention then
    throw "link: the root cannot be passed by reference"

/-- The symbols the units declare, in order. -/
def declaredSymbols (units : List CompiledUnit) : List String :=
  (CompiledUnit.exports units).map (·.name)

/-- Why the C functions the units call cannot be linked: each must be defined by some object or
given an address, and declared by no unit, because a symbol a unit declares is Millipede code,
which a call of C would reach with the wrong meaning. -/
def cImportProblems (units : List CompiledUnit) (cSymbols : List (String × Nat)) : List String :=
  units.flatMap fun unit => unit.cImports.filterMap fun sym =>
    if sym ∈ declaredSymbols units then
      some s!"link: {sym} is called as a C function, but a Millipede unit defines it"
    else if !(units.any fun other => other.object.definedGlobals.contains sym) &&
        !(cSymbols.any (·.1 == sym)) then
      some s!"link: no object defines the C function {sym} and no address is given for it"
    else none

/-- Check that no symbol is declared by two units, as `ld` refuses a symbol defined twice, and
that each C function a unit calls is defined by an object or given an address, and declared by no
unit. -/
def checkSymbols (units : List CompiledUnit) (cSymbols : List (String × Nat)) :
    Except String Unit :=
  let names : List String := declaredSymbols units
  if names.Nodup then
    match cImportProblems units cSymbols with
    | [] => .ok ()
    | problem :: _ => .error problem
  else
    let twice : List String := names.filter fun name => names.count name > 1
    .error ("link: " ++ twice.headD "" ++ " is defined by more than one unit")

/-- The exports the linker gives `objects` linked with `opts`, the C functions' first, or `none`
when their symbols do not resolve. -/
def symbolExports (objects : List Obj.Object) (opts : Linker.LinkOptions) :
    Option (List Linker.Export) :=
  (Linker.resolve (Linker.imageLayout objects opts) 0 opts.cExports objects).toOption.map
    (·.exports)

/-- The address of the first export of `sym`, if any. -/
def exportAddress (exports : Option (List Linker.Export)) (sym : String) : Option Nat := do
  let exports ← exports
  (exports.find? fun ex => ex.name == sym).map (·.addr)

/-- The address, before the load bias, that the linker gives the global symbol `sym` of `objects`
or the C function `sym` of `opts`, or `none` when the objects do not resolve or no such symbol is
defined. -/
def symbolAddress (objects : List Obj.Object) (opts : Linker.LinkOptions) (sym : String) :
    Option Nat :=
  exportAddress (symbolExports objects opts) sym

/-- Whether no symbol a unit declares is at the address of a C function a unit calls, so that no
call of Millipede code is a call of C, given the address of each symbol. -/
def cApart (units : List CompiledUnit) (addr : String → Option Nat) : Bool :=
  (declaredSymbols units).all fun sym => units.all fun unit => unit.cImports.all fun c =>
    addr sym == none || addr sym != addr c

/-- Link compiled units into a program for a toolchain, or refuse with a message. The linker reads
the units' objects, interfaces and C imports and nothing else: no symbol may be declared twice,
each C function a unit calls must be defined by an object or given an address in `cSymbols`, and
declared by no unit, no symbol a unit declares may be at a C function's address, `init` and
`step` must be declared by some unit with the reactor's signature and not be generic, and with bounded stacks when no
unit calls C on a system whose system calls the program makes itself, the root must have a
starting value written as zero bytes and be passed by reference, and the program's bounds come
from the declarations of `init` and `step` and the reactor's own. -/
def linkUnits (toolchain : Toolchain) (units : List CompiledUnit) (entry : ProgramEntry)
    (cSymbols : List (String × Nat) := []) : Except String Build := do
  checkRoot toolchain.width entry
  checkSymbols units cSymbols
  let decls : List Core.Decl := CompiledUnit.exports units
  let declOf (sym : String) : Except String Core.Decl :=
    match Core.Decl.find? decls sym with
    | none => .error s!"link: no unit declares {sym}"
    | some decl =>
      if decl.sig = entry.reactorSig ∧ decl.generic = none then .ok decl
      else .error s!"link: {sym} is generic or does not have the signature (&mut root) → Unit"
  let init ← declOf entry.init
  let step ← declOf entry.step
  if toolchain.os.serviceCalls.isNone && units.all (·.cImports.isEmpty) &&
      !(init.bounded && step.bounded) then
    throw s!"link: the stack of {entry.init} or {entry.step} is not bounded, though no unit calls C"
  let rootBytes : Nat := entry.root.size toolchain.width
  let stub ← toolchain.entryStub { init := entry.init, step := entry.step, rootBytes }
  let objects : List Obj.Object := units.map (·.object) ++ [stub]
  let opts : Linker.LinkOptions := { entry := toolchain.entrySymbol, cSymbols }
  let image ← toolchain.objectFormat.link objects opts
  unless cApart units (symbolAddress objects opts) do
    throw "link: a symbol a unit declares is at the address of a C function"
  let bounded : Bool := init.bounded && step.bounded
  let constant : Bool := init.cost.terms.isEmpty && step.cost.terms.isEmpty
  let stubSteps : Nat × Nat := toolchain.stubSteps rootBytes
  let codeStack : Nat := toolchain.stubStack rootBytes + max init.stack step.stack
  return { objects, image, executable := toolchain.objectFormat.writeExecutable image, cSymbols,
           codeStack,
           stackBound := if bounded then some codeStack else none,
           stepBound := if bounded && constant then
             some (Driver.powerOfTwoAbove
               (max (stubSteps.1 + init.cost.const) (stubSteps.2 + step.cost.const)))
             else none }

/-- The ledger of the executable `linkUnits` built for `entry` from `units`, named after the
program. It names no theorem, because none covers the executable's bytes yet, and no system calls
or extern contracts, which the caller adds. -/
def Build.ledger (built : Build) (toolchain : Toolchain) (units : List CompiledUnit)
    (entry : ProgramEntry) : Ledger.Ledger :=
  { program := entry.name, executable := entry.name, size := built.executable.length,
    syscalls := [], cFunctions := Driver.cFunctions units,
    models := Ledger.loaderModel toolchain.objectFormat.name :: Ledger.leanModels,
    theoremName := none, entryCode := toolchain.entryCode, stackBound := built.stackBound,
    instructionBound := built.stepBound.map toString, assumptions := [Ledger.stackAssumption] }

/-! ## Programs built from separately compiled modules -/

/-- One compile of a program: the declarations it is compiled against, the module, the
declarations of the instances the module calls and its unit. The compile of a module computes the
declarations of the instances from the generic declarations among its imports, and an instance is
compiled as a module of one function. This is data. -/
structure CompileStep where
  /-- the declarations the module is compiled against -/
  imports : List Core.Decl
  /-- the module -/
  module : Core.Module
  /-- the declarations of the instances the module calls, which its compile computes -/
  instances : List Core.Decl := []
  /-- the unit its compile gives -/
  unit : CompiledUnit

/-- The declarations a compile's calls are checked against: its imports and the instances its
module calls. -/
def CompileStep.known (step : CompileStep) : List Core.Decl := step.imports ++ step.instances

/-- Whether a module is one the headline covers as it is: its functions are not generic and it
calls instances only at arguments without placeholders, or all its functions are generic, so its
unit holds no code and declares only generic functions. -/
def CompileStep.separable (module : Core.Module) : Bool :=
  (module.fns.all (·.params.isEmpty) && module.instances.all (·.closed)) ||
    module.fns.all (!·.params.isEmpty)

/-- **The open claim on the cost of instances.** The code of an instance of a generic function
that `Driver.compileInstance` accepts costs at most what the instance's declaration bounds a call
by: when that declaration bounds it by a number, so does the declaration `Driver.declare` computes
from the code, by one no larger. The driver checks the instance's cost under its cost model against
the declaration, and not the bound computed from its code, so this is a claim, which each compile
of an instance in `Separate` assumes of its instance. -/
def InstanceCost.Statement (toolchain : Toolchain) (known : List Core.Decl) (owner : CompiledUnit)
    (request : Core.Instance) : Prop :=
  ∀ (build : Driver.InstanceBuild toolchain known owner request) (own : Core.Decl),
    Driver.declare toolchain known build.fn = .ok own → build.promised.bounded = true →
    build.promised.cost.terms = [] →
    own.bounded = true ∧ own.cost.terms = [] ∧ own.cost.const ≤ build.promised.cost.const

/-- How a compile gives its unit, after the units `units`. A module is compiled by
`Driver.compileUnit`, which computes the declarations of the instances it calls. An instance of a
generic function is compiled by `Driver.compileInstance` in the unit `owner` that defines the
function, one of `units`, against the declarations `Driver.instanceKnown` reads from that unit, as
the module of its one function, which calls each instance the generic body calls at the instance's
arguments, and its cost is assumed by `InstanceCost.Statement`. This is proof-only evidence. -/
inductive CompileStep.Compiles (toolchain : Toolchain) (units : List CompiledUnit) :
    CompileStep → Prop where
  /-- a module, compiled against its imports -/
  | module {step : CompileStep} :
      CompileStep.separable step.module = true →
      Driver.importedInstances toolchain.width step.imports step.module.instances =
        .ok step.instances →
      Driver.compileUnit toolchain step.imports step.module = .ok step.unit →
      CompileStep.Compiles toolchain units step
  /-- an instance, compiled in its owner's unit -/
  | inst {step : CompileStep} (owner : CompiledUnit) (request : Core.Instance) (generic : Core.Fn) :
      owner ∈ units →
      owner.generics.find? (·.name == request.generic) = some generic →
      Driver.instanceKnown toolchain owner request = .ok step.imports →
      step.module = Driver.instanceModule (Driver.instanceFn owner generic request.symbol request) →
      step.instances = [] →
      Driver.compileInstance toolchain step.imports owner request = .ok step.unit →
      InstanceCost.Statement toolchain step.imports owner request →
      CompileStep.Compiles toolchain units step

/-- A compile after the units `units`: it is compiled against declarations of those units only,
the instances its module calls among them, and gives its unit as `Compiles` says. This is
proof-only evidence. -/
structure CompileStep.After (toolchain : Toolchain) (units : List CompiledUnit)
    (step : CompileStep) : Prop where
  /-- it is compiled against declarations of the units before it -/
  imports : ∀ decl ∈ step.known, decl ∈ CompiledUnit.exports units
  /-- it gives its unit -/
  compiles : step.Compiles toolchain units

/-- A program compiled one module at a time, as the theorem sees it: `meaning` gives, for each
oracle, the source meanings of the functions of the modules so far, and `units` their compiled
units, in link order. Each module is compiled by `Driver.compileUnit` against declarations of
earlier units only, and its functions' meanings extend those of the earlier modules. Nothing here
joins the bodies of several modules: each step adds one module, seen by its compile only through
the declarations it imports, or the instance of a generic function that `Driver.withInstances`
compiles in the unit of an earlier module, whose meaning is the instance's function. This is
proof-only evidence. -/
inductive Separate (toolchain : Toolchain) : (Oracle → Core.Env) → List CompiledUnit → Prop where
  /-- the program with no modules -/
  | empty : Separate toolchain (fun _ _ _ _ => none) []
  /-- one more module or instance, compiled against declarations of the units before it -/
  | add {meaning : Oracle → Core.Env} {units : List CompiledUnit} (step : CompileStep) :
      Separate toolchain meaning units → step.After toolchain units →
      Separate toolchain (fun oracle => moduleEnv toolchain.width oracle (meaning oracle) step.module)
        (units ++ [step.unit])

end Millipede.Link
