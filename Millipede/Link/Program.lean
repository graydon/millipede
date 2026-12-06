module

public import Millipede.Core.Sem
public import Millipede.Core.Layout
public import Millipede.Compile.Driver
public import Millipede.Link.Simulation

/-!
# Programs and the reactor

A program is a reactor: it holds one value, the root, which `init` sets up once, and then calls
`step` on it again and again. Both functions take the root by exclusive reference, and the root
starts as the value whose bytes are all zero. The program ends when it makes an extern call that
ends the process, such as Linux's `exit`.

This file gives the two things the headline theorem compares. `Reactor.semantics` is the
source's behaviour, a semantics whose every step is one call of `init` or `step`, built from the
meanings Core gives the program's functions. `build` compiles the program's modules, links them
with the target's reactor, which keeps the root in its frame, sets it to zero, calls `init` and
then calls `step` forever, and writes the executable. The reactor of x86-64 is
`X64.reactorInstrs`, assembled by Millipede's own assembler.
-/

@[expose] public section

namespace Millipede.Link

/-- A Millipede program as the compiler and the theorem see it. This is data. -/
structure Program where
  /-- the program's name -/
  name : String
  /-- the modules, in link order: each calls only functions of itself and of modules before it -/
  modules : List Core.Module
  /-- the type of the root -/
  root : Core.Ty
  /-- the symbol of `init`, whose signature is `(&mut root) → Unit` -/
  init : String
  /-- the symbol of `step`, whose signature is `(&mut root) → Unit` -/
  step : String

/-- The signature `init` and `step` must have. -/
def Program.reactorSig (program : Program) : Core.Sig :=
  { params := [.ref true program.root], result := .unit }

/-- The value the root starts as, the value whose bytes are all zero, if the root's type has
one. -/
def Program.rootStart (width : Core.Width) (program : Program) : Option Core.Val :=
  program.root.decode width (List.replicate (program.root.size width) 0)

/-- The meaning of each function of a list, each given the meanings of the functions before it.
A symbol that no function of the list defines has no meaning, so a call of it is stuck. -/
def fnEnv (width : Core.Width) (oracle : Oracle) (fns : List Core.Fn) : Core.Env :=
  fns.foldl (fun before fn sym =>
    if sym = fn.name then fn.meaning { width, env := before, oracle } else before sym)
    (fun _ _ _ => none)

/-- The meaning of every function of a program. -/
def Program.env (width : Core.Width) (oracle : Oracle) (program : Program) : Core.Env :=
  fnEnv width oracle (program.modules.flatMap Core.Module.fns)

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

/-- One call of the function `sym` on the root, or `none` when the call is stuck. -/
def call (width : Core.Width) (oracle : Oracle) (exits : ExternCall → Bool) (program : Program)
    (sym : String) (root : Core.Val) (world : World) : Option Transition :=
  match program.env width oracle sym [root] world with
  | some { result := .unit, finals := [root'], world := world' } =>
    let cut := cutAtExit exits (world'.drop world.length)
    some { events := cut.1,
           next := if cut.2 then .ended (world ++ cut.1) else .running root' world' }
  | _ => none

/-- The transition from a state, or `none` when the state is stuck or ended. -/
def transition (width : Core.Width) (oracle : Oracle) (exits : ExternCall → Bool)
    (program : Program) : State → Option Transition
  | .beforeInit root world => call width oracle exits program program.init root world
  | .running root world => call width oracle exits program program.step root world
  | .ended _ => none

/-- The source reactor's semantics for one oracle: each step is one call of `init` or `step`. -/
@[reducible] def semantics (width : Core.Width) (oracle : Oracle) (exits : ExternCall → Bool)
    (program : Program) : Sim.Semantics where
  State := State
  Step state events next := transition width oracle exits program state = some { events, next }
  Halted state := ∃ world, state = .ended world

/-- The reactor's first state, if the root's type has a starting value. -/
def start (width : Core.Width) (program : Program) : Option State :=
  (program.rootStart width).map fun root => .beforeInit root []

end Reactor

/-- The symbols a Lin function calls. -/
def calledSymbols {L : Type} (fn : Lin.Fn L) : List String :=
  fn.code.filterMap fun
    | .call sym _ _ => some sym
    | _ => none

/-- The largest of some numbers, or `none` when one of them is unknown. -/
def maxKnown : List (Option Nat) → Option Nat
  | [] => some 0
  | none :: _ => none
  | some n :: rest => (maxKnown rest).map (max n)

/-- The stack each function of a list needs, in bytes, its own frame and the most any of its
callees needs. A function calls only functions before it, so each callee's need is known when it
is defined in the list, and a call of any other symbol, such as a C function, makes the need
unknown. The result lists the functions last first. -/
def stackNeeds {L : Type} (frameBytes : Lin.Fn L → Nat) (fns : List (Lin.Fn L)) :
    List (String × Option Nat) :=
  fns.foldl (fun known fn =>
    let callees : List (Option Nat) := (calledSymbols fn).map fun sym =>
      ((known.find? (·.1 = sym)).map (·.2)).join
    (fn.name, (maxKnown callees).map (frameBytes fn + ·)) :: known) []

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

/-- The most words of any type that functions name in their signatures and bodies, or that the
root has. -/
def maxWords (width : Core.Width) (root : Core.Ty) (fns : List Core.Fn) : Nat :=
  let tys : List Core.Ty :=
    root :: fns.flatMap fun fn => fn.sig.result :: fn.sig.params ++ expTypes fn.body
  (tys.map fun ty => (ty.size width + 7) / 8).foldl max 0

/-- The sum of some numbers, or `none` when one of them is unknown. -/
def sumKnown : List (Option Nat) → Option Nat
  | [] => some 0
  | none :: _ => none
  | some n :: rest => (sumKnown rest).map (n + ·)

/-- The bound on the machine instructions of one call of each function of a list under a cost
model, as `Core.Fn.costBound` gives it with each callee's bound in place of its declared cost. A
function calls only functions before it, and a call of any other symbol makes the bound unknown.
The result lists the functions last first. -/
def callCosts (model : Core.CostModel) (width : Core.Width) (fns : List Core.Fn) :
    List (String × Option Nat) :=
  fns.foldl (fun known fn =>
    let bound : Core.LinExpr := fn.costBound model width
    let callees : List (Option Nat) := bound.terms.map fun term =>
      (((known.find? (·.1 = term.1)).map (·.2)).join).map (term.2 * ·)
    (fn.name, (sumKnown callees).map (bound.const + ·)) :: known) []

/-- The least power of two at or above a number, to which the build rounds its step bound so that
small edits of a body rarely change it. -/
def powerOfTwoAbove (n : Nat) : Nat := 2 ^ Nat.log2 (2 * n - 1)

/-- Check that the selected code of every function is no longer than the cost model allows for
one pass over its body: its node count times the cost of a node, and the call's entry and exit.
A longer function would show that the model undercounts. -/
def checkCodeLengths (toolchain : Toolchain) (model : Core.CostModel) (fns : List Core.Fn)
    (allocated : List (Lin.Fn (Lin.Loc toolchain.Reg))) : Except String Unit := do
  for fn in allocated do
    match fns.find? (·.name = fn.name) with
    | none => pure ()
    | some core =>
      let length ← toolchain.codeLength fn
      let allowed : Nat := model.node toolchain.width core.body * expNodes core.body + model.entry
      if allowed < length then
        throw s!"build: the cost model allows {allowed} instructions for one pass over \
          {fn.name}, whose code has {length}"

/-- What `build` gives for a program. This is data. -/
structure Build where
  /-- the relocatable object of each module, then of the start module and of the entry stub -/
  objects : List Obj.Object
  /-- the linked image -/
  image : Obj.Image
  /-- the bytes of the executable -/
  executable : List UInt8
  /-- the bytes of stack the program needs below the stack pointer it starts with, when every
  function it calls is compiled by Millipede -/
  stackBound : Option Nat
  /-- a bound on the instructions the machine runs for one call of `init` or `step`, the reactor's
  own instructions included, rounded up to a power of two, when every function the program calls
  is compiled by Millipede -/
  stepBound : Option Nat

/-- Compile and link a program for a toolchain, or refuse it with a message. The reactor's
functions must have the reactor's signature and the root a starting value. -/
def build (toolchain : Toolchain) (program : Program) : Except String Build := do
  let fns : List Core.Fn := program.modules.flatMap Core.Module.fns
  for sym in [program.init, program.step] do
    match fns.find? (·.name = sym) with
    | none => throw s!"build: the program defines no function {sym}"
    | some fn =>
      if fn.sig ≠ program.reactorSig then
        throw s!"build: {sym} does not have the signature (&mut root) → Unit"
  if (program.rootStart toolchain.width).isNone then
    throw "build: the root's type has no value whose bytes are all zero"
  -- each module sees the inline functions of the modules before it
  let modules ← (program.modules.zip (List.range program.modules.length)).mapM fun (module, i) =>
    let imported : List Core.Fn :=
      ((program.modules.take i).flatMap Core.Module.fns).filter (·.inline)
    Driver.compileModuleParts toolchain imported module
  let rootBytes : Nat := program.root.size toolchain.width
  let stub ← toolchain.entryStub { init := program.init, step := program.step, rootBytes }
  let objects : List Obj.Object := modules.map (·.object) ++ [stub]
  let image ← toolchain.objectFormat.link objects { entry := toolchain.entrySymbol }
  let needs := stackNeeds toolchain.frameBytes (modules.flatMap (·.allocated.fns))
  let need (sym : String) : Option Nat := ((needs.find? (·.1 = sym)).map (·.2)).join
  -- the bound on instructions, from the Core functions after the Core passes
  let coreFns : List Core.Fn := modules.flatMap (·.core)
  let model : Core.CostModel :=
    toolchain.costModel (maxWords toolchain.width program.root coreFns)
  checkCodeLengths toolchain model coreFns (modules.flatMap (·.allocated.fns))
  let costs := callCosts model toolchain.width coreFns
  let cost (sym : String) : Option Nat := ((costs.find? (·.1 = sym)).map (·.2)).join
  let stub : Nat × Nat := toolchain.stubSteps rootBytes
  return { objects, image, executable := toolchain.objectFormat.writeExecutable image,
           stackBound := (maxKnown [need program.init, need program.step]).map
             (toolchain.stubStack rootBytes + ·),
           stepBound := (maxKnown [(cost program.init).map (stub.1 + ·),
             (cost program.step).map (stub.2 + ·)]).map powerOfTwoAbove }

end Millipede.Link
