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

This file gives the three things the headline theorem is about. `Reactor.semantics` is the
source's behaviour, a semantics whose every step is one call of `init` or `step`, built from the
meanings Core gives the program's functions. `startModule` is the code that runs the reactor on
the machine, a Flat function `millipede_main` that zeroes the root in its frame, calls `init`,
and calls `step` forever. `build` compiles the program's modules and the start module, links
them with the target's entry stub, and writes the executable.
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

/-- What one call of `init` or `step` does to the reactor: the events it emits and the state it
leaves. This is data. -/
structure Transition where
  /-- the events of the call, up to and including the first that ends the process -/
  events : List Event
  /-- the state after the call -/
  next : State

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
def semantics (width : Core.Width) (oracle : Oracle) (exits : ExternCall → Bool)
    (program : Program) : Sim.Semantics where
  State := State
  Step state events next := transition width oracle exits program state = some { events, next }
  Halted state := ∃ world, state = .ended world

/-- The reactor's first state, if the root's type has a starting value. -/
def start (width : Core.Width) (program : Program) : Option State :=
  (program.rootStart width).map fun root => .beforeInit root []

end Reactor

/-- The symbol of the function that runs the reactor. -/
def mainSymbol : String := "millipede_main"

/-- The stores that write zero over `bytes` bytes from the frame's data block, whose address is
in slot 0: whole words while they fit, then single bytes. -/
def zeroStores (bytes : Nat) : Flat.Stmt :=
  let words : Nat := bytes / 8
  let wordStores : List Flat.Stmt :=
    (List.range words).map fun i => .store .w8 (.slot 0) (8 * i) (.imm 0)
  let byteStores : List Flat.Stmt :=
    (List.range (bytes % 8)).map fun i => .store .w1 (.slot 0) (8 * words + i) (.imm 0)
  (wordStores ++ byteStores).foldr .seq .skip

/-- The Flat function that runs the reactor: it zeroes the root in its data block, calls `init`
with the root's address, and then calls `step` with it forever. -/
def mainFn (width : Core.Width) (program : Program) : Flat.Fn where
  name := mainSymbol
  params := 0
  results := 0
  slots := 1
  dataBytes := program.root.size width
  dataAlign := max 8 (program.root.align width)
  body :=
    .seq (.frameAddr 0 0) <| .seq (zeroStores (program.root.size width)) <|
    .seq (.call program.init [.slot 0] []) <|
    .loop (.seq (.call program.step [.slot 0] []) (.br 0))

/-- The module that runs the reactor. -/
def startModule (width : Core.Width) (program : Program) : Flat.Module where
  name := program.name ++ ".start"
  fns := [mainFn width program]
  externs := [program.init, program.step]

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
  /-- the most instructions one call of `init` or `step` runs; not computed yet, because the cost
  model is not built -/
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
  let start ← Driver.compileFlatParts toolchain (startModule toolchain.width program)
  let stub ← toolchain.entryStub mainSymbol
  let objects : List Obj.Object := modules.map (·.object) ++ [start.object, stub]
  let image ← toolchain.objectFormat.link objects { entry := toolchain.entrySymbol }
  let allocatedFns := (modules ++ [start]).flatMap (·.allocated.fns)
  let needs := stackNeeds toolchain.frameBytes allocatedFns
  return { objects, image, executable := toolchain.objectFormat.writeExecutable image,
           stackBound := ((needs.find? (·.1 = mainSymbol)).map (·.2)).join,
           stepBound := none }

end Millipede.Link
