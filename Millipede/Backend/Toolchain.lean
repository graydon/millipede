module

public import Millipede.Core.Cost
public import Millipede.Compile.LinSyntax
public import Millipede.Compile.Syscall
public import Millipede.Object.ElfLoad
public import Millipede.Link.Simulation
public import Millipede.Backend.Machine
public import Millipede.Backend.Os

/-!
# Targets

A target is what the compiler and the correctness theorem know of one instruction set and
operating system: the toolchain, the data the compiler runs, and the machine model, the trusted
semantics that the headline theorem runs from the state the loader gives. `Driver.compileUnit`
and `Link.linkUnits` take only the toolchain. `Millipede.Target.Target` lists the toolchains built.
-/

namespace Millipede

/-- What the reactor needs of a program: `init`, `step` and the root's size. This is data. -/
public structure ReactorStub where
  /-- the symbol of `init` -/
  init : String
  /-- the symbol of `step` -/
  step : String
  /-- the size of the root in bytes -/
  rootBytes : Nat

/-- The data the compiler runs for one target. This is data, one value per target. -/
public structure Toolchain where
  /-- the target's name, such as `x86_64-linux` -/
  name : String
  /-- the width of a machine word -/
  width : Core.Width
  /-- which buffers each system call reads and writes -/
  syscalls : SyscallSpec
  /-- whether `syscalls` agrees with Core's view of a system call of a number at a signature -/
  syscallAgrees : Nat → Core.Sig → Bool
  /-- the machine's registers -/
  Reg : Type
  /-- the branch pass and register allocation, each validated by its checker, from Lin over
  frame slots to Lin over registers and stack slots; it refuses when a checker refuses -/
  allocate : Lin.Module Nat → Except String (Lin.Module (Lin.Loc Reg))
  /-- selection and encoding, from allocated Lin to a relocatable object -/
  emit : Lin.Module (Lin.Loc Reg) → Except String Obj.Object
  /-- the frame model: the bytes of stack one call of an allocated function occupies -/
  frameBytes : Lin.Fn (Lin.Loc Reg) → Nat
  /-- the object format, linker and loader -/
  objectFormat : ObjectFormat
  /-- the operating system, which names the symbol where execution starts -/
  os : Os
  /-- the object that defines `entrySymbol`, the reactor: code that keeps the root in its frame,
  sets it to zero, calls `init` on it and then calls `step` on it forever -/
  entryStub : ReactorStub → Except String Obj.Object
  /-- the bytes of stack the reactor's own frame occupies, for a root of the given size -/
  stubStack : Nat → Nat
  /-- the instructions the reactor runs up to calling `init`, and around each call of `step` -/
  stubSteps : Nat → Nat × Nat
  /-- the cost model: the machine instructions one Core node may take, given the most words of
  any type the function being compiled names, and the instructions of a call's entry and exit -/
  costModel : Nat → Core.CostModel
  /-- the number of machine instructions selection gives for an allocated function -/
  codeLength : Lin.Fn (Lin.Loc Reg) → Except String Nat
  /-- the largest number of machine instructions selection gives for any single Lin instruction of
  an allocated function -/
  maxInstrLen : Lin.Fn (Lin.Loc Reg) → Nat
  /-- whether an extern call ends the process -/
  exits : ExternCall → Bool
  /-- the reactor's entry code and the theorems that run it, as the ledger names them -/
  entryCode : String
  /-- the operations whose time depends on their operands on this target, which constant-time
  code applies to no secret; `Millipede.ctVariableLatency` must hold each of them -/
  variableLatency : List Core.BinOp := [.div, .mod]
  /-- what the backend's optimiser passes did to one Lin function, one line per pass -/
  optReport : Lin.Fn Nat → List String := fun _ => []

/-- The symbol where execution starts. -/
public abbrev Toolchain.entrySymbol (toolchain : Toolchain) : String :=
  toolchain.os.entrySymbol

/-- The trusted model of a machine, each of whose steps is one instruction. This is data. -/
public structure MachineModel where
  /-- the machine's semantics for an oracle and a loaded program -/
  semantics : Oracle → Loader.Loaded → Sim.Semantics
  /-- the state the machine starts in -/
  start : (oracle : Oracle) → (loaded : Loader.Loaded) → (semantics oracle loaded).State
  /-- the stack pointer of a state -/
  stackPointer :
    (oracle : Oracle) → (loaded : Loader.Loaded) → (semantics oracle loaded).State → Nat

/-- A target: the compiler's toolchain and the theorem's machine model. This is data. -/
public structure Target where
  /-- the compiler's part -/
  toolchain : Toolchain
  /-- the trusted machine model -/
  machine : MachineModel

namespace Backend

/-- The cost model of every target, a generous bound: each Core node may take `16 + 16 * words`
instructions, `words` the most words of any type the function names, and each call 64 more. A
word takes 16 because a literal of bytes takes two instructions for each byte.
`Driver.checkCodeLength` checks it of every function's code, and the declaration of a generic
function estimates its instances' code by it. -/
@[expose] public def costModel (words : Nat) : Core.CostModel :=
  { node := fun _ _ => 16 + 16 * words, entry := 64 }

/-- What a fixed-width machine runs a loaded program against on Linux. -/
@[expose] public def linuxEnv (oracle : Oracle) (loaded : Loader.Loaded) : MachEnv :=
  { code := loaded.executableRegions, cEntries := [], syscalls := SyscallSpec.linux, oracle }

/-- A machine given by its step function as a semantics: a step is one machine step, its events
are the ones it appends to the world, and the machine has halted when the process has exited. -/
public abbrev stepSemantics {State : Type} (step : State → Option State) (world : State → World)
    (exited : State → Bool) : Sim.Semantics
    where
  State := State
  Step state events next := step state = some next ∧ world next = world state ++ events
  Halted state := exited state

end Backend

end Millipede
