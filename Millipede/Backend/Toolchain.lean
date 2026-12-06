module

public import Millipede.Core.Value
public import Millipede.Core.Cost
public import Millipede.Compile.LinSyntax
public import Millipede.Compile.Syscall
public import Millipede.Object.Loader
public import Millipede.Object.Link
public import Millipede.Link.Simulation
public import Millipede.Backend.Machine

/-!
# Targets

A target is what the compiler and the correctness theorem know of one instruction set and
operating system. It has two parts. The toolchain is the data the compiler runs: the width of a
word, the system-call model, the backend stages after `linearize`, the frame model and the
object format with its linker and loader. The machine model is the trusted semantics of the
instruction set, which the headline theorem runs from the state the loader gives.
`Driver.compileUnit` and `Link.linkUnits` take only the toolchain, and the headline theorem takes
the whole target.

Every stage before the backend is shared by all targets, and the backend's own generic layer, the
register allocator, the frame layout, the assembled function and the object it is placed in, is
written once in `Millipede/Backend/`. A target supplies the rest: its registers and their
convention, its selector and encoder, and its models. `Millipede.Target.Target` lists the
toolchains built.
-/

@[expose] public section

namespace Millipede

/-- The object format of a target: how a relocatable object is written, how objects are linked
into an image, how an image is written as an executable, and how the operating system loads an
executable. This is data. -/
structure ObjectFormat where
  /-- the bytes of a relocatable object file -/
  writeObject : Obj.Object → List UInt8
  /-- the image that linking objects in order gives, or a message saying why they do not link -/
  link : List Obj.Object → Linker.LinkOptions → Except String Obj.Image
  /-- the bytes of an executable file for an image -/
  writeExecutable : Obj.Image → List UInt8
  /-- the state the operating system starts an executable in, or a message saying why it
  refuses the file; this is the trusted loader model -/
  load : Loader.LoadConfig → List UInt8 → Except String Loader.Loaded

/-- Whether the numbers of an image fit the fields of the ELF executable the writer gives for it:
the entry and each segment's address and memory size in 64 bits, the program headers in 16 bits
and each segment's bytes below `2^47`. -/
def imageFits (image : Obj.Image) : Bool :=
  decide (image.entry < 2 ^ 64) && decide (image.segments.length + 1 < 2 ^ 16) &&
    image.segments.all fun segment => decide (segment.vaddr < 2 ^ 64) &&
      decide (segment.memSize < 2 ^ 64) && decide (segment.bytes.length < 2 ^ 47)

/-- The object format of Linux on a machine: ELF64 objects and executables for the machine,
Millipede's linker, which refuses an image whose numbers do not fit an ELF executable, and the
loader model of Linux. -/
def ObjectFormat.elf (machine : Obj.Machine) : ObjectFormat where
  writeObject := Elf.relocatableBytes
  link objects opts := do
    let image ← Linker.link objects { opts with machine }
    if !imageFits image then throw "link: the image does not fit the fields of an executable"
    return image
  writeExecutable := Elf.executableBytes
  load := Loader.load machine

/-- What the reactor's entry code needs to know of a program: the symbols of `init` and `step`,
and the size of the root in bytes. This is data. -/
structure ReactorStub where
  /-- the symbol of `init` -/
  init : String
  /-- the symbol of `step` -/
  step : String
  /-- the size of the root in bytes -/
  rootBytes : Nat

/-- The data the compiler runs for one target. This is data, one value per target. -/
structure Toolchain where
  /-- the target's name, such as `x86_64-linux` -/
  name : String
  /-- the width of a machine word -/
  width : Core.Width
  /-- which buffers each system call reads and writes -/
  syscalls : SyscallSpec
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
  /-- the symbol where execution starts -/
  entrySymbol : String
  /-- the object that defines `entrySymbol`, the reactor: code that keeps the root in its frame,
  sets it to zero, calls `init` on it and then calls `step` on it forever -/
  entryStub : ReactorStub → Except String Obj.Object
  /-- the bytes of stack the reactor's own frame occupies, for a root of the given size -/
  stubStack : Nat → Nat
  /-- the instructions the reactor runs before its call of `init`, and around each call of
  `step`, for a root of the given size -/
  stubSteps : Nat → Nat × Nat
  /-- the cost model: the machine instructions one Core node may take, given the most words of
  any type the function being compiled names, and the instructions of a call's entry and exit -/
  costModel : Nat → Core.CostModel
  /-- the number of machine instructions selection gives for an allocated function -/
  codeLength : Lin.Fn (Lin.Loc Reg) → Except String Nat
  /-- whether an extern call ends the process -/
  exits : ExternCall → Bool
  /-- the reactor's entry code and the theorems that run it on the machine model, as the ledger
  names them -/
  entryCode : String

/-- The trusted model of a machine: its semantics for each oracle and loaded program, the state
it starts in, and the stack pointer of a state. Each step of the semantics is one instruction, so
a count of steps is a count of instructions. This is data. -/
structure MachineModel where
  /-- the machine's semantics, for the oracle that answers its extern calls and the program the
  loader has loaded -/
  semantics : Oracle → Loader.Loaded → Sim.Semantics
  /-- the state the machine starts in -/
  start : (oracle : Oracle) → (loaded : Loader.Loaded) → (semantics oracle loaded).State
  /-- the stack pointer of a state -/
  stackPointer : (oracle : Oracle) → (loaded : Loader.Loaded) → (semantics oracle loaded).State →
    Nat

/-- A target: the toolchain the compiler runs and the machine model the theorem runs. This is
data. -/
structure Target where
  /-- the compiler's part -/
  toolchain : Toolchain
  /-- the trusted machine model -/
  machine : MachineModel

namespace Backend

/-- The cost model of every target, a generous bound rather than a count: each Core node may take
`64 + 16 * words` instructions, where `words` is the most words of any type the function being
compiled names, which bounds the copies of an aggregate, and each call 128 instructions for its
entry, exit and the moves of its arguments. The build checks that the code of every function is
no longer than this allows for one pass over its body. -/
def costModel (words : Nat) : Core.CostModel :=
  { node := fun _ _ => 64 + 16 * words, entry := 128 }

/-- Whether an extern call ends the process on Linux. -/
def linuxExits (call : ExternCall) : Bool :=
  match call.name with
  | .syscall number => linuxSyscallExits number
  | .cfn _ => false

/-- What a fixed-width machine runs a loaded program against on Linux: its executable regions,
the system calls of Linux and the oracle. -/
def linuxEnv (oracle : Oracle) (loaded : Loader.Loaded) : MachEnv :=
  { code := loaded.executableRegions, syscalls := SyscallSpec.linux, oracle }

/-- A machine given by its step function as a semantics: a step is one machine step, its events
are the ones it appends to the world, and the machine has halted when the process has exited. -/
def stepSemantics {State : Type} (step : State → Option State) (world : State → World)
    (exited : State → Bool) : Sim.Semantics where
  State := State
  Step state events next := step state = some next ∧ world next = world state ++ events
  Halted state := exited state

end Backend

end Millipede
