module

public import Millipede.Core.Value
public import Millipede.Core.Cost
public import Millipede.Compile.LinSyntax
public import Millipede.Compile.Syscall
public import Millipede.Compile.Abi
public import Millipede.Object.Loader
public import Millipede.Object.Link
public import Millipede.Link.Simulation
public import Millipede.Backend.Machine

/-!
# Targets

A target is what the compiler and the correctness theorem know of one instruction set and
operating system: the toolchain, the data the compiler runs, and the machine model, the trusted
semantics that the headline theorem runs from the state the loader gives. `Driver.compileUnit`
and `Link.linkUnits` take only the toolchain. `Millipede.Target.Target` lists the toolchains built.
-/

@[expose] public section

namespace Millipede

/-- A target's object format: its object and executable writers, linker and loader. This is data. -/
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

/-- Whether the numbers of an image fit the fields of the ELF executable written for it. -/
def imageFits (image : Obj.Image) : Bool :=
  decide (image.entry < 2 ^ 64) && decide (image.segments.length + 1 < 2 ^ 16) &&
    image.segments.all fun segment => decide (segment.vaddr < 2 ^ 64) &&
      decide (segment.memSize < 2 ^ 64) && decide (segment.bytes.length < 2 ^ 47)

/-- The object format of Linux on a machine: ELF64 files, Millipede's linker, which refuses an
image that does not fit an ELF executable, and the loader model of Linux. -/
def ObjectFormat.elf (machine : Obj.Machine) : ObjectFormat where
  writeObject := Elf.relocatableBytes
  link objects opts := do
    let image ← Linker.link objects { opts with machine }
    if !imageFits image then throw "link: the image does not fit the fields of an executable"
    return image
  writeExecutable := Elf.executableBytes
  load := Loader.load machine

/-- What the reactor needs of a program: `init`, `step` and the root's size. This is data. -/
structure ReactorStub where
  /-- the symbol of `init` -/
  init : String
  /-- the symbol of `step` -/
  step : String
  /-- the size of the root in bytes -/
  rootBytes : Nat

/-- The slices among the parameters of a signature, each with the index of the argument word that
holds its address and whether it is exclusive, under the convention `conv`. -/
def syscallSlots (sig : Core.Sig) (conv : Lower.Convention) : List (Nat × Bool) :=
  ((sig.params.zip conv.params).foldl
    (fun acc (ty, cls) =>
      (acc.1 ++ (match ty with
        | .slice exclusive _ => [(acc.2, exclusive)]
        | _ => []), acc.2 + cls.wordCount)) ([], 0)).1

/-- Whether `SyscallSpec.linux` agrees with Core's view of a system call of `number` made at
`sig`: `read`, number 0, writes its one exclusive byte slice and `write`, number 1, reads its one
shared byte slice, each passed as the second and third of three argument words, and every other
call passes no slice. The compile refuses a system call for which this fails. -/
def SyscallSpec.linuxAgrees (width : Core.Width) (number : Nat) (sig : Core.Sig) : Bool :=
  match Lower.Convention.ofSig width sig with
  | .error _ => true
  | .ok conv =>
    if (number == 0 || number == 1) && conv.argWords == 3 then
      syscallSlots sig conv == [(1, number == 0)]
    else (syscallSlots sig conv).isEmpty

/-- The data the compiler runs for one target. This is data, one value per target. -/
structure Toolchain where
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
  /-- the symbol where execution starts -/
  entrySymbol : String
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
  /-- whether an extern call ends the process -/
  exits : ExternCall → Bool
  /-- the reactor's entry code and the theorems that run it, as the ledger names them -/
  entryCode : String

/-- The trusted model of a machine, each of whose steps is one instruction. This is data. -/
structure MachineModel where
  /-- the machine's semantics for an oracle and a loaded program -/
  semantics : Oracle → Loader.Loaded → Sim.Semantics
  /-- the state the machine starts in -/
  start : (oracle : Oracle) → (loaded : Loader.Loaded) → (semantics oracle loaded).State
  /-- the stack pointer of a state -/
  stackPointer : (oracle : Oracle) → (loaded : Loader.Loaded) → (semantics oracle loaded).State →
    Nat

/-- A target: the compiler's toolchain and the theorem's machine model. This is data. -/
structure Target where
  /-- the compiler's part -/
  toolchain : Toolchain
  /-- the trusted machine model -/
  machine : MachineModel

namespace Backend

/-- The cost model of every target, a generous bound: each Core node may take `64 + 16 * words`
instructions, `words` the most words of any type the function names, and each call 128 more. -/
def costModel (words : Nat) : Core.CostModel :=
  { node := fun _ _ => 64 + 16 * words, entry := 128 }

/-- Whether an extern call ends the process on Linux. -/
def linuxExits (call : ExternCall) : Bool :=
  match call.name with
  | .syscall number => linuxSyscallExits number
  | .cfn _ => false

/-- What a fixed-width machine runs a loaded program against on Linux. -/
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
