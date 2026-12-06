module

public import Millipede.Core.Value
public import Millipede.Compile.LinSyntax
public import Millipede.Compile.Syscall
public import Millipede.Object.Loader
public import Millipede.Object.Link
public import Millipede.Link.Simulation
public import Millipede.Target.X64.Emit
public import Millipede.Target.X64.Frame
public import Millipede.Target.X64.Syscall
public import Millipede.Target.X64.Sem

/-!
# Targets

A target is what the compiler and the correctness theorem know of one instruction set and
operating system. It has two parts. The toolchain is the data the compiler runs: the width of a
word, the system-call model, the backend stages after `linearize`, the frame model and the
object format with its linker and loader. The machine model is the trusted semantics of the
instruction set, which the headline theorem runs from the state the loader gives. The driver
`compileModule` takes only the toolchain, and the headline theorem takes the whole target.

`X64.linuxToolchain` is the toolchain of x86-64 Linux, the only target built.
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
  /-- the object that defines `entrySymbol`: code that calls the given symbol, the reactor's
  main function, with the stack aligned as the C convention wants at a call -/
  entryStub : String → Except String Obj.Object
  /-- whether an extern call ends the process -/
  exits : ExternCall → Bool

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

namespace X64

/-- The object format of x86-64 Linux: ELF64 objects and executables, Millipede's linker, and
the loader model of Linux. -/
def elfFormat : ObjectFormat where
  writeObject := Elf.relocatableBytes
  link := Linker.link
  writeExecutable := Elf.executableBytes
  load := Loader.load

/-- The entry stub of x86-64 Linux, `_start`. Linux starts it with `rsp` aligned to 16 bytes,
so its `call` gives the called function the alignment of an ordinary call. The called function
never returns, and if it did the stub would end the process with `exit(0)`. -/
def startStub (main : String) : Except String Obj.Object := do
  let asm ← assemble [.call main, .movRI .rax 60, .movRI .rdi 0, .syscall]
  let placed : List PlacedFn := placeFns 0 [("_start", asm)]
  let symbols : List Obj.Symbol := moduleSymbols placed [main]
  let relocs ← placed.flatMapM (fnRelocs symbols)
  return { sections := [{ name := ".text", kind := .text, align := fnAlign, bytes := textBytes placed }]
           symbols, relocs }

/-- The toolchain of x86-64 Linux. The branch pass and register allocation are not built yet, so
`allocate` refuses every module with a message that says so. -/
def linuxToolchain : Toolchain where
  name := "x86_64-linux"
  width := Core.Width.w64
  syscalls := SyscallSpec.linux
  Reg := Reg
  allocate := fun _ => .error "the branch pass and register allocation are not built yet"
  emit := emitModule
  frameBytes := fun fn => (Frame.ofFn fn).stackBytes
  objectFormat := elfFormat
  entrySymbol := "_start"
  entryStub := startStub
  exits := fun call => match call.name with
    | .syscall number => linuxSyscallExits number
    | .cfn _ => false

/-- What the machine runs a loaded program against: its executable regions, the system calls of
Linux and the oracle. No C function is linked yet, so the program has no C entries. -/
def machEnv (oracle : Oracle) (loaded : Loader.Loaded) : MachEnv :=
  { code := loaded.executableRegions, cEntries := [], syscalls := SyscallSpec.linux, oracle }

/-- The x86-64 machine as a semantics. A step is one step of `X64.step`, and its events are the
ones it appends to the world. The machine has halted when the process has exited. -/
def machineSemantics (oracle : Oracle) (loaded : Loader.Loaded) : Sim.Semantics where
  State := MachState
  Step state events next := step (machEnv oracle loaded) state = some next ∧
    next.world = state.world ++ events
  Halted state := state.exitStatus.isSome

/-- The state Linux starts a loaded program in, as the model has it: `rip` at the entry, `rsp` at
the top of the stack, every other register and flag undefined, and no events. -/
def startState (loaded : Loader.Loaded) : MachState :=
  { regs := fun reg => if reg = .rsp then some (BitVec.ofNat 64 loaded.stackPointer) else none,
    rip := BitVec.ofNat 64 loaded.entry, flags := Flags.undefined, mem := loaded.memory,
    world := [] }

/-- The machine model of x86-64 Linux. -/
def machineModel : MachineModel where
  semantics := machineSemantics
  start _ loaded := startState loaded
  stackPointer _ _ state := ((state.regs .rsp).map BitVec.toNat).getD 0

/-- The x86-64 machine is deterministic: `X64.step` is a function, and the events of a step are
the part of the world it appends. -/
theorem machineSemantics_deterministic (oracle : Oracle) (loaded : Loader.Loaded) :
    (machineSemantics oracle loaded).Deterministic where
  step := by
    intro state next₁ next₂ events₁ events₂ ⟨step₁, world₁⟩ ⟨step₂, world₂⟩
    have same : next₁ = next₂ := Option.some.inj (step₁.symm.trans step₂)
    subst same
    exact ⟨List.append_cancel_left (world₁.symm.trans world₂), rfl⟩
  haltedNoStep := by
    intro state next events halted ⟨stepped, _⟩
    simp [machineSemantics] at halted
    simp [step, halted] at stepped

/-- The target x86-64 Linux. -/
def linux : Target := { toolchain := linuxToolchain, machine := machineModel }

end X64

end Millipede
