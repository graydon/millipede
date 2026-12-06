module

public import Millipede.Core.Value
public import Millipede.Core.Cost
public import Millipede.Compile.LinSyntax
public import Millipede.Compile.Syscall
public import Millipede.Object.Loader
public import Millipede.Object.Link
public import Millipede.Link.Simulation
public import Millipede.Target.X64.Emit
public import Millipede.Target.X64.Frame
public import Millipede.Target.X64.Syscall
public import Millipede.Target.X64.Sem
public import Millipede.Backend.Pipeline

/-!
# Targets

A target is what the compiler and the correctness theorem know of one instruction set and
operating system. It has two parts. The toolchain is the data the compiler runs: the width of a
word, the system-call model, the backend stages after `linearize`, the frame model and the
object format with its linker and loader. The machine model is the trusted semantics of the
instruction set, which the headline theorem runs from the state the loader gives.
`Driver.compileUnit` and `Link.linkUnits` take only the toolchain, and the headline theorem takes
the whole target.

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

/-- Whether the numbers of an image fit the fields of the ELF executable the writer gives for it:
the entry and each segment's address and memory size in 64 bits, the program headers in 16 bits
and each segment's bytes below `2^47`. -/
def imageFits (image : Obj.Image) : Bool :=
  decide (image.entry < 2 ^ 64) && decide (image.segments.length + 1 < 2 ^ 16) &&
    image.segments.all fun segment => decide (segment.vaddr < 2 ^ 64) &&
      decide (segment.memSize < 2 ^ 64) && decide (segment.bytes.length < 2 ^ 47)

/-- Millipede's linker, refusing an image whose numbers do not fit an ELF executable. -/
def linkElf (objects : List Obj.Object) (opts : Linker.LinkOptions) : Except String Obj.Image := do
  let image ← Linker.link objects opts
  if !imageFits image then throw "link: the image does not fit the fields of an executable"
  return image

/-- The object format of x86-64 Linux: ELF64 objects and executables, Millipede's linker, and
the loader model of Linux. -/
def elfFormat : ObjectFormat where
  writeObject := Elf.relocatableBytes
  link := linkElf
  writeExecutable := Elf.executableBytes
  load := Loader.load

/-- The bytes the reactor's frame reserves for the root below its saved `rbp`: the root rounded
up to 16 bytes, and 8 more, so that `rsp` is aligned to 16 bytes at each call. -/
def rootReserve (rootBytes : Nat) : Nat := roundUp16 rootBytes + 8

/-- The stores that set the `rootBytes` bytes at `rsp` to zero, with `rax` holding zero: whole
words while they fit, then single bytes. -/
def zeroRoot (rootBytes : Nat) : List Instr :=
  (List.range (rootBytes / 8)).map (fun i => .store64 { base := .rsp, disp := 8 * i } .rax) ++
    (List.range (rootBytes % 8)).map fun i =>
      .store8 { base := .rsp, disp := 8 * (rootBytes / 8) + i } .rax

/-- The instructions of the reactor, `_start`. Linux starts it with `rsp` aligned to 16 bytes and
every other register undefined. It gives `rbp`, `rbx` and `r12` to `r15` the value zero, which
the callees' convention needs defined, pushes the zero `rbp` as the null link of the frame-pointer
chain and points `rbp` at it, reserves the root below, sets the root to zero, calls `init` with
the root's address, and then calls `step` with it forever. The label `0` is the loop. -/
def reactorInstrs (stub : ReactorStub) : List Instr :=
  [.movRI .rbp 0, .movRI .rbx 0, .movRI .r12 0, .movRI .r13 0, .movRI .r14 0, .movRI .r15 0,
   .push .rbp, .movRR .rbp .rsp, .aluRI .sub .rsp (rootReserve stub.rootBytes), .movRI .rax 0] ++
  zeroRoot stub.rootBytes ++
  [.movRR .rdi .rsp, .call stub.init, .label 0, .movRR .rdi .rsp, .call stub.step, .jmp 0]

/-- The bytes of stack the reactor's frame occupies: the saved `rbp` and the reserve. -/
def reactorStack (rootBytes : Nat) : Nat := 8 + rootReserve rootBytes

/-- The instructions the reactor runs before it calls `init`, its call included, and on each
round of its loop, the call of `step` included. -/
def reactorSteps (rootBytes : Nat) : Nat × Nat :=
  (12 + rootBytes / 8 + rootBytes % 8, 3)

/-- The cost model of x86-64, a generous bound rather than a count: each Core node may take
`64 + 16 * words` instructions, where `words` is the most words of any type the function being
compiled names, which bounds the copies of an aggregate, and each call 128 instructions for its
entry, exit and the moves of its arguments. The build checks that the code of every function is
no longer than this allows for one pass over its body. -/
def costModel (words : Nat) : Core.CostModel :=
  { node := fun _ _ => 64 + 16 * words, entry := 128 }

/-- The number of instructions selection gives for an allocated function, labels left out. -/
def codeLength (fn : Lin.Fn (Lin.Loc Reg)) : Except String Nat := do
  let instrs ← select fn
  return (instrs.filter fun | .label _ => false | _ => true).length

/-- The object of the reactor, which defines `_start` and imports `init` and `step`. -/
def reactorObject (stub : ReactorStub) : Except String Obj.Object := do
  if 2 ^ 31 ≤ rootReserve stub.rootBytes then throw "the root is too large for the reactor's frame"
  let asm ← assemble (reactorInstrs stub)
  let placed : List PlacedFn := placeFns 0 [("_start", asm)]
  let symbols : List Obj.Symbol := moduleSymbols placed [stub.init, stub.step]
  let relocs ← placed.flatMapM (fnRelocs symbols)
  return { sections := [{ name := ".text", kind := .text, align := fnAlign, bytes := textBytes placed }]
           symbols, relocs }

/-- The toolchain of x86-64 Linux. -/
def linuxToolchain : Toolchain where
  name := "x86_64-linux"
  width := Core.Width.w64
  syscalls := SyscallSpec.linux
  Reg := Reg
  allocate := Backend.run
  emit := emitModule
  frameBytes := fun fn => (Frame.ofFn fn).stackBytes
  objectFormat := elfFormat
  entrySymbol := "_start"
  entryStub := reactorObject
  stubStack := reactorStack
  stubSteps := reactorSteps
  costModel := costModel
  codeLength := codeLength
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
