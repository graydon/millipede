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
public import Millipede.Target.X64.RegConv
public import Millipede.Backend.Pipeline
public import Millipede.Backend.Toolchain

/-!
# The x86-64 Linux target

`X64.linuxToolchain` is the toolchain of x86-64 Linux: the backend's generic passes over the
registers of the System V convention, the x86-64 selector and encoder, the generic placement of
functions in an ELF64 object, Millipede's linker and the loader model of Linux.
`X64.machineModel` is the trusted model of the machine, and `X64.linux` joins the two.
-/

@[expose] public section

namespace Millipede

namespace X64

open Millipede.Backend (roundUp16)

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
  link objects opts := linkElf objects { opts with machine := .x86_64 }
  writeExecutable := Elf.executableBytes
  load := Loader.load .x86_64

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
  Backend.placeObject textLayout [("_start", asm)] [stub.init, stub.step]

/-- The toolchain of x86-64 Linux. -/
def linuxToolchain : Toolchain where
  name := "x86_64-linux"
  width := Core.Width.w64
  syscalls := SyscallSpec.linux
  Reg := Reg
  allocate := Backend.run regConv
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
  entryCode := "X64.reactorInstrs, run by Millipede.Link.prologue_runs and Millipede.Link.call_enters"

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
