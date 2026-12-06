module

public import Millipede.Target.A64.Select
public import Millipede.Target.A64.Asm
public import Millipede.Target.A64.Sem
public import Millipede.Backend.Emit
public import Millipede.Backend.Pipeline
public import Millipede.Backend.Toolchain

/-!
# The AArch64 Linux target

`A64.linuxToolchain` is the toolchain of AArch64 Linux: the backend's generic passes over the
registers of AAPCS64, the AArch64 selector and encoder, the generic placement of functions in an
ELF64 object for `EM_AARCH64`, Millipede's linker and the loader model of Linux.
`A64.machineModel` is the trusted model of the machine, and `A64.linux` joins the two.
-/

@[expose] public section

namespace Millipede

namespace A64

open Millipede.Backend (roundUp16)

/-- How AArch64 code is laid out in `.text`: each function at a multiple of 16 bytes, with zero
bytes, the permanently undefined instruction `udf #0`, in the gaps. -/
def textLayout : Backend.TextLayout := { machine := .aarch64, fnAlign := 16, padByte := 0 }

/-- The relocatable object of a Lin module after register allocation. -/
def emitModule (mod : Lin.Module (Lin.Loc Reg)) : Except String Obj.Object :=
  Backend.emitModule textLayout (fun fn => do assemble (← select fn)) mod

/-- The registers the reactor sets to zero before anything reads them: every register but `sp`,
so that no value of the program is ever undefined, and `x29`, the null link of the frame-pointer
chain. -/
def zeroedRegs : List Reg :=
  [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16,
   .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

/-- The stores that set the `rootBytes` bytes at `sp` to zero, with `x0` holding zero: whole words
while they fit, then single bytes. -/
def zeroRoot (rootBytes : Nat) : List Instr :=
  (List.range (rootBytes / 8)).map (fun i => .str .w8 .x0 .sp (8 * i)) ++
    (List.range (rootBytes % 8)).map fun i => .str .w1 .x0 .sp (8 * (rootBytes / 8) + i)

/-- The instructions of the reactor, `_start`. Linux starts it with `sp` a multiple of 16. It sets
every register to zero, pushes a frame record with a null link and points `x29` at it, reserves
the root below, sets the root to zero, calls `init` with the root's address, and then calls
`step` with it forever. The label `0` is the loop. -/
def reactorInstrs (stub : ReactorStub) : List Instr :=
  zeroedRegs.map (fun r => .movz r 0 0) ++
  kit.pushRecord ++
  moveSp true (roundUp16 stub.rootBytes) ++ zeroRoot stub.rootBytes ++
  [.addImm .x0 .sp 0, .bl stub.init, .label 0, .addImm .x0 .sp 0, .bl stub.step, .b 0]

/-- The bytes of stack the reactor's frame occupies: the frame record and the root. -/
def reactorStack (rootBytes : Nat) : Nat := 16 + roundUp16 rootBytes

/-- The instructions the reactor runs before it calls `init`, its call included, and on each
round of its loop, the call of `step` included. -/
def reactorSteps (rootBytes : Nat) : Nat × Nat :=
  (zeroedRegs.length + 4 + (moveSp true (roundUp16 rootBytes)).length + rootBytes / 8 +
    rootBytes % 8 + 2, 3)

/-- The object of the reactor, which defines `_start` and imports `init` and `step`. The root's
words must be in reach of a store's offset from `sp`. -/
def reactorObject (stub : ReactorStub) : Except String Obj.Object := do
  if frameReach < roundUp16 stub.rootBytes then throw "the root is too large for the reactor's frame"
  let asm ← assemble (reactorInstrs stub)
  Backend.placeObject textLayout [("_start", asm)] [stub.init, stub.step]

/-- The number of instructions selection gives for an allocated function, labels left out. -/
def codeLength (fn : Lin.Fn (Lin.Loc Reg)) : Except String Nat := do
  let instrs ← select fn
  return (instrs.filter fun | .label _ => false | _ => true).length

/-- The toolchain of AArch64 Linux. -/
def linuxToolchain : Toolchain where
  name := "aarch64-linux"
  width := Core.Width.w64
  syscalls := SyscallSpec.linux
  Reg := Reg
  allocate := Backend.run regConv
  emit := emitModule
  frameBytes := fun fn => (Frame.ofFn fn).stackBytes
  objectFormat := .elf .aarch64
  entrySymbol := "_start"
  entryStub := reactorObject
  stubStack := reactorStack
  stubSteps := reactorSteps
  costModel := Backend.costModel
  codeLength := codeLength
  exits := Backend.linuxExits
  entryCode := "A64.reactorInstrs, run by no theorem yet (doc/claims/a64.md)"

/-- What the machine runs a loaded program against. -/
abbrev machEnv (oracle : Oracle) (loaded : Loader.Loaded) : MachEnv := Backend.linuxEnv oracle loaded

/-- The machine as a semantics, whose steps are those of `step`. -/
def machineSemantics (oracle : Oracle) (loaded : Loader.Loaded) : Sim.Semantics :=
  Backend.stepSemantics (step (machEnv oracle loaded)) (·.world) (·.exitStatus.isSome)

/-- The state Linux starts a loaded program in, as the model has it: the program counter at the
entry, `sp` at the top of the stack, every other register and flag undefined, and no events. -/
def startState (loaded : Loader.Loaded) : MachState :=
  { regs := fun reg => if reg = .sp then some (BitVec.ofNat 64 loaded.stackPointer) else none,
    pc := BitVec.ofNat 64 loaded.entry, flags := Flags.undefined, mem := loaded.memory,
    world := [] }

/-- The machine model of AArch64 Linux. -/
def machineModel : MachineModel where
  semantics := machineSemantics
  start _ loaded := startState loaded
  stackPointer _ _ state := ((state.regs .sp).map BitVec.toNat).getD 0

/-- The target AArch64 Linux. -/
def linux : Target := { toolchain := linuxToolchain, machine := machineModel }

end A64

end Millipede
