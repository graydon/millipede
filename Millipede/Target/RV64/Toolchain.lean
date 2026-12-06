module

public import Millipede.Target.RV64.Select
public import Millipede.Target.RV64.Asm
public import Millipede.Backend.Emit
public import Millipede.Backend.Pipeline
public import Millipede.Backend.Toolchain

/-!
# The RISC-V 64 Linux target

`RV64.linuxToolchain` is the toolchain of RISC-V 64 Linux: the backend's generic passes over the
registers of the standard convention, the RISC-V selector and encoder, the generic placement of
functions in an ELF64 object for `EM_RISCV` with the soft-float LP64 ABI, Millipede's linker and
the loader model of Linux. `RV64.machineModel` is the trusted model of the machine, and
`RV64.linux` joins the two.

The front end and every stage down to allocated Lin are the ones every target runs, so a module
compiles for RISC-V from the same Core module, against the declarations of its imports as
compiled for RISC-V.
-/

@[expose] public section

namespace Millipede

namespace RV64

open Millipede.Backend (roundUp16)

/-- How RISC-V code is laid out in `.text`: each function at a multiple of 16 bytes, with zero
bytes, which are an illegal instruction, in the gaps. -/
def textLayout : Backend.TextLayout := { machine := .riscv64, fnAlign := 16, padByte := 0 }

/-- The relocatable object of a Lin module after register allocation. -/
def emitModule (mod : Lin.Module (Lin.Loc Reg)) : Except String Obj.Object :=
  Backend.emitModule textLayout (fun fn => do assemble (← select fn)) mod

/-- The registers the reactor sets to zero before anything reads them: every register but `zero`
and `sp`, so that no value of the program is ever undefined, and `s0`, the null link of the
frame-pointer chain. -/
def zeroedRegs : List Reg :=
  [.ra, .gp, .tp, .t0, .t1, .t2, .s0, .s1, .a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7, .s2, .s3,
   .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11, .t3, .t4, .t5, .t6]

/-- The stores of `zero` that set the `rootBytes` bytes at `sp` to zero: whole words while they
fit, then single bytes. -/
def zeroRoot (rootBytes : Nat) : List Instr :=
  let byteAt (width : Flat.Width) (offset : Nat) : List Instr :=
    let at_ := addressFor .sp offset
    at_.code ++ [.store width .zero at_.base at_.offset]
  (List.range (rootBytes / 8)).flatMap (fun i => byteAt .w8 (8 * i)) ++
    (List.range (rootBytes % 8)).flatMap fun i => byteAt .w1 (8 * (rootBytes / 8) + i)

/-- The instructions of the reactor, `_start`. Linux starts it with `sp` a multiple of 16. It sets
every register to zero, pushes a frame record with a null link and points `s0` above it, reserves
the root below, sets the root to zero, calls `init` with the root's address, and then calls
`step` with it forever. The label `0` is the loop. -/
def reactorInstrs (stub : ReactorStub) : List Instr :=
  zeroedRegs.map (fun r => .imm .addi r .zero 0) ++
  [.imm .addi .sp .sp (-16), .store .w8 .s0 .sp 0, .store .w8 .ra .sp 8, .imm .addi .s0 .sp 16] ++
  moveSp true (roundUp16 stub.rootBytes) ++ zeroRoot stub.rootBytes ++
  [.imm .addi .a0 .sp 0, .call stub.init, .label 0, .imm .addi .a0 .sp 0, .call stub.step, .j 0]

/-- The bytes of stack the reactor's frame occupies: the frame record and the root. -/
def reactorStack (rootBytes : Nat) : Nat := 16 + roundUp16 rootBytes

/-- The instructions the reactor runs before it calls `init`, its call included, and on each
round of its loop, the call of `step` included. Every instruction before the loop is one machine
instruction. -/
def reactorSteps (rootBytes : Nat) : Nat × Nat :=
  let instrs := reactorInstrs { init := "", step := "", rootBytes }
  ((instrs.takeWhile (· != .label 0)).length, 3)

/-- The object of the reactor, which defines `_start` and imports `init` and `step`. -/
def reactorObject (stub : ReactorStub) : Except String Obj.Object := do
  let asm ← assemble (reactorInstrs stub)
  Backend.placeObject textLayout [("_start", asm)] [stub.init, stub.step]

/-- The cost model of RISC-V, a generous bound rather than a count, of the same shape as the other
targets': each Core node may take `64 + 16 * words` instructions, where `words` is the most words
of any type the function being compiled names, and each call 128 instructions for its entry,
exit and the moves of its arguments. The build checks that the code of every function is no
longer than this allows for one pass over its body. -/
def costModel (words : Nat) : Core.CostModel :=
  { node := fun _ _ => 64 + 16 * words, entry := 128 }

/-- The number of machine instructions selection and the assembler give for an allocated
function. -/
def codeLength (fn : Lin.Fn (Lin.Loc Reg)) : Except String Nat := do
  let asm ← assemble (← select fn)
  return asm.bytes.length / instrLength

/-- The toolchain of RISC-V 64 Linux. -/
def linuxToolchain : Toolchain where
  name := "riscv64-linux"
  width := Core.Width.w64
  syscalls := SyscallSpec.linux
  Reg := Reg
  allocate := Backend.run regConv
  emit := emitModule
  frameBytes := fun fn => (Frame.ofFn fn).stackBytes
  objectFormat := .elf .riscv64
  entrySymbol := "_start"
  entryStub := reactorObject
  stubStack := reactorStack
  stubSteps := reactorSteps
  costModel := costModel
  codeLength := codeLength
  exits := fun call => match call.name with
    | .syscall number => linuxSyscallExits number
    | .cfn _ => false
  entryCode := "RV64.reactorInstrs, run by no theorem yet (doc/claims/rv64.md)"

/-- What the machine runs a loaded program against: its executable regions, the system calls of
Linux and the oracle. -/
def machEnv (oracle : Oracle) (loaded : Loader.Loaded) : MachEnv :=
  { code := loaded.executableRegions, syscalls := SyscallSpec.linux, oracle }

/-- The RISC-V machine as a semantics. A step is one step of `RV64.step`, and its events are the
ones it appends to the world. The machine has halted when the process has exited. -/
def machineSemantics (oracle : Oracle) (loaded : Loader.Loaded) : Sim.Semantics where
  State := MachState
  Step state events next := step (machEnv oracle loaded) state = some next ∧
    next.world = state.world ++ events
  Halted state := state.exitStatus.isSome

/-- The state Linux starts a loaded program in, as the model has it: the program counter at the
entry, `sp` at the top of the stack, every other register undefined, and no events. -/
def startState (loaded : Loader.Loaded) : MachState :=
  { regs := fun reg => if reg = .sp then some (BitVec.ofNat 64 loaded.stackPointer) else none,
    pc := BitVec.ofNat 64 loaded.entry, mem := loaded.memory, world := [] }

/-- The machine model of RISC-V 64 Linux. -/
def machineModel : MachineModel where
  semantics := machineSemantics
  start _ loaded := startState loaded
  stackPointer _ _ state := ((state.regs .sp).map BitVec.toNat).getD 0

/-- The target RISC-V 64 Linux. -/
def linux : Target := { toolchain := linuxToolchain, machine := machineModel }

end RV64

end Millipede
