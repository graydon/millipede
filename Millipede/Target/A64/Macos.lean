module

public import Millipede.Target.A64.Toolchain
public import Millipede.Object.MachOLoad

/-!
# The arm64 macOS target

macOS has no stable interface of system calls, so a program calls `read`, `write`, `_exit` and
`exit` of libSystem as a C compiler's output does. `Os.macos` names those functions,
`A64.macosToolchain` compiles for them with the AArch64 backend and links Mach-O executables, and
`A64.macosMachine` is the trusted model of the machine with libSystem's entry points. `A64.macos`
joins the two.
-/

namespace Millipede

/-- macOS, where a program makes each system call through libSystem: `read` and `write`, and
`_exit` and `exit` for Linux's `exit` and `exit_group`, each spelled with C's leading underscore.
The process starts at `_start`, which `LC_MAIN` names by its offset. -/
@[expose]
public def Os.macos : Os where
  name := "macos"
  serviceCalls := some [(0, "_read"), (1, "_write"), (60, "__exit"), (231, "_exit")]
  entrySymbol := "_start"
  imports := MachO.libSystemImports

namespace A64

/-- The toolchain of arm64 macOS: the AArch64 backend, whose system calls become calls of
libSystem's functions before register allocation, the AArch64 reactor, which dyld calls through
`LC_MAIN` and which never returns, and the Mach-O object format. -/
@[expose]
public def macosToolchain : Toolchain where
  name := "arm64-macos"
  width := Core.Width.w64
  syscalls := SyscallSpec.linux
  syscallAgrees := SyscallSpec.linuxAgrees .w64
  Reg := Reg
  allocate mod := do
    Backend.run regConv 64 (← Backend.callServices Os.macos mod)
  optReport := Backend.optReport regConv 64
  emit := link.toolchain.emit
  frameBytes fn := (Frame.ofFn fn).stackBytes
  objectFormat := .macho
  os := Os.macos
  entryStub := link.toolchain.entryStub
  stubStack := reactorStack
  stubSteps := reactorSteps
  costModel := Backend.costModel
  codeLength := codeLength
  maxInstrLen := A64.kit.maxInstrLen
  exits := Backend.linuxExits
  entryCode := "A64.reactorInstrs, run on the macOS model by Millipede.A64.macosReactorRun"

/-- The registers a C function may change under AAPCS64 besides its result in `x0`: the argument
and temporary registers, the platform register `x18`, which macOS reserves, and the link
register. -/
@[expose]
public def callClobbered : List Reg :=
  [.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
    .x18, .x30]

/-- The x86-64 Linux number of the system call a function of libSystem makes. -/
@[expose]
public def macosService (symbol : String) : Option Nat :=
  ((Os.macos.serviceCalls.getD []).find? (·.2 == symbol)).map Prod.fst

/-- One step of arm64 macOS: at the entry of the stub of an imported function, the call of that
function of libSystem, and elsewhere a step of the processor. This is the trusted model of
libSystem's entry points: the function makes its system call with its arguments in `x0` to `x5`
as AAPCS64 passes them and its result in `x0`, leaves the registers `callClobbered` names and
the flags undefined as a C function may, and returns to the address in `x30`, unless it ends the
process. -/
@[expose]
public def macosStep (env : MachEnv) (imports : List Loader.LoadedImport) (state : MachState) :
    Option MachState := do
  if state.exitStatus.isSome then
    none
  match imports.find? (fun imp => BitVec.ofNat 64 imp.entry == state.pc) with
  | none =>
    step env state
  | some imp =>
    let number ← macosService imp.symbol
    let effect ←
      Backend.performService env.syscalls env.oracle
          { regs := state.regs, mem := state.mem, world := state.world } syscallArgRegs number
    let back ← state.regs .x30
    return {
        regs := fun reg =>
          if reg = .x0 then some effect.result
          else if callClobbered.contains reg then none else state.regs reg,
        pc := back, flags := Flags.undefined, mem := effect.mem, world := effect.world,
        exitStatus := effect.exitStatus }

/-- The arm64 macOS machine as a semantics, whose steps are those of `macosStep`. -/
@[expose]
public def macosSemantics (oracle : Oracle) (loaded : Loader.Loaded) : Sim.Semantics :=
  Backend.stepSemantics (macosStep (machEnv oracle loaded) loaded.imports) (·.world)
    (·.exitStatus.isSome)

/-- The machine model of arm64 macOS, which starts a program as dyld calls its entry: the program
counter at the entry, `sp` at the top of the stack and every other register and flag undefined. -/
@[expose]
public def macosMachine : MachineModel where
  semantics := macosSemantics
  start _ loaded := startState loaded
  stackPointer _ _ state := ((state.regs .sp).map BitVec.toNat).getD 0

/-- The target arm64 macOS. -/
@[expose]
public def macos : Target :=
  { toolchain := macosToolchain, machine := macosMachine }

end A64

end Millipede
