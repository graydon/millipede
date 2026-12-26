module

public import Millipede.Target.X64.Toolchain
public import Millipede.Object.PeLoad
public import Millipede.Backend.Realise

/-!
# The x86-64 Windows target

Windows offers file input and output and the end of the process through kernel32, whose functions
take handles and follow the Win64 convention, so every program carries a small runtime of three
functions that make Linux's `read`, `write` and `exit` with kernel32's `ReadFile`, `WriteFile`
and `ExitProcess`. `Os.windows` names them, `X64.windowsToolchain` compiles for them with the
x86-64 backend and links PE executables with the runtime, and `X64.windowsMachine` is the trusted
model of the machine with kernel32's entry points. `X64.windows` joins the two.

Calls between Millipede's functions keep the System V convention on Windows, and the runtime's
functions take their arguments as System V passes them, so only the runtime makes Win64 calls.
-/

namespace Millipede

/-- Windows on x86-64, where a program makes each system call through a function of its runtime:
`__mp_read`, `__mp_write` and `__mp_exit`. The process starts at `_start`, which Windows calls,
and imports the functions of kernel32 the runtime calls. -/
@[expose] public def Os.windows : Os where
  name := "windows"
  serviceCalls := some [(0, "__mp_read"), (1, "__mp_write"), (60, "__mp_exit")]
  entrySymbol := "_start"
  imports := Pe.kernel32Imports

namespace X64

/-! ## The runtime -/

/-- The instructions of `__mp_read` or `__mp_write`, which move bytes with kernel32's function
`transfer`, `ReadFile` or `WriteFile`. Called under System V with the stream's number in `rdi`,
the buffer in `rsi` and the length in `rdx`, it saves `rbx` and `r12`, which keep the buffer and
the length across the call of `GetStdHandle(-10 - fd)`, and then calls
`transfer(handle, buffer, length, &count, 0)` with the count in its frame, the fifth argument
above the 32 bytes of shadow space and `rsp` 16-byte aligned, and returns the 32-bit count. -/
@[expose] public def transferInstrs (transfer : String) : List Instr :=
  [.push .rbp, .movRR .rbp .rsp, .push .rbx, .push .r12, .aluRI .sub .rsp 48, .movRR .rbx .rsi,
    .movRR .r12 .rdx, .movRI .rcx (2 ^ 64 - 10), .aluRR .sub .rcx .rdi, .call "GetStdHandle",
    .movRR .rcx .rax, .movRR .rdx .rbx, .movRR .r8 .r12, .lea .r9 { base := .rsp, disp := 40 },
    .movRI .rax 0, .store64 { base := .rsp, disp := 32 } .rax, .call transfer,
    .load32 .rax { base := .rsp, disp := 40 }, .movRI .rcx 0,
    .store64 { base := .rsp, disp := 0 } .rcx, .store64 { base := .rsp, disp := 8 } .rcx,
    .store64 { base := .rsp, disp := 16 } .rcx, .store64 { base := .rsp, disp := 24 } .rcx,
    .aluRI .add .rsp 48, .pop .r12, .pop .rbx, .pop .rbp, .ret]

/-- The instructions of `__mp_exit`, which calls `ExitProcess` with the status in `rdi`, above 32
bytes of shadow space, and never returns. -/
@[expose] public def exitInstrs : List Instr :=
  [.push .rbp, .movRR .rbp .rsp, .aluRI .sub .rsp 32, .movRR .rcx .rdi, .call "ExitProcess",
    .label 0, .jmp 0]

/-- The runtime's functions: each symbol with its instructions. -/
@[expose] public def runtimeFns : List (String × List Instr) :=
  [("__mp_read", transferInstrs "ReadFile"), ("__mp_write", transferInstrs "WriteFile"),
    ("__mp_exit", exitInstrs)]

/-- The object of the runtime, which defines its three functions and imports kernel32's. -/
@[expose] public def runtimeObject : Except String Obj.Object := do
  let assembled ←
    runtimeFns.mapM fun (symbol, instrs) => do
        pure (symbol, ← assemble instrs)
  Backend.placeObject textLayout assembled (Pe.kernel32Imports.map (·.symbol))

/-- The runtime's objects, which every link for Windows puts after the thunks. -/
@[expose] public def runtimePrelude : List Obj.Object :=
  match runtimeObject with
  | .ok obj => [obj]
  | .error _ => []

/-! ## The toolchain -/

/-- The object of the reactor for Windows, which calls the entry with `rsp` 8 above a multiple
of 16: the Linux reactor after `sub rsp, 8`, so that its frame is aligned as on Linux. -/
@[expose] public def windowsReactorObject (stub : ReactorStub) : Except String Obj.Object := do
  if 2 ^ 31 ≤ rootReserve stub.rootBytes then
    throw "the root is too large for the reactor's frame"
  let asm ← assemble (.aluRI .sub .rsp 8 :: reactorInstrs stub)
  Backend.placeObject textLayout [("_start", asm)] [stub.init, stub.step]

/-- The toolchain of x86-64 Windows: the x86-64 backend, whose system calls become calls of the
runtime's functions before register allocation, the reactor after one more instruction, and PE
files linked with the runtime. -/
@[expose] public def windowsToolchain : Toolchain where
  name := "x86_64-windows"
  width := Core.Width.w64
  syscalls := SyscallSpec.linux
  syscallAgrees := SyscallSpec.linuxAgrees .w64
  Reg := Reg
  allocate mod := do
    Backend.run regConv 64 (← Backend.callServices Os.windows mod)
  optReport := Backend.optReport regConv 64
  emit := emitModule
  frameBytes := fun fn => (Frame.ofFn fn).stackBytes
  objectFormat := .pe runtimePrelude
  os := Os.windows
  entryStub := windowsReactorObject
  stubStack rootBytes := reactorStack rootBytes + 8
  stubSteps rootBytes := ((reactorSteps rootBytes).1 + 1, (reactorSteps rootBytes).2)
  costModel := Backend.costModel
  codeLength := codeLength
  maxInstrLen := link.kit.maxInstrLen
  exits := Backend.linuxExits
  entryCode :=
    "X64.windowsReactorObject, run on the Windows model by Millipede.X64.windowsReactorRun"

/-! ## The machine -/

/-- The registers a Win64 function may change besides its result in `rax`. -/
@[expose] public def win64Volatile : List Reg :=
  [.rcx, .rdx, .r8, .r9, .r10, .r11]

/-- The standard stream that `GetStdHandle` names by its 32-bit argument: `-10`, `-11` and `-12`
name the input, the output and the error streams, 0, 1 and 2. -/
@[expose] public def stdStream (arg : BitVec 64) : Option Nat :=
  let value : Nat := arg.toNat % 2 ^ 32
  if 2 ^ 32 - 12 ≤ value then some (2 ^ 32 - 10 - value) else none

/-- The state after the Linux system call `number` with the argument words `args`, made as Linux
makes it at the `syscall` instruction, with its result in `rax`. -/
@[expose] public def systemCall (env : MachEnv) (state : MachState) (number : Nat) (args : List (BitVec 64)) :
    Option MachState := do
  let regs : Reg → Option (BitVec 64) := fun reg =>
    if reg = .rax then some (BitVec.ofNat 64 number) else (syscallArgRegs.zip args).lookup reg
  let effect ← linuxSyscall env.syscalls env.oracle state.world state.mem regs
  if !effect.buffers.definedIn effect.args state then
    none
  let written : MachState :=
    match effect.buffers.output with
    | none => state
    | some buf => state.markBytes (buf.addr effect.args) buf.len false
  return { written.setReg .rax effect.result with
      mem := effect.mem, world := effect.world, exitStatus := effect.exitStatus }

/-- The state a call of kernel32's function `symbol` leaves, as Windows makes it under the Win64
convention, from the state at its entry, where `rsp` is 8 above a multiple of 16 and holds the
return address. `GetStdHandle` returns the handle of the stream its argument names, and
`ReadFile` and `WriteFile` take one of those handles, a buffer, a 32-bit length, the address of
the 32-bit count and a null fifth argument above the shadow space, make Linux's `read` or `write`
on the stream with the handle's number, store the count and return 1. `ExitProcess` makes Linux's
`exit` and ends the process. A function leaves the registers `win64Volatile` names, the flags and
the 32 bytes of shadow space above its return address undefined, and returns to that address. -/
@[expose] public def kernel32Call (env : MachEnv) (handles : List Nat) (symbol : String) (state : MachState) :
    Option MachState := do
  let rsp ← state.regs .rsp
  if rsp.toNat % 16 ≠ 8 || !state.mem.writable (rsp.toNat + 8) 32 then
    none
  let popped ← state.pop
  let back ← popped.value
  let finish (after : MachState) (result : BitVec 64) : MachState :=
    { ((after.forgetRegs win64Volatile).setReg .rax result).setReg .rsp (rsp + 8) with
      rip := back, flags := Flags.undefined,
      undef := (after.markBytes (rsp.toNat + 8) 32 true).undef }
  match symbol with
  | "GetStdHandle" =>
    let handle ← handles[← stdStream (← state.regs .rcx)]?
    return finish state (BitVec.ofNat 64 handle)
  | "ReadFile" | "WriteFile" =>
    let stream ← handles.idxOf? (← state.regs .rcx).toNat
    let length : Nat := (← state.regs .r8).toNat % 2 ^ 32
    if (← state.loadAt 8 (rsp.toNat + 40)) ≠ some 0 then
      none
    let called ←
      systemCall env state (if symbol = "ReadFile" then 0 else 1)
          [BitVec.ofNat 64 stream, ← state.regs .rdx, BitVec.ofNat 64 length]
    let counted ← called.storeAt 4 (← state.regs .r9).toNat (called.regs .rax)
    return finish counted 1
  | "ExitProcess" =>
    systemCall env state 60 [← state.regs .rcx]
  | _ =>
    none

/-- One step of x86-64 Windows: at the entry of the thunk of an imported function, the call of
that function of kernel32, and elsewhere a step of the processor. This is the trusted model of
kernel32's entry points, which `kernel32Call` describes. A count that does not fit 32 bits cannot
be returned, so a run matches its source's only while every read and write moves fewer than
`2^32` bytes. -/
@[expose] public def windowsStep (env : MachEnv) (loaded : Loader.Loaded) (state : MachState) : Option MachState :=
  do
  if state.exitStatus.isSome then
    none
  match loaded.imports.find? (fun imp => BitVec.ofNat 64 imp.entry == state.rip) with
  | none =>
    step env state
  | some imp =>
    kernel32Call env loaded.stdHandles imp.symbol state

/-- The x86-64 Windows machine as a semantics, whose steps are those of `windowsStep`. -/
@[expose] public def windowsSemantics (oracle : Oracle) (loaded : Loader.Loaded) : Sim.Semantics :=
  Backend.stepSemantics (windowsStep (machEnv oracle loaded) loaded) (·.world) (·.exitStatus.isSome)

/-- The machine model of x86-64 Windows, which starts a program as Windows calls its entry: `rip`
at the entry, `rsp` at the top of the stack and every other register and flag undefined. -/
@[expose] public def windowsMachine : MachineModel where
  semantics := windowsSemantics
  start _ loaded := startState loaded
  stackPointer _ _ state := ((state.regs .rsp).map BitVec.toNat).getD 0

/-- The target x86-64 Windows. -/
@[expose] public def windows : Target :=
  { toolchain := windowsToolchain, machine := windowsMachine }

/-! ## The runtime's open claim -/

/-- One call of a runtime function on the Windows model: the system call it makes, what the
machine runs against, the function's placement, whose callees are kernel32's thunks, and the
state at its entry. This is data. -/
public structure RuntimeCall where
  /-- the system call the function makes, by its Linux number: 0, 1 or 60 -/
  number : Nat
  /-- what the machine runs against -/
  env : MachEnv
  /-- the loaded program, with its imports' thunks and the standard handles -/
  loaded : Loader.Loaded
  /-- the address of the function's code and of each function of kernel32 it calls -/
  placement : Backend.Placement
  /-- the state at the function's entry -/
  state : MachState

/-- The state `steps` steps of the Windows model after `state`, or `none` when it stops first. -/
@[expose] public def windowsRun (env : MachEnv) (loaded : Loader.Loaded) : Nat → MachState → Option MachState
  | 0, state => some state
  | steps + 1, state => do
    windowsRun env loaded steps (← windowsStep env loaded state)

/-- The premises of a call of a runtime function. This is proof-only evidence. -/
public structure RuntimeCall.Entered (call : RuntimeCall) : Prop where
  /-- the function's code, patched for its placement, is in read-only executable memory at `rip`,
  below `2^64` and disjoint from every imported thunk -/
  code :
    ∃ symbol instrs asm bytes,
      (Os.windows.serviceCalls.getD []).lookup call.number = some symbol ∧
        runtimeFns.lookup symbol = some instrs ∧
        assemble instrs = .ok asm ∧
        Backend.patchedBytes call.placement asm = some bytes ∧
        call.state.mem.readBytes call.placement.codeBase bytes.length = bytes ∧
        executable call.env call.placement.codeBase bytes.length ∧
        call.state.rip = BitVec.ofNat 64 call.placement.codeBase ∧
        call.placement.codeBase + bytes.length < 2 ^ 64 ∧
        (∀ offset < bytes.length,
          call.state.mem.writable (call.placement.codeBase + offset) 1 = false) ∧
        ∀ offset < bytes.length,
          call.loaded.imports.find?
              (fun imp =>
                BitVec.ofNat 64 imp.entry == BitVec.ofNat 64 (call.placement.codeBase + offset)) =
            none
  /-- each function the code calls is reached at the thunk of the kernel32 function of its name -/
  thunks :
    ∀ symbol addr,
      call.placement.symbolAddr symbol = some addr →
        call.loaded.imports.find? (fun imp => BitVec.ofNat 64 imp.entry == BitVec.ofNat 64 addr) =
          some { symbol, entry := addr }
  /-- the machine is running against Linux's system calls with no C entries -/
  machine :
    call.state.exitStatus = none ∧ call.env.cEntries = [] ∧ call.env.syscalls = SyscallSpec.linux
  /-- `rsp` is at least 128, below `2^64 - 8` and 8 above a multiple of 16, the defined return
  address is on top of the stack, and the 128 bytes below it may be written -/
  stack :
    ∃ rsp,
      call.state.regs .rsp = some rsp ∧
        rsp.toNat % 16 = 8 ∧
        128 ≤ rsp.toNat ∧
        rsp.toNat + 8 < 2 ^ 64 ∧
        call.state.mem.writable (rsp.toNat - 128) 136 ∧
        ∃ retAddr, call.state.loadAt 8 rsp.toNat = some (some retAddr)
  /-- the argument words are defined, a stream's number is below 3, a length is below `2^32`, and
  the buffer is valid and disjoint from the runtime's stack frame -/
  args :
    (call.state.regs .rdi).isSome ∧
      (call.number ≠ 60 →
        (∃ fd, call.state.regs .rdi = some fd ∧ fd.toNat < 3) ∧
          ∃ buf length,
            call.state.regs .rsi = some buf ∧
              call.state.regs .rdx = some length ∧
              length.toNat < 2 ^ 32 ∧
              (call.number = 0 → call.state.mem.writable buf.toNat length.toNat = true) ∧
              (call.number = 1 →
                call.state.mem.readable buf.toNat length.toNat = true ∧
                  !call.state.anyUndef buf.toNat length.toNat) ∧
              ∀ rsp,
                call.state.regs .rsp = some rsp →
                  0 < length.toNat →
                  buf.toNat + length.toNat ≤ rsp.toNat - 128 ∨ rsp.toNat + 8 ≤ buf.toNat)
  /-- the frame-pointer chain and the callee-saved registers are defined -/
  saved : ∀ reg ∈ Reg.rbp :: calleeSaved, (call.state.regs reg).isSome
  /-- the standard streams have three distinct handles below `2^64` -/
  handles :
    call.loaded.stdHandles.length = 3 ∧
      call.loaded.stdHandles.Nodup ∧ ∀ h ∈ call.loaded.stdHandles, h < 2 ^ 64

/-- The runtime makes each system call as Linux does: from the entry of the function of a system
call, under the System V convention, the Windows model either ends the process after the event of
`exit`, or returns to the caller after the event of the call, with the result in `rax` when it
fits 32 bits, `rsp` 8 higher and `rbp`, `rbx` and `r12` to `r15` as they were. -/
@[expose] public def RuntimeCall.Statement : Prop :=
  ∀ call : RuntimeCall,
    call.Entered →
      ∃ steps final,
        windowsRun call.env call.loaded steps call.state = some final ∧
          ∃ event,
            final.world = call.state.world ++ [event] ∧
              event.call.name = .syscall call.number ∧
              (final.exitStatus.isSome ∨
                (final.exitStatus = none ∧
                  call.state.loadAt 8 (((call.state.regs .rsp).getD 0).toNat) =
                    some (some final.rip) ∧
                  final.regs .rsp = (call.state.regs .rsp).map (· + 8) ∧
                  (event.answer.result < 2 ^ 32 →
                    final.regs .rax = some (BitVec.ofNat 64 event.answer.result)) ∧
                  ∀ reg ∈ Reg.rbp :: calleeSaved, final.regs reg = call.state.regs reg))

end X64

end Millipede
