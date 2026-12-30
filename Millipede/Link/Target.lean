module

public import Millipede.Compile.CCall
public import Millipede.Backend.Toolchain
public import Millipede.Link.Program
public import Millipede.Backend.SelTarget
public import Millipede.Backend.Emit
public import Millipede.Backend.Pipeline

/-!
# What the composition of the link needs of a target

A `LinkTarget` is a `SelTarget`, the machine and the selector that `Backend.select_correct` is
proved for, with what the link adds: how the object is laid out, the reactor's instructions, and
how the loader starts the machine. The toolchain and the machine model of the target's headline
theorem are derived from it, so the register type of the toolchain is the selector's and the
composition of `Millipede.Link` is stated once, over a `LinkTarget`, for every target of Linux.

`LinkTarget.Facts` lists what the composition needs of a target beyond the data. Each is a fact
about the target's machine, assembler or loader, and none is about the passes before selection.
-/

namespace Millipede.Link

open Millipede.Lin (Loc)
open Millipede.Backend

/-- The events of a step, cut where the process ends: none, or one event that ends the process
exactly when the step leaves the process ended. -/
@[expose]
public def StepEvents (events : List Event) (ended : Bool) : Prop :=
  Reactor.cutAtExit linuxExits events = (events, ended)

/-- Whether `[addr, addr + count)` lies inside the loaded executable regions. -/
@[expose]
public def defaultExecAt (loaded : Loader.Loaded) (addr count : Nat) : Bool :=
  (List.range count).all fun i => loaded.executableRegions.any (·.contains (addr + i))

/-- What the composition needs of a target: the selector's machine and the link's data.
This is data, one value per target. -/
public structure LinkTarget extends SelTarget where
  [inhabited : Inhabited Reg]
  /-- the target's name, such as `x86_64-linux` -/
  name : String
  /-- how code is laid out in an object, which also names the machine of the object format -/
  textLayout : TextLayout
  /-- the instructions of the reactor, `_start`: it keeps the root in its frame, sets it to zero,
  calls `init` on it and then calls `step` on it forever -/
  reactorInstrs : ReactorStub → List Instr
  /-- whether the reactor's frame can hold the root -/
  rootFits : ReactorStub → Bool
  /-- the bytes of stack the reactor's own frame occupies, for a root of the given size -/
  stubStack : Nat → Nat
  /-- the instructions the reactor runs up to calling `init`, and around each call of `step` -/
  stubSteps : Nat → Nat × Nat
  /-- the number of instructions selection gives for an allocated function -/
  codeLength : Lin.Fn (Loc Reg) → Except String Nat
  /-- the reactor's entry code and the theorems that run it, as the ledger names them -/
  entryCode : String
  /-- what the machine runs a loaded program against -/
  loadEnv : Oracle → Loader.Loaded → Env
  /-- the environment with the entries of C functions placed in it, each marking the address of a C
  function the link places; a target that makes no call of C leaves the environment as it is -/
  withC : Env → List CEntry → Env := fun env _ => env
  /-- the state the loader starts the machine in -/
  start : Loader.Loaded → State
  /-- whether the machine's environment marks `addr` as the entry of the C function `sym` of
  signature `sig`, as the trusted table of C entries makes it, from the signature alone -/
  cMade : Env → Nat → String → Core.Sig → Prop
  /-- the object format, linker, and loader used to emit and load executables -/
  objectFormat : ObjectFormat := .elf textLayout.machine
  /-- the operating system, which names the entry symbol and any system-call service stubs -/
  os : Os := Os.linux
  /-- whether `[addr, addr + count)` is executable in `loaded` as the target machine fetches it -/
  execAt : Loader.Loaded → Nat → Nat → Bool := defaultExecAt
  /-- the machine-level call environment extending `calls` with the target's OS service symbols;
  on Linux, where system calls trap directly, this leaves `calls` unchanged -/
  serviceCalls : Oracle → CallEnv wordBits → CallEnv wordBits := fun _ calls => calls

namespace LinkTarget

attribute [instance] LinkTarget.inhabited

variable (L : LinkTarget)

/-- The Core word width corresponding to `L.wordBits`. -/
@[simp, expose]
public def width (L : LinkTarget) : Core.Width :=
  if L.wordBits = 32 then .w32 else .w64

/-- The bit width of `L.width` equals `L.wordBits` for 32-bit and 64-bit targets. -/
public theorem width_bits (h : L.wordBits = 32 ∨ L.wordBits = 64) : L.width.bits = L.wordBits := by
  rcases h with h | h <;> simp [width, h] <;> rfl

/-- The upper bound on stack addresses permitted by the loader for `L`'s machine word width. -/
@[simp, expose]
public def stackMaxTop (L : LinkTarget) : Nat :=
  match L.textLayout.machine.width with
  | .w32 => 2 ^ 32 - 1
  | .w64 => 2 ^ 47

/-- The toolchain of a target: the backend's passes against the selector's convention, any OS
service-call lowering before register allocation, the selector and the assembler, the target's
object format and operating system, and the reactor's object, which holds the assembled reactor at
the entry symbol and imports `init` and `step`. -/
public abbrev toolchain : Toolchain where
  name := L.name
  width := L.width
  syscalls := SyscallSpec.linux
  syscallAgrees := SyscallSpec.linuxAgrees L.width
  Reg := L.Reg
  allocate :=
    match L.os.serviceCalls with
    | none => run L.kit.conv L.wordBits
    | some _ => fun mod => do
      run L.kit.conv L.wordBits (← callServices L.os mod)
  optReport := optReport L.kit.conv L.wordBits
  emit :=
    emitModule L.textLayout fun fn => do
      L.assemble (← L.kit.select fn)
  frameBytes fn := (L.frameOf fn).stackBytes
  objectFormat := L.objectFormat
  os := L.os
  entryStub stub := do
    if !L.rootFits stub then
      throw "the root is too large for the reactor's frame"
    let asm ← L.assemble (L.reactorInstrs stub)
    placeObject L.textLayout [(L.os.entrySymbol, asm)] [stub.init, stub.step]
  stubStack := L.stubStack
  stubSteps := L.stubSteps
  costModel := costModel
  codeLength := L.codeLength
  maxInstrLen := L.kit.maxInstrLen
  exits := linuxExits
  entryCode := L.entryCode

/-- The machine of a Linux target running against `env` as a semantics: a step is one machine
step, its events are the ones it appends to the world, and the machine has halted when the process
has exited. -/
public abbrev semanticsOn (env : L.Env) : Sim.Semantics :=
  stepSemantics (L.step env) L.world (fun state => (L.exitStatus state).isSome)

/-- The machine a loaded program runs on, as a semantics. -/
public abbrev semantics (oracle : Oracle) (loaded : Loader.Loaded) : Sim.Semantics :=
  L.semanticsOn (L.loadEnv oracle loaded)

/-- The machine a loaded program runs on, as a semantics, with the entries of the C functions the
program links placed in its environment: a call of the address of one is one step that makes one
extern call. Without entries it is `semantics`. -/
public abbrev semanticsC (oracle : Oracle) (loaded : Loader.Loaded) (entries : List CEntry) :
    Sim.Semantics :=
  L.semanticsOn (L.withC (L.loadEnv oracle loaded) entries)

/-- On the machine `env`, a step from a running state adds at most one event, the event of an
extern call, which ends the process exactly when the step leaves it ended. -/
@[expose]
public def StepsAddEvent (env : L.Env) : Prop :=
  ∀ state next,
    L.step env state = some next →
      L.exitStatus state = none ∧
        ∃ events,
          L.world next = L.world state ++ events ∧ StepEvents events (L.exitStatus next).isSome

/-- The machine model of a Linux target. -/
@[expose]
public def machineModel : MachineModel where
  semantics := L.semantics
  start _ loaded := L.start loaded
  stackPointer _ _ state := ((L.regs state L.sp).map BitVec.toNat).getD 0

/-- The target of a Linux target's headline theorem. -/
@[expose]
public def target : Target :=
  { toolchain := L.toolchain, machine := L.machineModel }

/-- What the composition needs a Linux target to prove, beyond its data. This is proof-only
evidence about the target's machine, assembler and loader, and none of it is about the passes
before selection. -/
public structure Facts : Prop where
  /-- the word size is 32 or 64 bits -/
  wordBits_eq : L.wordBits = 32 ∨ L.wordBits = 64
  /-- selection is correct and takes few machine steps, as `Backend.select_correct_within` proves it
  from the target's laws -/
  selectWithin : L.SelectCorrectWithin
  /-- the number of instructions `codeLength` counts is at least the length of the selected code -/
  codeLength_ge :
    ∀ fn count instrs,
      L.codeLength fn = .ok count → L.kit.select fn = .ok instrs → instrs.length ≤ count
  /-- a call leaves at most the 16 bytes of a frame record on the stack -/
  retBytes_le : L.retBytes ≤ 16
  /-- an ended process takes no step -/
  ended : ∀ env state, (L.exitStatus state).isSome → L.step env state = none
  /-- on the machine a program is loaded into, a step from a running state adds at most one event,
  the event of a system call, which ends the process exactly when Linux's `exit` or `exit_group`
  does -/
  stepEvents :
    ∀ oracle loaded state next,
      L.step (L.loadEnv oracle loaded) state = some next →
        L.exitStatus state = none ∧
          ∃ events,
            L.world next = L.world state ++ events ∧ StepEvents events (L.exitStatus next).isSome
  /-- a run of the machine keeps the code placed in memory, because a step writes only what may be
  written and keeps the accessible regions -/
  codeKept :
    ∀ env steps state next code,
      L.stepN env steps state = some next →
        L.CodeIn env (L.mem state) code → L.CodeIn env (L.mem next) code
  /-- a loaded program's machine runs against its oracle -/
  loadEnv_oracle : ∀ oracle loaded, L.oracle (L.loadEnv oracle loaded) = oracle
  /-- a loaded program's machine uses Linux system calls -/
  loadEnv_syscalls : ∀ oracle loaded, L.syscalls (L.loadEnv oracle loaded) = SyscallSpec.linux
  /-- a loaded program's machine fetches instructions from the executable regions of the loaded
  state as `L.execAt` describes them -/
  loadEnv_executable :
    ∀ oracle loaded addr count,
      L.executable (L.loadEnv oracle loaded) addr count = L.execAt loaded addr count
  /-- a loaded program's machine has no entry of a C function before `withC` adds any -/
  loadEnv_noC : ∀ oracle loaded addr, L.cCall (L.loadEnv oracle loaded) addr = none
  /-- placing no entry of a C function in a loaded program's machine leaves it as it is -/
  withC_nil : ∀ oracle loaded, L.withC (L.loadEnv oracle loaded) [] = L.loadEnv oracle loaded
  /-- the call of a C entry only appends events to the world -/
  cCall_appends :
    ∀ env addr meaning,
      L.cCall env addr = some meaning →
        ∀ world args mem outcome, meaning world args mem = some outcome → world <+: outcome.world
  /-- the call of a C entry keeps the accessible memory regions unchanged -/
  cCall_keepsRegions :
    ∀ env addr meaning,
      L.cCall env addr = some meaning →
        ∀ world args mem outcome,
          meaning world args mem = some outcome → outcome.mem.regions = mem.regions
  /-- a C entry made for a signature returns through a hidden pointer exactly when the signature's
  result does -/
  cHidden_made :
    ∀ env addr sym sig,
      L.cMade env addr sym sig → L.cHiddenAt env addr = Lower.Convention.hiddenOf L.width sig
  /-- the first instruction of an assembled function is at its first byte -/
  offset_zero : ∀ instrs asm, L.assemble instrs = .ok asm → asm.offsets.getD 0 0 = 0
  /-- the relocations of assembled code patch fields inside the code, and none is absolute, so
  the field of each is the same wherever the loader puts the image -/
  relocs :
    ∀ instrs asm,
      L.assemble instrs = .ok asm →
        ∀ reloc ∈ asm.relocs,
          reloc.kind.isAbsolute = false ∧
            reloc.offset + Linker.fieldWidth reloc.kind ≤ asm.bytes.length
  /-- the target's patch of assembled code is the linker's -/
  patch_eq :
    ∀ instrs asm placement,
      L.assemble instrs = .ok asm → L.patch placement asm = patchedBytes placement asm
  /-- functions are placed at multiples of a positive alignment -/
  fnAlign_pos : 0 < L.textLayout.fnAlign
  /-- the alignment of functions divides the page size, so a function's address in a loaded image
  is a multiple of it whatever the load bias is -/
  fnAlign_dvd_page : L.textLayout.fnAlign ∣ Elf.pageSize
  /-- the alignment of functions is a multiple of the alignment the target's code needs, so code
  placed at a function's address is aligned -/
  codeAlign_dvd : L.codeAlign ∣ L.textLayout.fnAlign
  /-- the object machine's address width matches `wordBits` -/
  machineWidth : L.textLayout.machine.width.bits = L.wordBits

/-- Selection is correct, as `Backend.select_correct` proves it from the target's laws. -/
public theorem Facts.select {L : LinkTarget} (proved : L.Facts) : L.SelectCorrect :=
  Backend.SelTarget.SelectCorrectWithin.selectCorrect _ proved.selectWithin

/-- The loader's `stackMaxTop` fits in `L.wordBits`. -/
public theorem Facts.stackMaxTop_lt {L : LinkTarget} (proved : L.Facts) :
    (match L.textLayout.machine.width with
      | .w32 => 2 ^ 32 - 1
      | .w64 => 2 ^ 47) <
      2 ^ L.wordBits := by
  have hw := proved.machineWidth
  cases h : L.textLayout.machine.width <;> simp_all [Obj.WordWidth.bits] <;> rw [← hw] <;> decide

/-- The loader's `stackMaxTop` is at most `2^47`. -/
public theorem Facts.stackMaxTop_le_47 {L : LinkTarget} (_proved : L.Facts) :
    (match L.textLayout.machine.width with
      | .w32 => 2 ^ 32 - 1
      | .w64 => 2 ^ 47) ≤
      2 ^ 47 := by
  cases L.textLayout.machine.width <;> decide

/-- The loader's segment upper bound is strictly below `2^L.wordBits`. -/
public theorem Facts.mappingBound_lt {L : LinkTarget} (proved : L.Facts) :
    (match L.textLayout.machine.width with
      | .w32 => 2 ^ 32 - 1
      | .w64 => 2 ^ 47) <
      2 ^ L.wordBits := by
  exact proved.stackMaxTop_lt

end LinkTarget

/-- Proof-only evidence that a `LinkTarget` targets Linux ELF with direct system calls and standard
executable-region checks. -/
public structure IsElfLinux (L : LinkTarget) : Prop where
  /-- the object format is ELF for `L.textLayout.machine` -/
  objectFormat_eq : L.objectFormat = .elf L.textLayout.machine
  /-- the operating system is Linux -/
  os_eq : L.os = Os.linux
  /-- executable region checks match `defaultExecAt` -/
  execAt_eq : ∀ loaded addr count, L.execAt loaded addr count = defaultExecAt loaded addr count
  /-- no OS service-call overlay is installed -/
  serviceCalls_eq : ∀ oracle calls, L.serviceCalls oracle calls = calls

end Millipede.Link
