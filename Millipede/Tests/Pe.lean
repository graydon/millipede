module

public import Millipede.Tests.PeSamples
public import Millipede.Tests.MachineRun
public import Millipede.Target.X64.Windows
meta import Millipede.Tests.PeSamples
meta import Millipede.Tests.MachineRun
meta import Millipede.Target.X64.Windows

/-!
# Tests of the COFF and PE writers, the PE loader and the x86-64 Windows model

Reading back the COFF file of each sample object, of the runtime's object and of each object the
x86-64 backend emits for the end-to-end programs gives it in the writer's form, as
`Coff.readRelocatable_relocatableBytes` proves for every well-formed object. The sample program
links with Millipede's linker, the thunks of kernel32 and the runtime, and loading its executable
gives the state `Loader.Loaded.ofImage` describes, as `Pe.load_executableBytes` proves for every
image the link gives. The end-to-end programs, built for `x86_64-windows`, run on the Windows
model from that state with the events of their source, `hello` writing `hi` and exiting with
status 0 through the runtime and kernel32. One call of the runtime's `__mp_write` checks the open
claim `X64.RuntimeCall.Statement` on an example.

Seeding the relocation type `REL32` for every `pc32` in `Coff.relocType` fails the round trip of
`rich`, and seeding `codeBase := code.vaddr + 8` in `Pe.header` fails the guards on the loaded
imports and the runs. `scripts/test-pe.sh` checks the files with the LLVM tools, links the objects
with `lld-link` and runs the executables under wine.
-/

namespace Millipede.Tests.Pe

open Millipede Millipede.Obj Millipede.Tests.PeSamples Millipede.Tests.E2E

/-- Whether reading the COFF file of an object gives the object in the writer's form. -/
def roundTrips (obj : Object) : Bool :=
  match Coff.readRelocatable (Coff.relocatableBytes obj) with
  | .ok read => read == Coff.normalize obj
  | .error _ => false

#guard roundTrips answer
#guard roundTrips rich
#guard X64.runtimePrelude.length == 1 && X64.runtimePrelude.all roundTrips

-- Each relocation reads back with its type's addend, `-5` from `REL32_1` and 4 from the field of
-- a `REL32` that holds 8, grouped by section.
#guard match Coff.readRelocatable (Coff.relocatableBytes rich) with
  | .ok read => read.relocs.map (fun reloc => (reloc.sectionIdx, reloc.offset, reloc.addend)) =
      [(0, 1, -4), (0, 6, -4), (0, 13, 4), (0, 19, -5), (2, 8, 3), (2, 0, 0)]
  | .error _ => false

/-- Whether every object the x86-64 backend emits for a program round trips. -/
def programRoundTrips (program : TestProgram) : Bool :=
  match program.unitsFor X64.windowsToolchain with
  | .ok units => units.all fun unit => roundTrips unit.object
  | .error _ => false

#guard programRoundTrips hello
#guard programRoundTrips countdown
#guard programRoundTrips bumper
#guard programRoundTrips multi

/-- The image of the sample program for Windows. -/
def image : Except String Image :=
  (ObjectFormat.pe X64.runtimePrelude).link [answer] { entry := "_start" }

/-- A configuration that loads the executable at its preferred base, with the stack 8 above a
multiple of 16 as Windows calls the entry, and a recognisable background. -/
def config : Loader.LoadConfig :=
  { loadBias := Pe.imageBase, stackTop := 0x7fff0008, stackSize := 0x10000,
    background := fun addr => UInt8.ofNat (addr / 8) }

/-- Whether loading the executable of an image gives the state `Loaded.ofImage` gives, compared
on the mappings, the entry, the stack, the imports, the handles and the memory of each mapping. -/
def loadsAsImage (image : Image) : Bool :=
  match Pe.load config (Pe.executableBytes image) with
  | .error _ => false
  | .ok loaded =>
    let expected : Loader.Loaded := Loader.Loaded.ofImage config image
    loaded.mappings == expected.mappings && loaded.entry == expected.entry &&
      loaded.stackPointer == expected.stackPointer && loaded.imports == expected.imports &&
      loaded.stdHandles == expected.stdHandles && loaded.memory.regions == expected.memory.regions &&
      expected.mappings.all fun mapping => (List.range (min mapping.region.size 256)).all fun i =>
        loaded.memory.bytes (mapping.region.base + i) ==
          expected.memory.bytes (mapping.region.base + i)

#guard image.toOption.map loadsAsImage = some true

-- The image imports kernel32's four functions, with a thunk each at the start of the code and a
-- word each at the start of the data.
#guard image.toOption.map (fun image => image.imports.map fun imp => (imp.symbol, imp.thunk, imp.slot)) =
  some [("GetStdHandle", 0x1000, 0x2000), ("ReadFile", 0x1008, 0x2008),
        ("WriteFile", 0x1010, 0x2010), ("ExitProcess", 0x1018, 0x2018)]

-- The loader refuses a stack aligned as on Linux and a base that is not a multiple of 64 KiB.
#guard image.toOption.map (fun image =>
    (Pe.load { config with stackTop := 0x7fff0000 } (Pe.executableBytes image)).toOption.isNone &&
      (Pe.load { config with loadBias := 0x1000 } (Pe.executableBytes image)).toOption.isNone) =
  some true

-- An import resolves only to an export of an earlier object.
#guard match multi.unitsFor X64.windowsToolchain with
  | .ok [counter, twice, multiUnit] =>
    ((ObjectFormat.pe X64.runtimePrelude).link [twice.object, counter.object, multiUnit.object]
      { entry := "_start" }).toOption.isNone
  | _ => false

/-- The Windows machine for `MachineRun.runMachine`. -/
def machine (env : X64.MachEnv) (loaded : Loader.Loaded) : MachineRun.Machine X64.MachState :=
  { step := X64.windowsStep env loaded, sp := fun state => ((state.regs .rsp).map BitVec.toNat).getD 0,
    world := (·.world), exitStatus := (·.exitStatus) }

/-- Run an executable on the Windows model under `oracle` and `loadCfg` from the state the loader
gives. -/
def runExecutableOn (oracle : Oracle) (loadCfg : Loader.LoadConfig) (file : List UInt8) :
    Option MachineRun.Run := do
  let loaded ← (Pe.load loadCfg file).toOption
  pure (MachineRun.runMachine (machine (X64.machEnv oracle loaded) loaded) 10000
    (X64.startState loaded) loadCfg.stackTop 0)

/-- Run an executable on the Windows model from the state the loader gives. -/
def runExecutable (file : List UInt8) : Option MachineRun.Run :=
  runExecutableOn zeroOracle config file

-- The sample program ends through the runtime's `__mp_exit` and `ExitProcess` with status 42.
#guard (image.toOption.bind fun image => runExecutable (Pe.executableBytes image)).map
    (fun run => (run.events.map (·.call), run.exitStatus)) =
  some ([{ name := .syscall 60, args := [42], bytesIn := [] }], some 42)

/-- Whether a program built for x86-64 Windows runs on the Windows model under `loadCfg` with the
events of its source reactor, keeps the stack inside the stack region, and ends with
`expectedStatus`. A call of the runtime counts as a call of C, so the build gives no stack or step
bound to check. -/
def windowsAgreesAt (loadCfg : Loader.LoadConfig) (program : TestProgram)
    (expectedStatus : Option Nat := none) : Bool :=
  match program.unitsFor X64.windowsToolchain, runFromStart program with
  | .ok units, some (events, true) =>
    match Link.linkUnits X64.windowsToolchain units program.entry with
    | .ok built => match runExecutableOn zeroOracle loadCfg built.executable with
      | some run =>
        let statusOk := match expectedStatus with
          | none => true
          | some expected => run.exitStatus == some expected
        run.events == events && run.exitStatus.isSome && statusOk &&
          loadCfg.stackTop - loadCfg.stackSize ≤ run.lowestSp && run.lowestSp ≤ loadCfg.stackTop
      | none => false
    | .error _ => false
  | _, _ => false

/-- Whether a program built for x86-64 Windows runs on the Windows model with the events of its
source reactor and ends. -/
def windowsAgrees (program : TestProgram) : Bool :=
  windowsAgreesAt config program

#guard windowsAgrees hello
#guard windowsAgrees countdown
#guard windowsAgrees bumper
#guard windowsAgrees multi

-- Every end-to-end program keeps its expected status and stack region at the preferred base and at
-- a shifted 64 KiB-aligned base.
#guard programs.all fun (program, expected) =>
  windowsAgreesAt config program (some expected.status) &&
    windowsAgreesAt { config with loadBias := Pe.imageBase + 0x20000 } program (some expected.status)

/-- The calls `hello`, built for x86-64 Windows, makes on the Windows model. -/
def helloCalls : Option (List ExternCall) := do
  let units ← (hello.unitsFor X64.windowsToolchain).toOption
  let built ← (Link.linkUnits X64.windowsToolchain units hello.entry).toOption
  let run ← runExecutable built.executable
  pure (run.events.map (·.call))

-- `hello` writes `hi` and a newline to standard output and then exits with status 0.
#guard helloCalls =
  some [{ name := .syscall 1, args := [1, 3], bytesIn := [104, 105, 10] },
        { name := .syscall 60, args := [0], bytesIn := [] }]

/-- A program that reads three bytes through `read`, writes them back with `write`, and exits with
status 0, exercising `__mp_read` alongside `__mp_write` and `__mp_exit`. -/
def readEcho : TestProgram :=
  let init : Core.Fn :=
    { name := "read_echo_init", sig := ⟨[.ref true (.arr .u8 3)], .unit⟩,
      body := .atom .unit }
  let step : Core.Fn :=
    { name := "read_echo_step", sig := ⟨[.ref true (.arr .u8 3)], .unit⟩,
      body :=
        .letIn (.slice true .u8)
          (.slice true (.deref (.var 0)) (.lit .usize 0) (.lit .usize 3)) <|
        .letIn .u64
          (.call (.syscall 0) ⟨[.u64, .slice true .u8], .u64⟩ [.lit .u64 0, .var 0]) <|
        .letIn (.slice false .u8)
          (.slice false (.deref (.var 2)) (.lit .usize 0) (.lit .usize 3)) <|
        .letIn .u64
          (.call (.syscall 1) ⟨[.u64, .slice false .u8], .u64⟩ [.lit .u64 1, .var 0]) <|
        .letIn .u64 (.call (.syscall 60) ⟨[.u64], .u64⟩ [.lit .u64 0]) (.atom .unit) }
  .single { name := "readEcho", root := .arr .u8 3, init := "read_echo_init",
            step := "read_echo_step" }
    { name := "readEcho", fns := [init, step], imports := [] }

/-- An oracle that feeds `abc` to `read` and zero to all other calls. -/
def readOracle : Oracle := fun _ call =>
  if call.name = .syscall 0 then ⟨3, [97, 98, 99]⟩ else ⟨0, []⟩

#guard (do
  let units ← (readEcho.unitsFor X64.windowsToolchain).toOption
  let built ← (Link.linkUnits X64.windowsToolchain units readEcho.entry).toOption
  let run ← runExecutableOn readOracle config built.executable
  pure (run.events.map (·.call), run.exitStatus)) =
  some ([{ name := .syscall 0, args := [0, 3], bytesIn := [] },
         { name := .syscall 1, args := [1, 3], bytesIn := [97, 98, 99] },
         { name := .syscall 60, args := [0], bytesIn := [] }], some 0)

/-! ## The runtime's claim on an example -/

/-- A call of the runtime function `transfer` (`ReadFile` or `WriteFile`) at 0x1000, calling the
thunks of `GetStdHandle` and `transfer` at 0x3000 and 0x3008, with buffer at 0x5000, the return
address 0x9000 at 0x7ff8 and every callee-saved register holding its number. -/
def transferCall (number fd : Nat) (transfer : String) (initBuf : List UInt8) (writableBuf : Bool)
    (oracle : Oracle) : Option X64.RuntimeCall := do
  let asm ← (X64.assemble (X64.transferInstrs transfer)).toOption
  let placement : Backend.Placement :=
    { codeBase := 0x1000, symbolStack := fun _ => 0,
      symbolAddr := fun symbol => if symbol = "GetStdHandle" then some 0x3000
        else if symbol = transfer then some 0x3008 else none }
  let code ← Backend.patchedBytes placement asm
  let bytes : Nat → UInt8 := fun addr =>
    if 0x1000 ≤ addr ∧ addr < 0x1000 + code.length then code.getD (addr - 0x1000) 0
    else if 0x5000 ≤ addr ∧ addr < 0x5003 then initBuf.getD (addr - 0x5000) 0
    else if 0x7ff8 ≤ addr ∧ addr < 0x8000 then (Bytes.le 8 0x9000).getD (addr - 0x7ff8) 0
    else 0
  let memory : Memory :=
    { bytes, regions := [{ base := 0x1000, size := code.length, writable := false },
                         { base := 0x5000, size := 3, writable := writableBuf },
                         { base := 0x7000, size := 0x1000, writable := true }] }
  pure { number, placement,
         env := { code := [{ base := 0x1000, size := code.length, writable := false }],
                  cEntries := [], syscalls := SyscallSpec.linux, oracle },
         loaded := { mappings := [], memory, entry := 0x1000, stackPointer := 0x7ff8,
                     imports := [{ symbol := "GetStdHandle", entry := 0x3000 },
                                 { symbol := transfer, entry := 0x3008 }],
                     stdHandles := [0x50, 0x54, 0x58] },
         state := { regs := fun reg => match reg with
                      | .rsp => some 0x7ff8 | .rdi => some (BitVec.ofNat 64 fd)
                      | .rsi => some 0x5000 | .rdx => some 3
                      | reg => some (BitVec.ofNat 64 reg.num),
                    rip := 0x1000, flags := X64.Flags.undefined, mem := memory, world := [] } }

/-- `__mp_write` at 0x1000 with "hi\n" at 0x5000. -/
def writeCall : Option X64.RuntimeCall :=
  transferCall 1 1 "WriteFile" [104, 105, 10] false (fun _ _ => ⟨3, []⟩)

/-- `__mp_read` at 0x1000 reading "abc" into 0x5000. -/
def readCall : Option X64.RuntimeCall :=
  transferCall 0 0 "ReadFile" [0, 0, 0] true (fun _ _ => ⟨3, [97, 98, 99]⟩)

/-- `__mp_exit` at 0x1000 calling the thunk of `ExitProcess` at 0x3000 with status 42. -/
def exitCall : Option X64.RuntimeCall := do
  let asm ← (X64.assemble X64.exitInstrs).toOption
  let placement : Backend.Placement :=
    { codeBase := 0x1000, symbolStack := fun _ => 0,
      symbolAddr := fun symbol => if symbol = "ExitProcess" then some 0x3000 else none }
  let code ← Backend.patchedBytes placement asm
  let bytes : Nat → UInt8 := fun addr =>
    if 0x1000 ≤ addr ∧ addr < 0x1000 + code.length then code.getD (addr - 0x1000) 0
    else if 0x7ff8 ≤ addr ∧ addr < 0x8000 then (Bytes.le 8 0x9000).getD (addr - 0x7ff8) 0
    else 0
  let memory : Memory :=
    { bytes, regions := [{ base := 0x1000, size := code.length, writable := false },
                         { base := 0x7000, size := 0x1000, writable := true }] }
  pure { number := 60, placement,
         env := { code := [{ base := 0x1000, size := code.length, writable := false }],
                  cEntries := [], syscalls := SyscallSpec.linux, oracle := fun _ _ => ⟨0, []⟩ },
         loaded := { mappings := [], memory, entry := 0x1000, stackPointer := 0x7ff8,
                     imports := [{ symbol := "ExitProcess", entry := 0x3000 }],
                     stdHandles := [0x50, 0x54, 0x58] },
         state := { regs := fun reg => match reg with
                      | .rsp => some 0x7ff8 | .rdi => some 42
                      | reg => some (BitVec.ofNat 64 reg.num),
                    rip := 0x1000, flags := X64.Flags.undefined, mem := memory, world := [] } }

-- The call of `__mp_write` returns to 0x9000 after the event of `write`, with its count in `rax`,
-- `rsp` 8 higher and the callee-saved registers as they were.
#guard (writeCall.bind fun call => (X64.windowsRun call.env call.loaded 30 call.state).map
    fun final => (final.world.map (·.call), final.rip, final.regs .rsp, final.regs .rax,
      (X64.Reg.rbp :: X64.calleeSaved).all fun reg => final.regs reg == call.state.regs reg)) =
  some ([{ name := .syscall 1, args := [1, 3], bytesIn := [104, 105, 10] }], 0x9000, some 0x8000,
    some 3, true)

-- The call of `__mp_read` returns to 0x9000 after the event of `read`, writing `abc` into the
-- buffer, with its count in `rax`, `rsp` 8 higher and the callee-saved registers as they were.
#guard (readCall.bind fun call => (X64.windowsRun call.env call.loaded 30 call.state).map
    fun final => (final.world.map (·.call), final.mem.readBytes 0x5000 3, final.rip,
      final.regs .rsp, final.regs .rax,
      (X64.Reg.rbp :: X64.calleeSaved).all fun reg => final.regs reg == call.state.regs reg)) ==
  some ([{ name := .syscall 0, args := [0, 3], bytesIn := [] }], [97, 98, 99], 0x9000,
    some 0x8000, some 3, true)

-- The call of `__mp_exit` ends the process through `ExitProcess` with status 42.
#guard (exitCall.bind fun call => (X64.windowsRun call.env call.loaded 6 call.state).map
    fun final => (final.world.map (·.call), final.exitStatus)) =
  some ([{ name := .syscall 60, args := [42], bytesIn := [] }], some 42)

end Millipede.Tests.Pe
