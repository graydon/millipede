module

public import Millipede.Tests.MachOSamples
public import Millipede.Tests.MachineRun
public import Millipede.Target.A64.Macos
meta import Millipede.Tests.MachOSamples
meta import Millipede.Tests.MachineRun
meta import Millipede.Target.A64.Macos

/-!
# Tests of the Mach-O writer, reader and loader and of the arm64 macOS model

Reading back the Mach-O file of each sample object and of each object the AArch64 backend emits
for the end-to-end programs gives it in the writer's form, as
`MachO.readRelocatable_relocatableBytes` proves for every well-formed object. The sample program
links with Millipede's linker and the thunks of libSystem, and loading its executable gives the
state `Loader.Loaded.ofImage` describes, as `MachO.load_executableBytes` proves for every image the
link gives. The sample program and the end-to-end programs, built for `arm64-macos`, run on the
macOS machine model from that state with the events of their source, `hello` writing `hi` and
exiting with status 0 through libSystem's `write` and `_exit`.

Seeding a symbol index off by one in `MachO.relocBytes` fails the round trips, and seeding a stub
size of 16 in `MachO.segmentSections` fails the guards on the loaded imports and the runs.
`scripts/test-macho.sh` checks the files with the LLVM tools and links the objects with `ld64.lld`.
-/

namespace Millipede.Tests.MachO

open Millipede Millipede.Obj Millipede.Tests.MachOSamples Millipede.Tests.E2E

/-- Whether reading the Mach-O file of an object gives the object in the writer's form. -/
def roundTrips (obj : Object) : Bool :=
  match MachO.readRelocatable (MachO.relocatableBytes obj) with
  | .ok read => read == MachO.normalize obj
  | .error _ => false

#guard roundTrips exitAnswer
#guard roundTrips start
#guard roundTrips rich

-- The writer keeps the locals first, then the defined external symbols, then the undefined ones.
#guard (MachO.normalize rich).symbols.map (·.name) =
  ["answer", "helper", "scratch", "rich_entry", "table", "_write"]

-- The relocations are grouped by section and renumbered with the symbols.
#guard (MachO.normalize rich).relocs.map (fun reloc => (reloc.sectionIdx, reloc.offset, reloc.symbol)) =
  [(0, 0, 1), (0, 4, 5), (2, 8, 3), (2, 0, 0)]

-- The `abs64` relocation reads its addend back from the word it patches.
#guard match MachO.readRelocatable (MachO.relocatableBytes rich) with
  | .ok read => read.relocs.map (·.addend) = [0, 0, 3, 0]
  | .error _ => false

/-- Whether every object the AArch64 backend emits for a program round trips. -/
def programRoundTrips (program : TestProgram) : Bool :=
  match program.unitsFor A64.macosToolchain with
  | .ok units => units.all fun unit => roundTrips unit.object
  | .error _ => false

#guard programRoundTrips hello
#guard programRoundTrips countdown
#guard programRoundTrips bumper
#guard programRoundTrips multi

/-- The image of the sample program for macOS. -/
def image : Except String Image :=
  ObjectFormat.macho.link [exitAnswer, start] { entry := "_start" }

/-- A configuration that slides the executable by seven pages and leaves a recognisable
background. -/
def config : Loader.LoadConfig :=
  { loadBias := 7 * MachO.pageSize, stackTop := 0x7fff0000, stackSize := 0x10000,
    background := fun addr => UInt8.ofNat (addr / 8) }

/-- Whether loading the executable of an image gives the state `Loaded.ofImage` gives, compared
on the mappings, the entry, the stack, the imports and the memory of each mapping. -/
def loadsAsImage (image : Image) : Bool :=
  match MachO.load config (MachO.executableBytes image) with
  | .error _ => false
  | .ok loaded =>
    let expected : Loader.Loaded := Loader.Loaded.ofImage config image
    loaded.mappings == expected.mappings && loaded.entry == expected.entry &&
      loaded.stackPointer == expected.stackPointer && loaded.imports == expected.imports &&
      loaded.memory.regions == expected.memory.regions &&
      expected.mappings.all fun mapping => (List.range (min mapping.region.size 256)).all fun i =>
        loaded.memory.bytes (mapping.region.base + i) ==
          expected.memory.bytes (mapping.region.base + i)

#guard image.toOption.map loadsAsImage = some true

-- The loader refuses a stack that is not 16-byte aligned and a slide that is not a multiple of
-- the 16 KiB page size.
#guard image.toOption.map (fun image =>
    (MachO.load { config with stackTop := 0x7fff0008 } (MachO.executableBytes image)).toOption.isNone &&
      (MachO.load { config with loadBias := 0x1000 } (MachO.executableBytes image)).toOption.isNone) =
  some true

-- An import resolves only to an export of an earlier object.
#guard (ObjectFormat.macho.link [start, exitAnswer] { entry := "_start" }).toOption.isNone

-- The image imports libSystem's four functions, with a thunk each at the start of the code and a
-- word each at the start of the data.
#guard image.toOption.map (fun image => image.imports.map fun imp => (imp.symbol, imp.thunk, imp.slot)) =
  some [("_read", 0x100004000, 0x100008000), ("_write", 0x100004018, 0x100008008),
        ("__exit", 0x100004030, 0x100008010), ("_exit", 0x100004048, 0x100008018)]

/-- The macOS machine for `MachineRun.runMachine`. -/
def machine (env : A64.MachEnv) (imports : List Loader.LoadedImport) :
    MachineRun.Machine A64.MachState :=
  { step := A64.macosStep env imports, sp := fun state => ((state.regs .sp).map BitVec.toNat).getD 0,
    world := (·.world), exitStatus := (·.exitStatus) }

/-- Run an executable on the macOS model under `oracle` from the state the loader gives. -/
def runExecutableOn (oracle : Oracle) (loadCfg : Loader.LoadConfig) (file : List UInt8) :
    Option MachineRun.Run := do
  let loaded ← (MachO.load loadCfg file).toOption
  pure (MachineRun.runMachine (machine (A64.machEnv oracle loaded) loaded.imports) 10000
    (A64.startState loaded) loadCfg.stackTop 0)

/-- Run an executable on the macOS model from the state the loader gives. -/
def runExecutable (loadCfg : Loader.LoadConfig) (file : List UInt8) : Option MachineRun.Run :=
  runExecutableOn zeroOracle loadCfg file

-- The sample program ends through libSystem's `exit` with status 42.
#guard (image.toOption.bind fun image => runExecutable config (MachO.executableBytes image)).map
    (fun run => (run.events.map (·.call.name), run.exitStatus)) =
  some ([.syscall 231], some 42)

/-- Whether a program built for arm64 macOS runs on the macOS model under `loadCfg` with the
events of its source reactor, keeps the stack inside the stack region, and ends with
`expectedStatus`. A call of libSystem counts as a call of C, so the build gives no stack or step
bound to check. -/
def macosAgreesAt (loadCfg : Loader.LoadConfig) (program : TestProgram)
    (expectedStatus : Option Nat := none) : Bool :=
  match program.unitsFor A64.macosToolchain, runFromStart program with
  | .ok units, some (events, true) =>
    match Link.linkUnits A64.macosToolchain units program.entry with
    | .ok built => match runExecutable loadCfg built.executable with
      | some run =>
        let statusOk := match expectedStatus with
          | none => true
          | some expected => run.exitStatus == some expected
        run.events == events && run.exitStatus.isSome && statusOk &&
          loadCfg.stackTop - loadCfg.stackSize ≤ run.lowestSp && run.lowestSp ≤ loadCfg.stackTop
      | none => false
    | .error _ => false
  | _, _ => false

/-- Whether a program built for arm64 macOS runs on the macOS model with the events of its source
reactor and ends. -/
def macosAgrees (program : TestProgram) : Bool :=
  macosAgreesAt loadConfig program

#guard macosAgrees hello
#guard macosAgrees countdown
#guard macosAgrees bumper
#guard macosAgrees multi

-- Every end-to-end program keeps its expected status and stack region at zero slide and at a
-- multi-page slide.
#guard programs.all fun (program, expected) =>
  macosAgreesAt loadConfig program (some expected.status) &&
    macosAgreesAt config program (some expected.status)

/-- The calls `hello`, built for arm64 macOS, makes on the macOS model. -/
def helloCalls : Option (List ExternCall) := do
  let units ← (hello.unitsFor A64.macosToolchain).toOption
  let built ← (Link.linkUnits A64.macosToolchain units hello.entry).toOption
  let run ← runExecutable loadConfig built.executable
  pure (run.events.map (·.call))

-- `hello` writes `hi` and a newline to standard output and then exits with status 0.
#guard helloCalls =
  some [{ name := .syscall 1, args := [1, 3], bytesIn := [104, 105, 10] },
        { name := .syscall 60, args := [0], bytesIn := [] }]

/-- A program that reads three bytes through `read`, writes them back with `write`, and exits with
status 0, exercising libSystem's `_read` alongside `_write` and `__exit`. -/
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
  let units ← (readEcho.unitsFor A64.macosToolchain).toOption
  let built ← (Link.linkUnits A64.macosToolchain units readEcho.entry).toOption
  let run ← runExecutableOn readOracle config built.executable
  pure (run.events.map (·.call), run.exitStatus)) =
  some ([{ name := .syscall 0, args := [0, 3], bytesIn := [] },
         { name := .syscall 1, args := [1, 3], bytesIn := [97, 98, 99] },
         { name := .syscall 60, args := [0], bytesIn := [] }], some 0)

end Millipede.Tests.MachO
