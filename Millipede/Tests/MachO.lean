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

/-- Run an executable on the macOS model from the state the loader gives. -/
def runExecutable (loadConfig : Loader.LoadConfig) (file : List UInt8) : Option MachineRun.Run := do
  let loaded ← (MachO.load loadConfig file).toOption
  pure (MachineRun.runMachine (machine (A64.machEnv zeroOracle loaded) loaded.imports) 10000
    (A64.startState loaded) loadConfig.stackTop 0)

-- The sample program ends through libSystem's `exit` with status 42.
#guard (image.toOption.bind fun image => runExecutable config (MachO.executableBytes image)).map
    (fun run => (run.events.map (·.call.name), run.exitStatus)) =
  some ([.syscall 231], some 42)

/-- Whether a program built for arm64 macOS runs on the macOS model with the events of its source
reactor and ends. A call of libSystem counts as a call of C, so the build gives no stack or step
bound to check. -/
def macosAgrees (program : TestProgram) : Bool :=
  match program.unitsFor A64.macosToolchain, runFromStart program with
  | .ok units, some (events, true) =>
    match Link.linkUnits A64.macosToolchain units program.entry with
    | .ok built => match runExecutable loadConfig built.executable with
      | some run => run.events == events && run.exitStatus.isSome
      | none => false
    | .error _ => false
  | _, _ => false

#guard macosAgrees hello
#guard macosAgrees countdown
#guard macosAgrees bumper
#guard macosAgrees multi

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

end Millipede.Tests.MachO
