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

/-- The Windows machine for `MachineRun.runMachine`. -/
def machine (env : X64.MachEnv) (loaded : Loader.Loaded) : MachineRun.Machine X64.MachState :=
  { step := X64.windowsStep env loaded, sp := fun state => ((state.regs .rsp).map BitVec.toNat).getD 0,
    world := (·.world), exitStatus := (·.exitStatus) }

/-- Run an executable on the Windows model from the state the loader gives. -/
def runExecutable (file : List UInt8) : Option MachineRun.Run := do
  let loaded ← (Pe.load config file).toOption
  pure (MachineRun.runMachine (machine (X64.machEnv zeroOracle loaded) loaded) 10000
    (X64.startState loaded) config.stackTop 0)

-- The sample program ends through the runtime's `__mp_exit` and `ExitProcess` with status 42.
#guard (image.toOption.bind fun image => runExecutable (Pe.executableBytes image)).map
    (fun run => (run.events.map (·.call), run.exitStatus)) =
  some ([{ name := .syscall 60, args := [42], bytesIn := [] }], some 42)

/-- Whether a program built for x86-64 Windows runs on the Windows model with the events of its
source reactor and ends. A call of the runtime counts as a call of C, so the build gives no stack
or step bound to check. -/
def windowsAgrees (program : TestProgram) : Bool :=
  match program.unitsFor X64.windowsToolchain, runFromStart program with
  | .ok units, some (events, true) =>
    match Link.linkUnits X64.windowsToolchain units program.entry with
    | .ok built => match runExecutable built.executable with
      | some run => run.events == events && run.exitStatus.isSome
      | none => false
    | .error _ => false
  | _, _ => false

#guard windowsAgrees hello
#guard windowsAgrees countdown
#guard windowsAgrees bumper
#guard windowsAgrees multi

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

/-! ## The runtime's claim on an example -/

/-- `__mp_write` at 0x1000, calling the thunks of `GetStdHandle` and `WriteFile` at 0x3000 and
0x3008, with "hi\n" at 0x5000, the return address 0x9000 at 0x7ff8 and every callee-saved
register holding its number. -/
def writeCall : Option X64.RuntimeCall := do
  let asm ← (X64.assemble (X64.transferInstrs "WriteFile")).toOption
  let placement : Backend.Placement :=
    { codeBase := 0x1000, symbolStack := fun _ => 0,
      symbolAddr := fun symbol => if symbol = "GetStdHandle" then some 0x3000
        else if symbol = "WriteFile" then some 0x3008 else none }
  let code ← Backend.patchedBytes placement asm
  let bytes : Nat → UInt8 := fun addr =>
    if 0x1000 ≤ addr ∧ addr < 0x1000 + code.length then code.getD (addr - 0x1000) 0
    else if 0x5000 ≤ addr ∧ addr < 0x5003 then [104, 105, 10].getD (addr - 0x5000) 0
    else if 0x7ff8 ≤ addr ∧ addr < 0x8000 then (Bytes.le 8 0x9000).getD (addr - 0x7ff8) 0
    else 0
  let memory : Memory :=
    { bytes, regions := [{ base := 0x1000, size := code.length, writable := false },
                         { base := 0x5000, size := 3, writable := false },
                         { base := 0x7000, size := 0x1000, writable := true }] }
  pure { number := 1, placement,
         env := { code := [{ base := 0x1000, size := code.length, writable := false }],
                  cEntries := [], syscalls := SyscallSpec.linux, oracle := fun _ _ => ⟨3, []⟩ },
         loaded := { mappings := [], memory, entry := 0x1000, stackPointer := 0x7ff8,
                     imports := [{ symbol := "GetStdHandle", entry := 0x3000 },
                                 { symbol := "WriteFile", entry := 0x3008 }],
                     stdHandles := [0x50, 0x54, 0x58] },
         state := { regs := fun reg => match reg with
                      | .rsp => some 0x7ff8 | .rdi => some 1 | .rsi => some 0x5000 | .rdx => some 3
                      | reg => some (BitVec.ofNat 64 reg.num),
                    rip := 0x1000, flags := X64.Flags.undefined, mem := memory, world := [] } }

-- The call returns to 0x9000 after the event of `write`, with its count in `rax`, `rsp` 8 higher
-- and the callee-saved registers as they were.
#guard (writeCall.bind fun call => (X64.windowsRun call.env call.loaded 25 call.state).map
    fun final => (final.world.map (·.call), final.rip, final.regs .rsp, final.regs .rax,
      (X64.Reg.rbp :: X64.calleeSaved).all fun reg => final.regs reg == call.state.regs reg)) =
  some ([{ name := .syscall 1, args := [1, 3], bytesIn := [104, 105, 10] }], 0x9000, some 0x8000,
    some 3, true)

end Millipede.Tests.Pe
