module

public import Millipede.Tests.E2EPrograms
meta import Millipede.Tests.E2EPrograms

/-!
# The checks of the link and of the compile after the inliner

The linker refuses a symbol that two units declare, a C function that a unit declares, and a C
function that no object defines, and the compile refuses an object that defines a global symbol
its unit does not declare. The compile also checks each function again after the inliner. The
guards below link units of `Millipede/Tests/E2EPrograms.lean` that break each rule, and check
that the programs of that file still link. Dropping one of the checks of `Link.checkSymbols`,
such as the test of `List.Nodup`, makes the guard on its refusal fail.
-/

namespace Millipede.Tests.LinkChecks

open Millipede.Core Millipede.Tests.E2E

/-- The message with which `linkUnits` refuses units, or the empty string when it links them. -/
def linkRefusal (units : Except String (List CompiledUnit)) (entry : Link.ProgramEntry) : String :=
  match units with
  | .error message => s!"compile: {message}"
  | .ok units =>
    match Link.linkUnits X64.linuxToolchain units entry with
    | .error message => message
    | .ok _ => ""

/-- `multi`'s units with `counter`'s twice. -/
def counterTwice : Except String (List CompiledUnit) := do
  let units ← multi.units
  return (← counterUnit) :: units

-- the programs of the end-to-end test link
#guard linkRefusal multi.units multi.entry = ""
#guard linkRefusal countdown.units countdown.entry = ""
-- a symbol two units declare is refused, as `ld` refuses a symbol defined twice
#guard linkRefusal counterTwice multi.entry = "link: counter_bump is defined by more than one unit"

/-- `multi`'s units with no declaration bounding its stack, as a call of C leaves it. -/
def unboundedMulti : Except String (List CompiledUnit) := do
  return (← multi.units).map fun unit =>
    { unit with interface := { unit.interface with
        exports := unit.interface.exports.map ({ · with bounded := false }) } }

-- on Linux, whose stack region the stack bound must fit, `init` and `step` without bounded
-- stacks are refused when no unit calls C
#guard linkRefusal unboundedMulti multi.entry =
  "link: the stack of multi_init or multi_step is not bounded, though no unit calls C"

/-- A module that calls `counter_bump` as a C function. -/
def callsCBump : Core.Module :=
  { name := "cbump", imports := [],
    fns := [{ name := "cbump_step", sig := ⟨[.ref true .u64], .unit⟩,
              body := .call (.externC "counter_bump") ⟨[.u64], .unit⟩ [.lit .u64 1] }] }

/-- A module that calls `puts`, which no object defines, as a C function. -/
def callsPuts : Core.Module :=
  { callsCBump with fns := callsCBump.fns.map fun fn =>
      { fn with body := .call (.externC "puts") ⟨[.u64], .unit⟩ [.lit .u64 1] } }

/-- The units of `counter` and a module compiled after it. -/
def withCounter (module : Core.Module) : Except String (List CompiledUnit) := do
  return [← counterUnit, ← Driver.compileUnit X64.linuxToolchain [] module]

/-- The entry of a program whose `init` and `step` are `counter_bump` and `cbump_step`. -/
def cbumpEntry : Link.ProgramEntry :=
  { name := "cbump", root := .u64, init := "counter_bump", step := "cbump_step" }

-- the compile lists the C functions a module calls
#guard ((Driver.compileUnit X64.linuxToolchain [] callsCBump).map (·.cImports)).toOption =
  some ["counter_bump"]
-- a C function that a unit declares is refused, so the call cannot reach Millipede's code
#guard linkRefusal (withCounter callsCBump) cbumpEntry =
  "link: counter_bump is called as a C function, but a Millipede unit defines it"
-- a C function that no object defines is refused
#guard linkRefusal (withCounter callsPuts) cbumpEntry =
  "link: no object defines the C function puts and no address is given for it"

-- an object that defines a global symbol its unit does not declare is refused
#guard match Driver.checkDefines
    { sections := [{ name := ".text", kind := .text, align := 16, bytes := [0xc3] }],
      symbols := [{ name := "hidden", def? := some (0, 0), global := true }], relocs := [] } [] with
  | .error message => message == "emit: the object defines hidden, which the module does not declare"
  | .ok () => false

/-- A function whose body has the type `u64` but whose result is `bool`. -/
def illTyped : Core.Fn :=
  { name := "ill", sig := ⟨[], .bool⟩, body := .atom (.lit .u64 1) }

-- the checks after the inliner refuse a function the type checker refuses
#guard (Driver.recheckFns X64.linuxToolchain [illTyped]).toOption.isNone

/-- A function that calls `write` with its buffer before the descriptor, which Linux's model of
`write` does not read as Core does. -/
def writeSwapped : Core.Fn :=
  { name := "swapped", sig := ⟨[.slice false .u8], .u64⟩,
    body := .call (.syscall 1) ⟨[.slice false .u8, .u64], .u64⟩ [.var 0, .lit .u64 1] }

-- a system call at a signature the model does not agree with is refused; seeding a check that
-- accepts every signature makes this guard fail
#guard match Driver.recheckFns X64.linuxToolchain [writeSwapped] with
  | .error message => message.startsWith "function swapped: system call 1"
  | .ok () => false
-- the system calls of the end-to-end programs agree with the model
#guard X64.linuxToolchain.syscallAgrees 1 ⟨[.u64, .slice false .u8], .u64⟩
#guard X64.linuxToolchain.syscallAgrees 60 ⟨[.u64], .u64⟩

end Millipede.Tests.LinkChecks
