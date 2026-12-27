module

public import Millipede.Tests.E2EPrograms
meta import Millipede.Tests.E2EPrograms
public import Millipede.Link.Built
meta import Millipede.Link.Built
public import Millipede.Target.A64.Toolchain
meta import Millipede.Target.A64.Toolchain
public import Millipede.Target.RV64.Toolchain
meta import Millipede.Target.RV64.Toolchain
public import Millipede.Target.RV32.Toolchain
meta import Millipede.Target.RV32.Toolchain
public import Millipede.Backend.LinuxSyscall
meta import Millipede.Backend.LinuxSyscall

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

-- the promoted Linux system calls agree with the model across all four Linux targets
private def promotedSyscallChecks : List (Nat × Nat × Core.Sig) :=
  [ (8, 62, ⟨[.u64, .u64, .u64], .u64⟩),                       -- lseek
    (17, 67, ⟨[.u64, .slice true .u8, .u64], .u64⟩),           -- pread64
    (18, 68, ⟨[.u64, .slice false .u8, .u64], .u64⟩),          -- pwrite64
    (50, 201, ⟨[.u64, .u64], .u64⟩),                           -- listen
    (112, 157, ⟨[], .u64⟩),                                    -- setsid
    (217, 61, ⟨[.u64, .slice true .u8], .u64⟩),                -- getdents64
    (292, 24, ⟨[.u64, .u64, .u64], .u64⟩),                     -- dup3
    (318, 278, ⟨[.slice true .u8, .u64], .u64⟩) ]              -- getrandom

#guard promotedSyscallChecks.all fun (x64Num, genNum, sig) =>
  Backend.genericNumber x64Num == some genNum &&
    Backend.genericCanonical genNum == some x64Num &&
    X64.linuxToolchain.syscallAgrees x64Num sig &&
    A64.linuxToolchain.syscallAgrees x64Num sig &&
    RV64.linuxToolchain.syscallAgrees x64Num sig

private def promotedRv32Sig (sig : Core.Sig) : Core.Sig :=
  { params := sig.params.map fun t => if t == .u64 then .usize else t,
    result := if sig.result == .u64 then .usize else sig.result }

#guard promotedSyscallChecks.all fun (x64Num, _, sig) =>
  RV32.linuxToolchain.syscallAgrees x64Num (promotedRv32Sig sig)

-- negative checks: wrong slice mutability or arity is refused
#guard !X64.linuxToolchain.syscallAgrees 17 ⟨[.u64, .slice false .u8, .u64], .u64⟩
#guard !X64.linuxToolchain.syscallAgrees 18 ⟨[.u64, .slice true .u8, .u64], .u64⟩
#guard !X64.linuxToolchain.syscallAgrees 318 ⟨[.slice false .u8, .u64], .u64⟩
#guard (Driver.compileUnit X64.linuxToolchain []
  { name := "BadSetsid",
    fns := [{ name := "f", sig := ⟨[.u64], .u64⟩,
              body := .call (.syscall 112) ⟨[.u64], .u64⟩ [.var 0] }],
    imports := [] }).toOption.isNone

private def promotedSyscallModule (wordTy : Core.Ty) : Core.Module :=
  { name := "PromotedSyscalls",
    fns := [
      { name := "do_lseek", sig := ⟨[wordTy, wordTy, wordTy], wordTy⟩,
        body := .call (.syscall 8) ⟨[wordTy, wordTy, wordTy], wordTy⟩ [.var 2, .var 1, .var 0] },
      { name := "do_pread", sig := ⟨[wordTy, .slice true .u8, wordTy], wordTy⟩,
        body := .call (.syscall 17) ⟨[wordTy, .slice true .u8, wordTy], wordTy⟩ [.var 2, .var 1, .var 0] },
      { name := "do_pwrite", sig := ⟨[wordTy, .slice false .u8, wordTy], wordTy⟩,
        body := .call (.syscall 18) ⟨[wordTy, .slice false .u8, wordTy], wordTy⟩ [.var 2, .var 1, .var 0] },
      { name := "do_listen", sig := ⟨[wordTy, wordTy], wordTy⟩,
        body := .call (.syscall 50) ⟨[wordTy, wordTy], wordTy⟩ [.var 1, .var 0] },
      { name := "do_setsid", sig := ⟨[], wordTy⟩,
        body := .call (.syscall 112) ⟨[], wordTy⟩ [] },
      { name := "do_getdents64", sig := ⟨[wordTy, .slice true .u8], wordTy⟩,
        body := .call (.syscall 217) ⟨[wordTy, .slice true .u8], wordTy⟩ [.var 1, .var 0] },
      { name := "do_dup3", sig := ⟨[wordTy, wordTy, wordTy], wordTy⟩,
        body := .call (.syscall 292) ⟨[wordTy, wordTy, wordTy], wordTy⟩ [.var 2, .var 1, .var 0] },
      { name := "do_getrandom", sig := ⟨[.slice true .u8, wordTy], wordTy⟩,
        body := .call (.syscall 318) ⟨[.slice true .u8, wordTy], wordTy⟩ [.var 1, .var 0] }
    ],
    imports := [] }

#guard (Driver.compileUnit X64.linuxToolchain [] (promotedSyscallModule .u64)).toOption.isSome
#guard (Driver.compileUnit A64.linuxToolchain [] (promotedSyscallModule .u64)).toOption.isSome
#guard (Driver.compileUnit RV64.linuxToolchain [] (promotedSyscallModule .u64)).toOption.isSome
#guard (Driver.compileUnit RV32.linuxToolchain [] (promotedSyscallModule .usize)).toOption.isSome

private def cBoundsModule (modName fnName cSym : String) : Core.Module :=
  { name := modName, imports := [],
    fns := [{ name := fnName, sig := ⟨[.ref true .u64], .unit⟩,
              body := .call (.externC cSym) ⟨[.u64], .unit⟩ [.lit .u64 1] }] }

private def cBoundsUnit (modName fnName cSym : String) (cost stack : Option Nat) :
    Except String CompiledUnit :=
  let decls := [Driver.cDecl cSym ⟨[.u64], .unit⟩ cost stack]
  Driver.compileUnit X64.linuxToolchain decls (cBoundsModule modName fnName cSym)

private def cBoundsEntry : Link.ProgramEntry :=
  { name := "cbounds", root := .u64, init := "cb_init", step := "cb_step" }

private def cBoundsRefusal (costB stackB : Option Nat) : String :=
  match cBoundsUnit "cbA" "cb_init" "c_ext" (some 64) (some 32),
        cBoundsUnit "cbB" "cb_step" "c_ext" costB stackB with
  | .ok uA, .ok uB =>
    match Link.linkUnits X64.linuxToolchain [uA, uB] cBoundsEntry [("c_ext", 0x401000)] with
    | .error msg => msg
    | .ok _ => ""
  | .error msg, _ | _, .error msg => s!"compile: {msg}"

-- sibling units with conflicting C symbol bounds (different cost, different stack, or unbounded)
-- are refused by `linkUnits`, while matching bounds are accepted
#guard cBoundsRefusal (some 128) (some 32) =
  "link: the C function c_ext is declared with conflicting bounds across units"
#guard cBoundsRefusal (some 64) (some 64) =
  "link: the C function c_ext is declared with conflicting bounds across units"
#guard cBoundsRefusal none none =
  "link: the C function c_ext is declared with conflicting bounds across units"
#guard cBoundsRefusal (some 64) (some 32) = ""

end Millipede.Tests.LinkChecks


/-! ### BuiltCheck -/

/-!
# The typing claim on compiled examples

The guards below evaluate the part of the theorem `TypeSound.fn_fits` that a run decides, on the
source reactors of `countdown`, `bumper` and `multi`: `reactorTyped` checks that each call
of `init` and `step` in the reactor's run gives back a root whose encoding has the root's size.

Seeding a bug in the size the check expects, eight bytes more than the root's, makes
`reactorTyped` fail, as the last guard shows.
-/

namespace Millipede.Tests.BuiltCheck

open Millipede.Core Millipede.Tests.E2E

/-- Run `init` and then `step` of a program's source reactor for at most `fuel` calls, checking
that each call gives back a unit result and a root whose encoding has the root's size and
`slack` more bytes, as a call of the reactor's signature can write it when `slack` is zero. -/
def reactorTypedFrom (program : TestProgram) (slack : Nat) : Nat → String → Val → World → Bool
  | 0, _, _, _ => true
  | fuel + 1, sym, root, world =>
    match program.meaning zeroOracle sym [root] world with
    | some { result := .unit, finals := [root'], world := world' } =>
      let size : Nat := program.entry.root.size .w64 + slack
      ((program.entry.root.encode .w64 root').map (·.length)) == some size &&
        ((Link.Reactor.cutAtExit linuxExits (world'.drop world.length)).2 ||
          reactorTypedFrom program slack fuel program.entry.step root' world')
    | _ => false

/-- Whether each call of the source reactor's run of a program gives back a root whose encoding
has the root's size and `slack` more bytes. -/
def reactorTyped (slack : Nat) (program : TestProgram) : Bool :=
  match program.entry.rootStart .w64 with
  | some root => reactorTypedFrom program slack 10 program.entry.init root []
  | none => false

#guard reactorTyped 0 countdown
#guard reactorTyped 0 bumper
#guard reactorTyped 0 multi

-- a root of a size other than its type's is caught
#guard !reactorTyped 8 multi

end Millipede.Tests.BuiltCheck
