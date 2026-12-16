module

public import Millipede.Link.CTable
public import Millipede.Tests.E2EPrograms
public import Millipede.Tests.A64
public import Millipede.Tests.RV64
meta import Millipede.Link.CTable
meta import Millipede.Tests.E2EPrograms
meta import Millipede.Tests.A64
meta import Millipede.Tests.RV64

/-!
# A program that calls C, on the machine model

`cfn` is a Millipede module whose `init` calls the C function `c_twice(21)` and keeps the result
in its root, and whose `step` exits with the root. A C function is an external symbol, whose address
the system linker supplies. Here `twiceObject`, `lea rax, [rdi + rdi]; ret`, stands for that step:
`Link.linkUnits` links it with the module's unit as a unit that declares nothing, so that the
module's call reaches an address, and `Build.cAddress` reads that address. `runAt` links the
module alone, with `c_twice` given at an address where the system would place it, as
`Link.linkUnits` takes C functions that no object defines. The machine model never
runs the object's bytes: it is given the entry `CEntry.ofSig` makes there, by `Link.cEntries`, and
a call of the address is one step that makes one extern call. The oracle answers `c_twice` with
twice its argument, so the source reactor emits the call and then an exit with status 42, and the
machine's run must have the same events and exit with status 42.

Seeding a bug in the table, an address one byte off, makes the call run the object's own bytes as
Millipede code, which the model does not treat as C, and the guards on the events and the exit
status fail. That is why `Link.Headline.CStatement` takes the table at the build's addresses.
`a64RunAt` and `rv64RunAt` run the same module, compiled for AArch64 and RISC-V 64, on their
machine models with the entries their `withC` places, with the same results.
`cHeadlineAssumptionsHold` checks the premises of `Link.Compose.x64_cheadline`, the headline for
this program, that a computation decides.
-/

namespace Millipede.Tests.CLink

open Millipede Millipede.Core Millipede.Tests.E2E

/-- The signature of `c_twice`. -/
def twiceSig : Sig := ⟨[.u64], .u64⟩

/-- `init`: `*root := c_twice(21)`. -/
def cfnInit : Core.Fn where
  name := "cfn_init"
  sig := ⟨[.ref true .u64], .unit⟩
  body :=
    .letIn .u64 (.call (.externC "c_twice") twiceSig [.lit .u64 21]) <|
    -- the result is variable 0, the root's reference 1
    .assign (.deref (.var 1)) (.atom (.var 0))

/-- `step`: `exit(*root)`. -/
def cfnStep : Core.Fn where
  name := "cfn_step"
  sig := ⟨[.ref true .u64], .unit⟩
  body :=
    .letIn .u64 (.read (.deref (.var 0))) <|
    .letIn .u64 (.call (.syscall 60) ⟨[.u64], .u64⟩ [.var 0]) (.atom .unit)

/-- The module that calls C. -/
def cfnModule : Core.Module := { name := "cfn", fns := [cfnInit, cfnStep], imports := [] }

/-- The program's entry. -/
def entry : Link.ProgramEntry :=
  { name := "cfn", root := .u64, init := "cfn_init", step := "cfn_step" }

/-- The C object of `c_twice`: `lea rax, [rdi + rdi]; ret`, which gcc gives for `x + x`. -/
def twiceObject : Obj.Object where
  sections := [{ name := ".text", kind := .text, align := 16, bytes := [0x48, 0x8d, 0x04, 0x3f, 0xc3] }]
  symbols := [{ name := "c_twice", def? := some (0, 0), global := true, size := 5 }]
  relocs := []

/-- The C object as a unit: it declares no Millipede function. -/
def twiceUnit : CompiledUnit := { object := twiceObject, interface := ⟨"c_twice", []⟩ }

/-- The units of the program, C first: an import resolves to an export of an earlier object. -/
def units : Except String (List CompiledUnit) := do
  let unit ← Driver.compileUnit X64.linuxToolchain [] cfnModule
  return [twiceUnit, unit]

/-- The oracle: `c_twice` answers twice its argument, everything else zero. -/
def oracle : Oracle := fun _ call =>
  match call.name with
  | .cfn "c_twice" => ⟨2 * call.args.headD 0, []⟩
  | _ => ⟨0, []⟩

/-- The meanings of the module's functions under an oracle. -/
def meaning (oracle : Oracle) : Core.Env := Link.moduleEnv .w64 oracle (fun _ _ _ => none) cfnModule

/-- The source reactor's events, run for at most `fuel` calls. -/
def sourceEvents : Nat → Link.Reactor.State → List Event × Bool
  | 0, _ => ([], false)
  | _, .ended _ => ([], true)
  | fuel + 1, state =>
    match Link.Reactor.transition linuxExits (meaning oracle) entry state with
    | none => ([], false)
    | some transition =>
      let rest := sourceEvents fuel transition.next
      (transition.events ++ rest.1, rest.2)

#guard ((Link.Reactor.start .w64 entry).map (sourceEvents 10)) =
  some ([{ call := { name := .cfn "c_twice", args := [21], bytesIn := [] },
           answer := { result := 42, bytesOut := [] } },
         { call := { name := .syscall 60, args := [42], bytesIn := [] },
           answer := { result := 0, bytesOut := [] } }], true)

/-- Where the system places `c_twice` when no object defines it, in the image's addresses: below
the image, within reach of a call on every target, which on RISC-V is a megabyte. -/
def cAddr : Nat := 0x3f0000

/-- The C entries for the program: the address of `c_twice` as the linker placed the stand-in for
the system linker's C object, shifted by `skew` bytes, with the signature's entry. -/
def table (built : Link.Build) (skew : Nat) : Option (List CEntry) :=
  (Link.cEntries (fun sym => (built.cAddress X64.linuxToolchain loadConfig sym).map (· + skew))
    [("c_twice", twiceSig)]).toOption

/-- The machine's run of the linked program with the entries `skew` bytes off. -/
def run (skew : Nat) : Option MachineRun := do
  let built ← (Link.linkUnits X64.linuxToolchain (← units.toOption) entry).toOption
  let loaded ← (Elf.load .x86_64 loadConfig built.executable).toOption
  let entries ← table built skew
  let env := X64.withC (X64.machEnv oracle loaded) entries
  return runMachine env 10000 (X64.startState loaded) loadConfig.stackTop 0

/-- The events of the source reactor, if it ends. -/
def expected : Option (List Event) :=
  ((Link.Reactor.start .w64 entry).map (sourceEvents 10)).bind fun (events, ended) =>
    if ended then some events else none

#guard (run 0).map (·.exitStatus) = some (some 42)
#guard (run 0).map (·.events) = expected
-- With the entries one byte off, the call runs the object's own `lea rax, [rdi + rdi]`, which
-- the model decodes since it reads indexed operands: the status is the same, but no extern call
-- is made, so the events differ.
#guard (run 1).isSome
#guard (run 1).map (·.events) ≠ expected
#guard (run 1).map (·.exitStatus) = some (some 42)

-- The table has one entry, for `c_twice`, of one argument word.
#guard match (Link.linkUnits X64.linuxToolchain (units.toOption.getD []) entry).toOption with
  | some built => (table built 0).map (·.map (·.symbol)) = some ["c_twice"] ∧
      (table built 0).map (·.map (·.arity)) = some [1]
  | none => False

/-- The calls of C the program makes: `c_twice` at its signature. -/
def calls : List (String × Sig) := [("c_twice", twiceSig)]

/-- Whether the premises of `Link.Compose.x64_cheadline` that a computation decides hold for the
program, its C function an object or given at `cSymbols`: the C units declare nothing, the units
link and load, the entries are the build's, and the stack of the code fits the stack region. -/
def cHeadlineAssumptionsHold (cUnits : List CompiledUnit) (cSymbols : List (String × Nat)) :
    Bool := Option.isSome do
  let unit ← (Driver.compileUnit X64.linuxToolchain [] cfnModule).toOption
  let built ← (Link.linkUnits X64.linuxToolchain (cUnits ++ [unit]) entry cSymbols).toOption
  let _ ← (Elf.load .x86_64 loadConfig built.executable).toOption
  let _ ← (Link.cEntries (built.cAddress X64.linuxToolchain loadConfig) calls).toOption
  if cUnits.all (·.interface.exports.isEmpty) && built.codeStack ≤ loadConfig.stackSize
  then some () else none

#guard cHeadlineAssumptionsHold [twiceUnit] []
#guard cHeadlineAssumptionsHold [] [("c_twice", cAddr)]

-- A program with C has no stack bound, so the premise on the stack is on the code's own stack,
-- which is positive.
#guard match (Link.linkUnits X64.linuxToolchain (units.toOption.getD []) entry).toOption with
  | some built => built.stackBound = none ∧ 0 < built.codeStack
  | none => False

/-- The machine's run of the program linked with `c_twice` given at `cAddr`, with its entry
`skew` bytes off. -/
def runAt (skew : Nat) : Option MachineRun := do
  let unit ← (Driver.compileUnit X64.linuxToolchain [] cfnModule).toOption
  let built ← (Link.linkUnits X64.linuxToolchain [unit] entry [("c_twice", cAddr)]).toOption
  let loaded ← (Elf.load .x86_64 loadConfig built.executable).toOption
  let entries ← table built skew
  let env := X64.withC (X64.machEnv oracle loaded) entries
  return runMachine env 10000 (X64.startState loaded) loadConfig.stackTop 0

-- Linked with `c_twice` at an address, with no C object, the run is the source's, and an entry a
-- byte off makes the call reach no code.
#guard (runAt 0).map (·.exitStatus) = some (some 42)
#guard (runAt 0).map (·.events) = expected
#guard (runAt 1).map (·.events) ≠ expected

-- The link refuses `c_twice` at the address of `cfn_init`, where a call of C would reach
-- Millipede's code, and a C function that no object defines and no address is given for.
#guard match Driver.compileUnit X64.linuxToolchain [] cfnModule with
  | .ok unit =>
    match Link.linkUnits X64.linuxToolchain [unit] entry [("c_twice", cAddr)] with
    | .ok built =>
      match Link.symbolAddress built.objects { entry := "_start", cSymbols := built.cSymbols }
          "cfn_init" with
      | some initAddr =>
        Link.linkUnits X64.linuxToolchain [unit] entry [("c_twice", initAddr)] |>.toOption |>.isNone
      | none => false
    | .error _ => false
  | .error _ => false
#guard match Driver.compileUnit X64.linuxToolchain [] cfnModule with
  | .ok unit => (Link.linkUnits X64.linuxToolchain [unit] entry).toOption.isNone
  | .error _ => false

/-- The run on the AArch64 model of the program compiled for AArch64 and linked with `c_twice` given
at `cAddr`, with its entry `skew` bytes off. -/
def a64RunAt (skew : Nat) : Option MachineRun.Run := do
  let unit ← (Driver.compileUnit A64.linuxToolchain [] cfnModule).toOption
  let built ← (Link.linkUnits A64.linuxToolchain [unit] entry [("c_twice", cAddr)]).toOption
  let loaded ← (Elf.load .aarch64 loadConfig built.executable).toOption
  let entries ← (Link.cEntries (fun sym => (built.cAddress A64.linuxToolchain loadConfig sym).map
    (· + skew)) calls).toOption
  let env := A64.link.withC (A64.machEnv oracle loaded) entries
  return MachineRun.runMachine (A64Run.machine env) 10000 (A64.startState loaded)
    loadConfig.stackTop 0

/-- The same run on the RISC-V 64 model. -/
def rv64RunAt (skew : Nat) : Option MachineRun.Run := do
  let unit ← (Driver.compileUnit RV64.linuxToolchain [] cfnModule).toOption
  let built ← (Link.linkUnits RV64.linuxToolchain [unit] entry [("c_twice", cAddr)]).toOption
  let loaded ← (Elf.load .riscv64 loadConfig built.executable).toOption
  let entries ← (Link.cEntries (fun sym => (built.cAddress RV64.linuxToolchain loadConfig sym).map
    (· + skew)) calls).toOption
  let env := RV64.link.withC (RV64.machEnv oracle loaded) entries
  return MachineRun.runMachine (RV64Run.machine env) 10000 (RV64.startState loaded)
    loadConfig.stackTop 0

-- On AArch64 and RISC-V 64 the machine with the build's entries, `A64.link.withC` and
-- `RV64.link.withC` as `Link.Compose.a64_cheadline` and `rv64_cheadline` take it, runs the source's
-- events, and an entry a byte off does not.
#guard (a64RunAt 0).map (·.exitStatus) = some (some 42)
#guard (a64RunAt 0).map (·.events) = expected
#guard (a64RunAt 1).map (·.events) ≠ expected
#guard (rv64RunAt 0).map (·.exitStatus) = some (some 42)
#guard (rv64RunAt 0).map (·.events) = expected
#guard (rv64RunAt 1).map (·.events) ≠ expected

-- Two calls of `c_twice` at two signatures have one address, and the table refuses them.
#guard match (Link.linkUnits X64.linuxToolchain (units.toOption.getD []) entry).toOption with
  | some built => (Link.cEntries (built.cAddress X64.linuxToolchain loadConfig)
      [("c_twice", twiceSig), ("c_twice", ⟨[.u64, .u64], .u64⟩)]).toOption.isNone
  | none => False

end Millipede.Tests.CLink
