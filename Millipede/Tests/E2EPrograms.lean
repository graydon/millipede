module

public import Millipede.Link.Program
public import Millipede.Target.X64.Toolchain
meta import Millipede.Link.Program
meta import Millipede.Target.X64.Toolchain

/-!
# Programs of the end-to-end test

The programs that `scripts/test-e2e.sh` builds, runs on the host and checks, written as Core
modules by hand. Each module is compiled on its own by `Driver.compileUnit` against the
declarations of the modules before it, and the units are linked by `Link.linkUnits`. Each
program's source reactor is run here under `Reactor.transition` with an oracle, over meanings
extended one module at a time, and the guards check the events it emits and that it ends, so the
test on the host compares the machine with a source behaviour that is known.

`countdown` keeps a word in its root. `init` sets it to 40, and each `step` adds one and, once
the word reaches 42, calls `exit` with it, so the program ends with status 42 after two steps.
`hello` keeps three bytes in its root, which `init` sets to `hi` and a newline, and its first
`step` writes them to standard output and exits with status 0. `bumper` calls a function of its
own module, and `multi` is linked from three modules.

The guards on `machineAgrees` link each program, load it with the loader model and run it on the
machine model, and check that the run ends with the source's events and keeps the stack pointer
within the link's bound. The guards on `stagesAccept` check that the premises of
`Link.flat_realises` about the stages hold for every function of every module, so the theorem is
not vacuous on them. Seeding a bug in `Reactor.cutAtExit`, such as dropping the exiting event,
makes the guard on its events fail.
-/

@[expose] public section

namespace Millipede.Tests.E2E

open Millipede.Core

/-- A program of the test: its entry, how its units are compiled for a toolchain, each module on its
own by `Driver.compileUnit` against the declarations of the units before it, and the source
meanings of its functions, extended one module at a time in link order. This is data. -/
structure TestProgram where
  /-- the entry -/
  entry : Link.ProgramEntry
  /-- the units in link order for a toolchain, or the message of the compile that refused -/
  compile : Toolchain → Except String (List CompiledUnit)
  /-- the source meanings under each oracle -/
  meaning : Oracle → Core.Env

/-- The units of a program for a toolchain. -/
def TestProgram.unitsFor (program : TestProgram) (toolchain : Toolchain) :
    Except String (List CompiledUnit) :=
  program.compile toolchain

/-- The units of a program for x86-64 Linux. -/
def TestProgram.units (program : TestProgram) : Except String (List CompiledUnit) :=
  program.compile X64.linuxToolchain

/-- A program of one module that imports nothing. -/
def TestProgram.single (entry : Link.ProgramEntry) (module : Core.Module) : TestProgram where
  entry := entry
  compile toolchain := (Driver.compileUnit toolchain [] module).map ([·])
  meaning oracle := Link.moduleEnv .w64 oracle (fun _ _ _ => none) module

/-- `init` of `countdown`: `*root := 40`. -/
def countdownInit : Core.Fn where
  name := "countdown_init"
  sig := ⟨[.ref true .u64], .unit⟩
  body := .assign (.deref (.var 0)) (.atom (.lit .u64 40))

/-- `step` of `countdown`: `let v := *root + 1; *root := v; if v < 42 then () else exit(v)`. -/
def countdownStep : Core.Fn where
  name := "countdown_step"
  sig := ⟨[.ref true .u64], .unit⟩
  body :=
    -- the root's reference is variable 0
    .letIn .u64 (.read (.deref (.var 0))) <|
    -- the old value is 0, the reference 1
    .letIn .u64 (.bin .add .u64 (.var 0) (.lit .u64 1)) <|
    -- the new value is 0, the old 1, the reference 2
    .seq (.assign (.deref (.var 2)) (.atom (.var 0))) <|
    .letIn .bool (.bin .lt .u64 (.var 0) (.lit .u64 42)) <|
    -- the test is 0, the new value 1
    .ite (.var 0) (.atom .unit)
      (.letIn .u64 (.call (.syscall 60) ⟨[.u64], .u64⟩ [.var 1]) (.atom .unit))

/-- The one module of `countdown`. -/
def countdownModule : Core.Module :=
  { name := "countdown", fns := [countdownInit, countdownStep], imports := [] }

/-- The program `countdown`, which exits with status 42 after two steps. -/
def countdown : TestProgram :=
  .single { name := "countdown", root := .u64, init := "countdown_init", step := "countdown_step" }
    countdownModule

/-- The place `(*root)[index]` of a byte array behind the reference in variable 0. -/
def rootByte (index : Nat) : Place := .index (.deref (.var 0)) (.lit .usize index)

/-- `init` of `hello`: write the bytes of `hi` and a newline into the root. -/
def helloInit : Core.Fn where
  name := "hello_init"
  sig := ⟨[.ref true (.arr .u8 3)], .unit⟩
  body :=
    .seq (.assign (rootByte 0) (.atom (.lit .u8 104))) <|
    .seq (.assign (rootByte 1) (.atom (.lit .u8 105)))
      (.assign (rootByte 2) (.atom (.lit .u8 10)))

/-- `step` of `hello`: `write(1, &(*root)[0...<3])`, then `exit(0)`. -/
def helloStep : Core.Fn where
  name := "hello_step"
  sig := ⟨[.ref true (.arr .u8 3)], .unit⟩
  body :=
    .letIn (.slice false .u8) (.slice false (.deref (.var 0)) (.lit .usize 0) (.lit .usize 3)) <|
    -- the slice is variable 0
    .letIn .u64 (.call (.syscall 1) ⟨[.u64, .slice false .u8], .u64⟩ [.lit .u64 1, .var 0]) <|
    .letIn .u64 (.call (.syscall 60) ⟨[.u64], .u64⟩ [.lit .u64 0]) (.atom .unit)

/-- The one module of `hello`. -/
def helloModule : Core.Module := { name := "hello", fns := [helloInit, helloStep], imports := [] }

/-- The program `hello`, which writes `hi` and a newline and exits with status 0. -/
def hello : TestProgram :=
  .single { name := "hello", root := .arr .u8 3, init := "hello_init", step := "hello_step" }
    helloModule

/-- `bump`: `*p := *p + 1`. -/
def bump : Core.Fn where
  name := "bumper_bump"
  sig := ⟨[.ref true .u64], .unit⟩
  body :=
    .letIn .u64 (.read (.deref (.var 0))) <|
    -- the old value is 0, the reference 1
    .assign (.deref (.var 1)) (.bin .add .u64 (.var 0) (.lit .u64 1))

/-- `init` of `bumper`: `*root := 40`. -/
def bumperInit : Core.Fn where
  name := "bumper_init"
  sig := ⟨[.ref true .u64], .unit⟩
  body := .assign (.deref (.var 0)) (.atom (.lit .u64 40))

/-- `step` of `bumper`: `bump(root); if *root < 42 then () else exit(*root)`. -/
def bumperStep : Core.Fn where
  name := "bumper_step"
  sig := ⟨[.ref true .u64], .unit⟩
  body :=
    .seq (.letIn .unit (.call (.fn "bumper_bump") ⟨[.ref true .u64], .unit⟩ [.var 0]) (.atom .unit)) <|
    .letIn .u64 (.read (.deref (.var 0))) <|
    -- the value is 0, the reference 1
    .letIn .bool (.bin .lt .u64 (.var 0) (.lit .u64 42)) <|
    -- the test is 0, the value 1
    .ite (.var 0) (.atom .unit)
      (.letIn .u64 (.call (.syscall 60) ⟨[.u64], .u64⟩ [.var 1]) (.atom .unit))

/-- The one module of `bumper`. -/
def bumperModule : Core.Module :=
  { name := "bumper", fns := [bump, bumperInit, bumperStep], imports := [] }

/-- The program `bumper`, whose `step` calls another function of its module, and which exits
with status 42 after two steps. -/
def bumper : TestProgram :=
  .single { name := "bumper", root := .u64, init := "bumper_init", step := "bumper_step" }
    bumperModule

/-! ## A program of three modules

`multi` is linked from three modules, each compiled on its own against the declarations of the
modules before it. `counter` defines `counter_bump` and the `inline` function `counter_done`.
`twice` calls both through `counter`'s declarations: `twice_step` bumps the root twice and
tells whether it has reached 42, with `counter_done` substituted from the body its declaration
publishes. `multi` defines `init`, which sets the root to 37 and bumps it, and `step`, which
calls `twice_step` and exits with the root's value once it is done, so the program exits with
status 42 after two steps. -/

/-- The signature of `counter_bump`. -/
def bumpSig : Sig := ⟨[.ref true .u64], .unit⟩

/-- The signature of `counter_done`. -/
def doneSig : Sig := ⟨[.u64], .bool⟩

/-- `counter_bump`: `*p := *p + 1`. -/
def counterBump : Core.Fn where
  name := "counter_bump"
  sig := bumpSig
  body :=
    .letIn .u64 (.read (.deref (.var 0))) <|
    -- the old value is 0, the reference 1
    .assign (.deref (.var 1)) (.bin .add .u64 (.var 0) (.lit .u64 1))

/-- `counter_done`, marked `inline`: `41 < v`. -/
def counterDone : Core.Fn where
  name := "counter_done"
  sig := doneSig
  body := .bin .lt .u64 (.lit .u64 41) (.var 0)
  inline := true

/-- The module `counter`. -/
def counterModule : Core.Module :=
  { name := "counter", fns := [counterBump, counterDone], imports := [] }

/-- `twice_step`: `counter_bump(p); counter_bump(p); counter_done(*p)`. -/
def twiceStep : Core.Fn where
  name := "twice_step"
  sig := ⟨[.ref true .u64], .bool⟩
  body :=
    .seq (.letIn .unit (.call (.fn "counter_bump") bumpSig [.var 0]) (.atom .unit)) <|
    .seq (.letIn .unit (.call (.fn "counter_bump") bumpSig [.var 0]) (.atom .unit)) <|
    .letIn .u64 (.read (.deref (.var 0))) <|
    -- the value is 0, the reference 1
    .call (.fn "counter_done") doneSig [.var 0]

/-- The module `twice`, which imports `counter_bump` and `counter_done`. -/
def twiceModule : Core.Module :=
  { name := "twice", fns := [twiceStep],
    imports := [("counter_bump", bumpSig), ("counter_done", doneSig)] }

/-- `init` of `multi`: `*root := 37; counter_bump(root)`. -/
def multiInit : Core.Fn where
  name := "multi_init"
  sig := ⟨[.ref true .u64], .unit⟩
  body :=
    .seq (.assign (.deref (.var 0)) (.atom (.lit .u64 37)))
      (.letIn .unit (.call (.fn "counter_bump") bumpSig [.var 0]) (.atom .unit))

/-- `step` of `multi`: `if twice_step(root) then exit(*root) else ()`. -/
def multiStep : Core.Fn where
  name := "multi_step"
  sig := ⟨[.ref true .u64], .unit⟩
  body :=
    .letIn .bool (.call (.fn "twice_step") twiceStep.sig [.var 0]) <|
    -- the test is 0, the reference 1
    .ite (.var 0)
      (.letIn .u64 (.read (.deref (.var 1))) <|
        .letIn .u64 (.call (.syscall 60) ⟨[.u64], .u64⟩ [.var 0]) (.atom .unit))
      (.atom .unit)

/-- The module `multi`, which imports `counter_bump` and `twice_step`. -/
def multiModule : Core.Module :=
  { name := "multi", fns := [multiInit, multiStep],
    imports := [("counter_bump", bumpSig), ("twice_step", twiceStep.sig)] }

/-- The unit of `counter`, which imports nothing. -/
def counterUnit : Except String CompiledUnit :=
  Driver.compileUnit X64.linuxToolchain [] counterModule

/-- The program `multi`, linked from the three units, whose source meanings extend one module at
a time in link order. -/
def multi : TestProgram where
  entry := { name := "multi", root := .u64, init := "multi_init", step := "multi_step" }
  compile toolchain := do
    let counter ← Driver.compileUnit toolchain [] counterModule
    let twice ← Driver.compileUnit toolchain counter.interface.exports twiceModule
    let multi ← Driver.compileUnit toolchain
      (counter.interface.exports ++ twice.interface.exports) multiModule
    return [counter, twice, multi]
  meaning oracle :=
    let counter := Link.moduleEnv .w64 oracle (fun _ _ _ => none) counterModule
    let twice := Link.moduleEnv .w64 oracle counter twiceModule
    Link.moduleEnv .w64 oracle twice multiModule

/-! ### Separate compilation

`counter'` is `counter` with `counter_bump` written another way, which keeps every declaration of
the module as it was. Compiling `twice` against the interface of either gives the same bytes,
because the compile of `twice` reads `counter` only through its declarations. Seeding a read of
an imported body that its declaration does not publish, such as handing the inliner each
`counter`'s own `counter_bump` as if it were marked `inline`, makes `separateCompileHolds` false.
It also checks that the objects of the two `counter`s differ, so the comparison is not
vacuous. -/

/-- `counter_bump` written another way: `*p := *p -% (2^64 - 1)`, which wraps to `*p + 1`. -/
def counterBump' : Core.Fn where
  name := "counter_bump"
  sig := bumpSig
  body :=
    .letIn .u64 (.read (.deref (.var 0))) <|
    -- the old value is 0, the reference 1
    .assign (.deref (.var 1)) (.bin .subW .u64 (.var 0) (.lit .u64 (2 ^ 64 - 1)))

/-- The module `counter` with `counter_bump` written another way. -/
def counterModule' : Core.Module :=
  { name := "counter", fns := [counterBump', counterDone], imports := [] }

/-- What a caller can see of a declaration, compared field by field. The published bodies are
compared by whether there is one, because both `counter`s publish the same `counter_done`. -/
def declView (decl : Core.Decl) : String × Sig × Core.LinExpr × Nat × Bool × Bool :=
  (decl.name, decl.sig, decl.cost, decl.stack, decl.bounded, decl.inlineBody.isSome)

/-- Whether the two `counter`s have the same declarations, different objects, and give `twice`
the same object. -/
def separateCompileHolds : Bool :=
  match Driver.compileUnit X64.linuxToolchain [] counterModule,
      Driver.compileUnit X64.linuxToolchain [] counterModule' with
  | .ok counter, .ok counter' =>
    counter.interface.exports.map declView == counter'.interface.exports.map declView &&
      counter.object != counter'.object &&
      match Driver.compileUnit X64.linuxToolchain counter.interface.exports twiceModule,
          Driver.compileUnit X64.linuxToolchain counter'.interface.exports twiceModule with
      | .ok twice, .ok twice' => twice.object == twice'.object
      | _, _ => false
  | _, _ => false

#guard separateCompileHolds

/-! Each function is compiled as its own part, so adding `wide`, which names an array of 64 words
and is called by nothing, before the functions of `counter` leaves their declarations as they
were. Choosing one cost model for the whole module by the widest type any of its functions names
makes `siblingKeepsDecls` false, because the cost of `counter_bump` then grows with `wide`. -/

/-- `wide (x : UInt64) : UInt64`, which makes an array of 64 words and gives back `x`. -/
def wide : Core.Fn where
  name := "wide"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn (.arr .u64 64) (.mk (.arr .u64 64) (List.replicate 64 (.lit .u64 0))) <|
    -- the array is 0, `x` 1
    .atom (.var 1)

/-- Whether `counter` compiled alone and with `wide` before its functions declares them alike, and
whether `wide` is compiled under a wider cost model than they are, so the comparison is not
vacuous. -/
def siblingKeepsDecls : Bool :=
  let withWide : Core.Module := { counterModule with fns := wide :: counterModule.fns }
  match counterUnit, Driver.compileUnit X64.linuxToolchain [] withWide with
  | .ok alone, .ok withWide =>
    alone.interface.exports.map declView == (withWide.interface.exports.drop 1).map declView &&
      Driver.maxWords .w64 counterBump < Driver.maxWords .w64 wide
  | _, _ => false

#guard siblingKeepsDecls

/-- `twice` with its calls of `counter_bump` made at a signature that differs from the
declaration's, `(u64) → Unit`. -/
def twiceMismatched : Core.Module :=
  { twiceModule with
    fns := [{ twiceStep with
      body := .letIn .unit (.call (.fn "counter_bump") ⟨[.u64], .unit⟩ [.lit .u64 0])
        (.call (.fn "counter_done") doneSig [.lit .u64 0]) }],
    imports := [("counter_done", doneSig)] }

/-- `twice` calling `counter_reset`, which no declaration declares. -/
def twiceUndeclared : Core.Module :=
  { twiceModule with
    fns := [{ twiceStep with
      body := .letIn .unit (.call (.fn "counter_reset") bumpSig [.var 0])
        (.call (.fn "counter_done") doneSig [.lit .u64 0]) }] }

/-- The message with which the compile of a module against `counter`'s interface refuses it, or
the empty string when it does not. -/
def refusal (module : Core.Module) : String :=
  match counterUnit with
  | .error _ => ""
  | .ok counter =>
    match Driver.compileUnit X64.linuxToolchain counter.interface.exports module with
    | .error message => message
    | .ok _ => ""

-- a call at a signature other than the declaration's is refused, naming caller and callee
#guard (refusal twiceMismatched).startsWith "imports: twice_step calls counter_bump at a signature"
-- a call of a symbol with no declaration is refused, naming caller and callee
#guard (refusal twiceUndeclared).startsWith "imports: twice_step calls counter_reset"
-- an import whose signature differs from its declaration's is refused
#guard (refusal { twiceModule with imports := [("counter_bump", doneSig)] }).startsWith
  "imports: the module imports counter_bump"

/-- What the host must see of a program's run: its exit status and its output. This is data. -/
structure Expected where
  /-- the exit status -/
  status : Nat
  /-- the bytes written to standard output -/
  output : String

/-- The programs of the test, each with what the host must see. -/
def programs : List (TestProgram × Expected) :=
  [(countdown, ⟨42, ""⟩), (hello, ⟨0, "hi\n"⟩), (bumper, ⟨42, ""⟩), (multi, ⟨42, ""⟩)]

/-- `init` of `countdown32`: `*root := 40`. -/
def countdown32Init : Core.Fn where
  name := "countdown_init"
  sig := ⟨[.ref true .usize], .unit⟩
  body := .assign (.deref (.var 0)) (.atom (.lit .usize 40))

/-- `step` of `countdown32`: `let v := *root + 1; *root := v; if v < 42 then () else exit(v)`. -/
def countdown32Step : Core.Fn where
  name := "countdown_step"
  sig := ⟨[.ref true .usize], .unit⟩
  body :=
    .letIn .usize (.read (.deref (.var 0))) <|
    .letIn .usize (.bin .add .usize (.var 0) (.lit .usize 1)) <|
    .seq (.assign (.deref (.var 2)) (.atom (.var 0))) <|
    .letIn .bool (.bin .lt .usize (.var 0) (.lit .usize 42)) <|
    .ite (.var 0) (.atom .unit)
      (.letIn .usize (.call (.syscall 60) ⟨[.usize], .usize⟩ [.var 1]) (.atom .unit))

/-- The 32-bit `countdown` program, which exits with status 42 after two steps. -/
def countdown32 : TestProgram :=
  { entry := { name := "countdown", root := .usize, init := "countdown_init", step := "countdown_step" }
    compile := fun toolchain =>
      (Driver.compileUnit toolchain []
        { name := "countdown", fns := [countdown32Init, countdown32Step], imports := [] }).map ([·])
    meaning := fun oracle =>
      Link.moduleEnv .w32 oracle (fun _ _ _ => none)
        { name := "countdown", fns := [countdown32Init, countdown32Step], imports := [] } }

/-- `step` of `hello32`: `write(1, &(*root)[0...<3])`, then `exit(0)`. -/
def hello32Step : Core.Fn where
  name := "hello_step"
  sig := ⟨[.ref true (.arr .u8 3)], .unit⟩
  body :=
    .letIn (.slice false .u8) (.slice false (.deref (.var 0)) (.lit .usize 0) (.lit .usize 3)) <|
    .letIn .usize (.call (.syscall 1) ⟨[.usize, .slice false .u8], .usize⟩ [.lit .usize 1, .var 0]) <|
    .letIn .usize (.call (.syscall 60) ⟨[.usize], .usize⟩ [.lit .usize 0]) (.atom .unit)

/-- The 32-bit `hello` program, which writes `hi` and a newline and exits with status 0. -/
def hello32 : TestProgram :=
  { entry := { name := "hello", root := .arr .u8 3, init := "hello_init", step := "hello_step" }
    compile := fun toolchain =>
      (Driver.compileUnit toolchain []
        { name := "hello", fns := [helloInit, hello32Step], imports := [] }).map ([·])
    meaning := fun oracle =>
      Link.moduleEnv .w32 oracle (fun _ _ _ => none)
        { name := "hello", fns := [helloInit, hello32Step], imports := [] } }

/-- `bump32`: `*p := *p + 1`. -/
def bump32 : Core.Fn where
  name := "bumper_bump"
  sig := ⟨[.ref true .usize], .unit⟩
  body :=
    .letIn .usize (.read (.deref (.var 0))) <|
    .assign (.deref (.var 1)) (.bin .add .usize (.var 0) (.lit .usize 1))

/-- `init` of `bumper32`: `*root := 40`. -/
def bumper32Init : Core.Fn where
  name := "bumper_init"
  sig := ⟨[.ref true .usize], .unit⟩
  body := .assign (.deref (.var 0)) (.atom (.lit .usize 40))

/-- `step` of `bumper32`: `bump(root); if *root < 42 then () else exit(*root)`. -/
def bumper32Step : Core.Fn where
  name := "bumper_step"
  sig := ⟨[.ref true .usize], .unit⟩
  body :=
    .seq (.letIn .unit (.call (.fn "bumper_bump") ⟨[.ref true .usize], .unit⟩ [.var 0]) (.atom .unit)) <|
    .letIn .usize (.read (.deref (.var 0))) <|
    .letIn .bool (.bin .lt .usize (.var 0) (.lit .usize 42)) <|
    .ite (.var 0) (.atom .unit)
      (.letIn .usize (.call (.syscall 60) ⟨[.usize], .usize⟩ [.var 1]) (.atom .unit))

/-- The 32-bit `bumper` program, which exits with status 42 after two steps. -/
def bumper32 : TestProgram :=
  { entry := { name := "bumper", root := .usize, init := "bumper_init", step := "bumper_step" }
    compile := fun toolchain =>
      (Driver.compileUnit toolchain []
        { name := "bumper", fns := [bump32, bumper32Init, bumper32Step], imports := [] }).map ([·])
    meaning := fun oracle =>
      Link.moduleEnv .w32 oracle (fun _ _ _ => none)
        { name := "bumper", fns := [bump32, bumper32Init, bumper32Step], imports := [] } }

/-- The programs of the 32-bit test, each with what the host must see. -/
def programs32 : List (TestProgram × Expected) :=
  [(countdown32, ⟨42, ""⟩), (hello32, ⟨0, "hi\n"⟩), (bumper32, ⟨42, ""⟩)]

/-- An oracle that answers every extern call with zero. -/
def zeroOracle : Oracle := fun _ _ => ⟨0, []⟩

/-- Whether an extern call ends a Linux process. -/
def linuxExits (call : ExternCall) : Bool :=
  call.name = .syscall 60 || call.name = .syscall 231

/-- Run the source reactor of a program for at most `fuel` calls, collecting its events, and
report whether it ended. -/
def runReactor (program : TestProgram) : Nat → Link.Reactor.State → List Event × Bool
  | 0, _ => ([], false)
  | _, .ended _ => ([], true)
  | fuel + 1, state =>
    match Link.Reactor.transition linuxExits (program.meaning zeroOracle) program.entry state with
    | none => ([], false)
    | some transition =>
      let rest := runReactor program fuel transition.next
      (transition.events ++ rest.1, rest.2)

/-- The source reactor of a program from its start. -/
def runFromStart (program : TestProgram) : Option (List Event × Bool) :=
  (Link.Reactor.start .w64 program.entry).map (runReactor program 10)

#guard runFromStart countdown =
  some ([{ call := { name := .syscall 60, args := [42], bytesIn := [] },
           answer := { result := 0, bytesOut := [] } }], true)

#guard runFromStart hello =
  some ([{ call := { name := .syscall 1, args := [1, 3], bytesIn := [104, 105, 10] },
           answer := { result := 0, bytesOut := [] } },
         { call := { name := .syscall 60, args := [0], bytesIn := [] },
           answer := { result := 0, bytesOut := [] } }], true)

/-- Whether every function of a module passes the stages that `Link.flat_realises` assumes of it:
lowered, its linearized form accepted by the backend's passes, and the result accepted by
selection and the assembler. -/
def stagesAccept (module : Core.Module) : Bool :=
    match Lower.lower .w64 module with
    | .error _ => false
    | .ok flat => flat.fns.all fun flatFn =>
      match Backend.runFn X64.regConv 64 (Linearize.fn flatFn) with
      | .error _ => false
      | .ok allocated =>
        match X64.select allocated with
        | .error _ => false
        | .ok instrs => (X64.assemble instrs).toOption.isSome

#guard stagesAccept countdownModule
#guard stagesAccept helloModule
#guard stagesAccept bumperModule
#guard stagesAccept counterModule
#guard stagesAccept twiceModule
#guard stagesAccept multiModule

/-- How the loader starts the test programs on the machine model: no load bias, and 64 KiB of
stack below `0x7fff0000`, over a background of zero bytes. -/
def loadConfig : Loader.LoadConfig :=
  { loadBias := 0, stackTop := 0x7fff0000, stackSize := 0x10000, background := fun _ => 0 }

/-- What a run of the machine model shows: the events, the exit status, and the least stack
pointer seen. This is data. -/
structure MachineRun where
  /-- the events of the run -/
  events : List Event
  /-- the exit status, once the process has ended -/
  exitStatus : Option Nat
  /-- the least value `rsp` held -/
  lowestRsp : Nat
  /-- the number of instructions the machine ran -/
  steps : Nat
  deriving DecidableEq, Repr

/-- Run the machine for at most `fuel` steps from `state`, tracking the least stack pointer and
counting the steps after `taken`. -/
def runMachine (env : X64.MachEnv) : Nat → X64.MachState → Nat → Nat → MachineRun
  | 0, state, lowest, taken => ⟨state.world, state.exitStatus, lowest, taken⟩
  | fuel + 1, state, lowest, taken =>
    let rsp : Nat := ((state.regs .rsp).map BitVec.toNat).getD 0
    let lowest : Nat := min lowest rsp
    match X64.step env state with
    | some next => runMachine env fuel next lowest (taken + 1)
    | none => ⟨state.world, state.exitStatus, lowest, taken⟩

/-- Build a program, load it and run it on the machine model with the oracle of the source runs,
giving the run and the build's stack bound. -/
def machineRun (program : TestProgram) : Option (MachineRun × Link.Build) := do
  let units ← program.units.toOption
  let built ← (Link.linkUnits X64.linuxToolchain units program.entry).toOption
  let loaded ← (Elf.load .x86_64 loadConfig built.executable).toOption
  let env : X64.MachEnv := X64.machEnv zeroOracle loaded
  return (runMachine env 10000 (X64.startState loaded) loadConfig.stackTop 0, built)

/-- The number of calls of `init` and `step` the source reactor of a program makes before it
ends, within `fuel` calls. -/
def reactorCalls (program : TestProgram) : Nat → Link.Reactor.State → Nat
  | 0, _ => 0
  | _, .ended _ => 0
  | fuel + 1, state =>
    match Link.Reactor.transition linuxExits (program.meaning zeroOracle) program.entry state with
    | none => 0
    | some transition => 1 + reactorCalls program fuel transition.next

/-- Whether the machine model's run of a program agrees with the source reactor's on the
example: the same events, the process ended, the stack pointer stayed within the stack bound,
and the instructions stayed within the step bound for each call of `init` or `step`. This checks
the conclusion of `Link.Headline.Holds` on one complete run. -/
def machineAgrees (program : TestProgram) : Bool :=
  match machineRun program, runFromStart program, Link.Reactor.start .w64 program.entry with
  | some (run, built), some (events, true), some start =>
    match built.stackBound, built.stepBound with
    | some stack, some step =>
      run.events == events && run.exitStatus.isSome &&
        loadConfig.stackTop - stack ≤ run.lowestRsp &&
        run.steps ≤ reactorCalls program 10 start * step
    | _, _ => false
  | _, _, _ => false

#guard machineAgrees countdown
#guard machineAgrees hello
#guard machineAgrees bumper
#guard machineAgrees multi

#guard runFromStart multi =
  some ([{ call := { name := .syscall 60, args := [42], bytesIn := [] },
           answer := { result := 0, bytesOut := [] } }], true)

end Millipede.Tests.E2E
