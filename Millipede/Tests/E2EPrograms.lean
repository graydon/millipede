module

public import Millipede.Link.Program
meta import Millipede.Link.Program

/-!
# Programs of the end-to-end test

The programs that `scripts/test-e2e.sh` builds, runs on the host and checks, written as Core
modules by hand. Each program's source reactor is run here under `Reactor.transition` with an
oracle, and the guards check the events it emits and that it ends, so the test on the host
compares the machine with a source behaviour that is known.

`countdown` keeps a word in its root. `init` sets it to 40, and each `step` adds one and, once
the word reaches 42, calls `exit` with it, so the program ends with status 42 after two steps. `hello` keeps three bytes in its root, which
`init` sets to `hi` and a newline, and its first `step` writes them to standard output and
exits with status 0.
The guards on `stagesAccept` check that the premises of `Link.flat_realises` about the stages
hold for every function of both programs, so the theorem is not vacuous on them. Seeding a bug in
`Reactor.cutAtExit`, such as dropping the exiting event, makes the guard on its
events fail.
-/

@[expose] public section

namespace Millipede.Tests.E2E

open Millipede.Core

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

/-- The program `countdown`, which exits with status 42 after two steps. -/
def countdown : Link.Program where
  name := "countdown"
  modules := [{ name := "countdown", fns := [countdownInit, countdownStep], imports := [] }]
  root := .u64
  init := "countdown_init"
  step := "countdown_step"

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

/-- The program `hello`, which writes `hi` and a newline and exits with status 0. -/
def hello : Link.Program where
  name := "hello"
  modules := [{ name := "hello", fns := [helloInit, helloStep], imports := [] }]
  root := .arr .u8 3
  init := "hello_init"
  step := "hello_step"

/-- What the host must see of a program's run: its exit status and its output. This is data. -/
structure Expected where
  /-- the exit status -/
  status : Nat
  /-- the bytes written to standard output -/
  output : String

/-- The programs of the test, each with what the host must see. -/
def programs : List (Link.Program × Expected) :=
  [(countdown, ⟨42, ""⟩), (hello, ⟨0, "hi\n"⟩)]

/-- An oracle that answers every extern call with zero. -/
def zeroOracle : Oracle := fun _ _ => ⟨0, []⟩

/-- Whether an extern call ends a Linux process. -/
def linuxExits (call : ExternCall) : Bool :=
  call.name = .syscall 60 || call.name = .syscall 231

/-- Run the source reactor of a program for at most `fuel` calls, collecting its events, and
report whether it ended. -/
def runReactor (program : Link.Program) : Nat → Link.Reactor.State → List Event × Bool
  | 0, _ => ([], false)
  | _, .ended _ => ([], true)
  | fuel + 1, state =>
    match Link.Reactor.transition .w64 zeroOracle linuxExits program state with
    | none => ([], false)
    | some transition =>
      let rest := runReactor program fuel transition.next
      (transition.events ++ rest.1, rest.2)

/-- The source reactor of a program from its start. -/
def runFromStart (program : Link.Program) : Option (List Event × Bool) :=
  (Link.Reactor.start .w64 program).map (runReactor program 10)

#guard runFromStart countdown =
  some ([{ call := { name := .syscall 60, args := [42], bytesIn := [] },
           answer := { result := 0, bytesOut := [] } }], true)

#guard runFromStart hello =
  some ([{ call := { name := .syscall 1, args := [1, 3], bytesIn := [104, 105, 10] },
           answer := { result := 0, bytesOut := [] } },
         { call := { name := .syscall 60, args := [0], bytesIn := [] },
           answer := { result := 0, bytesOut := [] } }], true)

/-- Whether every function of a program's modules passes the stages that `Link.flat_realises`
assumes of it: lowered, its linearized form accepted by the backend's passes, and the result
accepted by selection and the assembler. -/
def stagesAccept (program : Link.Program) : Bool :=
  program.modules.all fun module =>
    match Lower.lower .w64 module with
    | .error _ => false
    | .ok flat => flat.fns.all fun flatFn =>
      match Backend.runFn (Linearize.fn flatFn) with
      | .error _ => false
      | .ok allocated =>
        match X64.select allocated with
        | .error _ => false
        | .ok instrs => (X64.assemble instrs).toOption.isSome

#guard stagesAccept countdown
#guard stagesAccept hello

end Millipede.Tests.E2E
