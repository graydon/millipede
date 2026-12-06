module

public import Std.Tactic.Do

/-!
# The ledger

The ledger is a text file the compiler writes next to each executable, which says what a reader
must trust to believe that the executable behaves as its source does. It names the program, the
system calls and C functions the program calls, each trusted model with the evidence that backs
it, the theorem that covers the executable's bytes, the entry code and the theorems that run it,
the stack and instruction bounds, and every assumption about the world stronger than what every
run of the real system satisfies.

The driver fills a `Ledger` from what the build decided and `Ledger.render` gives its text, one
entry per line, so that two ledgers compare with `diff`. A bound or a theorem the build could not
establish is written as absent rather than left out, so the ledger always shows what is missing.
-/

@[expose] public section

namespace Millipede.Ledger

/-- A model the theorem rests on and the evidence that backs it. This is data. -/
structure TrustedModel where
  /-- what is modelled, such as the x86-64 instruction set -/
  name : String
  /-- the test or script that compares the model with the real system -/
  evidence : String
  deriving DecidableEq, Repr

/-- A C function the program calls, with the cost and stack it declares, both trusted. This is
data. -/
structure CFunction where
  /-- the C symbol -/
  symbol : String
  /-- the declared cost as a linear function of the parameters, if declared -/
  cost : Option String
  /-- the declared stack in bytes, if declared -/
  stack : Option Nat
  deriving DecidableEq, Repr

/-- The ledger of one executable. This is data the driver fills from the build. -/
structure Ledger where
  /-- the name of the program, as `mp program` declares it -/
  program : String
  /-- the file name of the executable -/
  executable : String
  /-- the number of bytes of the executable -/
  size : Nat
  /-- the Linux system calls the program can make -/
  syscalls : List String
  /-- the C functions the program can call -/
  cFunctions : List CFunction
  /-- the trusted models and their evidence -/
  models : List TrustedModel
  /-- the Lean name of the theorem that covers the executable's bytes, or `none` when it is not
  yet proved for this program -/
  theoremName : Option String
  /-- the code the executable starts in and the theorems that run it on the machine model -/
  entryCode : String
  /-- the bound on the stack in bytes, absent when a C function declares no stack -/
  stackBound : Option Nat
  /-- the bound on the instructions of one reactor step, as a linear function of named input
  quantities, absent when a C function declares no cost -/
  instructionBound : Option String
  /-- assumptions about the world stronger than every real run satisfies -/
  assumptions : List String
  deriving DecidableEq, Repr

/-- The loader model, backed by running the executables the writer gives. -/
def loaderModel : TrustedModel :=
  { name := "ELF loader model (Millipede.Loader.load)", evidence := "scripts/test-elf.sh" }

/-- The trusted parts that every executable rests on besides its target's models. -/
def leanModels : List TrustedModel :=
  [{ name := "Lean kernel", evidence := "the kernel checks every proof of the build" },
   { name := "Lean compiler, which runs the Millipede compiler and linker",
     evidence := "the example programs run against references" }]

/-- The entry code of x86-64 Linux and the theorems that run it on the machine model. -/
def x64EntryCode : String :=
  "X64.reactorInstrs, run by Millipede.Link.prologue_runs and Millipede.Link.call_enters"

/-- One line `key: value`. -/
def line (key value : String) : String :=
  key ++ ": " ++ value ++ "\n"

/-- A list of items as one line, or `none`. -/
def items (values : List String) : String :=
  if values.isEmpty then "none" else ", ".intercalate values

/-- The text of a C function's entry. -/
def CFunction.render (fn : CFunction) : String :=
  fn.symbol ++ " cost " ++ (fn.cost.getD "undeclared") ++ " stack " ++
    ((fn.stack.map fun bytes => toString bytes ++ " bytes").getD "undeclared")

/-- The text of a ledger. -/
def Ledger.render (ledger : Ledger) : String :=
  line "program" ledger.program ++
  line "executable" (ledger.executable ++ " (" ++ toString ledger.size ++ " bytes)") ++
  line "theorem" (ledger.theoremName.getD "none: no theorem covers these bytes yet") ++
  line "entry code" ledger.entryCode ++
  line "system calls" (items ledger.syscalls) ++
  line "C functions" (items (ledger.cFunctions.map CFunction.render)) ++
  line "stack bound" ((ledger.stackBound.map fun bytes => toString bytes ++ " bytes").getD
    "none") ++
  line "instruction bound per step" (ledger.instructionBound.getD "none") ++
  String.join (ledger.models.map fun model =>
    line "trusted model" (model.name ++ "; evidence " ++ model.evidence)) ++
  String.join (ledger.assumptions.map (line "assumption"))

end Millipede.Ledger
