module

/-!
# The ledger

The ledger is a text file the compiler writes next to each executable, which says what a reader
must trust to believe that the executable behaves as its source does: the trusted models with
their evidence, the theorem that covers the executable's bytes, the entry code, the bounds, and
every assumption about the world. `Ledger.render` gives its text one entry per line, so two
ledgers compare with `diff`, and writes what the build could not establish as absent.
-/

namespace Millipede.Ledger

/-- A model the theorem rests on and the evidence that backs it. This is data. -/
public structure TrustedModel where
  /-- what is modelled, such as the x86-64 instruction set -/
  name : String
  /-- the test or script that compares the model with the real system -/
  evidence : String
  deriving DecidableEq, Repr

/-- A C function the program calls, with its declared, trusted cost and stack. This is data. -/
public structure CFunction where
  /-- the C symbol -/
  symbol : String
  /-- the declared instructions of one call, if declared -/
  cost : Option Nat
  /-- the declared stack in bytes besides the return address, if declared -/
  stack : Option Nat
  deriving DecidableEq, Repr

/-- An assumption about the world that an extern's contract states: every answer the extern gives
meets the contract. This is data. -/
public structure ExternContract where
  /-- the extern, as its C symbol or system call and its Lean name -/
  callee : String
  /-- the contract, as Lean prints its statement -/
  statement : String
  deriving DecidableEq, Repr

/-- The ledger of one executable. This is data the driver fills from the build. -/
public structure Ledger where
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
  /-- the theorem that covers the executable's bytes, or `none` when not yet proved for it -/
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
  /-- the contracts of the externs that the program's proofs may assume of the world -/
  externContracts : List ExternContract := []
  deriving DecidableEq, Repr

/-- The loader model of an object format, by the format's name, with the test that backs it by
reading or running the executables the writer gives. -/
public def loaderModel (formatName : String) : TrustedModel :=
  if formatName == "Mach-O 64" then
    { name := "Mach-O loader model of the macOS kernel and dyld (Millipede.MachO.load)",
      evidence := "scripts/test-macho.sh, which checks the files with the LLVM tools only" }
  else
    if formatName == "PE32+" then
      { name := "PE loader model of Windows (Millipede.Pe.load)",
        evidence := "scripts/test-pe.sh, which runs the executables under wine" }
    else { name := "ELF loader model (Millipede.Elf.load)", evidence := "scripts/test-elf.sh" }

/-- The trusted parts that every executable rests on besides its target's models. -/
public def leanModels : List TrustedModel :=
  [{ name := "Lean kernel", evidence := "the kernel checks every proof of the build" },
    { name := "Lean compiler, which runs the Millipede compiler and linker",
      evidence := "the example programs run against references" }]

/-- One line `key: value`. -/
def line (key value : String) : String :=
  key ++ ": " ++ value ++ "\n"

/-- A list of items as one line, or `none`. -/
def items (values : List String) : String :=
  if values.isEmpty then "none" else ", ".intercalate values

/-- The text of a C function's entry. -/
public def CFunction.render (fn : CFunction) : String :=
  fn.symbol ++ " cost " ++
    ((fn.cost.map fun n => toString n ++ " instructions").getD "undeclared") ++
    " stack " ++
    ((fn.stack.map fun bytes => toString bytes ++ " bytes").getD "undeclared")

/-- The text of a ledger. -/
public def Ledger.render (ledger : Ledger) : String :=
  line "program" ledger.program ++
    line "executable" (ledger.executable ++ " (" ++ toString ledger.size ++ " bytes)") ++
    line "theorem" (ledger.theoremName.getD "none: no theorem covers these bytes yet") ++
    line "entry code" ledger.entryCode ++
    line "system calls" (items ledger.syscalls) ++
    line "C functions" (items (ledger.cFunctions.map CFunction.render)) ++
    line "stack bound"
      ((ledger.stackBound.map fun bytes => toString bytes ++ " bytes").getD "none") ++
    line "instruction bound per step" (ledger.instructionBound.getD "none") ++
    String.join
      (ledger.models.map fun model =>
        line "trusted model" (model.name ++ "; evidence " ++ model.evidence)) ++
    String.join (ledger.assumptions.map (line "assumption")) ++
    String.join
      (ledger.externContracts.map fun contract =>
        line "extern contract" (contract.callee ++ ": " ++ contract.statement))

/-- The assumption about the stack that the loader models make of every executable. -/
public def stackAssumption : String :=
  "the stack lies above the first page and below 2^47"

end Millipede.Ledger
