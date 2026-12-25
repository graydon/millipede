module

public import Millipede.Target.RV32.Select
public import Millipede.Target.RV32.Asm
public import Millipede.Target.RV32.Target
public import Millipede.Target.RV.Toolchain

/-!
# The RISC-V 32 Linux target
-/

namespace Millipede

namespace RV32

@[expose] public def textLayout : Backend.TextLayout :=
  RV.textLayoutWith .riscv32

public abbrev zeroedRegs := RV.zeroedRegs

@[expose] public def zeroStores : MemWidth → Nat → Nat → List Instr :=
  RV.zeroStoresWith 32 3 MemWidth.bytes

@[expose] public def zeroRoot : Nat → List Instr :=
  RV.zeroRootWith 32 3 MemWidth.bytes .w4 .w1 4

@[expose] public def reactorPrefix : Nat → List Instr :=
  RV.reactorPrefixWith 32 3 MemWidth.bytes .w4 .w1 4

@[expose] public def reactorInstrs : ReactorStub → List Instr :=
  RV.reactorInstrsWith 32 3 MemWidth.bytes .w4 .w1 4

public abbrev reactorStack := RV.reactorStack

@[expose] public def reactorSteps : Nat → Nat × Nat :=
  RV.reactorStepsWith 32 3 MemWidth.bytes .w4 .w1 4

@[expose] public def codeLength : Lin.Fn (Lin.Loc Reg) → Except String Nat :=
  RV.codeLengthWith select

public abbrev machEnv := RV.machEnv

@[expose] public def startState : Loader.Loaded → MachState :=
  RV.startState 32

/-- The RISC-V 32 Linux target. -/
public abbrev link : Link.LinkTarget where
  toSelTarget := target
  inhabited := (inferInstance : Inhabited Reg)
  name := "riscv32-linux"
  textLayout := textLayout
  reactorInstrs := reactorInstrs
  rootFits _ := true
  stubStack := reactorStack
  stubSteps := reactorSteps
  codeLength := codeLength
  entryCode := "RV32.reactorInstrs"
  loadEnv := machEnv
  withC := Backend.MachEnv.withC
  start := startState
  cMade env addr sym sig :=
    ∃ entry,
      env.cEntryAt addr (wordBits := 32) = some entry ∧ CEntry.ofSig addr sym sig .w32 = .ok entry

/-- The toolchain of RISC-V 32 Linux. -/
public abbrev linuxToolchain : Toolchain :=
  link.toolchain

/-- The target RISC-V 32 Linux. -/
public abbrev linux : Target :=
  link.target

end RV32

end Millipede
