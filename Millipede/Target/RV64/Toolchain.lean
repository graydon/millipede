module

public import Millipede.Target.RV64.Select
public import Millipede.Target.RV64.Asm
public import Millipede.Target.RV64.Target
public import Millipede.Target.RV.Toolchain

/-!
# The RISC-V 64 Linux target
-/

namespace Millipede

namespace RV64

@[expose]
public def textLayout : Backend.TextLayout :=
  RV.textLayoutWith .riscv64

public abbrev zeroedRegs :=
  RV.zeroedRegs

@[expose]
public def zeroStores : Flat.Width → Nat → Nat → List Instr :=
  RV.zeroStoresWith 64 6 Flat.Width.bytes

@[expose]
public def zeroRoot : Nat → List Instr :=
  RV.zeroRootWith 64 6 Flat.Width.bytes .w8 .w1 8

@[expose]
public def reactorPrefix : Nat → List Instr :=
  RV.reactorPrefixWith 64 6 Flat.Width.bytes .w8 .w1 8

@[expose]
public def reactorInstrs : ReactorStub → List Instr :=
  RV.reactorInstrsWith 64 6 Flat.Width.bytes .w8 .w1 8

public abbrev reactorStack :=
  RV.reactorStack

@[expose]
public def reactorSteps : Nat → Nat × Nat :=
  RV.reactorStepsWith 64 6 Flat.Width.bytes .w8 .w1 8

@[expose]
public def codeLength : Lin.Fn (Lin.Loc Reg) → Except String Nat :=
  RV.codeLengthWith select

public abbrev machEnv :=
  RV.machEnv

@[expose]
public def startState : Loader.Loaded → MachState :=
  RV.startState 64

/-- The RISC-V 64 Linux target. -/
public abbrev link : Link.LinkTarget :=
  RV.linkTargetOf 64 .w8 8 Flat.Width.bytes decode assemble kit "riscv64-linux" textLayout
    reactorInstrs reactorSteps codeLength
    "RV64.reactorInstrs, run by Millipede.RV64.prologue_state, Millipede.RV64.reactor_enter and Millipede.RV64.reactorRun"
    startState

/-- The toolchain of RISC-V 64 Linux. -/
public abbrev linuxToolchain : Toolchain :=
  link.toolchain

/-- The target RISC-V 64 Linux. -/
public abbrev linux : Target :=
  link.target

end RV64

end Millipede
