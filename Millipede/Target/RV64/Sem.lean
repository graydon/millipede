module

public import Millipede.Target.RV64.Decode
public import Millipede.Target.RV.Sem

/-!
# The RISC-V 64 machine

The model of the RV64IM machine, instantiating `Millipede.RV.Sem` at `xlen = 64` with
`Flat.Width`.
-/

namespace Millipede.RV64

@[expose]
public def RegOp.eval : RegOp → BitVec 64 → BitVec 64 → BitVec 64 :=
  RV.RegOp.eval 64

@[expose]
public def ImmOp.eval : ImmOp → BitVec 64 → Int → BitVec 64 :=
  RV.ImmOp.eval 64

@[expose]
public def Cond.eval : Cond → BitVec 64 → BitVec 64 → Bool :=
  RV.Cond.eval 64

public abbrev syscallArgRegs :=
  RV.syscallArgRegs

public abbrev syscallAbi :=
  RV.syscallAbi

public abbrev cArgRegs :=
  RV.cArgRegs

public abbrev callerSavedRegs :=
  RV.callerSavedRegs

public abbrev MachState :=
  RV.MachState 64

namespace MachState

public abbrev get (state : MachState) (reg : Reg) : Option (BitVec 64) :=
  RV.MachState.get state reg

public abbrev setReg (state : MachState) (reg : Reg) (value : BitVec 64) : MachState :=
  RV.MachState.setReg state reg value

public abbrev forgetRegs (state : MachState) (regs : List Reg) : MachState :=
  RV.MachState.forgetRegs state regs

public abbrev addr (state : MachState) (base : Reg) (offset : Int) : Option Nat :=
  RV.MachState.addr state base offset

@[expose]
public def load : MachState → Flat.Width → Reg → Int → Option (BitVec 64) :=
  RV.MachState.load Flat.Width.bytes

@[expose]
public def store : MachState → Flat.Width → Reg → Int → BitVec 64 → Option MachState :=
  RV.MachState.store Flat.Width.bytes

public abbrev returned :=
  RV.MachState.returned (xlen := 64)

end MachState

public abbrev MachEnv :=
  RV.MachEnv

public abbrev cCallMeaning :=
  @RV.cCallMeaning 64

@[expose]
public def execBasic : MachState → BitVec 64 → Instr → Option MachState :=
  RV.execBasic 64 Flat.Width.bytes

@[expose]
public def execPlain : MachEnv → MachState → BitVec 64 → Instr → Option MachState :=
  RV.execPlain 64 Flat.Width.bytes

@[expose]
public def callC : MachEnv → MachState → CEntry → BitVec 64 → Option MachState :=
  RV.callC 64 Flat.Width.bytes .w8 8

@[expose]
public def exec : MachEnv → MachState → BitVec 64 → MachInstr → Option MachState :=
  RV.exec 64 Flat.Width.bytes .w8 8

@[expose]
public def fetch : MachEnv → MachState → Option MachInstr :=
  RV.fetch decode

@[expose]
public def step : MachEnv → MachState → Option MachState :=
  RV.step 64 Flat.Width.bytes .w8 8 decode

end Millipede.RV64
