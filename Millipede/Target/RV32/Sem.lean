module

public import Millipede.Target.RV32.Decode
public import Millipede.Target.RV.Sem

/-!
# The RISC-V 32 machine

The model of the RV32IM machine, instantiating `Millipede.RV.Sem` at `xlen = 32` with
`MemWidth`.
-/

namespace Millipede.RV32

@[expose]
public def RegOp.eval : RegOp → BitVec 32 → BitVec 32 → BitVec 32 :=
  RV.RegOp.eval 32

@[expose]
public def ImmOp.eval : ImmOp → BitVec 32 → Int → BitVec 32 :=
  RV.ImmOp.eval 32

@[expose]
public def Cond.eval : Cond → BitVec 32 → BitVec 32 → Bool :=
  RV.Cond.eval 32

public abbrev syscallArgRegs :=
  RV.syscallArgRegs

public abbrev syscallAbi :=
  RV.syscallAbi

public abbrev cArgRegs :=
  RV.cArgRegs

public abbrev callerSavedRegs :=
  RV.callerSavedRegs

public abbrev MachState :=
  RV.MachState 32

namespace MachState

public abbrev get (state : MachState) (reg : Reg) : Option (BitVec 32) :=
  RV.MachState.get state reg

public abbrev setReg (state : MachState) (reg : Reg) (value : BitVec 32) : MachState :=
  RV.MachState.setReg state reg value

public abbrev forgetRegs (state : MachState) (regs : List Reg) : MachState :=
  RV.MachState.forgetRegs state regs

public abbrev addr (state : MachState) (base : Reg) (offset : Int) : Option Nat :=
  RV.MachState.addr state base offset

@[expose]
public def load : MachState → MemWidth → Reg → Int → Option (BitVec 32) :=
  RV.MachState.load MemWidth.bytes

@[expose]
public def store : MachState → MemWidth → Reg → Int → BitVec 32 → Option MachState :=
  RV.MachState.store MemWidth.bytes

public abbrev returned :=
  RV.MachState.returned (xlen := 32)

end MachState

public abbrev MachEnv :=
  RV.MachEnv

public abbrev cCallMeaning :=
  @RV.cCallMeaning 32

@[expose]
public def execBasic : MachState → BitVec 32 → Instr → Option MachState :=
  RV.execBasic 32 MemWidth.bytes

@[expose]
public def execPlain : MachEnv → MachState → BitVec 32 → Instr → Option MachState :=
  RV.execPlain 32 MemWidth.bytes

@[expose]
public def callC : MachEnv → MachState → CEntry → BitVec 32 → Option MachState :=
  RV.callC 32 MemWidth.bytes .w4 4

@[expose]
public def exec : MachEnv → MachState → BitVec 32 → MachInstr → Option MachState :=
  RV.exec 32 MemWidth.bytes .w4 4

@[expose]
public def fetch : MachEnv → MachState → Option MachInstr :=
  RV.fetch decode

@[expose]
public def step : MachEnv → MachState → Option MachState :=
  RV.step 32 MemWidth.bytes .w4 4 decode

end Millipede.RV32
