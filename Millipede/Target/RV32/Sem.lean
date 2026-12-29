module

public import Millipede.Target.RV32.Decode
public import Millipede.Target.RV.Sem

/-!
# The RISC-V 32 machine

The model of the RV32IM machine, instantiating `Millipede.RV.Sem` at `xlen = 32` with
`MemWidth`.
-/

namespace Millipede.RV32

public abbrev MachState :=
  RV.MachState 32

namespace MachState

public abbrev get (state : MachState) (reg : Reg) : Option (BitVec 32) :=
  RV.MachState.get state reg

end MachState

public abbrev MachEnv :=
  RV.MachEnv

@[expose]
public def execPlain : MachEnv → MachState → BitVec 32 → Instr → Option MachState :=
  RV.execPlain 32 MemWidth.bytes

@[expose]
public def callC : MachEnv → MachState → CEntry → BitVec 32 → Option MachState :=
  RV.callC 32 MemWidth.bytes .w4 4

@[expose]
public def step : MachEnv → MachState → Option MachState :=
  RV.step 32 MemWidth.bytes .w4 4 decode

end Millipede.RV32
