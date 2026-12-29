module

public import Millipede.Target.RV64.Decode
public import Millipede.Target.RV.Sem

/-!
# The RISC-V 64 machine

The model of the RV64IM machine, instantiating `Millipede.RV.Sem` at `xlen = 64` with
`Flat.Width`.
-/

namespace Millipede.RV64

public abbrev cArgRegs :=
  RV.cArgRegs

public abbrev MachState :=
  RV.MachState 64

namespace MachState

public abbrev get (state : MachState) (reg : Reg) : Option (BitVec 64) :=
  RV.MachState.get state reg

end MachState

public abbrev MachEnv :=
  RV.MachEnv

@[expose]
public def execPlain : MachEnv → MachState → BitVec 64 → Instr → Option MachState :=
  RV.execPlain 64 Flat.Width.bytes

@[expose]
public def callC : MachEnv → MachState → CEntry → BitVec 64 → Option MachState :=
  RV.callC 64 Flat.Width.bytes .w8 8

@[expose]
public def step : MachEnv → MachState → Option MachState :=
  RV.step 64 Flat.Width.bytes .w8 8 decode

end Millipede.RV64
