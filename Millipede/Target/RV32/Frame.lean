module

public import Millipede.Target.RV32.Instr
public import Millipede.Target.RV.Frame

/-!
# The RISC-V 32 convention and frame model

ILP32 convention and 4-byte frame layout, delegating to `Millipede.RV.Frame`.
-/

namespace Millipede.RV32

open Millipede.Lin (Loc)

public abbrev regConv :=
  RV.regConv

public abbrev saveOrder :=
  RV.saveOrder

public abbrev Frame :=
  RV.Frame

/-- What the frame layout needs to know of the convention: four-byte words and save slots for a
system call. -/
@[expose]
public def frameConv : Backend.FrameConv Reg :=
  RV.frameConvWith 4

/-- The frame of a Lin function after register allocation. -/
@[expose]
public def Frame.ofFn : Lin.Fn (Loc Reg) → Frame :=
  RV.Frame.ofFnWith 4

end Millipede.RV32
