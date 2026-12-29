module

public import Millipede.Target.RV.Instr
public import Millipede.Backend.Frame
public import Millipede.Backend.Regs

/-!
# The shared RISC-V convention and frame model

Standard calling convention registers, system-call save order, and frame layout parameterized by
word size in bytes (`8` for LP64, `4` for ILP32).
-/

namespace Millipede.RV

open Millipede.Lin (Loc)

/-- The registers of RISC-V's standard convention, the allocatable ones in order of preference. -/
@[expose]
public def regConv : Backend.RegConv Reg where
  allocatable :=
    [.a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7, .t0, .t1, .t2, .t3, .s1, .s2, .s3, .s4, .s5, .s6, .s7,
      .s8, .s9, .s10, .s11]
  calleeSaved := [.s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11]
  callerSaved := [.ra, .t0, .t1, .t2, .a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7, .t3, .t4, .t5, .t6]
  args := [.a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7]
  -- a function whose result goes through a hidden pointer takes it as its first word, as any
  -- other function would, but need not give it back
  hiddenArgs := some [.a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7]
  results := [.a0, .a1]
  scratch := [.t5, .t6, .t4]
  reserved := [.zero, .ra, .sp, .gp, .tp, .s0]

/-- The registers a system call pattern writes and so keeps in save slots: the argument registers
of a system call and `a7`, which holds its number. -/
@[expose]
public def saveOrder : List Reg :=
  [.a0, .a1, .a2, .a3, .a4, .a5, .a7]

/-- The frame of one activation; a register's save slot is its position in `saveOrder`. -/
public abbrev Frame :=
  Backend.Frame Reg

/-- What the frame layout needs to know of the convention: word size and save slots for a system
call. -/
@[expose]
public def frameConvWith (wordBytes : Nat) : Backend.FrameConv Reg :=
  { calleeSaved := regConv.calleeSaved, argRegCount := regConv.args.length,
    syscallSaves := saveOrder.length, wordBytes }

/-- The frame of a Lin function after register allocation. -/
@[expose]
public def Frame.ofFnWith (wordBytes : Nat) (fn : Lin.Fn (Loc Reg)) : Frame :=
  Backend.Frame.layout (frameConvWith wordBytes) fn

/-- No allocatable register is reserved or scratch, and none is both caller- and callee-saved. -/
private theorem regConv_ok (r : Reg) :
    (regConv.allocatable.contains r → ¬regConv.scratch.contains r ∧ ¬regConv.reserved.contains r) ∧
      ¬(regConv.callerSaved.contains r ∧ regConv.calleeSaved.contains r) := by
  cases r <;> decide

end Millipede.RV
