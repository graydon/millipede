module

public import Millipede.Target.A64.Instr
public import Millipede.Backend.Frame
public import Millipede.Backend.Regs

/-!
# The AArch64 convention and frame model

AAPCS64 passes the first eight argument words in `x0` to `x7` and the rest on the stack, and
returns up to two words in `x0` and `x1`. A function whose result goes through a hidden pointer
takes the pointer in `x8` and its other words from `x0`, and need not give the pointer back. A call keeps `x19` to `x29` and `sp`; `bl` writes the
return address to `x30`. The stack pointer is a multiple of 16 at every call.

The frame is the generic layout of `Backend.Frame`. The prologue pushes the record of `x29` and
`x30`, points `x29` at it and reserves the rest of the frame at once. The allocator may assign
`x0` to `x15` and `x19` to `x28`; the selector keeps `x16` and `x17` as scratch registers, and
`x30` as a third within one pattern, since the frame record saves it.
-/

namespace Millipede.A64

open Millipede.Lin (Loc)

/-- The registers of AArch64 under AAPCS64, the allocatable ones in order of preference. -/
@[expose]
public def regConv : Backend.RegConv Reg where
  allocatable :=
    [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x19,
      .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28]
  calleeSaved := [.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28]
  callerSaved :=
    [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16,
      .x17, .x18, .x30]
  args := [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7]
  hiddenArgs := some [.x8, .x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7]
  results := [.x0, .x1]
  scratch := [.x16, .x17]
  reserved := [.sp, .x29, .x30, .x18]
  indexed := true

/-- The registers a system call pattern writes and so keeps in save slots: the argument registers
of a system call and `x8`, which holds its number. -/
@[expose]
public def saveOrder : List Reg :=
  [.x0, .x1, .x2, .x3, .x4, .x5, .x8]

/-- The frame of one activation; a register's save slot is its position in `saveOrder`. -/
public abbrev Frame :=
  Backend.Frame Reg

/-- What the frame layout needs to know of the convention: save slots for a system call. -/
@[expose]
public def frameConv : Backend.FrameConv Reg :=
  { calleeSaved := regConv.calleeSaved, argRegCount := regConv.args.length,
    syscallSaves := saveOrder.length }

/-- The frame of a Lin function after register allocation. -/
@[expose]
public def Frame.ofFn (fn : Lin.Fn (Loc Reg)) : Frame :=
  Backend.Frame.layout frameConv fn

/-- No allocatable register is reserved or scratch, and none is both caller- and callee-saved. -/
private theorem regConv_ok (r : Reg) :
    (regConv.allocatable.contains r → ¬regConv.scratch.contains r ∧ ¬regConv.reserved.contains r) ∧
      ¬(regConv.callerSaved.contains r ∧ regConv.calleeSaved.contains r) := by
  cases r <;> decide

end Millipede.A64
