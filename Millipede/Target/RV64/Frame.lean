module

public import Millipede.Target.RV64.Instr
public import Millipede.Backend.Frame
public import Millipede.Backend.Regs

/-!
# The RISC-V 64 convention and frame model

The standard calling convention of RISC-V for the LP64 integer ABI passes the first eight argument
words in `a0` to `a7` and the rest on the stack, from the stack pointer up at the call, and
returns up to two result words in `a0` and `a1`. A call keeps `s0` to `s11` and `sp`, and may
destroy every other register; `jal ra` writes the return address to `ra`. The stack pointer is a
multiple of 16 at every call.

The frame of one activation is the generic layout of `Backend.Frame`. The prologue pushes the
record of the caller's `s0` and the return address in `ra`, points `s0` at the top of the record,
which is the caller's `sp` at the call, as the convention's frame-pointer chain has it, and then
reserves the rest of the frame at once, the callee-saved registers the function writes at its
top, so `sp` stays a multiple of 16 throughout.

The allocator may assign `a0` to `a7`, `t0` to `t3` and `s1` to `s11`. The selector keeps `t5`
and `t6` as the scratch registers of its patterns, and `t4` for the address of a word of the frame
beyond the reach of a 12-bit offset. `s0` is the frame pointer, and `gp` and `tp` belong to the
platform, so the allocator leaves them alone.
-/

@[expose] public section

namespace Millipede.RV64

open Millipede.Lin (Loc)

/-- The registers of RISC-V under its standard convention, as register allocation and the selector see them. The
allocatable registers list the argument registers first, so a parameter can stay where it
arrives, and the callee-saved registers last, so a function that makes no call saves none. -/
def regConv : Backend.RegConv Reg where
  allocatable := [.a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7, .t0, .t1, .t2, .t3,
    .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11]
  calleeSaved := [.s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11]
  callerSaved := [.ra, .t0, .t1, .t2, .a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7, .t3, .t4, .t5, .t6]
  args := [.a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7]
  results := [.a0, .a1]
  scratch := [.t5, .t6, .t4]
  reserved := [.zero, .ra, .sp, .gp, .tp, .s0]

/-- The registers a system call pattern writes and so keeps in save slots: the argument registers
of a system call and `a7`, which holds its number. -/
def saveOrder : List Reg := [.a0, .a1, .a2, .a3, .a4, .a5, .a7]

/-- The layout of one activation's frame. The save slot of a register is its position in
`saveOrder`. -/
abbrev Frame := Backend.Frame Reg

/-- The frame of a Lin function after register allocation. -/
def Frame.ofFn (fn : Lin.Fn (Loc Reg)) : Frame :=
  Backend.Frame.layout
    { calleeSaved := regConv.calleeSaved, argRegCount := regConv.args.length,
      syscallSaves := saveOrder.length } fn

/-- No allocatable register is reserved or a scratch register of the selector, and no register is
both caller-saved and callee-saved. -/
theorem regConv_ok (r : Reg) :
    (regConv.allocatable.contains r → ¬ regConv.scratch.contains r ∧ ¬ regConv.reserved.contains r) ∧
      ¬ (regConv.callerSaved.contains r ∧ regConv.calleeSaved.contains r) := by
  cases r <;> decide

end Millipede.RV64
