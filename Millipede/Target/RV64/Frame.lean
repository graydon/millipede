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

/-- The registers that carry the first eight argument words of a call, in order. -/
def argRegs : List Reg := [.a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7]

/-- The registers that carry the result words of a call, in order. -/
def resultRegs : List Reg := [.a0, .a1]

/-- The registers a function must give back unchanged to its caller, apart from `s0` and `sp`,
which the frame record and the epilogue keep. -/
def calleeSaved : List Reg := [.s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11]

/-- The selector's scratch registers, which register allocation never assigns: two for operands
and one for addresses in the frame. -/
def scratchRegs : List Reg := [.t5, .t6, .t4]

/-- The registers register allocation may assign, the argument registers first, so a parameter can
stay where it arrives, and the callee-saved registers last, so a function that makes no call saves
none of them. -/
def allocatable : List Reg :=
  [.a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7, .t0, .t1, .t2, .t3,
   .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11]

/-- The registers a system call pattern writes and so keeps in save slots: the argument registers
of a system call and `a7`, which holds its number. -/
def saveOrder : List Reg := [.a0, .a1, .a2, .a3, .a4, .a5, .a7]

/-- The registers of RISC-V under its standard convention, as register allocation sees them. -/
def regConv : Backend.RegConv Reg where
  allocatable := allocatable
  calleeSaved := calleeSaved
  callerSaved := [.ra, .t0, .t1, .t2, .a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7, .t3, .t4, .t5, .t6]
  args := argRegs
  results := resultRegs
  scratch := scratchRegs
  reserved := [.zero, .ra, .sp, .gp, .tp, .s0]

/-- The layout of one activation's frame on RISC-V. The save slot of a register is its position
in `saveOrder`. -/
abbrev Frame := Backend.Frame Reg

/-- What the frame layout needs of the convention. -/
def frameConv : Backend.FrameConv Reg :=
  { calleeSaved, argRegCount := argRegs.length, syscallSaves := saveOrder.length }

/-- The frame of a Lin function after register allocation. -/
def Frame.ofFn (fn : Lin.Fn (Loc Reg)) : Frame := Backend.Frame.layout frameConv fn

/-- No allocatable register is reserved or a scratch register of the selector. -/
theorem regConv_allocatable_free :
    ∀ r : Reg, regConv.allocatable.contains r →
      ¬ regConv.scratch.contains r ∧ ¬ regConv.reserved.contains r := by
  intro r; cases r <;> decide

/-- No register is both caller-saved and callee-saved. -/
theorem regConv_saved_apart :
    ∀ r : Reg, ¬ (regConv.callerSaved.contains r ∧ regConv.calleeSaved.contains r) := by
  intro r; cases r <;> decide

end Millipede.RV64
