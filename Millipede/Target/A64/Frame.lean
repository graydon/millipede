module

public import Millipede.Target.A64.Instr
public import Millipede.Backend.Frame
public import Millipede.Backend.Regs

/-!
# The AArch64 convention and frame model

The procedure call standard of AArch64, AAPCS64, passes the first eight argument words in `x0` to
`x7` and the rest on the stack, from the stack pointer up at the call, and returns up to two
result words in `x0` and `x1`. A call keeps `x19` to `x28`, the frame pointer `x29` and `sp`, and
may destroy every other register; `bl` writes the return address to `x30`. The stack pointer is a
multiple of 16 at every call, and Linux faults an access through a misaligned `sp`.

The frame of one activation is the generic layout of `Backend.Frame`. The prologue pushes the
record of the caller's `x29` and the return address in `x30`, points `x29` at it, and then
reserves the rest of the frame at once, the callee-saved registers the function writes at its
top, so `sp` stays a multiple of 16 throughout.

The allocator may assign `x0` to `x15` and `x19` to `x28`. The selector keeps `x16` and `x17`,
which the standard reserves for code between a call and its callee, as the scratch registers of
its patterns, and `x30` as a third within one pattern, since the frame record saves it. `x18` is
the platform register, which the allocator leaves alone.
-/

@[expose] public section

namespace Millipede.A64

open Millipede.Lin (Loc)

/-- The registers of AArch64 under AAPCS64, as register allocation and the selector see them. The
allocatable registers list the argument registers first, so a parameter can stay where it
arrives, and the callee-saved registers last, so a function that makes no call saves none. -/
def regConv : Backend.RegConv Reg where
  allocatable := [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14,
    .x15, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28]
  calleeSaved := [.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28]
  callerSaved := [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14,
    .x15, .x16, .x17, .x18, .x30]
  args := [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7]
  results := [.x0, .x1]
  scratch := [.x16, .x17]
  reserved := [.sp, .x29, .x30, .x18]

/-- The registers a system call pattern writes and so keeps in save slots: the argument registers
of a system call and `x8`, which holds its number. -/
def saveOrder : List Reg := [.x0, .x1, .x2, .x3, .x4, .x5, .x8]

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

end Millipede.A64
