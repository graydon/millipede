module

public import Millipede.Backend.Regs
public import Millipede.Target.X64.Frame

/-!
# The registers of x86-64 for register allocation

The System V convention on x86-64 passes the first six argument words in `rdi`, `rsi`, `rdx`,
`rcx`, `r8` and `r9` and returns up to two result words in `rax` and `rdx`. A call keeps `rbx`,
`rbp`, `rsp` and `r12` to `r15`, and may destroy every other general-purpose register.

The allocator may assign every register except `rsp`, `rbp`, `r10` and `r11`. The stack and frame
pointers hold the frame, and the selector keeps `r10` and `r11` as the scratch registers of its
patterns, so the selector refuses an allocation that assigns any of the four. A division or a
shift by a register needs `rax`, `rdx` or `rcx`, and the selector saves and restores them around
such a pattern, so they stay allocatable.

The argument registers come first in the order of preference, so a parameter can stay in the
register it arrives in, and the callee-saved registers come last, so a function that makes no
call saves none of them.
-/

@[expose] public section

namespace Millipede.X64

open Millipede.Backend (RegConv)

/-- The registers of x86-64 under the System V convention, as register allocation sees them. -/
def regConv : RegConv Reg where
  allocatable := [.rdi, .rsi, .rdx, .rcx, .r8, .r9, .rax, .rbx, .r12, .r13, .r14, .r15]
  calleeSaved := calleeSaved
  callerSaved := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]
  args := argRegs
  results := resultRegs
  scratch := scratchRegs
  reserved := [.rsp, .rbp]

/-- The allocatable registers are exactly the ones the frame model of the selector allows. -/
theorem regConv_allocatable :
    ∀ r : Reg, regConv.allocatable.contains r = allocatable.contains r := by
  intro r; cases r <;> decide

/-- No allocatable register is reserved or a scratch register of the selector. -/
theorem regConv_allocatable_free :
    ∀ r : Reg, regConv.allocatable.contains r →
      ¬ regConv.scratch.contains r ∧ ¬ regConv.reserved.contains r := by
  intro r; cases r <;> decide

/-- Every register is caller-saved, callee-saved or reserved, and none is both caller-saved and
callee-saved. -/
theorem regConv_saved_partition :
    ∀ r : Reg, (regConv.callerSaved.contains r || regConv.calleeSaved.contains r ||
      regConv.reserved.contains r) ∧
      ¬ (regConv.callerSaved.contains r ∧ regConv.calleeSaved.contains r) := by
  intro r; cases r <;> decide

end Millipede.X64
