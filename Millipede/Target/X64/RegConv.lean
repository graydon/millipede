module

public import Millipede.Backend.Regs
public import Millipede.Target.X64.Frame

/-!
# The registers of x86-64 for register allocation

The System V convention on x86-64 passes the first six argument words in `rdi`, `rsi`, `rdx`,
`rcx`, `r8` and `r9` and returns up to two result words in `rax` and `rdx`. A call keeps `rbx`,
`rbp`, `rsp` and `r12` to `r15`, and may destroy every other general-purpose register.

The allocator may assign every register except `rsp`, `rbp` and the selector's scratch registers
`r10` and `r11`. A division or a shift by a register needs `rax`, `rdx` or `rcx`, which the
selector saves around the pattern, so they stay allocatable. The argument registers come first in
the order of preference and the callee-saved registers last.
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

/-- The allocatable registers are the ones the selector's frame model allows, none of them is
reserved or a scratch register, every register is caller-saved, callee-saved or reserved, and
none is both caller-saved and callee-saved. -/
theorem regConv_ok (r : Reg) :
    regConv.allocatable.contains r = allocatable.contains r ∧
      (regConv.allocatable.contains r →
        ¬ regConv.scratch.contains r ∧ ¬ regConv.reserved.contains r) ∧
      (regConv.callerSaved.contains r || regConv.calleeSaved.contains r ||
        regConv.reserved.contains r) ∧
      ¬ (regConv.callerSaved.contains r ∧ regConv.calleeSaved.contains r) := by
  cases r <;> decide

end Millipede.X64
