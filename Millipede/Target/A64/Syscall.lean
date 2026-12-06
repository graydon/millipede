module

public import Millipede.Target.A64.Instr
public import Millipede.Backend.LinuxSyscall

/-!
# Linux system calls on AArch64

The model of the Linux system calls that the machine semantics in `Millipede.Target.A64.Sem`
makes at an `svc #0`. The number is in `x8` and the arguments are in `x0` to `x5`, as many as the
call takes, and the result goes to `x0`. AArch64 Linux numbers its calls by the kernel's generic
table, so the model is the shared `Backend.SyscallAbi.perform` with the AArch64 registers, which
records the event under the x86-64 number.
-/

@[expose] public section

namespace Millipede.A64

/-- The registers that carry the arguments of a Linux system call, in order. -/
def syscallArgRegs : List Reg := [.x0, .x1, .x2, .x3, .x4, .x5]

/-- How AArch64 Linux takes a system call: the number in `x8`, numbered by the generic table, and
the arguments from `x0`. -/
def syscallAbi : Backend.SyscallAbi Reg :=
  { numberReg := .x8, argRegs := syscallArgRegs, canonical := Backend.genericCanonical }

/-- Make the Linux system call whose number and argument registers `reg` gives, or `none` when
the number is not modelled, a register it reads is undefined or a buffer is not accessible. -/
def linuxSyscall (spec : SyscallSpec) (oracle : Oracle) (world : World) (mem : Memory)
    (reg : Reg → Option (BitVec 64)) : Option Backend.SyscallEffect :=
  syscallAbi.perform spec oracle { regs := reg, mem, world }

end Millipede.A64
