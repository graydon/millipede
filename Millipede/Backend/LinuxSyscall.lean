module

public import Millipede.Compile.Syscall

/-!
# Linux system calls on a register machine

The model of a Linux system call that the machine semantics of a target makes at its trap
instruction, written once for every target whose kernel takes the number in one register and
the arguments in others. The call reads its number and as many argument registers as it takes,
reads and writes memory as the shared `SyscallSpec` says, the oracle answers it, and its result
goes back to the target's result register. The kernel keeps every other register.

Core and every level down to Lin name a system call by its number on x86-64, so a trace means the
same on every target. AArch64 and RISC-V Linux number their calls by the kernel's generic table,
`genericNumber`, so their selectors put the generic number in the number register, and their
models record the event under the x86-64 number, which `genericCanonical` gives back. Only
`read`, `write`, `exit` and `exit_group` are modelled, and any other number is stuck.
-/

@[expose] public section

namespace Millipede.Backend

/-- The number of a system call in the kernel's generic table, which AArch64 and RISC-V Linux
use, for a call named by its x86-64 number. -/
def genericNumber : Nat → Option Nat
  | 0 => some 63
  | 1 => some 64
  | 60 => some 93
  | 231 => some 94
  | _ => none

/-- The x86-64 number of a system call of the kernel's generic table, which names it in an
event. -/
def genericCanonical : Nat → Option Nat
  | 63 => some 0
  | 64 => some 1
  | 93 => some 60
  | 94 => some 231
  | _ => none

/-- How a target's kernel takes a system call: the register that holds its number, the registers
that hold its arguments in order, and the x86-64 number of each of its own numbers. This is data,
one value per target. -/
structure SyscallAbi (R : Type) where
  /-- the register that holds the number -/
  numberReg : R
  /-- the registers that hold the arguments, in order -/
  argRegs : List R
  /-- the x86-64 number of a call of this kernel's numbering -/
  canonical : Nat → Option Nat

/-- The machine as a system call sees it: the registers, each `none` when undefined, the memory
and the world. This is data. -/
structure SyscallMachine (R : Type) where
  /-- each register's value, or `none` when it is undefined -/
  regs : R → Option (BitVec 64)
  /-- the memory -/
  mem : Memory
  /-- the events so far -/
  world : World

/-- What a system call leaves behind on the machine: the result word for the result register,
the memory and the world after it, and the exit status when it ends the process. This is data. -/
structure SyscallEffect where
  /-- the result word -/
  result : BitVec 64
  /-- the memory after the call -/
  mem : Memory
  /-- the world after the call -/
  world : World
  /-- the exit status, when the call ends the process -/
  exitStatus : Option Nat

/-- Make the Linux system call whose number and arguments the registers of `machine` hold, or
`none` when the number is not modelled, a register it reads is undefined or a buffer is not
accessible. -/
def SyscallAbi.perform {R : Type} (abi : SyscallAbi R) (spec : SyscallSpec) (oracle : Oracle)
    (machine : SyscallMachine R) : Option SyscallEffect := do
  let number ← abi.canonical (← machine.regs abi.numberReg).toNat
  let arity ← linuxSyscallArity number
  let args ← (abi.argRegs.take arity).mapM machine.regs
  let outcome ← spec.perform oracle machine.world machine.mem (BitVec.ofNat 64 number :: args)
  let result ← outcome.results.head?
  let exitStatus : Option Nat :=
    if linuxSyscallExits number then some ((args.headD 0).toNat % 256) else none
  return { result, mem := outcome.mem, world := outcome.world, exitStatus }

end Millipede.Backend
