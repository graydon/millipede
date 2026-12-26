module

public import Millipede.Compile.Syscall

/-!
# Linux system calls on a register machine

The model of a Linux system call made at a target's trap instruction, for a kernel that takes
the number in one register and the arguments in others. The call reads and writes memory as the
shared `SyscallSpec` says, the oracle answers it, and the kernel keeps every other register.

Every level down to Lin names a system call by its x86-64 number. AArch64 and RISC-V number their
calls by the kernel's generic table, `genericNumber`, and their models record the event under the
x86-64 number, which `genericCanonical` gives back.
-/

namespace Millipede.Backend

/-- The number of a system call in the kernel's generic table, which AArch64 and RISC-V Linux
use, for a call named by its x86-64 number. -/
@[expose] public def genericNumber : Nat → Option Nat
  | 0 => some 63
  | 1 => some 64
  | 3 => some 57
  | 8 => some 62
  | 17 => some 67
  | 18 => some 68
  | 41 => some 198
  | 42 => some 203
  | 44 => some 206
  | 49 => some 200
  | 50 => some 201
  | 60 => some 93
  | 112 => some 157
  | 217 => some 61
  | 231 => some 94
  | 292 => some 24
  | 318 => some 278
  | _ => none

/-- The x86-64 number of a system call of the kernel's generic table, which names it in an event. -/
@[expose] public def genericCanonical : Nat → Option Nat
  | 24 => some 292
  | 57 => some 3
  | 61 => some 217
  | 62 => some 8
  | 63 => some 0
  | 64 => some 1
  | 67 => some 17
  | 68 => some 18
  | 93 => some 60
  | 94 => some 231
  | 157 => some 112
  | 198 => some 41
  | 200 => some 49
  | 201 => some 50
  | 203 => some 42
  | 206 => some 44
  | 278 => some 318
  | _ => none

/-- How a target's kernel takes a system call: its number and argument registers and the x86-64
number of each of its numbers. This is data, one value per target. -/
public structure SyscallAbi (R : Type) where
  /-- the register that holds the number -/
  numberReg : R
  /-- the registers that hold the arguments, in order -/
  argRegs : List R
  /-- the x86-64 number of a call of this kernel's numbering -/
  canonical : Nat → Option Nat

/-- The machine as a system call sees it: registers, memory and world. This is data. -/
public structure SyscallMachine (R : Type) (wordBits : Nat := 64) where
  /-- each register's value, or `none` when it is undefined -/
  regs : R → Option (BitVec wordBits)
  /-- the memory -/
  mem : Memory
  /-- the events so far -/
  world : World

/-- What a system call leaves behind on the machine: the result word for the result register,
the memory and the world after it, and the exit status when it ends the process. This is data. -/
public structure SyscallEffect (wordBits : Nat := 64) where
  /-- the result word -/
  result : BitVec wordBits
  /-- the memory after the call -/
  mem : Memory
  /-- the world after the call -/
  world : World
  /-- the exit status, when the call ends the process -/
  exitStatus : Option Nat

/-- Make the system call `number`, by its x86-64 Linux number, with its argument words in the
registers `argRegs` of `machine`, in order, or `none` when the number is not modelled, a register
it reads is undefined or a buffer is not accessible. Linux takes it at the trap instruction, and
macOS and Windows at the entry of a function of the system's library or the program's runtime. -/
@[expose] public def performService {R : Type} {wordBits : Nat} (spec : SyscallSpec) (oracle : Oracle)
    (machine : SyscallMachine R wordBits) (argRegs : List R) (number : Nat) :
    Option (SyscallEffect wordBits) := do
  let arity ← linuxSyscallArity number
  let args ← (argRegs.take arity).mapM machine.regs
  let outcome ← spec.perform oracle machine.world machine.mem (BitVec.ofNat wordBits number :: args)
  let result ← outcome.results.head?
  let exitStatus : Option Nat :=
    if linuxSyscallExits number then some ((args.headD 0).toNat % 256) else none
  return { result, mem := outcome.mem, world := outcome.world, exitStatus }

/-- Make the Linux system call whose number and arguments the registers of `machine` hold, or `none`
when the number is not modelled, a register it reads is undefined or a buffer is not accessible. -/
@[expose] public def SyscallAbi.perform {R : Type} {wordBits : Nat} (abi : SyscallAbi R) (spec : SyscallSpec)
    (oracle : Oracle) (machine : SyscallMachine R wordBits) : Option (SyscallEffect wordBits) := do
  performService spec oracle machine abi.argRegs
      (← abi.canonical (← machine.regs abi.numberReg).toNat)

end Millipede.Backend
