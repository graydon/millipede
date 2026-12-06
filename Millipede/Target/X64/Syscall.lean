module

public import Millipede.Target.X64.Instr
public import Millipede.Compile.Syscall

/-!
# Linux system calls on x86-64

The model of the Linux system calls that the machine semantics in `Millipede.Target.X64.Sem`
makes at a `syscall` instruction. The number is in `rax` and the arguments are in `rdi`, `rsi`,
`rdx`, `r10`, `r8` and `r9`, as many as the call takes. The call reads and writes memory as the
shared `SyscallSpec` says, the oracle answers it, and its result goes to `rax`. The kernel
returns with `rcx` holding the address of the next instruction and `r11` holding the flags, and
the model leaves `r11` undefined, because it does not model every flag.

Only `read`, `write`, `exit` and `exit_group` are modelled, and any other number is stuck. `exit`
and `exit_group` record their event and end the run with the low byte of their argument as the
status.
-/

@[expose] public section

namespace Millipede.X64

/-- The registers that carry the arguments of a Linux system call, in order. -/
def syscallArgRegs : List Reg := [.rdi, .rsi, .rdx, .r10, .r8, .r9]

/-- The registers that carry the first six argument words of a C function under the System V
convention, in order. They differ from a system call's in the fourth, which is `rcx`. -/
def cArgRegs : List Reg := [.rdi, .rsi, .rdx, .rcx, .r8, .r9]

/-- The number of argument words of each modelled Linux system call. -/
def linuxSyscallArity : Nat → Option Nat
  | 0 => some 3
  | 1 => some 3
  | 60 => some 1
  | 231 => some 1
  | _ => none

/-- Whether a system call ends the process. -/
def linuxSyscallExits (number : Nat) : Bool := number = 60 || number = 231

/-- What a system call leaves behind on the machine: the result word for `rax`, the memory and
the world after it, and the exit status when it ends the process. This is data. -/
structure SyscallEffect where
  /-- the result word, written to `rax` -/
  result : BitVec 64
  /-- the memory after the call -/
  mem : Memory
  /-- the world after the call -/
  world : World
  /-- the exit status, when the call ends the process -/
  exitStatus : Option Nat
  /-- the argument words after the number -/
  args : List Nat
  /-- the buffers the call read and wrote -/
  buffers : SyscallBuffers

/-- Make the Linux system call whose number and argument registers `reg` gives, or `none` when
the number is not modelled, a register it reads is undefined or a buffer is not accessible. -/
def linuxSyscall (spec : SyscallSpec) (oracle : Oracle) (world : World) (mem : Memory)
    (reg : Reg → Option (BitVec 64)) : Option SyscallEffect := do
  let number ← reg .rax
  let arity ← linuxSyscallArity number.toNat
  let args ← (syscallArgRegs.take arity).mapM reg
  let outcome ← spec.perform oracle world mem (number :: args)
  let result ← outcome.results.head?
  let exitStatus : Option Nat :=
    if linuxSyscallExits number.toNat then some ((args.headD 0).toNat % 256) else none
  return { result, mem := outcome.mem, world := outcome.world, exitStatus,
           args := args.map (·.toNat), buffers := spec.buffers number.toNat (args.map (·.toNat)) }

end Millipede.X64
