module

public import Millipede.Target.X64.Instr
public import Millipede.Compile.Syscall

/-!
# Linux system calls on x86-64

The model of the Linux system calls that the machine makes at a `syscall` instruction. The number
is in `rax` and the arguments in `rdi`, `rsi`, `rdx`, `r10`, `r8` and `r9`. The call reads and
writes memory as the shared `SyscallSpec` says, and its result goes to `rax`. The kernel returns
with `rcx` holding the next instruction's address and `r11` the flags, which the model leaves
undefined. The calls modelled are those `linuxSyscallArity` lists.
-/

namespace Millipede.X64

/-- The registers that carry the arguments of a Linux system call, in order. -/
@[expose]
public def syscallArgRegs : List Reg :=
  [.rdi, .rsi, .rdx, .r10, .r8, .r9]

/-- The registers that selection moves a system call's number and arguments into at once: `rax`
and then those of `syscallArgRegs`, with `rcx` for the scratch register `r10`. -/
@[expose]
public def syscallStageRegs : List Reg :=
  [.rax, .rdi, .rsi, .rdx, .rcx, .r8, .r9]

/-- The registers that carry the first six argument words of a C function under the System V
convention, in order. They differ from a system call's in the fourth, which is `rcx`. -/
@[expose]
public def cArgRegs : List Reg :=
  [.rdi, .rsi, .rdx, .rcx, .r8, .r9]

/-- What a system call leaves behind on the machine: the result word for `rax`, the memory and
the world after it, and the exit status when it ends the process. This is data. -/
public structure SyscallEffect where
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
@[expose]
public def linuxSyscall (spec : SyscallSpec) (oracle : Oracle) (world : World) (mem : Memory)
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
