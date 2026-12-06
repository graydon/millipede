module

public import Millipede.Target.A64.Instr
public import Millipede.Compile.Syscall

/-!
# Linux system calls on AArch64

The model of the Linux system calls that the machine semantics in `Millipede.Target.A64.Sem`
makes at an `svc #0`. The number is in `x8` and the arguments are in `x0` to `x5`, as many as the
call takes. The call reads and writes memory as the shared `SyscallSpec` says, the oracle answers
it, and its result goes to `x0`. The kernel keeps every other register.

Core and every level down to Lin name a system call by its number on x86-64, so a trace means the
same on every target. AArch64 Linux numbers its calls differently, so the selector puts the
AArch64 number in `x8`, and the model records the event under the x86-64 number. Only `read`,
`write`, `exit` and `exit_group` are modelled, and any other number is stuck.
-/

@[expose] public section

namespace Millipede.A64

/-- The AArch64 Linux number of a system call named by its x86-64 number. -/
def linuxNumber : Nat → Option Nat
  | 0 => some 63
  | 1 => some 64
  | 60 => some 93
  | 231 => some 94
  | _ => none

/-- The x86-64 number of an AArch64 Linux system call, which names it in an event. -/
def canonicalNumber : Nat → Option Nat
  | 63 => some 0
  | 64 => some 1
  | 93 => some 60
  | 94 => some 231
  | _ => none

/-- The registers that carry the arguments of a Linux system call, in order. -/
def syscallArgRegs : List Reg := [.x0, .x1, .x2, .x3, .x4, .x5]

/-- What a system call leaves behind on the machine: the result word for `x0`, the memory and
the world after it, and the exit status when it ends the process. This is data. -/
structure SyscallEffect where
  /-- the result word, written to `x0` -/
  result : BitVec 64
  /-- the memory after the call -/
  mem : Memory
  /-- the world after the call -/
  world : World
  /-- the exit status, when the call ends the process -/
  exitStatus : Option Nat

/-- Make the Linux system call whose number and argument registers `reg` gives, or `none` when
the number is not modelled, a register it reads is undefined or a buffer is not accessible. -/
def linuxSyscall (spec : SyscallSpec) (oracle : Oracle) (world : World) (mem : Memory)
    (reg : Reg → Option (BitVec 64)) : Option SyscallEffect := do
  let number ← canonicalNumber (← reg .x8).toNat
  let arity ← linuxSyscallArity number
  let args ← (syscallArgRegs.take arity).mapM reg
  let outcome ← spec.perform oracle world mem (BitVec.ofNat 64 number :: args)
  let result ← outcome.results.head?
  let exitStatus : Option Nat :=
    if linuxSyscallExits number then some ((args.headD 0).toNat % 256) else none
  return { result, mem := outcome.mem, world := outcome.world, exitStatus }

end Millipede.A64
