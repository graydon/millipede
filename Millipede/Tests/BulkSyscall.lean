module

public import Millipede.Backend.Os
public import Millipede.Target.X64.Kit
meta import Millipede.Backend.Os
meta import Millipede.Target.X64.Kit

/-!
# The system calls that move buffers

`SyscallSpec.linuxAgrees` accepts a system call's signature exactly when its byte slices are the
buffers `linuxBufferSlots` lists for the call's number, each exclusive where the call writes it.
The guards accept `read` with an exclusive slice, `write`, `bind` and `sendto` with shared ones,
and `close` and `exit` with none, and refuse `read` with a shared slice, `write` with an exclusive
one, `sendto` with its address before its data, and a slice passed to `exit` or to a call the
table does not list. Making `linuxAgrees` accept any signature of a listed call fails the guards
of refusal.

x86-64 passes a system call's fourth argument in the scratch register `r10`, which a parallel
move refuses. The guards select the setup of `sendto` with its six arguments in the registers of
the C convention, which must succeed and end with the copy from `rcx` into `r10`. Selecting the
setup as one parallel move into `r10` makes the first guard fail.
-/

@[expose] public section

namespace Millipede.Tests.BulkSyscall

open Millipede.Core

/-- A word, a shared byte slice and an exclusive one. -/
def word : Ty := .scalar .u64
def shared : Ty := .slice false (.scalar .u8)
def exclusive : Ty := .slice true (.scalar .u8)

/-- Whether the signature with parameters `params` agrees with the model of system call
`number` at the width of 64 bits. -/
def agrees (number : Nat) (params : List Ty) : Bool :=
  SyscallSpec.linuxAgrees .w64 number { params, result := .scalar .usize }

#guard agrees 0 [word, exclusive]
#guard agrees 1 [word, shared]
#guard agrees 49 [word, shared]
#guard agrees 44 [word, shared, word, shared]
#guard agrees 3 [word]
#guard agrees 60 [word]
#guard !agrees 0 [word, shared]
#guard !agrees 1 [word, exclusive]
#guard !agrees 44 [word, word, shared, shared]
#guard !agrees 60 [shared]
#guard !agrees 257 [word, shared, word, word]

open Millipede.X64 Millipede.X64.Sel
open Millipede.Lin (Loc)

/-- A function that makes the system call `sendto` with its six arguments where it receives them,
in the argument registers of the C convention. -/
def send : Lin.Fn (Loc Reg) :=
  { name := "send", params := [.reg .rdi, .reg .rsi, .reg .rdx, .reg .rcx, .reg .r8, .reg .r9],
    results := 1, dataBytes := 0, stackSlots := 0,
    code := [.syscall [.imm 44, .loc (.reg .rdi), .loc (.reg .rsi), .loc (.reg .rdx),
      .loc (.reg .rcx), .loc (.reg .r8), .loc (.reg .r9)] (.reg .rax), .ret [.loc (.reg .rax)]] }

/-- The sources of the system call of `send`. -/
def sendArgs : List Src :=
  [.imm 44, .loc (.reg .rdi), .loc (.reg .rsi), .loc (.reg .rdx), .loc (.reg .rcx),
    .loc (.reg .r8), .loc (.reg .r9)]

#guard match syscallSetup (kit.ctxOf send) sendArgs with
  | .ok code => code.getLast? == some (.movRR .r10 .rcx)
  | .error _ => false

end Millipede.Tests.BulkSyscall
