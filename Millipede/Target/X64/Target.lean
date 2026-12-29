module

public import Millipede.Target.X64.Kit
public import Millipede.Target.X64.SelectCorrect
public import Millipede.Backend.SelTarget

/-!
# x86-64 as a target of selection

`target` is x86-64 under the System V convention as `Backend.SelTarget` sees it. A call pushes its
return address, so the stack pointer at entry is eight bytes below the caller's, and a return pops
it. A call of the entry of a C function is one step of the machine, which means what
`cCallMeaning` gives.
-/

namespace Millipede.X64

/-- The registers of a system call's number and arguments, as `syscall` reads them: the number in
`rax` and the arguments in `rdi`, `rsi`, `rdx`, `r10`, `r8` and `r9`, as many as the call takes. -/
@[expose]
public def trapReady (state : MachState) (vals : List (BitVec 64)) : Prop :=
  ∃ number rest,
    vals = number :: rest ∧
      linuxSyscallArity number.toNat = some rest.length ∧
      state.regs .rax = some number ∧
      ∀ i (h : i < rest.length) (h' : i < syscallArgRegs.length),
        state.regs syscallArgRegs[i] = some rest[i]

/-- How an instruction moves control on its own: labels, jumps and conditional jumps as such, and
calls, returns and system calls only on the machine. -/
@[expose]
public def ctlOf : Instr → Backend.Ctl MachState
  | .label l => .label l
  | .jmp l => .jump l
  | .jcc cond l => .branch (fun state => cond.eval state.flags) l
  | .call _ | .ret | .syscall | .leaSym _ _ _ => .stop
  | _ => .plain

/-- x86-64 under the System V convention, as the statement and the proof of selection see it. -/
@[expose]
public def target : Backend.SelTarget where
  Reg := Reg
  Instr := Instr
  State := MachState
  Env := MachEnv
  oracle := (·.oracle)
  syscalls := (·.syscalls)
  executable := executable
  cCall env addr := (cEntryAt env addr).map (cCallMeaning env.oracle)
  cHiddenAt env addr := (cEntryAt env addr).any (·.hiddenResult)
  step := step
  pc := (·.rip)
  withPc state rip := { state with rip }
  regs := (·.regs)
  mem := (·.mem)
  undef := (·.undef)
  world := (·.world)
  exitStatus := (·.exitStatus)
  exec state instr := execPlain state state.rip instr
  ctl := ctlOf
  sp := .rsp
  fp := .rbp
  retBytes := 8
  retAt state retAddr := state.load 8 (Sel.slotMem 0) = some retAddr
  trapReady := trapReady
  kit := Sel.kit
  codeAlign := 1
  assemble := assemble
  patch := patchedBytes

end Millipede.X64
