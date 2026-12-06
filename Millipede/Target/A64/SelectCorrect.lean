module

public import Millipede.Target.A64.Toolchain
public import Millipede.Backend.SelTarget

/-!
# What AArch64 selection achieves

`SelectCorrect.Statement` is the open claim, listed in `doc/claims/a64.md`, that the code AArch64
selection gives returns to its caller as its Lin function returns, stated as
`Backend.SelTarget.SelectCorrect` for `target`: an entry under AAPCS64 has the return
address in `x30`, and a call keeps `x19` to `x29`. Its evidence is the runs of compiled programs
on the model and under qemu.
-/

@[expose] public section

namespace Millipede.A64

/-- The registers of a system call's number and arguments, as `svc` reads them: the number of the
kernel's generic table in `x8` for the x86-64 number Lin names, and the arguments from `x0`. -/
def trapReady (state : MachState) (vals : List (BitVec 64)) : Prop :=
  ∃ number rest native, vals = number :: rest ∧
    Backend.genericCanonical native = some number.toNat ∧
    state.regs .x8 = some (BitVec.ofNat 64 native) ∧
    linuxSyscallArity number.toNat = some rest.length ∧
    ∀ i (h : i < rest.length) (h' : i < syscallArgRegs.length),
      state.regs syscallArgRegs[i] = some rest[i]

/-- AArch64 under AAPCS64, as the statement and the proof of selection see it. A call leaves its
return address in `x30`, and a call of C is stuck. -/
abbrev target : Backend.SelTarget where
  Reg := Reg
  Instr := Instr
  State := MachState
  Env := MachEnv
  oracle := (·.oracle)
  syscalls := (·.syscalls)
  executable := Backend.MachEnv.executable
  cCall _ _ := none
  step := step
  pc := (·.pc)
  withPc state pc := { state with pc }
  regs := (·.regs)
  mem := (·.mem)
  undef _ _ := false
  world := (·.world)
  exitStatus := (·.exitStatus)
  exec state instr := execBasic state state.pc instr
  ctl
    | .label l => .label l
    | .b l => .jump l
    | .bcond cond l => .branch (fun state => cond.eval state.flags) l
    | .bl _ | .ret | .svc => .stop
    | _ => .plain
  sp := .sp
  fp := .x29
  retBytes := 0
  retAt state retAddr := state.regs .x30 = some retAddr
  trapReady := trapReady
  kit := kit
  codeAlign := 4
  assemble := assemble
  patch := Backend.patchedBytes

/-- **What AArch64 selection is to achieve**, an open claim: the patched bytes of a selected and
assembled Lin function realise its Lin meaning, provided the symbols it calls realise theirs. -/
def SelectCorrect.Statement : Prop := target.SelectCorrect

end Millipede.A64
