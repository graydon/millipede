module

public import Millipede.Target.RV64.Toolchain
public import Millipede.Backend.SelTarget

/-!
# What RISC-V 64 selection achieves

`SelectCorrect.Statement` is the open claim, listed in `doc/claims/rv64.md`, that the code RISC-V
selection gives returns to its caller as its Lin function returns, stated as
`Backend.SelTarget.SelectCorrect` for `target`: an entry under the standard convention has
the return address in `ra`, and a call keeps `s0` to `s11`. Its evidence is the runs of compiled
programs on the model and under qemu.
-/

@[expose] public section

namespace Millipede.RV64

/-- The registers of a system call's number and arguments, as `ecall` reads them: the number of the
kernel's generic table in `a7` for the x86-64 number Lin names, and the arguments from `a0`. -/
def trapReady (state : MachState) (vals : List (BitVec 64)) : Prop :=
  ∃ number rest native, vals = number :: rest ∧
    Backend.genericCanonical native = some number.toNat ∧
    state.get .a7 = some (BitVec.ofNat 64 native) ∧
    linuxSyscallArity number.toNat = some rest.length ∧
    ∀ i (h : i < rest.length) (h' : i < syscallArgRegs.length),
      state.get syscallArgRegs[i] = some rest[i]

/-- RISC-V under its standard convention, as the statement and the proof of selection see it. A call leaves its
return address in `ra`, and a call of C is stuck. -/
def target : Backend.SelTarget where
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
  regs := MachState.get
  mem := (·.mem)
  undef _ _ := false
  world := (·.world)
  exitStatus := (·.exitStatus)
  exec state instr := execBasic state state.pc instr
  ctl
    | .label l => .label l
    | .j l => .jump l
    | .branch cond lhs rhs l =>
      .branch (fun state => do return cond.eval (← state.get lhs) (← state.get rhs)) l
    | .call _ | .ret | .ecall => .stop
    | _ => .plain
  sp := .sp
  fp := .s0
  retBytes := 0
  retAt state retAddr := state.get .ra = some retAddr ∧ retAddr &&& ~~~1 = retAddr
  trapReady := trapReady
  kit := kit
  codeAlign := 4
  assemble := assemble
  patch := Backend.patchedBytes

/-- **What RISC-V selection is to achieve**, an open claim: the patched bytes of a selected and
assembled Lin function realise its Lin meaning, provided the symbols it calls realise theirs. -/
def SelectCorrect.Statement : Prop := target.SelectCorrect

end Millipede.RV64
