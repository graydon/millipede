module

public import Millipede.Target.A64.Select
public import Millipede.Target.A64.Asm
public import Millipede.Target.A64.Sem
public import Millipede.Backend.SelTarget

/-!
# AArch64 as a target of selection

`target` is AArch64 under AAPCS64 as `Backend.SelTarget` sees it: a call leaves its return address
in `x30` and keeps `x19` to `x29`, and the code of a function sits at an address that is a multiple of
four. `SelProof.lean` proves `target.SelectCorrect` from `Backend.select_correct`.
-/

namespace Millipede.A64

/-- The registers of a system call's number and arguments, as `svc` reads them: the number of the
kernel's generic table in `x8` for the x86-64 number Lin names, and the arguments from `x0`. -/
@[expose]
public def trapReady (state : MachState) (vals : List (BitVec 64)) : Prop :=
  ∃ number rest native,
    vals = number :: rest ∧
      Backend.genericCanonical native = some number.toNat ∧
      state.regs .x8 = some (BitVec.ofNat 64 native) ∧
      linuxSyscallArity number.toNat = some rest.length ∧
      ∀ i (h : i < rest.length) (h' : i < syscallArgRegs.length),
        state.regs syscallArgRegs[i] = some rest[i]

/-- AArch64 under AAPCS64, as the statement and the proof of selection see it. A call leaves its
return address in `x30`, and a call of the entry of a C function is one step of the machine, which
means what `cCallMeaning` gives. -/
public abbrev target : Backend.SelTarget where
  Reg := Reg
  Instr := Instr
  State := MachState
  Env := MachEnv
  oracle := (·.oracle)
  syscalls := (·.syscalls)
  executable := Backend.MachEnv.executable
  cCall env addr := (env.cEntryAt addr).map (cCallMeaning env.oracle)
  cHiddenAt env addr := (env.cEntryAt addr).any (·.hiddenResult)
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

/-- The AArch64 target word width is 64 bits. -/
@[simp]
public theorem target_wordBits : target.wordBits = 64 :=
  rfl

/-- The AArch64 target word width is 8 bytes. -/
@[simp]
public theorem target_wordBytes : target.wordBytes = 8 :=
  rfl

end Millipede.A64
