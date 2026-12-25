module

public import Millipede.Target.RV32.Select
public import Millipede.Target.RV32.Asm
public import Millipede.Backend.Emit
public import Millipede.Backend.SelTarget

/-!
# RISC-V 32 as a target of selection

`target` is RISC-V 32 under the standard convention as `Backend.SelTarget` sees it: a call leaves
its return address in `ra` and keeps `s0` to `s11`, and the code of a function sits at an address
that is a multiple of four. `SelProof.lean` proves `target.SelectCorrect` from
`Backend.select_correct`.
-/

namespace Millipede.RV32

/-- The registers of a system call's number and arguments, as `ecall` reads them: the number of the
kernel's generic table in `a7` for the x86-64 number Lin names, and the arguments from `a0`. -/
@[expose] public def trapReady (state : MachState) (vals : List (BitVec 32)) : Prop :=
  ∃ number rest native,
    vals = number :: rest ∧
      Backend.genericCanonical native = some number.toNat ∧
      state.get .a7 = some (BitVec.ofNat 32 native) ∧
      linuxSyscallArity number.toNat = some rest.length ∧
      ∀ i (h : i < rest.length) (h' : i < syscallArgRegs.length),
        state.get syscallArgRegs[i] = some rest[i]

/-- RISC-V 32 under its standard convention, as the statement and the proof of selection see it. A
call leaves its return address in `ra`, and a call of the entry of a C function is one step of the
machine, which means what `cCallMeaning` gives. -/
public abbrev target : Backend.SelTarget where
  Reg := Reg
  Instr := Instr
  State := MachState
  Env := MachEnv
  oracle := (·.oracle)
  syscalls := (·.syscalls)
  executable := Backend.MachEnv.executable
  wordBits := 32
  cCall env addr := (env.cEntryAt addr (wordBits := 32)).map (cCallMeaning env.oracle)
  cHiddenAt env addr := (env.cEntryAt addr (wordBits := 32)).any (·.hiddenResult)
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
      .branch
        (fun state => do
          return cond.eval (← state.get lhs) (← state.get rhs))
        l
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

@[simp]
public theorem target_wordBits : target.wordBits = 32 :=
  rfl

@[simp]
public theorem target_wordBytes : target.wordBytes = 4 :=
  rfl

end Millipede.RV32
