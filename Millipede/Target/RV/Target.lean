module

public import Millipede.Target.RV.Select
public import Millipede.Target.RV.Asm
public import Millipede.Backend.Emit
public import Millipede.Backend.SelTarget

/-!
# Shared RISC-V selection target

`trapReady` and `targetWith` for RV32 and RV64.
-/

namespace Millipede.RV

/-- The registers of a system call's number and arguments, as `ecall` reads them: the number of the
kernel's generic table in `a7` for the x86-64 number Lin names, and the arguments from `a0`. -/
@[expose] public def trapReady {xlen : Nat} (state : MachState xlen) (vals : List (BitVec xlen)) :
    Prop :=
  ∃ number rest native,
    vals = number :: rest ∧
      Backend.genericCanonical native = some number.toNat ∧
      state.get .a7 = some (BitVec.ofNat xlen native) ∧
      linuxSyscallArity number.toNat = some rest.length ∧
      ∀ i (h : i < rest.length) (h' : i < syscallArgRegs.length),
        state.get syscallArgRegs[i] = some rest[i]

/-- RISC-V under its standard convention, parameterized by XLEN and target-specific encoding
parameters. -/
public abbrev targetWith {W : Type} (xlen : Nat) (wordWidth : W) (wordBytes : Nat)
    (wBytes : W → Nat) (decodeBytes : List UInt8 → Option (MachInstr W))
    (assemble : List (Instr W) → Except String Backend.AsmOut)
    (kit : Backend.SelKit Reg (Instr W)) : Backend.SelTarget where
  Reg := Reg
  Instr := Instr W
  State := MachState xlen
  Env := MachEnv
  oracle := (·.oracle)
  syscalls := (·.syscalls)
  executable := Backend.MachEnv.executable
  wordBits := xlen
  cCall env addr := (env.cEntryAt addr (wordBits := xlen)).map (cCallMeaning env.oracle)
  cHiddenAt env addr := (env.cEntryAt addr (wordBits := xlen)).any (·.hiddenResult)
  step := step xlen wBytes wordWidth wordBytes decodeBytes
  pc := (·.pc)
  withPc state pc := { state with pc }
  regs := MachState.get
  mem := (·.mem)
  undef _ _ := false
  world := (·.world)
  exitStatus := (·.exitStatus)
  exec state instr := execBasic xlen wBytes state state.pc instr
  ctl
    | .label l => .label l
    | .j l => .jump l
    | .branch cond lhs rhs l =>
      .branch
        (fun state => do
          return Cond.eval xlen cond (← state.get lhs) (← state.get rhs))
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

end Millipede.RV
