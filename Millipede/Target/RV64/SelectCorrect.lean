module

public import Millipede.Target.RV64.Toolchain
public import Millipede.Backend.SelectClaim

/-!
# What RISC-V 64 selection achieves

`SelectCorrect.Statement` is the open claim, listed in `doc/claims/rv64.md`, that the code RISC-V
selection gives returns to its caller as its Lin function returns, stated as
`Backend.ClaimTarget.SelectCorrect` for `claimTarget`: an entry under the standard convention has
the return address in `ra`, and a call keeps `s0` to `s11`. Its evidence is the runs of compiled
programs on the model and under qemu.
-/

@[expose] public section

namespace Millipede.RV64

/-- RISC-V under its standard convention, as the statement of selection sees it. -/
def claimTarget : Backend.ClaimTarget where
  Reg := Reg
  State := MachState
  Instr := Instr
  step := step
  pc := (·.pc)
  exitStatus := (·.exitStatus)
  regs := (·.regs)
  mem := (·.mem)
  world := (·.world)
  stackWord state offset := state.load .w8 .sp offset
  sp := .sp
  link := .ra
  fp := .s0
  regConv := regConv
  frameOf := Frame.ofFn
  select := select
  assemble := assemble

/-- **What RISC-V selection is to achieve**, an open claim: when `select` accepts a Lin function
and the assembler assembles its instructions, the bytes patched for a placement and placed in
executable memory realise the function's Lin meaning, provided the symbols its calls name realise
theirs. -/
def SelectCorrect.Statement : Prop := claimTarget.SelectCorrect

end Millipede.RV64
