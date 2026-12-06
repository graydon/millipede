module

public import Millipede.Target.A64.Toolchain
public import Millipede.Backend.SelectClaim

/-!
# What AArch64 selection achieves

`SelectCorrect.Statement` is the open claim, listed in `doc/claims/a64.md`, that the code AArch64
selection gives returns to its caller as its Lin function returns, stated as
`Backend.ClaimTarget.SelectCorrect` for `claimTarget`: an entry under AAPCS64 has the return
address in `x30`, and a call keeps `x19` to `x29`. Its evidence is the runs of compiled programs
on the model and under qemu.
-/

@[expose] public section

namespace Millipede.A64

/-- AArch64 under AAPCS64, as the statement of selection sees it. -/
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
  link := .x30
  fp := .x29
  regConv := regConv
  frameOf := Frame.ofFn
  select := select
  assemble := assemble

/-- **What AArch64 selection is to achieve**, an open claim: when `select` accepts a Lin function
and the assembler assembles its instructions, the bytes patched for a placement and placed in
executable memory realise the function's Lin meaning, provided the symbols its `bl` instructions
name realise theirs. -/
def SelectCorrect.Statement : Prop := claimTarget.SelectCorrect

end Millipede.A64
