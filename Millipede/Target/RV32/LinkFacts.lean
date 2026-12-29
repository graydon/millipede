module

public import Millipede.Link.Target
public import Millipede.Target.RV32.SelProof
public import Millipede.Target.RV32.Toolchain
public import Millipede.Target.RV.LinkFacts

/-!
# What the composition needs of RISC-V 32

`link_facts` proves `LinkTarget.Facts` for `RV32.link` via `RV.link_facts_of`.
-/

namespace Millipede.RV32

/-- RISC-V 32 link configuration matching `RV32.link`. -/
@[expose]
public def linkCfg : RV.LinkTargetSpec spec where
  name := "riscv32-linux"
  textLayout := textLayout
  reactorInstrs := reactorInstrs
  stubSteps := reactorSteps
  codeLength := codeLength
  entryCode := "RV32.reactorInstrs"
  start := startState

/-- A RISC-V 32 machine step starts from a running state and adds at most one event, which ends the
process exactly when the step does. -/
public theorem step_events {env : MachEnv} {state next : MachState}
    (stepped : step env state = some next) :
    state.exitStatus = none ∧
      ∃ events,
        next.world = state.world ++ events ∧ Link.StepEvents events next.exitStatus.isSome :=
  RV.step_events_of spec stepped

/-- `RV32.link` satisfies all `LinkTarget.Facts` required by composition. -/
public theorem link_facts : link.Facts :=
  RV.link_facts_of lawsSpec patterns linkCfg
    { codeLen := fun fn count instrs counted selected => by
        simp only [linkCfg, RV32.codeLength, RV.codeLengthWith] at counted
        have hsel : RV32.select fn = .ok instrs := selected
        simp only [hsel, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at counted
        exact Nat.le_of_eq counted
      machineWidth := rfl
      fnAlign := by simp [linkCfg, textLayout, RV.textLayoutWith] }

end Millipede.RV32
