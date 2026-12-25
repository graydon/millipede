module

public import Millipede.Link.Target
public import Millipede.Target.RV64.SelProof
public import Millipede.Target.RV64.Toolchain
public import Millipede.Target.RV.LinkFacts

/-!
# What the composition needs of RISC-V 64

`link_facts` proves `LinkTarget.Facts` for `RV64.link` via `RV.link_facts_of`.
-/

namespace Millipede.RV64

private theorem target_eq' : target = spec.target := by
  simp only [target, RV.TargetSpec.target, spec, RV.TargetSpec.kit, kit]

/-- **A step adds at most one event, which ends the process exactly when the step does.** -/
public theorem step_events {env : MachEnv} {state next : MachState}
    (stepped : step env state = some next) :
    state.exitStatus = none ∧
      ∃ events,
        next.world = state.world ++ events ∧ Link.StepEvents events next.exitStatus.isSome :=
  RV.step_events_of (Or.inr rfl) Flat.Width.bytes Flat.Width.w8 8 decode stepped

/-- **RISC-V gives the composition what it needs.** -/
public theorem link_facts : link.Facts :=
  RV.link_facts_of lawsSpec target_eq' patterns "riscv64-linux" textLayout reactorInstrs
    (fun _ => true) reactorStack reactorSteps codeLength
    "RV64.reactorInstrs, run by Millipede.RV64.prologue_state, Millipede.RV64.reactor_enter and Millipede.RV64.reactorRun"
    startState
    (fun fn count instrs counted selected => by
      simp only [RV64.codeLength, RV.codeLengthWith] at counted
      have hsel : RV64.select fn = .ok instrs := by
        simpa [RV.TargetSpec.kit, kit, select, spec] using selected
      simp only [hsel, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at counted
      exact Nat.le_of_eq counted)
    rfl (by simp [textLayout, RV.textLayoutWith])

end Millipede.RV64
