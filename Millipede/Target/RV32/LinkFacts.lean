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

private theorem target_eq' : target = spec.target := by
  simp only [target, RV.TargetSpec.target, spec, RV.TargetSpec.kit, kit]
  rfl

/-- **A step adds at most one event, which ends the process exactly when the step does.** -/
public theorem step_events {env : MachEnv} {state next : MachState}
    (stepped : step env state = some next) :
    state.exitStatus = none ∧
      ∃ events,
        next.world = state.world ++ events ∧ Link.StepEvents events next.exitStatus.isSome :=
  RV.step_events_of (Or.inl rfl) MemWidth.bytes MemWidth.w4 4 decode stepped

/-- **RISC-V 32 gives the composition what it needs.** -/
public theorem link_facts : link.Facts :=
  RV.link_facts_of lawsSpec target_eq' patterns "riscv32-linux" textLayout reactorInstrs
    (fun _ => true) reactorStack reactorSteps codeLength
    "RV32.reactorInstrs"
    startState
    (fun fn count instrs counted selected => by
      simp only [RV32.codeLength, RV.codeLengthWith] at counted
      have hkit : spec.kit = kit := by
        simp only [RV.TargetSpec.kit, kit, spec]
        rfl
      have hsel : RV32.select fn = .ok instrs := by
        simpa [select] using (hkit ▸ selected)
      simp only [hsel, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at counted
      exact Nat.le_of_eq counted)
    rfl (by simp [textLayout, RV.textLayoutWith])

end Millipede.RV32
