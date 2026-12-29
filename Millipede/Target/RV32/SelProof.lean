module

public import Millipede.Target.RV32.SelLaws
public import Millipede.Target.RV32.SelPatternsEnter
public import Millipede.Target.RV.SelProof

/-!
# RISC-V 32 selection is correct

`select_correct` proves `RV32.SelectCorrect` via `RV.select_correct_of`.
-/

namespace Millipede.RV32

/-- Each piece of RISC-V 32 selection runs on the model as `Backend.SelTarget.Patterns` asks. -/
public theorem patterns : target.Patterns :=
  RV.patternsOf lawsSpec rol32_runs (fun _ _ _ => by simp [spec, rol32Code])

/-- Combined target laws and pattern soundness for RV32. -/
public theorem targetProof : target.TargetProof :=
  RV.targetProof_of lawsSpec rol32_runs (fun _ _ _ => by simp [spec, rol32Code])

/-- The patched bytes of a selected and assembled Lin function on RISC-V 32 realise its Lin meaning
whenever the symbols it calls realise theirs. -/
public theorem select_correct : target.SelectCorrect :=
  RV.select_correct_of lawsSpec patterns

end Millipede.RV32
