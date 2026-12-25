module

public import Millipede.Target.RV32.SelLaws
public import Millipede.Target.RV32.SelPatternsEnter
public import Millipede.Target.RV.SelProof

/-!
# RISC-V 32 selection is correct

`select_correct` proves `RV32.SelectCorrect` via `RV.select_correct_of`.
-/

namespace Millipede.RV32

private theorem target_eq' : target = spec.target := by
  simp only [target, RV.TargetSpec.target, spec, RV.TargetSpec.kit, kit]
  rfl

/-- **Each piece of RISC-V 32 selection runs on the model** as `Backend.SelTarget.Patterns` asks. -/
public theorem patterns : target.Patterns :=
  RV.patternsOf lawsSpec target_eq'
    (fun hx hy h0 hsp ht5 _ ht4r => RV.rol32_runs_32 spec rfl hx hy h0 hsp ht5 ht4r)
    (fun _ _ _ => by simp [spec, rol32Code])

/-- **RISC-V 32 selection is correct**: the patched bytes of a selected and assembled Lin function
realise its Lin meaning, provided the symbols it calls realise theirs. -/
public theorem select_correct : target.SelectCorrect :=
  RV.select_correct_of lawsSpec target_eq' patterns

end Millipede.RV32
