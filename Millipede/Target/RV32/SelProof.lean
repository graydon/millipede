module

public import Millipede.Target.RV32.SelLaws
public import Millipede.Target.RV32.SelPatternsEnter
public import Millipede.Backend.SelCompose

/-!
# RISC-V 32 selection is correct

`select_correct` proves `RV32.SelectCorrect`: the patched bytes of a selected and assembled Lin
function, placed at an address aligned to four bytes in executable memory, realise its Lin meaning
on the RISC-V 32 model, within the stack `target.stackNeed` gives, provided the symbols its calls
name realise theirs. It is `Backend.select_correct` for `target`, from `laws` and `patterns`,
which gathers the proofs of each piece of the selector on the model.
-/

namespace Millipede.RV32

/-- **Each piece of RISC-V 32 selection runs on the model** as `Backend.SelTarget.Patterns` asks. -/
public theorem patterns : target.Patterns where
  moveTo_runs := moveTo_runs
  moveTo_noLabels := moveTo_noLabels
  bin_runs ctx pc base state dst op lhs rhs x y hin hdst hlhs hrhs hx hy hkept hneeds _ :=
    bin_runs ctx pc base state dst op lhs rhs x y hin hdst hlhs hrhs hx hy hkept hneeds
  bin_labels := bin_labels
  frameAddr_runs := frameAddr_runs
  load_runs := load_runs
  store_runs := store_runs
  -- the target has no indexed addressing, so selection refuses indexed accesses
  loadIdx_runs _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := by cases h
  storeIdx_runs _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := by cases h
  idx_noLabels _ := ⟨fun _ _ _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ _ _ h => (by cases h)⟩
  jnz_runs := jnz_runs
  jcmp_runs := jcmp_runs
  pieces_noLabels := pieces_noLabels
  enter_runs := enter_runs
  leave_runs := leave_runs
  ret_step := ret_step
  call_step := call_step
  ccall_step := ccall_step
  hccall_step := hccall_step
  setup_runs := setup_runs
  trap_step := trap_step

/-- **RISC-V 32 selection is correct**: the patched bytes of a selected and assembled Lin function
realise its Lin meaning, provided the symbols it calls realise theirs. -/
public theorem select_correct : target.SelectCorrect :=
  Backend.select_correct target laws patterns

end Millipede.RV32
