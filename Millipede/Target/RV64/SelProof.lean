module

public import Millipede.Target.RV64.SelLaws
public import Millipede.Target.RV64.SelPatternsEnter
public import Millipede.Backend.SelCompose

/-!
# RISC-V selection is correct

`select_correct` proves `RV64.SelectCorrect`: the patched bytes of a selected and assembled Lin
function, placed at an address aligned to four bytes in executable memory, realise its Lin meaning
on the RISC-V model, within the stack `target.stackNeed` gives, provided the symbols its calls
name realise theirs. It is `Backend.select_correct` for `target`, from `laws` and `patterns`,
which gathers the proofs of each piece of the selector on the model.
-/

@[expose] public section

namespace Millipede.RV64

/-- **Each piece of RISC-V selection runs on the model** as `Backend.SelTarget.Patterns` asks. -/
theorem patterns : target.Patterns where
  moveTo_runs := moveTo_runs
  moveTo_noLabels := moveTo_noLabels
  bin_runs := bin_runs
  bin_labels := bin_labels
  frameAddr_runs := frameAddr_runs
  load_runs := load_runs
  store_runs := store_runs
  jnz_runs := jnz_runs
  jcmp_runs := jcmp_runs
  pieces_noLabels := pieces_noLabels
  enter_runs := enter_runs
  leave_runs := leave_runs
  ret_step := ret_step
  call_step := call_step
  ccall_step env placement instrs asm state i sym callee sp meaning args linMem hidden outcome placed
      hget hpc hrun hsym hc _ :=
    ccall_step env placement instrs asm state i sym callee sp meaning args linMem hidden outcome placed
      hget hpc hrun hsym hc
  hidden_cCall _ _ h := Backend.isSome_map_of_any h
  hccall_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk := by cases hk
  setup_runs := setup_runs
  trap_step := trap_step

/-- **RISC-V selection is correct**: the patched bytes of a selected and assembled Lin function
realise its Lin meaning, provided the symbols it calls realise theirs. -/
theorem select_correct : target.SelectCorrect := Backend.select_correct target laws patterns

end Millipede.RV64
