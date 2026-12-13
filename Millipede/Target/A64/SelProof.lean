module

public import Millipede.Target.A64.SelLaws
public import Millipede.Target.A64.SelPatternsFrame
public import Millipede.Backend.SelCompose

/-!
# AArch64 selection is correct

`select_correct` proves `A64.SelectCorrect`: the patched bytes of a selected and assembled Lin
function, placed at an address aligned to four bytes in executable memory, realise its Lin meaning
on the AArch64 model, within the stack `target.stackNeed` gives, provided the symbols its calls
name realise theirs. It is `Backend.select_correct` for `target`, from `laws` and `patterns`,
which gathers the proofs of each piece of the selector on the model.
-/

@[expose] public section

namespace Millipede.A64

/-- **Each piece of AArch64 selection runs on the model** as `Backend.SelTarget.Patterns` asks. -/
theorem patterns : target.Patterns where
  moveTo_runs base size state dst src value body ok _ held :=
    moveTo_runs base size state dst src value body ok held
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

/-- **AArch64 selection is correct**: the patched bytes of a selected and assembled Lin function
realise its Lin meaning, provided the symbols it calls realise theirs. -/
theorem select_correct : target.SelectCorrect := Backend.select_correct target laws patterns

end Millipede.A64
