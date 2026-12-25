module

public import Millipede.Target.RV.SelLaws
public import Millipede.Target.RV.SelPatternsEnter
public import Millipede.Backend.SelCompose

/-!
# Shared RISC-V selection correctness

`patternsOf` and `select_correct_of` package `Backend.SelTarget.Patterns` and
`Backend.SelTarget.SelectCorrect` once for any `LawsSpec spec`.
-/

namespace Millipede.RV

/-- **Each piece of RISC-V selection runs on the model** as `Backend.SelTarget.Patterns` asks. -/
public theorem patternsOf {W : Type} [Repr W] {xlen : Nat} {spec : TargetSpec W xlen}
    (ls : LawsSpec spec) {t : Backend.SelTarget} (ht : t = spec.target)
    (hrol32 :
      ∀ {state : MachState xlen} {dst lhs rhs : Reg} {x y : BitVec xlen},
        state.get lhs = some x → state.get rhs = some y → dst ≠ .zero → dst ≠ .sp →
          rhs ≠ .t5 → lhs ≠ .t4 → rhs ≠ .t4 →
          ∃ next,
            Runs spec (spec.rol32Code dst lhs rhs) [.t4, .t5, .t6, dst] [] state next ∧
              next.get dst = some (Flat.BinOp.eval .rol32 x y))
    (hrol32NoLabel : ∀ target lhs rhs, NoLabel (spec.rol32Code target lhs rhs)) :
    t.Patterns := by
  subst ht
  exact
    { moveTo_runs := moveTo_runs spec
      moveTo_noLabels := moveTo_noLabels spec
      bin_runs := fun ctx pc base state dst op lhs rhs x y hin hdst hlhs hrhs hx hy hkept hneeds _ =>
        bin_runs spec hrol32 ctx pc base state dst op lhs rhs x y hin hdst hlhs hrhs hx hy hkept hneeds
      bin_labels := bin_labels spec hrol32NoLabel
      frameAddr_runs := frameAddr_runs spec
      load_runs := load_runs spec
      store_runs := store_runs spec
      loadIdx_runs := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h
      storeIdx_runs := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h
      idx_noLabels := fun _ =>
        ⟨fun _ _ _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ _ _ h => (by cases h)⟩
      jnz_runs := jnz_runs spec
      jcmp_runs := jcmp_runs spec
      pieces_noLabels := pieces_noLabels spec
      enter_runs := enter_runs spec
      leave_runs := leave_runs spec
      ret_step := ret_step ls
      call_step := call_step ls
      ccall_step := ccall_step ls
      hccall_step := hccall_step ls
      setup_runs := setup_runs spec
      trap_step := trap_step ls }

/-- **RISC-V selection is correct**: the patched bytes of a selected and assembled Lin function
realise its Lin meaning, provided the symbols it calls realise theirs. -/
public theorem select_correct_of {W : Type} [Repr W] {xlen : Nat} {spec : TargetSpec W xlen}
    (ls : LawsSpec spec) {t : Backend.SelTarget} (ht : t = spec.target) (pat : t.Patterns) :
    t.SelectCorrect := by
  subst ht
  exact Backend.select_correct spec.target (laws ls) pat

end Millipede.RV
