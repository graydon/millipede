module

public import Millipede.Target.RV.SelPatternsBody

/-!
# Shared RISC-V system call setup and labels on the machine

`setup_runs`, `bin_labels`, and `pieces_noLabels` for any `TargetSpec W xlen`.
-/

namespace Millipede.RV

open Millipede.Lin (Loc)
open Millipede.Backend (SelTarget Spot Src regMoves Move)

/-- What `syscallSetupWith` accepts: a constant number of the model, with as many arguments as it
takes, and moves of them that `parallelMove` makes. -/
public theorem syscallSetup_ok {W : Type} {xlen : Nat} (spec : TargetSpec W xlen)
    {ctx : SelCtx} {args : List Src} {code : List (Instr W)}
    (h : syscallSetupWith xlen spec.nDigits spec.wordWidth ctx args = .ok code) :
    ∃ number rest native argCode,
      args = .imm number :: rest ∧
        Backend.genericNumber number = some native ∧
        linuxSyscallArity number = some rest.length ∧
        (movesWith xlen spec.nDigits spec.wordWidth).parallelMove scratch0
            (regMoves syscallArgRegs rest) = .ok argCode ∧
        code = argCode ++ movImmWith xlen spec.nDigits .a7 native := by
  unfold syscallSetupWith at h
  rcases args with _ | ⟨head, rest⟩
  · simp [Backend.SelCtx.refuse, bind, Except.bind] at h
  rcases head with (_ | _) | number
  · simp [Backend.SelCtx.refuse, bind, Except.bind] at h
  · simp [Backend.SelCtx.refuse, bind, Except.bind] at h
  · cases hn : Backend.genericNumber number <;> cases ha : linuxSyscallArity number <;>
      simp [hn, ha, Backend.SelCtx.refuse, bind, Except.bind] at h
    rename_i native arity
    by_cases same : arity = rest.length
    · simp only [same, ite_true, pure, Except.pure] at h
      cases hm : (movesWith xlen spec.nDigits spec.wordWidth).parallelMove scratch0
          (regMoves syscallArgRegs rest) with
      | error e => simp [hm] at h
      | ok argCode =>
        simp [hm] at h
        exact ⟨number, rest, native, argCode, rfl, hn, same ▸ ha, hm, h.symm⟩
    · simp [same] at h

/-- RISC-V's moves run, as the parallel move needs. -/
private theorem moveLaws {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) :
    spec.target.MoveLaws :=
  ⟨moveTo_runs spec, by simp [TargetSpec.target, TargetSpec.kit, kitWith, movesWith, scratch0, regConv],
    by simp [TargetSpec.target, TargetSpec.kit, kitWith, movesWith, scratch1, regConv],
    by simp [TargetSpec.target, TargetSpec.kit, kitWith, movesWith, scratch0, scratch1],
    spec.xlen_eq⟩

/-- Shared signature of `setup_runs` for any RISC-V `TargetSpec`. -/
public abbrev SetupRuns {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) : Prop :=
  ∀ (ctx : SelCtx) base state (args : List (Lin.Operand (Loc Reg))) code vals,
    ctx.frame.wordBytes = spec.target.wordBytes →
      spec.target.kit.syscallSetup ctx (args.map ctx.src) = .ok code →
      spec.target.InBody base ctx.frame.stackBytes state →
      (∀ arg ∈ args, spec.target.OperandOk ctx.frame arg) →
      (args.map ctx.src).mapM (spec.target.srcValue state) = some vals →
      ∃ next,
        spec.target.Straight code state next ∧
          spec.target.trapReady next vals ∧
          ∃ regs,
            spec.target.Writes regs [] state next ∧
              ∀ r ∈ regs, r ∈ spec.target.kit.saveOrder ∨ r ∈ spec.target.kit.conv.scratch

/-- **The setup of a system call** puts its arguments in `a0` to `a5` and the model's number in
`a7`. -/
public theorem setup_runs {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) :
    SetupRuns spec :=
  SelTarget.SetupFacts.runs (t := spec.target) (argRegs := syscallArgRegs) (numReg := Reg.a7)
    (numCode := movImmWith xlen spec.nDigits .a7)
    { moveLaws := moveLaws spec, accepts := fun _ _ _ => syscallSetup_ok spec,
      regsOk :=
        show ∀ r ∈ syscallArgRegs, r ∈ regConv.allocatable ∧ r ∈ saveOrder ∧ r ≠ .a7 by decide,
      nodup := show syscallArgRegs.Nodup by decide, numSaved := show Reg.a7 ∈ saveOrder by decide,
      alloc := show ∀ r ∈ regConv.allocatable, r ∉ regConv.scratch by decide,
      number := fun native state => movImm_runs (spec := spec) (by decide) (by decide) native state }

/-! ## Labels -/

@[simp]
private theorem toReg_noLabel {W : Type} (xlen nDigits : Nat) (wordWidth : W)
    (scratch : Reg) (src : Src) :
    NoLabel (toRegWith xlen nDigits wordWidth scratch src).code := by
  unfold toRegWith; split <;> (try split) <;> simp

@[simp]
public theorem moveSp_noLabel {W : Type} (xlen nDigits : Nat) (down : Bool) (bytes : Nat) :
    NoLabel (moveSpWith (W := W) xlen nDigits down bytes) := by
  unfold moveSpWith; split <;> (try split) <;> simp

@[simp]
private theorem finish_noLabel {W : Type} (xlen nDigits : Nat) (wordWidth : W) (dst : Spot) :
    NoLabel (finishWith xlen nDigits wordWidth dst) := by simp [finishWith]

/-- Shared signature of `bin_labels` for any RISC-V `TargetSpec`. -/
public abbrev BinLabels {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) : Prop :=
  ∀ (ctx : SelCtx) pc dst op lhs rhs,
    ∀ instr ∈ spec.target.kit.bin ctx pc dst op lhs rhs,
      ∀ l, spec.target.ctl instr = .label l → l = ctx.freshBase + pc

/-- **A binary operation defines no label of its own**, as RISC-V's patterns define none. -/
public theorem bin_labels {W : Type} {xlen : Nat} (spec : TargetSpec W xlen)
    (hrol : ∀ target lhs rhs, NoLabel (spec.rol32Code target lhs rhs)) :
    BinLabels spec := by
  intro ctx pc (dst : Spot) op (lhs : Src) (rhs : Src) instr mem l hctl
  exact
    absurd hctl
      (NoLabel.noLabels (spec := spec)
        (by
          change NoLabel (selectBinWith xlen spec.nDigits spec.wordWidth spec.rol32Code dst op lhs rhs)
          unfold selectBinWith binOpCodeWith
          split
          · simp
          · split
            · simp
            · split
              · simp
              · split <;> simp [hrol _ _ _])
        instr mem l)

/-- Shared signature of `pieces_noLabels` for any RISC-V `TargetSpec`. -/
public abbrev PiecesNoLabels {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) : Prop :=
  ∀ (ctx : SelCtx),
    (∀ dst total code,
      spec.target.kit.frameAddr ctx dst total = .ok code → spec.target.NoLabels code) ∧
      (∀ dst width addr offset code,
        spec.target.kit.load ctx dst width addr offset = .ok code → spec.target.NoLabels code) ∧
      (∀ width addr offset src code,
        spec.target.kit.store ctx width addr offset src = .ok code → spec.target.NoLabels code) ∧
      (∀ src l, spec.target.NoLabels (spec.target.kit.jnz src l)) ∧
      (∀ cmp lhs rhs l, spec.target.NoLabels (spec.target.kit.jcmp cmp lhs rhs l)) ∧
      (∀ args code,
        spec.target.kit.syscallSetup ctx args = .ok code → spec.target.NoLabels code) ∧
      spec.target.NoLabels spec.target.kit.trapPost ∧
      (∀ frame, spec.target.NoLabels (spec.target.kit.enter frame)) ∧
      (∀ frame, spec.target.NoLabels (spec.target.kit.leave frame))

/-- **The pieces other than binary operations define no label.** -/
public theorem pieces_noLabels {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) :
    PiecesNoLabels spec := by
  intro ctx
  refine
      ⟨fun (dst : Spot) _ _ h => ?_, fun (dst : Spot) w (_ : Src) _ _ h => ?_,
        fun w (_ : Src) _ (_ : Src) _ h => ?_, fun (_ : Src) _ => ?_, fun c (_ _ : Src) _ => ?_,
        fun (_ : List Src) _ h => ?_, ?_, fun (_ : Frame) => ?_, fun (_ : Frame) => ?_⟩
  · cases h; apply NoLabel.noLabels (spec := spec); simp [selectFrameAddrWith]
  · simp only [TargetSpec.target, TargetSpec.kit, kitWith, bind, Except.bind, pure, Except.pure]
      at h
    cases htw : spec.toWidth ctx w with
    | error e => simp [htw] at h
    | ok mw =>
      simp only [htw, Except.ok.injEq] at h; subst h
      apply NoLabel.noLabels (spec := spec); simp [selectLoadWith]
  · simp only [TargetSpec.target, TargetSpec.kit, kitWith, bind, Except.bind, pure, Except.pure]
      at h
    cases htw : spec.toWidth ctx w with
    | error e => simp [htw] at h
    | ok mw =>
      simp only [htw, Except.ok.injEq] at h; subst h
      apply NoLabel.noLabels (spec := spec); simp [selectStoreWith]
  · apply NoLabel.noLabels (spec := spec); simp [TargetSpec.target, TargetSpec.kit, kitWith]
  · cases c <;> apply NoLabel.noLabels (spec := spec) <;>
      simp [TargetSpec.target, TargetSpec.kit, kitWith, branchOf]
  · obtain ⟨_, _, _, _, -, -, -, hm, rfl⟩ := syscallSetup_ok spec h
    obtain ⟨_, -, rfl⟩ := SelTarget.parallelMove_seq (t := spec.target) hm
    apply NoLabel.noLabels (spec := spec)
    exact
      (noLabel_append _ _).mpr
        ⟨(noLabel_flatMap _ _).mpr fun _ _ => moveTo_noLabel _ _ _ _ _,
          movImm_noLabel _ _ _ _⟩
  · apply NoLabel.noLabels (spec := spec); simp [TargetSpec.target, TargetSpec.kit, kitWith]
  · apply NoLabel.noLabels (spec := spec)
    simp [TargetSpec.target, TargetSpec.kit, kitWith, enterWith, pushRecordWith, storeSlotWith]
  · apply NoLabel.noLabels (spec := spec)
    simp [TargetSpec.target, TargetSpec.kit, kitWith, leaveWith, loadSlotWith]

end Millipede.RV
