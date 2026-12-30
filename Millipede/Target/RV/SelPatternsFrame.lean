module

public import Millipede.Target.RV.SelPatternsBody

/-!
# Shared RISC-V system call setup and labels on the machine

This module proves system call setup soundness via `Backend.genericSyscallSetup_ok` and
`SetupFacts.runs`, and label-absence invariants (`bin_labels`, `pieces_noLabels`) for any RISC-V
`TargetSpec`.
-/

namespace Millipede.RV

open Millipede.Lin (Loc)
open Millipede.Backend (SelTarget Spot Src regMoves genericSyscallSetup genericSyscallSetup_ok
  genericSyscallSetup_noLabels)

/-- `RV.syscallSetupWith` agrees with the shared `genericSyscallSetup`. -/
private theorem syscallSetup_eq (spec : TargetSpec) (ctx : SelCtx) (args : List Src) :
    spec.target.kit.syscallSetup ctx args =
      genericSyscallSetup (t := spec.target) syscallArgRegs (movImmWith spec.xlen spec.nDigits .a7)
        ctx args := by
  dsimp only [TargetSpec.target, TargetSpec.kit, kitWith]
  unfold syscallSetupWith genericSyscallSetup
  rcases args with _ | ⟨(_ | _) | _, _⟩ <;> rfl

/-- System call setup places its arguments in `a0` through `a5` and the native number in `a7`. -/
public theorem setup_runs (spec : TargetSpec) : spec.target.SetupRunsFor spec.target.trapReady :=
  SelTarget.SetupFacts.runs (t := spec.target) (argRegs := syscallArgRegs) (numReg := Reg.a7)
    (numCode := movImmWith spec.xlen spec.nDigits .a7)
    { moveLaws :=
        ⟨moveTo_runs spec, by
          simp [TargetSpec.target, TargetSpec.kit, kitWith, movesWith, scratch0, regConv], by
          simp [TargetSpec.target, TargetSpec.kit, kitWith, movesWith, scratch1, regConv], by
          simp [TargetSpec.target, TargetSpec.kit, kitWith, movesWith, scratch0, scratch1],
          spec.xlen_eq⟩
      accepts := fun ctx args code h => by
        rw [syscallSetup_eq] at h
        obtain ⟨p, out⟩ := genericSyscallSetup_ok h
        exact
          ⟨p.number, p.rest, p.native, p.argCode, out.argsEq, out.nativeEq, out.arityEq, out.moveOk,
            out.codeEq⟩
      regsOk :=
        show ∀ r ∈ syscallArgRegs, r ∈ regConv.allocatable ∧ r ∈ saveOrder ∧ r ≠ .a7 by decide
      nodup := show syscallArgRegs.Nodup by decide
      numSaved := show Reg.a7 ∈ saveOrder by decide
      alloc := show ∀ r ∈ regConv.allocatable, r ∉ regConv.scratch by decide
      number := fun native state => movImm_runs (spec := spec) ⟨by decide, by decide⟩ native state }

/-! ## Labels -/

/-- Bringing a source operand into a register emits no labels. -/
@[simp]
private theorem toReg_noLabel {W : Type} (xlen nDigits : Nat) (wordWidth : W) (scratch : Reg)
    (src : Src) : NoLabel (toRegWith xlen nDigits wordWidth scratch src).code := by
  unfold toRegWith
  split <;> (try split) <;> simp

/-- Adjusting the stack pointer emits no labels. -/
@[simp]
public theorem moveSp_noLabel {W : Type} (xlen nDigits : Nat) (down : Bool) (bytes : Nat) :
    NoLabel (moveSpWith (W := W) xlen nDigits down bytes) := by
  unfold moveSpWith
  split <;> (try split) <;> simp

/-- Storing a pattern result back to its destination emits no labels. -/
@[simp]
private theorem finish_noLabel {W : Type} (xlen nDigits : Nat) (wordWidth : W) (dst : Spot) :
    NoLabel (finishWith xlen nDigits wordWidth dst) := by simp [finishWith]

/-- Shared signature of `bin_labels` for any RISC-V `TargetSpec`. -/
public abbrev BinLabels (spec : TargetSpec) : Prop :=
  ∀ (ctx : SelCtx) pc dst op lhs rhs,
    ∀ instr ∈ spec.target.kit.bin ctx pc dst op lhs rhs,
      ∀ l, spec.target.ctl instr = .label l → l = ctx.freshBase + pc

/-- A binary operation defines no label of its own because RISC-V's patterns define none. -/
public theorem bin_labels (spec : TargetSpec)
    (hrol : ∀ target lhs rhs, NoLabel (spec.rol32Code target lhs rhs)) : BinLabels spec := by
  intro ctx pc (dst : Spot) op (lhs : Src) (rhs : Src) instr mem l hctl
  exact
    absurd hctl
      (NoLabel.noLabels (spec := spec)
        (by
          change
            NoLabel
              (selectBinWith spec.xlen spec.nDigits spec.wordWidth spec.rol32Code dst op lhs rhs)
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
public abbrev PiecesNoLabels (spec : TargetSpec) : Prop :=
  ∀ (ctx : SelCtx),
    (∀ dst total code,
        spec.target.kit.frameAddr ctx dst total = .ok code → spec.target.NoLabels code) ∧
      (∀ dst width addr offset code,
        spec.target.kit.load ctx dst width addr offset = .ok code → spec.target.NoLabels code) ∧
      (∀ width addr offset src code,
        spec.target.kit.store ctx width addr offset src = .ok code → spec.target.NoLabels code) ∧
      (∀ src l, spec.target.NoLabels (spec.target.kit.jnz src l)) ∧
      (∀ cmp lhs rhs l, spec.target.NoLabels (spec.target.kit.jcmp cmp lhs rhs l)) ∧
      (∀ args code, spec.target.kit.syscallSetup ctx args = .ok code → spec.target.NoLabels code) ∧
      spec.target.NoLabels spec.target.kit.trapPost ∧
      (∀ frame, spec.target.NoLabels (spec.target.kit.enter frame)) ∧
      (∀ frame, spec.target.NoLabels (spec.target.kit.leave frame))

/-- Every selection piece other than binary operations and labels defines no label. -/
public theorem pieces_noLabels (spec : TargetSpec) : PiecesNoLabels spec := by
  intro ctx
  refine
    ⟨fun (dst : Spot) _ _ h => ?_, fun (dst : Spot) w (_ : Src) _ _ h => ?_,
      fun w (_ : Src) _ (_ : Src) _ h => ?_, fun (_ : Src) _ => ?_, fun c (_ _ : Src) _ => ?_,
      fun (args : List Src) code h => ?_, ?_, fun (_ : Frame) => ?_, fun (_ : Frame) => ?_⟩
  · cases h
    apply NoLabel.noLabels (spec := spec)
    simp [selectFrameAddrWith]
  · simp only [TargetSpec.target, TargetSpec.kit, kitWith, bind, Except.bind, pure,
      Except.pure] at h
    cases htw : spec.toWidth ctx w with
    | error e => simp [htw] at h
    | ok mw =>
      simp only [htw, Except.ok.injEq] at h
      subst h
      apply NoLabel.noLabels (spec := spec)
      simp [selectLoadWith]
  · simp only [TargetSpec.target, TargetSpec.kit, kitWith, bind, Except.bind, pure,
      Except.pure] at h
    cases htw : spec.toWidth ctx w with
    | error e => simp [htw] at h
    | ok mw =>
      simp only [htw, Except.ok.injEq] at h
      subst h
      apply NoLabel.noLabels (spec := spec)
      simp [selectStoreWith]
  · apply NoLabel.noLabels (spec := spec)
    simp [TargetSpec.target, TargetSpec.kit, kitWith]
  · cases c <;> apply NoLabel.noLabels (spec := spec) <;>
      simp [TargetSpec.target, TargetSpec.kit, kitWith, branchOf]
  · exact
      genericSyscallSetup_noLabels (moveTo_noLabels spec)
        (fun n => (movImm_noLabel spec.xlen spec.nDigits .a7 n).noLabels)
        (by rwa [← syscallSetup_eq])
  · apply NoLabel.noLabels (spec := spec)
    simp [TargetSpec.target, TargetSpec.kit, kitWith]
  · apply NoLabel.noLabels (spec := spec)
    simp [TargetSpec.target, TargetSpec.kit, kitWith, enterWith, pushRecordWith, storeSlotWith]
  · apply NoLabel.noLabels (spec := spec)
    simp [TargetSpec.target, TargetSpec.kit, kitWith, leaveWith, loadSlotWith]

end Millipede.RV
