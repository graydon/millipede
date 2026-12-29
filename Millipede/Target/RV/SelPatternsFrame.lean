module

public import Millipede.Target.RV.SelPatternsBody

/-!
# Shared RISC-V system call setup and labels on the machine

This module proves system call setup soundness and label-absence invariants for any RISC-V
`TargetSpec`.

## Theorem map

- `syscallSetup_ok` decodes an accepted `syscallSetupWith` call into `SyscallSetupParts` and
  `SyscallSetupOut`.
- `setup_runs` discharges `SelTarget.SetupRunsFor spec.target.trapReady` via `SetupFacts.runs`.
- `bin_labels` and `pieces_noLabels` discharge the label-discipline obligations of
  `SelTarget.Patterns`.
-/

namespace Millipede.RV

open Millipede.Lin (Loc)
open Millipede.Backend (SelTarget Spot Src regMoves Move)

/-- Decoded components of an accepted `syscallSetupWith` invocation. This is data. -/
private structure SyscallSetupParts (spec : TargetSpec) where
  /-- generic Linux system call number -/
  number : Nat
  /-- argument operands after the system call number -/
  rest : List Src
  /-- RISC-V native system call number -/
  native : Nat
  /-- parallel-move code placing `rest` into `syscallArgRegs` -/
  argCode : List (Instr spec.W)

/-- Evidence relating `SyscallSetupParts` to the `syscallSetupWith` arguments and output code.
This is proof-only evidence. -/
private structure SyscallSetupOut (spec : TargetSpec) (args : List Src) (code : List (Instr spec.W))
    (parts : SyscallSetupParts spec) : Prop where
  /-- `args` starts with the immediate system call number followed by `parts.rest` -/
  argsEq : args = .imm parts.number :: parts.rest
  /-- `parts.number` translates to `parts.native` in the generic Linux table -/
  genericNum : Backend.genericNumber parts.number = some parts.native
  /-- the model's arity for `parts.number` matches `parts.rest.length` -/
  arityEq : linuxSyscallArity parts.number = some parts.rest.length
  /-- `parallelMove` produces `parts.argCode` for `parts.rest` -/
  movesOk :
    (movesWith spec.xlen spec.nDigits spec.wordWidth).parallelMove scratch0
        (regMoves syscallArgRegs parts.rest) =
      .ok parts.argCode
  /-- the setup code is `parts.argCode` followed by loading `parts.native` into `a7` -/
  codeEq : code = parts.argCode ++ movImmWith spec.xlen spec.nDigits .a7 parts.native

/-- An accepted `syscallSetupWith` call starts with a supported immediate system call number of
matching arity and emits its parallel argument moves followed by the `a7` immediate load. -/
private theorem syscallSetup_ok (spec : TargetSpec) {ctx : SelCtx} {args : List Src}
    {code : List (Instr spec.W)}
    (h : syscallSetupWith spec.xlen spec.nDigits spec.wordWidth ctx args = .ok code) :
    ∃ parts, SyscallSetupOut spec args code parts := by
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
      cases hm :
        (movesWith spec.xlen spec.nDigits spec.wordWidth).parallelMove scratch0
          (regMoves syscallArgRegs rest) with
      | error e => simp [hm] at h
      | ok argCode =>
        simp [hm] at h
        refine
          ⟨⟨number, rest, native, argCode⟩,
            { argsEq := rfl
              genericNum := hn
              arityEq := by
                rw [← same]
                exact ha
              movesOk := hm
              codeEq := h.symm }⟩
    · simp [same] at h

/-- RISC-V's moves obey `SelTarget.MoveLaws`. -/
private theorem moveLaws (spec : TargetSpec) : spec.target.MoveLaws :=
  ⟨moveTo_runs spec, by
    simp [TargetSpec.target, TargetSpec.kit, kitWith, movesWith, scratch0, regConv], by
    simp [TargetSpec.target, TargetSpec.kit, kitWith, movesWith, scratch1, regConv], by
    simp [TargetSpec.target, TargetSpec.kit, kitWith, movesWith, scratch0, scratch1], spec.xlen_eq⟩

/-- System call setup places its arguments in `a0` through `a5` and the native number in `a7`. -/
public theorem setup_runs (spec : TargetSpec) : spec.target.SetupRunsFor spec.target.trapReady :=
  SelTarget.SetupFacts.runs (t := spec.target) (argRegs := syscallArgRegs) (numReg := Reg.a7)
    (numCode := movImmWith spec.xlen spec.nDigits .a7)
    { moveLaws := moveLaws spec
      accepts := fun _ _ _ h => by
        obtain ⟨parts, out⟩ := syscallSetup_ok spec h
        exact
          ⟨parts.number, parts.rest, parts.native, parts.argCode, out.argsEq, out.genericNum,
            out.arityEq, out.movesOk, out.codeEq⟩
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
      fun (_ : List Src) _ h => ?_, ?_, fun (_ : Frame) => ?_, fun (_ : Frame) => ?_⟩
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
  · obtain ⟨parts, out⟩ := syscallSetup_ok spec h
    obtain ⟨_, -, hseq⟩ := SelTarget.parallelMove_seq (t := spec.target) out.movesOk
    rw [out.codeEq, hseq]
    apply NoLabel.noLabels (spec := spec)
    exact
      (noLabel_append _ _).mpr
        ⟨(noLabel_flatMap _ _).mpr fun m _ =>
            moveTo_noLabel spec.xlen spec.nDigits spec.wordWidth m.dst m.src,
          movImm_noLabel spec.xlen spec.nDigits .a7 parts.native⟩
  · apply NoLabel.noLabels (spec := spec)
    simp [TargetSpec.target, TargetSpec.kit, kitWith]
  · apply NoLabel.noLabels (spec := spec)
    simp [TargetSpec.target, TargetSpec.kit, kitWith, enterWith, pushRecordWith, storeSlotWith]
  · apply NoLabel.noLabels (spec := spec)
    simp [TargetSpec.target, TargetSpec.kit, kitWith, leaveWith, loadSlotWith]

end Millipede.RV
