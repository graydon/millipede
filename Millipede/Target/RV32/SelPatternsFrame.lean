module

public import Millipede.Target.RV32.SelPatternsBody

/-!
# RISC-V 32 system call setup and labels on the machine

`setup_runs` of RISC-V 32's `Backend.SelTarget.Patterns`: the setup of a system call puts its
arguments where `ecall` reads them, by the shared `Backend.SelTarget.SetupFacts.runs`: the
parallel move of the arguments to `a0` to `a5`, then `movImm` of the number into `a7`.
`syscallSetup_ok` says what the setup accepts. `bin_labels` and `pieces_noLabels` say the pieces
define no label, from the `NoLabel` lemmas of each piece.
-/

namespace Millipede.RV32

open Millipede.Lin (Loc)
open Millipede.Backend (SelTarget Spot Src regMoves Move)

/-- What `syscallSetup` accepts: a constant number of the model, with as many arguments as it
takes, and moves of them that `parallelMove` makes. -/
private theorem syscallSetup_ok {ctx : SelCtx} {args : List Src} {code : List Instr}
    (h : syscallSetup ctx args = .ok code) :
    ∃ number rest native argCode,
      args = .imm number :: rest ∧
        Backend.genericNumber number = some native ∧
        linuxSyscallArity number = some rest.length ∧
        moves.parallelMove scratch0 (regMoves syscallArgRegs rest) = .ok argCode ∧
        code = argCode ++ movImm .a7 native := by
  rcases args with _ | ⟨(s | number), rest⟩ <;>
    simp [syscallSetup, Backend.SelCtx.refuse, bind, Except.bind] at h
  (split at h <;> try (cases h; done)); rename_i native arity hn ha
  (split at h <;> try (cases h; done)); rename_i same
  cases hm : moves.parallelMove scratch0 (regMoves syscallArgRegs rest) <;>
    simp [hm, pure, Except.pure] at h
  exact ⟨number, rest, native, _, rfl, hn, same ▸ ha, hm, h.symm⟩

/-- RISC-V 32's moves run, as the parallel move needs. -/
private theorem moveLaws : target.MoveLaws :=
  ⟨moveTo_runs, by decide, by decide, by decide, by decide⟩

/-- **The setup of a system call** puts its arguments in `a0` to `a5` and the model's number in
`a7`, where `ecall` reads them, writing only those, which are in the save order, and scratch
registers. -/
public theorem setup_runs :
    ∀ (ctx : SelCtx) base state (args : List (Lin.Operand (Loc Reg))) code vals,
      ctx.frame.wordBytes = target.wordBytes →
        target.kit.syscallSetup ctx (args.map ctx.src) = .ok code →
        target.InBody base ctx.frame.stackBytes state →
        (∀ arg ∈ args, target.OperandOk ctx.frame arg) →
        (args.map ctx.src).mapM (target.srcValue state) = some vals →
        ∃ next,
          target.Straight code state next ∧
            target.trapReady next vals ∧
            ∃ regs,
              target.Writes regs [] state next ∧
                ∀ r ∈ regs, r ∈ target.kit.saveOrder ∨ r ∈ target.kit.conv.scratch :=
  SelTarget.SetupFacts.runs (t := target) (argRegs := syscallArgRegs) (numReg := Reg.a7) (numCode :=
    movImm .a7)
    { moveLaws, accepts := fun _ _ _ => syscallSetup_ok,
      regsOk :=
        show ∀ r ∈ syscallArgRegs, r ∈ regConv.allocatable ∧ r ∈ saveOrder ∧ r ≠ .a7 by decide,
      nodup := show syscallArgRegs.Nodup by decide, numSaved := show Reg.a7 ∈ saveOrder by decide,
      alloc := show ∀ r ∈ regConv.allocatable, r ∉ regConv.scratch by decide,
      number := fun native state => movImm_runs (by decide) (by decide) native state }

/-! ## Labels -/

@[simp]
private theorem toReg_noLabel (scratch : Reg) (src : Src) : NoLabel (toReg scratch src).code := by
  unfold toReg; split <;> (try split) <;> simp

@[simp]
public theorem moveSp_noLabel (down : Bool) (bytes : Nat) : NoLabel (moveSp down bytes) := by
  unfold moveSp; split <;> (try split) <;> simp

@[simp]
private theorem finish_noLabel (dst : Spot) : NoLabel (finish dst) := by simp [finish]

/-- **A binary operation defines no label of its own**, as RISC-V 32's patterns define none. -/
public theorem bin_labels :
    ∀ (ctx : SelCtx) pc dst op lhs rhs,
      ∀ instr ∈ target.kit.bin ctx pc dst op lhs rhs,
        ∀ l, target.ctl instr = .label l → l = ctx.freshBase + pc := by
  intro ctx pc (dst : Spot) op (lhs : Src) (rhs : Src) instr mem l hctl
  exact
    absurd hctl
      (NoLabel.noLabels
        (by
          change NoLabel (selectBin dst op lhs rhs); unfold selectBin binOpCode
          split <;> simp <;> (try split) <;> (try simp) <;> (try split) <;> (try simp))
        instr mem l)

/-- **The pieces other than binary operations define no label.** -/
public theorem pieces_noLabels :
    ∀ (ctx : SelCtx),
      (∀ dst total code, target.kit.frameAddr ctx dst total = .ok code → target.NoLabels code) ∧
        (∀ dst width addr offset code,
          target.kit.load ctx dst width addr offset = .ok code → target.NoLabels code) ∧
        (∀ width addr offset src code,
          target.kit.store ctx width addr offset src = .ok code → target.NoLabels code) ∧
        (∀ src l, target.NoLabels (target.kit.jnz src l)) ∧
        (∀ cmp lhs rhs l, target.NoLabels (target.kit.jcmp cmp lhs rhs l)) ∧
        (∀ args code, target.kit.syscallSetup ctx args = .ok code → target.NoLabels code) ∧
        target.NoLabels target.kit.trapPost ∧
        (∀ frame, target.NoLabels (target.kit.enter frame)) ∧
        (∀ frame, target.NoLabels (target.kit.leave frame)) := by
  intro ctx
  refine
      ⟨fun (dst : Spot) _ _ h => ?_, fun (dst : Spot) w (_ : Src) _ _ h => ?_,
        fun w (_ : Src) _ (_ : Src) _ h => ?_, fun (_ : Src) _ => ?_, fun c (_ _ : Src) _ => ?_,
        fun (_ : List Src) _ h => ?_, ?_, fun (_ : Frame) => ?_, fun (_ : Frame) => ?_⟩
  · cases h; apply NoLabel.noLabels; simp [selectFrameAddr]
  · cases hmw : MemWidth.ofFlat? w with
    | none => simp [kit, hmw, Backend.SelCtx.refuse] at h
    | some mw =>
      simp only [kit, hmw, Except.ok.injEq] at h; subst h
      apply NoLabel.noLabels; simp [selectLoad]
  · cases hmw : MemWidth.ofFlat? w with
    | none => simp [kit, hmw, Backend.SelCtx.refuse] at h
    | some mw =>
      simp only [kit, hmw, Except.ok.injEq] at h; subst h
      apply NoLabel.noLabels; simp [selectStore]
  · apply NoLabel.noLabels; simp [kit]
  · cases c <;> apply NoLabel.noLabels <;> simp [kit, branchOf]
  · obtain ⟨_, _, _, _, -, -, -, hm, rfl⟩ := syscallSetup_ok h
    obtain ⟨_, -, rfl⟩ := SelTarget.parallelMove_seq (t := target) hm
    apply NoLabel.noLabels
    exact
      (noLabel_append _ _).mpr
        ⟨(noLabel_flatMap _ _).mpr fun _ _ => moveTo_noLabel _ _, movImm_noLabel _ _⟩
  · apply NoLabel.noLabels; simp [kit]
  · apply NoLabel.noLabels; simp [kit, enter, pushRecord, storeSlot]
  · apply NoLabel.noLabels; simp [kit, leave, loadSlot]

end Millipede.RV32
