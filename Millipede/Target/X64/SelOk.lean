module

public import Millipede.Target.X64.SelOkDiv
public import Millipede.Target.X64.SelOkFrame
public import Millipede.Target.X64.SelOkCall
public import Millipede.Target.X64.SelOkSyscall

/-!
# x86-64 meets what generic selection asks of a target

`laws : target.Laws` is proved in `SelOkLaws.lean`, and `patterns : target.Patterns` here, from
one theorem for each field: `moveTo_runs`, `frameAddr_runs`, `load_runs`, `store_runs`,
`jnz_runs` and `jcmp_runs` in `SelOkPieces.lean`, `bin_runs` here from the patterns of
`SelOkBin.lean` and `SelOkDiv.lean`, `enter_runs` and `leave_runs` in `SelOkFrame.lean`,
`ret_step`, `call_step` and `ccall_step` in `SelOkCall.lean`, `setup_runs` and `trap_step` in
`SelOkSyscall.lean`, and the facts about labels here: only a division's pattern defines a label,
its own, and every other piece defines none.
-/

@[expose] public section

namespace Millipede.X64.Sel

open Millipede.Backend
open Millipede.Lin (Loc)
open Millipede.Flat (BinOp)

/-! ## Binary operations -/

/-- **The pattern of every binary operation puts Lin's value in its destination.** -/
theorem bin_runs (ctx : SelCtx) (pc : Nat) (base : BitVec 64) (state : MachState) (dst : Loc Reg)
    (op : BinOp) (lhs rhs : Lin.Operand (Loc Reg)) (x y : BitVec 64)
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame dst)
    (lhsOk : target.OperandOk ctx.frame lhs) (rhsOk : target.OperandOk ctx.frame rhs)
    (lhsHeld : target.srcValue state (ctx.src lhs) = some x)
    (rhsHeld : target.srcValue state (ctx.src rhs) = some y)
    (kept : target.KeptHeld ctx pc (ctx.spot dst) state)
    (saves : needsSaveSlots (.bin dst op lhs rhs) = true → ctx.frame.saveSlots = saveOrder.length) :
    BinDone ctx pc base (ctx.spot dst) (selectBin ctx pc (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs))
      (op.eval x y) state := by
  have operands : Operands ctx lhs rhs x y state := ⟨lhsOk, rhsOk, lhsHeld, rhsHeld⟩
  cases op
  case add | sub | band | bor | bxor => exact bin_alu body ok operands rfl
  case mul => exact bin_mul body ok operands
  case udiv => exact bin_div false body ok operands ⟨kept, saves rfl⟩
  case urem => exact bin_div true body ok operands ⟨kept, saves rfl⟩
  case shl => exact bin_shift (sop := .shl) body ok operands kept (.inl ⟨rfl, rfl⟩)
  case shr => exact bin_shift (sop := .shr) body ok operands kept (.inr ⟨rfl, rfl⟩)
  case eq | ne | ult | ule => exact bin_setcc body ok operands rfl

/-! ## Labels -/

/-- Whether an instruction is not a label. -/
def notLabel : Instr → Bool
  | .label _ => false
  | _ => true

/-- Code with no `label` instruction defines no label. -/
theorem noLabels_of {code : List Instr} (h : code.all notLabel = true) : target.NoLabels code := by
  intro instr hi l e
  have := List.all_eq_true.mp h instr hi
  cases instr <;> first | (simp [notLabel] at this; done) | cases e

/-- A move is no label. -/
theorem moveTo_notLabel (dst : Spot) (src : Src) : (moveTo dst src).all notLabel = true := by
  cases dst <;> rcases src with (s | o) | imm <;> simp only [moveTo] <;> (try split) <;>
    simp [notLabel]

/-- Bringing a source into a register is no label. -/
theorem toReg_notLabel (scratch : Reg) (src : Src) : (toReg scratch src).code.all notLabel = true := by
  rcases src with (s | o) | imm <;> simp [toReg, moveTo_notLabel]

/-- Preparing an ALU operand is no label. -/
theorem toAluSrc_notLabel (scratch : Reg) (src : Src) :
    (toAluSrc scratch src).code.all notLabel = true := by
  rcases src with (s | o) | imm <;> simp only [toAluSrc] <;> (try split) <;>
    simp [toReg_notLabel, notLabel]

/-- A parallel move is a sequence of moves. -/
theorem parallelMove_code {temp : Reg} {ms : List (Backend.Move Spot)} {code : List Instr}
    (h : moves.parallelMove temp ms = .ok code) : code.all notLabel = true := by
  simp only [MoveKit.parallelMove] at h
  repeat (split at h <;> try (simp at h; done))
  revert h
  generalize parallelMoveGo (S := Spot) (.reg temp) _ _ = go
  cases go with
  | error _ => intro h; cases h
  | ok seq =>
    intro h
    simp only [Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    simp [MoveKit.movesCode, moves, moveTo_notLabel]

/-- Code that is no label is a label only where it is `label l`. -/
theorem all_notLabel {code : List Instr} (q : Instr → Bool) (h : code.all notLabel = true) :
    code.all (fun i => notLabel i || q i) = true := by
  simp only [List.all_eq_true] at h ⊢; intro i hi; simp [h i hi]

/-- **Only a division's pattern defines a label, its own.** -/
theorem bin_labels (ctx : SelCtx) (pc : Nat) (dst : Spot) (op : BinOp) (lhs rhs : Src) :
    ∀ instr ∈ selectBin ctx pc dst op lhs rhs, ∀ l, ctlOf instr = .label l →
      l = ctx.freshBase + pc := by
  have key : (selectBin ctx pc dst op lhs rhs).all
      (fun i => notLabel i || i == .label (ctx.freshBase + pc)) = true := by
    have alu : ∀ (aop : AluOp) (t : Reg) (operand : AluSrc), notLabel (aluInstr aop t operand) = true :=
      fun aop t operand => by cases operand <;> rfl
    cases op <;> simp only [selectBin, selectShift] <;> (try split) <;>
      simp only [selectAlu, selectMul, selectSetcc, selectDiv, Sel.finish, List.all_append,
        List.all_cons, List.all_nil, List.all_map, Function.comp_def,
        all_notLabel _ (moveTo_notLabel _ _), all_notLabel _ (toReg_notLabel _ _),
        all_notLabel _ (toAluSrc_notLabel _ _), alu] <;>
      simp [notLabel, List.all_eq_true]
  intro instr hi l e
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp key instr hi) with h | h
  · cases instr <;> first | (simp [notLabel] at h; done) | cases e
  · rw [beq_iff_eq.mp h] at e; cases e; rfl

/-- The pieces other than binary operations and labels define no label. -/
theorem pieces_noLabels (ctx : SelCtx) :
    (∀ dst total code, selectFrameAddr ctx dst total = .ok code → target.NoLabels code) ∧
    (∀ dst width addr offset code, selectLoad ctx dst width addr offset = .ok code →
      target.NoLabels code) ∧
    (∀ width addr offset src code, selectStore ctx width addr offset src = .ok code →
      target.NoLabels code) ∧
    (∀ src l, target.NoLabels (kit.jnz src l)) ∧
    (∀ cmp lhs rhs l, target.NoLabels (kit.jcmp cmp lhs rhs l)) ∧
    (∀ args code, syscallSetup ctx args = .ok code → target.NoLabels code) ∧
    target.NoLabels [Instr.movRR .r11 .rax] ∧ (∀ frame, target.NoLabels (enter frame)) ∧
    (∀ frame, target.NoLabels (leave frame)) := by
  refine ⟨fun dst total code h => noLabels_of ?_, fun dst width addr offset code h => noLabels_of ?_,
    fun width addr offset src code h => noLabels_of ?_, fun src l => noLabels_of ?_,
    fun cmp lhs rhs l => noLabels_of ?_, fun args code h => noLabels_of ?_, noLabels_of rfl,
    fun frame => noLabels_of ?_, fun frame => noLabels_of ?_⟩
  · simp only [selectFrameAddr, bind, Except.bind, pure, Except.pure] at h
    split at h <;> simp only [Except.ok.injEq, reduceCtorEq] at h
    subst h; simp [moveTo_notLabel, notLabel]
  · simp only [selectLoad, bind, Except.bind, pure, Except.pure] at h
    split at h <;> simp only [Except.ok.injEq, reduceCtorEq] at h
    subst h; cases width <;> simp [moveTo_notLabel, toReg_notLabel, loadInstr, notLabel]
  · simp only [selectStore, bind, Except.bind, pure, Except.pure] at h
    split at h <;> simp only [Except.ok.injEq, reduceCtorEq] at h
    subst h; cases width <;> simp [toReg_notLabel, storeInstr, notLabel]
  · simp [kit, toReg_notLabel, notLabel]
  · simp [kit, toReg_notLabel, toAluSrc_notLabel, notLabel]
    cases (toAluSrc .r10 rhs).operand <;> simp [aluInstr]
  · obtain ⟨_, _, _, ran⟩ := syscallSetup_ok h
    exact parallelMove_code ran
  · simp [enter, notLabel]
  · simp [leave, notLabel]

/-- The pieces of x86-64's selector run on the machine as generic selection asks. -/
theorem patterns : target.Patterns where
  moveTo_runs := moveTo_runs
  moveTo_noLabels dst src := noLabels_of (moveTo_notLabel dst src)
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
  ccall_step := ccall_step
  setup_runs := setup_runs
  trap_step := trap_step

end Millipede.X64.Sel
