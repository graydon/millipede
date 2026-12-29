module

public import Millipede.Target.X64.SelOkDiv
public import Millipede.Target.X64.SelOkFrame
public import Millipede.Target.X64.SelOkCall
public import Millipede.Target.X64.SelOkSyscall
public import Millipede.Target.X64.SelOkIdx

/-!
# x86-64 meets what generic selection asks of a target

`patterns : target.Patterns` collects the theorems of `SelOkPieces`, `SelOkBin`, `SelOkDiv`,
`SelOkFrame`, `SelOkCall` and `SelOkSyscall`, with `bin_runs` and the facts about labels: only a
division's pattern defines a label, its own.
-/

namespace Millipede.X64.Sel

open Millipede.Backend
open Millipede.Lin (Loc)
open Millipede.Flat (BinOp)

/-! ## Binary operations -/

/-- An immediate that `powerOfTwo` accepts holds the word `2^k`, for `k` below 64. -/
private theorem powerOfTwo_held {state : MachState} {src : Src} {k : Nat} {y : BitVec 64}
    (h : powerOfTwo src = some k) (held : target.srcValue state src = some y) :
    y.toNat = 2 ^ k ∧ k < 64 := by
  cases src with
  | loc _ => simp [powerOfTwo] at h
  | imm value =>
    simp only [powerOfTwo] at h; split at h
    · next hw =>
        cases h; cases held
        have pos : wordOf value ≠ 0 := by
          rw [hw]; exact Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)
        exact
          ⟨by
            erw [BitVec.toNat_ofNat]; exact hw,
            (Nat.log2_lt pos).mpr (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
    · cases h

/-- A multiplication, division or remainder by the word `2^k` is a shift left, a shift right or a
mask of `k` bits. -/
private theorem eval_powerOfTwo {x y : BitVec 64} {k : Nat} (hy : y.toNat = 2 ^ k) (hk : k < 64) :
    BinOp.eval .mul x y = BinOp.eval .shl x (BitVec.ofNat 64 k) ∧
      BinOp.eval .udiv x y = BinOp.eval .shr x (BitVec.ofNat 64 k) ∧
      BinOp.eval .urem x y = BinOp.eval .band x (BitVec.ofNat 64 (2 ^ k - 1)) := by
  have ne : y ≠ 0 := fun e => by
    simp [e] at hy; have := Nat.two_pow_pos k; omega
  have small : k % 2 ^ 64 % 64 = k := by omega
  refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BinOp.eval, ne, ite_false, BitVec.toNat_mul, BitVec.toNat_shiftLeft,
      BitVec.toNat_udiv, BitVec.toNat_ushiftRight, BitVec.toNat_umod, BitVec.toNat_and,
      BitVec.toNat_ofNat, hy, small, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  · rw [Nat.mod_eq_of_lt
        (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
          (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.and_two_pow_sub_one_eq_mod]

/-- **The pattern of every binary operation puts Lin's value in its destination.** -/
-- readability-allow: binders (migrated in Wave 1)
public theorem bin_runs (ctx : SelCtx) (pc : Nat) (base : BitVec 64) (state : MachState) (dst : Loc Reg)
    (op : BinOp) (lhs rhs : Lin.Operand (Loc Reg)) (x y : BitVec 64) (hwb : ctx.frame.wordBytes = 8)
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame dst)
    (lhsOk : target.OperandOk ctx.frame lhs) (rhsOk : target.OperandOk ctx.frame rhs)
    (lhsHeld : target.srcValue state (ctx.src lhs) = some x)
    (rhsHeld : target.srcValue state (ctx.src rhs) = some y)
    (kept : target.KeptHeld ctx pc (ctx.spot dst) state)
    (saves : needsSaveSlots (.bin dst op lhs rhs) = true → ctx.frame.saveSlots = saveOrder.length) :
    BinDone ctx pc base (ctx.spot dst)
      (selectBin ctx pc (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs)) (op.eval x y) state := by
  have operands : Operands ctx lhs rhs x y state := ⟨lhsOk, rhsOk, lhsHeld, rhsHeld⟩
  let site : PatSite := { ctx, pc, base, dst := ctx.spot dst, state }
  let inputs : BinInputs := { lhs, rhs, lhsVal := x, rhsVal := y }
  have wideReady : ctx.frame.saveSlots = saveOrder.length → WideBinReady site inputs :=
    fun saveSlots =>
      { wide := ⟨hwb, body, dstOk_spot ok, kept, saveSlots⟩
        operands := ⟨lhsOk, rhsOk, lhsHeld, rhsHeld⟩ }
  cases op
  case add | sub | band | bor | bxor => exact bin_alu body ok operands rfl
  case mulhu => exact (bin_mulhu site inputs (wideReady (saves rfl))).toBinDone
  case sdiv => exact (bin_div site inputs true false (wideReady (saves rfl))).toBinDone
  case srem => exact (bin_div site inputs true true (wideReady (saves rfl))).toBinDone
  case mul =>
    simp only [selectBin];
    cases hk : powerOfTwo (ctx.src rhs) with
    | none => exact bin_mul body ok operands
    | some k =>
      let ⟨hy, hk64⟩ := powerOfTwo_held hk rhsHeld
      rw [(eval_powerOfTwo (x := x) hy hk64).1]
      exact
        bin_shift (sop := .shl) (rhs := .imm k) body ok ⟨lhsOk, trivial, lhsHeld, rfl⟩ kept
          (.inl ⟨rfl, rfl⟩)
  case udiv =>
    simp only [selectBin];
    cases hk : powerOfTwo (ctx.src rhs) with
    | none => exact (bin_div site inputs false false (wideReady (saves rfl))).toBinDone
    | some k =>
      let ⟨hy, hk64⟩ := powerOfTwo_held hk rhsHeld
      rw [(eval_powerOfTwo (x := x) hy hk64).2.1]
      exact
        bin_shift (sop := .shr) (rhs := .imm k) body ok ⟨lhsOk, trivial, lhsHeld, rfl⟩ kept
          (.inr (.inl ⟨rfl, rfl⟩))
  case urem =>
    simp only [selectBin];
    cases hk : powerOfTwo (ctx.src rhs) with
    | none => exact (bin_div site inputs false true (wideReady (saves rfl))).toBinDone
    | some k =>
      let ⟨hy, hk64⟩ := powerOfTwo_held hk rhsHeld
      rw [(eval_powerOfTwo (x := x) hy hk64).2.2]
      exact
        bin_alu (op := .band) (rhs := .imm (2 ^ k - 1)) body ok ⟨lhsOk, trivial, lhsHeld, rfl⟩ rfl
  case shl => exact bin_shift (sop := .shl) body ok operands kept (.inl ⟨rfl, rfl⟩)
  case shr => exact bin_shift (sop := .shr) body ok operands kept (.inr (.inl ⟨rfl, rfl⟩))
  case sar => exact bin_shift (sop := .sar) body ok operands kept (.inr (.inr ⟨rfl, rfl⟩))
  case rol32 => exact bin_rol32 body ok operands kept
  case eq | ne | ult | ule | slt | sle => exact bin_setcc body ok operands rfl

/-- An immediate that `isLow32Mask` accepts holds the word `2^32 - 1`. -/
private theorem low32Mask_held {state : MachState} {src : Src} {y : BitVec 64} (h : isLow32Mask src = true)
    (held : target.srcValue state src = some y) : y = BitVec.ofNat 64 (2 ^ 32 - 1) := by
  cases src with
  | loc _ => simp [isLow32Mask] at h
  | imm value =>
    simp only [isLow32Mask, beq_iff_eq] at h; cases held
    exact
      BitVec.eq_of_toNat_eq (by simpa [Backend.wordOf, show target.wordBits = 64 from rfl] using h)

/-- A commutative ALU operation gives the same word on swapped operands. -/
private theorem commutesAlu_eval {op : BinOp} (comm : commutesAlu op = true) (a b : BitVec 64) :
    op.eval a b = op.eval b a := by
  cases op <;>
    simp_all [commutesAlu, BinOp.eval, BitVec.add_comm, BitVec.and_comm, BitVec.or_comm,
      BitVec.xor_comm]

/-- **A pattern of `selectQuick` puts Lin's value in its destination.** Each is a pattern of
`selectBin`'s on other operands: a mask of the low half is `bin_low32`, a multiplication by `2^k`
on the left is a shift of the right operand, and a swapped commutative operation is `bin_alu`. -/
private theorem quick_runs {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {state : MachState} {dst : Loc Reg}
    {op : BinOp} {lhs rhs : Lin.Operand (Loc Reg)} {x y : BitVec 64} {code : List Instr}
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame dst)
    (operands : Operands ctx lhs rhs x y state) (kept : target.KeptHeld ctx pc (ctx.spot dst) state)
    (quick : selectQuick (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs) = some code) :
    BinDone ctx pc base (ctx.spot dst) code (op.eval x y) state := by
  have swapped : Operands ctx rhs lhs y x state :=
    ⟨operands.rhsOk, operands.lhsOk, operands.rhsHeld, operands.lhsHeld⟩
  simp only [selectQuick] at quick
  split at quick
  · obtain ⟨rfl, mask⟩ := ‹_ ∧ _›; cases quick
    rw [low32Mask_held mask operands.rhsHeld]; exact bin_low32 body ok operands.lhsHeld
  split at quick
  · obtain ⟨rfl, mask⟩ := ‹_ ∧ _›; cases quick
    rw [low32Mask_held mask operands.lhsHeld,
      show BinOp.eval .band _ y = BinOp.eval .band y _ from BitVec.and_comm _ _]
    exact bin_low32 body ok operands.rhsHeld
  split at quick
  · subst ‹op = .mul›
    cases hk : powerOfTwo (ctx.src lhs) <;>
      simp only [hk, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at quick
    subst quick; obtain ⟨hx, hk64⟩ := powerOfTwo_held hk operands.lhsHeld
    rw [show BinOp.eval .mul x y = BinOp.eval .mul y x from BitVec.mul_comm _ _,
      (eval_powerOfTwo (x := y) hx hk64).1]
    exact
      bin_shift (sop := .shl) (rhs := .imm _) body ok
        ⟨operands.rhsOk, trivial, operands.rhsHeld, rfl⟩ kept (.inl ⟨rfl, rfl⟩)
  split at quick
  · obtain ⟨comm, -⟩ := ‹_ ∧ _›; cases quick; rw [commutesAlu_eval comm]
    cases op <;> simp [commutesAlu] at comm <;> exact bin_alu body ok swapped rfl
  · cases quick

/-- **The pattern of every binary operation puts Lin's value in its destination**, whether
`selectQuick` gives it or `selectBin`. -/
private theorem binQuick_runs (ctx : SelCtx) (pc : Nat) (base : BitVec 64) (state : MachState)
    (dst : Loc Reg) (op : BinOp) (lhs rhs : Lin.Operand (Loc Reg)) (x y : BitVec 64)
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame dst)
    (lhsOk : target.OperandOk ctx.frame lhs) (rhsOk : target.OperandOk ctx.frame rhs)
    (lhsHeld : target.srcValue state (ctx.src lhs) = some x)
    (rhsHeld : target.srcValue state (ctx.src rhs) = some y)
    (kept : target.KeptHeld ctx pc (ctx.spot dst) state)
    (saves : needsSaveSlots (.bin dst op lhs rhs) = true → ctx.frame.saveSlots = saveOrder.length)
    (hwb : ctx.frame.wordBytes = 8) :
    BinDone ctx pc base (ctx.spot dst)
      (selectBinQuick ctx pc (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs)) (op.eval x y)
      state := by
  unfold selectBinQuick
  cases quick : selectQuick (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs) with
  | some code => exact quick_runs body ok ⟨lhsOk, rhsOk, lhsHeld, rhsHeld⟩ kept quick
  | none =>
    exact
      bin_runs ctx pc base state dst op lhs rhs x y hwb body ok lhsOk rhsOk lhsHeld rhsHeld kept
        saves

/-! ## Labels -/

/-- Whether an instruction is not a label. -/
private def notLabel (instr : Instr) : Bool :=
  match ctlOf instr with
  | .label _ => false
  | _ => true

/-- Code with no `label` instruction defines no label. -/
private theorem noLabels_of {code : List Instr} (h : code.all notLabel = true) : target.NoLabels code := by
  intro instr hi l e
  have := List.all_eq_true.mp h instr hi
  cases instr <;>
    first
    | (simp [notLabel, ctlOf] at this; done)
    | cases e

/-- A move is no label. -/
private theorem moveTo_notLabel (dst : Spot) (src : Src) : (moveTo dst src).all notLabel = true := by
  cases dst <;> rcases src with (s | o) | imm <;> simp only [moveTo] <;> (try split) <;>
    simp [notLabel, ctlOf]

/-- Bringing a source into a register is no label. -/
private theorem toReg_notLabel (scratch : Reg) (src : Src) :
    (toReg scratch src).code.all notLabel = true := by
  rcases src with (s | o) | imm <;> simp [toReg, moveTo_notLabel]

/-- Preparing an ALU operand is no label. -/
private theorem toAluSrc_notLabel (scratch : Reg) (src : Src) :
    (toAluSrc scratch src).code.all notLabel = true := by
  rcases src with (s | o) | imm <;> simp only [toAluSrc] <;> (try split) <;>
    simp [toReg_notLabel, notLabel, ctlOf]

/-- An ALU instruction is no label. -/
private theorem aluInstr_notLabel (op : AluOp) (dst : Reg) (operand : AluSrc) :
    notLabel (aluInstr op dst operand) = true := by cases operand <;> rfl

/-- A parallel move is a sequence of moves. -/
private theorem parallelMove_code {temp : Reg} {ms : List (Backend.Move Spot)} {code : List Instr}
    (h : moves.parallelMove temp ms = .ok code) : code.all notLabel = true := by
  simp only [MoveKit.parallelMove, Functor.map, Except.map] at h
  repeat (split at h <;> try (cases h; done))
  cases h; simp [MoveKit.movesCode, moves, moveTo_notLabel]

/-- Code that is no label is a label only where it is `label l`. -/
private theorem all_notLabel {code : List Instr} (q : Instr → Bool) (h : code.all notLabel = true) :
    code.all (fun i => notLabel i || q i) = true := by
  simp only [List.all_eq_true] at h ⊢; intro i hi; simp [h i hi]

/-- **Only a division's pattern defines a label, its own.** -/
public theorem bin_labels (ctx : SelCtx) (pc : Nat) (dst : Spot) (op : BinOp) (lhs rhs : Src) :
    ∀ instr ∈ selectBin ctx pc dst op lhs rhs,
      ∀ l, ctlOf instr = .label l → l = ctx.freshBase + pc := by
  have key :
    (selectBin ctx pc dst op lhs rhs).all
        (fun i => notLabel i || i == .label (ctx.freshBase + pc)) =
      true := by
    cases op <;> simp only [selectBin, selectShift, selectRotl32] <;> (repeat' split) <;>
      simp only [selectAlu, selectMul, selectSetcc, selectDiv, signFix, selectMulHi, wideStart,
        wideRestore, Sel.finish, List.all_append, List.all_cons, List.all_nil, List.all_map,
        Function.comp_def, all_notLabel _ (moveTo_notLabel _ _),
        all_notLabel _ (toReg_notLabel _ _), all_notLabel _ (toAluSrc_notLabel _ _),
        aluInstr_notLabel] <;>
      simp [notLabel, ctlOf, List.all_eq_true]
  intro instr hi l e
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp key instr hi) with h | h
  · cases instr <;>
      first
      | (simp [notLabel, ctlOf] at h; done)
      | cases e
  · rw [beq_iff_eq.mp h] at e; cases e; rfl

/-- A pattern of `selectQuick` defines no label. -/
private theorem quick_notLabel {dst : Spot} {op : BinOp} {lhs rhs : Src} {code : List Instr}
    (quick : selectQuick dst op lhs rhs = some code) : code.all notLabel = true := by
  simp only [selectQuick] at quick
  repeat' split at quick
  all_goals
    first
    |
      (cases hk : powerOfTwo lhs <;>
          simp only [hk, Option.map_none, Option.map_some, reduceCtorEq,
            Option.some.injEq] at quick)
    | simp only [reduceCtorEq, Option.some.injEq] at quick
  all_goals subst quick
  all_goals
    simp [selectLow32, selectShift, selectAlu, moveTo_notLabel, toReg_notLabel, toAluSrc_notLabel,
      ↓aluInstr_notLabel, notLabel, ctlOf]

/-- **Only a division's pattern defines a label, its own**, whether `selectQuick` gives the pattern
or `selectBin`. -/
private theorem binQuick_labels (ctx : SelCtx) (pc : Nat) (dst : Spot) (op : BinOp) (lhs rhs : Src) :
    ∀ instr ∈ selectBinQuick ctx pc dst op lhs rhs,
      ∀ l, ctlOf instr = .label l → l = ctx.freshBase + pc := by
  unfold selectBinQuick
  cases quick : selectQuick dst op lhs rhs with
  | some => exact fun i hi l e => (noLabels_of (quick_notLabel quick) i hi l e).elim
  | none => exact bin_labels ctx pc dst op lhs rhs

/-- The pieces other than binary operations and labels define no label. -/
public theorem pieces_noLabels (ctx : SelCtx) :
    (∀ dst total code, selectFrameAddr ctx dst total = .ok code → target.NoLabels code) ∧
      (∀ dst width addr offset code,
        selectLoad ctx dst width addr offset = .ok code → target.NoLabels code) ∧
      (∀ width addr offset src code,
        selectStore ctx width addr offset src = .ok code → target.NoLabels code) ∧
      (∀ src l, target.NoLabels (kit.jnz src l)) ∧
      (∀ cmp lhs rhs l, target.NoLabels (kit.jcmp cmp lhs rhs l)) ∧
      (∀ args code, syscallSetup ctx args = .ok code → target.NoLabels code) ∧
      target.NoLabels [Instr.movRR .r11 .rax] ∧
      (∀ frame, target.NoLabels (enter frame)) ∧ (∀ frame, target.NoLabels (leave frame)) := by
  refine
    ⟨fun dst total code h => noLabels_of ?_, fun dst width addr offset code h => noLabels_of ?_,
      fun width addr offset src code h => noLabels_of ?_, fun src l => noLabels_of ?_,
      fun cmp lhs rhs l => noLabels_of ?_, fun args code h =>
      noLabels_of
        (by
          obtain ⟨_, _, -, -, ran, rfl⟩ := syscallSetup_ok h
          simp only [List.all_append, parallelMove_code ran, Bool.true_and, r10Copy]
          split <;> simp [moveTo_notLabel]),
      noLabels_of rfl, fun frame => noLabels_of ?_, fun frame => noLabels_of ?_⟩
  all_goals
    try
      (simp only [selectFrameAddr, selectLoad, selectStore, bind, Except.bind, pure,
         Except.pure] at h;
       split at h <;> simp only [Except.ok.injEq, reduceCtorEq] at h; subst h)
  all_goals
    (try cases width) <;>
      simp [kit, enter, leave, moveTo_notLabel, toReg_notLabel, toAluSrc_notLabel,
        ↓aluInstr_notLabel, loadInstr, storeInstr, notLabel, ctlOf]

/-- The indexed accesses define no label. -/
public theorem idx_noLabels (ctx : SelCtx) :
    (∀ dst width b i scale offset code,
        selectLoadIdx ctx dst width b i scale offset = .ok code → target.NoLabels code) ∧
      (∀ width b i scale offset src code,
        selectStoreIdx ctx width b i scale offset src = .ok code → target.NoLabels code) := by
  refine
    ⟨fun dst width b i scale offset code h => noLabels_of ?_,
      fun width b i scale offset src code h => noLabels_of ?_⟩
  all_goals
    simp only [selectLoadIdx, selectStoreIdx, bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
    all_goals simp only [Except.ok.injEq, reduceCtorEq] at h
    all_goals subst h
  all_goals
    cases width <;> simp [moveTo_notLabel, toReg_notLabel, loadInstr, storeInstr, notLabel, ctlOf]

/-- The pieces of x86-64's selector run on the machine as generic selection asks. -/
public theorem patterns : target.Patterns where
  moveTo_runs _ _ _ _ _ _ body ok _ held := moveTo_runs _ _ _ _ _ _ body ok held
  moveTo_noLabels dst src := noLabels_of (moveTo_notLabel dst src)
  bin_runs := binQuick_runs
  bin_labels := binQuick_labels
  frameAddr_runs := frameAddr_runs
  load_runs := load_runs
  store_runs := store_runs
  loadIdx_runs := loadIdx_runs
  storeIdx_runs := storeIdx_runs
  idx_noLabels := idx_noLabels
  jnz_runs := jnz_runs
  jcmp_runs := jcmp_runs
  pieces_noLabels := pieces_noLabels
  enter_runs := enter_runs
  leave_runs := leave_runs
  ret_step := ret_step
  call_step := call_step
  ccall_step env placement instrs asm state i sym callee sp meaning args linMem hidden outcome
    placed hget hpc hrun hsym hc
    _ :=
    ccall_step env placement instrs asm state i sym callee sp meaning args linMem hidden outcome
      placed hget hpc hrun hsym hc
  hccall_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ isSome := absurd isSome (by decide)
  setup_runs := fun ctx base state args code vals _ => setup_runs ctx base state args code vals
  trap_step := trap_step

end Millipede.X64.Sel
