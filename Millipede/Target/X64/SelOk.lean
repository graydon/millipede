module

public import Millipede.Target.X64.SelOkDiv
public import Millipede.Target.X64.SelOkFrame
public import Millipede.Target.X64.SelOkCall
public import Millipede.Target.X64.SelOkSyscall
public import Millipede.Target.X64.SelOkIdx

/-!
# x86-64 meets what generic selection asks of a target

`patterns : target.Patterns` collects the theorems of `SelOkPieces`, `SelOkBin`, `SelOkDiv`,
`SelOkFrame`, `SelOkCall`, and `SelOkSyscall`, with `bin_runs` and the facts about labels: only a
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
    simp only [powerOfTwo] at h
    split at h
    · next hw =>
        cases h
        cases held
        have pos : wordOf value ≠ 0 := by
          rw [hw]
          exact Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)
        exact
          ⟨by
            erw [BitVec.toNat_ofNat]
            exact hw, (Nat.log2_lt pos).mpr (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
    · cases h

/-- A multiplication, division, or remainder by the word `2^k` is a shift left, a shift right, or a
mask of `k` bits. -/
private theorem eval_powerOfTwo {x y : BitVec 64} {k : Nat} (hy : y.toNat = 2 ^ k) (hk : k < 64) :
    BinOp.eval .mul x y = BinOp.eval .shl x (BitVec.ofNat 64 k) ∧
      BinOp.eval .udiv x y = BinOp.eval .shr x (BitVec.ofNat 64 k) ∧
      BinOp.eval .urem x y = BinOp.eval .band x (BitVec.ofNat 64 (2 ^ k - 1)) := by
  have ne : y ≠ 0 := fun e => by
    simp [e] at hy
    have hpos := Nat.two_pow_pos k
    omega
  have small : k % 2 ^ 64 % 64 = k := by omega
  refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BinOp.eval, ne, ite_false, BitVec.toNat_mul, BitVec.toNat_shiftLeft,
      BitVec.toNat_udiv, BitVec.toNat_ushiftRight, BitVec.toNat_umod, BitVec.toNat_and,
      BitVec.toNat_ofNat, hy, small, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  · rw [Nat.mod_eq_of_lt
        (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
          (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.and_two_pow_sub_one_eq_mod]

/-- Combined preconditions for `bin_runs` and `binQuick_runs`. This is proof-only evidence. -/
public structure BinRunsReady (b : BinSite) (op : BinOp) : Prop where
  /-- the frame uses 8-byte words -/
  wordBytes : b.site.ctx.frame.wordBytes = 8
  /-- site, binary operands, and kept-register invariants hold -/
  rcx : BinRcxReady b
  /-- save slots are present whenever the binary operation needs them -/
  saves :
    needsSaveSlots (.bin b.dst op b.inputs.lhs b.inputs.rhs) = true →
      b.site.ctx.frame.saveSlots = saveOrder.length

/-- A shift by immediate `k` computes the shift of `b.inputs.lhsVal` by `k` into `b.site.dst`. -/
private theorem bin_immShift {b : BinSite} {sop : ShiftOp} {op : BinOp} (ready : BinRcxReady b)
    (k : Nat)
    (matchOp : (op = .shl ∧ sop = .shl) ∨ (op = .shr ∧ sop = .shr) ∨ (op = .sar ∧ sop = .sar)) :
    BinDoneSite b.site
      (selectShift (b.site.ctx.keeps b.site.pc b.site.dst .rcx) sop b.site.dst
        (b.site.ctx.src b.inputs.lhs) (.imm k))
      (op.eval b.inputs.lhsVal (BitVec.ofNat 64 k)) :=
  bin_shift (b :=
    { b with
      inputs :=
        { b.inputs with
          rhs := .imm k, rhsVal := BitVec.ofNat 64 k } })
    (op := op) (sop := sop)
    ⟨⟨ready.base.siteOk, ⟨ready.base.operands.lhsOk, trivial, ready.base.operands.lhsHeld, rfl⟩⟩,
      ready.kept⟩
    matchOp

/-- The pattern of every binary operation puts Lin's value in its destination. -/
public theorem bin_runs {b : BinSite} {op : BinOp} (ready : BinRunsReady b op) :
    BinDoneSite b.site
      (selectBin b.site.ctx b.site.pc b.site.dst op (b.site.ctx.src b.inputs.lhs)
        (b.site.ctx.src b.inputs.rhs))
      (op.eval b.inputs.lhsVal b.inputs.rhsVal) := by
  have dstOk : target.DstOk b.site.ctx.frame.stackBytes b.site.dst := by
    rw [ready.rcx.base.siteOk.dstEq]
    exact dstOk_spot ready.rcx.base.siteOk.locOk
  have wideReady : b.site.ctx.frame.saveSlots = saveOrder.length → WideBinReady b.site b.inputs :=
    fun saveSlots =>
    { wide := ⟨ready.wordBytes, ready.rcx.base.siteOk.body, dstOk, ready.rcx.kept, saveSlots⟩
      operands := ready.rcx.base.operands }
  cases op
  case add | sub | band | bor | bxor => exact bin_alu ready.rcx.base rfl
  case mulhu => exact bin_mulhu b.site b.inputs (wideReady (ready.saves rfl))
  case sdiv => exact bin_div b.site b.inputs true false (wideReady (ready.saves rfl))
  case srem => exact bin_div b.site b.inputs true true (wideReady (ready.saves rfl))
  case mul =>
    simp only [selectBin]
    cases hk : powerOfTwo (b.site.ctx.src b.inputs.rhs) with
    | none => exact bin_mul ready.rcx.base
    | some k =>
      obtain ⟨hy, hk64⟩ := powerOfTwo_held hk ready.rcx.base.operands.rhsHeld
      rw [(eval_powerOfTwo (x := b.inputs.lhsVal) hy hk64).1]
      exact bin_immShift (sop := .shl) (op := .shl) ready.rcx k (.inl ⟨rfl, rfl⟩)
  case udiv =>
    simp only [selectBin]
    cases hk : powerOfTwo (b.site.ctx.src b.inputs.rhs) with
    | none => exact bin_div b.site b.inputs false false (wideReady (ready.saves rfl))
    | some k =>
      obtain ⟨hy, hk64⟩ := powerOfTwo_held hk ready.rcx.base.operands.rhsHeld
      rw [(eval_powerOfTwo (x := b.inputs.lhsVal) hy hk64).2.1]
      exact bin_immShift (sop := .shr) (op := .shr) ready.rcx k (.inr (.inl ⟨rfl, rfl⟩))
  case urem =>
    simp only [selectBin]
    cases hk : powerOfTwo (b.site.ctx.src b.inputs.rhs) with
    | none => exact bin_div b.site b.inputs false true (wideReady (ready.saves rfl))
    | some k =>
      obtain ⟨hy, hk64⟩ := powerOfTwo_held hk ready.rcx.base.operands.rhsHeld
      rw [(eval_powerOfTwo (x := b.inputs.lhsVal) hy hk64).2.2]
      exact
        bin_alu (b :=
          { b with
            inputs :=
              { b.inputs with
                rhs := .imm (2 ^ k - 1), rhsVal := BitVec.ofNat 64 (2 ^ k - 1) } })
          (op := .band)
          ⟨ready.rcx.base.siteOk,
            ⟨ready.rcx.base.operands.lhsOk, trivial, ready.rcx.base.operands.lhsHeld, rfl⟩⟩
          rfl
  case shl => exact bin_shift (sop := .shl) ready.rcx (.inl ⟨rfl, rfl⟩)
  case shr => exact bin_shift (sop := .shr) ready.rcx (.inr (.inl ⟨rfl, rfl⟩))
  case sar => exact bin_shift (sop := .sar) ready.rcx (.inr (.inr ⟨rfl, rfl⟩))
  case rol32 => exact bin_rol32 ready.rcx
  case eq | ne | ult | ule | slt | sle => exact bin_setcc ready.rcx.base rfl

/-- An immediate that `isLow32Mask` accepts holds the word `2^32 - 1`. -/
private theorem low32Mask_held {state : MachState} {src : Src} {y : BitVec 64}
    (h : isLow32Mask src = true) (held : target.srcValue state src = some y) :
    y = BitVec.ofNat 64 (2 ^ 32 - 1) := by
  cases src with
  | loc _ => simp [isLow32Mask] at h
  | imm value =>
    simp only [isLow32Mask, beq_iff_eq] at h
    cases held
    exact
      BitVec.eq_of_toNat_eq (by simpa [Backend.wordOf, show target.wordBits = 64 from rfl] using h)

/-- A commutative ALU operation gives the same word on swapped operands. -/
private theorem commutesAlu_eval {op : BinOp} (comm : commutesAlu op = true) (a b : BitVec 64) :
    op.eval a b = op.eval b a := by
  cases op <;>
    simp_all [commutesAlu, BinOp.eval, BitVec.add_comm, BitVec.and_comm, BitVec.or_comm,
      BitVec.xor_comm]

/-- A pattern of `selectQuick` puts Lin's value in its destination. Each is a pattern of
`selectBin`'s on other operands: a mask of the low half is `bin_low32`, a multiplication by `2^k`
on the left is a shift of the right operand, and a swapped commutative operation is `bin_alu`. -/
private theorem quick_runs {b : BinSite} {op : BinOp} {code : List Instr} (ready : BinRcxReady b)
    (quick :
      selectQuick b.site.dst op (b.site.ctx.src b.inputs.lhs) (b.site.ctx.src b.inputs.rhs) =
        some code) :
    BinDoneSite b.site code (op.eval b.inputs.lhsVal b.inputs.rhsVal) := by
  let swapped : BinSite :=
    { b with
      inputs :=
        { lhs := b.inputs.rhs
          rhs := b.inputs.lhs
          lhsVal := b.inputs.rhsVal
          rhsVal := b.inputs.lhsVal } }
  have swappedReady : BinPatReady swapped :=
    ⟨ready.base.siteOk,
      ⟨ready.base.operands.rhsOk, ready.base.operands.lhsOk, ready.base.operands.rhsHeld,
        ready.base.operands.lhsHeld⟩⟩
  simp only [selectQuick] at quick
  split at quick
  · obtain ⟨rfl, mask⟩ := ‹_ ∧ _›
    cases quick
    rw [low32Mask_held mask ready.base.operands.rhsHeld]
    exact bin_low32 ready.base.siteOk ready.base.operands.lhsHeld
  split at quick
  · obtain ⟨rfl, mask⟩ := ‹_ ∧ _›
    cases quick
    erw [low32Mask_held mask ready.base.operands.lhsHeld,
      show BinOp.eval .band _ b.inputs.rhsVal = BinOp.eval .band b.inputs.rhsVal _ from
        BitVec.and_comm _ _]
    exact bin_low32 ready.base.siteOk ready.base.operands.rhsHeld
  split at quick
  · subst ‹op = .mul›
    cases hk : powerOfTwo (b.site.ctx.src b.inputs.lhs) <;>
      simp only [hk, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at quick
    subst quick
    obtain ⟨hx, hk64⟩ := powerOfTwo_held hk ready.base.operands.lhsHeld
    erw [show
        BinOp.eval .mul b.inputs.lhsVal b.inputs.rhsVal =
          BinOp.eval .mul b.inputs.rhsVal b.inputs.lhsVal
        from BitVec.mul_comm _ _,
      (eval_powerOfTwo (x := b.inputs.rhsVal) hx hk64).1]
    exact
      bin_shift (b :=
        { swapped with
          inputs :=
            { swapped.inputs with
              rhs := .imm _, rhsVal := BitVec.ofNat 64 _ } })
        (sop := .shl)
        ⟨⟨ready.base.siteOk,
            ⟨ready.base.operands.rhsOk, trivial, ready.base.operands.rhsHeld, rfl⟩⟩,
          ready.kept⟩
        (.inl ⟨rfl, rfl⟩)
  split at quick
  · obtain ⟨comm, -⟩ := ‹_ ∧ _›
    cases quick
    erw [commutesAlu_eval comm]
    cases op <;> simp [commutesAlu] at comm <;> exact bin_alu swappedReady rfl
  · cases quick

/-- The pattern of every binary operation puts Lin's value in its destination, whether
`selectQuick` gives it or `selectBin`. -/
private theorem binQuick_runs {b : BinSite} {op : BinOp} (ready : BinRunsReady b op) :
    BinDoneSite b.site
      (selectBinQuick b.site.ctx b.site.pc b.site.dst op (b.site.ctx.src b.inputs.lhs)
        (b.site.ctx.src b.inputs.rhs))
      (op.eval b.inputs.lhsVal b.inputs.rhsVal) := by
  unfold selectBinQuick
  cases quick :
    selectQuick b.site.dst op (b.site.ctx.src b.inputs.lhs) (b.site.ctx.src b.inputs.rhs) with
  | some code => exact quick_runs ready.rcx quick
  | none => exact bin_runs ready

/-! ## Labels -/

/-- Whether an instruction is not a label. -/
private def notLabel (instr : Instr) : Bool :=
  match ctlOf instr with
  | .label _ => false
  | _ => true

/-- Code with no `label` instruction defines no label. -/
private theorem noLabels_of {code : List Instr} (h : code.all notLabel = true) :
    target.NoLabels code := by
  intro instr hi l e
  have hall := List.all_eq_true.mp h instr hi
  cases instr <;>
    first
    | ( simp [notLabel, ctlOf] at hall
        done)
    | cases e

/-- A move is no label. -/
private theorem moveTo_notLabel (dst : Spot) (src : Src) :
    (moveTo dst src).all notLabel = true := by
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
  obtain ⟨seq, hgo, rfl⟩ :=
    SelTarget.parallelMove_seq (t := { target with kit := { kit with temp } }) h
  clear hgo h
  change (seq.flatMap fun m => moveTo m.dst m.src).all notLabel = true
  induction seq with
  | nil => rfl
  | cons m rest ih =>
    simp only [List.flatMap_cons, List.all_append]
    rw [moveTo_notLabel m.dst m.src, Bool.true_and]
    exact ih

/-- Code that is no label is a label only where it is `label l`. -/
private theorem all_notLabel {code : List Instr} (q : Instr → Bool) (h : code.all notLabel = true) :
    code.all (fun i => notLabel i || q i) = true := by
  simp only [List.all_eq_true] at h ⊢
  intro i hi
  simp [h i hi]

/-- Parameters describing a binary instruction selection site for label checks. This is data. -/
public structure BinSelectSite where
  /-- selection context -/
  ctx : SelCtx
  /-- linear instruction index -/
  pc : Nat
  /-- destination spot -/
  dst : Spot
  /-- binary operation -/
  op : BinOp
  /-- left source operand -/
  lhs : Src
  /-- right source operand -/
  rhs : Src

/-- Only a division's pattern defines a label, its own. -/
public theorem bin_labels (s : BinSelectSite) :
    ∀ instr ∈ selectBin s.ctx s.pc s.dst s.op s.lhs s.rhs,
      ∀ l, ctlOf instr = .label l → l = s.ctx.freshBase + s.pc := by
  have key :
    (selectBin s.ctx s.pc s.dst s.op s.lhs s.rhs).all
        (fun i => notLabel i || i == .label (s.ctx.freshBase + s.pc)) =
      true := by
    cases s.op <;> simp only [selectBin, selectShift, selectRotl32] <;> (repeat' split) <;>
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
      | ( simp [notLabel, ctlOf] at h
          done)
      | cases e
  · rw [beq_iff_eq.mp h] at e
    cases e
    rfl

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

/-- Only a division's pattern defines a label, its own, whether `selectQuick` gives the pattern or
`selectBin`. -/
private theorem binQuick_labels (s : BinSelectSite) :
    ∀ instr ∈ selectBinQuick s.ctx s.pc s.dst s.op s.lhs s.rhs,
      ∀ l, ctlOf instr = .label l → l = s.ctx.freshBase + s.pc := by
  unfold selectBinQuick
  cases quick : selectQuick s.dst s.op s.lhs s.rhs with
  | some => exact fun i hi l e => (noLabels_of (quick_notLabel quick) i hi l e).elim
  | none => exact bin_labels s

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
          obtain ⟨ok⟩ := syscallSetup_ok h
          rw [ok.codeEq]
          simp only [List.all_append, parallelMove_code ok.moved, Bool.true_and, r10Copy]
          split <;> simp [moveTo_notLabel]),
      noLabels_of rfl, fun frame => noLabels_of ?_, fun frame => noLabels_of ?_⟩
  all_goals
    try (
        simp only [selectFrameAddr, selectLoad, selectStore, bind, Except.bind, pure,
          Except.pure] at h
        split at h <;> simp only [Except.ok.injEq, reduceCtorEq] at h
        subst h)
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
  moveTo_runs := moveTo_runs
  moveTo_noLabels dst src := noLabels_of (moveTo_notLabel dst src)
  bin_runs ctx pc base state dst op lhs rhs x y body ok lhsOk rhsOk lhsHeld rhsHeld kept saves
    hwb :=
    (binQuick_runs (b :=
        { site := { ctx, pc, base, dst := ctx.spot dst, state }
          dst
          inputs := { lhs, rhs, lhsVal := x, rhsVal := y } })
        ⟨hwb, ⟨⟨⟨rfl, body, ok⟩, ⟨lhsOk, rhsOk, lhsHeld, rhsHeld⟩⟩, kept⟩, saves⟩).toBinRuns
  bin_labels ctx pc dst op lhs rhs := binQuick_labels ⟨ctx, pc, dst, op, lhs, rhs⟩
  frameAddr_runs ctx pc base state dst total code selected body ok := by
    obtain ⟨next, out⟩ :=
      frameAddr_runs (site := { ctx, pc, base, dst := ctx.spot dst, state })
        ⟨rfl, selected, body, ok⟩
    exact ⟨next, out.straight, out.valueHeld, out.patDone⟩
  load_runs ctx pc base state dst width addr offset code addrVal value selected body ok addrOk
    addrHeld
    loaded := by
    obtain ⟨next, out⟩ :=
      load_runs (site := { ctx, pc, base, dst := ctx.spot dst, state }) (spec :=
        ⟨dst, width, addr, offset, code, addrVal, value⟩)
        ⟨rfl, selected, body, ok, addrOk, addrHeld, loaded⟩
    exact ⟨next, out.straight, out.valueHeld, out.patDone⟩
  store_runs ctx base state width addr offset src code addrVal value mem selected body addrOk srcOk
    addrHeld srcHeld
    stored := by
    obtain ⟨next, out⟩ :=
      store_runs (spec := ⟨ctx, base, state, width, addr, offset, src, code, addrVal, value, mem⟩)
        ⟨selected, body, addrOk, srcOk, addrHeld, srcHeld, stored⟩
    exact ⟨next, out.straight, out.memEq, out.defined, out.regWrites⟩
  loadIdx_runs ctx pc base state dst width baseOp indexOp scale offset code x y value selected body
    ok baseOk indexOk baseHeld indexHeld
    loaded := by
    obtain ⟨next, out⟩ :=
      loadIdx_runs (site := { ctx, pc, base, dst := ctx.spot dst, state }) (spec :=
        ⟨dst, width, baseOp, indexOp, scale, offset, code, x, y, value⟩)
        ⟨rfl, selected, body, ok, baseOk, indexOk, baseHeld, indexHeld, loaded⟩
    exact ⟨next, out.straight, out.valueHeld, out.patDone⟩
  storeIdx_runs ctx base state width baseOp indexOp scale offset src code x y value mem selected
    body baseOk indexOk srcOk baseHeld indexHeld srcHeld
    stored := by
    obtain ⟨next, out⟩ :=
      storeIdx_runs (spec :=
        ⟨ctx, base, state, width, baseOp, indexOp, scale, offset, src, code, x, y, value, mem⟩)
        ⟨selected, body, baseOk, indexOk, srcOk, baseHeld, indexHeld, srcHeld, stored⟩
    exact ⟨next, out.straight, out.memEq, out.defined, out.regWrites⟩
  idx_noLabels := idx_noLabels
  jnz_runs ctx base state loc label value body ok held := by
    obtain ⟨split, out⟩ := jnz_runs label ⟨body, ok, held⟩
    exact
      ⟨split.pre, split.branch, split.holds, split.next, out.codeEq, out.ctlEq, out.straight,
        out.holdsEq, out.writesOk⟩
  jcmp_runs ctx base state cmp lhs rhs label x y body lhsOk rhsOk lhsHeld rhsHeld := by
    obtain ⟨split, out⟩ :=
      jcmp_runs (spec := ⟨ctx, base, state, cmp, lhs, rhs, label, x, y⟩)
        ⟨body, lhsOk, rhsOk, lhsHeld, rhsHeld⟩
    exact
      ⟨split.pre, split.branch, split.holds, split.next, out.codeEq, out.ctlEq, out.straight,
        out.holdsEq, out.writesOk⟩
  pieces_noLabels := pieces_noLabels
  enter_runs := enter_runs
  leave_runs := leave_runs
  ret_step env placement instrs asm state i retAddr sp placed get rip running retLoad spHeld := by
    obtain ⟨next, out⟩ :=
      ret_step (s := ⟨env, placement, instrs, asm, state, i, retAddr, sp⟩)
        ⟨placed, get, rip, running, retLoad, spHeld⟩
    exact
      ⟨next, out.stepped, out.rip, out.rsp, out.regs, out.mem, out.undef, out.world, out.running⟩
  call_step env placement instrs asm state i sym addr sp placed get rip running symbol notC spHeld
    aligned room writable
    defined := by
    obtain ⟨next, out⟩ :=
      call_step (s := ⟨env, placement, instrs, asm, state, i, sym, addr, sp⟩)
        ⟨placed, get, rip, running, symbol, notC, spHeld, aligned, room, writable, defined⟩
    exact
      ⟨next, out.stepped, out.rip, out.rsp, out.retLoad, out.keptRegs, out.bytes, out.regions,
        out.defined, out.world, out.running⟩
  ccall_step env placement instrs asm state i sym addr sp meaning args linMem hidden outcome placed
    get rip running symbol cCall _ spHeld aligned room writable defined kept argsAt view
    meaningOk :=
    ccall_step (spec :=
      ⟨⟨env, placement, instrs, asm, state, i, sym, addr, sp⟩, meaning, args, linMem, hidden,
        outcome⟩)
      ⟨placed, get, rip, running, symbol, cCall, spHeld, aligned, room, writable, defined, kept,
        argsAt, view, meaningOk⟩
  hccall_step := by
    intro env pl ins asm st i sym addr sp m args lm hid out isSome
    exact absurd isSome (by decide)
  setup_runs := setup_runs
  trap_step env placement instrs asm state i vals outcome placed get rip running ready defined
    perform := by
    obtain ⟨next, out⟩ :=
      trap_step (s := ⟨env, placement, instrs, asm, state, i, vals, outcome⟩)
        ⟨placed, get, rip, running, ready, defined, perform⟩
    refine ⟨next, out.stepped, out.rsp, out.world, out.onExit, fun exits => ?_⟩
    obtain ⟨final, ret⟩ := out.onReturn exits
    exact
      ⟨ret.nextRunning, ret.nextRip, final, ret.straight, ret.r11, ret.keptRegs, ret.defRegs,
        ret.mem, ret.defined, ret.world, ret.running⟩

end Millipede.X64.Sel
