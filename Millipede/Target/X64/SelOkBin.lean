module

public import Millipede.Target.X64.SelOkPieces

/-!
# x86-64's binary operations

`bin_runs` proves that the pattern of every binary operation puts Lin's value in its destination,
as `SelTarget.Patterns` states it. Every pattern but division runs straight: its code before the
last move `Computes` the value into `r11` or the destination's register, and `binDone_of` adds the
move. `bin_alu`, `bin_mul`, `bin_setcc` and `bin_shift` give `Computes` for their patterns.
`bin_div` keeps `rax` and `rdx` in their save slots, with `run_saves` and `run_restores`, and
jumps over the division when the divisor is zero.
-/

@[expose] public section

namespace Millipede.X64.Sel

open Millipede.Backend
open Millipede.Backend.SelTarget (Writes)
open Millipede.Lin (Loc)
open Millipede.Flat (BinOp)

/-- What the code before the last move of a pattern does: it keeps `rsp`, runs, writes as
`PatDone` allows, and leaves the value in `res`, which is `r11` or the destination's register.
This is proof-only evidence. -/
structure Computes (ctx : SelCtx) (pc : Nat) (base : BitVec 64) (dst : Spot) (pre : List Instr)
    (res : Reg) (value : BitVec 64) (state : MachState) : Prop where
  /-- every instruction keeps `rsp` -/
  keeps : pre.all keepsRsp = true
  /-- the code runs, writes as a pattern may, and leaves the value in `res` -/
  ran : ∃ mid, run pre state = some mid ∧ target.PatDone ctx pc base dst state mid ∧
    mid.regs res = some value
  /-- `res` is `r11` or the destination's register -/
  res : res = .r11 ∨ dst = .reg res

/-- What `bin_runs` concludes of the code `code` of a pattern that puts `value` in `dst`. -/
def BinDone (ctx : SelCtx) (pc : Nat) (base : BitVec 64) (dst : Spot) (code : List Instr)
    (value : BitVec 64) (state : MachState) : Prop :=
  ∃ next, target.CodeStepsIn code base.toNat base.toNat 0 state code.length next ∧
    next.regs .rsp = some base ∧ target.spotValue next dst = some value ∧
    target.PatDone ctx pc base dst state next

/-- Straight code that keeps `rsp` runs in `stepCode` over itself, keeping `rsp`. -/
theorem codeSteps_of_run {base : BitVec 64} {size : Nat} {code : List Instr} {state next : MachState}
    (body : target.InBody base size state) (keeps : code.all keepsRsp = true)
    (ran : run code state = some next) :
    target.CodeStepsIn code base.toNat base.toNat 0 state code.length next ∧
      next.regs .rsp = some base := by
  have straight := straight_of_run keeps ran
  have steps := straight.codeSteps (code := code) (start := 0)
    (fun i h => by rw [Nat.zero_add]; exact List.getElem?_eq_getElem h)
    (show target.SpIn base.toNat base.toNat state from ⟨base, body.sp, Nat.le_refl _, Nat.le_refl _⟩)
  rw [Nat.zero_add] at steps
  exact ⟨steps, straight.sp.trans body.sp⟩

/-- **A pattern whose code before its last move computes the value puts it in the destination.** -/
theorem binDone_of {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {dst : Spot} {pre : List Instr}
    {res : Reg} {value : BitVec 64} {state : MachState}
    (body : target.InBody base ctx.frame.stackBytes state)
    (ok : target.DstOk ctx.frame.stackBytes dst) (computes : Computes ctx pc base dst pre res value state) :
    BinDone ctx pc base dst (pre ++ moveTo dst (.loc (.reg res))) value state := by
  obtain ⟨mid, ran, done, held⟩ := computes.ran
  obtain ⟨next, ran', value', done'⟩ := run_finish body ok done ⟨held, computes.res⟩
  obtain ⟨steps, sp⟩ := codeSteps_of_run (code := pre ++ moveTo dst (.loc (.reg res))) body
    (by simp [computes.keeps, moveTo_keepsRsp _ _ (dstOk_ne_rsp ok)])
    (by rw [run_append, ran, Option.bind_some]; exact ran')
  exact ⟨next, steps, sp, value', done'⟩

/-! ## Operations that run straight -/

/-- The ALU instruction of a Lin operation computes what Lin's operation does. -/
theorem aluOpOf_value (op : BinOp) (aluOp : AluOp) (lhs rhs : BitVec 64)
    (h : aluOpOf op = some aluOp) : (aluOp.eval lhs rhs).value = some (op.eval lhs rhs) := by
  cases op <;> simp [aluOpOf] at h <;> subst h <;> rfl

/-- The operands of a binary operation as selection accepts them, holding their words. This is
proof-only evidence. -/
structure Operands (ctx : SelCtx) (lhs rhs : Lin.Operand (Loc Reg)) (x y : BitVec 64)
    (state : MachState) : Prop where
  /-- the left operand is an allocatable register, a spill slot or an immediate -/
  lhsOk : target.OperandOk ctx.frame lhs
  /-- so is the right -/
  rhsOk : target.OperandOk ctx.frame rhs
  /-- the left operand holds `x` -/
  lhsHeld : target.srcValue state (ctx.src lhs) = some x
  /-- the right operand holds `y` -/
  rhsHeld : target.srcValue state (ctx.src rhs) = some y

/-- **The ALU pattern** computes in the destination's register when the right operand does not
read it, and otherwise in `r11`. -/
theorem bin_alu {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {state : MachState} {dst : Loc Reg}
    {op : BinOp} {aluOp : AluOp} {lhs rhs : Lin.Operand (Loc Reg)} {x y : BitVec 64}
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame dst)
    (operands : Operands ctx lhs rhs x y state) (hop : aluOpOf op = some aluOp) :
    BinDone ctx pc base (ctx.spot dst) (selectAlu aluOp (ctx.spot dst) (ctx.src lhs) (ctx.src rhs))
      (op.eval x y) state := by
  -- the register `t` the pattern computes in
  have withTarget : ∀ t : Reg, t ≠ .r10 → t ≠ .rsp → (∀ r, ctx.src rhs = .loc (.reg r) → r ≠ t) →
      (t = .r11 ∨ ctx.spot dst = .reg t) →
      BinDone ctx pc base (ctx.spot dst) (moveTo (.reg t) (ctx.src lhs) ++
        (toAluSrc .r10 (ctx.src rhs)).code ++ [aluInstr aluOp t (toAluSrc .r10 (ctx.src rhs)).operand] ++
        moveTo (ctx.spot dst) (.loc (.reg t))) (op.eval x y) state := by
    intro t t10 tRsp rhsNot tOk
    refine binDone_of body (dstOk_spot ok) ⟨?_, ?_, tOk⟩
    · cases h : (toAluSrc .r10 (ctx.src rhs)).operand <;>
        simp_all [moveTo_keepsRsp, toAluSrc_keepsRsp, aluInstr, keepsRsp]
    obtain ⟨m1, run1, held1, writes1⟩ := run_moveTo_reg t (ctx.src lhs) operands.lhsHeld
    obtain ⟨m2, run2, held2, writes2⟩ := run_toAluSrc .r10 (ctx.src rhs) (value := y) (by
      rw [srcValue_kept writes1 body.defined _ fun r h => by
        rcases h with e | rfl
        · simpa using rhsNot r e
        · simpa using tRsp.symm]
      exact operands.rhsHeld)
    have held1' : m2.regs t = some x := (writes_kept writes2 (by simpa using t10)).trans held1
    refine ⟨{ m2.setReg t (op.eval x y) with flags := (aluOp.eval x y).flags, rip := m2.rip },
      ?_, patDone_of (writes_trans (writes_trans writes1 writes2)
        (writes_ripFlags (writes_setReg m2 t _) _ _)) (fun r hr => ?_) ?_,
      by simp [MachState.setReg]⟩
    · rw [run_append, run_append, run1, Option.bind_some, run2, Option.bind_some]
      simp only [run_cons, exec_aluInstr aluOp t _ m2.rip held1' held2,
        aluOpOf_value op aluOp x y hop, Option.bind_some, run_nil]
    · simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with (rfl | rfl) | rfl <;> first | exact .inl rfl | exact tOk.elim (.inr ∘ .inl) (.inr ∘ .inr)
    · exact fun e => dstOk_ne_rsp (dstOk_spot ok) _ e rfl
  have r11Ok : ∀ r, ctx.src rhs = .loc (.reg r) → r ≠ .r11 :=
    fun r e => (src_reg_ok operands.rhsOk r e).2.2
  cases dst with
  | stack n =>
    exact withTarget .r11 (by decide) (by decide) r11Ok (.inl rfl)
  | reg d =>
    have dOk := allocatable_ne ok
    by_cases reads : (ctx.src rhs).reads (.reg d) = true
    · simpa [selectAlu, Backend.SelCtx.spot, reads] using
        withTarget .r11 (by decide) (by decide) r11Ok (.inl rfl)
    · simpa [selectAlu, Backend.SelCtx.spot, reads] using withTarget d dOk.2.1 dOk.1
        (fun r e same => by subst same; simp [e, Src.reads] at reads) (.inr rfl)

/-- A register a pattern need not give back is dead after it or its destination. -/
theorem keeps_false {ctx : SelCtx} {pc : Nat} {dst : Spot} {r : Reg}
    (keep : ctx.keeps pc dst r = false) :
    ctx.live.liveAfterAt pc (ctx.regNum r) = false ∨ dst = .reg r := by
  unfold Backend.SelCtx.keeps at keep
  cases h : ctx.live.liveAfterAt pc (ctx.regNum r)
  · exact .inl rfl
  · rw [h] at keep
    cases dst with
    | reg d => simp [Backend.Spot.isReg] at keep; simp [keep]
    | slot => simp [Backend.Spot.isReg] at keep

/-- Code that writes `r10`, `r11`, the destination's register, registers the pattern need not give
back and registers it gave back, but neither `rsp` nor memory other than `words`, writes as a
pattern may. -/
theorem patDone_mk {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {dst : Spot} {state mid : MachState}
    {regs : List Reg} {words : List Nat} (writes : target.Writes regs words state mid)
    (notRsp : Reg.rsp ∉ regs)
    (which : ∀ r ∈ regs, r = .r10 ∨ r = .r11 ∨ dst = .reg r ∨
      (ctx.keeps pc dst r = false ∧ r ∉ calleeSaved) ∨ mid.regs r = state.regs r)
    (wordOk : ∀ w ∈ words, target.WordOk ctx.frame base dst w) :
    target.PatDone ctx pc base dst state mid := by
  refine ⟨regs, words, writes, notRsp, fun r hr => ?_, wordOk⟩
  rcases which r hr with rfl | rfl | rfl | ⟨keep, callee⟩ | same
  · exact .inr (.inl r10_scratch)
  · exact .inr (.inl r11_scratch)
  · exact .inl (List.mem_singleton_self _)
  · rcases keeps_false keep with dead | rfl
    · exact .inr (.inr (.inr (.inl ⟨dead, callee⟩)))
    · exact .inl (List.mem_singleton_self _)
  · exact .inr (.inr (.inr (.inr same)))

/-- **The multiplication pattern** computes the product in `r11`. -/
theorem bin_mul {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {state : MachState} {dst : Loc Reg}
    {lhs rhs : Lin.Operand (Loc Reg)} {x y : BitVec 64}
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame dst)
    (operands : Operands ctx lhs rhs x y state) :
    BinDone ctx pc base (ctx.spot dst) (selectMul (ctx.spot dst) (ctx.src lhs) (ctx.src rhs))
      (BinOp.eval .mul x y) state := by
  have r11Ok : ∀ r, ctx.src rhs = .loc (.reg r) → r ≠ .r11 :=
    fun r e => (src_reg_ok operands.rhsOk r e).2.2
  refine binDone_of body (dstOk_spot ok) ⟨by simp [moveTo_keepsRsp, toReg_keepsRsp, keepsRsp], ?_,
    .inl rfl⟩
  obtain ⟨m1, run1, held1, writes1⟩ := run_moveTo_reg .r11 (ctx.src lhs) operands.lhsHeld
  obtain ⟨m2, run2, held2, writes2⟩ := run_toReg .r10 (ctx.src rhs) (value := y) (by
    rw [srcValue_kept writes1 body.defined _ fun r h => by
      rcases h with e | rfl
      · simpa using r11Ok r e
      · decide]
    exact operands.rhsHeld)
  have held1' : m2.regs .r11 = some x := (writes_kept writes2 (by decide)).trans held1
  let overflow := (x * y).toInt != x.toInt * y.toInt
  refine ⟨{ m2.setReg .r11 (x * y) with
      flags := { zf := none, sf := none, cf := some overflow, of := some overflow }, rip := m2.rip },
    ?_, patDone_of (writes_trans (writes_trans writes1 writes2)
      (writes_ripFlags (writes_setReg m2 .r11 _) _ _)) (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl <;> simp)
      (fun e => dstOk_ne_rsp (dstOk_spot ok) _ e rfl), by simp [MachState.setReg, BinOp.eval]⟩
  rw [run_append, run_append, run1, Option.bind_some, run2, Option.bind_some]
  simp [execPlain, held1', held2, overflow]

/-- `setcc` after `cmp` gives the word Lin's comparison operation gives. -/
theorem condOfBinOp_eval (op : BinOp) (cond : Cond) (lhs rhs : BitVec 64)
    (h : condOfBinOp op = some cond) :
    ∃ holds, cond.eval (AluOp.eval .cmp lhs rhs).flags = some holds ∧
      (if holds then (1 : BitVec 64) else 0) = op.eval lhs rhs := by
  cases op <;> simp [condOfBinOp] at h <;> subst h
  · exact ⟨_, cmp_flags .eq lhs rhs, by simp [BinOp.eval, Lin.Cmp.eval]⟩
  · exact ⟨_, cmp_flags .ne lhs rhs, by simp [BinOp.eval, Lin.Cmp.eval]⟩
  · exact ⟨_, cmp_flags .ult lhs rhs, by simp [BinOp.eval, Lin.Cmp.eval]⟩
  · exact ⟨_, cmp_flags .ule lhs rhs, by simp [BinOp.eval, Lin.Cmp.eval]⟩

/-- **The comparison pattern** sets `r11` from the flags of `cmp`. -/
theorem bin_setcc {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {state : MachState} {dst : Loc Reg}
    {op : BinOp} {cond : Cond} {lhs rhs : Lin.Operand (Loc Reg)} {x y : BitVec 64}
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame dst)
    (operands : Operands ctx lhs rhs x y state) (hop : condOfBinOp op = some cond) :
    BinDone ctx pc base (ctx.spot dst) (selectSetcc cond (ctx.spot dst) (ctx.src lhs) (ctx.src rhs))
      (op.eval x y) state := by
  obtain ⟨mid, ran, lhsReg, rhsOp, writes⟩ := run_operands body.defined operands.lhsHeld
    operands.rhsHeld (fun r e => e.elim (fun e => (src_reg_ok operands.lhsOk r e).2)
      (fun e => (src_reg_ok operands.rhsOk r e).2))
  obtain ⟨holds, evals, word⟩ := condOfBinOp_eval op cond x y hop
  have lhsNotRsp : (toReg .r11 (ctx.src lhs)).reg ≠ .rsp := by
    rcases h : ctx.src lhs with (r | n) | imm
    · simp only [toReg]; exact (src_reg_ok operands.lhsOk r h).1
    all_goals simp [toReg]
  refine binDone_of body (dstOk_spot ok) ⟨?_, ?_, .inl rfl⟩
  · have := toReg_keepsRsp (ctx.src lhs) (by decide : Reg.r11 ≠ .rsp)
    have := toAluSrc_keepsRsp (ctx.src rhs) (by decide : Reg.r10 ≠ .rsp)
    cases h : (toAluSrc .r10 (ctx.src rhs)).operand <;> simp_all [aluInstr, keepsRsp]
  let flagged : MachState := { mid with flags := (AluOp.eval .cmp x y).flags, rip := mid.rip }
  refine ⟨{ flagged.setReg .r11 (if holds then 1 else 0) with rip := flagged.rip }, ?_,
    patDone_of (writes_trans (writes_ripFlags writes _ _) (writes_rip (writes_setReg flagged .r11 _) _))
      (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl <;> simp) (fun e => dstOk_ne_rsp (dstOk_spot ok) _ e rfl),
    by simp [MachState.setReg]; exact word⟩
  rw [run_append, ran, Option.bind_some]
  have cmpNone : (AluOp.eval .cmp x y).value = none := rfl
  simp only [run_cons, exec_aluInstr .cmp _ _ mid.rip lhsReg rhsOp, cmpNone, Option.bind_some]
  simp [execPlain, flagged, evals]

/-- The count `shl r, cl` uses, the low byte of `rcx` modulo 64, is the count modulo 64, and the
shift computes Lin's. -/
theorem shift_value (sop : ShiftOp) (op : BinOp)
    (hop : (op = .shl ∧ sop = .shl) ∨ (op = .shr ∧ sop = .shr)) (value rhs : BitVec 64)
    (flags : Flags) : (sop.eval value (rhs.toNat % 64) flags).value = op.eval value rhs := by
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [ShiftOp.eval, BinOp.eval] <;>
    split <;> simp_all

/-- **The shift patterns**: by an immediate count, or by `cl`, keeping `rcx` in `r10` meanwhile
when it is needed afterwards. -/
theorem bin_shift {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {state : MachState} {dst : Loc Reg}
    {op : BinOp} {sop : ShiftOp} {lhs rhs : Lin.Operand (Loc Reg)} {x y : BitVec 64}
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame dst)
    (operands : Operands ctx lhs rhs x y state)
    (kept : target.KeptHeld ctx pc (ctx.spot dst) state)
    (hop : (op = .shl ∧ sop = .shl) ∨ (op = .shr ∧ sop = .shr)) :
    BinDone ctx pc base (ctx.spot dst)
      (selectShift (ctx.keeps pc (ctx.spot dst) .rcx) sop (ctx.spot dst) (ctx.src lhs) (ctx.src rhs))
      (op.eval x y) state := by
  have notRsp : ctx.spot dst ≠ .reg .rsp := fun e => dstOk_ne_rsp (dstOk_spot ok) _ e rfl
  obtain ⟨m1, run1, held1, writes1⟩ := run_moveTo_reg .r11 (ctx.src lhs) operands.lhsHeld
  have rhsKept : ∀ (regs : List Reg) (mid : MachState),
      target.Writes ((.r11 :: regs : List Reg)) [] state mid →
      .rsp ∉ regs → (∀ r, ctx.src rhs = .loc (.reg r) → r ∉ regs) →
      target.srcValue mid (ctx.src rhs) = some y := fun regs mid writes noRsp notIn => by
    rw [srcValue_kept writes body.defined _ fun r h => by
      rcases h with e | rfl
      · simpa [(src_reg_ok operands.rhsOk r e).2.2] using notIn r e
      · simpa using noRsp]
    exact operands.rhsHeld
  cases hrhs : ctx.src rhs with
  | imm count =>
    -- a shift by an immediate takes the count modulo 64
    have value := shift_value sop op hop x (BitVec.ofNat 64 count) m1.flags
    simp only [BitVec.toNat_ofNat, show count % 2 ^ 64 % 64 = count % 64 by omega] at value
    have hy := operands.rhsHeld
    rw [hrhs] at hy
    simp only [SelTarget.srcValue, Option.some.injEq] at hy
    subst hy
    refine binDone_of body (dstOk_spot ok) ⟨by simp [moveTo_keepsRsp, keepsRsp], ?_, .inl rfl⟩
    refine ⟨{ m1.setReg .r11 (op.eval x (BitVec.ofNat 64 count)) with
        flags := (sop.eval x (count % 64) m1.flags).flags, rip := m1.rip },
      by simp [run_append, run1, execPlain, held1, value], patDone_of
        (writes_trans writes1 (writes_ripFlags (writes_setReg m1 .r11 _) _ _))
        (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> simp) notRsp,
      by simp [MachState.setReg]⟩
  | loc spot =>
    -- a shift by `cl`: the count into `rcx`, which waits in `r10` when it is kept
    have shiftStep : ∀ m : MachState, m.regs .r11 = some x → m.regs .rcx = some y →
        execPlain m m.rip (.shiftCL sop .r11) = some { m.setReg .r11 (op.eval x y) with
          flags := (sop.eval x (y.toNat % 64) m.flags).flags, rip := m.rip } := by
      intro m hx hy
      simp [execPlain, hx, hy, shift_value sop op hop]
    have spotOk : ∀ r, spot = .reg r → r ≠ .rsp ∧ r ≠ .r10 ∧ r ≠ .r11 := fun r e =>
      src_reg_ok operands.rhsOk r (by rw [hrhs, e])
    have hy1 := rhsKept [] m1 writes1 (by simp) (by simp)
    rw [hrhs] at hy1
    simp only [selectShift, finish]
    rw [show ∀ (a b c d e : List Instr), a ++ b ++ c ++ d ++ e ++ moveTo (ctx.spot dst) (.loc (.reg .r11)) =
      (a ++ b ++ c ++ d ++ e) ++ moveTo (ctx.spot dst) (.loc (.reg .r11)) from fun _ _ _ _ _ => rfl]
    refine binDone_of body (dstOk_spot ok) ⟨?_, ?_, .inl rfl⟩
    · cases ctx.keeps pc (ctx.spot dst) .rcx <;> simp [moveTo_keepsRsp, keepsRsp]
    cases hkeep : ctx.keeps pc (ctx.spot dst) .rcx
    · -- `rcx` is dead after the instruction or its destination
      obtain ⟨m2, run2, held2, writes2⟩ := run_moveTo_reg .rcx (.loc spot) hy1
      have held1' : m2.regs .r11 = some x := (writes_kept writes2 (by decide)).trans held1
      refine ⟨{ m2.setReg .r11 (op.eval x y) with
          flags := (sop.eval x (y.toNat % 64) m2.flags).flags, rip := m2.rip }, ?_,
        patDone_mk (writes_trans (writes_trans writes1 writes2)
          (writes_ripFlags (writes_setReg m2 .r11 (op.eval x y)) _ _)) (by simp)
          (fun r hr => ?_) (by simp), by simp [MachState.setReg]⟩
      · simp only [Bool.false_eq_true, ite_false, List.append_nil]
        rw [run_append, run_append, run1, Option.bind_some, run2, Option.bind_some]
        simp [shiftStep m2 held1' held2]
      · simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with (rfl | rfl) | rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inr (.inl ⟨hkeep, by decide⟩)))
        · exact .inr (.inl rfl)
    · -- `rcx` is live after the instruction and not its destination: it waits in `r10`
      obtain ⟨c, rcxHeld⟩ := Option.isSome_iff_exists.mp (kept .rcx hkeep)
      have rcx1 : m1.regs .rcx = some c := (writes_kept writes1 (by decide)).trans rcxHeld
      let m2 : MachState := { m1.setReg .r10 c with rip := m1.rip }
      have writes2 : target.Writes ([.r10] : List Reg) [] m1 m2 := writes_rip (writes_setReg m1 .r10 c) _
      have hy2 : target.srcValue m2 (.loc spot) = some y :=
        (srcValue_kept writes2 (writes1.defined body.defined) _ fun r h => by
          rcases h with e | rfl
          · simpa using (spotOk r (by cases e; rfl)).2.1
          · decide).trans hy1
      obtain ⟨m3, run3, held3, writes3⟩ := run_moveTo_reg .rcx (.loc spot) hy2
      have held1' : m3.regs .r11 = some x := by
        rw [writes_kept writes3 (by decide)]; simpa [m2, MachState.setReg] using held1
      let m4 : MachState := { m3.setReg .r11 (op.eval x y) with
        flags := (sop.eval x (y.toNat % 64) m3.flags).flags, rip := m3.rip }
      have saved : m4.regs .r10 = some c := by
        simp only [m4, MachState.setReg]
        rw [ite_eq_right (by decide), writes_kept writes3 (by decide)]; simp [m2, MachState.setReg]
      refine ⟨{ m4.setReg .rcx c with rip := m4.rip }, ?_,
        patDone_mk (writes_trans (writes_trans (writes_trans (writes_trans writes1 writes2) writes3)
          (writes_ripFlags (writes_setReg m3 .r11 (op.eval x y)) _ _))
          (writes_rip (writes_setReg m4 .rcx c) _)) (by simp) (fun r hr => ?_) (by simp),
        by simp [m4, MachState.setReg]⟩
      · have step2 : execPlain m1 m1.rip (.movRR .r10 .rcx) = some m2 := by
          simp [execPlain, rcx1, m2]
        have step4 : execPlain m3 m3.rip (.shiftCL sop .r11) = some m4 := shiftStep m3 held1' held3
        have step5 : execPlain m4 m4.rip (.movRR .rcx .r10) = some { m4.setReg .rcx c with rip := m4.rip } := by
          simp [execPlain, saved]
        simp only [ite_true]
        rw [run_append, run_append, run_append, run_append, run1, Option.bind_some]
        simp only [run_cons, run_nil, step2, Option.bind_some, run3, step4, step5]
      · simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with (((rfl | rfl) | rfl) | rfl) | rfl
        · exact .inr (.inl rfl)
        · exact .inl rfl
        · exact .inr (.inr (.inr (.inr (by simp [MachState.setReg]; exact rcxHeld.symm))))
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inr (.inr (by simp [MachState.setReg]; exact rcxHeld.symm))))

end Millipede.X64.Sel
