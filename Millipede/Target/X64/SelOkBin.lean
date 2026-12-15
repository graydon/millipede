module

public import Millipede.Target.X64.SelOkPieces

/-!
# x86-64's binary operations

Every pattern of a binary operation but division runs straight: its code before the last move
`Computes` the value, which `bin_alu`, `bin_mul`, `bin_setcc` and `bin_shift` show. The signed
comparisons read `cmp`'s flags by `cmp_flags_signed`.
-/

@[expose] public section

namespace Millipede.X64.Sel

open Millipede.Backend
open Millipede.Backend.SelTarget (Writes)
open Millipede.Lin (Loc)
open Millipede.Flat (BinOp)

/-- What `bin_runs` concludes of the code `code` of a pattern that puts `value` in `dst`. -/
def BinDone (ctx : SelCtx) (pc : Nat) (base : BitVec 64) (dst : Spot) (code : List Instr)
    (value : BitVec 64) (state : MachState) : Prop :=
  ∃ steps next, steps ≤ code.length ∧
    target.CodeStepsIn code base.toNat base.toNat steps 0 state code.length next ∧
    next.regs .rsp = some base ∧ target.spotValue next dst = some value ∧
    target.PatDone ctx pc base dst state next

/-- A state whose `rsp` is `base` has it in `[base, base]`. -/
theorem spIn_base {base : BitVec 64} {state : MachState} (sp : state.regs .rsp = some base) :
    target.SpIn base.toNat base.toNat state :=
  ⟨base, sp, Nat.le_refl _, Nat.le_refl _⟩

/-- A list of instructions sits in itself from its start. -/
theorem pieceAt_self (code : List Instr) : SelTarget.PieceAt code code 0 :=
  fun i h => by rw [Nat.zero_add]; exact List.getElem?_eq_getElem h

/-- **A pattern whose code before its last move computes the value runs**, as `BinDone` says. -/
theorem binDone_of {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {dst : Spot} {pre : List Instr}
    {res : Reg} {value : BitVec 64} {state : MachState}
    (body : target.InBody base ctx.frame.stackBytes state)
    (ok : target.DstOk ctx.frame.stackBytes dst) (computes : Computes ctx pc base dst pre res value state) :
    BinDone ctx pc base dst (pre ++ moveTo dst (.loc (.reg res))) value state := by
  obtain ⟨next, straight, value', done'⟩ := finish_runs body ok computes
  have steps := straight.codeSteps (pieceAt_self _) (spIn_base body.sp)
  rw [Nat.zero_add] at steps
  exact ⟨_, next, Nat.le_refl _, steps, straight.sp.trans body.sp, value', done'⟩

/-! ## Operations that run straight -/

/-- Accepted operands holding their words. This is proof-only evidence. -/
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

/-- The register `inPlace` gives is neither `r10` nor `rsp` nor the right operand's, and it is
`r11` or the destination's. -/
theorem inPlace_ok {ctx : SelCtx} {dst : Loc Reg} {rhs : Lin.Operand (Loc Reg)}
    (ok : target.LocOk ctx.frame dst) (rhsOk : target.OperandOk ctx.frame rhs) :
    inPlace (ctx.spot dst) (ctx.src rhs) ≠ .r10 ∧ inPlace (ctx.spot dst) (ctx.src rhs) ≠ .rsp ∧
      (∀ r, ctx.src rhs = .loc (.reg r) → r ≠ inPlace (ctx.spot dst) (ctx.src rhs)) ∧
      (inPlace (ctx.spot dst) (ctx.src rhs) = .r11 ∨
        ctx.spot dst = .reg (inPlace (ctx.spot dst) (ctx.src rhs))) := by
  have r11Ok : ∀ r, ctx.src rhs = .loc (.reg r) → r ≠ .r11 :=
    fun r e => (src_reg_ok rhsOk r e).2.2
  cases dst with
  | stack n =>
    simp only [Backend.SelCtx.spot, inPlace]
    exact ⟨by decide, by decide, r11Ok, by simp⟩
  | reg d =>
    have dOk := allocatable_ne ok
    by_cases reads : (ctx.src rhs).reads (.reg d) = true
    · simpa [inPlace, Backend.SelCtx.spot, reads] using r11Ok
    · simp only [Backend.SelCtx.spot, inPlace, reads, Bool.false_eq_true, ite_false]
      exact ⟨dOk.2.1, dOk.1, fun r e same => by subst same; simp [e, Src.reads] at reads,
        by simp⟩

/-- **The ALU pattern** computes in the destination's register, or in `r11` when `rhs` reads it. -/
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
    obtain ⟨m2, run2, held2, writes2⟩ := run_toAluSrc .r10 (ctx.src rhs) ((srcValue_kept writes1
      body.defined (fun r e => by simpa using rhsNot r e) (by simpa using tRsp.symm)).trans
      operands.rhsHeld)
    have held1' : m2.regs t = some x := (writes_kept writes2 (by simpa using t10)).trans held1
    have value : (aluOp.eval x y).value = some (op.eval x y) := by
      cases op <;> simp [aluOpOf] at hop <;> subst hop <;> rfl
    refine ⟨{ m2.setReg t (op.eval x y) with flags := (aluOp.eval x y).flags, rip := m2.rip },
      ?_, patDone_of (writes_trans (writes_trans writes1 writes2)
        (writes_ripFlags (writes_setReg m2 t _) _ _)) (fun r hr => ?_)
        (fun e => dstOk_ne_rsp (dstOk_spot ok) _ e rfl), by simp [MachState.setReg]⟩
    · rw [run_append, run_append, run1, Option.bind_some, run2, Option.bind_some]
      simp only [run_cons, exec_aluInstr aluOp t _ m2.rip held1' held2, value, Option.bind_some,
        run_nil]
    · simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with (rfl | rfl) | rfl <;> first | exact .inl rfl | exact tOk.elim (.inr ∘ .inl) (.inr ∘ .inr)
  obtain ⟨t10, tRsp, rhsNot, tOk⟩ := inPlace_ok ok operands.rhsOk
  exact withTarget _ t10 tRsp rhsNot tOk

/-- The 32-bit move's zero extension is the mask of the low half. -/
theorem setWidth_low32 (x : BitVec 64) :
    (x.setWidth 32).setWidth 64 = x &&& BitVec.ofNat 64 (2 ^ 32 - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (2 ^ 32 - 1) % 2 ^ 64 = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **The pattern of a mask of the low half** zero-extends with the 32-bit move into the
destination's register or `r11`. -/
theorem bin_low32 {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {state : MachState} {dst : Loc Reg}
    {src : Lin.Operand (Loc Reg)} {x : BitVec 64}
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame dst)
    (held : target.srcValue state (ctx.src src) = some x) :
    BinDone ctx pc base (ctx.spot dst) (selectLow32 (ctx.spot dst) (ctx.src src))
      (x &&& BitVec.ofNat 64 (2 ^ 32 - 1)) state := by
  obtain ⟨resNotRsp, resOk⟩ := resultReg_ok (dstOk_spot ok)
  obtain ⟨m1, run1, held1, writes1⟩ := run_toReg (resultReg (ctx.spot dst)) (ctx.src src) held
  refine binDone_of body (dstOk_spot ok) ⟨by simp [toReg_keepsRsp _ resNotRsp, keepsRsp, resNotRsp],
    ⟨{ m1.setReg (resultReg (ctx.spot dst)) ((x.setWidth 32).setWidth 64) with rip := m1.rip },
      by simp [run_append, run1, execPlain, held1],
      patDone_of (writes_trans writes1 (writes_rip (writes_setReg m1 _ _) _)) (fun r hr => by
        obtain rfl : r = resultReg (ctx.spot dst) := by simpa using hr
        exact resOk.elim (.inr ∘ .inl) (.inr ∘ .inr)) (fun e => dstOk_ne_rsp (dstOk_spot ok) _ e rfl),
      by simp [MachState.setReg, setWidth_low32]⟩, resOk⟩

/-- Code that writes scratch registers, the destination's, registers it need not or did give back,
and no memory but `words`, writes as a pattern may. -/
theorem patDone_mk {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {dst : Spot} {state mid : MachState}
    {regs : List Reg} {words : List Nat} (writes : target.Writes regs words state mid)
    (notRsp : Reg.rsp ∉ regs)
    (which : ∀ r ∈ regs, r = .r10 ∨ r = .r11 ∨ dst = .reg r ∨
      (ctx.keeps pc dst r = false ∧ r ∉ calleeSaved) ∨ mid.regs r = state.regs r)
    (wordOk : ∀ w ∈ words, target.WordOk ctx.frame base dst w) :
    target.PatDone ctx pc base dst state mid := by
  refine ⟨regs, words, writes, notRsp, fun r hr => ?_, wordOk⟩
  rcases which r hr with rfl | rfl | rfl | ⟨keep, callee⟩ | same
  · exact .inr (.inl r10_r11_scratch.1)
  · exact .inr (.inl r10_r11_scratch.2)
  · exact .inl (List.mem_singleton_self _)
  · unfold Backend.SelCtx.keeps at keep
    cases h : ctx.live.liveAfterAt pc (ctx.regNum r)
    · exact .inr (.inr (.inr (.inl ⟨h, callee⟩)))
    · cases dst <;> simp [Backend.Spot.isReg, h] at keep
      obtain rfl := beq_iff_eq.mp keep; exact .inl (List.mem_singleton_self _)
  · exact .inr (.inr (.inr (.inr same)))

/-- **The multiplication pattern** computes the product in `inPlace`'s register. -/
theorem bin_mul {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {state : MachState} {dst : Loc Reg}
    {lhs rhs : Lin.Operand (Loc Reg)} {x y : BitVec 64}
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame dst)
    (operands : Operands ctx lhs rhs x y state) :
    BinDone ctx pc base (ctx.spot dst) (selectMul (ctx.spot dst) (ctx.src lhs) (ctx.src rhs))
      (BinOp.eval .mul x y) state := by
  obtain ⟨t10, tRsp, rhsNot, tOk⟩ := inPlace_ok ok operands.rhsOk
  refine binDone_of body (dstOk_spot ok) ⟨by simp [moveTo_keepsRsp (.reg _) (ctx.src lhs)
    (fun d e => by injection e with e; subst e; exact tRsp), toReg_keepsRsp, keepsRsp, tRsp], ?_,
    tOk⟩
  obtain ⟨m1, run1, held1, writes1⟩ :=
    run_moveTo_reg (inPlace (ctx.spot dst) (ctx.src rhs)) (ctx.src lhs) operands.lhsHeld
  obtain ⟨m2, run2, held2, writes2⟩ := run_toReg .r10 (ctx.src rhs) ((srcValue_kept writes1
    body.defined (fun r e => by simpa using rhsNot r e) (by simpa using tRsp.symm)).trans
    operands.rhsHeld)
  have held1' : m2.regs (inPlace (ctx.spot dst) (ctx.src rhs)) = some x :=
    (writes_kept writes2 (by simpa using t10)).trans held1
  let overflow := (x * y).toInt != x.toInt * y.toInt
  refine ⟨{ m2.setReg (inPlace (ctx.spot dst) (ctx.src rhs)) (x * y) with
      flags := { zf := none, sf := none, cf := some overflow, of := some overflow }, rip := m2.rip },
    ?_, patDone_of (writes_trans (writes_trans writes1 writes2)
      (writes_ripFlags (writes_setReg m2 _ _) _ _)) (fun r hr => ?_)
      (fun e => dstOk_ne_rsp (dstOk_spot ok) _ e rfl), by simp [MachState.setReg, BinOp.eval]⟩
  rotate_left
  · simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with (rfl | rfl) | rfl <;> first | exact .inl rfl | exact tOk.elim (.inr ∘ .inl) (.inr ∘ .inr)
  rw [run_append, run_append, run1, Option.bind_some, run2, Option.bind_some]
  simp [execPlain, held1', held2, overflow]

/-- `cmp` sets the signed conditions `l` and `le` as the signed comparisons of its operands. -/
theorem cmp_flags_signed (lhs rhs : BitVec 64) :
    Cond.l.eval (AluOp.eval .cmp lhs rhs).flags = some (lhs.slt rhs) ∧
      Cond.le.eval (AluOp.eval .cmp lhs rhs).flags = some (lhs.sle rhs) := by
  -- `slt` is the sign of the difference unless it overflowed, as `SF ≠ OF` reads it
  have less : ((lhs - rhs).msb != (lhs.msb != rhs.msb && (lhs - rhs).msb != lhs.msb)) =
      lhs.slt rhs := by
    rw [BitVec.slt_eq_ult, BitVec.ult]
    simp only [BitVec.msb_eq_decide, BitVec.toNat_sub]
    by_cases a : 2 ^ 63 ≤ lhs.toNat <;> by_cases b : 2 ^ 63 ≤ rhs.toNat <;>
      by_cases c : 2 ^ 63 ≤ (2 ^ 64 - rhs.toNat + lhs.toNat) % 2 ^ 64 <;>
      by_cases d : lhs.toNat < rhs.toNat <;> simp [a, b, c, d] <;> omega
  have zero : (lhs - rhs == 0#64) = (lhs == rhs) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq, BitVec.toNat_sub]; omega
  simp [Cond.eval, AluOp.eval, resultFlags, BitVec.sle_eq_slt_or_eq, ← less, Bool.or_comm]
  rw [zero]

/-- **The comparison pattern** sets the destination's register or `r11` from the flags of `cmp`, as
`cmp_flags` reads them. -/
theorem bin_setcc {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {state : MachState} {dst : Loc Reg}
    {op : BinOp} {cond : Cond} {lhs rhs : Lin.Operand (Loc Reg)} {x y : BitVec 64}
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame dst)
    (operands : Operands ctx lhs rhs x y state) (hop : condOfBinOp op = some cond) :
    BinDone ctx pc base (ctx.spot dst) (selectSetcc cond (ctx.spot dst) (ctx.src lhs) (ctx.src rhs))
      (op.eval x y) state := by
  obtain ⟨mid, ran, lhsReg, rhsOp, writes⟩ := run_operands body.defined operands.lhsHeld
    operands.rhsHeld (fun r e => e.elim (fun e => (src_reg_ok operands.lhsOk r e).2)
      (fun e => (src_reg_ok operands.rhsOk r e).2))
  obtain ⟨holds, evals, word⟩ : ∃ holds, cond.eval (AluOp.eval .cmp x y).flags = some holds ∧
      (if holds then (1 : BitVec 64) else 0) = op.eval x y := by
    cases op <;> simp [condOfBinOp] at hop <;> subst hop
    · exact ⟨_, cmp_flags .eq x y, by simp [BinOp.eval, Lin.Cmp.eval]⟩
    · exact ⟨_, cmp_flags .ne x y, by simp [BinOp.eval, Lin.Cmp.eval]⟩
    · exact ⟨_, cmp_flags .ult x y, by simp [BinOp.eval, Lin.Cmp.eval]⟩
    · exact ⟨_, cmp_flags .ule x y, by simp [BinOp.eval, Lin.Cmp.eval]⟩
    · exact ⟨_, (cmp_flags_signed x y).1, by simp [BinOp.eval]⟩
    · exact ⟨_, (cmp_flags_signed x y).2, by simp [BinOp.eval]⟩
  obtain ⟨resNotRsp, resOk⟩ := resultReg_ok (dstOk_spot ok)
  refine binDone_of body (dstOk_spot ok) ⟨?_, ?_, resOk⟩
  · have := toReg_keepsRsp (ctx.src lhs) (by decide : Reg.r11 ≠ .rsp)
    have := toAluSrc_keepsRsp (ctx.src rhs) (by decide : Reg.r10 ≠ .rsp)
    have := (toReg_ne operands.lhsOk).1
    cases h : (toAluSrc .r10 (ctx.src rhs)).operand <;> simp_all [aluInstr, keepsRsp]
  let flagged : MachState := { mid with flags := (AluOp.eval .cmp x y).flags, rip := mid.rip }
  refine ⟨{ flagged.setReg (resultReg (ctx.spot dst)) (if holds then 1 else 0) with rip := flagged.rip },
    ?_, patDone_of (writes_trans (writes_ripFlags writes _ _)
      (writes_rip (writes_setReg flagged (resultReg (ctx.spot dst)) _) _)) (fun r hr => ?_)
      (fun e => dstOk_ne_rsp (dstOk_spot ok) _ e rfl), by simp [MachState.setReg]; exact word⟩
  rotate_left
  · simp at hr
    rcases hr with rfl | rfl | rfl <;> first | exact .inl rfl | exact .inr (.inl rfl) |
      exact resOk.elim (.inr ∘ .inl) (.inr ∘ .inr)
  rw [run_append, ran, Option.bind_some]
  have cmpNone : (AluOp.eval .cmp x y).value = none := rfl
  simp only [run_cons, exec_aluInstr .cmp _ _ mid.rip lhsReg rhsOp, cmpNone, Option.bind_some]
  simp [execPlain, flagged, evals]

/-- **The shift patterns**, by an immediate or by `cl`, keeping a live `rcx` in `r10`. -/
theorem bin_shift {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {state : MachState} {dst : Loc Reg}
    {op : BinOp} {sop : ShiftOp} {lhs rhs : Lin.Operand (Loc Reg)} {x y : BitVec 64}
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame dst)
    (operands : Operands ctx lhs rhs x y state)
    (kept : target.KeptHeld ctx pc (ctx.spot dst) state)
    (hop : (op = .shl ∧ sop = .shl) ∨ (op = .shr ∧ sop = .shr) ∨ (op = .sar ∧ sop = .sar)) :
    BinDone ctx pc base (ctx.spot dst)
      (selectShift (ctx.keeps pc (ctx.spot dst) .rcx) sop (ctx.spot dst) (ctx.src lhs) (ctx.src rhs))
      (op.eval x y) state := by
  have notRsp : ctx.spot dst ≠ .reg .rsp := fun e => dstOk_ne_rsp (dstOk_spot ok) _ e rfl
  have shiftValue : ∀ (value rhs : BitVec 64) (flags : Flags),
      (sop.eval value (rhs.toNat % 64) flags).value = op.eval value rhs := fun value rhs flags => by
    rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [ShiftOp.eval, BinOp.eval] <;>
      split <;> simp_all
  obtain ⟨m1, run1, held1, writes1⟩ := run_moveTo_reg .r11 (ctx.src lhs) operands.lhsHeld
  have hy1 := (srcValue_kept writes1 body.defined (fun r e => by
    simpa using (src_reg_ok operands.rhsOk r e).2.2) (by decide)).trans operands.rhsHeld
  cases hrhs : ctx.src rhs with
  | imm count =>
    -- the shift runs in the destination's register, or in `r11` for a destination in memory
    obtain ⟨resNotRsp, resOk⟩ := resultReg_ok (dstOk_spot ok)
    obtain ⟨m1, run1, held1, writes1⟩ :=
      run_moveTo_reg (resultReg (ctx.spot dst)) (ctx.src lhs) operands.lhsHeld
    -- a shift by an immediate takes the count modulo 64
    have value := shiftValue x (BitVec.ofNat 64 count) m1.flags
    simp only [BitVec.toNat_ofNat, show count % 2 ^ 64 % 64 = count % 64 by omega] at value
    have hy := operands.rhsHeld
    simp only [hrhs, SelTarget.srcValue, Option.some.injEq] at hy
    subst hy
    refine binDone_of body (dstOk_spot ok) ⟨by simp [moveTo_keepsRsp (.reg (resultReg (ctx.spot dst)))
      (ctx.src lhs) (fun d e => by injection e with e; subst e; exact resNotRsp), keepsRsp,
      resNotRsp], ?_, resOk⟩
    refine ⟨{ m1.setReg (resultReg (ctx.spot dst)) (op.eval x (BitVec.ofNat 64 count)) with
        flags := (sop.eval x (count % 64) m1.flags).flags, rip := m1.rip },
      by simp [run_append, run1, execPlain, held1, value], patDone_of
        (writes_trans writes1 (writes_ripFlags (writes_setReg m1 _ _) _ _))
        (fun r hr => by
          obtain rfl : r = resultReg (ctx.spot dst) := by simpa using hr
          exact resOk.elim (.inr ∘ .inl) (.inr ∘ .inr)) notRsp,
      by simp [MachState.setReg]⟩
  | loc spot =>
    -- a shift by `cl`: the count into `rcx`, which waits in `r10` when it is kept
    have shiftStep : ∀ m : MachState, m.regs .r11 = some x → m.regs .rcx = some y →
        execPlain m m.rip (.shiftCL sop .r11) = some { m.setReg .r11 (op.eval x y) with
          flags := (sop.eval x (y.toNat % 64) m.flags).flags, rip := m.rip } := by
      intro m hx hy
      simp [execPlain, hx, hy, shiftValue]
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
        rcases hr with (rfl | rfl) | rfl <;>
          first | exact .inr (.inl rfl) | exact .inr (.inr (.inr (.inl ⟨hkeep, by decide⟩)))
    · -- `rcx` is live after the instruction and not its destination: it waits in `r10`
      obtain ⟨c, rcxHeld⟩ := Option.isSome_iff_exists.mp (kept .rcx hkeep)
      have rcx1 : m1.regs .rcx = some c := (writes_kept writes1 (by decide)).trans rcxHeld
      let m2 : MachState := { m1.setReg .r10 c with rip := m1.rip }
      have writes2 : target.Writes ([.r10] : List Reg) [] m1 m2 := writes_rip (writes_setReg m1 .r10 c) _
      obtain ⟨m3, run3, held3, writes3⟩ := run_moveTo_reg .rcx (.loc spot) ((srcValue_kept writes2
        (writes1.defined body.defined) (fun r e => by
          simpa using (src_reg_ok operands.rhsOk r (by rw [hrhs, e])).2.1) (by decide)).trans hy1)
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
        rcases hr with (((rfl | rfl) | rfl) | rfl) | rfl <;> first
          | exact .inl rfl | exact .inr (.inl rfl)
          | exact .inr (.inr (.inr (.inr (by simp [MachState.setReg]; exact rcxHeld.symm))))

end Millipede.X64.Sel
