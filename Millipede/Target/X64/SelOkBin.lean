module

public import Millipede.Target.X64.SelOkPieces

/-!
# x86-64's binary operations

This module defines the shared x86-64 pattern bundles `PatSite`, `BinInputs`, `BinOperands`,
`BinOutcome`, and `BinDoneSite`, and proves the straight-line binary-operation patterns `bin_alu`,
`bin_low32`, `bin_mul`, `bin_setcc`, `bin_shift`, and `bin_rol32`. Every pattern here runs straight
so its prefix `Computes` the result before the final move, and signed comparisons read `cmp`'s
flags via `cmp_flags_signed`.
-/

namespace Millipede.X64.Sel

open Millipede.Backend
open Millipede.Backend.SelTarget (Writes)
open Millipede.Lin (Loc)
open Millipede.Flat (BinOp)

/-- What `bin_runs` concludes of the code `code` of a pattern that puts `value` in `dst`. -/
@[expose] public def BinDone (ctx : SelCtx) (pc : Nat) (base : BitVec 64) (dst : Spot) (code : List Instr)
    (value : BitVec 64) (state : MachState) : Prop :=
  ∃ steps next,
    steps ≤ code.length ∧
      target.CodeStepsIn code base.toNat base.toNat steps 0 state code.length next ∧
      next.regs .rsp = some base ∧
      target.spotValue next dst = some value ∧ target.PatDone ctx pc base dst state next

/-- The site of one x86-64 selection pattern, holding the selection context, Lin instruction index,
frame stack pointer, destination spot, and entry machine state. This is data. -/
public structure PatSite where
  /-- the selection context carrying the frame layout, liveness, and fresh-label base -/
  ctx : SelCtx
  /-- the index of the Lin instruction being selected -/
  pc : Nat
  /-- the stack pointer value in the body of the frame -/
  base : BitVec 64
  /-- the destination register or spill slot -/
  dst : Spot
  /-- the machine state before the pattern runs -/
  state : MachState

/-- The two source operands and their entry words for a binary-operation pattern. This is data. -/
public structure BinInputs where
  /-- the left Lin operand -/
  lhs : Lin.Operand (Loc Reg)
  /-- the right Lin operand -/
  rhs : Lin.Operand (Loc Reg)
  /-- the word held by `lhs` at pattern entry -/
  lhsVal : BitVec 64
  /-- the word held by `rhs` at pattern entry -/
  rhsVal : BitVec 64

/-- Both operands of a binary-operation pattern are well-formed and hold their words at `site`.
This is proof-only evidence. -/
public structure BinOperands (site : PatSite) (inputs : BinInputs) : Prop where
  /-- the left operand is an allocatable register, a spill slot, or an immediate -/
  lhsOk : target.OperandOk site.ctx.frame inputs.lhs
  /-- the right operand is an allocatable register, a spill slot, or an immediate -/
  rhsOk : target.OperandOk site.ctx.frame inputs.rhs
  /-- the left operand holds `inputs.lhsVal` in `site.state` -/
  lhsHeld : target.srcValue site.state (site.ctx.src inputs.lhs) = some inputs.lhsVal
  /-- the right operand holds `inputs.rhsVal` in `site.state` -/
  rhsHeld : target.srcValue site.state (site.ctx.src inputs.rhs) = some inputs.rhsVal

/-- The postcondition of a binary-operation pattern running `code` at `site` to `final`. This is
proof-only evidence. -/
public structure BinOutcome (site : PatSite) (code : List Instr) (value : BitVec 64)
    (final : MachState) : Prop where
  /-- the pattern runs as a self-contained block with `rsp` pinned to `site.base` -/
  block : target.BlockRuns site.base.toNat site.base.toNat code site.state final
  /-- the stack pointer ends back at `site.base` -/
  sp : final.regs .rsp = some site.base
  /-- the destination spot holds `value` -/
  valueHeld : target.spotValue final site.dst = some value
  /-- only allowed registers and frame words were modified since `site.state` -/
  patDone : target.PatDone site.ctx site.pc site.base site.dst site.state final

/-- A pattern for `code` at `site` runs to a final state meeting `BinOutcome`. -/
@[expose] public def BinDoneSite (site : PatSite) (code : List Instr) (value : BitVec 64) : Prop :=
  ∃ final, BinOutcome site code value final

/-- Convert a structured `BinDoneSite` outcome into the flat `BinDone` predicate expected by
`SelTarget.Patterns.bin_runs`. -/
public theorem BinDoneSite.toBinDone {site : PatSite} {code : List Instr} {value : BitVec 64}
    (done : BinDoneSite site code value) :
    BinDone site.ctx site.pc site.base site.dst code value site.state := by
  obtain ⟨final, out⟩ := done
  obtain ⟨steps, stepsLe, ran⟩ := out.block.ran
  exact ⟨steps, final, stepsLe, ran, out.sp, out.valueHeld, out.patDone⟩

/-- A state whose `rsp` is `base` has it in `[base, base]`. -/
public theorem spIn_base {base : BitVec 64} {state : MachState} (sp : state.regs .rsp = some base) :
    target.SpIn base.toNat base.toNat state :=
  ⟨base, sp, Nat.le_refl _, Nat.le_refl _⟩

/-- **A pattern whose code before its last move computes the value runs**, as `BinDone` says. -/
-- readability-allow: binders (migrated in Wave 1)
public theorem binDone_of {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {dst : Spot} {pre : List Instr}
    {res : Reg} {value : BitVec 64} {state : MachState}
    (body : target.InBody base ctx.frame.stackBytes state)
    (ok : target.DstOk ctx.frame.stackBytes dst)
    (computes : Computes ctx pc base dst pre res value state) :
    BinDone ctx pc base dst (pre ++ moveTo dst (.loc (.reg res))) value state := by
  obtain ⟨next, straight, rest⟩ := finish_runs body ok computes
  obtain ⟨value', done'⟩ := rest
  have steps := straight.codeSteps (SelTarget.PieceAt.self _) (spIn_base body.sp)
  rw [Nat.zero_add] at steps
  exact ⟨_, next, Nat.le_refl _, steps, straight.sp.trans body.sp, value', done'⟩

/-- Code that writes scratch registers, the destination's, registers it need not or did give back,
and no memory but `words`, writes as a pattern may. -/
public theorem patDone_mk {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {dst : Spot} {state mid : MachState}
    {regs : List Reg} {words : List Nat} (writes : target.Writes regs words state mid)
    (notRsp : Reg.rsp ∉ regs)
    (which :
      ∀ r ∈ regs,
        r = .r10 ∨
          r = .r11 ∨
          dst = .reg r ∨ (ctx.keeps pc dst r = false ∧ r ∉ calleeSaved) ∨ mid.regs r = state.regs r)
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

private theorem kRun_binDone {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {dst : Loc Reg}
    {pre : List Instr} {regs : List Reg} {state mid : MachState} {res : Reg} {value : BitVec 64}
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame dst)
    (k : KRun pre regs [] state mid) (notRsp : Reg.rsp ∉ regs)
    (which :
      ∀ r ∈ regs,
        r = .r10 ∨
          r = .r11 ∨
          ctx.spot dst = .reg r ∨
          (ctx.keeps pc (ctx.spot dst) r = false ∧ r ∉ calleeSaved) ∨ mid.regs r = state.regs r)
    (held : mid.regs res = some value) (resOk : res = .r11 ∨ ctx.spot dst = .reg res) :
    BinDone ctx pc base (ctx.spot dst) (pre ++ moveTo (ctx.spot dst) (.loc (.reg res))) value
      state :=
  binDone_of body (dstOk_spot ok)
    ⟨k.keeps, ⟨mid, k.ran, patDone_mk k.writes notRsp which (by simp), held⟩, resOk⟩

private theorem kRun_binResult {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {dst : Loc Reg}
    {pre : List Instr} (instr : Instr) {state mid : MachState} (value : BitVec 64) (fl : Flags)
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame dst)
    (k : KRun pre [resultReg (ctx.spot dst)] [] state mid)
    (keeps : keepsRsp instr = true)
    (ran : execPlain mid mid.rip instr = some { mid.setReg (resultReg (ctx.spot dst)) value with flags := fl, rip := mid.rip }) :
    BinDone ctx pc base (ctx.spot dst)
      ((pre ++ [instr]) ++ moveTo (ctx.spot dst) (.loc (.reg (resultReg (ctx.spot dst))))) value state := by
  obtain ⟨resNotRsp, resOk⟩ := resultReg_ok (dstOk_spot ok)
  exact kRun_binDone (pc := pc) body ok
    (k.append (KRun.setReg instr mid (resultReg (ctx.spot dst)) value fl keeps ran))
    (by simp [resNotRsp.symm])
    (fun r hr => by
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with rfl | rfl <;> exact resOk.elim (.inr ∘ .inl) (.inr ∘ .inr ∘ .inl))
    (by simp [MachState.setReg]) resOk

/-! ## Operations that run straight -/

/-- Accepted operands holding their words. This is proof-only evidence. -/
public structure Operands (ctx : SelCtx) (lhs rhs : Lin.Operand (Loc Reg)) (x y : BitVec 64)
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
private theorem inPlace_ok {ctx : SelCtx} {dst : Loc Reg} {rhs : Lin.Operand (Loc Reg)}
    (ok : target.LocOk ctx.frame dst) (rhsOk : target.OperandOk ctx.frame rhs) :
    inPlace (ctx.spot dst) (ctx.src rhs) ≠ .r10 ∧
      inPlace (ctx.spot dst) (ctx.src rhs) ≠ .rsp ∧
      (∀ r, ctx.src rhs = .loc (.reg r) → r ≠ inPlace (ctx.spot dst) (ctx.src rhs)) ∧
      (inPlace (ctx.spot dst) (ctx.src rhs) = .r11 ∨
        ctx.spot dst = .reg (inPlace (ctx.spot dst) (ctx.src rhs))) := by
  have r11Ok : ∀ r, ctx.src rhs = .loc (.reg r) → r ≠ .r11 := fun r e => (src_reg_ok rhsOk r e).2.2
  cases dst with
  | stack =>
    simp only [Backend.SelCtx.spot, inPlace]; exact ⟨by decide, by decide, r11Ok, by simp⟩
  | reg d =>
    have dOk := allocatable_ne ok
    by_cases reads : (ctx.src rhs).reads (.reg d) = true
    · simpa [inPlace, Backend.SelCtx.spot, reads] using r11Ok
    · simp only [Backend.SelCtx.spot, inPlace, reads, Bool.false_eq_true, ite_false]
      exact
        ⟨dOk.2.1, dOk.1, fun r e same => by
          subst same; simp [e, Src.reads] at reads, by simp⟩

/-- **The ALU pattern** computes in the destination's register, or in `r11` when `rhs` reads it. -/
public theorem bin_alu {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {state : MachState} {dst : Loc Reg}
    {op : BinOp} {aluOp : AluOp} {lhs rhs : Lin.Operand (Loc Reg)} {x y : BitVec 64}
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame dst)
    (operands : Operands ctx lhs rhs x y state) (hop : aluOpOf op = some aluOp) :
    BinDone ctx pc base (ctx.spot dst) (selectAlu aluOp (ctx.spot dst) (ctx.src lhs) (ctx.src rhs))
      (op.eval x y) state := by
  obtain ⟨t10, tRsp, rhsNot, tOk⟩ := inPlace_ok ok operands.rhsOk
  let t := inPlace (ctx.spot dst) (ctx.src rhs)
  obtain ⟨m1, k1, held1⟩ := KRun.ofMoveToReg t tRsp (ctx.src lhs) operands.lhsHeld
  obtain ⟨m2, ran2, held2, w2⟩ :=
    run_toAluSrc .r10 (ctx.src rhs)
      ((srcValue_kept k1.writes body.defined (fun r e => by simpa using rhsNot r e)
            (by simpa using tRsp.symm)).trans
        operands.rhsHeld)
  have held1' : m2.regs t = some x := (writes_kept w2 (by simpa using t10)).trans held1
  have val : (aluOp.eval x y).value = some (op.eval x y) := by
    cases op <;> simp [aluOpOf] at hop <;> subst hop <;> rfl
  let ro := (toAluSrc .r10 (ctx.src rhs)).operand
  have k3 :=
    KRun.setReg (aluInstr aluOp t ro) m2 t (op.eval x y) (aluOp.eval x y).flags
      (by cases ro <;> simp [aluInstr, keepsRsp, t, tRsp])
      (by rw [exec_aluInstr aluOp t ro m2.rip held1' held2, val])
  simpa [selectAlu, finish, List.append_assoc, t, ro] using
    kRun_binDone body ok (k1.append (KRun.append ⟨toAluSrc_keepsRsp _ (by decide), ran2, w2⟩ k3))
      (by simp [t, tRsp.symm])
      (fun r hr => by
        simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl <;>
          first
          | exact .inl rfl
          | exact tOk.elim (.inr ∘ .inl) (.inr ∘ .inr ∘ .inl))
      (by simp [MachState.setReg, t]) tOk

/-- The 32-bit move's zero extension is the mask of the low half. -/
private theorem setWidth_low32 (x : BitVec 64) :
    (x.setWidth 32).setWidth 64 = x &&& BitVec.ofNat 64 (2 ^ 32 - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (2 ^ 32 - 1) % 2 ^ 64 = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega

/-- **The pattern of a mask of the low half** zero-extends with the 32-bit move into the
destination's register or `r11`. -/
public theorem bin_low32 {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {state : MachState} {dst : Loc Reg}
    {src : Lin.Operand (Loc Reg)} {x : BitVec 64}
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame dst)
    (held : target.srcValue state (ctx.src src) = some x) :
    BinDone ctx pc base (ctx.spot dst) (selectLow32 (ctx.spot dst) (ctx.src src))
      (x &&& BitVec.ofNat 64 (2 ^ 32 - 1)) state := by
  obtain ⟨resNotRsp, -⟩ := resultReg_ok (dstOk_spot ok)
  let res := resultReg (ctx.spot dst)
  obtain ⟨m1, k1, held1⟩ := KRun.ofToReg res resNotRsp (ctx.src src) held
  simpa [selectLow32, finish, res, List.append_assoc] using
    kRun_binResult (pc := pc) (.movRR32 res (toReg res (ctx.src src)).reg)
      (x &&& BitVec.ofNat 64 (2 ^ 32 - 1)) m1.flags body ok k1
      (by simp [keepsRsp, res, resNotRsp]) (by simp [execPlain, held1, setWidth_low32, res]; rfl)

/-- **The multiplication pattern** computes the product in `inPlace`'s register. -/
public theorem bin_mul {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {state : MachState} {dst : Loc Reg}
    {lhs rhs : Lin.Operand (Loc Reg)} {x y : BitVec 64}
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame dst)
    (operands : Operands ctx lhs rhs x y state) :
    BinDone ctx pc base (ctx.spot dst) (selectMul (ctx.spot dst) (ctx.src lhs) (ctx.src rhs))
      (BinOp.eval .mul x y) state := by
  obtain ⟨t10, tRsp, rhsNot, tOk⟩ := inPlace_ok ok operands.rhsOk
  let t := inPlace (ctx.spot dst) (ctx.src rhs)
  obtain ⟨m1, k1, held1⟩ := KRun.ofMoveToReg t tRsp (ctx.src lhs) operands.lhsHeld
  obtain ⟨m2, k2, held2⟩ :=
    KRun.ofToReg .r10 (by decide) (ctx.src rhs)
      ((srcValue_kept k1.writes body.defined (fun r e => by simpa using rhsNot r e)
            (by simpa using tRsp.symm)).trans
        operands.rhsHeld)
  have held1' : m2.regs t = some x := (writes_kept k2.writes (by simpa using t10)).trans held1
  let overflow := (x * y).toInt != x.toInt * y.toInt
  have k3 :=
    KRun.setReg (.imulRR t (toReg .r10 (ctx.src rhs)).reg) m2 t (x * y)
      { zf := none, sf := none, cf := some overflow, of := some overflow }
      (by simp [keepsRsp, t, tRsp]) (by simp [execPlain, held1', held2, overflow])
  simpa [selectMul, finish, List.append_assoc, t, BinOp.eval] using
    kRun_binDone body ok (k1.append (k2.append k3)) (by simp [t, tRsp.symm])
      (fun r hr => by
        simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl <;>
          first
          | exact .inl rfl
          | exact tOk.elim (.inr ∘ .inl) (.inr ∘ .inr ∘ .inl))
      (by simp [MachState.setReg, t]) tOk

/-- `cmp` sets the signed conditions `l` and `le` as the signed comparisons of its operands. -/
private theorem cmp_flags_signed (lhs rhs : BitVec 64) :
    Cond.l.eval (AluOp.eval .cmp lhs rhs).flags = some (lhs.slt rhs) ∧
      Cond.le.eval (AluOp.eval .cmp lhs rhs).flags = some (lhs.sle rhs) := by
  have less :
    ((lhs - rhs).msb != (lhs.msb != rhs.msb && (lhs - rhs).msb != lhs.msb)) = lhs.slt rhs := by
    rw [BitVec.slt_eq_ult, BitVec.ult]; simp only [BitVec.msb_eq_decide, BitVec.toNat_sub]
    by_cases a : 2 ^ 63 ≤ lhs.toNat <;> by_cases b : 2 ^ 63 ≤ rhs.toNat <;>
      by_cases c : 2 ^ 63 ≤ (2 ^ 64 - rhs.toNat + lhs.toNat) % 2 ^ 64 <;>
      by_cases d : lhs.toNat < rhs.toNat <;>
      simp [a, b, c, d] <;>
      omega
  have zero : (lhs - rhs == 0#64) = (lhs == rhs) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq, BitVec.toNat_sub]; omega
  simp [Cond.eval, AluOp.eval, resultFlags, BitVec.sle_eq_slt_or_eq, ← less, Bool.or_comm, zero]

/-- **The comparison pattern** sets the destination's register or `r11` from the flags of `cmp`, as
`cmp_flags` reads them. -/
public theorem bin_setcc {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {state : MachState} {dst : Loc Reg}
    {op : BinOp} {cond : Cond} {lhs rhs : Lin.Operand (Loc Reg)} {x y : BitVec 64}
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame dst)
    (operands : Operands ctx lhs rhs x y state) (hop : condOfBinOp op = some cond) :
    BinDone ctx pc base (ctx.spot dst) (selectSetcc cond (ctx.spot dst) (ctx.src lhs) (ctx.src rhs))
      (op.eval x y) state := by
  obtain ⟨mid, ran1, lhsReg, rhsOp, w1⟩ :=
    run_operands body.defined operands.lhsHeld operands.rhsHeld
      (fun r e =>
        e.elim (fun e => (src_reg_ok operands.lhsOk r e).2)
          (fun e => (src_reg_ok operands.rhsOk r e).2))
  obtain ⟨holds, evals, word⟩ :
    ∃ holds,
      cond.eval (AluOp.eval .cmp x y).flags = some holds ∧
        (if holds then 1#64 else 0#64) = op.eval x y :=
    by
    cases op <;> simp [condOfBinOp] at hop <;> subst hop
    · exact ⟨_, cmp_flags .eq x y, by simp [BinOp.eval, Lin.Cmp.eval]⟩
    · exact ⟨_, cmp_flags .ne x y, by simp [BinOp.eval, Lin.Cmp.eval]⟩
    · exact ⟨_, cmp_flags .ult x y, by simp [BinOp.eval, Lin.Cmp.eval]⟩
    · exact ⟨_, cmp_flags .ule x y, by simp [BinOp.eval, Lin.Cmp.eval]⟩
    · exact ⟨_, (cmp_flags_signed x y).1, by simp [BinOp.eval]⟩
    · exact ⟨_, (cmp_flags_signed x y).2, by simp [BinOp.eval]⟩
  obtain ⟨resNotRsp, resOk⟩ := resultReg_ok (dstOk_spot ok)
  let lr := (toReg .r11 (ctx.src lhs)).reg
  let ro := (toAluSrc .r10 (ctx.src rhs)).operand
  let fl := (AluOp.eval .cmp x y).flags
  have k2 :=
    KRun.flags (aluInstr .cmp lr ro) mid fl
      (by cases ro <;> simp [aluInstr, keepsRsp, lr, (toReg_ne operands.lhsOk).1])
      (by
        rw [exec_aluInstr .cmp lr ro mid.rip lhsReg rhsOp]; rfl)
  let m2 :=
    { mid with
      flags := fl, rip := mid.rip }
  let res := resultReg (ctx.spot dst)
  have k3 :=
    KRun.setReg (.setcc cond res) m2 res (op.eval x y) fl (by simp [keepsRsp, res, resNotRsp])
      (by
        simp [execPlain, m2, fl, evals, word]; rfl)
  simpa [selectSetcc, finish, List.append_assoc, lr, ro, res] using
    kRun_binDone (pc := pc) body ok
      (KRun.append ⟨by simp [toReg_keepsRsp, toAluSrc_keepsRsp], ran1, w1⟩ (k2.append k3))
      (by simp [res, resNotRsp.symm])
      (fun r hr => by
        simp at hr;
        rcases hr with rfl | rfl | rfl <;>
          first
          | exact .inl rfl
          | exact .inr (.inl rfl)
          | exact resOk.elim (.inr ∘ .inl) (.inr ∘ .inr ∘ .inl))
      (by simp [MachState.setReg, res]) resOk

private theorem kRun_binWithRcx {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {state : MachState}
    {dst : Loc Reg} {lhs rhs : Lin.Operand (Loc Reg)} {x y val : BitVec 64} {spot : Spot}
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame dst)
    (operands : Operands ctx lhs rhs x y state) (kept : target.KeptHeld ctx pc (ctx.spot dst) state)
    (hrhs : ctx.src rhs = .loc spot)
    {code : List Instr} {coreWrites : List Reg} {fl : MachState → Flags}
    (hcoreWrites : ∀ r ∈ coreWrites, r = .r11)
    (hcore :
      ∀ m : MachState,
        m.regs .r11 = some x →
          m.regs .rcx = some y →
          KRun code coreWrites [] m { m.setReg .r11 val with flags := fl m, rip := m.rip }) :
    BinDone ctx pc base (ctx.spot dst)
      (moveTo (.reg .r11) (ctx.src lhs) ++
          (if ctx.keeps pc (ctx.spot dst) .rcx then [.movRR .r10 .rcx] else []) ++
          moveTo (.reg .rcx) (ctx.src rhs) ++ code ++
          (if ctx.keeps pc (ctx.spot dst) .rcx then [.movRR .rcx .r10] else []) ++
          finish (ctx.spot dst))
      val state := by
  obtain ⟨m1, k1, held1⟩ := KRun.ofMoveToReg .r11 (by decide) (ctx.src lhs) operands.lhsHeld
  have hy1 :=
    (srcValue_kept k1.writes body.defined
          (fun r e => by simpa using (src_reg_ok operands.rhsOk r e).2.2) (by decide)).trans
      operands.rhsHeld
  rw [hrhs] at hy1
  cases hkeep : ctx.keeps pc (ctx.spot dst) .rcx
  · obtain ⟨m2, k2, held2⟩ := KRun.ofMoveToReg .rcx (by decide) (.loc spot) hy1
    have k :=
      (k1.append k2).append (hcore m2 ((writes_kept k2.writes (by decide)).trans held1) held2)
    simpa [finish, hrhs, hkeep, List.append_assoc] using
      kRun_binDone body ok k (by simp; exact fun h => by cases hcoreWrites .rsp h)
        (fun r hr => by
          simp only [List.mem_append, List.mem_singleton] at hr
          rcases hr with (rfl | rfl) | hcw
          · exact .inr (.inl rfl)
          · exact .inr (.inr (.inr (.inl ⟨hkeep, by decide⟩)))
          · rw [hcoreWrites r hcw]; exact .inr (.inl rfl))
        (by simp [MachState.setReg]) (.inl rfl)
  · obtain ⟨c, rcxHeld⟩ := Option.isSome_iff_exists.mp (kept .rcx hkeep)
    have k2 :=
      KRun.setReg (.movRR .r10 .rcx) m1 .r10 c m1.flags (by decide)
        (by simp [execPlain, (writes_kept k1.writes (by decide)).trans rcxHeld]; rfl)
    let m2 := { m1.setReg .r10 c with rip := m1.rip }
    obtain ⟨m3, k3, held3⟩ :=
      KRun.ofMoveToReg .rcx (by decide) (.loc spot)
        ((srcValue_kept k2.writes (k1.writes.defined body.defined)
              (fun r e => by simpa using (src_reg_ok operands.rhsOk r (by rw [hrhs, e])).2.1)
              (by decide)).trans
          hy1)
    have held1' : m3.regs .r11 = some x := by
      rw [writes_kept k3.writes (by decide)]; simpa [m2, MachState.setReg] using held1
    let m4 := { m3.setReg .r11 val with flags := fl m3, rip := m3.rip }
    have saved : m4.regs .r10 = some c := by
      simp only [m4, MachState.setReg]
      rw [ite_eq_right (by decide), writes_kept k3.writes (by decide)]
      simp [MachState.setReg]; rfl
    have k :=
      k1.append
        (k2.append
          (k3.append
            ((hcore m3 held1' held3).append
              (KRun.setReg (.movRR .rcx .r10) m4 .rcx c m4.flags (by decide)
                (by simp [execPlain, saved]; rfl)))))
    simpa [finish, hrhs, hkeep, List.append_assoc] using
      kRun_binDone body ok k (by simp; exact fun h => by cases hcoreWrites .rsp h)
        (fun r hr => by
          simp only [List.mem_append, List.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl | hcw | rfl
          · exact .inr (.inl rfl)
          · exact .inl rfl
          · exact .inr (.inr (.inr (.inr (by simp [MachState.setReg]; exact rcxHeld.symm))))
          · rw [hcoreWrites r hcw]; exact .inr (.inl rfl)
          · exact .inr (.inr (.inr (.inr (by simp [MachState.setReg]; exact rcxHeld.symm)))))
        (by simp [m4, MachState.setReg]) (.inl rfl)

/-- **The shift patterns**, by an immediate or by `cl`, keeping a live `rcx` in `r10`. -/
public theorem bin_shift {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {state : MachState} {dst : Loc Reg}
    {op : BinOp} {sop : ShiftOp} {lhs rhs : Lin.Operand (Loc Reg)} {x y : BitVec 64}
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame dst)
    (operands : Operands ctx lhs rhs x y state) (kept : target.KeptHeld ctx pc (ctx.spot dst) state)
    (hop : (op = .shl ∧ sop = .shl) ∨ (op = .shr ∧ sop = .shr) ∨ (op = .sar ∧ sop = .sar)) :
    BinDone ctx pc base (ctx.spot dst)
      (selectShift (ctx.keeps pc (ctx.spot dst) .rcx) sop (ctx.spot dst) (ctx.src lhs)
        (ctx.src rhs))
      (op.eval x y) state := by
  have shiftVal :
    ∀ (v r : BitVec 64) (fl : Flags), (sop.eval v (r.toNat % 64) fl).value = op.eval v r :=
    fun v r fl => by
    rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [ShiftOp.eval, BinOp.eval] <;>
      split <;>
      simp_all
  cases hrhs : ctx.src rhs with
  | imm count =>
    obtain ⟨resNotRsp, -⟩ := resultReg_ok (dstOk_spot ok)
    let res := resultReg (ctx.spot dst)
    obtain ⟨m1, k1, held1⟩ := KRun.ofMoveToReg res resNotRsp (ctx.src lhs) operands.lhsHeld
    obtain rfl : y = BitVec.ofNat 64 count := by
      have h := operands.rhsHeld; rw [hrhs] at h; erw [SelTarget.srcValue] at h; cases h; rfl
    have val := shiftVal x (BitVec.ofNat 64 count) m1.flags
    simp only [BitVec.toNat_ofNat, show count % 2 ^ 64 % 64 = count % 64 by omega] at val
    simpa [selectShift, finish, res, List.append_assoc] using
      kRun_binResult (pc := pc) (.shiftI sop res (count % 64)) (op.eval x (BitVec.ofNat 64 count))
        (sop.eval x (count % 64) m1.flags).flags body ok k1 (by simp [keepsRsp, res, resNotRsp])
        (by simp [execPlain, held1, Nat.mod_eq_of_lt (Nat.mod_lt count (by omega : 0 < 64)), val, res])
  | loc spot =>
    simpa [selectShift, hrhs] using
      kRun_binWithRcx body ok operands kept hrhs (code := [.shiftCL sop .r11]) (coreWrites := [.r11])
        (val := op.eval x y) (fl := fun m => (sop.eval x (y.toNat % 64) m.flags).flags)
        (fun _ h => by simpa using h) fun m hx hy =>
        KRun.setReg (.shiftCL sop .r11) m .r11 (op.eval x y) _ (by simp [keepsRsp])
          (by simp [execPlain, hx, hy, shiftVal])

private theorem low32_of_toNat (x : BitVec 64) :
    (x.setWidth 32).setWidth 64 = BitVec.ofNat 64 (x.toNat % 2 ^ 32) := by
  rw [setWidth_low32]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by decide : 2 ^ 32 - 1 < 2 ^ 64), Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

private theorem rol32_zero_eq (x y : BitVec 64) (hz : y.toNat % 32 = 0) :
    (x.setWidth 32).setWidth 64 = BinOp.eval .rol32 x y := by
  rw [low32_of_toNat]
  apply BitVec.eq_of_toNat_eq
  have hdiv : (x.toNat % 2 ^ 32) >>> 32 = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (Nat.mod_lt _ (by decide))
  simp only [BinOp.eval, hz, hdiv, Nat.sub_zero, Nat.shiftLeft_zero, Nat.or_zero,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

private theorem rol32_low32_eq (x y : BitVec 64) :
    ((BitVec.ofNat 64
                (((x.toNat % 2 ^ 32) <<< (y.toNat % 32) % 2 ^ 32) |||
                  ((x.toNat % 2 ^ 32) >>> (32 - y.toNat % 32)))).setWidth
            32).setWidth
        64 =
      BinOp.eval .rol32 x y := by
  rw [low32_of_toNat]
  apply BitVec.eq_of_toNat_eq
  have h1 : (x.toNat % 2 ^ 32) <<< (y.toNat % 32) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have h2 : (x.toNat % 2 ^ 32) >>> (32 - y.toNat % 32) < 2 ^ 32 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))
  have hor :
    (((x.toNat % 2 ^ 32) <<< (y.toNat % 32) % 2 ^ 32) |||
        ((x.toNat % 2 ^ 32) >>> (32 - y.toNat % 32))) <
      2 ^ 32 :=
    Nat.or_lt_two_pow h1 h2
  have hor64 :
    (((x.toNat % 2 ^ 32) <<< (y.toNat % 32) % 2 ^ 32) |||
        ((x.toNat % 2 ^ 32) >>> (32 - y.toNat % 32))) <
      2 ^ 64 :=
    Nat.lt_trans hor (by decide)
  simp only [BinOp.eval, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hor64, Nat.mod_eq_of_lt hor, Nat.mod_eq_of_lt hor64]

/-- **The 32-bit rotate pattern**, by an immediate (`rol r32, imm` or `mov r32, r32` when count
modulo 32 is 0) or by `cl` followed by `mov r32, r32`, keeping a live `rcx` in `r10`. -/
public theorem bin_rol32 {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {state : MachState} {dst : Loc Reg}
    {lhs rhs : Lin.Operand (Loc Reg)} {x y : BitVec 64}
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame dst)
    (operands : Operands ctx lhs rhs x y state)
    (kept : target.KeptHeld ctx pc (ctx.spot dst) state) :
    BinDone ctx pc base (ctx.spot dst)
      (selectRotl32 (ctx.keeps pc (ctx.spot dst) .rcx) (ctx.spot dst) (ctx.src lhs) (ctx.src rhs))
      (BinOp.eval .rol32 x y) state := by
  cases hrhs : ctx.src rhs with
  | imm count =>
    obtain ⟨resNotRsp, -⟩ := resultReg_ok (dstOk_spot ok)
    let res := resultReg (ctx.spot dst)
    obtain ⟨m1, k1, held1⟩ := KRun.ofMoveToReg res resNotRsp (ctx.src lhs) operands.lhsHeld
    obtain rfl : y = BitVec.ofNat 64 count := by
      have h := operands.rhsHeld; rw [hrhs] at h; erw [SelTarget.srcValue] at h; cases h; rfl
    have hlt32 : count % 32 < 32 := Nat.mod_lt count (by omega)
    by_cases hz : count % 32 = 0
    · simpa [selectRotl32, hz, finish, res, List.append_assoc] using
        kRun_binResult (pc := pc) (.movRR32 res res) (BinOp.eval .rol32 x (BitVec.ofNat 64 count))
          m1.flags body ok k1 (by simp [keepsRsp, res, resNotRsp])
          (by
            simp [execPlain, held1, res,
              rol32_zero_eq x (BitVec.ofNat 64 count) (by simp only [BitVec.toNat_ofNat]; omega)]
            rfl)
    · simpa [selectRotl32, hz, finish, res, List.append_assoc] using
        kRun_binResult (pc := pc) (.rotl32I res (count % 32))
          (BinOp.eval .rol32 x (BitVec.ofNat 64 count)) Flags.undefined body ok k1
          (by simp [keepsRsp, res, resNotRsp])
          (by simp [execPlain, held1, hz, Nat.mod_eq_of_lt hlt32, BinOp.eval, res])
  | loc spot =>
    simpa [selectRotl32, hrhs] using
      kRun_binWithRcx body ok operands kept hrhs (code := [.rotl32CL .r11, .movRR32 .r11 .r11])
        (coreWrites := [.r11, .r11]) (val := BinOp.eval .rol32 x y) (fl := fun _ => Flags.undefined)
        (fun _ h => by simp_all) fun m hx hy => by
        have setReg_r11 :
          ∀ v1 v2,
            {
                (({ m.setReg .r11 v1 with
                      flags := Flags.undefined, rip := m.rip }).setReg
                  .r11 v2) with
                flags := Flags.undefined, rip := m.rip } =
              { m.setReg .r11 v2 with
                flags := Flags.undefined, rip := m.rip } := by
          intro v1 v2; cases m
          simp only [MachState.setReg, MachState.mk.injEq, and_true]
          funext r; by_cases hr : r = .r11 <;> simp [hr]
        by_cases hz : y.toNat % 32 = 0
        · let low := BitVec.ofNat 64 (x.toNat % 2 ^ 32)
          have s1 :=
            KRun.setReg (.rotl32CL .r11) m .r11 low Flags.undefined (by simp [keepsRsp])
              (by simp [execPlain, hx, hy, hz, low])
          have s2 :=
            KRun.setReg (.movRR32 .r11 .r11)
              { m.setReg .r11 low with
                flags := Flags.undefined, rip := m.rip }
              .r11 (BinOp.eval .rol32 x y) Flags.undefined (by simp [keepsRsp])
              (by
                have hlow : (low.setWidth 32).setWidth 64 = BinOp.eval .rol32 x y := by
                  rw [← rol32_zero_eq x y hz]; apply BitVec.eq_of_toNat_eq
                  simp [low]
                simp [execPlain, MachState.setReg, hlow])
          simpa [setReg_r11] using s1.append s2
        · let rotv :=
            BitVec.ofNat 64
              (((x.toNat % 2 ^ 32) <<< (y.toNat % 32) % 2 ^ 32) |||
                ((x.toNat % 2 ^ 32) >>> (32 - y.toNat % 32)))
          have s1 :=
            KRun.setReg (.rotl32CL .r11) m .r11 rotv Flags.undefined (by simp [keepsRsp])
              (by simp [execPlain, hx, hy, hz, rotv])
          have s2 :=
            KRun.setReg (.movRR32 .r11 .r11)
              { m.setReg .r11 rotv with
                flags := Flags.undefined, rip := m.rip }
              .r11 (BinOp.eval .rol32 x y) Flags.undefined (by simp [keepsRsp])
              (by
                simp only [execPlain, MachState.setReg, ↓reduceIte, Option.bind_eq_bind,
                  Option.bind_some, Option.pure_def, rotv]
                rw [rol32_low32_eq x y])
          simpa [setReg_r11] using s1.append s2

end Millipede.X64.Sel
