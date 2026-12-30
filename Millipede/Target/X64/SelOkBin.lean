module

public import Millipede.Target.X64.SelOkPieces

/-!
# x86-64's binary operations

This module proves the straight-line binary-operation patterns `bin_alu`, `bin_low32`, `bin_mul`,
`bin_setcc`, `bin_shift`, and `bin_rol32`, targeting `SelTarget.BinDoneSite`. Three shared Hoare
combinators factor the patterns:

- `inPlace_bin_runs` handles two-operand instructions computing in `inPlace dst rhs` (`bin_alu`
  and `bin_mul`).
- `unary_result_runs` handles single-instruction operations targeting `resultReg dst` (`bin_low32`
  and the immediate arms of `bin_shift` and `bin_rol32`).
- `binWithRcx_runs` handles `cl`-indexed operations (`bin_shift` and `bin_rol32` on non-immediate
  counts) uniformly across both live and dead `rcx` via `StraightHoare.ifCode`.
-/

namespace Millipede.X64.Sel

open Millipede.Backend
open Millipede.Lin (Loc)
open Millipede.Flat (BinOp)

/-! ## Pattern sites and shared completion helpers -/

/-- Common site preconditions for straight-line binary patterns writing Lin location `dst`. This is
proof-only evidence. -/
public structure BinSiteReady (site : PatSite) (dst : Loc Reg) : Prop where
  /-- `site.dst` is the spot of `dst` -/
  dstEq : site.dst = site.ctx.spot dst
  /-- `site.state` lies in the body of the frame -/
  body : target.InBody site.base site.ctx.frame.stackBytes site.state
  /-- `dst` is an accepted location -/
  locOk : target.LocOk site.ctx.frame dst

/-- Data for a binary-operation pattern pairing the pattern site, destination Lin location, and
binary source operands. This is data. -/
public structure BinSite where
  /-- target-generic pattern site -/
  site : PatSite
  /-- destination Lin location -/
  dst : Loc Reg
  /-- binary source operands and their entry words -/
  inputs : BinInputs

/-- Combined site and operand preconditions for a straight-line binary pattern. This is proof-only
evidence. -/
public structure BinPatReady (b : BinSite) : Prop where
  /-- site frame body and destination location are valid -/
  siteOk : BinSiteReady b.site b.dst
  /-- both source operands are well-formed and hold their entry words -/
  operands : BinOperands b.site b.inputs

/-- Combined preconditions for shift and 32-bit rotate patterns that may clobber and restore `rcx`.
This is proof-only evidence. -/
public structure BinRcxReady (b : BinSite) : Prop where
  /-- site and binary operands satisfy `BinPatReady` -/
  base : BinPatReady b
  /-- live registers after the instruction hold defined words -/
  kept : target.KeptHeld b.site.ctx b.site.pc b.site.dst b.site.state

/-- Lifts a `StraightPatOut` into `BinDoneSite`. -/
private theorem binDone_of_straight {site : PatSite} {code : List Instr} {value : BitVec 64}
    (body : target.InBody site.base site.ctx.frame.stackBytes site.state)
    (out : ∃ next, StraightPatOut site code value site.state next) :
    BinDoneSite site code value := by
  obtain ⟨next, o⟩ := out
  exact
    ⟨next,
      SelTarget.BinOutcome.ofStraight
        { spStart := body.sp
          run := o.straight
          valueHeld := o.valueHeld
          patDone := o.patDone }⟩

/-- Completes a straight-line prefix computing `value` into `resultReg site.dst` via one final
instruction and a move into `site.dst`. -/
private theorem unary_result_runs {site : PatSite} {dst : Loc Reg} {pre : List Instr}
    {instr : Instr} {value : BitVec 64} :
    ∀ {mid : MachState} {fl : Flags},
      BinSiteReady site dst →
        StraightRun target pre (.reg (resultReg site.dst)) site.state mid →
        keepsRsp instr = true →
        execPlain mid mid.rip instr =
          some
            { mid.setReg (resultReg site.dst) value with
              flags := fl, rip := mid.rip } →
        BinDoneSite site ((pre ++ [instr]) ++ moveTo site.dst (.loc (.reg (resultReg site.dst))))
          value := by
  intro mid fl ready rPre keeps ran
  have dstOk : target.DstOk site.ctx.frame.stackBytes site.dst := by
    rw [ready.dstEq]
    exact dstOk_spot ready.locOk
  obtain ⟨resNotRsp, resOk⟩ := resultReg_ok dstOk
  exact
    binDone_of_straight ready.body
      (finish_scratch
        ⟨ready.body, dstOk, rPre.append (StraightRun.setReg ⟨keeps, ran⟩), fun r hr => by
          rcases List.mem_append.mp hr with hr | hr <;>
            · rw [List.mem_singleton.mp hr]
              exact resOk.elim (.inr ∘ .inl) (.inr ∘ .inr),
          by simp [MachState.setReg], resOk⟩)

/-! ## In-place two-operand patterns (`bin_alu`, `bin_mul`) -/

/-- Properties of the working register chosen by `inPlace` at a binary pattern site. This is
proof-only evidence. -/
private structure InPlaceInfo (b : BinSite) : Prop where
  /-- the working register is not `r10` -/
  neR10 : inPlace b.site.dst (b.site.ctx.src b.inputs.rhs) ≠ .r10
  /-- the working register is not `rsp` -/
  neRsp : inPlace b.site.dst (b.site.ctx.src b.inputs.rhs) ≠ .rsp
  /-- the right operand does not read the working register -/
  rhsNe :
    ∀ r,
      b.site.ctx.src b.inputs.rhs = .loc (.reg r) →
        r ≠ inPlace b.site.dst (b.site.ctx.src b.inputs.rhs)
  /-- the working register is either `r11` or the destination register -/
  isR11OrDst :
    inPlace b.site.dst (b.site.ctx.src b.inputs.rhs) = .r11 ∨
      b.site.dst = .reg (inPlace b.site.dst (b.site.ctx.src b.inputs.rhs))
  /-- the destination spot is valid for the frame -/
  dstOk : target.DstOk b.site.ctx.frame.stackBytes b.site.dst

/-- Derives `InPlaceInfo` from `BinPatReady`. -/
private theorem binPat_inPlace {b : BinSite} (ready : BinPatReady b) : InPlaceInfo b := by
  have r11Ok : ∀ r, b.site.ctx.src b.inputs.rhs = .loc (.reg r) → r ≠ .r11 := fun r e =>
    (src_reg_ok ready.operands.rhsOk r e).2.2
  have dstOk : target.DstOk b.site.ctx.frame.stackBytes b.site.dst := by
    rw [ready.siteOk.dstEq]
    exact dstOk_spot ready.siteOk.locOk
  cases h : b.dst with
  | stack
    n =>
    have hspot : b.site.dst = .slot (b.site.ctx.frame.spillOffset n) := by
      rw [ready.siteOk.dstEq, h]
      rfl
    exact
      ⟨by simp [hspot, inPlace], by simp [hspot, inPlace], by simpa [hspot, inPlace] using r11Ok,
        .inl (by simp [hspot, inPlace]), dstOk⟩
  | reg d =>
    have hloc := ready.siteOk.locOk
    rw [h] at hloc
    have dOk := allocatable_ne hloc
    have hspot : b.site.dst = .reg d := by
      rw [ready.siteOk.dstEq, h]
      rfl
    cases hread : (b.site.ctx.src b.inputs.rhs).reads (.reg d)
    · have hip : inPlace b.site.dst (b.site.ctx.src b.inputs.rhs) = d := by
        rw [hspot]
        show (if (b.site.ctx.src b.inputs.rhs).reads (.reg d) then .r11 else d) = d
        rw [hread]
        rfl
      refine
        ⟨by
          rw [hip]
          exact dOk.2.1, by
          rw [hip]
          exact dOk.1, fun r e same => ?_, .inr (by rw [hip, hspot]), dstOk⟩
      rw [hip] at same
      subst same
      have ht := (Src.reads_iff _ _).mpr e
      simp [hread] at ht
    · have hip : inPlace b.site.dst (b.site.ctx.src b.inputs.rhs) = .r11 := by
        rw [hspot]
        show (if (b.site.ctx.src b.inputs.rhs).reads (.reg d) then .r11 else d) = .r11
        rw [hread]
        rfl
      exact
        ⟨by
          rw [hip]
          decide, by
          rw [hip]
          decide, by simpa [hip] using r11Ok, .inl hip, dstOk⟩

/-- Shared Hoare skeleton for `bin_alu` and `bin_mul`: loads `lhs` into `inPlace dst rhs`, runs
`rhsCode` writing only `r10`, executes `instr` updating `inPlace dst rhs`, and finishes. -/
private theorem inPlace_bin_runs {b : BinSite} {rhsCode : List Instr} {instr : Instr}
    {val : BitVec 64} (ready : BinPatReady b) :
    ∀ {fl : Flags},
      let t := inPlace b.site.dst (b.site.ctx.src b.inputs.rhs)
      (∀ s,
          target.srcValue s (b.site.ctx.src b.inputs.rhs) = some b.inputs.rhsVal →
            s.regs t = some b.inputs.lhsVal →
            ∃ m,
              StraightRun target rhsCode (.reg .r10) s m ∧
                keepsRsp instr = true ∧
                execPlain m m.rip instr =
                  some
                    { m.setReg t val with
                      flags := fl, rip := m.rip }) →
        BinDoneSite b.site
          (moveTo (.reg t) (b.site.ctx.src b.inputs.lhs) ++ rhsCode ++ [instr] ++
            moveTo b.site.dst (.loc (.reg t)))
          val := by
  intro fl t hstep
  have ip := binPat_inPlace ready
  obtain ⟨m1, r1, held1⟩ :=
    hoare_moveTo_reg t ip.neRsp (b.site.ctx.src b.inputs.lhs) b.site.state ready.operands.lhsHeld
  have rhsKept : target.srcValue m1 (b.site.ctx.src b.inputs.rhs) = some b.inputs.rhsVal :=
    (r1.srcValue_kept _ ready.siteOk.body.defined fun r e hm =>
          ip.rhsNe r e (List.mem_singleton.mp hm)).trans
      ready.operands.rhsHeld
  obtain ⟨m2, r2, hrest⟩ := hstep m1 rhsKept held1
  exact
    binDone_of_straight ready.siteOk.body
      (finish_scratch
        ⟨ready.siteOk.body, ip.dstOk, (r1.append r2).append (StraightRun.setReg hrest), fun r hr =>
          by
          have hr' : r ∈ ([t] ++ [.r10]) ++ [t] := hr
          simp only [List.mem_append, List.mem_singleton] at hr'
          rcases hr' with (rfl | rfl) | rfl
          · exact ip.isR11OrDst.elim (.inr ∘ .inl) (.inr ∘ .inr)
          · exact .inl rfl
          · exact ip.isR11OrDst.elim (.inr ∘ .inl) (.inr ∘ .inr), by simp [MachState.setReg],
          ip.isR11OrDst⟩)

/-- The ALU pattern computes in the destination's register, or in `r11` when `rhs` reads it. -/
public theorem bin_alu {b : BinSite} {op : BinOp} {aluOp : AluOp} (ready : BinPatReady b)
    (hop : aluOpOf op = some aluOp) :
    BinDoneSite b.site
      (selectAlu aluOp b.site.dst (b.site.ctx.src b.inputs.lhs) (b.site.ctx.src b.inputs.rhs))
      (op.eval b.inputs.lhsVal b.inputs.rhsVal) := by
  have ip := binPat_inPlace ready
  let t := inPlace b.site.dst (b.site.ctx.src b.inputs.rhs)
  let ro := (toAluSrc .r10 (b.site.ctx.src b.inputs.rhs)).operand
  have hval :
    (aluOp.eval b.inputs.lhsVal b.inputs.rhsVal).value =
      some (op.eval b.inputs.lhsVal b.inputs.rhsVal) := by
    cases op <;> simp [aluOpOf] at hop <;> subst hop <;> rfl
  refine
    inPlace_bin_runs (b := b) (rhsCode := (toAluSrc .r10 (b.site.ctx.src b.inputs.rhs)).code)
      (instr := aluInstr aluOp t ro) (val := op.eval b.inputs.lhsVal b.inputs.rhsVal) ready (fl :=
      (aluOp.eval b.inputs.lhsVal b.inputs.rhsVal).flags) fun s hr ht => ?_
  obtain ⟨m, r2, hopHeld⟩ := hoare_toAluSrc .r10 (by decide) (b.site.ctx.src b.inputs.rhs) s hr
  have ht' : m.regs t = some b.inputs.lhsVal :=
    (r2.kept t (fun hm => ip.neR10 (List.mem_singleton.mp hm))).trans ht
  exact
    ⟨m, r2, by cases ro <;> simp [aluInstr, keepsRsp, t, ip.neRsp], by
      rw [exec_aluInstr (op := aluOp) (dst := t) (operand := ro) ⟨ht', hopHeld⟩ m.rip, hval]
      rfl⟩

/-- The multiplication pattern computes the product in `inPlace`'s register. -/
public theorem bin_mul {b : BinSite} (ready : BinPatReady b) :
    BinDoneSite b.site
      (selectMul b.site.dst (b.site.ctx.src b.inputs.lhs) (b.site.ctx.src b.inputs.rhs))
      (BinOp.eval .mul b.inputs.lhsVal b.inputs.rhsVal) := by
  have ip := binPat_inPlace ready
  let t := inPlace b.site.dst (b.site.ctx.src b.inputs.rhs)
  let lhs64 : BitVec 64 := b.inputs.lhsVal
  let rhs64 : BitVec 64 := b.inputs.rhsVal
  let ov := (lhs64 * rhs64).toInt != lhs64.toInt * rhs64.toInt
  refine
    inPlace_bin_runs (b := b) (rhsCode := (toReg .r10 (b.site.ctx.src b.inputs.rhs)).code) (instr :=
      .imulRR t (toReg .r10 (b.site.ctx.src b.inputs.rhs)).reg) (val := lhs64 * rhs64) ready (fl :=
      { zf := none, sf := none, cf := some ov, of := some ov }) fun s hr ht => ?_
  obtain ⟨m, r2, hreg⟩ := hoare_toReg .r10 (by decide) (b.site.ctx.src b.inputs.rhs) s hr
  have ht' : m.regs t = some lhs64 :=
    (r2.kept t (fun hm => ip.neR10 (List.mem_singleton.mp hm))).trans ht
  exact
    ⟨m, r2, by simp [keepsRsp, t, ip.neRsp], by
      simp only [execPlain, ht', hreg, Option.bind_eq_bind, Option.pure_def, lhs64, rhs64, ov]
      rfl⟩

/-! ## Low-32 mask and comparisons (`bin_low32`, `bin_setcc`) -/

/-- The 32-bit move's zero extension is the mask of the low half. -/
private theorem setWidth_low32 (x : BitVec 64) :
    (x.setWidth 32).setWidth 64 = x &&& BitVec.ofNat 64 (2 ^ 32 - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (2 ^ 32 - 1) % 2 ^ 64 = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The pattern of a mask of the low half zero-extends with the 32-bit move into the
destination's register or `r11`. -/
public theorem bin_low32 {site : PatSite} {dst : Loc Reg} {src : Lin.Operand (Loc Reg)}
    {x : BitVec 64} (ready : BinSiteReady site dst)
    (held : target.srcValue site.state (site.ctx.src src) = some x) :
    BinDoneSite site (selectLow32 site.dst (site.ctx.src src))
      (x &&& BitVec.ofNat 64 (2 ^ 32 - 1)) := by
  have dstOk : target.DstOk site.ctx.frame.stackBytes site.dst := by
    rw [ready.dstEq]
    exact dstOk_spot ready.locOk
  obtain ⟨resNotRsp, -⟩ := resultReg_ok dstOk
  let res := resultReg site.dst
  obtain ⟨m1, r1, held1⟩ := hoare_toReg res resNotRsp (site.ctx.src src) site.state held
  exact
    unary_result_runs ready r1 (by simp [keepsRsp, resNotRsp])
      (by
        simp [execPlain, held1, setWidth_low32, res]
        rfl)

/-- `cmp` sets the signed conditions `l` and `le` as the signed comparisons of its operands. -/
private theorem cmp_flags_signed (lhs rhs : BitVec 64) :
    Cond.l.eval (AluOp.eval .cmp lhs rhs).flags = some (lhs.slt rhs) ∧
      Cond.le.eval (AluOp.eval .cmp lhs rhs).flags = some (lhs.sle rhs) := by
  have less :
    ((lhs - rhs).msb != (lhs.msb != rhs.msb && (lhs - rhs).msb != lhs.msb)) = lhs.slt rhs := by
    rw [BitVec.slt_eq_ult, BitVec.ult]
    simp only [BitVec.msb_eq_decide, BitVec.toNat_sub]
    by_cases a : 2 ^ 63 ≤ lhs.toNat <;> by_cases b : 2 ^ 63 ≤ rhs.toNat <;>
      by_cases c : 2 ^ 63 ≤ (2 ^ 64 - rhs.toNat + lhs.toNat) % 2 ^ 64 <;>
      by_cases d : lhs.toNat < rhs.toNat <;>
      simp [a, b, c, d] <;>
      omega
  have zero : (lhs - rhs == 0#64) = (lhs == rhs) := by
    rw [Bool.eq_iff_iff]
    simp [BitVec.toNat_eq, BitVec.toNat_sub]
    omega
  simp [Cond.eval, AluOp.eval, resultFlags, BitVec.sle_eq_slt_or_eq, ← less, Bool.or_comm, zero]

/-- Evaluating a comparison `op` via `condOfBinOp` matches `cond.eval` on the flags of `cmp`. -/
private theorem condOfBinOp_eval {op : BinOp} {cond : Cond} (hop : condOfBinOp op = some cond)
    (x y : BitVec 64) :
    ∃ holds,
      cond.eval (AluOp.eval .cmp x y).flags = some holds ∧
        (if holds then 1#64 else 0#64) = op.eval x y := by
  cases op <;> simp [condOfBinOp] at hop <;> subst hop
  · exact ⟨_, cmp_flags .eq x y, by simp [BinOp.eval, Lin.Cmp.eval]⟩
  · exact ⟨_, cmp_flags .ne x y, by simp [BinOp.eval, Lin.Cmp.eval]⟩
  · exact ⟨_, cmp_flags .ult x y, by simp [BinOp.eval, Lin.Cmp.eval]⟩
  · exact ⟨_, cmp_flags .ule x y, by simp [BinOp.eval, Lin.Cmp.eval]⟩
  · exact ⟨_, (cmp_flags_signed x y).1, by simp [BinOp.eval]⟩
  · exact ⟨_, (cmp_flags_signed x y).2, by simp [BinOp.eval]⟩

/-- The comparison pattern sets the destination's register or `r11` from the flags of `cmp`. -/
public theorem bin_setcc {b : BinSite} {op : BinOp} {cond : Cond} (ready : BinPatReady b)
    (hop : condOfBinOp op = some cond) :
    BinDoneSite b.site
      (selectSetcc cond b.site.dst (b.site.ctx.src b.inputs.lhs) (b.site.ctx.src b.inputs.rhs))
      (op.eval b.inputs.lhsVal b.inputs.rhsVal) := by
  obtain ⟨mid, rOps, hvals⟩ :=
    hoare_operands (b.site.ctx.src b.inputs.lhs) (b.site.ctx.src b.inputs.rhs) b.site.state
      ⟨ready.siteOk.body.defined, ready.operands.lhsHeld, ready.operands.rhsHeld, fun r e =>
        e.elim (fun e => (src_reg_ok ready.operands.lhsOk r e).2)
          (fun e => (src_reg_ok ready.operands.rhsOk r e).2)⟩
  obtain ⟨holds, evals, word⟩ := condOfBinOp_eval hop b.inputs.lhsVal b.inputs.rhsVal
  have dstOk : target.DstOk b.site.ctx.frame.stackBytes b.site.dst := by
    rw [ready.siteOk.dstEq]
    exact dstOk_spot ready.siteOk.locOk
  obtain ⟨resNotRsp, resOk⟩ := resultReg_ok dstOk
  let lr := (toReg .r11 (b.site.ctx.src b.inputs.lhs)).reg
  let ro := (toAluSrc .r10 (b.site.ctx.src b.inputs.rhs)).operand
  let fl := (AluOp.eval .cmp b.inputs.lhsVal b.inputs.rhsVal).flags
  have lrNotRsp : lr ≠ .rsp := (toReg_ne ready.operands.lhsOk).1
  have rCmp :=
    StraightRun.flags (instr := aluInstr .cmp lr ro) (fl := fl) (state := mid)
      (by cases ro <;> simp [aluInstr, keepsRsp, lrNotRsp])
      (by
        rw [exec_aluInstr (op := .cmp) (dst := lr) (operand := ro) hvals mid.rip]
        rfl)
  let res := resultReg b.site.dst
  have rSet :=
    StraightRun.setReg (instr := .setcc cond res) (r := res) (val :=
      op.eval b.inputs.lhsVal b.inputs.rhsVal) (fl := fl) (state :=
      { mid with
        flags := fl, rip := mid.rip })
      ⟨by simp [keepsRsp, res, resNotRsp], by
        simp [execPlain, fl, evals, word, Option.bind]
        rfl⟩
  have hdone :=
    binDone_of_straight ready.siteOk.body
      (finish_scratch (value := op.eval b.inputs.lhsVal b.inputs.rhsVal)
        ⟨ready.siteOk.body, dstOk, rOps.append (rCmp.append rSet), fun r hr => by
          have hr' : r ∈ [.r11, .r10] ++ ([] ++ [res]) := hr
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at hr'
          rcases hr' with (rfl | rfl) | rfl
          · exact .inr (.inl rfl)
          · exact .inl rfl
          · exact resOk.elim (.inr ∘ .inl) (.inr ∘ .inr), by simp [MachState.setReg, res], resOk⟩)
  have hcode :
    selectSetcc cond b.site.dst (b.site.ctx.src b.inputs.lhs) (b.site.ctx.src b.inputs.rhs) =
      (((toReg .r11 (b.site.ctx.src b.inputs.lhs)).code ++
            (toAluSrc .r10 (b.site.ctx.src b.inputs.rhs)).code) ++
          ([aluInstr .cmp lr ro] ++ [.setcc cond res])) ++
        moveTo b.site.dst (.loc (.reg res)) := by
    simp [selectSetcc, lr, ro, res, List.append_assoc]
  rw [hcode]
  exact hdone

/-! ## `rcx`-indexed shifts and 32-bit rotations (`bin_shift`, `bin_rol32`) -/

/-- Specification of a shift or rotate core executed with operands in `r11` and `rcx`. This is a
mix: `code`, `val`, and `flags` are data; `runs` is a proof. -/
private structure RcxCore (x y : BitVec 64) where
  /-- core instruction sequence operating on `r11` and `rcx` -/
  code : List Instr
  /-- computed result word written into `r11` -/
  val : BitVec 64
  /-- resulting flags as a function of the pre-core state -/
  flags : MachState → Flags
  /-- `code` runs from any state holding `x` in `r11` and `y` in `rcx`, writing only `r11` -/
  runs :
    ∀ m : MachState,
      m.regs .r11 = some x →
        m.regs .rcx = some y →
        StraightRun target code (.reg .r11) m
          { m.setReg .r11 val with
            flags := flags m, rip := m.rip }

/-- Conditional register copy `if cond then [mov dst, src] else []` preserving a reference value
`ref` whenever `cond = true` and `ref` is defined. -/
private theorem hoare_condCopy {cond : Bool} {dst src : Reg} {ref : Option (BitVec 64)}
    (hdst : dst ≠ .rsp) (hdef : cond = true → ref.isSome) :
    StraightHoare target (if cond then [.movRR dst src] else []) (.reg dst)
      (fun s => cond = true → s.regs src = ref) (fun s => cond = true → s.regs dst = ref) :=
  StraightHoare.ifCode
    ⟨fun hk s hsrc => by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hdef hk)
      refine
        ⟨_,
          StraightRun.setReg (instr := .movRR dst src) (r := dst) (val := v) (fl := s.flags)
            ⟨by simp [keepsRsp, hdst], by
              simp [execPlain, (hsrc hk).trans hv]
              rfl⟩,
          fun _ => by
          simp only [MachState.setReg, ↓reduceIte]
          exact hv.symm⟩,
      fun hk _ _ htrue => absurd htrue (by simp [hk])⟩

/-- Unified Hoare proof for `rcx`-based binary operations across both live and dead `rcx`, using
`hoare_condCopy` to save and restore `rcx` in `r10` iff `ctx.keeps pc dst .rcx`. -/
private theorem binWithRcx_runs {b : BinSite} {spot : Spot} (ready : BinRcxReady b)
    (core : RcxCore b.inputs.lhsVal b.inputs.rhsVal)
    (hrhs : b.site.ctx.src b.inputs.rhs = .loc spot) :
    BinDoneSite b.site
      (moveTo (.reg .r11) (b.site.ctx.src b.inputs.lhs) ++
        (if b.site.ctx.keeps b.site.pc b.site.dst .rcx then [.movRR .r10 .rcx] else []) ++
        moveTo (.reg .rcx) (b.site.ctx.src b.inputs.rhs) ++
        core.code ++
        (if b.site.ctx.keeps b.site.pc b.site.dst .rcx then [.movRR .rcx .r10] else []) ++
        finish b.site.dst)
      core.val := by
  let keep := b.site.ctx.keeps b.site.pc b.site.dst .rcx
  -- Step 1: load `lhs` into `r11` and conditionally save `rcx` into `r10`
  obtain ⟨m1, r1, held1⟩ :=
    hoare_moveTo_reg .r11 (by decide) (b.site.ctx.src b.inputs.lhs) b.site.state
      ready.base.operands.lhsHeld
  have hy1 : target.srcValue m1 (.loc spot) = some b.inputs.rhsVal := by
    rw [← hrhs]
    exact
      (r1.srcValue_kept _ ready.base.siteOk.body.defined fun r e hm =>
            (src_reg_ok ready.base.operands.rhsOk r e).2.2 (List.mem_singleton.mp hm)).trans
        ready.base.operands.rhsHeld
  obtain ⟨m2, r2, hSaved2⟩ :=
    hoare_condCopy (cond := keep) (dst := .r10) (src := .rcx) (by decide) (ready.kept .rcx) m1
      (fun _ => keptReg r1 .rcx (by decide))
  have held1_2 : m2.regs .r11 = some b.inputs.lhsVal := (keptReg r2 .r11 (by decide)).trans held1
  have hy2 : target.srcValue m2 (.loc spot) = some b.inputs.rhsVal :=
    (r2.srcValue_kept _ (r1.writes.defined ready.base.siteOk.body.defined) fun r e hm =>
          (src_reg_ok ready.base.operands.rhsOk r (hrhs.trans e)).2.1
            (List.mem_singleton.mp hm)).trans
      hy1
  -- Step 2: load `rhs` into `rcx`, execute `core`, and conditionally restore `rcx`
  obtain ⟨m3, r3, held3⟩ := hoare_moveTo_reg .rcx (by decide) (.loc spot) m2 hy2
  have rCore := core.runs m3 ((keptReg r3 .r11 (by decide)).trans held1_2) held3
  obtain ⟨m5, r5, hRest5⟩ :=
    hoare_condCopy (cond := keep) (dst := .rcx) (src := .r10) (by decide) (ready.kept .rcx) _
      (fun hk =>
        (keptReg rCore .r10 (by decide)).trans ((keptReg r3 .r10 (by decide)).trans (hSaved2 hk)))
  -- Step 3: assemble footprint and finish into `b.site.dst`
  have rAll := (((r1.append r2).append r3).append rCore).append r5
  have dstOk : target.DstOk b.site.ctx.frame.stackBytes b.site.dst := by
    rw [ready.base.siteOk.dstEq]
    exact dstOk_spot ready.base.siteOk.locOk
  have hRcxOk :
    b.site.ctx.keeps b.site.pc b.site.dst .rcx = false ∧ Reg.rcx ∉ calleeSaved ∨
      m5.regs .rcx = b.site.state.regs .rcx := by
    cases hk : keep
    · exact .inl ⟨hk, by decide⟩
    · exact .inr (hRest5 hk)
  have hPat : target.PatDone b.site.ctx b.site.pc b.site.base b.site.dst b.site.state m5 :=
    patDone_mk rAll.writes
      ⟨by decide, fun r hr => by
        have hr' : r ∈ ((([.r11] ++ [.r10]) ++ [.rcx]) ++ [.r11]) ++ [.rcx] := hr
        simp only [List.mem_append, List.mem_singleton] at hr'
        rcases hr' with (((rfl | rfl) | rfl) | rfl) | rfl
        · exact .inr (.inl rfl)
        · exact .inl rfl
        · exact .inr (.inr (.inr hRcxOk))
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inr hRcxOk)), by simp [SelFootprint.append, SelFootprint.reg]⟩
  have hR11 : m5.regs .r11 = some core.val :=
    (keptReg r5 .r11 (by decide)).trans (by simp [MachState.setReg])
  rw [hrhs]
  exact
    binDone_of_straight ready.base.siteOk.body
      (finish_straight ⟨ready.base.siteOk.body, dstOk, rAll.straight, hPat, hR11, .inl rfl⟩)

/-- The shift patterns run by an immediate or by `cl`, keeping a live `rcx` in `r10`. -/
public theorem bin_shift {b : BinSite} {op : BinOp} {sop : ShiftOp} (ready : BinRcxReady b)
    (hop : (op = .shl ∧ sop = .shl) ∨ (op = .shr ∧ sop = .shr) ∨ (op = .sar ∧ sop = .sar)) :
    BinDoneSite b.site
      (selectShift (b.site.ctx.keeps b.site.pc b.site.dst .rcx) sop b.site.dst
        (b.site.ctx.src b.inputs.lhs) (b.site.ctx.src b.inputs.rhs))
      (op.eval b.inputs.lhsVal b.inputs.rhsVal) := by
  have shiftVal :
    ∀ (v r : BitVec 64) (fl : Flags), (sop.eval v (r.toNat % 64) fl).value = op.eval v r :=
    fun v r fl => by
    rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [ShiftOp.eval, BinOp.eval] <;>
      split <;>
      simp_all
  cases hrhs : b.site.ctx.src b.inputs.rhs with
  | imm
    count =>
    have dstOk : target.DstOk b.site.ctx.frame.stackBytes b.site.dst := by
      rw [ready.base.siteOk.dstEq]
      exact dstOk_spot ready.base.siteOk.locOk
    obtain ⟨resNotRsp, -⟩ := resultReg_ok dstOk
    let res := resultReg b.site.dst
    obtain ⟨m1, r1, held1⟩ :=
      hoare_moveTo_reg res resNotRsp (b.site.ctx.src b.inputs.lhs) b.site.state
        ready.base.operands.lhsHeld
    have hy : b.inputs.rhsVal = BitVec.ofNat 64 count := by
      have h := ready.base.operands.rhsHeld
      rw [hrhs] at h
      erw [SelTarget.srcValue] at h
      exact (Option.some.inj h).symm
    have val := shiftVal b.inputs.lhsVal (BitVec.ofNat 64 count) m1.flags
    simp only [BitVec.toNat_ofNat, show count % 2 ^ 64 % 64 = count % 64 by omega] at val
    rw [hy]
    simpa [selectShift, res] using
      unary_result_runs ready.base.siteOk r1 (instr := .shiftI sop res (count % 64)) (fl :=
        (sop.eval b.inputs.lhsVal (count % 64) m1.flags).flags) (by simp [keepsRsp, res, resNotRsp])
        (by
          simp [execPlain, held1, Option.bind,
            Nat.mod_eq_of_lt (Nat.mod_lt count (by omega : 0 < 64)), val, res])
  | loc
    spot =>
    let core : RcxCore b.inputs.lhsVal b.inputs.rhsVal :=
      { code := [.shiftCL sop .r11]
        val := op.eval b.inputs.lhsVal b.inputs.rhsVal
        flags := fun m => (sop.eval b.inputs.lhsVal (b.inputs.rhsVal.toNat % 64) m.flags).flags
        runs := fun m hx hy =>
          StraightRun.setReg (instr := .shiftCL sop .r11) (r := .r11) (val :=
            op.eval b.inputs.lhsVal b.inputs.rhsVal) (fl :=
            (sop.eval b.inputs.lhsVal (b.inputs.rhsVal.toNat % 64) m.flags).flags)
            ⟨by simp [keepsRsp], by
              simp [execPlain, hx, hy, Option.bind, shiftVal]
              rfl⟩ }
    simpa [selectShift, hrhs, core] using binWithRcx_runs ready core hrhs

/-- Zero-extending the low 32 bits of `x` equals `x.toNat % 2 ^ 32`. -/
private theorem low32_of_toNat (x : BitVec 64) :
    (x.setWidth 32).setWidth 64 = BitVec.ofNat 64 (x.toNat % 2 ^ 32) := by
  rw [setWidth_low32]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by decide : 2 ^ 32 - 1 < 2 ^ 64), Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

/-- A 32-bit left rotation by a multiple of 32 equals zero-extending the low 32 bits of `x`. -/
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

/-- Zero-extending the 32-bit bitwise rotation formula matches `BinOp.eval .rol32`. -/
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
  have hor64 := Nat.lt_trans hor (by decide : 2 ^ 32 < 2 ^ 64)
  simp only [BinOp.eval, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hor64, Nat.mod_eq_of_lt hor, Nat.mod_eq_of_lt hor64]

/-- Running `[rotl32CL r11, movRR32 r11 r11]` from `x` in `r11` and `y` in `rcx` computes
`BinOp.eval .rol32 x y` in `r11`. -/
private theorem rol32_cl_run {m : MachState} {x y : BitVec 64} (hx : m.regs .r11 = some x)
    (hy : m.regs .rcx = some y) :
    StraightRun target [.rotl32CL .r11, .movRR32 .r11 .r11] (.reg .r11) m
      { m.setReg .r11 (BinOp.eval .rol32 x y) with
        flags := Flags.undefined, rip := m.rip } := by
  let midVal :=
    if y.toNat % 32 = 0 then BitVec.ofNat 64 (x.toNat % 2 ^ 32)
    else
      BitVec.ofNat 64
        (((x.toNat % 2 ^ 32) <<< (y.toNat % 32) % 2 ^ 32) |||
          ((x.toNat % 2 ^ 32) >>> (32 - y.toNat % 32)))
  have s1 :=
    StraightRun.setReg (instr := .rotl32CL .r11) (r := .r11) (val := midVal) (fl := Flags.undefined)
      (state := m)
      ⟨by simp [keepsRsp], by
        by_cases hz : y.toNat % 32 = 0 <;> simp [execPlain, hx, hy, hz, midVal]⟩
  have hlow : (midVal.setWidth 32).setWidth 64 = BinOp.eval .rol32 x y := by
    by_cases hz : y.toNat % 32 = 0
    · rw [← rol32_zero_eq x y hz]
      apply BitVec.eq_of_toNat_eq
      simp [midVal, hz]
    · simp only [midVal, hz, ↓reduceIte]
      exact rol32_low32_eq x y
  have s2 :=
    StraightRun.setReg (instr := .movRR32 .r11 .r11) (r := .r11) (val := BinOp.eval .rol32 x y)
      (fl := Flags.undefined) (state :=
      { m.setReg .r11 midVal with
        flags := Flags.undefined, rip := m.rip })
      ⟨by simp [keepsRsp], by simp [execPlain, MachState.setReg, hlow]⟩
  have hst :
    {
        ({ m.setReg .r11 midVal with
              flags := Flags.undefined, rip := m.rip }).setReg
          .r11 (BinOp.eval .rol32 x y) with
        flags := Flags.undefined, rip := m.rip } =
      { m.setReg .r11 (BinOp.eval .rol32 x y) with
        flags := Flags.undefined, rip := m.rip } := by
    cases m
    simp only [MachState.setReg, MachState.mk.injEq, and_true]
    funext r
    by_cases hr : r = .r11 <;> simp [hr]
  have rBoth := s1.seqSame s2
  rw [← hst]
  exact rBoth

/-- The 32-bit rotate pattern runs by an immediate or by `cl` followed by `mov r32, r32`, keeping a
live `rcx` in `r10`. -/
public theorem bin_rol32 {b : BinSite} (ready : BinRcxReady b) :
    BinDoneSite b.site
      (selectRotl32 (b.site.ctx.keeps b.site.pc b.site.dst .rcx) b.site.dst
        (b.site.ctx.src b.inputs.lhs) (b.site.ctx.src b.inputs.rhs))
      (BinOp.eval .rol32 b.inputs.lhsVal b.inputs.rhsVal) := by
  cases hrhs : b.site.ctx.src b.inputs.rhs with
  | imm
    count =>
    have dstOk : target.DstOk b.site.ctx.frame.stackBytes b.site.dst := by
      rw [ready.base.siteOk.dstEq]
      exact dstOk_spot ready.base.siteOk.locOk
    obtain ⟨resNotRsp, -⟩ := resultReg_ok dstOk
    let res := resultReg b.site.dst
    obtain ⟨m1, r1, held1⟩ :=
      hoare_moveTo_reg res resNotRsp (b.site.ctx.src b.inputs.lhs) b.site.state
        ready.base.operands.lhsHeld
    have hy : b.inputs.rhsVal = BitVec.ofNat 64 count := by
      have h := ready.base.operands.rhsHeld
      rw [hrhs] at h
      erw [SelTarget.srcValue] at h
      exact (Option.some.inj h).symm
    have hlt32 : count % 32 < 32 := Nat.mod_lt count (by omega)
    rw [hy]
    by_cases hz : count % 32 = 0
    · have hmod : (BitVec.ofNat 64 count).toNat % 32 = 0 := by
        simp only [BitVec.toNat_ofNat]
        omega
      simpa [selectRotl32, hz, res] using
        unary_result_runs ready.base.siteOk r1 (instr := .movRR32 res res) (fl := m1.flags)
          (by simp [keepsRsp, res, resNotRsp])
          (by
            simp [execPlain, held1, Option.bind, res,
              rol32_zero_eq b.inputs.lhsVal (BitVec.ofNat 64 count) hmod]
            rfl)
    · simpa [selectRotl32, hz, res] using
        unary_result_runs ready.base.siteOk r1 (instr := .rotl32I res (count % 32)) (fl :=
          Flags.undefined) (by simp [keepsRsp, res, resNotRsp])
          (by simp [execPlain, held1, Option.bind, hz, Nat.mod_eq_of_lt hlt32, BinOp.eval, res])
  | loc
    spot =>
    let core : RcxCore b.inputs.lhsVal b.inputs.rhsVal :=
      { code := [.rotl32CL .r11, .movRR32 .r11 .r11]
        val := BinOp.eval .rol32 b.inputs.lhsVal b.inputs.rhsVal
        flags := fun _ => Flags.undefined
        runs := fun _ hx hy => rol32_cl_run hx hy }
    simpa [selectRotl32, hrhs, core] using binWithRcx_runs ready core hrhs

end Millipede.X64.Sel
