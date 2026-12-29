module

public import Millipede.Target.X64.SelOkPieces

/-!
# x86-64's binary operations

This module proves the straight-line binary-operation patterns `bin_alu`, `bin_low32`, `bin_mul`,
`bin_setcc`, `bin_shift`, and `bin_rol32`, targeting `SelTarget.BinDoneSite` over the shared
`PatSite` and `BinInputs` records from `Millipede.Backend.SelRuns`. Every pattern here runs
straight so its prefix `Computes` the result before the final move, and signed comparisons read
`cmp`'s flags via `cmp_flags_signed`.
-/

namespace Millipede.X64.Sel

open Millipede.Backend
open Millipede.Backend.SelTarget (Writes BlockRuns spIn_base StraightBin)
open Millipede.Lin (Loc)
open Millipede.Flat (BinOp)

/-- A pattern whose code before its last move computes the value runs, producing
`BinDoneSite`. -/
public theorem binDone_of {site : PatSite} {pre : List Instr} {res : Reg} {value : BitVec 64}
    (ready : FinishRunsReady site pre res value) :
    BinDoneSite site (pre ++ moveTo site.dst (.loc (.reg res))) value := by
  obtain ⟨next, out⟩ := finish_runs ready
  exact
    ⟨next,
      SelTarget.BinOutcome.ofStraight
        { spStart := ready.body.sp
          run := out.straight
          valueHeld := out.valueHeld
          patDone := out.patDone }⟩

/-- Allowed register and frame-word write conditions for `patDone_mk`. This is proof-only
evidence. -/
public structure PatDoneAllow (site : PatSite) (mid : MachState) (regs : List Reg)
    (words : List Nat) : Prop where
  /-- `rsp` is not in the modified register list -/
  notRsp : Reg.rsp ∉ regs
  /-- every modified register is scratch, the destination, dead and caller-saved, or restored -/
  which :
    ∀ r ∈ regs,
      r = .r10 ∨
        r = .r11 ∨
        site.dst = .reg r ∨
        (site.ctx.keeps site.pc site.dst r = false ∧ r ∉ calleeSaved) ∨
        mid.regs r = site.state.regs r
  /-- every modified frame word is allowed by `WordOk` -/
  wordOk : ∀ w ∈ words, target.WordOk site.ctx.frame site.base site.dst w

/-- Code that writes scratch registers, the destination's, registers it need not or did give back,
and allowed frame words writes as a pattern may. -/
public theorem patDone_mk {site : PatSite} {mid : MachState} {regs : List Reg} {words : List Nat}
    (writes : target.Writes regs words site.state mid) (allow : PatDoneAllow site mid regs words) :
    target.PatDone site.ctx site.pc site.base site.dst site.state mid := by
  refine ⟨regs, words, writes, allow.notRsp, fun r hr => ?_, allow.wordOk⟩
  rcases allow.which r hr with rfl | rfl | heq | ⟨keep, callee⟩ | same
  · exact .inr (.inl r10_r11_scratch.1)
  · exact .inr (.inl r10_r11_scratch.2)
  · rw [heq]
    exact .inl (List.mem_singleton_self _)
  · unfold Backend.SelCtx.keeps at keep
    cases h : site.ctx.live.liveAfterAt site.pc (site.ctx.regNum r)
    · exact .inr (.inr (.inr (.inl ⟨h, callee⟩)))
    · cases hdst : site.dst with
      | reg d =>
        simp [hdst, Backend.Spot.isReg, h] at keep
        subst keep
        exact .inl (List.mem_singleton_self _)
      | slot _ => simp [hdst, Backend.Spot.isReg, h] at keep
  · exact .inr (.inr (.inr (.inr same)))

/-- Parameters of a `KRun` prefix feeding `kRun_binDone`. This is data. -/
private structure KRunBinSpec where
  /-- prefix instruction sequence -/
  pre : List Instr
  /-- registers written by `pre` -/
  regs : List Reg
  /-- register holding the computed value after `pre` -/
  res : Reg
  /-- computed value word -/
  value : BitVec 64
  /-- machine state reached by `pre` -/
  mid : MachState

/-- Preconditions for turning a `KRun` prefix into `BinDoneSite` via `kRun_binDone`. This is
proof-only evidence. -/
private structure KRunBinReady (site : PatSite) (spec : KRunBinSpec) : Prop where
  /-- `site.state` lies in the body of the frame -/
  body : target.InBody site.base site.ctx.frame.stackBytes site.state
  /-- `site.dst` is a valid destination spot -/
  dstOk : target.DstOk site.ctx.frame.stackBytes site.dst
  /-- the prefix runs straight writing only `spec.regs` -/
  krun : KRun spec.pre spec.regs [] site.state spec.mid
  /-- the modified registers obey `PatDoneAllow` -/
  allow : PatDoneAllow site spec.mid spec.regs []
  /-- `spec.res` holds `spec.value` in `spec.mid` -/
  held : spec.mid.regs spec.res = some spec.value
  /-- `spec.res` is `r11` or `site.dst`'s register -/
  resOk : spec.res = .r11 ∨ site.dst = .reg spec.res

/-- A `KRun` prefix leaving `spec.value` in `spec.res` followed by moving `spec.res` to `site.dst`
satisfies `BinDoneSite`. -/
private theorem kRun_binDone {site : PatSite} {spec : KRunBinSpec}
    (ready : KRunBinReady site spec) :
    BinDoneSite site (spec.pre ++ moveTo site.dst (.loc (.reg spec.res))) spec.value :=
  binDone_of
    ⟨ready.body, ready.dstOk,
      ⟨ready.krun.keeps,
        ⟨spec.mid, ⟨ready.krun.ran, patDone_mk ready.krun.writes ready.allow, ready.held⟩⟩,
        ready.resOk⟩⟩

/-- Parameters for appending a single register-setting instruction onto a `KRun` targeting
`resultReg site.dst`. This is data. -/
private structure KRunResultSpec where
  /-- prefix instruction sequence -/
  pre : List Instr
  /-- final computing instruction -/
  instr : Instr
  /-- computed value word -/
  value : BitVec 64
  /-- flags left by `instr` -/
  flags : Flags
  /-- state reached by `pre` -/
  mid : MachState

/-- Preconditions for `kRun_binResult`. This is proof-only evidence. -/
private structure KRunBinResultReady (site : PatSite) (spec : KRunResultSpec) : Prop where
  /-- `site.state` lies in the body of the frame -/
  body : target.InBody site.base site.ctx.frame.stackBytes site.state
  /-- `site.dst` is a valid destination spot -/
  dstOk : target.DstOk site.ctx.frame.stackBytes site.dst
  /-- the prefix runs straight writing only `resultReg site.dst` -/
  krun : KRun spec.pre [resultReg site.dst] [] site.state spec.mid
  /-- `spec.instr` keeps `rsp` -/
  keeps : keepsRsp spec.instr = true
  /-- executing `spec.instr` writes `spec.value` to `resultReg site.dst` and sets `spec.flags` -/
  ran :
    execPlain spec.mid spec.mid.rip spec.instr =
      some
        { spec.mid.setReg (resultReg site.dst) spec.value with
          flags := spec.flags, rip := spec.mid.rip }

/-- Appending a single instruction that computes `spec.value` into `resultReg site.dst` followed by
moving into `site.dst` satisfies `BinDoneSite`. -/
private theorem kRun_binResult {site : PatSite} {spec : KRunResultSpec}
    (ready : KRunBinResultReady site spec) :
    BinDoneSite site
      ((spec.pre ++ [spec.instr]) ++ moveTo site.dst (.loc (.reg (resultReg site.dst))))
      spec.value := by
  obtain ⟨resNotRsp, resOk⟩ := resultReg_ok ready.dstOk
  have kstep :=
    KRun.setReg (state := spec.mid) ⟨spec.instr, resultReg site.dst, spec.value, spec.flags⟩
      ready.keeps ready.ran
  exact
    kRun_binDone (spec := ⟨spec.pre ++ [spec.instr], _, resultReg site.dst, spec.value, _⟩)
      { body := ready.body
        dstOk := ready.dstOk
        krun := ready.krun.append kstep
        allow :=
          { notRsp := by simp [resNotRsp.symm]
            which := fun r hr => by
              simp only [List.mem_append, List.mem_singleton] at hr
              rcases hr with rfl | rfl <;> exact resOk.elim (.inr ∘ .inl) (.inr ∘ .inr ∘ .inl)
            wordOk := by simp }
        held := by simp [MachState.setReg]
        resOk }

/-! ## Operations that run straight -/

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

/-- Properties of the register chosen by `inPlace` for an accepted destination and right operand.
This is proof-only evidence. -/
private structure InPlaceOk (ctx : SelCtx) (dst : Loc Reg) (rhs : Lin.Operand (Loc Reg)) :
    Prop where
  /-- the target register is not `r10` -/
  neR10 : inPlace (ctx.spot dst) (ctx.src rhs) ≠ .r10
  /-- the target register is not `rsp` -/
  neRsp : inPlace (ctx.spot dst) (ctx.src rhs) ≠ .rsp
  /-- if `rhs` is a register, it differs from the `inPlace` register -/
  rhsNe : ∀ r, ctx.src rhs = .loc (.reg r) → r ≠ inPlace (ctx.spot dst) (ctx.src rhs)
  /-- the `inPlace` register is `r11` or `dst`'s register -/
  isR11OrDst :
    inPlace (ctx.spot dst) (ctx.src rhs) = .r11 ∨
      ctx.spot dst = .reg (inPlace (ctx.spot dst) (ctx.src rhs))

/-- The register `inPlace` gives is neither `r10` nor `rsp` nor the right operand's, and it is
`r11` or the destination's. -/
private theorem inPlace_ok {ctx : SelCtx} {dst : Loc Reg} {rhs : Lin.Operand (Loc Reg)}
    (ok : target.LocOk ctx.frame dst) (rhsOk : target.OperandOk ctx.frame rhs) :
    InPlaceOk ctx dst rhs := by
  have r11Ok : ∀ r, ctx.src rhs = .loc (.reg r) → r ≠ .r11 := fun r e => (src_reg_ok rhsOk r e).2.2
  cases dst with
  | stack =>
    exact
      ⟨by simp [Backend.SelCtx.spot, inPlace], by simp [Backend.SelCtx.spot, inPlace], by
        simpa [Backend.SelCtx.spot, inPlace] using r11Ok,
        .inl (by simp [Backend.SelCtx.spot, inPlace])⟩
  | reg d =>
    have dOk := allocatable_ne ok
    by_cases reads : (ctx.src rhs).reads (.reg d) = true
    · exact
        ⟨by simp [inPlace, Backend.SelCtx.spot, reads], by
          simp [inPlace, Backend.SelCtx.spot, reads], by
          simpa [inPlace, Backend.SelCtx.spot, reads] using r11Ok, by
          simp [inPlace, Backend.SelCtx.spot, reads]⟩
    · have hfalse : (ctx.src rhs).reads (.reg d) = false := Bool.eq_false_iff.mpr reads
      refine
        ⟨by simp [inPlace, Backend.SelCtx.spot, hfalse, dOk.2.1], by
          simp [inPlace, Backend.SelCtx.spot, hfalse, dOk.1], fun r e same => ?_, by
          simp [inPlace, Backend.SelCtx.spot, hfalse]⟩
      simp only [Backend.SelCtx.spot, inPlace, hfalse, Bool.false_eq_true, ite_false] at same
      subst same
      exact reads ((Src.reads_iff _ _).mpr e)

/-- Properties of the in-place working register at a binary pattern site. This is proof-only
evidence. -/
private structure InPlaceSiteInfo (b : BinSite) : Prop where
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

/-- `BinPatReady b` yields `InPlaceSiteInfo` for `b`. -/
private theorem binPat_inPlace {b : BinSite} (ready : BinPatReady b) : InPlaceSiteInfo b := by
  have ip := inPlace_ok ready.siteOk.locOk ready.operands.rhsOk
  have hdst := ready.siteOk.dstEq
  exact
    { neR10 := by
        rw [hdst]
        exact ip.neR10
      neRsp := by
        rw [hdst]
        exact ip.neRsp
      rhsNe := fun r e => by
        rw [hdst]
        exact ip.rhsNe r e
      isR11OrDst := by
        rw [hdst]
        exact ip.isR11OrDst
      dstOk := by
        rw [hdst]
        exact dstOk_spot ready.siteOk.locOk }

/-- The ALU pattern computes in the destination's register, or in `r11` when `rhs` reads it. -/
public theorem bin_alu {b : BinSite} {op : BinOp} {aluOp : AluOp} (ready : BinPatReady b)
    (hop : aluOpOf op = some aluOp) :
    BinDoneSite b.site
      (selectAlu aluOp b.site.dst (b.site.ctx.src b.inputs.lhs) (b.site.ctx.src b.inputs.rhs))
      (op.eval b.inputs.lhsVal b.inputs.rhsVal) := by
  have ip := binPat_inPlace ready
  let t := inPlace b.site.dst (b.site.ctx.src b.inputs.rhs)
  obtain ⟨m1, k1, held1⟩ :=
    KRun.ofMoveToReg t ip.neRsp (b.site.ctx.src b.inputs.lhs) ready.operands.lhsHeld
  have rhsKept :=
    (srcValue_kept k1.writes
          { defined := ready.siteOk.body.defined
            notSrc := fun r e h => ip.rhsNe r e (List.mem_singleton.mp h)
            notRsp := by simpa [t] using ip.neRsp.symm }).trans
      ready.operands.rhsHeld
  obtain ⟨m2, o2⟩ := run_toAluSrc .r10 (b.site.ctx.src b.inputs.rhs) rhsKept
  have held1' : m2.regs t = some b.inputs.lhsVal :=
    (writes_kept o2.writes (by simpa [t] using ip.neR10)).trans held1
  have val :
    (aluOp.eval b.inputs.lhsVal b.inputs.rhsVal).value =
      some (op.eval b.inputs.lhsVal b.inputs.rhsVal) := by
    cases op <;> simp [aluOpOf] at hop <;> subst hop <;> rfl
  let ro := (toAluSrc .r10 (b.site.ctx.src b.inputs.rhs)).operand
  have k3 :=
    KRun.setReg (state := m2)
      ⟨aluInstr aluOp t ro, t, op.eval b.inputs.lhsVal b.inputs.rhsVal,
        (aluOp.eval b.inputs.lhsVal b.inputs.rhsVal).flags⟩
      (by cases ro <;> simp [aluInstr, keepsRsp, t, ip.neRsp])
      (by
        dsimp only
        rw [exec_aluInstr ⟨aluOp, t, ro⟩ m2.rip ⟨held1', o2.held⟩, val]
        rfl)
  have hdone :=
    kRun_binDone (site := b.site) (spec := ⟨_, _, t, op.eval b.inputs.lhsVal b.inputs.rhsVal, _⟩)
      { body := ready.siteOk.body
        dstOk := ip.dstOk
        krun := k1.append (KRun.append ⟨toAluSrc_keepsRsp _ (by decide), o2.ran, o2.writes⟩ k3)
        allow :=
          { notRsp := by simp [t, ip.neRsp.symm]
            which := fun r hr => by
              simp only [List.mem_append, List.mem_singleton] at hr
              rcases hr with rfl | rfl | rfl <;>
                first
                | exact .inl rfl
                | exact ip.isR11OrDst.elim (.inr ∘ .inl) (.inr ∘ .inr ∘ .inl)
            wordOk := by simp }
        held := by simp [MachState.setReg]
        resOk := ip.isR11OrDst }
  simp only [selectAlu, List.append_assoc, t, ro] at hdone ⊢
  exact hdone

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
  obtain ⟨m1, k1, held1⟩ := KRun.ofToReg res resNotRsp (site.ctx.src src) held
  have hdone :=
    kRun_binResult (site := site) (spec :=
      ⟨_, .movRR32 res (toReg res (site.ctx.src src)).reg, x &&& BitVec.ofNat 64 (2 ^ 32 - 1),
        m1.flags, m1⟩)
      { body := ready.body
        dstOk
        krun := k1
        keeps := by simp [keepsRsp, res, resNotRsp]
        ran := by
          simp [execPlain, held1, setWidth_low32, res]
          rfl }
  simp only [selectLow32, res, List.append_assoc] at hdone ⊢
  exact hdone

/-- The multiplication pattern computes the product in `inPlace`'s register. -/
public theorem bin_mul {b : BinSite} (ready : BinPatReady b) :
    BinDoneSite b.site
      (selectMul b.site.dst (b.site.ctx.src b.inputs.lhs) (b.site.ctx.src b.inputs.rhs))
      (BinOp.eval .mul b.inputs.lhsVal b.inputs.rhsVal) := by
  have ip := binPat_inPlace ready
  let t := inPlace b.site.dst (b.site.ctx.src b.inputs.rhs)
  obtain ⟨m1, k1, held1⟩ :=
    KRun.ofMoveToReg t ip.neRsp (b.site.ctx.src b.inputs.lhs) ready.operands.lhsHeld
  have rhsKept :=
    (srcValue_kept k1.writes
          { defined := ready.siteOk.body.defined
            notSrc := fun r e h => ip.rhsNe r e (List.mem_singleton.mp h)
            notRsp := by simpa [t] using ip.neRsp.symm }).trans
      ready.operands.rhsHeld
  obtain ⟨m2, k2, held2⟩ := KRun.ofToReg .r10 (by decide) (b.site.ctx.src b.inputs.rhs) rhsKept
  have held1' : m2.regs t = some b.inputs.lhsVal :=
    (writes_kept k2.writes (by simpa [t] using ip.neR10)).trans held1
  let lhs64 : BitVec 64 := b.inputs.lhsVal
  let rhs64 : BitVec 64 := b.inputs.rhsVal
  let overflow := (lhs64 * rhs64).toInt != lhs64.toInt * rhs64.toInt
  have k3 :=
    KRun.setReg (state := m2)
      ⟨.imulRR t (toReg .r10 (b.site.ctx.src b.inputs.rhs)).reg, t, lhs64 * rhs64,
        { zf := none, sf := none, cf := some overflow, of := some overflow }⟩
      (by simp [keepsRsp, t, ip.neRsp])
      (by
        dsimp only
        simp only [execPlain, held1', held2, Option.bind_eq_bind, Option.pure_def, lhs64, rhs64,
          overflow]
        rfl)
  have hdone :=
    kRun_binDone (site := b.site) (spec := ⟨_, _, t, lhs64 * rhs64, _⟩)
      { body := ready.siteOk.body
        dstOk := ip.dstOk
        krun := k1.append (k2.append k3)
        allow :=
          { notRsp := by simp [t, ip.neRsp.symm]
            which := fun r hr => by
              simp only [List.mem_append, List.mem_singleton] at hr
              rcases hr with rfl | rfl | rfl <;>
                first
                | exact .inl rfl
                | exact ip.isR11OrDst.elim (.inr ∘ .inl) (.inr ∘ .inr ∘ .inl)
            wordOk := by simp }
        held := by simp [MachState.setReg]
        resOk := ip.isR11OrDst }
  simp only [selectMul, List.append_assoc, t, BinOp.eval, lhs64, rhs64] at hdone ⊢
  exact hdone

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

/-- The comparison pattern sets the destination's register or `r11` from the flags of `cmp`, as
`cmp_flags` reads them. -/
public theorem bin_setcc {b : BinSite} {op : BinOp} {cond : Cond} (ready : BinPatReady b)
    (hop : condOfBinOp op = some cond) :
    BinDoneSite b.site
      (selectSetcc cond b.site.dst (b.site.ctx.src b.inputs.lhs) (b.site.ctx.src b.inputs.rhs))
      (op.eval b.inputs.lhsVal b.inputs.rhsVal) := by
  obtain ⟨mid, ops⟩ :=
    run_operands
      { defined := ready.siteOk.body.defined
        lhsHeld := ready.operands.lhsHeld
        rhsHeld := ready.operands.rhsHeld
        notScratch := fun r e =>
          e.elim (fun e => (src_reg_ok ready.operands.lhsOk r e).2)
            (fun e => (src_reg_ok ready.operands.rhsOk r e).2) }
  obtain ⟨holds, evals, word⟩ := condOfBinOp_eval hop b.inputs.lhsVal b.inputs.rhsVal
  have dstOk : target.DstOk b.site.ctx.frame.stackBytes b.site.dst := by
    rw [ready.siteOk.dstEq]
    exact dstOk_spot ready.siteOk.locOk
  obtain ⟨resNotRsp, resOk⟩ := resultReg_ok dstOk
  let lr := (toReg .r11 (b.site.ctx.src b.inputs.lhs)).reg
  let ro := (toAluSrc .r10 (b.site.ctx.src b.inputs.rhs)).operand
  let fl := (AluOp.eval .cmp b.inputs.lhsVal b.inputs.rhsVal).flags
  have lrNotRsp : lr ≠ .rsp := (toReg_ne ready.operands.lhsOk).1
  have k2 :=
    KRun.flags (aluInstr .cmp lr ro) (state := mid) (fl := fl)
      (by cases ro <;> simp [aluInstr, keepsRsp, lrNotRsp])
      (by
        rw [exec_aluInstr ⟨.cmp, lr, ro⟩ mid.rip ⟨ops.lhsReg, ops.rhsOp⟩]
        rfl)
  let m2 :=
    { mid with
      flags := fl, rip := mid.rip }
  let res := resultReg b.site.dst
  have k3 :=
    KRun.setReg (state := m2) ⟨.setcc cond res, res, op.eval b.inputs.lhsVal b.inputs.rhsVal, fl⟩
      (by simp [keepsRsp, res, resNotRsp])
      (by
        simp [execPlain, m2, fl, evals, word, Option.bind]
        rfl)
  have hdone :=
    kRun_binDone (site := b.site) (spec := ⟨_, _, res, op.eval b.inputs.lhsVal b.inputs.rhsVal, _⟩)
      { body := ready.siteOk.body
        dstOk
        krun :=
          KRun.append
            ⟨by
              rw [List.all_append, Bool.and_eq_true]
              exact
                ⟨toReg_keepsRsp (scratch := .r11) (b.site.ctx.src b.inputs.lhs) (by decide),
                  toAluSrc_keepsRsp (scratch := .r10) (b.site.ctx.src b.inputs.rhs) (by decide)⟩,
              ops.ran, ops.writes⟩
            (k2.append k3)
        allow :=
          { notRsp := by simp [res, resNotRsp.symm]
            which := fun r hr => by
              simp at hr
              rcases hr with rfl | rfl | rfl <;>
                first
                | exact .inl rfl
                | exact .inr (.inl rfl)
                | exact resOk.elim (.inr ∘ .inl) (.inr ∘ .inr ∘ .inl)
            wordOk := by simp }
        held := by simp [MachState.setReg]
        resOk }
  simp only [selectSetcc, List.append_assoc, lr, ro, res] at hdone ⊢
  exact hdone

/-- Specification of a shift or rotate core executed with operands in `r11` and `rcx`. This is a
mix: `code`, `coreWrites`, `val`, and `flags` are data; `writesR11` and `runs` are proofs. -/
private structure RcxCore (x y : BitVec 64) where
  /-- core instruction sequence operating on `r11` and `rcx` -/
  code : List Instr
  /-- registers modified by `code` -/
  coreWrites : List Reg
  /-- computed result word written into `r11` -/
  val : BitVec 64
  /-- resulting flags as a function of the pre-core state -/
  flags : MachState → Flags
  /-- `code` writes only `r11` -/
  writesR11 : ∀ r ∈ coreWrites, r = .r11
  /-- `code` executes from any state holding `x` in `r11` and `y` in `rcx` -/
  runs :
    ∀ m : MachState,
      m.regs .r11 = some x →
        m.regs .rcx = some y →
        KRun code coreWrites [] m
          { m.setReg .r11 val with
            flags := flags m, rip := m.rip }

/-- An `rcx`-based binary operation runs to `BinDoneSite` when `rcx` is not live. -/
private theorem kRun_binWithRcx_dead {b : BinSite} {spot : Spot} (ready : BinRcxReady b)
    (core : RcxCore b.inputs.lhsVal b.inputs.rhsVal)
    (hrhs : b.site.ctx.src b.inputs.rhs = .loc spot)
    (hkeep : b.site.ctx.keeps b.site.pc b.site.dst .rcx = false) :
    BinDoneSite b.site
      (moveTo (.reg .r11) (b.site.ctx.src b.inputs.lhs) ++
        (if b.site.ctx.keeps b.site.pc b.site.dst .rcx then [.movRR .r10 .rcx] else []) ++
        moveTo (.reg .rcx) (b.site.ctx.src b.inputs.rhs) ++
        core.code ++
        (if b.site.ctx.keeps b.site.pc b.site.dst .rcx then [.movRR .rcx .r10] else []) ++
        finish b.site.dst)
      core.val := by
  obtain ⟨m1, k1, held1⟩ :=
    KRun.ofMoveToReg .r11 (by decide) (b.site.ctx.src b.inputs.lhs) ready.base.operands.lhsHeld
  have hy1 :=
    (srcValue_kept k1.writes
          { defined := ready.base.siteOk.body.defined
            notSrc := fun r e => by simpa using (src_reg_ok ready.base.operands.rhsOk r e).2.2
            notRsp := by decide }).trans
      ready.base.operands.rhsHeld
  rw [hrhs] at hy1
  obtain ⟨m2, k2, held2⟩ := KRun.ofMoveToReg .rcx (by decide) (.loc spot) hy1
  have k :=
    (k1.append k2).append (core.runs m2 ((writes_kept k2.writes (by decide)).trans held1) held2)
  have dstOk : target.DstOk b.site.ctx.frame.stackBytes b.site.dst := by
    rw [ready.base.siteOk.dstEq]
    exact dstOk_spot ready.base.siteOk.locOk
  have hdone :=
    kRun_binDone (site := b.site) (spec := ⟨_, _, .r11, core.val, _⟩)
      { body := ready.base.siteOk.body
        dstOk
        krun := k
        allow :=
          { notRsp := by
              simp
              exact fun h => by cases core.writesR11 .rsp h
            which := fun r hr => by
              simp only [List.mem_append, List.mem_singleton] at hr
              rcases hr with (rfl | rfl) | hcw
              · exact .inr (.inl rfl)
              · exact .inr (.inr (.inr (.inl ⟨hkeep, by decide⟩)))
              · rw [core.writesR11 r hcw]
                exact .inr (.inl rfl)
            wordOk := by simp }
        held := by simp [MachState.setReg]
        resOk := .inl rfl }
  simp only [finish, hrhs, hkeep, Bool.false_eq_true, ite_false, List.append_nil,
    List.append_assoc] at hdone ⊢
  exact hdone

/-- Allowed-write evidence for a live-`rcx` shift or rotate that restores `rcx` from `r10`. -/
private theorem rcx_live_allow {b : BinSite} {coreWrites : List Reg} {m4 : MachState}
    {c : BitVec 64} (writesR11 : ∀ r ∈ coreWrites, r = .r11)
    (rcxHeld : b.site.state.regs .rcx = some c) :
    PatDoneAllow b.site
      { m4.setReg .rcx c with
        flags := m4.flags, rip := m4.rip }
      ([.r11] ++ ([.r10] ++ ([.rcx] ++ (coreWrites ++ [.rcx])))) [] :=
  { notRsp := by
      simp
      exact fun h => by cases writesR11 .rsp h
    which := fun r hr => by
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | hcw | rfl
      · exact .inr (.inl rfl)
      · exact .inl rfl
      · exact
          .inr
            (.inr
              (.inr
                (.inr
                  (by
                    simp [MachState.setReg]
                    exact rcxHeld.symm))))
      · rw [writesR11 r hcw]
        exact .inr (.inl rfl)
      · exact
          .inr
            (.inr
              (.inr
                (.inr
                  (by
                    simp [MachState.setReg]
                    exact rcxHeld.symm))))
    wordOk := by simp }

/-- An `rcx`-based binary operation runs to `BinDoneSite` while saving and restoring live `rcx` in
`r10`. -/
private theorem kRun_binWithRcx_live {b : BinSite} {spot : Spot} (ready : BinRcxReady b)
    (core : RcxCore b.inputs.lhsVal b.inputs.rhsVal)
    (hrhs : b.site.ctx.src b.inputs.rhs = .loc spot)
    (hkeep : b.site.ctx.keeps b.site.pc b.site.dst .rcx = true) :
    BinDoneSite b.site
      (moveTo (.reg .r11) (b.site.ctx.src b.inputs.lhs) ++
        (if b.site.ctx.keeps b.site.pc b.site.dst .rcx then [.movRR .r10 .rcx] else []) ++
        moveTo (.reg .rcx) (b.site.ctx.src b.inputs.rhs) ++
        core.code ++
        (if b.site.ctx.keeps b.site.pc b.site.dst .rcx then [.movRR .rcx .r10] else []) ++
        finish b.site.dst)
      core.val := by
  obtain ⟨m1, k1, held1⟩ :=
    KRun.ofMoveToReg .r11 (by decide) (b.site.ctx.src b.inputs.lhs) ready.base.operands.lhsHeld
  have hy1 :=
    (srcValue_kept k1.writes
          { defined := ready.base.siteOk.body.defined
            notSrc := fun r e => by simpa using (src_reg_ok ready.base.operands.rhsOk r e).2.2
            notRsp := by decide }).trans
      ready.base.operands.rhsHeld
  rw [hrhs] at hy1
  obtain ⟨c, rcxHeld⟩ := Option.isSome_iff_exists.mp (ready.kept .rcx hkeep)
  have k2 :=
    KRun.setReg (state := m1) ⟨.movRR .r10 .rcx, .r10, c, m1.flags⟩ (by simp [keepsRsp])
      (by
        simp [execPlain, (writes_kept k1.writes (by decide)).trans rcxHeld]
        rfl)
  let m2 := { m1.setReg .r10 c with rip := m1.rip }
  have hy2 :=
    (srcValue_kept k2.writes
          { defined := k1.writes.defined ready.base.siteOk.body.defined
            notSrc := fun r e => by
              have h := (src_reg_ok ready.base.operands.rhsOk r (hrhs.trans e)).2.1
              simpa using h
            notRsp := by simp }).trans
      hy1
  obtain ⟨m3, k3, held3⟩ := KRun.ofMoveToReg .rcx (by decide) (.loc spot) hy2
  have held1' : m3.regs .r11 = some b.inputs.lhsVal := by
    rw [writes_kept k3.writes (by decide)]
    exact held1
  let m4 :=
    { m3.setReg .r11 core.val with
      flags := core.flags m3, rip := m3.rip }
  have saved : m4.regs .r10 = some c := by
    change (m3.setReg .r11 core.val).regs .r10 = some c
    rw [show (m3.setReg .r11 core.val).regs .r10 = m3.regs .r10 by simp [MachState.setReg]]
    rw [writes_kept k3.writes (by decide)]
    simp [MachState.setReg]
    rfl
  have k5 :=
    KRun.setReg (state := m4) ⟨.movRR .rcx .r10, .rcx, c, m4.flags⟩ (by simp [keepsRsp])
      (by
        simp [execPlain, saved]
        rfl)
  have k := k1.append (k2.append (k3.append ((core.runs m3 held1' held3).append k5)))
  have dstOk : target.DstOk b.site.ctx.frame.stackBytes b.site.dst := by
    rw [ready.base.siteOk.dstEq]
    exact dstOk_spot ready.base.siteOk.locOk
  have hdone :=
    kRun_binDone (site := b.site) (spec := ⟨_, _, .r11, core.val, _⟩)
      { body := ready.base.siteOk.body
        dstOk
        krun := k
        allow := rcx_live_allow core.writesR11 rcxHeld
        held := by simp [m4, MachState.setReg]
        resOk := .inl rfl }
  simp only [finish, hrhs, hkeep, ite_true, List.append_assoc] at hdone ⊢
  exact hdone

/-- Executing an `rcx`-based binary operation preserves live `rcx` via `r10` when needed. -/
private theorem kRun_binWithRcx {b : BinSite} {spot : Spot} (ready : BinRcxReady b)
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
  by_cases hkeep : b.site.ctx.keeps b.site.pc b.site.dst .rcx = true
  · exact kRun_binWithRcx_live ready core hrhs hkeep
  · exact kRun_binWithRcx_dead ready core hrhs (Bool.eq_false_iff.mpr hkeep)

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
    obtain ⟨m1, k1, held1⟩ :=
      KRun.ofMoveToReg res resNotRsp (b.site.ctx.src b.inputs.lhs) ready.base.operands.lhsHeld
    have hy : b.inputs.rhsVal = BitVec.ofNat 64 count := by
      have h := ready.base.operands.rhsHeld
      rw [hrhs] at h
      erw [SelTarget.srcValue] at h
      exact (Option.some.inj h).symm
    have val := shiftVal b.inputs.lhsVal (BitVec.ofNat 64 count) m1.flags
    simp only [BitVec.toNat_ofNat, show count % 2 ^ 64 % 64 = count % 64 by omega] at val
    rw [hy]
    have hdone :=
      kRun_binResult (site := b.site) (spec :=
        ⟨_, .shiftI sop res (count % 64), op.eval b.inputs.lhsVal (BitVec.ofNat 64 count),
          (sop.eval b.inputs.lhsVal (count % 64) m1.flags).flags, m1⟩)
        { body := ready.base.siteOk.body
          dstOk
          krun := k1
          keeps := by simp [keepsRsp, res, resNotRsp]
          ran := by
            simp [execPlain, held1, Option.bind,
              Nat.mod_eq_of_lt (Nat.mod_lt count (by omega : 0 < 64)), val, res] }
    simp only [selectShift, res, List.append_assoc] at hdone ⊢
    exact hdone
  | loc
    spot =>
    let core : RcxCore b.inputs.lhsVal b.inputs.rhsVal :=
      { code := [.shiftCL sop .r11]
        coreWrites := [.r11]
        val := op.eval b.inputs.lhsVal b.inputs.rhsVal
        flags := fun m => (sop.eval b.inputs.lhsVal (b.inputs.rhsVal.toNat % 64) m.flags).flags
        writesR11 := fun _ h => by simpa using h
        runs := fun m hx hy =>
          KRun.setReg (state := m)
            ⟨.shiftCL sop .r11, .r11, op.eval b.inputs.lhsVal b.inputs.rhsVal,
              (sop.eval b.inputs.lhsVal (b.inputs.rhsVal.toNat % 64) m.flags).flags⟩
            (by simp [keepsRsp])
            (by
              simp [execPlain, hx, hy, Option.bind, shiftVal]
              rfl) }
    have hdone := kRun_binWithRcx ready core hrhs
    simp only [selectShift, hrhs, core] at hdone ⊢
    exact hdone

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
  have hor64 :
    (((x.toNat % 2 ^ 32) <<< (y.toNat % 32) % 2 ^ 32) |||
        ((x.toNat % 2 ^ 32) >>> (32 - y.toNat % 32))) <
      2 ^ 64 :=
    Nat.lt_trans hor (by decide)
  simp only [BinOp.eval, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hor64, Nat.mod_eq_of_lt hor, Nat.mod_eq_of_lt hor64]

/-- Running `[rotl32CL r11, movRR32 r11 r11]` from `x` in `r11` and `y` in `rcx` computes
`BinOp.eval .rol32 x y` in `r11`. -/
private theorem rol32_cl_krun {m : MachState} {x y : BitVec 64} (hx : m.regs .r11 = some x)
    (hy : m.regs .rcx = some y) :
    KRun [.rotl32CL .r11, .movRR32 .r11 .r11] [.r11, .r11] [] m
      { m.setReg .r11 (BinOp.eval .rol32 x y) with
        flags := Flags.undefined, rip := m.rip } := by
  have setReg_r11 :
    ∀ v1 v2,
      {
          (({ m.setReg .r11 v1 with
                flags := Flags.undefined, rip := m.rip }).setReg
            .r11 v2) with
          flags := Flags.undefined, rip := m.rip } =
        { m.setReg .r11 v2 with
          flags := Flags.undefined, rip := m.rip } := by
    intro v1 v2
    cases m
    simp only [MachState.setReg, MachState.mk.injEq, and_true]
    funext r
    by_cases hr : r = .r11 <;> simp [hr]
  by_cases hz : y.toNat % 32 = 0
  · let low := BitVec.ofNat 64 (x.toNat % 2 ^ 32)
    have s1 :=
      KRun.setReg (state := m) ⟨.rotl32CL .r11, .r11, low, Flags.undefined⟩ (by simp [keepsRsp])
        (by simp [execPlain, hx, hy, hz, low])
    have s2 :=
      KRun.setReg (state :=
        { m.setReg .r11 low with
          flags := Flags.undefined, rip := m.rip })
        ⟨.movRR32 .r11 .r11, .r11, BinOp.eval .rol32 x y, Flags.undefined⟩ (by simp [keepsRsp])
        (by
          have hlow : (low.setWidth 32).setWidth 64 = BinOp.eval .rol32 x y := by
            rw [← rol32_zero_eq x y hz]
            apply BitVec.eq_of_toNat_eq
            simp [low]
          simp [execPlain, MachState.setReg, hlow])
    simpa [setReg_r11] using s1.append s2
  · let rotv :=
      BitVec.ofNat 64
        (((x.toNat % 2 ^ 32) <<< (y.toNat % 32) % 2 ^ 32) |||
          ((x.toNat % 2 ^ 32) >>> (32 - y.toNat % 32)))
    have s1 :=
      KRun.setReg (state := m) ⟨.rotl32CL .r11, .r11, rotv, Flags.undefined⟩ (by simp [keepsRsp])
        (by simp [execPlain, hx, hy, hz, rotv])
    have s2 :=
      KRun.setReg (state :=
        { m.setReg .r11 rotv with
          flags := Flags.undefined, rip := m.rip })
        ⟨.movRR32 .r11 .r11, .r11, BinOp.eval .rol32 x y, Flags.undefined⟩ (by simp [keepsRsp])
        (by
          simp only [execPlain, MachState.setReg, ↓reduceIte, Option.bind_eq_bind, Option.bind_some,
            Option.pure_def, rotv]
          rw [rol32_low32_eq x y])
    simpa [setReg_r11] using s1.append s2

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
    obtain ⟨m1, k1, held1⟩ :=
      KRun.ofMoveToReg res resNotRsp (b.site.ctx.src b.inputs.lhs) ready.base.operands.lhsHeld
    have hy : b.inputs.rhsVal = BitVec.ofNat 64 count := by
      have h := ready.base.operands.rhsHeld
      rw [hrhs] at h
      erw [SelTarget.srcValue] at h
      exact (Option.some.inj h).symm
    have hlt32 : count % 32 < 32 := Nat.mod_lt count (by omega)
    rw [hy]
    by_cases hz : count % 32 = 0
    · have hdone :=
        kRun_binResult (site := b.site) (spec :=
          ⟨_, .movRR32 res res, BinOp.eval .rol32 b.inputs.lhsVal (BitVec.ofNat 64 count), m1.flags,
            m1⟩)
          { body := ready.base.siteOk.body
            dstOk
            krun := k1
            keeps := by simp [keepsRsp, res, resNotRsp]
            ran := by
              have hmod : (BitVec.ofNat 64 count).toNat % 32 = 0 := by
                simp only [BitVec.toNat_ofNat]
                omega
              simp [execPlain, held1, Option.bind, res,
                rol32_zero_eq b.inputs.lhsVal (BitVec.ofNat 64 count) hmod]
              rfl }
      simp only [selectRotl32, hz, ite_true, res, List.append_assoc] at hdone ⊢
      exact hdone
    · have hdone :=
        kRun_binResult (site := b.site) (spec :=
          ⟨_, .rotl32I res (count % 32), BinOp.eval .rol32 b.inputs.lhsVal (BitVec.ofNat 64 count),
            Flags.undefined, m1⟩)
          { body := ready.base.siteOk.body
            dstOk
            krun := k1
            keeps := by simp [keepsRsp, res, resNotRsp]
            ran := by
              simp [execPlain, held1, Option.bind, hz, Nat.mod_eq_of_lt hlt32, BinOp.eval, res] }
      simp only [selectRotl32, hz, ite_false, res, List.append_assoc] at hdone ⊢
      exact hdone
  | loc
    spot =>
    let core : RcxCore b.inputs.lhsVal b.inputs.rhsVal :=
      { code := [.rotl32CL .r11, .movRR32 .r11 .r11]
        coreWrites := [.r11, .r11]
        val := BinOp.eval .rol32 b.inputs.lhsVal b.inputs.rhsVal
        flags := fun _ => Flags.undefined
        writesR11 := fun _ h => by simp_all
        runs := fun m hx hy => rol32_cl_krun hx hy }
    have hdone := kRun_binWithRcx ready core hrhs
    simp only [selectRotl32, hrhs, core] at hdone ⊢
    exact hdone

end Millipede.X64.Sel
