module

public import Millipede.Target.X64.SelOkPieces

/-!
# x86-64's binary operations

This module proves the straight-line binary-operation patterns `bin_alu`, `bin_low32`, `bin_mul`,
`bin_setcc`, `bin_shift`, and `bin_rol32`, targeting `SelTarget.BinDoneSite`. Three shared Hoare
combinators factor the patterns on top of `StraightRun.of_straight`:

- `inPlace_bin_runs` handles two-operand instructions computing in `inPlace dst rhs` for `bin_alu`
  and `bin_mul` via `CiscAluSpec`.
- `unary_result_runs` and `bin_imm_step` handle single-instruction operations targeting
  `resultReg dst` for `bin_low32` and the immediate arms of `bin_shift` and `bin_rol32` via
  `UnaryResultSpec`.
- `binWithRcx_runs` handles `cl`-indexed operations in `bin_shift` and `bin_rol32` on non-immediate
  counts uniformly across both live and dead `rcx` via `hoare_condCopy`.
-/

namespace Millipede.X64.Sel

open Millipede.Backend
open Millipede.Backend.SelTarget (StraightBin BinOutcome)
open Millipede.Lin (Loc)
open Millipede.Flat (BinOp)

/-! ## Pattern bundles and shared completion helpers -/

/-- Combined preconditions for shift and 32-bit rotate patterns that may clobber and restore `rcx`.
This is proof-only evidence. -/
public structure BinRcxReady (site : PatSite) (inputs : BinInputs) : Prop where
  /-- site and binary operands satisfy `PatBinReady` -/
  base : PatBinReady site inputs
  /-- live registers after the instruction hold defined words -/
  kept : target.KeptHeld site.ctx site.pc site.dst site.state

/-- Specification of a prefix loading into `resultReg site.dst` followed by one pure instruction
computing `value` into `resultReg site.dst`. This is a mix: `pre`, `instr`, and `mid` are data,
and the remaining fields are proofs. -/
private structure UnaryResultSpec (site : PatSite) (value : BitVec 64) where
  /-- prefix loading the operand into `resultReg site.dst` -/
  pre : List Instr
  /-- single pure instruction updating `resultReg site.dst` -/
  instr : Instr
  /-- state reached after `pre` -/
  mid : MachState
  /-- `pre` runs writing only `resultReg site.dst` -/
  runPre : StraightRun target pre (.reg (resultReg site.dst)) site.state mid
  /-- `instr` writes only `resultReg site.dst` -/
  writes : pureWrites instr = some [resultReg site.dst]
  /-- `instr` evaluates via `straightExec` leaving `value` in `resultReg site.dst` -/
  runs : ∃ dst, straightExec [instr] mid = some dst ∧ dst.regs (resultReg site.dst) = some value

/-- Completes a `UnaryResultSpec` with `moveTo site.dst`. -/
private theorem unary_result_runs {site : PatSite} {value : BitVec 64} (ready : PatReady site)
    (spec : UnaryResultSpec site value) :
    BinDoneSite site
      ((spec.pre ++ [spec.instr]) ++ moveTo site.dst (.loc (.reg (resultReg site.dst)))) value := by
  obtain ⟨-, resOk⟩ := resultReg_ok ready.dstOk
  let res : Reg := resultReg site.dst
  obtain ⟨dst, rStep, hHeld⟩ :=
    StraightRun.of_straight_post (rs := [res])
      (by
        rw [codeWrites_singleton]
        exact spec.writes)
      spec.runs
  obtain ⟨next, sb⟩ :=
    finish_scratch
      ⟨[res] ++ [res], dst, ready, spec.runPre.append rStep, fun r hr => by
        rcases List.mem_append.mp hr with hr | hr <;>
          · rw [List.mem_singleton.mp hr]
            exact resOk.elim (.inr ∘ .inl) (.inr ∘ .inr),
        hHeld, resOk⟩
  exact ⟨next, BinOutcome.ofStraight sb⟩

/-- Specification of a single pure instruction updating `resultReg site.dst` from `x` to `val`.
This is a mix: `instr` is data, and `writes` and `step` are proofs. -/
private structure ImmUnarySpec (site : PatSite) (x val : BitVec 64) where
  /-- single pure instruction updating `resultReg site.dst` -/
  instr : Instr
  /-- `instr` writes only `resultReg site.dst` -/
  writes : pureWrites instr = some [resultReg site.dst]
  /-- `instr` evaluates via `straightExec` from `x` to `val` in `resultReg site.dst` -/
  step :
    ∀ m : MachState,
      m.regs (resultReg site.dst) = some x →
        ∃ dst, straightExec [instr] m = some dst ∧ dst.regs (resultReg site.dst) = some val

/-- Moves `src` into `resultReg site.dst`, runs one pure instruction `spec.instr` updating
`resultReg`, and finishes into `site.dst`. Shared by the immediate arms of `bin_shift` and
`bin_rol32`. -/
private theorem bin_imm_step {site : PatSite} {src : Src} {x val : BitVec 64}
    (ready : PatReady site) (held : target.srcValue site.state src = some x)
    (spec : ImmUnarySpec site x val) :
    BinDoneSite site
      ((moveTo (.reg (resultReg site.dst)) src ++ [spec.instr]) ++
        moveTo site.dst (.loc (.reg (resultReg site.dst))))
      val := by
  obtain ⟨resNotRsp, -⟩ := resultReg_ok ready.dstOk
  obtain ⟨m1, r1, held1⟩ := hoare_moveTo_reg (resultReg site.dst) resNotRsp src site.state held
  exact unary_result_runs ready ⟨_, spec.instr, m1, r1, spec.writes, spec.step m1 held1⟩

/-! ## In-place two-operand patterns -/

/-- Properties of the working register chosen by `inPlace` at a binary pattern site. This is
proof-only evidence. -/
private structure InPlaceInfo (site : PatSite) (inputs : BinInputs) : Prop where
  /-- the working register is not `r10` -/
  neR10 : inPlace site.dst (site.ctx.src inputs.rhs) ≠ .r10
  /-- the working register is not `rsp` -/
  neRsp : inPlace site.dst (site.ctx.src inputs.rhs) ≠ .rsp
  /-- the right operand does not read the working register -/
  rhsNe :
    ∀ r, site.ctx.src inputs.rhs = .loc (.reg r) → r ≠ inPlace site.dst (site.ctx.src inputs.rhs)
  /-- the working register is either `r11` or the destination register -/
  isR11OrDst :
    inPlace site.dst (site.ctx.src inputs.rhs) = .r11 ∨
      site.dst = .reg (inPlace site.dst (site.ctx.src inputs.rhs))

/-- Derives `InPlaceInfo` from `PatBinReady`. -/
private theorem binPat_inPlace {site : PatSite} {inputs : BinInputs}
    (ready : PatBinReady site inputs) : InPlaceInfo site inputs := by
  have r11Ok : ∀ r, site.ctx.src inputs.rhs = .loc (.reg r) → r ≠ .r11 := fun r e =>
    (src_reg_ok ready.operands.rhsOk r e).2.2
  cases hdst : (site.dst : Spot) with
  | slot _ =>
    exact
      ⟨by simp [hdst, inPlace], by simp [hdst, inPlace], by simpa [hdst, inPlace] using r11Ok,
        .inl (by simp [hdst, inPlace])⟩
  | reg d =>
    have hspot : site.dst = .reg d := hdst
    have dOk : d ≠ .rsp ∧ d ≠ .r10 :=
      ⟨dstOk_ne_rsp ready.siteOk.dstOk d hspot, fun h => ready.siteOk.notR10 (by rw [hspot, h])⟩
    cases hread : (site.ctx.src inputs.rhs).reads (.reg d)
    · have hip : inPlace site.dst (site.ctx.src inputs.rhs) = d := by
        rw [hspot]
        show (if (site.ctx.src inputs.rhs).reads (.reg d) then .r11 else d) = d
        rw [hread]
        rfl
      refine ⟨?_, ?_, fun r e same => ?_, .inr (by rw [hip, hspot])⟩
      · rw [hip]
        exact dOk.2
      · rw [hip]
        exact dOk.1
      rw [hip] at same
      subst same
      have ht := (Src.reads_iff _ _).mpr e
      simp [hread] at ht
    · have hip : inPlace site.dst (site.ctx.src inputs.rhs) = .r11 := by
        rw [hspot]
        show (if (site.ctx.src inputs.rhs).reads (.reg d) then .r11 else d) = .r11
        rw [hread]
        rfl
      exact ⟨by simp [hip], by simp [hip], by simpa [hip] using r11Ok, .inl hip⟩

/-- Execution witness for preparing the right operand and running an in-place CISC binary
instruction. This is proof-only evidence. -/
private structure CiscAluStep (rhsCode : List Instr) (instr : Instr) (t : Reg) (val : BitVec 64)
    (s mid dst : MachState) : Prop where
  /-- preparing the right operand runs writing only `r10` -/
  runRhs : StraightRun target rhsCode (.reg .r10) s mid
  /-- executing `instr` steps `mid` to `dst` -/
  exec : straightExec [instr] mid = some dst
  /-- `t` holds `val` in `dst` -/
  held : dst.regs t = some val

/-- Specification of an in-place CISC binary instruction `aluInstr` or `imulRR` executed after
loading `lhs` into `inPlace site.dst rhs`. This is a mix: `rhsCode` and `instr` are data, and
`writes` and `step` are proofs. -/
private structure CiscAluSpec (site : PatSite) (inputs : BinInputs) (val : BitVec 64) where
  /-- code preparing the right operand in `r10` -/
  rhsCode : List Instr
  /-- single pure instruction updating `inPlace site.dst rhs` -/
  instr : Instr
  /-- `instr` modifies only `inPlace site.dst rhs` -/
  writes : pureWrites instr = some [inPlace site.dst (site.ctx.src inputs.rhs)]
  /-- preparing `rhs` and running `instr` writes `val` into `inPlace site.dst rhs` -/
  step :
    ∀ s : MachState,
      target.srcValue s (site.ctx.src inputs.rhs) = some inputs.rhsVal →
        s.regs (inPlace site.dst (site.ctx.src inputs.rhs)) = some inputs.lhsVal →
        ∃ mid dst,
          CiscAluStep rhsCode instr (inPlace site.dst (site.ctx.src inputs.rhs)) val s mid dst

/-- Shared Hoare skeleton for `bin_alu` and `bin_mul` that loads `lhs` into `inPlace dst rhs`, runs
`spec.rhsCode` writing only `r10`, executes `spec.instr` via `StraightRun.of_straight`, and
finishes into `site.dst`. -/
private theorem inPlace_bin_runs {site : PatSite} {inputs : BinInputs} {val : BitVec 64}
    (ready : PatBinReady site inputs) (spec : CiscAluSpec site inputs val) :
    BinDoneSite site
      (moveTo (.reg (inPlace site.dst (site.ctx.src inputs.rhs))) (site.ctx.src inputs.lhs) ++
        spec.rhsCode ++
        [spec.instr] ++
        moveTo site.dst (.loc (.reg (inPlace site.dst (site.ctx.src inputs.rhs)))))
      val := by
  have ip := binPat_inPlace ready
  let t : Reg := inPlace site.dst (site.ctx.src inputs.rhs)
  obtain ⟨m1, r1, held1⟩ :=
    hoare_moveTo_reg t ip.neRsp (site.ctx.src inputs.lhs) site.state ready.operands.lhsHeld
  have rhsKept : target.srcValue m1 (site.ctx.src inputs.rhs) = some inputs.rhsVal :=
    (r1.srcValue_kept _ ready.siteOk.body.defined fun r e hm =>
          ip.rhsNe r e (List.mem_singleton.mp hm)).trans
      ready.operands.rhsHeld
  obtain ⟨mid, dst, hstep⟩ := spec.step m1 rhsKept held1
  have rStep :=
    StraightRun.of_straight (code := [spec.instr]) (rs := [t]) (src := mid) (dst := dst)
      (by
        rw [codeWrites_singleton]
        exact spec.writes)
      hstep.exec
  obtain ⟨next, sb⟩ :=
    finish_scratch
      ⟨([t] ++ [Reg.r10]) ++ [t], _, ready.siteOk, (r1.append hstep.runRhs).append rStep,
        fun r hr => by
        simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with (rfl | rfl) | rfl
        · exact ip.isR11OrDst.elim (.inr ∘ .inl) (.inr ∘ .inr)
        · exact .inl rfl
        · exact ip.isR11OrDst.elim (.inr ∘ .inl) (.inr ∘ .inr), hstep.held, ip.isR11OrDst⟩
  exact ⟨next, BinOutcome.ofStraight sb⟩

/-- The ALU pattern computes in the destination's register, or in `r11` when `rhs` reads it. -/
public theorem bin_alu {site : PatSite} {inputs : BinInputs} {op : BinOp} {aluOp : AluOp}
    (ready : PatBinReady site inputs) (hop : aluOpOf op = some aluOp) :
    BinDoneSite site (selectAlu aluOp site.dst (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs))
      (op.eval inputs.lhsVal inputs.rhsVal) := by
  have ip := binPat_inPlace ready
  let t : Reg := inPlace site.dst (site.ctx.src inputs.rhs)
  let ro : AluSrc := (toAluSrc .r10 (site.ctx.src inputs.rhs)).operand
  let x64 : BitVec 64 := inputs.lhsVal
  let y64 : BitVec 64 := inputs.rhsVal
  have hval : (aluOp.eval x64 y64).value = some (op.eval x64 y64) := by
    cases op <;> simp [aluOpOf] at hop <;> subst hop <;> rfl
  have notCmp : (aluOp == .cmp) = false := by
    cases op <;> simp [aluOpOf] at hop <;> subst hop <;> rfl
  refine
    inPlace_bin_runs ready
      ⟨(toAluSrc .r10 (site.ctx.src inputs.rhs)).code, aluInstr aluOp t ro, by
        simp [pureWrites_aluInstr ip.neRsp, notCmp, t], fun s hr ht => ?_⟩
  obtain ⟨m, r2, hopHeld⟩ := hoare_toAluSrc .r10 (by decide) (site.ctx.src inputs.rhs) s hr
  have ht' : m.regs t = some x64 := (keptReg r2 t ip.neR10).trans ht
  have hopHeld' : ro.value m.regs = some y64 := hopHeld
  have hstep := execPlain_aluInstr (op := aluOp) (dst := t) (operand := ro) (s := m) ⟨ht', hopHeld'⟩
  refine
    ⟨m,
      { m.setReg t (op.eval x64 y64) with
        flags := (aluOp.eval x64 y64).flags, rip := m.rip },
      ⟨r2, by simp [straightExec, hstep, hval], by simp [MachState.setReg, t, x64, y64]⟩⟩

/-- The multiplication pattern computes the product in `inPlace`'s register. -/
public theorem bin_mul {site : PatSite} {inputs : BinInputs} (ready : PatBinReady site inputs) :
    BinDoneSite site (selectMul site.dst (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs))
      (BinOp.eval .mul inputs.lhsVal inputs.rhsVal) := by
  have ip := binPat_inPlace ready
  let t : Reg := inPlace site.dst (site.ctx.src inputs.rhs)
  let rreg : Reg := (toReg .r10 (site.ctx.src inputs.rhs)).reg
  let x64 : BitVec 64 := inputs.lhsVal
  let y64 : BitVec 64 := inputs.rhsVal
  refine
    inPlace_bin_runs ready
      ⟨(toReg .r10 (site.ctx.src inputs.rhs)).code, .imulRR t rreg, by
        simp [pureWrites, t, ip.neRsp], fun s hr ht => ?_⟩
  obtain ⟨m, r2, hreg⟩ := hoare_toReg .r10 (by decide) (site.ctx.src inputs.rhs) s hr
  have ht' : m.regs t = some x64 := (keptReg r2 t ip.neR10).trans ht
  have hreg' : m.regs rreg = some y64 := hreg
  exact
    ⟨m, _,
      ⟨r2, by
        simp [straightExec, execPlain, ht', hreg']
        rfl, by simp [MachState.setReg, BinOp.eval, t, x64, y64]⟩⟩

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
public theorem bin_low32 {site : PatSite} {src : Lin.Operand (Loc Reg)} {x : BitVec 64}
    (ready : PatReady site) (held : target.srcValue site.state (site.ctx.src src) = some x) :
    BinDoneSite site (selectLow32 site.dst (site.ctx.src src))
      (x &&& BitVec.ofNat 64 (2 ^ 32 - 1)) := by
  obtain ⟨resNotRsp, -⟩ := resultReg_ok ready.dstOk
  let res : Reg := resultReg site.dst
  obtain ⟨m1, r1, held1⟩ := hoare_toReg res resNotRsp (site.ctx.src src) site.state held
  exact
    unary_result_runs ready
      ⟨(toReg res (site.ctx.src src)).code, .movRR32 res (toReg res (site.ctx.src src)).reg, m1, r1,
        by simp [pureWrites, res, resNotRsp], by
        simp [straightExec, execPlain, held1, MachState.setReg, setWidth_low32, res]⟩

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
public theorem bin_setcc {site : PatSite} {inputs : BinInputs} {op : BinOp} {cond : Cond}
    (ready : PatBinReady site inputs) (hop : condOfBinOp op = some cond) :
    BinDoneSite site (selectSetcc cond site.dst (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs))
      (op.eval inputs.lhsVal inputs.rhsVal) := by
  obtain ⟨mid, rOps, hvals⟩ := hoare_operands ready.siteOk.body.defined ready.operands
  let x64 : BitVec 64 := inputs.lhsVal
  let y64 : BitVec 64 := inputs.rhsVal
  obtain ⟨holds, evals, word⟩ := condOfBinOp_eval hop x64 y64
  obtain ⟨resNotRsp, resOk⟩ := resultReg_ok ready.siteOk.dstOk
  let lr : Reg := (toReg .r11 (site.ctx.src inputs.lhs)).reg
  let ro : AluSrc := (toAluSrc .r10 (site.ctx.src inputs.rhs)).operand
  let res : Reg := resultReg site.dst
  have hcmp :=
    execPlain_aluInstr (op := .cmp) (dst := lr) (operand := ro) (s := mid) ⟨hvals.1, hvals.2⟩
  obtain ⟨dst, rPair, hRes⟩ :=
    StraightRun.of_straight_post (code := [aluInstr .cmp lr ro, .setcc cond res]) (rs := [res])
      (src := mid) (post := fun d => d.regs res = some (op.eval x64 y64))
      (by
        simp only [codeWrites, List.mapM_cons, List.mapM_nil, bind, pure]
        rw [pureWrites_aluInstr (op := .cmp) (dst := lr) (operand := ro)
            (toReg_ne ready.operands.lhsOk).1]
        simp [pureWrites, res, resNotRsp])
      (by
        simp only [straightExec]
        rw [hcmp]
        simp only [Option.bind_some, execPlain, Option.bind_eq_bind]
        rw [evals]
        simp [word, MachState.setReg])
  obtain ⟨next, sb⟩ :=
    finish_scratch (value := op.eval x64 y64)
      ⟨[Reg.r11, Reg.r10] ++ [res], dst, ready.siteOk, rOps.append rPair, fun r hr => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with (rfl | rfl) | rfl
        · exact .inr (.inl rfl)
        · exact .inl rfl
        · exact resOk.elim (.inr ∘ .inl) (.inr ∘ .inr), hRes, resOk⟩
  have hcode :
    selectSetcc cond site.dst (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs) =
      (((toReg .r11 (site.ctx.src inputs.lhs)).code ++
            (toAluSrc .r10 (site.ctx.src inputs.rhs)).code) ++
          [aluInstr .cmp lr ro, .setcc cond res]) ++
        moveTo site.dst (.loc (.reg res)) := by
    simp [selectSetcc, lr, ro, res, List.append_assoc]
  rw [hcode]
  exact ⟨next, BinOutcome.ofStraight sb⟩

/-! ## `rcx`-indexed shifts and 32-bit rotations (`bin_shift`, `bin_rol32`) -/

/-- Specification of a shift or rotate core executed with operands in `r11` and `rcx`. This is a
mix: `code` and `val` are data, and `writes` and `runs` are proofs. -/
private structure RcxCore (x y : BitVec 64) where
  /-- core pure instruction sequence operating on `r11` and `rcx` -/
  code : List Instr
  /-- computed result word written into `r11` -/
  val : BitVec 64
  /-- every instruction in `code` writes only `r11` -/
  writes : ∃ rs, codeWrites code = some rs ∧ ∀ r ∈ rs, r = .r11
  /-- `code` executes via `straightExec` from `x` in `r11` and `y` in `rcx`, leaving `val` in `r11` -/
  runs :
    ∀ m : MachState,
      m.regs .r11 = some x →
        m.regs .rcx = some y → ∃ dst, straightExec code m = some dst ∧ dst.regs .r11 = some val

/-- Unified Hoare proof for `rcx`-based binary operations across both live and dead `rcx`, using
`hoare_condCopy` to save and restore `rcx` in `r10` iff `ctx.keeps pc dst .rcx`. -/
private theorem binWithRcx_runs {site : PatSite} {inputs : BinInputs} {spot : Spot}
    (ready : BinRcxReady site inputs) (core : RcxCore inputs.lhsVal inputs.rhsVal)
    (hrhs : site.ctx.src inputs.rhs = .loc spot) :
    BinDoneSite site
      (moveTo (.reg .r11) (site.ctx.src inputs.lhs) ++
        (if site.ctx.keeps site.pc site.dst .rcx then [.movRR .r10 .rcx] else []) ++
        moveTo (.reg .rcx) (site.ctx.src inputs.rhs) ++
        core.code ++
        (if site.ctx.keeps site.pc site.dst .rcx then [.movRR .rcx .r10] else []) ++
        finish site.dst)
      core.val := by
  let keep := site.ctx.keeps site.pc site.dst .rcx
  obtain ⟨m1, r1, held1⟩ :=
    hoare_moveTo_reg .r11 (by decide) (site.ctx.src inputs.lhs) site.state
      ready.base.operands.lhsHeld
  have hy1 : target.srcValue m1 (.loc spot) = some inputs.rhsVal := by
    rw [← hrhs]
    exact
      (r1.srcValue_kept _ ready.base.siteOk.body.defined fun r e hm =>
            (src_reg_ok ready.base.operands.rhsOk r e).2.2 (List.mem_singleton.mp hm)).trans
        ready.base.operands.rhsHeld
  obtain ⟨m2, r2, hSaved2⟩ :=
    hoare_condCopy (cond := keep) (dst := .r10) (src := .rcx) (by decide) (ready.kept .rcx) m1
      (fun _ => keptReg r1 .rcx (by decide))
  have hy2 : target.srcValue m2 (.loc spot) = some inputs.rhsVal :=
    (r2.srcValue_kept _ (r1.writes.defined ready.base.siteOk.body.defined) fun r e hm =>
          (src_reg_ok ready.base.operands.rhsOk r (hrhs.trans e)).2.1
            (List.mem_singleton.mp hm)).trans
      hy1
  obtain ⟨m3, r3, held3⟩ := hoare_moveTo_reg .rcx (by decide) (.loc spot) m2 hy2
  obtain ⟨rs, hcw, hrs⟩ := core.writes
  obtain ⟨m4, rCore0, hvalCore⟩ :=
    StraightRun.of_straight_post hcw
      (core.runs m3
        ((keptReg r3 .r11 (by decide)).trans ((keptReg r2 .r11 (by decide)).trans held1)) held3)
  have rCore : StraightRun target core.code (.reg .r11) m3 m4 :=
    rCore0.mono
      ⟨fun r hr => by
        rw [hrs r hr]
        exact List.mem_singleton_self _, by simp [SelFootprint.ofRegs]⟩
  obtain ⟨m5, r5, hRest5⟩ :=
    hoare_condCopy (cond := keep) (dst := .rcx) (src := .r10) (by decide) (ready.kept .rcx) m4
      (fun hk =>
        (keptReg rCore .r10 (by decide)).trans ((keptReg r3 .r10 (by decide)).trans (hSaved2 hk)))
  have rAll := (((r1.append r2).append r3).append rCore).append r5
  have hRcxOk :
    site.ctx.keeps site.pc site.dst .rcx = false ∧ Reg.rcx ∉ calleeSaved ∨
      m5.regs .rcx = site.state.regs .rcx := by
    cases hk : keep
    · exact .inl ⟨hk, by decide⟩
    · exact .inr (hRest5 hk)
  have hPat : target.PatDone site.ctx site.pc site.base site.dst site.state m5 :=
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
  rw [hrhs]
  obtain ⟨next, out⟩ :=
    finish_straight
      ⟨ready.base.siteOk, rAll.straight, hPat, (keptReg r5 .r11 (by decide)).trans hvalCore,
        .inl rfl⟩
  exact
    ⟨next,
      BinOutcome.ofStraight ⟨ready.base.siteOk.body.sp, out.straight, out.valueHeld, out.patDone⟩⟩

/-- The shift patterns run by an immediate or by `cl`, keeping a live `rcx` in `r10`. -/
public theorem bin_shift {site : PatSite} {inputs : BinInputs} {op : BinOp} {sop : ShiftOp}
    (ready : BinRcxReady site inputs)
    (hop : (op = .shl ∧ sop = .shl) ∨ (op = .shr ∧ sop = .shr) ∨ (op = .sar ∧ sop = .sar)) :
    BinDoneSite site
      (selectShift (site.ctx.keeps site.pc site.dst .rcx) sop site.dst (site.ctx.src inputs.lhs)
        (site.ctx.src inputs.rhs))
      (op.eval inputs.lhsVal inputs.rhsVal) := by
  let x64 : BitVec 64 := inputs.lhsVal
  let y64 : BitVec 64 := inputs.rhsVal
  have shiftVal :
    ∀ (v r : BitVec 64) (fl : Flags), (sop.eval v (r.toNat % 64) fl).value = op.eval v r :=
    fun v r fl => by
    rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [ShiftOp.eval, BinOp.eval] <;>
      split <;>
      simp_all
  cases hrhs : site.ctx.src inputs.rhs with
  | imm
    count =>
    have hy : y64 = BitVec.ofNat 64 count := by
      have h := ready.base.operands.rhsHeld
      rw [hrhs] at h
      exact (Option.some.inj h).symm
    have hdone :=
      bin_imm_step (val := op.eval x64 (BitVec.ofNat 64 count)) ready.base.siteOk
        ready.base.operands.lhsHeld
        ⟨.shiftI sop (resultReg site.dst) (count % 64), by
          simp [pureWrites, (resultReg_ok ready.base.siteOk.dstOk).1], fun m hm => by
          have hval := shiftVal x64 (BitVec.ofNat 64 count) m.flags
          simp only [BitVec.toNat_ofNat, show count % 2 ^ 64 % 64 = count % 64 by omega] at hval
          have hm' : m.regs (resultReg site.dst) = some x64 := hm
          simp [straightExec, execPlain, hm', MachState.setReg, hval]⟩
    simpa [selectShift, List.append_assoc, x64, y64, hy] using hdone
  | loc
    spot =>
    let core : RcxCore x64 y64 :=
      ⟨[.shiftCL sop .r11], op.eval x64 y64, ⟨[.r11], rfl, fun _ h => List.mem_singleton.mp h⟩,
        fun m hx hy => by simp [straightExec, execPlain, hx, hy, MachState.setReg, shiftVal]⟩
    simpa [selectShift, hrhs, core, x64, y64] using binWithRcx_runs ready core hrhs

/-- A 32-bit left rotation by a multiple of 32 equals zero-extending the low 32 bits of `x`. -/
private theorem rol32_zero_eq (x y : BitVec 64) (hz : y.toNat % 32 = 0) :
    (x.setWidth 32).setWidth 64 = BinOp.eval .rol32 x y := by
  apply BitVec.eq_of_toNat_eq
  have hdiv : (x.toNat % 2 ^ 32) >>> 32 = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (Nat.mod_lt _ (by decide))
  simp [BinOp.eval, hz, hdiv]

/-- Zero-extending the 32-bit bitwise rotation formula matches `BinOp.eval .rol32`. -/
private theorem rol32_low32_eq (x y : BitVec 64) :
    ((BitVec.ofNat 64
                (((x.toNat % 2 ^ 32) <<< (y.toNat % 32) % 2 ^ 32) |||
                  ((x.toNat % 2 ^ 32) >>> (32 - y.toNat % 32)))).setWidth
            32).setWidth
        64 =
      BinOp.eval .rol32 x y := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (x.toNat % 2 ^ 32) <<< (y.toNat % 32) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have h2 : (x.toNat % 2 ^ 32) >>> (32 - y.toNat % 32) < 2 ^ 32 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))
  have hor := Nat.or_lt_two_pow h1 h2
  have hor64 := Nat.lt_trans hor (by decide : 2 ^ 32 < 2 ^ 64)
  simp only [BinOp.eval, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt hor64, Nat.mod_eq_of_lt hor, Nat.mod_eq_of_lt hor64]

/-- The 32-bit rotate pattern runs by an immediate or by `cl` followed by `mov r32, r32`, keeping a
live `rcx` in `r10`. -/
public theorem bin_rol32 {site : PatSite} {inputs : BinInputs} (ready : BinRcxReady site inputs) :
    BinDoneSite site
      (selectRotl32 (site.ctx.keeps site.pc site.dst .rcx) site.dst (site.ctx.src inputs.lhs)
        (site.ctx.src inputs.rhs))
      (BinOp.eval .rol32 inputs.lhsVal inputs.rhsVal) := by
  let x64 : BitVec 64 := inputs.lhsVal
  let y64 : BitVec 64 := inputs.rhsVal
  cases hrhs : site.ctx.src inputs.rhs with
  | imm
    count =>
    have hy : y64 = BitVec.ofNat 64 count := by
      have h := ready.base.operands.rhsHeld
      rw [hrhs] at h
      exact (Option.some.inj h).symm
    have hnotRsp := (resultReg_ok ready.base.siteOk.dstOk).1
    by_cases hz : count % 32 = 0
    · have hmod : (BitVec.ofNat 64 count).toNat % 32 = 0 := by
        simp [BitVec.toNat_ofNat]
        omega
      have hdone :=
        bin_imm_step (val := BinOp.eval .rol32 x64 (BitVec.ofNat 64 count)) ready.base.siteOk
          ready.base.operands.lhsHeld
          ⟨.movRR32 (resultReg site.dst) (resultReg site.dst), by simp [pureWrites, hnotRsp],
            fun m hm => by
            have hm' : m.regs (resultReg site.dst) = some x64 := hm
            simp [straightExec, execPlain, hm', MachState.setReg, rol32_zero_eq x64 _ hmod]⟩
      simpa [selectRotl32, hz, List.append_assoc, x64, y64, hy] using hdone
    · have hdone :=
        bin_imm_step (val := BinOp.eval .rol32 x64 (BitVec.ofNat 64 count)) ready.base.siteOk
          ready.base.operands.lhsHeld
          ⟨.rotl32I (resultReg site.dst) (count % 32), by simp [pureWrites, hnotRsp], fun m hm => by
            have hm' : m.regs (resultReg site.dst) = some x64 := hm
            simp [straightExec, execPlain, hm', MachState.setReg, hz, BinOp.eval]⟩
      simpa [selectRotl32, hz, List.append_assoc, x64, y64, hy] using hdone
  | loc
    spot =>
    let core : RcxCore x64 y64 :=
      ⟨[.rotl32CL .r11, .movRR32 .r11 .r11], BinOp.eval .rol32 x64 y64,
        ⟨[.r11, .r11], rfl, fun _ h => by
          simp at h
          exact h⟩,
        fun m hx hy => by
        simp only [straightExec, execPlain, MachState.setReg, hx, hy, Option.bind_eq_bind,
          Option.bind_some, Option.pure_def, Option.some.injEq, ↓reduceIte, exists_eq_left']
        by_cases hz : y64.toNat % 32 = 0
        · simp only [hz, ↓reduceIte, Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 256)]
          rw [← rol32_zero_eq x64 y64 hz]
          apply BitVec.eq_of_toNat_eq
          simp
        · simp only [Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 256), hz, ↓reduceIte]
          exact rol32_low32_eq x64 y64⟩
    simpa [selectRotl32, hrhs, core, x64, y64] using binWithRcx_runs ready core hrhs

end Millipede.X64.Sel
