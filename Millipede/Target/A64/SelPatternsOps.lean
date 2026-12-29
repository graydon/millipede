module

public import Millipede.Target.A64.SelPatterns

/-!
# The AArch64 patterns that compute, load, store and branch

The patterns of the AArch64 selector that run on their own from a state in the body of a function:
`bin_runs`, `frameAddr_runs`, `load_runs`, `store_runs`, `jnz_runs`, and `jcmp_runs`, together
with `bin_labels`.

A pattern brings its operands into registers with `Runs.toReg`, computes in the destination's
register or `x16`, and stores the result with `Runs.result` into `SelTarget.StraightBin`. The
operands of a Lin instruction live in allocatable registers or frame words, so code that writes
only `x16`, `x17`, and `x30` keeps them by `srcValue_kept`. Comparisons set the flags via
`Runs.compare`, and `condOfCmp_eval` and `condOfBinOp_eval` relate those flags to Lin's
comparison semantics.
-/

namespace Millipede.A64

open Millipede.Backend
open Millipede.Backend.SelTarget (InBody PatSite BinInputs BinOperands BinOutcome BinDoneSite
  StraightBin)
open Millipede.Lin (Loc)
open Millipede.Flat (BinOp Width)

/-! ## Words and conditions -/

/-- An immediate as a word is the immediate modulo `2^64`. -/
private theorem ofNat_wordOf (value : Nat) :
    BitVec.ofNat 64 (wordOf value) = BitVec.ofNat 64 value :=
  BitVec.eq_of_toNat_eq (by simp [wordOf])

/-- A register operation computes the Lin operation it is selected for. -/
private theorem regOpOf_eval {op : BinOp} {regOp : RegOp} (selected : regOpOf op = some regOp)
    (x y : BitVec 64) : regOp.eval x y = op.eval x y := by cases op <;> cases selected <;> rfl

/-- Subtracting two 64-bit words yields zero iff the words are equal. -/
private theorem sub_beq_zero (x y : BitVec 64) : (x - y == 0) = (x == y) :=
  Bool.eq_iff_iff.mpr (by simp [BitVec.sub_eq_iff_eq_add])

/-- The condition of a Lin comparison holds after a compare exactly when the comparison does. -/
private theorem condOfCmp_eval (cmp : Lin.Cmp) (x y : BitVec 64) :
    (condOfCmp cmp).eval (Flags.ofCompare x y) = some (cmp.eval x y) := by
  have inj := @BitVec.toNat_inj 64 x y
  cases cmp <;>
    simp only [condOfCmp, Cond.eval, Flags.ofCompare, Lin.Cmp.eval, Option.pure_def,
      Option.bind_eq_bind, Option.bind_some, Option.some.injEq, sub_beq_zero, bne] <;>
    exact
      Bool.eq_iff_iff.mpr
        (by
          simp [beq_iff_eq, ← inj]
          try omega)

/-- The difference of two words whose top bits agree is negative exactly when the first is below
the second. -/
private theorem msb_sub_of_msb_eq (x y : BitVec 64) (h : x.msb = y.msb) :
    (x - y).msb = x.ult y := by
  have hx := x.isLt
  have hy := y.isLt
  simp only [BitVec.msb_eq_decide, BitVec.toNat_sub, BitVec.ult, decide_eq_decide] at h ⊢
  omega

/-- After a compare, `lt`, which reads N ≠ V, holds exactly when the first word is below the
second as signed integers. -/
private theorem lt_ofCompare (x y : BitVec 64) :
    Cond.lt.eval (Flags.ofCompare x y) = some (x.slt y) := by
  simp only [Cond.eval, Flags.ofCompare, BitVec.slt_eq_ult]
  by_cases h : x.msb = y.msb
  · simp [h, msb_sub_of_msb_eq x y h]
  · rw [BitVec.ult_eq_msb_of_msb_neq h]
    cases hx : x.msb <;> cases hy : y.msb <;> cases (x - y).msb <;> simp_all

/-- After a compare, `le` holds exactly when the first word is at most the second as signed
integers: `lt`, or a zero difference. -/
private theorem le_ofCompare (x y : BitVec 64) :
    Cond.le.eval (Flags.ofCompare x y) = some (x.sle y) := by
  have lt := lt_ofCompare x y
  simp only [Cond.eval, Flags.ofCompare, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
    Option.some.injEq, sub_beq_zero] at lt ⊢
  rw [BitVec.sle_eq_slt_or_eq, ← lt, Bool.or_comm]

/-- A comparison operation's condition, set as 0 or 1, is the Lin operation's word. -/
private theorem condOfBinOp_eval {op : BinOp} {cond : Cond} (selected : condOfBinOp op = some cond)
    (x y : BitVec 64) :
    ∃ holds,
      cond.eval (Flags.ofCompare x y) = some holds ∧
        (if holds then 1 else 0 : BitVec 64) = op.eval x y := by
  cases op <;> cases selected <;>
    first
    | exact ⟨_, lt_ofCompare x y, rfl⟩
    | exact ⟨_, le_ofCompare x y, rfl⟩
    | exact ⟨_, condOfCmp_eval .eq x y, by simp [Lin.Cmp.eval, BinOp.eval]⟩
    | exact ⟨_, condOfCmp_eval .ne x y, by simp [Lin.Cmp.eval, BinOp.eval]⟩
    | exact ⟨_, condOfCmp_eval .ult x y, by simp [Lin.Cmp.eval, BinOp.eval]⟩
    | exact ⟨_, condOfCmp_eval .ule x y, by simp [Lin.Cmp.eval, BinOp.eval]⟩

/-- The remainder is the dividend less the quotient times the divisor. -/
private theorem sub_udiv_mul (x y : BitVec 64) : x - x / y * y = x % y := by
  have mul : (x / y * y).toNat = x.toNat / y.toNat * y.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_udiv]
    have hx := x.isLt
    have hle := Nat.div_mul_le_self x.toNat y.toNat
    exact Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, mul, Nat.div_mul_le_self]), mul,
    BitVec.toNat_umod, Nat.mod_def, Nat.mul_comm]

/-- The signed remainder is the dividend less the signed quotient times the divisor. -/
private theorem sub_sdiv_mul (x y : BitVec 64) : x - x.sdiv y * y = x.srem y := by
  have u (a b : BitVec 64) : a - a.udiv b * b = a % b := sub_udiv_mul a b
  rw [BitVec.sdiv_eq, BitVec.srem_eq]
  cases x.msb <;> cases y.msb <;> simp only
  · exact u x y
  · rw [BitVec.neg_mul, ← BitVec.mul_neg, u]
  · rw [BitVec.neg_mul, BitVec.sub_neg, ← u (-x) y, BitVec.neg_sub, BitVec.neg_neg]
  · rw [BitVec.sub_eq_add_neg, ← BitVec.mul_neg, ← u (-x) (-y), BitVec.neg_sub, BitVec.neg_neg]

/-! ## Operands -/

/-- Parameters for a single plain instruction that updates only the condition flags. This is data. -/
private structure FlagsUpdate where
  /-- the flag-setting instruction -/
  instr : Instr
  /-- the condition flags after executing `instr` -/
  flags : Flags

/-- Evidence that `u.instr` is plain and updates only `state.flags` to `u.flags`. This is
proof-only evidence. -/
private structure SetFlagsStep (u : FlagsUpdate) (state : MachState) : Prop where
  /-- the instruction is plain -/
  plain : target.ctl u.instr = .plain
  /-- executing `u.instr` sets `flags` to `u.flags` -/
  ran : execBasic state state.pc u.instr = some { state with flags := u.flags }

/-- A flag-setting instruction runs straight and writes no register. -/
private theorem Runs.flags {u : FlagsUpdate} {state : MachState} (step : SetFlagsStep u state) :
    Runs [u.instr] [] [] state { state with flags := u.flags } :=
  ⟨SelTarget.Straight.cons (t := target) u.instr [] state { state with flags := u.flags }
      { state with flags := u.flags } step.plain step.ran rfl (.nil _),
    ⟨⟨fun _ _ => rfl, fun _ h => h, rfl, rfl⟩, fun _ _ => rfl, rfl, fun _ _ => rfl⟩⟩

/-- A straight run followed by a flag-setting instruction updates the flags without writing
registers. -/
private theorem Runs.then_flags {pre : List Instr} {regs : List Reg} {state mid : MachState}
    {u : FlagsUpdate} (run : Runs pre regs [] state mid) (step : SetFlagsStep u mid) :
    Runs (pre ++ [u.instr]) regs [] state { mid with flags := u.flags } := by
  simpa using run.append (Runs.flags step)

/-- A source brought into a register sits there after its code, which writes only `mv.dst`. -/
public theorem Runs.toReg {b : BodyCtx} (body : InBody target b.base b.size b.state) {mv : RegMove}
    (notSp : mv.dst ≠ .sp) (held : target.srcValue b.state mv.src = some mv.value) :
    ∃ next,
      Runs (toReg mv.dst mv.src).code [mv.dst] [] b.state next ∧
        next.regs (toReg mv.dst mv.src).reg = some mv.value := by
  cases mv with
  | mk scratch src value =>
    rcases src with (r | off) | imm
    · exact ⟨b.state, .nil (t := target) b.state, held⟩
    · exact
        ⟨_, Runs.moveToReg (b := b) body (mv := ⟨scratch, .loc (.slot off), value⟩) notSp held, by
          simp [A64.toReg]⟩
    · exact
        ⟨_, Runs.moveToReg (b := b) body (mv := ⟨scratch, .imm imm, value⟩) notSp held, by
          simp [A64.toReg]⟩

/-- A source naming no register that code writes keeps its word when the code keeps `sp` and
memory. -/
public theorem srcValue_kept {state next : MachState} {regs : List Reg}
    (writes : target.Writes regs [] state next) (sp : next.regs .sp = state.regs .sp) {src : Src}
    (apart : ∀ r, src = .loc (.reg r) → r ∉ regs) :
    target.srcValue next src = target.srcValue state src := by
  rcases src with (r | o) | imm
  · exact writes.regs r (apart r rfl)
  · simp only [SelTarget.srcValue]
    rw [spotValue_slot, spotValue_slot, sp, show next.mem = state.mem from writes.mem_eq]
  · rfl

/-- The register of a Lin operand's source is allocatable. -/
private theorem operand_reg {ctx : SelCtx} {op : Lin.Operand (Loc Reg)}
    (ok : target.OperandOk ctx.frame op) :
    ∀ r, ctx.src op = .loc (.reg r) → r ∈ regConv.allocatable := fun r e => by
  rcases op with (r' | n) | imm <;> simp [SelCtx.src, SelCtx.spot] at e
  subst e
  exact ok

/-- No register of a source of a Lin operand is a scratch register or `x30`. -/
public theorem operand_apart {ctx : SelCtx} {op : Lin.Operand (Loc Reg)}
    (ok : target.OperandOk ctx.frame op) {regs : List Reg}
    (scratch : ∀ r ∈ regs, r = .x16 ∨ r = .x17 ∨ r = .x30) :
    ∀ r, ctx.src op = .loc (.reg r) → r ∉ regs := fun r e mem => by
  rcases scratch r mem with rfl | rfl | rfl <;>
    exact absurd (operand_reg ok _ e) (by simp [regConv])

/-- Bringing an operand into `scratch` never yields a non-allocatable register other than
`scratch`. -/
public theorem toReg_ne_of {ctx : SelCtx} {op : Lin.Operand (Loc Reg)}
    (ok : target.OperandOk ctx.frame op) {scratch r : Reg} (notAlloc : r ∉ regConv.allocatable)
    (ne : scratch ≠ r) : (A64.toReg scratch (ctx.src op)).reg ≠ r := by
  rcases h : ctx.src op with (r' | o) | imm
  · simp only [A64.toReg]
    rintro rfl
    exact notAlloc (operand_reg ok r' h)
  all_goals simp [A64.toReg, ne]

/-- The register that holds a Lin operand after `toReg` is not `sp` or `x17`. -/
public theorem toReg_ne {ctx : SelCtx} {op : Lin.Operand (Loc Reg)}
    (ok : target.OperandOk ctx.frame op) :
    (toReg scratch0 (ctx.src op)).reg ≠ .sp ∧ (toReg scratch0 (ctx.src op)).reg ≠ .x17 :=
  ⟨toReg_ne_of ok (by decide) (by decide), toReg_ne_of ok (by decide) (by decide)⟩

/-- Facts about the spot and result register of a valid Lin destination location. This is
proof-only evidence. -/
private structure DstProps (ctx : SelCtx) (dst : Loc Reg) : Prop where
  /-- the destination spot is valid for `moveTo` -/
  dstOk : target.DstOk ctx.frame.stackBytes (ctx.spot dst)
  /-- the result register is not `sp` -/
  resultNotSp : resultReg (ctx.spot dst) ≠ .sp
  /-- the result register is not `x17` -/
  resultNotX17 : resultReg (ctx.spot dst) ≠ .x17
  /-- no register in `spotRegs` of the destination is `sp` -/
  spotNotSp : ∀ r ∈ target.spotRegs (ctx.spot dst), r ≠ .sp

/-- A Lin destination's spot may be written by a move, and its result register is neither `sp` nor
`x17`. -/
private theorem locOk_dst {ctx : SelCtx} {dst : Loc Reg} (ok : target.LocOk ctx.frame dst) :
    DstProps ctx dst := by
  rcases dst with r | n
  · have notSp : r ≠ .sp := by
      rintro rfl
      simp [SelTarget.LocOk, kit, moves, regConv] at ok
    have notX17 : r ≠ .x17 := by
      rintro rfl
      simp [SelTarget.LocOk, kit, moves, regConv] at ok
    exact
      { dstOk := .inl ok
        resultNotSp := notSp
        resultNotX17 := notX17
        spotNotSp := by simpa [SelCtx.spot, SelTarget.spotRegs] using notSp }
  · have hdata := SelTarget.dataOffset_le ctx.frame
    have hspill := ctx.frame.spill_below_data n ok
    have hstack : ctx.frame.bodyBytes + 16 ≤ ctx.frame.stackBytes := by
      simp [Backend.Frame.stackBytes, Backend.Frame.rbpOffset]
    exact
      { dstOk := show ctx.frame.spillOffset n + 8 ≤ ctx.frame.stackBytes by omega
        resultNotSp := by simp [SelCtx.spot, resultReg, scratch0]
        resultNotX17 := by simp [SelCtx.spot, resultReg, scratch0]
        spotNotSp := by simp [SelCtx.spot, SelTarget.spotRegs] }

/-! ## The result -/

/-- Specification of a prefix run followed by a final result-producing instruction writing to
`resultReg site.dst`. This is data. -/
public structure ResultPlan where
  /-- the Lin destination location -/
  dst : Loc Reg
  /-- straight-line setup instructions before the computing instruction -/
  pre : List Instr
  /-- registers modified by `pre` -/
  regs : List Reg
  /-- machine state after `pre` -/
  middle : MachState
  /-- the instruction computing the result into `resultReg site.dst` -/
  instr : Instr
  /-- the 64-bit word produced by `instr` -/
  value : BitVec 64

/-- Preconditions for `Runs.result` concluding a `StraightBin` run at `site`. This is proof-only
evidence. -/
public structure ResultReady (site : target.PatSite) (plan : ResultPlan) : Prop where
  /-- the starting state lies in the body of the frame -/
  body : InBody target site.base site.ctx.frame.stackBytes site.state
  /-- `site.dst` is the spot of `plan.dst` -/
  dstEq : site.dst = site.ctx.spot plan.dst
  /-- `plan.dst` is an allocatable register or in-bounds spill slot -/
  locOk : target.LocOk site.ctx.frame plan.dst
  /-- `plan.pre` runs straight from `site.state` to `plan.middle` writing `plan.regs` -/
  preRun : Runs plan.pre plan.regs [] site.state plan.middle
  /-- `plan.pre` writes only destination registers, `x16`, `x17`, or `x30` -/
  preRegs : ∀ r ∈ plan.regs, r ∈ target.spotRegs site.dst ∨ r = .x16 ∨ r = .x17 ∨ r = .x30
  /-- `plan.instr` is plain -/
  plain : target.ctl plan.instr = .plain
  /-- `plan.instr` computes `plan.value` into `resultReg site.dst` -/
  lastRan :
    execBasic plan.middle plan.middle.pc plan.instr =
      some (plan.middle.setReg (resultReg site.dst) plan.value)

/-- The result register of a valid Lin destination satisfies `moveTo_runs`'s scratch-source
condition. -/
private theorem resultReg_src_ok {ctx : SelCtx} {dst : Loc Reg} {spot : Spot}
    (dstEq : spot = ctx.spot dst) (locOk : target.LocOk ctx.frame dst) :
    ∀ r,
      (Lin.Operand.loc (.reg (resultReg spot)) : Src) = .loc (.reg r) →
        r ∈ target.kit.conv.scratch → r = target.kit.temp ∨ r = target.kit.moveScratch := by
  intro r hr hs
  cases hr
  cases hloc : dst with
  | reg
    d =>
    have hd : spot = .reg d := by
      rw [dstEq, hloc]
      rfl
    rw [hd] at hs
    have halloc : d ∈ regConv.allocatable := by
      rw [hloc] at locOk
      exact locOk
    exact absurd hs ((by decide : ∀ reg ∈ regConv.allocatable, reg ∉ regConv.scratch) d halloc)
  | stack
    n =>
    have hd : spot = .slot (ctx.frame.spillOffset n) := by
      rw [dstEq, hloc]
      rfl
    rw [hd]
    exact .inl rfl

/-- Code that ends by computing a word into the destination's register and then storing it leaves
the word in the destination and satisfies `StraightBin`. -/
public theorem Runs.result {site : target.PatSite} {plan : ResultPlan}
    (ready : ResultReady site plan) :
    ∃ next, StraightBin site (plan.pre ++ plan.instr :: finish site.dst) plan.value next := by
  have props := locOk_dst ready.locOk
  have dstOk : target.DstOk site.ctx.frame.stackBytes site.dst := by
    rw [ready.dstEq]
    exact props.dstOk
  have resultNotSp : resultReg site.dst ≠ .sp := by
    rw [ready.dstEq]
    exact props.resultNotSp
  have spotNotSp : ∀ r ∈ target.spotRegs site.dst, r ≠ .sp := by
    rw [ready.dstEq]
    exact props.spotNotSp
  have ran :=
    Runs.setReg (u := ⟨plan.instr, resultReg site.dst, plan.value⟩) (state := plan.middle)
      ⟨ready.plain, ready.lastRan, resultNotSp⟩
  have spAfterPre : plan.middle.regs .sp = site.state.regs .sp :=
    ready.preRun.2.regs .sp fun m => spotNotSp .sp (by simpa using ready.preRegs .sp m) rfl
  have bodyAfterLast := (ready.body.of_writes ready.preRun.2 spAfterPre).of_writes ran.2 ran.1.sp
  obtain ⟨next, regs', mout⟩ :=
    moveTo_out
      ⟨⟨site.base, site.ctx.frame.stackBytes, _⟩, site.dst, .loc (.reg (resultReg site.dst)),
        plan.value, bodyAfterLast, dstOk, by simp [SelTarget.srcValue, SelTarget.spotValue]⟩
  have all := (ready.preRun.append ran).append ⟨mout.run, mout.writes⟩
  have okRegs :
    ∀ r ∈ plan.regs ++ [resultReg site.dst] ++ regs',
      r ∈ target.spotRegs site.dst ∨ r = .x16 ∨ r = .x17 ∨ r = .x30 :=
    fun r m => by
    simp only [List.mem_append, List.mem_singleton] at m
    rcases m with (m | rfl) | m
    · exact ready.preRegs r m
    · rcases site.dst with r' | _ <;> simp [resultReg, scratch0, SelTarget.spotRegs]
    · rcases mout.regsOk r m with h | ⟨rfl, -⟩ | ⟨h, -⟩
      · exact .inl h
      · simp [kit, moves, scratch1]
      · rcases (by simpa [kit, moves, regConv] using h : r = .x16 ∨ r = .x17) with rfl | rfl <;>
          simp
  refine
    ⟨next,
      { spStart := ready.body.sp
        run := by simpa [finish] using all.1
        valueHeld := mout.stored
        patDone :=
          ⟨_, _, all.2, fun m => spotNotSp _ (by simpa using okRegs _ m) rfl, fun r m => by
            rcases okRegs r m with h | rfl | rfl | rfl <;>
              first
              | exact .inl h
              | simp [SelTarget.RegOk, kit, moves, regConv],
            fun _ m => .inl (by simpa using m)⟩ }⟩

/-! ## Comparisons, addresses, loads and stores -/

/-- Operands and expected entry values for a register-to-source comparison. This is data. -/
private structure CompareSpec where
  /-- the left operand register -/
  lhs : Reg
  /-- the right operand source -/
  rhs : Src
  /-- the word held in `lhs` -/
  x : BitVec 64
  /-- the word held by `rhs` -/
  y : BitVec 64

/-- Proof-only entry preconditions for `Runs.compare`. -/
private structure CompareReady (state : MachState) (spec : CompareSpec) : Prop where
  /-- the left operand register holds `spec.x` -/
  lhsHeld : state.regs spec.lhs = some spec.x
  /-- the left operand register is not the move scratch `x17` -/
  lhsNe : spec.lhs ≠ .x17
  /-- the right operand source evaluates to `spec.y` -/
  rhsHeld : target.srcValue state spec.rhs = some spec.y

/-- A compare of a register with a source sets the flags as their difference, writing only `x17`. -/
private theorem Runs.compare {b : BodyCtx} (body : InBody target b.base b.size b.state)
    {spec : CompareSpec} (ready : CompareReady b.state spec) :
    ∃ next,
      Runs (compare spec.lhs spec.rhs) [.x17] [] b.state next ∧
        next.flags = Flags.ofCompare spec.x spec.y := by
  cases hrhs : spec.rhs with
  | loc
    spot =>
    have rhsInBody : target.srcValue b.state (.loc spot) = some spec.y := by
      rw [← hrhs]
      exact ready.rhsHeld
    obtain ⟨next, run, rhsIn⟩ :=
      Runs.toReg (b := b) body (mv := ⟨scratch1, .loc spot, spec.y⟩) (show scratch1 ≠ .sp by decide)
        rhsInBody
    have lhsKept : next.regs spec.lhs = some spec.x :=
      (run.2.regs spec.lhs (by simpa [scratch1] using ready.lhsNe)).trans ready.lhsHeld
    have cmpRan :
      execBasic next next.pc (.cmp spec.lhs (A64.toReg scratch1 (.loc spot)).reg) =
        some { next with flags := Flags.ofCompare spec.x spec.y } := by
      simp [execBasic, lhsKept, rhsIn]
    have full :=
      (Runs.then_flags run (u :=
            ⟨.cmp spec.lhs (A64.toReg scratch1 (.loc spot)).reg, Flags.ofCompare spec.x spec.y⟩)
            ⟨rfl, cmpRan⟩).mono
        (regs' := [.x17]) (words' := []) (by simp [scratch1]) (by simp)
    exact ⟨_, full, rfl⟩
  | imm
    value =>
    have hval : BitVec.ofNat 64 value = spec.y := by
      have h := ready.rhsHeld
      rw [hrhs] at h
      exact Option.some.inj h
    rw [← hval]
    by_cases small : wordOf value < 4096
    · have step :=
        (Runs.flags (u :=
              ⟨.cmpImm spec.lhs (wordOf value), Flags.ofCompare spec.x (BitVec.ofNat 64 value)⟩)
              (state := b.state) ⟨rfl, by simp [execBasic, ready.lhsHeld, ofNat_wordOf]⟩).mono
          (regs' := [.x17]) (words' := []) (by simp) (by simp)
      exact ⟨_, by simpa [A64.compare, small] using step, rfl⟩
    · have step :=
        (Runs.then_flags (Runs.movImm (dst := scratch1) (by decide) b.state value) (u :=
              ⟨.cmp spec.lhs scratch1, Flags.ofCompare spec.x (BitVec.ofNat 64 value)⟩)
              ⟨rfl, by simp [execBasic, ready.lhsHeld, ready.lhsNe, scratch1]⟩).mono
          (regs' := [.x17]) (words' := []) (by simp [scratch1]) (by simp)
      exact ⟨_, by simpa [A64.compare, small] using step, rfl⟩

/-- Width and byte offset of a memory access. This is data. -/
public structure MemAccess where
  /-- the access width -/
  width : Width
  /-- the signed-nonnegative byte offset added to the base address -/
  offset : Nat

/-- Outcome of preparing a base register for a memory access, capturing the straight-line run,
the resulting base value, the effective-address equality, and register exclusions. This is
proof-only evidence. -/
public structure AddrOut (state : MachState) (code : List Instr) (at_ : Addressed)
    (targetAddr : BitVec 64) (next : MachState) (baseVal : BitVec 64) : Prop where
  /-- the address-setup code runs straight writing at most `x16` and `x17` -/
  ran : Runs code [.x16, .x17] [] state next
  /-- the chosen base register holds `baseVal` in `next` -/
  baseHeld : next.regs at_.base = some baseVal
  /-- `baseVal + at_.offset` matches `targetAddr` -/
  addrEq : baseVal + BitVec.ofNat 64 at_.offset = targetAddr
  /-- the chosen base register is not `sp` -/
  baseNotSp : at_.base ≠ .sp
  /-- the chosen base register is not `x17` -/
  baseNotX17 : at_.base ≠ .x17

/-- Proof-only evidence that register `r` holds `a` and is neither `sp` nor `x17`. -/
public structure BaseRegReady (state : MachState) (r : Reg) (a : BitVec 64) : Prop where
  /-- `r` holds `a` in `state` -/
  held : state.regs r = some a
  /-- `r` is not the stack pointer -/
  notSp : r ≠ .sp
  /-- `r` is not the move scratch `x17` -/
  notX17 : r ≠ .x17

/-- An address in a register other than `sp` and `x17` brought into a base register. -/
public theorem addressAt_runs {state : MachState} {r : Reg} {a : BitVec 64}
    (ready : BaseRegReady state r a) (acc : MemAccess) :
    let at_ := addressFor acc.width r acc.offset
    ∃ next b, AddrOut state at_.code at_ (a + BitVec.ofNat 64 acc.offset) next b := by
  simp only [addressFor]
  split
  · exact
      ⟨state, a,
        ⟨SelTarget.Runs.nil (t := target) state, ready.held, rfl, ready.notSp, ready.notX17⟩⟩
  split
  · have addRan :
      execBasic state state.pc (.addImm scratch0 r acc.offset) =
        some (state.setReg scratch0 (a + BitVec.ofNat 64 acc.offset)) := by
      simp [execBasic, ready.held]
      rfl
    have ran :=
      (Runs.setReg (u := ⟨.addImm scratch0 r acc.offset, scratch0, a + BitVec.ofNat 64 acc.offset⟩)
            (state := state) ⟨rfl, addRan, show scratch0 ≠ .sp by decide⟩).mono
        (regs' := [.x16, .x17]) (words' := []) (by simp [scratch0]) (by simp)
    exact
      ⟨_, a + BitVec.ofNat 64 acc.offset,
        ⟨ran, by simp [scratch0], by simp, show scratch0 ≠ .sp by decide,
          show scratch0 ≠ .x17 by decide⟩⟩
  · have addRan :
      execBasic (state.setReg scratch1 (BitVec.ofNat 64 acc.offset))
          (state.setReg scratch1 (BitVec.ofNat 64 acc.offset)).pc (.reg .add scratch0 r scratch1) =
        some
          ((state.setReg scratch1 (BitVec.ofNat 64 acc.offset)).setReg scratch0
            (a + BitVec.ofNat 64 acc.offset)) := by
      simp [execBasic, ready.notX17, scratch1, ready.held, RegOp.eval]
      rfl
    have ran :=
      (Runs.then_setReg (Runs.movImm (dst := scratch1) (by decide) state acc.offset) (u :=
            ⟨.reg .add scratch0 r scratch1, scratch0, a + BitVec.ofNat 64 acc.offset⟩)
            ⟨rfl, addRan, show scratch0 ≠ .sp by decide⟩).mono
        (regs' := [.x16, .x17]) (words' := []) (by simp [scratch0, scratch1]) (by simp)
    exact
      ⟨_, a + BitVec.ofNat 64 acc.offset,
        ⟨ran, by simp [scratch0], by simp, show scratch0 ≠ .sp by decide,
          show scratch0 ≠ .x17 by decide⟩⟩

/-- Parameters for preparing a Lin address operand for a memory access. This is data. -/
private structure AddrOperand where
  /-- the selection context -/
  ctx : SelCtx
  /-- the Lin address operand -/
  addr : Lin.Operand (Loc Reg)
  /-- the word held by `addr` -/
  val : BitVec 64
  /-- the width and offset of the memory access -/
  access : MemAccess

/-- An address operand brought into a base register other than `sp` and `x17`. -/
private theorem Runs.address {b : BodyCtx} (body : InBody target b.base b.size b.state)
    {op : AddrOperand} (ok : target.OperandOk op.ctx.frame op.addr)
    (held : target.srcValue b.state (op.ctx.src op.addr) = some op.val) :
    let at_ :=
      addressFor op.access.width (A64.toReg scratch0 (op.ctx.src op.addr)).reg op.access.offset
    ∃ next baseVal,
      AddrOut b.state ((A64.toReg scratch0 (op.ctx.src op.addr)).code ++ at_.code) at_
        (op.val + BitVec.ofNat 64 op.access.offset) next baseVal := by
  obtain ⟨_, run1, addrIn⟩ :=
    Runs.toReg (b := b) body (mv := ⟨scratch0, op.ctx.src op.addr, op.val⟩)
      (show scratch0 ≠ .sp by decide) held
  obtain ⟨_, baseVal, out⟩ := addressAt_runs ⟨addrIn, (toReg_ne ok).1, (toReg_ne ok).2⟩ op.access
  exact
    ⟨_, baseVal,
      { ran :=
          (run1.append out.ran).mono (regs' := [.x16, .x17]) (words' := []) (by simp [scratch0])
            (by simp)
        baseHeld := out.baseHeld
        addrEq := out.addrEq
        baseNotSp := out.baseNotSp
        baseNotX17 := out.baseNotX17 }⟩

/-- Outcome of a store pattern that updates memory to `mem` and changes only scratch registers.
This is proof-only evidence. -/
public structure StoreOut (code : List Instr) (state : MachState) (mem : Memory)
    (next : MachState) : Prop where
  /-- the store sequence runs straight from `state` to `next` -/
  ran : target.Straight code state next
  /-- memory in `next` equals `mem` -/
  memEq : target.mem next = mem
  /-- no byte in `next` is undefined -/
  defined : ∀ a, target.undef next a = false
  /-- only scratch registers were modified -/
  regWrites : ∃ regs, target.RegWrites regs state next ∧ ∀ r ∈ regs, r ∈ target.kit.conv.scratch

/-- Parameters for finishing a store pattern after a prefix run. This is data. -/
public structure FinishStoreSpec where
  /-- setup instructions run before the store -/
  pre : List Instr
  /-- the final store instruction -/
  instr : Instr
  /-- registers written by `pre` -/
  regs : List Reg
  /-- machine state after `pre` -/
  mid : MachState
  /-- destination byte address -/
  addr : Nat
  /-- store width -/
  width : Width
  /-- value being stored -/
  value : BitVec 64
  /-- resulting memory after the store -/
  mem : Memory

/-- Preconditions for `Runs.finishStore`. This is proof-only evidence. -/
public structure FinishStoreReady (state : MachState) (s : FinishStoreSpec) : Prop where
  /-- `s.pre` runs straight from `state` to `s.mid` -/
  run : Runs s.pre s.regs [] state s.mid
  /-- `s.pre` writes only scratch registers -/
  scratch : ∀ r ∈ s.regs, r ∈ target.kit.conv.scratch
  /-- `s.instr` is plain -/
  plain : target.ctl s.instr = .plain
  /-- storing `s.value` into `state.mem` produces `s.mem` -/
  stored : storeWord state.mem s.width.bytes s.addr s.value = some s.mem
  /-- executing `s.instr` on `s.mid` updates only memory to `s.mem` -/
  ran : execBasic s.mid s.mid.pc s.instr = some { s.mid with mem := s.mem }

/-- Running `s.pre` followed by a single store instruction satisfies `StoreOut`. -/
public theorem Runs.finishStore {state : MachState} {s : FinishStoreSpec}
    (ready : FinishStoreReady state s) :
    ∃ next, StoreOut (s.pre ++ [s.instr]) state s.mem next := by
  have memEq : s.mid.mem = state.mem := ready.run.2.mem_eq
  have storedMid : storeWord s.mid.mem s.width.bytes s.addr s.value = some s.mem := by
    rw [memEq]
    exact ready.stored
  have widthLe : s.width.bytes ≤ 8 := by cases s.width <;> decide
  have all :=
    ready.run.append
      (Runs.store (spec := ⟨s.instr, s.addr, s.width.bytes, s.value, s.mem⟩) (state := s.mid)
        ⟨ready.plain, widthLe, storedMid, ready.ran⟩)
  exact
    ⟨_, {
        ran := all.1
        memEq := rfl
        defined := fun _ => rfl
        regWrites := ⟨_, all.2.toRegWrites, by simpa using ready.scratch⟩ }⟩

/-! ## Binary operations -/

/-- Outcome of bringing the left binary operand into a register while preserving the frame body
and right operand value. This is proof-only evidence. -/
private structure LhsInOut (site : target.PatSite) (inputs : target.BinInputs) (next : MachState) :
    Prop where
  /-- the operand-loading code runs straight writing at most `scratch0` -/
  run : Runs (A64.toReg scratch0 (site.ctx.src inputs.lhs)).code [scratch0] [] site.state next
  /-- the loaded register holds `inputs.lhsVal` -/
  lhsHeld : next.regs (A64.toReg scratch0 (site.ctx.src inputs.lhs)).reg = some inputs.lhsVal
  /-- `next` remains in the frame body -/
  body : InBody target site.base site.ctx.frame.stackBytes next
  /-- the right operand still holds `inputs.rhsVal` -/
  rhsHeld : target.srcValue next (site.ctx.src inputs.rhs) = some inputs.rhsVal

/-- The left operand brought into a register, after which the right operand keeps its word. -/
private theorem Runs.lhsIn {site : target.PatSite} {inputs : target.BinInputs}
    (body : InBody target site.base site.ctx.frame.stackBytes site.state)
    (ops : BinOperands site inputs) : ∃ next, LhsInOut site inputs next := by
  obtain ⟨next, run, lhsIn⟩ :=
    Runs.toReg (b := ⟨site.base, site.ctx.frame.stackBytes, site.state⟩) body (mv :=
      ⟨scratch0, site.ctx.src inputs.lhs, inputs.lhsVal⟩) (show scratch0 ≠ .sp by decide)
      ops.lhsHeld
  exact
    ⟨next,
      { run
        lhsHeld := lhsIn
        body := body.of_writes run.2 run.1.sp
        rhsHeld :=
          (srcValue_kept run.2 run.1.sp (operand_apart ops.rhsOk (by simp [scratch0]))).trans
            ops.rhsHeld }⟩

/-- Extracting a small 12-bit immediate from `src` matches its evaluated word. -/
private theorem smallImm_val {state : MachState} {src : Src} {imm : Nat} {y : BitVec 64}
    (h :
      (match src with
        | .imm v => if wordOf v < 4096 then some (wordOf v) else none
        | _ => none) =
        some imm)
    (held : target.srcValue state src = some y) : y = BitVec.ofNat 64 imm := by
  rcases src with _ | v
  · cases h
  by_cases lt : wordOf v < 4096
  · simp [lt] at h
    subst h
    simpa [SelTarget.srcValue, ofNat_wordOf] using held.symm
  · simp [lt] at h

/-- Preconditions for binary-operation pattern soundness at `site`. This is proof-only evidence. -/
public structure BinReady (site : target.PatSite) (inputs : target.BinInputs) : Prop where
  /-- the starting state lies in the body of the frame -/
  body : InBody target site.base site.ctx.frame.stackBytes site.state
  /-- there is a valid Lin destination location matching `site.dst` -/
  dstLoc : ∃ dst, site.dst = site.ctx.spot dst ∧ target.LocOk site.ctx.frame dst
  /-- both source operands are well-formed and hold their entry words -/
  operands : BinOperands site inputs

/-- Register-operation binary patterns compute `op.eval` into `site.dst`. -/
private theorem bin_regOp_runs {site : target.PatSite} {inputs : target.BinInputs} {op : BinOp}
    {regOp : RegOp} (ready : BinReady site inputs) (selected : regOpOf op = some regOp) :
    ∃ next,
      StraightBin site
        (selectRegOp regOp site.dst (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs))
        (op.eval inputs.lhsVal inputs.rhsVal) next := by
  obtain ⟨dst, dstEq, locOk⟩ := ready.dstLoc
  obtain ⟨s1, lhsOut⟩ := Runs.lhsIn ready.body ready.operands
  unfold selectRegOp
  dsimp only
  split
  case
    h_3 =>
    obtain ⟨s2, run2, rhsIn⟩ :=
      Runs.toReg (b := ⟨site.base, site.ctx.frame.stackBytes, s1⟩) lhsOut.body (mv :=
        ⟨scratch1, site.ctx.src inputs.rhs, inputs.rhsVal⟩) (show scratch1 ≠ .sp by decide)
        lhsOut.rhsHeld
    dsimp only at run2 rhsIn
    have lhsKept : s2.regs (toReg scratch0 (site.ctx.src inputs.lhs)).reg = some inputs.lhsVal :=
      (run2.2.regs _ (by simpa [scratch1] using (toReg_ne ready.operands.lhsOk).2)).trans
        lhsOut.lhsHeld
    simpa [List.append_assoc] using
      Runs.result (site := site) (plan :=
        ⟨dst,
          (toReg scratch0 (site.ctx.src inputs.lhs)).code ++
            (toReg scratch1 (site.ctx.src inputs.rhs)).code,
          [scratch0] ++ [scratch1], s2, _, op.eval inputs.lhsVal inputs.rhsVal⟩)
        ⟨ready.body, dstEq, locOk, lhsOut.run.append run2, by simp [scratch0, scratch1], rfl, by
          simp [execBasic, lhsKept, rhsIn, regOpOf_eval selected]
          rfl⟩
  all_goals
    rename_i imm himm
    have hval := smallImm_val himm ready.operands.rhsHeld
    simpa [List.append_assoc] using
      Runs.result (site := site) (plan :=
        ⟨dst, (toReg scratch0 (site.ctx.src inputs.lhs)).code, [scratch0], s1, _,
          op.eval inputs.lhsVal inputs.rhsVal⟩)
        ⟨ready.body, dstEq, locOk, lhsOut.run, by simp [scratch0], rfl, by
          simp [execBasic, lhsOut.lhsHeld, ← regOpOf_eval selected, RegOp.eval, hval]
          rfl⟩

/-- Comparison binary patterns compute `op.eval` into `site.dst` via `compare` and `cset`. -/
private theorem bin_cset_runs {site : target.PatSite} {inputs : target.BinInputs} {op : BinOp}
    {cond : Cond} (ready : BinReady site inputs) (selected : condOfBinOp op = some cond) :
    ∃ next,
      StraightBin site
        (selectCset cond site.dst (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs))
        (op.eval inputs.lhsVal inputs.rhsVal) next := by
  obtain ⟨dst, dstEq, locOk⟩ := ready.dstLoc
  obtain ⟨s1, lhsOut⟩ := Runs.lhsIn ready.body ready.operands
  obtain ⟨s2, run2, flags⟩ :=
    Runs.compare (b := ⟨site.base, site.ctx.frame.stackBytes, s1⟩) lhsOut.body (spec :=
      ⟨(toReg scratch0 (site.ctx.src inputs.lhs)).reg, site.ctx.src inputs.rhs, inputs.lhsVal,
        inputs.rhsVal⟩)
      ⟨lhsOut.lhsHeld, (toReg_ne ready.operands.lhsOk).2, lhsOut.rhsHeld⟩
  dsimp only at run2 flags
  obtain ⟨holds, eval, value⟩ := condOfBinOp_eval selected inputs.lhsVal inputs.rhsVal
  have evalS2 : cond.eval s2.flags = some holds := by
    rw [flags]
    exact eval
  have lastRan :
    execBasic s2 s2.pc (.cset (resultReg site.dst) cond) =
      some (s2.setReg (resultReg site.dst) (op.eval inputs.lhsVal inputs.rhsVal)) := by
    simp [execBasic, evalS2, ← value]
    rfl
  simpa [selectCset, List.append_assoc] using
    Runs.result (site := site) (plan :=
      ⟨dst,
        (toReg scratch0 (site.ctx.src inputs.lhs)).code ++
          compare (toReg scratch0 (site.ctx.src inputs.lhs)).reg (site.ctx.src inputs.rhs),
        [scratch0] ++ [.x17], s2, .cset (resultReg site.dst) cond,
        op.eval inputs.lhsVal inputs.rhsVal⟩)
      ⟨ready.body, dstEq, locOk, lhsOut.run.append run2, by simp [scratch0], rfl, lastRan⟩

/-- Bitwise formula proving the 32-bit left-rotation sequence equals `BinOp.eval .rol32`. -/
private theorem rol32_value (x y : BitVec 64) :
    let m32 : BitVec 64 := BitVec.ofNat 64 (2 ^ 32 - 1)
    let x32 : BitVec 64 := x &&& m32
    let k : BitVec 64 := y &&& BitVec.ofNat 64 31
    let nk : BitVec 64 := BitVec.ofNat 64 32 - k
    (((x32 <<< (k.toNat % 64)) ||| (x32 >>> (nk.toNat % 64))) &&& m32) = BinOp.eval .rol32 x y := by
  intro m32 x32 k nk
  have hk : k.toNat = y.toNat % 32 := by
    simp only [k, BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by decide), show (31 : Nat) = 2 ^ 5 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hkl : k.toNat < 32 := by
    rw [hk]
    exact Nat.mod_lt _ (by decide)
  have hnk : nk.toNat = 32 - y.toNat % 32 := by
    simp only [nk, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hk64 : k.toNat % 64 = y.toNat % 32 := by omega
  have hnk64 : nk.toNat % 64 = 32 - y.toNat % 32 := by omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, hk64, hnk64, x32, m32, BinOp.eval,
    Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, hi,
    Nat.testBit_two_pow_sub_one]
  dsimp only [BitVec.getLsbD]
  by_cases hi32 : i < 32
  · by_cases hik : y.toNat % 32 ≤ i
    · simp [hi32, hik, show ¬(i < y.toNat % 32) by omega,
        show ¬(32 - y.toNat % 32 + i < 32) by omega, show i - y.toNat % 32 < 32 by omega,
        show i - y.toNat % 32 < 64 by omega]
    · simp [hi32, hik, show i < y.toNat % 32 by omega, show i + (32 - y.toNat % 32) < 32 by omega,
        show i + (32 - y.toNat % 32) < 64 by omega, Nat.add_comm (32 - y.toNat % 32) i]
  · simp [hi32, show ¬(32 - y.toNat % 32 + i < 32) by omega]

/-- Appending a `movz x30, #imm, lsl #0` instruction extends a straight run. -/
private theorem Runs.then_movzX30 {pre : List Instr} {regs : List Reg} {state mid : MachState}
    (run : Runs pre regs [] state mid) (imm : Nat) :
    Runs (pre ++ [.movz .x30 imm 0]) (regs ++ [.x30]) [] state
      (mid.setReg .x30 (BitVec.ofNat 64 imm)) :=
  Runs.then_setReg run (u := ⟨.movz .x30 imm 0, .x30, BitVec.ofNat 64 imm⟩)
    ⟨rfl, by
      simp [execBasic]
      rfl, show Reg.x30 ≠ .sp by decide⟩

/-- Appending the two-instruction load of `0xffff_ffff` into `x30` extends a straight run. -/
private theorem Runs.loadM32 {pre : List Instr} {regs : List Reg} {state mid : MachState}
    (run : Runs pre regs [] state mid) :
    Runs (pre ++ [.movz .x30 0xffff 0] ++ [.movk .x30 0xffff 1]) (regs ++ [.x30] ++ [.x30]) [] state
      ((mid.setReg .x30 (BitVec.ofNat 64 0xffff)).setReg .x30 (BitVec.ofNat 64 (2 ^ 32 - 1))) := by
  have hmask :
    (BitVec.ofNat 64 0xffff &&& ~~~wideMask 1) ||| BitVec.ofNat 64 (0xffff * 2 ^ 16) =
      BitVec.ofNat 64 (2 ^ 32 - 1) := by
    decide
  have step1 := Runs.then_movzX30 run 0xffff
  have step2Ran :
    execBasic (mid.setReg .x30 (BitVec.ofNat 64 0xffff))
        (mid.setReg .x30 (BitVec.ofNat 64 0xffff)).pc (.movk .x30 0xffff 1) =
      some
        ((mid.setReg .x30 (BitVec.ofNat 64 0xffff)).setReg .x30
          (BitVec.ofNat 64 (2 ^ 32 - 1))) := by
    simp [execBasic, hmask]
    rfl
  exact
    Runs.then_setReg step1 (u := ⟨.movk .x30 0xffff 1, .x30, BitVec.ofNat 64 (2 ^ 32 - 1)⟩)
      ⟨rfl, step2Ran, show Reg.x30 ≠ .sp by decide⟩

/-- Parameters for a 3-register arithmetic step appended to a straight run. This is data. -/
private structure RegOpStep where
  /-- the register operation -/
  op : RegOp
  /-- destination register -/
  dst : Reg
  /-- left source register -/
  lhs : Reg
  /-- right source register -/
  rhs : Reg
  /-- expected word in `lhs` -/
  x : BitVec 64
  /-- expected word in `rhs` -/
  y : BitVec 64

/-- Preconditions for appending `s` to a straight run at `mid`. This is proof-only evidence. -/
private structure RegOpReady (s : RegOpStep) (mid : MachState) : Prop where
  /-- the destination register is not `sp` -/
  notSp : s.dst ≠ .sp
  /-- `s.lhs` holds `s.x` in `mid` -/
  lhsHeld : mid.regs s.lhs = some s.x
  /-- `s.rhs` holds `s.y` in `mid` -/
  rhsHeld : mid.regs s.rhs = some s.y

/-- Appending a 3-register arithmetic instruction to a straight run when both sources hold known
words in `mid`. -/
private theorem Runs.then_regOp {pre : List Instr} {regs : List Reg} {state mid : MachState}
    {s : RegOpStep} (run : Runs pre regs [] state mid) (ready : RegOpReady s mid) :
    Runs (pre ++ [.reg s.op s.dst s.lhs s.rhs]) (regs ++ [s.dst]) [] state
      (mid.setReg s.dst (s.op.eval s.x s.y)) :=
  Runs.then_setReg run (u := ⟨.reg s.op s.dst s.lhs s.rhs, s.dst, s.op.eval s.x s.y⟩)
    ⟨rfl, by
      simp [execBasic, ready.lhsHeld, ready.rhsHeld]
      rfl, ready.notSp⟩

/-- The `rol32` binary pattern computes `BinOp.eval .rol32` into `site.dst`. -/
private theorem bin_rol32_runs {site : target.PatSite} {inputs : target.BinInputs}
    (ready : BinReady site inputs) :
    ∃ next,
      StraightBin site (selectRol32 site.dst (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs))
        (BinOp.eval .rol32 inputs.lhsVal inputs.rhsVal) next := by
  obtain ⟨dst, dstEq, locOk⟩ := ready.dstLoc
  let x := inputs.lhsVal
  let y := inputs.rhsVal
  let m32 : BitVec 64 := BitVec.ofNat 64 (2 ^ 32 - 1)
  let x32 : BitVec 64 := x &&& m32
  let k : BitVec 64 := y &&& BitVec.ofNat 64 31
  let nk : BitVec 64 := BitVec.ofNat 64 32 - k
  have lhsIn :=
    Runs.moveToReg (b := ⟨site.base, site.ctx.frame.stackBytes, site.state⟩) ready.body (mv :=
      ⟨scratch0, site.ctx.src inputs.lhs, x⟩) (show scratch0 ≠ .sp by decide) ready.operands.lhsHeld
  have rhsKept :=
    (srcValue_kept lhsIn.2 lhsIn.1.sp
          (operand_apart ready.operands.rhsOk (by simp [scratch0]))).trans
      ready.operands.rhsHeld
  have rhsIn :=
    Runs.moveToReg (b := ⟨site.base, site.ctx.frame.stackBytes, _⟩)
      (ready.body.of_writes lhsIn.2 lhsIn.1.sp) (mv := ⟨scratch1, site.ctx.src inputs.rhs, y⟩)
      (show scratch1 ≠ .sp by decide) rhsKept
  have r1 := Runs.loadM32 (lhsIn.append rhsIn)
  have r2 :=
    Runs.then_regOp r1 (s := ⟨.and, scratch0, scratch0, .x30, x, m32⟩)
      ⟨show scratch0 ≠ .sp by decide, by simp [scratch0, scratch1], by simp [m32]⟩
  have r3 := Runs.then_movzX30 r2 31
  have r4 :=
    Runs.then_regOp r3 (s := ⟨.and, scratch1, scratch1, .x30, y, BitVec.ofNat 64 31⟩)
      ⟨show scratch1 ≠ .sp by decide, by simp [scratch0, scratch1], by simp⟩
  have r5 := Runs.then_movzX30 r4 32
  have r6 :=
    Runs.then_regOp r5 (s := ⟨.sub, .x30, .x30, scratch1, BitVec.ofNat 64 32, k⟩)
      ⟨show Reg.x30 ≠ .sp by decide, by simp, by simp [scratch1, RegOp.eval, k]⟩
  have r7 :=
    Runs.then_regOp r6 (s := ⟨.lsrv, .x30, scratch0, .x30, x32, nk⟩)
      ⟨show Reg.x30 ≠ .sp by decide, by simp [scratch0, scratch1, RegOp.eval, x32], by
        simp [RegOp.eval, nk]⟩
  have r8 :=
    Runs.then_regOp r7 (s := ⟨.lslv, scratch0, scratch0, scratch1, x32, k⟩)
      ⟨show scratch0 ≠ .sp by decide, by simp [scratch0, scratch1, RegOp.eval, x32], by
        simp [scratch0, scratch1, RegOp.eval, k]⟩
  have r9 :=
    Runs.then_regOp r8 (s :=
      ⟨.orr, scratch0, scratch0, .x30, x32 <<< (k.toNat % 64), x32 >>> (nk.toNat % 64)⟩)
      ⟨show scratch0 ≠ .sp by decide, by simp [scratch0, RegOp.eval], by
        simp [scratch0, RegOp.eval]⟩
  have r10 := Runs.loadM32 r9
  have done :=
    Runs.result (site := site) (plan :=
      ⟨dst, _, _, _, .reg .and (resultReg site.dst) scratch0 .x30, BinOp.eval .rol32 x y⟩)
      ⟨ready.body, dstEq, locOk, r10, by simp [scratch0, scratch1], rfl, by
        simp [execBasic, scratch0, RegOp.eval, ← rol32_value x y, m32, x32, k, nk]
        rfl⟩
  simpa [selectRol32, List.append_assoc] using done

/-- Remainder formula proving the `msub`-and-mask sequence equals `op.eval` for `urem` and
`srem`. -/
private theorem rem_value {op : BinOp} (isRem : op = .urem ∨ op = .srem) (x y : BitVec 64) :
    (x - (divOfRem op).eval x y * y) * (if y = 0 then 0 else 1) = op.eval x y := by
  rcases isRem with rfl | rfl <;> by_cases zero : y = 0 <;>
    simp_all [divOfRem, RegOp.eval, BinOp.eval, sub_udiv_mul, sub_sdiv_mul]

/-- The remainder binary pattern computes `urem` or `srem` into `site.dst`. -/
private theorem bin_rem_runs {site : target.PatSite} {inputs : target.BinInputs} {op : BinOp}
    (ready : BinReady site inputs) (isRem : op = .urem ∨ op = .srem) :
    ∃ next,
      StraightBin site
        (selectRem (divOfRem op) site.dst (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs))
        (op.eval inputs.lhsVal inputs.rhsVal) next := by
  obtain ⟨dst, dstEq, locOk⟩ := ready.dstLoc
  let x := inputs.lhsVal
  let y := inputs.rhsVal
  have lhsIn :=
    Runs.moveToReg (b := ⟨site.base, site.ctx.frame.stackBytes, site.state⟩) ready.body (mv :=
      ⟨scratch0, site.ctx.src inputs.lhs, x⟩) (show scratch0 ≠ .sp by decide) ready.operands.lhsHeld
  have rhsKept :=
    (srcValue_kept lhsIn.2 lhsIn.1.sp
          (operand_apart ready.operands.rhsOk (by simp [scratch0]))).trans
      ready.operands.rhsHeld
  have rhsIn :=
    Runs.moveToReg (b := ⟨site.base, site.ctx.frame.stackBytes, _⟩)
      (ready.body.of_writes lhsIn.2 lhsIn.1.sp) (mv := ⟨scratch1, site.ctx.src inputs.rhs, y⟩)
      (show scratch1 ≠ .sp by decide) rhsKept
  have r1 :=
    Runs.then_regOp (lhsIn.append rhsIn) (s := ⟨divOfRem op, .x30, scratch0, scratch1, x, y⟩)
      ⟨show Reg.x30 ≠ .sp by decide, by simp [scratch0, scratch1], by simp [scratch1]⟩
  have r2 :=
    Runs.then_setReg r1 (u :=
      ⟨.msub scratch0 .x30 scratch1 scratch0, scratch0, x - (divOfRem op).eval x y * y⟩)
      ⟨rfl, by
        simp [execBasic, scratch0, scratch1]
        rfl, show scratch0 ≠ .sp by decide⟩
  have r3 :=
    Runs.then_flags r2 (u := ⟨.cmpImm scratch1 0, Flags.ofCompare y 0⟩)
      ⟨rfl, by simp [execBasic, scratch0, scratch1]⟩
  have r4 :=
    Runs.then_setReg r3 (u := ⟨.cset .x30 .ne, .x30, if y = 0 then 0 else 1⟩)
      ⟨rfl, by by_cases zero : y = 0 <;> simp [execBasic, Cond.eval, Flags.ofCompare, zero] <;> rfl,
        show Reg.x30 ≠ .sp by decide⟩
  have done :=
    Runs.result (site := site) (plan :=
      ⟨dst, _, _, _, .reg .mul (resultReg site.dst) scratch0 .x30, op.eval x y⟩)
      ⟨ready.body, dstEq, locOk, r4, by simp [scratch0, scratch1], rfl, by
        simp [execBasic, scratch0, ← rem_value isRem x y]
        rfl⟩
  simpa [selectRem, List.append_assoc] using done

/-- A binary operation puts its value in `site.dst` and satisfies `BinDoneSite`. -/
public theorem bin_runs (site : target.PatSite) (inputs : target.BinInputs) (op : BinOp)
    (ready : BinReady site inputs) :
    BinDoneSite site
      (target.kit.bin site.ctx site.pc site.dst op (site.ctx.src inputs.lhs)
        (site.ctx.src inputs.rhs))
      (op.eval inputs.lhsVal inputs.rhsVal) := by
  have straight :
    ∃ next,
      StraightBin site (selectBin site.dst op (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs))
        (op.eval inputs.lhsVal inputs.rhsVal) next := by
    unfold selectBin
    cases hreg : regOpOf op with
    | some regOp => exact bin_regOp_runs ready hreg
    | none =>
      cases hcond : condOfBinOp op with
      | some cond => exact bin_cset_runs ready hcond
      | none =>
        by_cases hrol : op = .rol32
        · subst hrol
          simpa using bin_rol32_runs ready
        · have isRem : op = .urem ∨ op = .srem := by
            cases op <;> simp [regOpOf, condOfBinOp] at hreg hcond <;>
              first
              | exact .inl rfl
              | exact .inr rfl
              | exact absurd rfl hrol
          simpa [hrol] using bin_rem_runs ready isRem
  obtain ⟨next, ev⟩ := straight
  exact ⟨next, BinOutcome.ofStraight (by simpa [kit] using ev)⟩

/-! ## Label-free pieces and remaining body patterns -/

/-- A label is not among the instructions of a source brought into a register. -/
@[simp]
public theorem label_not_mem_toReg (scratch : Reg) (src : Src) (l : Nat) :
    Instr.label l ∉ (toReg scratch src).code := by
  rcases src with (r | o) | imm <;> simp [A64.toReg] <;> exact fun h => moveTo_plain _ _ _ h l rfl

/-- `finish` defines no label. -/
@[simp]
public theorem label_not_mem_finish (dst : Spot) (l : Nat) : Instr.label l ∉ finish dst := fun h =>
  moveTo_plain _ _ _ h l rfl

/-- `addressFor` defines no label. -/
@[simp]
public theorem label_not_mem_addressFor (width : Width) (base : Reg) (offset l : Nat) :
    Instr.label l ∉ (addressFor width base offset).code := by
  simp only [addressFor]
  split <;> (try split) <;> simp

/-- `compare` defines no label. -/
@[simp]
public theorem label_not_mem_compare (lhs : Reg) (rhs : Src) (l : Nat) :
    Instr.label l ∉ compare lhs rhs := by
  simp only [compare]
  split <;> (try split) <;> simp

/-- Parameters of a selected binary operation for `bin_labels`. This is data. -/
public structure BinLabelSite where
  /-- selector context -/
  ctx : SelCtx
  /-- instruction index in the Lin function -/
  pc : Nat
  /-- destination spot -/
  dst : Spot
  /-- binary operator -/
  op : BinOp
  /-- left operand source -/
  lhs : Src
  /-- right operand source -/
  rhs : Src

/-- Every label instruction emitted by `target.kit.bin` at `s` uses `s.ctx.freshBase + s.pc`. -/
public theorem bin_labels (s : BinLabelSite) {instr : Instr}
    (mem : instr ∈ target.kit.bin s.ctx s.pc s.dst s.op s.lhs s.rhs) {l : Nat}
    (isLabel : target.ctl instr = .label l) : l = s.ctx.freshBase + s.pc := by
  rw [target_ctl_label] at isLabel
  subst isLabel
  have hmove : ∀ d src, Instr.label l ∉ moveTo d src := fun d src h => moveTo_plain d src _ h l rfl
  simp only [kit, selectBin] at mem
  split at mem <;> simp only [selectRegOp, selectCset, selectRem, selectRol32] at mem <;>
    (repeat' split at mem) <;>
    simp [hmove] at mem

/-- Preconditions for `frameAddr_runs` at `site`. This is proof-only evidence. -/
public structure FrameAddrReady (site : target.PatSite) (total : Nat) (code : List Instr) :
    Prop where
  /-- `kit.frameAddr` produced `code` -/
  selected : target.kit.frameAddr site.ctx site.dst total = .ok code
  /-- the starting state lies in the body of the frame -/
  body : InBody target site.base site.ctx.frame.stackBytes site.state
  /-- there is a valid Lin destination location matching `site.dst` -/
  dstLoc : ∃ dst, site.dst = site.ctx.spot dst ∧ target.LocOk site.ctx.frame dst

/-- The address of a frame word goes to `site.dst` as a `StraightBin` run. -/
public theorem frameAddr_runs {site : target.PatSite} {total : Nat} {code : List Instr}
    (ready : FrameAddrReady site total code) :
    ∃ next, StraightBin site code (BitVec.ofNat 64 (site.base.toNat + total)) next := by
  obtain ⟨dst, dstEq, locOk⟩ := ready.dstLoc
  have hcode : code = selectFrameAddr site.dst total := by
    have h := ready.selected
    simp only [kit, Except.ok.injEq] at h
    exact h.symm
  subst hcode
  have sum : site.base + BitVec.ofNat 64 total = BitVec.ofNat 64 (site.base.toNat + total) :=
    BitVec.eq_of_toNat_eq (by simp)
  have sp : site.state.regs .sp = some site.base := ready.body.sp
  unfold selectFrameAddr
  split
  · have lastRan :
      execBasic site.state site.state.pc (.addImm (resultReg site.dst) .sp total) =
        some
          (site.state.setReg (resultReg site.dst) (BitVec.ofNat 64 (site.base.toNat + total))) := by
      simp [execBasic, sp, sum]
      rfl
    simpa using
      Runs.result (site := site) (plan :=
        ⟨dst, [], [], site.state, .addImm (resultReg site.dst) .sp total,
          BitVec.ofNat 64 (site.base.toNat + total)⟩)
        ⟨ready.body, dstEq, locOk, .nil (t := target) site.state, by simp, rfl, lastRan⟩
  · have props := locOk_dst locOk
    have resultNotSp : resultReg site.dst ≠ .sp := by
      rw [dstEq]
      exact props.resultNotSp
    have resultNotX17 : resultReg site.dst ≠ .x17 := by
      rw [dstEq]
      exact props.resultNotX17
    let mid1 := site.state.setReg scratch1 (BitVec.ofNat 64 total)
    let mid2 := mid1.setReg (resultReg site.dst) site.base
    have preRan : execBasic mid1 mid1.pc (.addImm (resultReg site.dst) .sp 0) = some mid2 := by
      simp [execBasic, mid1, mid2, scratch1, sp]
      rfl
    have preStep :=
      Runs.then_setReg (Runs.movImm (dst := scratch1) (by decide) site.state total) (u :=
        ⟨.addImm (resultReg site.dst) .sp 0, resultReg site.dst, site.base⟩)
        ⟨rfl, preRan, resultNotSp⟩
    have preRegs :
      ∀ r ∈ [scratch1] ++ [resultReg site.dst],
        r ∈ target.spotRegs site.dst ∨ r = .x16 ∨ r = .x17 ∨ r = .x30 := by
      rcases site.dst with _ | _ <;> simp [scratch1, resultReg, scratch0, SelTarget.spotRegs]
    have lastRan :
      execBasic mid2 mid2.pc (.reg .add (resultReg site.dst) (resultReg site.dst) scratch1) =
        some (mid2.setReg (resultReg site.dst) (BitVec.ofNat 64 (site.base.toNat + total))) := by
      simp [execBasic, mid1, mid2, scratch1, resultNotX17.symm, RegOp.eval, sum]
      rfl
    have res :=
      Runs.result (site := site) (plan :=
        ⟨dst, movImm scratch1 total ++ [.addImm (resultReg site.dst) .sp 0],
          [scratch1] ++ [resultReg site.dst], mid2,
          .reg .add (resultReg site.dst) (resultReg site.dst) scratch1,
          BitVec.ofNat 64 (site.base.toNat + total)⟩)
        ⟨ready.body, dstEq, locOk, preStep, preRegs, rfl, lastRan⟩
    simpa [List.append_assoc] using res

/-- Parameters for a load pattern at `site`. This is data. -/
public structure LoadSpec where
  /-- the access width and byte offset -/
  access : MemAccess
  /-- the Lin address operand -/
  addr : Lin.Operand (Loc Reg)
  /-- the selected instruction sequence -/
  code : List Instr
  /-- the evaluated address word -/
  addrVal : BitVec 64
  /-- the loaded word -/
  value : BitVec 64

/-- Preconditions for `load_runs` at `site`. This is proof-only evidence. -/
public structure LoadReady (site : target.PatSite) (s : LoadSpec) : Prop where
  /-- `kit.load` produced `s.code` -/
  selected :
    target.kit.load site.ctx site.dst s.access.width (site.ctx.src s.addr) s.access.offset =
      .ok s.code
  /-- the starting state lies in the body of the frame -/
  body : InBody target site.base site.ctx.frame.stackBytes site.state
  /-- there is a valid Lin destination location matching `site.dst` -/
  dstLoc : ∃ dst, site.dst = site.ctx.spot dst ∧ target.LocOk site.ctx.frame dst
  /-- the address operand is well-formed -/
  addrOk : target.OperandOk site.ctx.frame s.addr
  /-- the address operand holds `s.addrVal` -/
  addrHeld : target.srcValue site.state (site.ctx.src s.addr) = some s.addrVal
  /-- reading memory at `effectiveAddr s.addrVal s.access.offset` yields `s.value` -/
  loaded :
    loadWord 64 (target.mem site.state) s.access.width.bytes
        (effectiveAddr s.addrVal s.access.offset) =
      some s.value

/-- A load puts the word it reads in `site.dst` as a `StraightBin` run. -/
public theorem load_runs {site : target.PatSite} {s : LoadSpec} (ready : LoadReady site s) :
    ∃ next, StraightBin site s.code s.value next := by
  obtain ⟨dst, dstEq, locOk⟩ := ready.dstLoc
  have hcode :
    s.code = selectLoad site.dst s.access.width (site.ctx.src s.addr) s.access.offset := by
    have h := ready.selected
    simp only [kit, Except.ok.injEq] at h
    exact h.symm
  rw [hcode]
  obtain ⟨s2, baseVal, addrOut⟩ :=
    Runs.address (b := ⟨site.base, site.ctx.frame.stackBytes, site.state⟩) ready.body (op :=
      ⟨site.ctx, s.addr, s.addrVal, s.access⟩) ready.addrOk ready.addrHeld
  dsimp only at addrOut
  have memEq2 : s2.mem = site.state.mem := addrOut.ran.2.mem_eq
  have loaded2 :
    loadWord 64 s2.mem s.access.width.bytes (s.addrVal + BitVec.ofNat 64 s.access.offset).toNat =
      some s.value := by
    rw [memEq2]
    simpa [effectiveAddr] using ready.loaded
  simp at loaded2
  let at_ :=
    addressFor s.access.width (A64.toReg scratch0 (site.ctx.src s.addr)).reg s.access.offset
  have lastRan :
    execBasic s2 s2.pc (.ldr s.access.width (resultReg site.dst) at_.base at_.offset) =
      some (s2.setReg (resultReg site.dst) s.value) := by
    simp [execBasic, MachState.load, at_, MachState.addr_reg addrOut.baseNotSp addrOut.baseHeld,
      addrOut.addrEq, loaded2]
    rfl
  simpa [selectLoad, at_] using
    Runs.result (site := site) (plan :=
      ⟨dst, (A64.toReg scratch0 (site.ctx.src s.addr)).code ++ at_.code, [.x16, .x17], s2,
        .ldr s.access.width (resultReg site.dst) at_.base at_.offset, s.value⟩)
      ⟨ready.body, dstEq, locOk, addrOut.ran, by simp, rfl, lastRan⟩

/-- Parameters for a store pattern. This is data. -/
public structure StorePatSpec where
  /-- the selection context -/
  ctx : SelCtx
  /-- the frame body state -/
  body : BodyCtx
  /-- the access width and byte offset -/
  access : MemAccess
  /-- the Lin address operand -/
  addr : Lin.Operand (Loc Reg)
  /-- the Lin source operand -/
  src : Lin.Operand (Loc Reg)
  /-- the selected instruction sequence -/
  code : List Instr
  /-- the evaluated address word -/
  addrVal : BitVec 64
  /-- the evaluated value word -/
  val : BitVec 64
  /-- the memory after the store -/
  mem : Memory

/-- Preconditions for `store_runs`. This is proof-only evidence. -/
public structure StorePatReady (s : StorePatSpec) : Prop where
  /-- `kit.store` produced `s.code` -/
  selected :
    target.kit.store s.ctx s.access.width (s.ctx.src s.addr) s.access.offset (s.ctx.src s.src) =
      .ok s.code
  /-- `s.body` lies in the body of the frame -/
  inBody : InBody target s.body.base s.ctx.frame.stackBytes s.body.state
  /-- `s.body.size` equals the frame's stack bytes -/
  sizeEq : s.body.size = s.ctx.frame.stackBytes
  /-- the address operand is well-formed -/
  addrOk : target.OperandOk s.ctx.frame s.addr
  /-- the source operand is well-formed -/
  srcOk : target.OperandOk s.ctx.frame s.src
  /-- the address operand holds `s.addrVal` -/
  addrHeld : target.srcValue s.body.state (s.ctx.src s.addr) = some s.addrVal
  /-- the source operand holds `s.val` -/
  srcHeld : target.srcValue s.body.state (s.ctx.src s.src) = some s.val
  /-- storing `s.val` at `effectiveAddr s.addrVal s.access.offset` produces `s.mem` -/
  stored :
    storeWord (target.mem s.body.state) s.access.width.bytes
        (effectiveAddr s.addrVal s.access.offset) s.val =
      some s.mem

/-- A store writes memory as Lin's store does and changes only scratch registers. -/
public theorem store_runs {s : StorePatSpec} (ready : StorePatReady s) :
    ∃ next, StoreOut s.code s.body.state s.mem next := by
  have hcode :
    s.code = selectStore s.access.width (s.ctx.src s.addr) s.access.offset (s.ctx.src s.src) := by
    have h := ready.selected
    simp only [kit, Except.ok.injEq] at h
    exact h.symm
  rw [hcode]
  have inBody : InBody target s.body.base s.body.size s.body.state := by
    rw [ready.sizeEq]
    exact ready.inBody
  obtain ⟨s2, baseVal, addrOut⟩ :=
    Runs.address (b := s.body) inBody (op := ⟨s.ctx, s.addr, s.addrVal, s.access⟩) ready.addrOk
      ready.addrHeld
  dsimp only at addrOut
  have srcKept :=
    (srcValue_kept addrOut.ran.2 addrOut.ran.1.sp (operand_apart ready.srcOk (by simp))).trans
      ready.srcHeld
  obtain ⟨s3, run3, srcIn⟩ :=
    Runs.toReg (b := ⟨s.body.base, s.body.size, s2⟩)
      (inBody.of_writes addrOut.ran.2 addrOut.ran.1.sp) (mv := ⟨scratch1, s.ctx.src s.src, s.val⟩)
      (show scratch1 ≠ .sp by decide) srcKept
  dsimp only at run3 srcIn
  have memEq3 : s3.mem = s.body.state.mem := (addrOut.ran.append run3).2.mem_eq
  have stored3 :
    storeWord s3.mem s.access.width.bytes (s.addrVal + BitVec.ofNat 64 s.access.offset).toNat
        s.val =
      some s.mem := by
    rw [memEq3]
    simpa [effectiveAddr] using ready.stored
  simp at stored3
  let at_ := addressFor s.access.width (A64.toReg scratch0 (s.ctx.src s.addr)).reg s.access.offset
  have baseKept : s3.regs at_.base = some baseVal :=
    (run3.2.regs _ (by simpa [scratch1] using addrOut.baseNotX17)).trans addrOut.baseHeld
  have strRan :
    execBasic s3 s3.pc
        (.str s.access.width (A64.toReg scratch1 (s.ctx.src s.src)).reg at_.base at_.offset) =
      some { s3 with mem := s.mem } := by
    simp [execBasic, MachState.store, at_, MachState.addr_reg addrOut.baseNotSp baseKept,
      addrOut.addrEq, srcIn, stored3]
  simpa [selectStore, at_] using
    Runs.finishStore (state := s.body.state) (s :=
      ⟨((A64.toReg scratch0 (s.ctx.src s.addr)).code ++ at_.code) ++
          (A64.toReg scratch1 (s.ctx.src s.src)).code,
        .str s.access.width (A64.toReg scratch1 (s.ctx.src s.src)).reg at_.base at_.offset,
        [.x16, .x17] ++ [scratch1], s3, effectiveAddr s.addrVal s.access.offset, s.access.width,
        s.val, s.mem⟩)
      ⟨addrOut.ran.append run3, by simp [kit, moves, regConv, scratch0, scratch1], rfl,
        ready.stored, strRan⟩

/-- Parts of a conditional branch pattern: its straight-line prefix, closing branch instruction,
branch predicate, and state after the prefix. This is data. -/
public structure CondBranch where
  /-- the straight-line prefix before the branch -/
  pre : List Instr
  /-- the closing conditional branch instruction -/
  branch : Instr
  /-- the machine predicate tested by `branch` -/
  holds : MachState → Option Bool
  /-- the state after executing `pre` -/
  next : MachState

/-- Evidence that `code` splits into `out.pre ++ [out.branch]` jumping to `label` when `cond`
holds and writing only scratch registers. This is proof-only evidence. -/
public structure CondBranchOut (code : List Instr) (label : Nat) (cond : Bool) (state : MachState)
    (out : CondBranch) : Prop where
  /-- `code` equals `out.pre ++ [out.branch]` -/
  codeEq : code = out.pre ++ [out.branch]
  /-- `out.branch` branches on `out.holds` to `label` -/
  branchCtl : target.ctl out.branch = .branch out.holds label
  /-- `out.pre` runs straight from `state` to `out.next` -/
  ran : target.Straight out.pre state out.next
  /-- `out.holds` evaluates to `cond` in `out.next` -/
  holdsEq : out.holds out.next = some cond
  /-- `out.pre` writes only scratch registers and no memory -/
  writes : ∃ regs, target.Writes regs [] state out.next ∧ ∀ r ∈ regs, r ∈ target.kit.conv.scratch

/-- A conditional jump on a register or frame word ends in a branch taken when it is nonzero. -/
public theorem jnz_runs {site : target.PatSite} {loc : Loc Reg} {label : Nat} {value : BitVec 64}
    (body : InBody target site.base site.ctx.frame.stackBytes site.state)
    (held : target.spotValue site.state (site.ctx.spot loc) = some value) :
    ∃ out : CondBranch,
      CondBranchOut (target.kit.jnz (.loc (site.ctx.spot loc)) label) label (value != 0) site.state
        out := by
  obtain ⟨s1, run1, condIn⟩ :=
    Runs.toReg (b := ⟨site.base, site.ctx.frame.stackBytes, site.state⟩) body (mv :=
      ⟨scratch0, .loc (site.ctx.spot loc), value⟩) (show scratch0 ≠ .sp by decide) held
  have run :=
    Runs.then_flags run1 (u :=
      ⟨.cmpImm (A64.toReg scratch0 (.loc (site.ctx.spot loc))).reg 0, Flags.ofCompare value 0⟩)
      ⟨rfl, by simp [execBasic, condIn]⟩
  exact
    ⟨⟨_, .bcond .ne label, fun s => Cond.ne.eval s.flags, _⟩,
      { codeEq := by simp [kit]
        branchCtl := rfl
        ran := run.1
        holdsEq := by simp [Cond.eval, Flags.ofCompare, bne]
        writes := ⟨_, run.2, by simp [kit, moves, regConv, scratch0]⟩ }⟩

/-- A comparison and jump ends in a branch taken when the comparison holds. -/
public theorem jcmp_runs {site : target.PatSite} {inputs : target.BinInputs} (cmp : Lin.Cmp)
    (label : Nat) (body : InBody target site.base site.ctx.frame.stackBytes site.state)
    (ops : BinOperands site inputs) :
    ∃ out : CondBranch,
      CondBranchOut (target.kit.jcmp cmp (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs) label)
        label (cmp.eval inputs.lhsVal inputs.rhsVal) site.state out := by
  obtain ⟨s1, lhsOut⟩ := Runs.lhsIn body ops
  obtain ⟨s2, run2, flags⟩ :=
    Runs.compare (b := ⟨site.base, site.ctx.frame.stackBytes, s1⟩) lhsOut.body (spec :=
      ⟨(toReg scratch0 (site.ctx.src inputs.lhs)).reg, site.ctx.src inputs.rhs, inputs.lhsVal,
        inputs.rhsVal⟩)
      ⟨lhsOut.lhsHeld, (toReg_ne ops.lhsOk).2, lhsOut.rhsHeld⟩
  exact
    ⟨⟨_, .bcond (condOfCmp cmp) label, fun s => (condOfCmp cmp).eval s.flags, s2⟩,
      { codeEq := by simp [kit]
        branchCtl := rfl
        ran := (lhsOut.run.append run2).1
        holdsEq := by simp [flags, condOfCmp_eval]
        writes := ⟨_, (lhsOut.run.append run2).2, by simp [kit, moves, regConv, scratch0]⟩ }⟩

end Millipede.A64
