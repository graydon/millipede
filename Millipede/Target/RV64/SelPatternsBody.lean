module

public import Millipede.Target.RV64.SelPatterns

/-!
# RISC-V patterns of the body on the machine

The patterns of RISC-V's `Backend.SelTarget.Patterns` that compute in the body of a function:
`bin_runs` and `bin_labels`, `frameAddr_runs`, `load_runs`, `store_runs`, `jnz_runs` and
`jcmp_runs`. Each brings its operands into registers with `toReg_runs`, computes, and stores a
result bound for memory with `finish_runs`, which is a move; `binOpCode_runs` computes a binary
operation, a division multiplying the machine's quotient by whether the divisor is nonzero, and
`Runs.patDone` says what such a pattern changes.
-/

@[expose] public section

namespace Millipede.RV64

open Millipede.Lin (Loc)
open Millipede.Flat (BinOp Width)
open Millipede.Backend (SelTarget Spot Src wordOf)

/-! ## Operands -/

/-- A register an operand selection accepts is allocatable. -/
theorem operandOk_reg {ctx : SelCtx} {op : Lin.Operand (Loc Reg)}
    (ok : target.OperandOk ctx.frame op) : ∀ r, ctx.src op = .loc (.reg r) → r ∈ regConv.allocatable := by
  intro r e
  rcases op with (_ | _) | _ <;> simp [Backend.SelCtx.src, Backend.SelCtx.spot] at e
  subst e; exact ok

/-- A frame word of a spill slot lies in the frame. -/
theorem spill_fits (frame : Frame) {n : Nat} (lt : n < frame.spillSlots) :
    frame.spillOffset n + 8 ≤ frame.stackBytes := by
  have := frame.spill_below_data n lt
  have := SelTarget.dataOffset_le frame
  omega

/-- A location selection accepts is a spot a move may write, whose register is neither scratch
nor `sp`. -/
theorem locOk_spot {ctx : SelCtx} {loc : Loc Reg} (ok : target.LocOk ctx.frame loc) :
    target.DstOk ctx.frame.stackBytes (ctx.spot loc) ∧ resultReg (ctx.spot loc) ∉ [.t4, .t6, .sp, .zero] ∧
      ∀ r, ctx.spot loc = .reg r → r ∉ regConv.scratch := by
  cases loc with
  | reg r =>
    have ok : r ∈ regConv.allocatable := ok
    refine ⟨.inl ok, ?_, fun r' e => ?_⟩
    · show r ∉ _; revert ok; cases r <;> decide
    · cases e; revert ok; cases r <;> decide
  | stack n =>
    exact ⟨spill_fits ctx.frame ok, by simp [Backend.SelCtx.spot, resultReg, scratch0],
      fun _ e => by cases e⟩

/-- The register `toReg` brings an operand into: its scratch register, or one that no other scratch
register write changes and that is not `sp`. -/
def ToRegOk (scratch reg : Reg) : Prop := reg ≠ .t4 ∧ reg ≠ .sp ∧ (reg = scratch ∨ reg ∉ [.t4, .t5, .t6])

/-- **An operand comes into a register**: its own, `zero` for the constant 0, or `scratch`, loaded
or built there, writing only `scratch` and `t4`. -/
theorem toReg_runs {state : MachState} {scratch : Reg} (scratchOk : scratch = .t5 ∨ scratch = .t6)
    {src : Src} {value : BitVec 64} (regOk : ∀ r, src = .loc (.reg r) → r ∈ regConv.allocatable)
    (holds : target.srcValue state src = some value) :
    ∃ next, Runs (toReg scratch src).code [.t4, scratch] [] state next ∧
      next.get (toReg scratch src).reg = some value ∧ ToRegOk scratch (toReg scratch src).reg := by
  have notZero : scratch ≠ .zero := by rcases scratchOk with rfl | rfl <;> decide
  have notSp : scratch ≠ .sp := by rcases scratchOk with rfl | rfl <;> decide
  have ok : ToRegOk scratch scratch := by unfold ToRegOk; rcases scratchOk with rfl | rfl <;> decide
  rcases src with (r | o) | v
  · have ok : r ∈ regConv.allocatable := regOk r rfl
    exact ⟨state, (Runs.nil state).mono (by simp) (by simp), holds, by
      simp only [toReg, ToRegOk]; refine ⟨?_, ?_, .inr ?_⟩ <;> revert ok <;> cases r <;> decide⟩
  · obtain ⟨next, run, loaded⟩ := loadSlot_runs notZero notSp holds
    exact ⟨next, by simpa [toReg, moveTo] using run, by simpa [toReg] using loaded, ok⟩
  · cases holds
    by_cases zero : wordOf v = 0
    · have run := (Runs.nil state).mono (regs' := [.t4, scratch]) (words' := []) (by simp) (by simp)
      refine ⟨state, by simpa [toReg, zero] using run, ?_, by simp [toReg, zero, ToRegOk]⟩
      simp only [toReg, zero, ↓reduceIte, MachState.get_zero, Option.some.injEq]
      apply BitVec.eq_of_toNat_eq; simp only [wordOf] at zero; simp [zero]
    · obtain ⟨next, run, built⟩ := movImm_runs notZero notSp v state
      have run := run.mono (regs' := [.t4, scratch]) (words' := []) (by simp) (by simp)
      exact ⟨next, by simpa [toReg, zero, moveTo] using run, by simpa [toReg, zero] using built,
        by simpa [toReg, zero] using ok⟩

/-! ## What a pattern changes -/

/-- **A result goes to its destination**: the move that ends a pattern puts the word in the
pattern's register into the destination. -/
theorem finish_runs {state : MachState} {base : BitVec 64} {size : Nat} {dst : Spot}
    {value : BitVec 64} (body : target.InBody base size state) (dstOk : target.DstOk size dst)
    (notScratch : ∀ r, dst = .reg r → r ∉ regConv.scratch)
    (holds : state.get (resultReg dst) = some value) :
    ∃ next, Runs (finish dst) [.t4, .t5, .t6, resultReg dst] (target.spotWords base dst) state next ∧
      target.spotValue next dst = some value := by
  obtain ⟨next, run, value, regs, writes, which⟩ := moveTo_runs base size state dst
    (.loc (.reg (resultReg dst))) value body dstOk (fun r e hs => by
      cases e; cases dst with
      | reg d => exact absurd hs (notScratch d rfl)
      | slot _ => exact .inl rfl) holds
  refine ⟨next, ⟨run, writes.mono (fun (r : Reg) hr => ?_) (fun _ h => h)⟩, value⟩
  show r ∈ [Reg.t4, .t5, .t6, resultReg dst]
  rcases which r hr with h | ⟨h, -⟩ | ⟨h, -⟩
  · cases dst with
    | reg d =>
      have h : r ∈ [d] := h
      simp only [List.mem_singleton] at h; subst h; simp [resultReg]
    | slot _ => cases h
  · have h : r = .t6 := h
    subst h; simp
  · have h : r ∈ [Reg.t5, .t6, .t4] := h
    simp at h; rcases h with rfl | rfl | rfl <;> simp

/-- Code that writes only scratch registers, the destination's register and word, keeping
`sp`, changes what a pattern that writes the destination may change. -/
theorem Runs.patDone {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {dst : Spot} {code : List Instr}
    {state next : MachState} (notSp : resultReg dst ≠ .sp)
    (run : Runs code [.t4, .t5, .t6, resultReg dst] (target.spotWords base dst) state next) :
    target.PatDone ctx pc base dst state next := by
  refine ⟨_, _, run.writes, ?_, fun (r : Reg) hr => ?_, fun w hw => .inl hw⟩
  · show Reg.sp ∉ [Reg.t4, .t5, .t6, resultReg dst]
    simp [Ne.symm notSp]
  have hr : r ∈ [Reg.t4, .t5, .t6, resultReg dst] := hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact .inr (.inl (show Reg.t4 ∈ [Reg.t5, .t6, .t4] by decide))
  · exact .inr (.inl (show Reg.t5 ∈ [Reg.t5, .t6, .t4] by decide))
  · exact .inr (.inl (show Reg.t6 ∈ [Reg.t5, .t6, .t4] by decide))
  · cases dst with
    | reg d => exact .inl (List.mem_singleton_self _)
    | slot _ => exact .inr (.inl (show Reg.t5 ∈ [Reg.t5, .t6, .t4] by decide))

/-- Straight code runs as `stepCode` steps over its own list, with the stack pointer fixed. -/
theorem Runs.codeSteps {code : List Instr} {regs : List Reg} {words : List Nat}
    {state next : MachState} {base : BitVec 64} (run : Runs code regs words state next)
    (sp : state.get .sp = some base) :
    target.CodeStepsIn code base.toNat base.toNat 0 state code.length next := by
  have steps := run.straight.codeSteps (code := code) (start := 0)
    (fun i h => by rw [Nat.zero_add]; exact List.getElem?_eq_getElem h)
    ⟨base, sp, Nat.le_refl _, Nat.le_refl _⟩
  rw [Nat.zero_add] at steps
  exact steps

/-! ## Binary operations -/

/-- A word other than 0 is a number other than 0. -/
theorem toNat_ne {x : BitVec 64} (ne : x ≠ 0) : x.toNat ≠ 0 :=
  fun h => ne (BitVec.eq_of_toNat_eq (by simpa using h))

/-- The register operation of a Lin operation computes it. -/
theorem regOpOf_eval {op : BinOp} {regOp : RegOp} (h : regOpOf op = some regOp)
    (x y : BitVec 64) : regOp.eval x y = op.eval x y := by
  cases op <;> simp [regOpOf] at h <;> subst h <;> rfl

/-- **A binary operation on two registers** leaves its value in the target register, writing only
it, `t5` and `t6`. A division multiplies the machine's quotient by whether the divisor is nonzero,
which `sltu t6, zero, divisor` gives. -/
theorem binOpCode_runs {state : MachState} {op : BinOp} {dst lhs rhs : Reg} {x y : BitVec 64}
    (hx : state.get lhs = some x) (hy : state.get rhs = some y) (notZero : dst ≠ .zero)
    (notSp : dst ≠ .sp) (rhsNotT5 : rhs ≠ .t5) :
    ∃ next, Runs (binOpCode op dst lhs rhs) [.t5, .t6, dst] [] state next ∧
      next.get dst = some (op.eval x y) := by
  unfold binOpCode
  cases hop : regOpOf op with
  | some regOp =>
    exact ⟨_, (Runs.reg (op := regOp) hx hy notSp).mono (by simp) (by simp), by
      simp [notZero, regOpOf_eval hop]⟩
  | none =>
    have hy' : ∀ v, (state.setReg .t5 v).get rhs = some y := fun v => by simp [rhsNotT5, hy]
    cases op <;> simp only [regOpOf, reduceCtorEq] at hop <;> dsimp only
    · -- `udiv`: the quotient times whether the divisor is nonzero
      have run := ((Runs.reg (op := .divu) (dst := .t5) hx hy (by decide)).append
        (Runs.reg (op := .sltu) (dst := .t6) (state.setReg .t5 _).get_zero (hy' _) (by decide))).append
        (Runs.reg (op := .mul) (dst := dst) (lhs := .t5) (rhs := .t6) (x := RegOp.divu.eval x y)
          (y := RegOp.sltu.eval 0 y) (by simp) (by simp) notSp)
      refine ⟨_, run.mono (by simp) (by simp), ?_⟩
      by_cases zero : y = 0
      · subst zero; simp [notZero, RegOp.eval, Flat.BinOp.eval]
      · have pos : 0 < y.toNat := Nat.pos_of_ne_zero (toNat_ne zero)
        have zero : y ≠ 0#64 := zero
        simp [notZero, RegOp.eval, Flat.BinOp.eval, zero, pos]
    · -- `urem`: the remainder times whether the divisor is nonzero
      have run := ((Runs.reg (op := .remu) (dst := .t5) hx hy (by decide)).append
        (Runs.reg (op := .sltu) (dst := .t6) (state.setReg .t5 _).get_zero (hy' _) (by decide))).append
        (Runs.reg (op := .mul) (dst := dst) (lhs := .t5) (rhs := .t6) (x := RegOp.remu.eval x y)
          (y := RegOp.sltu.eval 0 y) (by simp) (by simp) notSp)
      refine ⟨_, run.mono (by simp) (by simp), ?_⟩
      by_cases zero : y = 0
      · subst zero; simp [notZero, RegOp.eval, Flat.BinOp.eval]
      · have pos : 0 < y.toNat := Nat.pos_of_ne_zero (toNat_ne zero)
        have zero : y ≠ 0#64 := zero
        simp [notZero, RegOp.eval, Flat.BinOp.eval, zero, pos]
    · -- `eq`: the exclusive or is below 1
      have run := (Runs.reg (op := .xor) (dst := .t5) hx hy (by decide)).append
        (Runs.imm (op := .sltiu) (dst := dst) (src := .t5) (imm := 1)
          (x := RegOp.xor.eval x y) (by simp) notSp)
      refine ⟨_, run.mono (by simp) (by simp), ?_⟩
      by_cases same : x = y
      · subst same; simp [notZero, ImmOp.eval, RegOp.eval, Flat.BinOp.eval]
      · have := toNat_ne (mt BitVec.xor_eq_zero_iff.mp same)
        simp [notZero, ImmOp.eval, RegOp.eval, Flat.BinOp.eval, same] at this ⊢; omega
    · -- `ne`: the exclusive or is above 0
      have run := (Runs.reg (op := .xor) (dst := .t5) hx hy (by decide)).append
        (Runs.reg (op := .sltu) (dst := dst) (rhs := .t5)
          (y := RegOp.xor.eval x y) (state.setReg .t5 _).get_zero (by simp) notSp)
      refine ⟨_, run.mono (by simp) (by simp), ?_⟩
      by_cases same : x = y
      · subst same; simp [notZero, RegOp.eval, Flat.BinOp.eval]
      · have := toNat_ne (mt BitVec.xor_eq_zero_iff.mp same)
        simp [notZero, RegOp.eval, Flat.BinOp.eval, same] at this ⊢; omega
    · -- `ule`: not the reverse comparison
      have run := (Runs.reg (op := .sltu) (dst := dst) hy hx notSp).append
        (Runs.imm (op := .xori) (dst := dst) (src := dst) (imm := 1) (x := RegOp.sltu.eval y x)
          (by simp [notZero]) notSp)
      refine ⟨_, run.mono (by simp) (by simp), ?_⟩
      by_cases below : y.toNat < x.toNat <;>
        simp [notZero, RegOp.eval, ImmOp.eval, Flat.BinOp.eval, below] <;> omega

/-- An addition or subtraction of a small constant by `addi` computes the operation. -/
theorem addImmOf_eval {state : MachState} {op : BinOp} {rhs : Src} {imm : Int} {y : BitVec 64}
    (h : addImmOf op rhs = some imm) (hy : target.srcValue state rhs = some y) (x : BitVec 64) :
    ImmOp.addi.eval x imm = op.eval x y := by
  rcases rhs with _ | v
  · cases op <;> simp [addImmOf] at h
  · cases hy
    cases op <;> simp [addImmOf] at h <;> obtain ⟨-, rfl⟩ := h <;>
      apply BitVec.eq_of_toNat_eq <;> simp [ImmOp.eval, Flat.BinOp.eval, wordOf] <;> omega

/-- A source reads the same after code that writes no word and none of its registers. -/
theorem srcValue_kept {code : List Instr} {regs : List Reg} {state next : MachState} {src : Src}
    (run : Runs code regs [] state next) (notIn : ∀ r, src = .loc (.reg r) → r ∉ regs) :
    target.srcValue next src = target.srcValue state src := by
  rcases src with (r | o) | v
  · exact run.get (notIn r rfl)
  · have mem : next.mem = state.mem := run.writes.mem_eq
    have sp : next.get .sp = state.get .sp := run.straight.sp
    show target.spotValue next (.slot o) = target.spotValue state (.slot o)
    rw [spotValue_slot, spotValue_slot, sp, mem]
  · rfl

/-- The register `toReg` gives for `t5` is not `t4` or `t6`, and for `t6` not `t4` or `t5`. -/
theorem ToRegOk.not_mem {scratch reg : Reg} (ok : ToRegOk scratch reg) (other : Reg)
    (otherScratch : other = .t4 ∨ (other ∈ [Reg.t5, .t6] ∧ other ≠ scratch)) : reg ≠ other := by
  obtain ⟨notT4, -, same | outside⟩ := ok
  · rintro rfl; rcases otherScratch with h | ⟨-, h⟩ <;> simp_all
  · rintro rfl; rcases otherScratch with rfl | ⟨h, -⟩ <;> simp_all

/-- **The pattern of a binary operation computes it into its destination**: the operands into
registers, the operation, and the result to the destination, writing only scratch registers and
the destination. -/
theorem selectBin_runs {state : MachState} {base : BitVec 64} {size : Nat} {dst : Spot}
    {op : BinOp} {lhs rhs : Src} {x y : BitVec 64} (body : target.InBody base size state)
    (dstOk : target.DstOk size dst ∧ resultReg dst ∉ [.t4, .t6, .sp, .zero] ∧
      ∀ r, dst = .reg r → r ∉ regConv.scratch)
    (lhsReg : ∀ r, lhs = .loc (.reg r) → r ∈ regConv.allocatable)
    (rhsReg : ∀ r, rhs = .loc (.reg r) → r ∈ regConv.allocatable)
    (hx : target.srcValue state lhs = some x) (hy : target.srcValue state rhs = some y) :
    ∃ next, Runs (selectBin dst op lhs rhs) [.t4, .t5, .t6, resultReg dst]
      (target.spotWords base dst) state next ∧ target.spotValue next dst = some (op.eval x y) := by
  obtain ⟨dstOk, result, notScratch⟩ := dstOk
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at result
  obtain ⟨-, -, resultNotSp, resultNotZero⟩ := result
  -- the left operand into `t5` or its own register
  obtain ⟨lhsIn, runLhs, holdsLhs, okLhs⟩ := toReg_runs (.inl rfl) lhsReg hx
  have bodyLhs := body.of_writes runLhs.writes runLhs.straight.sp
  dsimp only [selectBin]
  cases himm : addImmOf op rhs with
  | some imm =>
    -- `addi` of a small constant
    have add := Runs.imm (op := .addi) (dst := resultReg dst) (imm := imm) holdsLhs resultNotSp
    obtain ⟨next, finish, holds⟩ := finish_runs (value := op.eval x y)
      (bodyLhs.of_writes add.writes add.straight.sp) dstOk
      notScratch (by simp [resultNotZero, addImmOf_eval himm hy])
    exact ⟨next, ((runLhs.append add).append finish).mono (by simp) (by simp), holds⟩
  | none =>
    -- the right operand into `t6` or its own register, the operation, and the result
    obtain ⟨rhsIn, runRhs, holdsRhs, okRhs⟩ := toReg_runs (.inr rfl) rhsReg (by
      rw [srcValue_kept runLhs fun r e => ?_]; exact hy
      have := rhsReg r e; simp; constructor <;> rintro rfl <;> revert this <;> decide)
    have lhsKept : rhsIn.get (toReg .t5 lhs).reg = some x := by
      rw [runRhs.get]; exact holdsLhs
      simpa using ⟨okLhs.not_mem .t4 (.inl rfl), okLhs.not_mem .t6 (.inr (by decide))⟩
    obtain ⟨computed, compute, value⟩ := binOpCode_runs (op := op) lhsKept holdsRhs resultNotZero
      resultNotSp (okRhs.not_mem .t5 (.inr (by decide)))
    have bodyRhs := bodyLhs.of_writes runRhs.writes runRhs.straight.sp
    obtain ⟨next, finish, holds⟩ := finish_runs (bodyRhs.of_writes compute.writes
      compute.straight.sp) dstOk notScratch value
    exact ⟨next, (((runLhs.append runRhs).append compute).append finish).mono (by simp) (by simp),
      holds⟩

/-- **A binary operation runs**, as `Patterns.bin_runs` says for RISC-V. -/
theorem bin_runs : ∀ (ctx : SelCtx) pc base state dst op lhs rhs x y,
    target.InBody base ctx.frame.stackBytes state → target.LocOk ctx.frame dst →
    target.OperandOk ctx.frame lhs → target.OperandOk ctx.frame rhs →
    target.srcValue state (ctx.src lhs) = some x → target.srcValue state (ctx.src rhs) = some y →
    target.KeptHeld ctx pc (ctx.spot dst) state →
    (target.kit.frameConv.needsSaves (.bin dst op lhs rhs) = true →
      ctx.frame.saveSlots = target.kit.saveOrder.length) →
    ∃ next, target.CodeStepsIn (target.kit.bin ctx pc (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs))
        base.toNat base.toNat 0 state
        (target.kit.bin ctx pc (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs)).length next ∧
      target.regs next target.sp = some base ∧
      target.spotValue next (ctx.spot dst) = some (op.eval x y) ∧
      target.PatDone ctx pc base (ctx.spot dst) state next := by
  intro ctx pc base (state : MachState) dst op lhs rhs x y body dstOk lhsOk rhsOk hx hy _ _
  have spot := locOk_spot dstOk
  obtain ⟨next, run, holds⟩ := selectBin_runs body spot (operandOk_reg lhsOk) (operandOk_reg rhsOk)
    hx hy
  have notSp : resultReg (ctx.spot dst) ≠ .sp := fun h => spot.2.1 (by simp [h])
  exact ⟨next, run.codeSteps body.sp, run.straight.sp.trans body.sp, holds, run.patDone notSp⟩

/-! ## Frame addresses, loads, stores and conditional jumps -/

/-- The scratch registers are `t4`, `t5` and `t6`. -/
theorem mem_scratch {r : Reg} (h : r ∈ [Reg.t4, .t5, .t6]) : r ∈ target.kit.conv.scratch := by
  show r ∈ [Reg.t5, .t6, .t4]; simp at h ⊢; rcases h with h | h | h <;> simp [h]

/-- A location's spot names an allocatable register, if any. -/
theorem locOk_reg {ctx : SelCtx} {loc : Loc Reg} (ok : target.LocOk ctx.frame loc) :
    ∀ r, (Lin.Operand.loc (ctx.spot loc) : Src) = .loc (.reg r) → r ∈ regConv.allocatable :=
  operandOk_reg (op := .loc loc) ok

/-- **The address of a frame word goes to the destination**, through `t6` when the offset does not
fit 12 bits. -/
theorem frameAddr_runs : ∀ (ctx : SelCtx) pc base state dst total code,
    target.kit.frameAddr ctx (ctx.spot dst) total = .ok code →
    target.InBody base ctx.frame.stackBytes state → target.LocOk ctx.frame dst →
    ∃ next, target.Straight code state next ∧
      target.spotValue next (ctx.spot dst) = some (BitVec.ofNat 64 (base.toNat + total)) ∧
      target.PatDone ctx pc base (ctx.spot dst) state next := by
  intro ctx pc base (state : MachState) dst total code hcode body dstOk
  obtain rfl : code = selectFrameAddr (ctx.spot dst) total := (Except.ok.inj hcode).symm
  have sp : state.get .sp = some base := body.sp
  obtain ⟨dstOk, result, notScratch⟩ := locOk_spot dstOk
  have notSp : resultReg (ctx.spot dst) ≠ .sp := fun h => result (by simp [h])
  have notZero : resultReg (ctx.spot dst) ≠ .zero := fun h => result (by simp [h])
  -- `sp` plus the offset, by `addi` or through `t6`
  obtain ⟨computed, compute, value⟩ : ∃ computed, Runs (if total < 2048 then
      [.imm .addi (resultReg (ctx.spot dst)) .sp total] else movImm scratch1 total ++
      [.reg .add (resultReg (ctx.spot dst)) .sp scratch1]) [.t4, .t5, .t6, resultReg (ctx.spot dst)]
      [] state computed ∧
      computed.get (resultReg (ctx.spot dst)) = some (BitVec.ofNat 64 (base.toNat + total)) := by
    split
    · refine ⟨_, (Runs.imm (op := .addi) (imm := total) sp notSp).mono (by simp) (by simp), ?_⟩
      simp [notZero, ImmOp.eval]; apply BitVec.eq_of_toNat_eq; simp
    · obtain ⟨built, run, holds⟩ := movImm_runs (dst := .t6) (by decide) (by decide) total state
      have add := Runs.reg (op := .add) (dst := resultReg (ctx.spot dst)) (lhs := .sp) (rhs := .t6)
        (by rw [run.get (by decide)]; exact sp) holds notSp
      refine ⟨_, (run.append add).mono (by simp) (by simp), ?_⟩
      simp [notZero, RegOp.eval]; apply BitVec.eq_of_toNat_eq; simp
  obtain ⟨next, finish, holds⟩ := finish_runs (body.of_writes compute.writes compute.straight.sp)
    dstOk notScratch value
  have run := (compute.append finish).mono (regs' := [.t4, .t5, .t6, resultReg (ctx.spot dst)])
    (words' := target.spotWords base (ctx.spot dst)) (by simp) (by simp)
  exact ⟨next, run.straight, holds, run.patDone notSp⟩

/-- **A load puts the word it reads in the destination**: the address into a register, the load
through `addressFor`, and the result to the destination. -/
theorem load_runs : ∀ (ctx : SelCtx) pc base state dst width addr offset code a value,
    target.kit.load ctx (ctx.spot dst) width (ctx.src addr) offset = .ok code →
    target.InBody base ctx.frame.stackBytes state → target.LocOk ctx.frame dst →
    target.OperandOk ctx.frame addr → target.srcValue state (ctx.src addr) = some a →
    loadWord 64 (target.mem state) width.bytes (effectiveAddr a offset) = some value →
    ∃ next, target.Straight code state next ∧ target.spotValue next (ctx.spot dst) = some value ∧
      target.PatDone ctx pc base (ctx.spot dst) state next := by
  intro ctx pc base (state : MachState) dst width addr offset code a value hcode body dstOk addrOk
    ha loaded
  obtain rfl : code = selectLoad (ctx.spot dst) width (ctx.src addr) offset :=
    (Except.ok.inj hcode).symm
  obtain ⟨dstOk, result, notScratch⟩ := locOk_spot dstOk
  have notSp : resultReg (ctx.spot dst) ≠ .sp := fun h => result (by simp [h])
  have notZero : resultReg (ctx.spot dst) ≠ .zero := fun h => result (by simp [h])
  obtain ⟨addrIn, runAddr, holdsAddr, okAddr⟩ := toReg_runs (.inl rfl) (operandOk_reg addrOk) ha
  have mem : addrIn.mem = state.mem := runAddr.writes.mem_eq
  obtain ⟨read, load, value⟩ := loadAt_runs (width := width) (okAddr.not_mem .t4 (.inl rfl)) notZero
    notSp holdsAddr offset (by rw [mem]; exact loaded)
  have bodyRead := (body.of_writes runAddr.writes runAddr.straight.sp).of_writes load.writes
    load.straight.sp
  obtain ⟨next, finish, holds⟩ := finish_runs bodyRead dstOk notScratch value
  have run := ((runAddr.append load).append finish).mono (regs' := [.t4, .t5, .t6, resultReg (ctx.spot dst)])
    (words' := target.spotWords base (ctx.spot dst)) (by simp) (by simp)
  exact ⟨next, by simpa only [selectLoad, scratch0, List.append_assoc] using run.straight, holds,
    run.patDone notSp⟩

/-- **A store writes the memory as Lin's store does**: the stored word into `t6` or its own
register, the address into `t5` or its own, and the store through `addressFor`. -/
theorem store_runs : ∀ (ctx : SelCtx) base state width addr offset src code a value mem,
    target.kit.store ctx width (ctx.src addr) offset (ctx.src src) = .ok code →
    target.InBody base ctx.frame.stackBytes state →
    target.OperandOk ctx.frame addr → target.OperandOk ctx.frame src →
    target.srcValue state (ctx.src addr) = some a → target.srcValue state (ctx.src src) = some value →
    storeWord (target.mem state) width.bytes (effectiveAddr a offset) value = some mem →
    ∃ next, target.Straight code state next ∧ target.mem next = mem ∧
      (∀ a, target.undef next a = false) ∧
      ∃ regs, target.RegWrites regs state next ∧ ∀ r ∈ regs, r ∈ target.kit.conv.scratch := by
  intro ctx base (state : MachState) width addr offset src code a value mem hcode body addrOk srcOk
    ha hv stored
  obtain rfl : code = selectStore width (ctx.src addr) offset (ctx.src src) :=
    (Except.ok.inj hcode).symm
  obtain ⟨writable, rfl⟩ := SelTarget.storeWord_some.mp stored
  -- the word, then the address, each kept by what follows
  obtain ⟨srcIn, runSrc, holdsSrc, okSrc⟩ := toReg_runs (.inr rfl) (operandOk_reg srcOk) hv
  obtain ⟨addrIn, runAddr, holdsAddr, okAddr⟩ := toReg_runs (.inl rfl) (operandOk_reg addrOk) (by
    rw [srcValue_kept runSrc fun r e => ?_]; exact ha
    have := operandOk_reg addrOk r e; simp; constructor <;> rintro rfl <;> revert this <;> decide)
  have srcKept : addrIn.get (toReg .t6 (ctx.src src)).reg = some value := by
    rw [runAddr.get]; exact holdsSrc
    simpa using ⟨okSrc.not_mem .t4 (.inl rfl), okSrc.not_mem .t5 (.inr (by decide))⟩
  have mem : addrIn.mem = state.mem := (runSrc.writes.trans runAddr.writes).mem_eq
  obtain ⟨next, store, memNext, -⟩ := storeAt_runs (width := width) (okAddr.not_mem .t4 (.inl rfl))
    (okSrc.not_mem .t4 (.inl rfl)) holdsAddr srcKept offset (by rw [mem]; exact writable)
  have run := ((runSrc.append runAddr).append store).mono (regs' := [.t4, .t5, .t6]) (by simp)
    (fun _ h => h)
  refine ⟨next, by simpa only [selectStore, scratch0, scratch1, List.append_assoc] using run.straight,
    by rw [target_mem, memNext, mem]; rfl, fun _ => rfl, _, run.writes.toRegWrites,
    fun r hr => mem_scratch hr⟩

/-- **A conditional jump on a register or frame word** branches when it is nonzero, after
bringing it into a register. -/
theorem jnz_runs : ∀ (ctx : SelCtx) base state loc l value,
    target.InBody base ctx.frame.stackBytes state → target.LocOk ctx.frame loc →
    target.spotValue state (ctx.spot loc) = some value →
    ∃ pre branch holds next, target.kit.jnz (.loc (ctx.spot loc)) l = pre ++ [branch] ∧
      target.ctl branch = .branch holds l ∧ target.Straight pre state next ∧
      holds next = some (value != 0) ∧
      ∃ regs, target.Writes regs [] state next ∧ ∀ r ∈ regs, r ∈ target.kit.conv.scratch := by
  intro ctx base (state : MachState) loc l value body locOk holds
  obtain ⟨next, run, holdsReg, -⟩ := toReg_runs (value := value) (.inl rfl) (locOk_reg locOk) holds
  exact ⟨_, .branch .ne (toReg .t5 (.loc (ctx.spot loc))).reg .zero l, _, next, rfl, rfl,
    run.straight, by simp [holdsReg, Cond.eval], _, run.writes,
    fun (r : Reg) hr => mem_scratch (by
      have hr : r ∈ [Reg.t4, .t5] := hr; simp at hr; rcases hr with rfl | rfl <;> decide)⟩

/-- **A comparison and jump** branches when the comparison holds, after bringing both operands
into registers. -/
theorem jcmp_runs : ∀ (ctx : SelCtx) base state cmp lhs rhs l x y,
    target.InBody base ctx.frame.stackBytes state →
    target.OperandOk ctx.frame lhs → target.OperandOk ctx.frame rhs →
    target.srcValue state (ctx.src lhs) = some x → target.srcValue state (ctx.src rhs) = some y →
    ∃ pre branch holds next, target.kit.jcmp cmp (ctx.src lhs) (ctx.src rhs) l = pre ++ [branch] ∧
      target.ctl branch = .branch holds l ∧ target.Straight pre state next ∧
      holds next = some (cmp.eval x y) ∧
      ∃ regs, target.Writes regs [] state next ∧ ∀ r ∈ regs, r ∈ target.kit.conv.scratch := by
  intro ctx base (state : MachState) cmp lhs rhs l x y body lhsOk rhsOk hx hy
  obtain ⟨lhsIn, runLhs, holdsLhs, okLhs⟩ := toReg_runs (.inl rfl) (operandOk_reg lhsOk) hx
  obtain ⟨rhsIn, runRhs, holdsRhs, -⟩ := toReg_runs (.inr rfl) (operandOk_reg rhsOk) (by
    rw [srcValue_kept runLhs fun r e => ?_]; exact hy
    have := operandOk_reg rhsOk r e; simp; constructor <;> rintro rfl <;> revert this <;> decide)
  have lhsKept : rhsIn.get (toReg .t5 (ctx.src lhs)).reg = some x := by
    rw [runRhs.get]; exact holdsLhs
    simpa using ⟨okLhs.not_mem .t4 (.inl rfl), okLhs.not_mem .t6 (.inr (by decide))⟩
  have run := (runLhs.append runRhs).mono (regs' := [.t4, .t5, .t6]) (by simp) (fun _ h => h)
  refine ⟨_, branchOf cmp (toReg .t5 (ctx.src lhs)).reg (toReg .t6 (ctx.src rhs)).reg l,
    match target.ctl (branchOf cmp (toReg .t5 (ctx.src lhs)).reg (toReg .t6 (ctx.src rhs)).reg l) with
      | .branch holds _ => holds
      | _ => fun _ => none, rhsIn, rfl, ?_, run.straight, ?_, _, run.writes,
    fun r hr => mem_scratch hr⟩
  all_goals cases cmp <;> simp [branchOf, target, lhsKept, holdsRhs, Cond.eval, Lin.Cmp.eval]
  all_goals omega

end Millipede.RV64
