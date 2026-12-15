module

public import Millipede.Target.A64.SelPatterns

/-!
# The AArch64 patterns that compute, load, store and branch

The patterns of the AArch64 selector that run on their own from a state in the body of a function:
`bin_runs`, `frameAddr_runs`, `load_runs`, `store_runs`, `jnz_runs` and `jcmp_runs`, with the
label facts `bin_labels` and `pieces_noLabels`.

A pattern brings its operands into registers, `Runs.toReg`, computes in the destination's
register or `x16`, and stores the result, `Runs.result`. The operands of a Lin instruction
are in allocatable registers or frame words, so code that writes only `x16`, `x17` and `x30`
keeps them, `srcValue_kept`. A comparison sets the flags, `Runs.compare`, and the conditions of
the selector read them as Lin's comparisons, `condOfCmp_eval` and `condOfBinOp_eval`.
-/

@[expose] public section

namespace Millipede.A64

open Millipede.Backend
open Millipede.Backend.SelTarget (InBody)
open Millipede.Lin (Loc)
open Millipede.Flat (BinOp Width)

/-! ## Words and conditions -/

/-- An immediate as a word is the immediate modulo `2^64`. -/
theorem ofNat_wordOf (value : Nat) : BitVec.ofNat 64 (wordOf value) = BitVec.ofNat 64 value :=
  BitVec.eq_of_toNat_eq (by simp [wordOf])

/-- A register operation computes the Lin operation it is selected for. -/
theorem regOpOf_eval {op : BinOp} {regOp : RegOp} (selected : regOpOf op = some regOp)
    (x y : BitVec 64) : regOp.eval x y = op.eval x y := by
  cases op <;> simp [regOpOf] at selected <;> subst selected <;> rfl

/-- The condition of a Lin comparison holds after a compare exactly when the comparison does. -/
theorem condOfCmp_eval (cmp : Lin.Cmp) (x y : BitVec 64) :
    (condOfCmp cmp).eval (Flags.ofCompare x y) = some (cmp.eval x y) := by
  have := @BitVec.toNat_inj 64 x y
  cases cmp <;> simp [condOfCmp, Cond.eval, Flags.ofCompare, Lin.Cmp.eval] <;> grind

/-- The difference of two words whose top bits agree is negative exactly when the first is below
the second. -/
theorem msb_sub_of_msb_eq (x y : BitVec 64) (h : x.msb = y.msb) : (x - y).msb = x.ult y := by
  have := x.isLt; have := y.isLt
  simp only [BitVec.msb_eq_decide, BitVec.toNat_sub, BitVec.ult, decide_eq_decide] at h ⊢
  omega

/-- After a compare, `lt`, which reads N ≠ V, holds exactly when the first word is below the
second as signed integers. When the top bits agree no overflow happens and N is the unsigned
borrow; when they differ the top bit of the first decides. -/
theorem lt_ofCompare (x y : BitVec 64) : Cond.lt.eval (Flags.ofCompare x y) = some (x.slt y) := by
  simp only [Cond.eval, Flags.ofCompare, BitVec.slt_eq_ult]
  by_cases h : x.msb = y.msb
  · simp [h, msb_sub_of_msb_eq x y h]
  · rw [BitVec.ult_eq_msb_of_msb_neq h]
    cases hx : x.msb <;> cases hy : y.msb <;> simp_all <;> cases (x - y).msb <;> rfl

/-- After a compare, `le` holds exactly when the first word is at most the second as signed
integers: `lt`, or a zero difference. -/
theorem le_ofCompare (x y : BitVec 64) : Cond.le.eval (Flags.ofCompare x y) = some (x.sle y) := by
  have lt := lt_ofCompare x y
  simp only [Cond.eval, Flags.ofCompare, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
    Option.some.injEq] at lt ⊢
  rw [BitVec.sle_eq_slt_or_eq, ← lt, Bool.or_comm]
  congr 1
  by_cases h : x = y
  · simp [h]
  · have : x - y ≠ 0#64 := fun e => h (by simpa [BitVec.sub_eq_iff_eq_add] using e)
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact ⟨fun e => absurd e this, fun e => absurd e h⟩

/-- A comparison operation's condition, set as 0 or 1, is the Lin operation's word. -/
theorem condOfBinOp_eval {op : BinOp} {cond : Cond} (selected : condOfBinOp op = some cond)
    (x y : BitVec 64) : ∃ holds, cond.eval (Flags.ofCompare x y) = some holds ∧
      (if holds then 1 else 0 : BitVec 64) = op.eval x y := by
  have := @BitVec.toNat_inj 64 x y
  cases op <;> simp [condOfBinOp] at selected <;> subst selected
  case slt => exact ⟨_, lt_ofCompare x y, rfl⟩
  case sle => exact ⟨_, le_ofCompare x y, rfl⟩
  all_goals exact ⟨_, rfl, by simp [BinOp.eval] <;> grind⟩

/-- The remainder is the dividend less the quotient times the divisor. -/
theorem sub_udiv_mul (x y : BitVec 64) : x - x / y * y = x % y := by
  have le : x.toNat / y.toNat * y.toNat ≤ x.toNat := Nat.div_mul_le_self _ _
  have mul : (x / y * y).toNat = x.toNat / y.toNat * y.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_udiv]; exact Nat.mod_eq_of_lt (by have := x.isLt; omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, mul, le]), mul, BitVec.toNat_umod,
    Nat.mod_def, Nat.mul_comm]

/-- The signed remainder is the dividend less the signed quotient times the divisor, which follows
from the unsigned case on the magnitudes. -/
theorem sub_sdiv_mul (x y : BitVec 64) : x - x.sdiv y * y = x.srem y := by
  have u := sub_udiv_mul
  rw [BitVec.sdiv_eq, BitVec.srem_eq]
  cases x.msb <;> cases y.msb <;> simp only
  · exact u x y
  · rw [← u x (-y)]; grind
  · rw [← u (-x) y]; grind
  · rw [← u (-x) (-y)]; grind

/-! ## Operands -/

variable {ctx : SelCtx} {base : BitVec 64} {size : Nat} {state : MachState}

/-- A flag-setting instruction runs straight and writes no register. -/
theorem Runs.flags {instr : Instr} {state : MachState} {flags : Flags}
    (plain : target.ctl instr = .plain)
    (ran : execBasic state state.pc instr = some { state with flags }) :
    Runs [instr] [] [] state { state with flags } :=
  ⟨.cons _ _ _ _ _ plain ran rfl (.nil _), ⟨⟨fun _ _ => rfl, fun _ h => h, rfl, rfl⟩,
    fun _ _ => rfl, rfl, fun _ _ => rfl⟩⟩

/-- A source brought into a register is there after its code, which writes only `scratch`. -/
theorem Runs.toReg (body : InBody target base size state) {scratch : Reg} (notSp : scratch ≠ .sp)
    {src : Src} {value : BitVec 64} (held : target.srcValue state src = some value) :
    ∃ next, Runs (toReg scratch src).code [scratch] [] state next ∧
      next.regs (toReg scratch src).reg = some value := by
  rcases src with (r | o) | imm
  · exact ⟨state, .nil (t := target) state, held⟩
  all_goals exact ⟨_, Runs.moveToReg body notSp held, by simp [A64.toReg]⟩

/-- A source naming no register code writes keeps its word, if the code keeps `sp` and memory. -/
theorem srcValue_kept {state next : MachState} {regs : List Reg}
    (writes : target.Writes regs [] state next) (sp : next.regs .sp = state.regs .sp) {src : Src}
    (apart : ∀ r, src = .loc (.reg r) → r ∉ regs) :
    target.srcValue next src = target.srcValue state src := by
  rcases src with (r | o) | imm
  · exact writes.regs r (apart r rfl)
  · simp only [SelTarget.srcValue]
    rw [spotValue_slot, spotValue_slot, sp, show next.mem = state.mem from writes.mem_eq]
  · rfl

/-- The register of a Lin operand's source is allocatable. -/
theorem operand_reg {ctx : SelCtx} {op : Lin.Operand (Loc Reg)} (ok : target.OperandOk ctx.frame op) :
    ∀ r, ctx.src op = .loc (.reg r) → r ∈ regConv.allocatable := fun r e => by
  rcases op with (r' | n) | imm <;> simp [SelCtx.src, SelCtx.spot] at e; subst e; exact ok

/-- No register of a source of a Lin operand is a scratch register or `x30`. -/
theorem operand_apart {ctx : SelCtx} {op : Lin.Operand (Loc Reg)} (ok : target.OperandOk ctx.frame op)
    {regs : List Reg} (scratch : ∀ r ∈ regs, r = .x16 ∨ r = .x17 ∨ r = .x30) :
    ∀ r, ctx.src op = .loc (.reg r) → r ∉ regs := fun r e mem => by
  rcases scratch r mem with rfl | rfl | rfl <;> exact absurd (operand_reg ok _ e) (by simp [regConv])

/-- The register that holds a Lin operand after `toReg` is not `sp` or `x17`. -/
theorem toReg_ne {ctx : SelCtx} {op : Lin.Operand (Loc Reg)} (ok : target.OperandOk ctx.frame op) :
    (toReg scratch0 (ctx.src op)).reg ≠ .sp ∧ (toReg scratch0 (ctx.src op)).reg ≠ .x17 := by
  rcases h : ctx.src op with (r | o) | imm
  · have := operand_reg ok r h
    simp only [A64.toReg]; constructor <;> (rintro rfl; simp [regConv] at this)
  all_goals simp [A64.toReg, scratch0]

/-- A Lin destination's spot may be written by a move, and its register is not `sp`. -/
theorem locOk_dst {ctx : SelCtx} {dst : Loc Reg} (ok : target.LocOk ctx.frame dst) :
    target.DstOk ctx.frame.stackBytes (ctx.spot dst) ∧ resultReg (ctx.spot dst) ≠ .sp ∧
      resultReg (ctx.spot dst) ≠ .x17 ∧ ∀ r ∈ target.spotRegs (ctx.spot dst), r ≠ .sp := by
  rcases dst with r | n
  · refine ⟨.inl ok, ?_⟩
    simp only [SelCtx.spot, resultReg, SelTarget.spotRegs, List.mem_singleton, forall_eq]
    refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; simp [SelTarget.LocOk, kit, moves, regConv] at ok)
  · have := SelTarget.dataOffset_le ctx.frame; have := ctx.frame.spill_below_data n ok
    exact ⟨show ctx.frame.spillOffset n + 8 ≤ ctx.frame.stackBytes by omega,
      by simp [SelCtx.spot, resultReg, scratch0, SelTarget.spotRegs]⟩

/-! ## The result -/

/-- **Code that ends computing a word into the destination's register, and then stores it, leaves
the word in the destination**, changing only what a pattern that writes the destination may, when
the code before writes only the destination's register and scratch registers. -/
theorem Runs.result {pc : Nat} {middle : MachState} {dst : Loc Reg}
    (body : InBody target base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame dst)
    {pre : List Instr} {regs : List Reg} (first : Runs pre regs [] state middle ∧
      ∀ r ∈ regs, r ∈ target.spotRegs (ctx.spot dst) ∨ r = .x16 ∨ r = .x17 ∨ r = .x30)
    {instr : Instr} {value : BitVec 64} (last : target.ctl instr = .plain ∧
      execBasic middle middle.pc instr = some (middle.setReg (resultReg (ctx.spot dst)) value)) :
    ∃ next, target.Straight (pre ++ instr :: finish (ctx.spot dst)) state next ∧
      target.spotValue next (ctx.spot dst) = some value ∧
      target.PatDone ctx pc base (ctx.spot dst) state next := by
  obtain ⟨dstOk, resultNotSp, -, spotNotSp⟩ := locOk_dst ok
  have bodyMiddle := body.of_writes first.1.2
    (first.1.2.regs _ fun mem => spotNotSp _ (by simpa using first.2 _ mem) rfl)
  have ran := Runs.setReg last.1 last.2 resultNotSp
  obtain ⟨next, run, stored, regs', writes, which⟩ := moveTo_runs base _ _ _
    (.loc (.reg (resultReg (ctx.spot dst)))) value
    (bodyMiddle.of_writes ran.2 ran.1.sp) dstOk (by simp [SelTarget.srcValue, SelTarget.spotValue])
  have all := (first.1.append ran).append ⟨run, writes⟩
  -- every register written is the destination's, a scratch register or `x30`
  have which : ∀ r ∈ regs ++ [resultReg (ctx.spot dst)] ++ regs',
      r ∈ target.spotRegs (ctx.spot dst) ∨ r = .x16 ∨ r = .x17 ∨ r = .x30 := by
    intro r mem
    simp only [List.mem_append, List.mem_singleton] at mem
    rcases mem with (mem | rfl) | mem
    · exact first.2 r mem
    · rcases h : ctx.spot dst <;> simp [resultReg, scratch0, SelTarget.spotRegs]
    · have := which r mem; simp [kit, moves, regConv, scratch1] at this; grind
  refine ⟨next, by simpa [finish] using all.1, stored, _, _, all.2,
    fun mem => spotNotSp _ (by simpa using which _ mem) rfl, fun r mem => ?_, fun w mem => .inl (by simpa using mem)⟩
  rcases which r mem with h | rfl | rfl | rfl <;> first | exact .inl h | simp [SelTarget.RegOk, kit, moves, regConv]

/-! ## Comparisons and addresses -/

/-- A compare of a register with a source sets the flags as their difference, writing only `x17`. -/
theorem Runs.compare (body : InBody target base size state) {lhs : Reg} {x y : BitVec 64}
    (held : state.regs lhs = some x ∧ lhs ≠ .x17) {rhs : Src} (rhsHeld : target.srcValue state rhs = some y) :
    ∃ next, Runs (compare lhs rhs) [.x17] [] state next ∧ next.flags = Flags.ofCompare x y := by
  rcases rhs with spot | value
  · obtain ⟨next, run, rhsIn⟩ := Runs.toReg body (scratch := scratch1) (by decide) rhsHeld
    have lhsKept : next.regs lhs = some x := (run.2.regs lhs (by simpa [scratch1] using held.2)).trans held.1
    exact ⟨_, (run.append (Runs.flags rfl (by simp [execBasic, lhsKept, rhsIn]; rfl))).mono
      (by simp [scratch1]) (by simp), rfl⟩
  · cases rhsHeld
    by_cases small : wordOf value < 4096
    · exact ⟨_, by simpa [A64.compare, small] using (Runs.flags (instr := .cmpImm lhs (wordOf value))
        (state := state) (flags := Flags.ofCompare x (BitVec.ofNat 64 value)) rfl
        (by simp [execBasic, held.1, ofNat_wordOf])).mono (by simp) (by simp), rfl⟩
    · exact ⟨_, by simpa [A64.compare, small] using ((Runs.movImm (dst := scratch1) (by decide) state value).append
        (Runs.flags rfl (by simp [execBasic, held.1, held.2, scratch1]; rfl))).mono (by simp [scratch1]) (by simp), rfl⟩

/-- An address operand brought into a base register other than `sp` and `x17` that holds the
address less the offset of the access, writing only `x16` and `x17`. -/
theorem Runs.address (body : InBody target base size state) {addr : Lin.Operand (Loc Reg)}
    (ok : target.OperandOk ctx.frame addr) {a : BitVec 64}
    (held : target.srcValue state (ctx.src addr) = some a) (width : Width) (offset : Nat) :
    let at_ := addressFor width (A64.toReg scratch0 (ctx.src addr)).reg offset
    ∃ next b, Runs ((A64.toReg scratch0 (ctx.src addr)).code ++ at_.code) [.x16, .x17] [] state next ∧
      next.regs at_.base = some b ∧ b + BitVec.ofNat 64 at_.offset = a + BitVec.ofNat 64 offset ∧
      at_.base ≠ .sp ∧ at_.base ≠ .x17 := by
  obtain ⟨s1, run1, addrIn⟩ := Runs.toReg body (scratch := scratch0) (by decide) held
  have ne := toReg_ne ok
  generalize A64.toReg scratch0 (ctx.src addr) = inReg at run1 addrIn ne ⊢
  simp only [addressFor]
  split
  · exact ⟨s1, a, by simpa using run1.mono (regs' := [Reg.x16, Reg.x17]) (by simp [scratch0]) (by simp), addrIn, rfl, ne⟩
  split
  · exact ⟨_, a + BitVec.ofNat 64 offset, (run1.append (Runs.setReg (instr := .addImm scratch0 inReg.reg offset)
      (value := a + BitVec.ofNat 64 offset) rfl (by simp [execBasic, addrIn]; rfl) (by decide))).mono
      (by simp [scratch0]) (by simp), by simp [scratch0]⟩
  · exact ⟨_, a + BitVec.ofNat 64 offset, (run1.append ((Runs.movImm (dst := scratch1) (by decide) s1 offset).append
      (Runs.setReg (instr := .reg .add scratch0 inReg.reg scratch1) (value := a + BitVec.ofNat 64 offset) rfl
        (by simp [execBasic, addrIn, ne.2, scratch1, RegOp.eval]; rfl) (by decide)))).mono
      (by simp [scratch0, scratch1]) (by simp), by simp [scratch0]⟩

/-! ## Binary operations -/

/-- The left operand brought into a register, after which the right operand keeps its word. -/
theorem Runs.lhsIn {lhs rhs : Lin.Operand (Loc Reg)} {x y : BitVec 64}
    (body : InBody target base ctx.frame.stackBytes state) (rhsOk : target.OperandOk ctx.frame rhs)
    (held : target.srcValue state (ctx.src lhs) = some x ∧ target.srcValue state (ctx.src rhs) = some y) :
    ∃ next, Runs (A64.toReg scratch0 (ctx.src lhs)).code [scratch0] [] state next ∧
      next.regs (A64.toReg scratch0 (ctx.src lhs)).reg = some x ∧
      InBody target base ctx.frame.stackBytes next ∧ target.srcValue next (ctx.src rhs) = some y := by
  obtain ⟨next, run, lhsIn⟩ := Runs.toReg body (scratch := scratch0) (by decide) held.1
  exact ⟨next, run, lhsIn, body.of_writes run.2 run.1.sp, by
    rw [srcValue_kept run.2 run.1.sp (operand_apart rhsOk (by simp [scratch0])), held.2]⟩

/-- **A binary operation puts its value in its destination.** A comparison sets 0 or 1 after a
compare, and the remainder is the dividend less the quotient, in `x30`, times the divisor. -/
theorem bin_runs : ∀ (ctx : SelCtx) pc base state dst op lhs rhs x y,
    target.InBody base ctx.frame.stackBytes state → target.LocOk ctx.frame dst →
    target.OperandOk ctx.frame lhs → target.OperandOk ctx.frame rhs →
    target.srcValue state (ctx.src lhs) = some x → target.srcValue state (ctx.src rhs) = some y →
    target.KeptHeld ctx pc (ctx.spot dst) state →
    (target.kit.frameConv.needsSaves (.bin dst op lhs rhs) = true →
      ctx.frame.saveSlots = target.kit.saveOrder.length) →
    ∃ steps next, steps ≤ (target.kit.bin ctx pc (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs)).length ∧
      target.CodeStepsIn (target.kit.bin ctx pc (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs))
        base.toNat base.toNat steps 0 state
        (target.kit.bin ctx pc (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs)).length next ∧
      target.regs next target.sp = some base ∧
      target.spotValue next (ctx.spot dst) = some (op.eval x y) ∧
      target.PatDone ctx pc base (ctx.spot dst) state next := by
  intro ctx pc base state dst op lhs rhs x y body ok lhsOk rhsOk xHeld yHeld _ _
  obtain ⟨s1, run1, lhsIn, body1, y1⟩ := Runs.lhsIn body rhsOk ⟨xHeld, yHeld⟩
  suffices ∃ next, target.Straight (selectBin (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs)) state next ∧
      target.spotValue next (ctx.spot dst) = some (op.eval x y) ∧
      target.PatDone ctx pc base (ctx.spot dst) state next by
    obtain ⟨next, run, value, done⟩ := this
    have steps := run.codeSteps (code := selectBin (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs))
      (start := 0) (fun i h => by simp) ⟨base, body.sp, Nat.le_refl _, Nat.le_refl _⟩
    exact ⟨(selectBin (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs)).length, next, by simp [kit],
      by simpa [kit] using steps, run.sp.trans body.sp, value, done⟩
  unfold selectBin
  split
  · rename_i regOp selected
    obtain ⟨s2, run2, rhsIn⟩ := Runs.toReg body1 (scratch := scratch1) (by decide) y1
    have lhs2 : s2.regs _ = some x := (run2.2.regs _ (by simpa [scratch1] using (toReg_ne lhsOk).2)).trans lhsIn
    have general := Runs.result (pc := pc) body ok ⟨run1.append run2, by simp [scratch0, scratch1]⟩ (value := op.eval x y)
      (instr := .reg regOp (resultReg (ctx.spot dst)) (toReg scratch0 (ctx.src lhs)).reg
        (toReg scratch1 (ctx.src rhs)).reg)
      ⟨rfl, by simp [execBasic, lhs2, rhsIn, regOpOf_eval selected]; rfl⟩
    unfold selectRegOp
    rcases hrhs : ctx.src rhs with spot | imm <;> rw [hrhs] at general
    · simpa using general
    have yImm : y = BitVec.ofNat 64 (wordOf imm) := by
      rw [hrhs] at yHeld; simpa [SelTarget.srcValue, ofNat_wordOf, eq_comm] using yHeld
    by_cases lt : wordOf imm < 4096 <;> cases regOp <;> simp only [lt, ite_true, ite_false] <;>
      first
      | simpa using general
      | simpa using Runs.result body ok ⟨run1, by simp [scratch0]⟩
          ⟨rfl, by simp [execBasic, lhsIn, ← regOpOf_eval selected, RegOp.eval, yImm]; rfl⟩
  · rename_i cond _ selected
    obtain ⟨s2, run2, flags⟩ := Runs.compare body1 ⟨lhsIn, (toReg_ne lhsOk).2⟩ y1
    obtain ⟨holds, eval, value⟩ := condOfBinOp_eval selected x y
    have eval : cond.eval s2.flags = some holds := flags ▸ eval
    simpa [selectCset] using Runs.result body ok ⟨run1.append run2, by simp [scratch0]⟩
      ⟨rfl, by simp [execBasic, eval, ← value]; rfl⟩
  · have rem : op = .urem ∨ op = .srem := by cases op <;> simp_all [regOpOf, condOfBinOp]
    have lhsIn := Runs.moveToReg body (dst := scratch0) (by decide) xHeld
    have rhsIn := Runs.moveToReg (body.of_writes lhsIn.2 lhsIn.1.sp) (dst := scratch1) (by decide)
      ((srcValue_kept lhsIn.2 lhsIn.1.sp (operand_apart rhsOk (by simp [scratch0]))).trans yHeld)
    have value : (x - (divOfRem op).eval x y * y) * (if y = 0 then 0 else 1) = op.eval x y := by
      rcases rem with rfl | rfl <;> by_cases zero : y = 0 <;>
        simp_all [divOfRem, RegOp.eval, BinOp.eval, sub_udiv_mul, sub_sdiv_mul]
    simpa [selectRem] using Runs.result body ok
      ⟨(((lhsIn.append rhsIn).append (Runs.setReg (instr := .reg (divOfRem op) .x30 scratch0 scratch1)
          (value := (divOfRem op).eval x y) rfl (by simp [execBasic, scratch0, scratch1]; rfl) (by decide))).append
        (Runs.setReg (instr := .msub scratch0 .x30 scratch1 scratch0) (value := x - (divOfRem op).eval x y * y)
          rfl (by simp [execBasic, scratch0, scratch1]; rfl) (by decide))).append
        ((Runs.flags (instr := .cmpImm scratch1 0) (flags := Flags.ofCompare y 0) rfl
          (by simp [execBasic, scratch1])).append
        (Runs.setReg (instr := .cset .x30 .ne) (value := if y = 0 then 0 else 1) rfl
          (by by_cases zero : y = 0 <;> simp [execBasic, Cond.eval, Flags.ofCompare, zero] <;> rfl)
          (by decide))), by simp [scratch0, scratch1]⟩
      ⟨rfl, by simp [execBasic, scratch0, ← value]; rfl⟩

/-- A label is not among the instructions of a source brought into a register. -/
theorem label_not_mem_toReg (scratch : Reg) (src : Src) (l : Nat) :
    Instr.label l ∉ (toReg scratch src).code := by
  rcases src with (r | o) | imm <;> simp [A64.toReg] <;> exact fun h => moveTo_plain _ _ _ h l rfl

/-- **A binary operation defines no label.** -/
theorem bin_labels : ∀ (ctx : SelCtx) pc dst op lhs rhs,
    ∀ instr ∈ target.kit.bin ctx pc dst op lhs rhs, ∀ l, target.ctl instr = .label l →
      l = ctx.freshBase + pc := by
  intro ctx pc dst op lhs rhs instr mem l isLabel
  rw [target_ctl_label] at isLabel; subst isLabel
  have notMove := fun dst src => moveTo_plain dst src (.label l)
  have notIn := label_not_mem_toReg (l := l)
  simp only [kit, selectBin] at mem
  split at mem <;> simp only [selectRegOp, selectCset, selectRem, compare, finish] at mem <;>
    (repeat' split at mem) <;> simp [A64.movImm] at mem <;> grind

/-- **The address of a frame word goes to the destination.** -/
theorem frameAddr_runs : ∀ (ctx : SelCtx) pc base state dst total code,
    target.kit.frameAddr ctx (ctx.spot dst) total = .ok code →
    target.InBody base ctx.frame.stackBytes state → target.LocOk ctx.frame dst →
    ∃ next, target.Straight code state next ∧
      target.spotValue next (ctx.spot dst) = some (BitVec.ofNat 64 (base.toNat + total)) ∧
      target.PatDone ctx pc base (ctx.spot dst) state next := by
  intro ctx pc base state dst total code selected body ok
  cases selected
  have sum : base + BitVec.ofNat 64 total = BitVec.ofNat 64 (base.toNat + total) :=
    BitVec.eq_of_toNat_eq (by simp)
  have sp : state.regs .sp = some base := body.sp
  unfold selectFrameAddr
  split
  · simpa using Runs.result body ok ⟨.nil (t := target) (regs := []) state, by simp⟩
      ⟨rfl, by simp [execBasic, sp, sum]; rfl⟩
  · simpa using Runs.result body ok
      ⟨(Runs.movImm (dst := scratch1) (by decide) state total).append
        (Runs.setReg (instr := .addImm (resultReg (ctx.spot dst)) .sp 0) (value := base) rfl
          (by simp [execBasic, scratch1, sp]; rfl) (locOk_dst ok).2.1), by
        rcases h : ctx.spot dst <;> simp [scratch1, resultReg, scratch0, SelTarget.spotRegs]⟩
      ⟨rfl, by simp [execBasic, scratch1, (locOk_dst ok).2.2.1.symm, RegOp.eval, sum]; rfl⟩

/-- **A load puts the word it reads in the destination.** -/
theorem load_runs : ∀ (ctx : SelCtx) pc base state dst width addr offset code a value,
    target.kit.load ctx (ctx.spot dst) width (ctx.src addr) offset = .ok code →
    target.InBody base ctx.frame.stackBytes state → target.LocOk ctx.frame dst →
    target.OperandOk ctx.frame addr → target.srcValue state (ctx.src addr) = some a →
    loadWord 64 (target.mem state) width.bytes (effectiveAddr a offset) = some value →
    ∃ next, target.Straight code state next ∧ target.spotValue next (ctx.spot dst) = some value ∧
      target.PatDone ctx pc base (ctx.spot dst) state next := by
  intro ctx pc base state dst width addr offset code a value selected body ok addrOk held loaded
  cases selected
  obtain ⟨s2, b, run2, bHeld, sum, notSp, -⟩ := Runs.address body addrOk held width offset
  simp only [← show s2.mem = state.mem from run2.2.mem_eq, effectiveAddr] at loaded; simp at loaded
  simpa [selectLoad] using Runs.result (pc := pc) (value := value)
    (instr := .ldr width (resultReg (ctx.spot dst))
      (addressFor width (toReg scratch0 (ctx.src addr)).reg offset).base
      (addressFor width (toReg scratch0 (ctx.src addr)).reg offset).offset) body ok
    ⟨run2, by simp⟩ ⟨rfl, by simp [execBasic, MachState.load, MachState.addr_reg notSp bHeld, sum, loaded]; rfl⟩

/-- **A store writes the memory as Lin's store does**, and changes only scratch registers. -/
theorem store_runs : ∀ (ctx : SelCtx) base state width addr offset src code a value mem,
    target.kit.store ctx width (ctx.src addr) offset (ctx.src src) = .ok code →
    target.InBody base ctx.frame.stackBytes state →
    target.OperandOk ctx.frame addr → target.OperandOk ctx.frame src →
    target.srcValue state (ctx.src addr) = some a → target.srcValue state (ctx.src src) = some value →
    storeWord (target.mem state) width.bytes (effectiveAddr a offset) value = some mem →
    ∃ next, target.Straight code state next ∧ target.mem next = mem ∧
      (∀ a, target.undef next a = false) ∧
      ∃ regs, target.RegWrites regs state next ∧ ∀ r ∈ regs, r ∈ target.kit.conv.scratch := by
  intro ctx base state width addr offset src code a value mem selected body addrOk srcOk held
    srcHeld stored
  cases selected
  -- the address to a base register, then the source to a register
  obtain ⟨s2, b, run2, bHeld, sum, notSp, notX17⟩ := Runs.address body addrOk held width offset
  obtain ⟨s3, run3, srcIn⟩ := Runs.toReg (body.of_writes run2.2 run2.1.sp) (scratch := scratch1)
    (by decide) ((srcValue_kept run2.2 run2.1.sp (operand_apart srcOk (by simp))).trans srcHeld)
  have run123 := run2.append run3
  have b3 : s3.regs _ = some b := (run3.2.regs _ (by simpa [scratch1] using notX17)).trans bHeld
  have mem3 : s3.mem = state.mem := run123.2.mem_eq
  -- the store
  refine ⟨{ s3 with mem }, ?_, rfl, fun _ => rfl, _, ⟨run123.2.regs, run123.2.defRegs, run123.2.world,
    run123.2.exitStatus⟩, by simp [kit, moves, regConv, scratch0, scratch1]⟩
  simp [effectiveAddr] at stored
  simpa [selectStore] using run123.1.append (.cons _ _ _ { s3 with mem } _ rfl
    (by simp [execBasic, MachState.store, MachState.addr_reg notSp b3, sum, mem3, srcIn, stored]) rfl (.nil _))

/-- **A conditional jump on a register or frame word ends in a branch taken when it is nonzero.** -/
theorem jnz_runs : ∀ (ctx : SelCtx) base state loc l value,
    target.InBody base ctx.frame.stackBytes state → target.LocOk ctx.frame loc →
    target.spotValue state (ctx.spot loc) = some value →
    ∃ pre branch holds next, target.kit.jnz (.loc (ctx.spot loc)) l = pre ++ [branch] ∧
      target.ctl branch = .branch holds l ∧ target.Straight pre state next ∧
      holds next = some (value != 0) ∧
      ∃ regs, target.Writes regs [] state next ∧ ∀ r ∈ regs, r ∈ target.kit.conv.scratch := by
  intro ctx base state loc l value body ok held
  obtain ⟨s1, run1, condIn⟩ := Runs.toReg body (scratch := scratch0) (src := .loc (ctx.spot loc)) (by decide) held
  have run := run1.append (Runs.flags (instr := .cmpImm (toReg scratch0 (.loc (ctx.spot loc))).reg 0)
    (flags := Flags.ofCompare value 0) rfl (by simp [execBasic, condIn]))
  exact ⟨_, .bcond .ne l, _, _, by simp [kit], rfl, run.1, by simp [Cond.eval, Flags.ofCompare, bne],
    _, run.2, by simp [kit, moves, regConv, scratch0]⟩

/-- **A comparison and jump ends in a branch taken when the comparison holds.** -/
theorem jcmp_runs : ∀ (ctx : SelCtx) base state cmp lhs rhs l x y,
    target.InBody base ctx.frame.stackBytes state →
    target.OperandOk ctx.frame lhs → target.OperandOk ctx.frame rhs →
    target.srcValue state (ctx.src lhs) = some x → target.srcValue state (ctx.src rhs) = some y →
    ∃ pre branch holds next, target.kit.jcmp cmp (ctx.src lhs) (ctx.src rhs) l = pre ++ [branch] ∧
      target.ctl branch = .branch holds l ∧ target.Straight pre state next ∧
      holds next = some (cmp.eval x y) ∧
      ∃ regs, target.Writes regs [] state next ∧ ∀ r ∈ regs, r ∈ target.kit.conv.scratch := by
  intro ctx base state cmp lhs rhs l x y body lhsOk rhsOk xHeld yHeld
  obtain ⟨s1, run1, lhsIn, body1, y1⟩ := Runs.lhsIn body rhsOk ⟨xHeld, yHeld⟩
  obtain ⟨s2, run2, flags⟩ := Runs.compare body1 ⟨lhsIn, (toReg_ne lhsOk).2⟩ y1
  exact ⟨_, .bcond (condOfCmp cmp) l, _, s2, by simp [kit], rfl, (run1.append run2).1,
    by simp [flags, condOfCmp_eval], _, (run1.append run2).2, by simp [kit, moves, regConv, scratch0]⟩

end Millipede.A64
