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

namespace Millipede.A64

open Millipede.Backend
open Millipede.Backend.SelTarget (InBody)
open Millipede.Lin (Loc)
open Millipede.Flat (BinOp Width)

/-! ## Words and conditions -/

/-- An immediate as a word is the immediate modulo `2^64`. -/
private theorem ofNat_wordOf (value : Nat) : BitVec.ofNat 64 (wordOf value) = BitVec.ofNat 64 value :=
  BitVec.eq_of_toNat_eq (by simp [wordOf])

/-- A register operation computes the Lin operation it is selected for. -/
private theorem regOpOf_eval {op : BinOp} {regOp : RegOp} (selected : regOpOf op = some regOp)
    (x y : BitVec 64) : regOp.eval x y = op.eval x y := by cases op <;> cases selected <;> rfl

private theorem sub_beq_zero (x y : BitVec 64) : (x - y == 0) = (x == y) :=
  Bool.eq_iff_iff.mpr (by simp [BitVec.sub_eq_iff_eq_add])

/-- The condition of a Lin comparison holds after a compare exactly when the comparison does. -/
private theorem condOfCmp_eval (cmp : Lin.Cmp) (x y : BitVec 64) :
    (condOfCmp cmp).eval (Flags.ofCompare x y) = some (cmp.eval x y) := by
  have inj := @BitVec.toNat_inj 64 x y
  cases cmp <;>
    simp only [condOfCmp, Cond.eval, Flags.ofCompare, Lin.Cmp.eval, Option.pure_def,
      Option.bind_eq_bind, Option.bind_some, Option.some.injEq, sub_beq_zero, bne] <;>
    (apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, ← inj]; try omega)

/-- The difference of two words whose top bits agree is negative exactly when the first is below
the second. -/
private theorem msb_sub_of_msb_eq (x y : BitVec 64) (h : x.msb = y.msb) : (x - y).msb = x.ult y := by
  have := x.isLt; have := y.isLt
  simp only [BitVec.msb_eq_decide, BitVec.toNat_sub, BitVec.ult, decide_eq_decide] at h ⊢; omega

/-- After a compare, `lt`, which reads N ≠ V, holds exactly when the first word is below the
second as signed integers. -/
private theorem lt_ofCompare (x y : BitVec 64) : Cond.lt.eval (Flags.ofCompare x y) = some (x.slt y) := by
  simp only [Cond.eval, Flags.ofCompare, BitVec.slt_eq_ult]
  by_cases h : x.msb = y.msb
  · simp [h, msb_sub_of_msb_eq x y h]
  · rw [BitVec.ult_eq_msb_of_msb_neq h]
    cases hx : x.msb <;> cases hy : y.msb <;> cases (x - y).msb <;> simp_all

/-- After a compare, `le` holds exactly when the first word is at most the second as signed
integers: `lt`, or a zero difference. -/
private theorem le_ofCompare (x y : BitVec 64) : Cond.le.eval (Flags.ofCompare x y) = some (x.sle y) := by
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
    rw [BitVec.toNat_mul, BitVec.toNat_udiv];
    exact
      Nat.mod_eq_of_lt
        (by
          have := x.isLt; have := Nat.div_mul_le_self x.toNat y.toNat; omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, mul, Nat.div_mul_le_self]), mul,
    BitVec.toNat_umod, Nat.mod_def, Nat.mul_comm]

/-- The signed remainder is the dividend less the signed quotient times the divisor. -/
private theorem sub_sdiv_mul (x y : BitVec 64) : x - x.sdiv y * y = x.srem y := by
  have u (a b : BitVec 64) : a - a.udiv b * b = a % b := sub_udiv_mul a b
  rw [BitVec.sdiv_eq, BitVec.srem_eq]; cases x.msb <;> cases y.msb <;> simp only
  · exact u x y
  · rw [BitVec.neg_mul, ← BitVec.mul_neg, u]
  · rw [BitVec.neg_mul, BitVec.sub_neg, ← u (-x) y, BitVec.neg_sub, BitVec.neg_neg]
  · rw [BitVec.sub_eq_add_neg, ← BitVec.mul_neg, ← u (-x) (-y), BitVec.neg_sub, BitVec.neg_neg]

/-! ## Operands -/

variable {ctx : SelCtx} {base : BitVec 64} {size : Nat} {state : MachState}

/-- A flag-setting instruction runs straight and writes no register. -/
public theorem Runs.flags {instr : Instr} {state : MachState} {flags : Flags}
    (plain : target.ctl instr = .plain)
    (ran : execBasic state state.pc instr = some { state with flags }) :
    Runs [instr] [] [] state { state with flags } :=
  ⟨.cons _ _ _ _ _ plain ran rfl (.nil _),
    ⟨⟨fun _ _ => rfl, fun _ h => h, rfl, rfl⟩, fun _ _ => rfl, rfl, fun _ _ => rfl⟩⟩

/-- Append a flag-setting instruction to a straight run. -/
private theorem Runs.then_flags {pre : List Instr} {regs : List Reg} {mid : MachState}
    (run : Runs pre regs [] state mid) {instr : Instr} {flags : Flags}
    (plain : target.ctl instr = .plain)
    (ran : execBasic mid mid.pc instr = some { mid with flags }) :
    Runs (pre ++ [instr]) regs [] state { mid with flags } := by
  simpa using run.append (Runs.flags plain ran)

/-- A source brought into a register is there after its code, which writes only `scratch`. -/
public theorem Runs.toReg (body : InBody target base size state) {scratch : Reg} (notSp : scratch ≠ .sp)
    {src : Src} {value : BitVec 64} (held : target.srcValue state src = some value) :
    ∃ next,
      Runs (toReg scratch src).code [scratch] [] state next ∧
        next.regs (toReg scratch src).reg = some value := by
  rcases src with (r | o) | imm; · exact ⟨state, .nil (t := target) state, held⟩
  all_goals exact ⟨_, Runs.moveToReg body notSp held, by simp [A64.toReg]⟩

/-- A source naming no register code writes keeps its word, if the code keeps `sp` and memory. -/
public theorem srcValue_kept {state next : MachState} {regs : List Reg}
    (writes : target.Writes regs [] state next) (sp : next.regs .sp = state.regs .sp) {src : Src}
    (apart : ∀ r, src = .loc (.reg r) → r ∉ regs) :
    target.srcValue next src = target.srcValue state src := by
  rcases src with (r | o) | imm
  · exact writes.regs r (apart r rfl)
  · simp only [SelTarget.srcValue];
    rw [spotValue_slot, spotValue_slot, sp, show next.mem = state.mem from writes.mem_eq]
  · rfl

/-- The register of a Lin operand's source is allocatable. -/
private theorem operand_reg {ctx : SelCtx} {op : Lin.Operand (Loc Reg)}
    (ok : target.OperandOk ctx.frame op) :
    ∀ r, ctx.src op = .loc (.reg r) → r ∈ regConv.allocatable := fun r e => by
  rcases op with (r' | n) | imm <;> simp [SelCtx.src, SelCtx.spot] at e; subst e; exact ok

/-- No register of a source of a Lin operand is a scratch register or `x30`. -/
public theorem operand_apart {ctx : SelCtx} {op : Lin.Operand (Loc Reg)}
    (ok : target.OperandOk ctx.frame op) {regs : List Reg}
    (scratch : ∀ r ∈ regs, r = .x16 ∨ r = .x17 ∨ r = .x30) :
    ∀ r, ctx.src op = .loc (.reg r) → r ∉ regs := fun r e mem => by
  rcases scratch r mem with rfl | rfl | rfl <;>
    exact absurd (operand_reg ok _ e) (by simp [regConv])

/-- Bringing an operand into `scratch` never yields a non-allocatable register other than `scratch`. -/
public theorem toReg_ne_of {ctx : SelCtx} {op : Lin.Operand (Loc Reg)} (ok : target.OperandOk ctx.frame op)
    {scratch r : Reg} (notAlloc : r ∉ regConv.allocatable) (ne : scratch ≠ r) :
    (A64.toReg scratch (ctx.src op)).reg ≠ r := by
  rcases h : ctx.src op with (r' | o) | imm
  · simp only [A64.toReg]; rintro rfl; exact notAlloc (operand_reg ok r' h)
  all_goals simp [A64.toReg, ne]

/-- The register that holds a Lin operand after `toReg` is not `sp` or `x17`. -/
public theorem toReg_ne {ctx : SelCtx} {op : Lin.Operand (Loc Reg)} (ok : target.OperandOk ctx.frame op) :
    (toReg scratch0 (ctx.src op)).reg ≠ .sp ∧ (toReg scratch0 (ctx.src op)).reg ≠ .x17 :=
  ⟨toReg_ne_of ok (by decide) (by decide), toReg_ne_of ok (by decide) (by decide)⟩

/-- A Lin destination's spot may be written by a move, and its register is not `sp`. -/
private theorem locOk_dst {ctx : SelCtx} {dst : Loc Reg} (ok : target.LocOk ctx.frame dst) :
    target.DstOk ctx.frame.stackBytes (ctx.spot dst) ∧
      resultReg (ctx.spot dst) ≠ .sp ∧
      resultReg (ctx.spot dst) ≠ .x17 ∧ ∀ r ∈ target.spotRegs (ctx.spot dst), r ≠ .sp := by
  rcases dst with r | n
  · simp only [SelCtx.spot, resultReg, SelTarget.spotRegs, List.mem_singleton, forall_eq]
    exact
      ⟨.inl ok, by
        rintro rfl; simp [SelTarget.LocOk, kit, moves, regConv] at ok, by
        rintro rfl; simp [SelTarget.LocOk, kit, moves, regConv] at ok, by
        rintro rfl; simp [SelTarget.LocOk, kit, moves, regConv] at ok⟩
  · have := SelTarget.dataOffset_le ctx.frame; have := ctx.frame.spill_below_data n ok
    have hstack : ctx.frame.bodyBytes + 16 ≤ ctx.frame.stackBytes := by
      simp [Backend.Frame.stackBytes, Backend.Frame.rbpOffset]
    exact
      ⟨show ctx.frame.spillOffset n + 8 ≤ ctx.frame.stackBytes by omega, by
        simp [SelCtx.spot, resultReg, scratch0, SelTarget.spotRegs]⟩

/-! ## The result -/

/-- **Code that ends computing a word into the destination's register, and then stores it, leaves
the word in the destination.** -/
public theorem Runs.result {pc : Nat} {middle : MachState} {dst : Loc Reg}
    (body : InBody target base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame dst)
    {pre : List Instr} {regs : List Reg}
    (first :
      Runs pre regs [] state middle ∧
        ∀ r ∈ regs, r ∈ target.spotRegs (ctx.spot dst) ∨ r = .x16 ∨ r = .x17 ∨ r = .x30)
    {instr : Instr} {value : BitVec 64}
    (last :
      target.ctl instr = .plain ∧
        execBasic middle middle.pc instr = some (middle.setReg (resultReg (ctx.spot dst)) value)) :
    ∃ next,
      target.Straight (pre ++ instr :: finish (ctx.spot dst)) state next ∧
        target.spotValue next (ctx.spot dst) = some value ∧
        target.PatDone ctx pc base (ctx.spot dst) state next := by
  obtain ⟨dstOk, resultNotSp, -, spotNotSp⟩ := locOk_dst ok
  have ran := Runs.setReg last.1 last.2 resultNotSp
  obtain ⟨next, run, stored, regs', writes, which⟩ :=
    moveTo_runs base _ _ _ (.loc (.reg (resultReg (ctx.spot dst)))) value
      ((body.of_writes first.1.2
            (first.1.2.regs _ fun m => spotNotSp _ (by simpa using first.2 _ m) rfl)).of_writes
        ran.2 ran.1.sp)
      dstOk (by simp [SelTarget.srcValue, SelTarget.spotValue])
  have all := (first.1.append ran).append ⟨run, writes⟩
  have okRegs :
    ∀ r ∈ regs ++ [resultReg (ctx.spot dst)] ++ regs',
      r ∈ target.spotRegs (ctx.spot dst) ∨ r = .x16 ∨ r = .x17 ∨ r = .x30 :=
    fun r m => by
    simp only [List.mem_append, List.mem_singleton] at m; rcases m with (m | rfl) | m
    · exact first.2 r m
    · rcases ctx.spot dst <;> simp [resultReg, scratch0, SelTarget.spotRegs]
    · rcases which r m with h | ⟨rfl, -⟩ | ⟨h, -⟩
      · exact .inl h
      · simp [kit, moves, scratch1]
      · rcases (by simpa [kit, moves, regConv] using h : r = .x16 ∨ r = .x17) with rfl | rfl <;>
          simp
  refine
    ⟨next, by simpa [finish] using all.1, stored, _, _, all.2, fun m =>
      spotNotSp _ (by simpa using okRegs _ m) rfl, fun r m => by
      rcases okRegs r m with h | rfl | rfl | rfl <;>
        first
        | exact .inl h
        | simp [SelTarget.RegOk, kit, moves, regConv],
      fun _ m => .inl (by simpa using m)⟩

/-! ## Comparisons, addresses, loads and stores -/

/-- A compare of a register with a source sets the flags as their difference, writing only `x17`. -/
private theorem Runs.compare (body : InBody target base size state) {lhs : Reg} {x y : BitVec 64}
    (held : state.regs lhs = some x ∧ lhs ≠ .x17) {rhs : Src}
    (rhsHeld : target.srcValue state rhs = some y) :
    ∃ next, Runs (compare lhs rhs) [.x17] [] state next ∧ next.flags = Flags.ofCompare x y := by
  rcases rhs with spot | value
  · obtain ⟨next, run, rhsIn⟩ := Runs.toReg body (scratch := scratch1) (by decide) rhsHeld
    exact
      ⟨_,
        (run.then_flags rfl
              (by
                simp [execBasic,
                  show next.regs lhs = some x from
                      (run.2.regs lhs (by simpa [scratch1] using held.2)).trans held.1,
                  rhsIn];
                rfl)).mono
          (by simp [scratch1]) (by simp),
        rfl⟩
  · cases rhsHeld; by_cases small : wordOf value < 4096
    · exact
        ⟨_, by
          simpa [A64.compare, small] using
            (Runs.flags (instr := .cmpImm lhs (wordOf value)) (flags :=
                  Flags.ofCompare x (BitVec.ofNat 64 value)) rfl
                  (by simp [execBasic, held.1, ofNat_wordOf])).mono
              (by simp) (by simp),
          rfl⟩
    · exact
        ⟨_, by
          simpa [A64.compare, small] using
            ((Runs.movImm (dst := scratch1) (by decide) state value).then_flags (flags :=
                  Flags.ofCompare x (BitVec.ofNat 64 value)) rfl
                  (by simp [execBasic, held.1, held.2, scratch1])).mono
              (by simp [scratch1]) (by simp),
          rfl⟩

/-- An address in a register other than `sp` and `x17` brought into a base register. -/
public theorem addressAt_runs {r : Reg} {a : BitVec 64} (held : state.regs r = some a)
    (ne : r ≠ .sp ∧ r ≠ .x17) (width : Width) (offset : Nat) :
    let at_ := addressFor width r offset
    ∃ next b,
      Runs at_.code [.x16, .x17] [] state next ∧
        next.regs at_.base = some b ∧
        b + BitVec.ofNat 64 at_.offset = a + BitVec.ofNat 64 offset ∧
        at_.base ≠ .sp ∧ at_.base ≠ .x17 := by
  simp only [addressFor]; split
  · exact ⟨state, a, SelTarget.Runs.nil (t := target) state, held, rfl, ne⟩
  split
  · exact
      ⟨_, a + BitVec.ofNat 64 offset,
        (Runs.setReg (instr := .addImm scratch0 r offset) (value := a + BitVec.ofNat 64 offset) rfl
              (by
                simp [execBasic, held]; rfl)
              (by decide)).mono
          (by simp [scratch0]) (by simp),
        by simp [scratch0]⟩
  · exact
      ⟨_, a + BitVec.ofNat 64 offset,
        ((Runs.movImm (dst := scratch1) (by decide) state offset).then_setReg (instr :=
              .reg .add scratch0 r scratch1) (value := a + BitVec.ofNat 64 offset) rfl
              (by
                simp [execBasic, ne.2, scratch1, held, RegOp.eval]; rfl)
              (by decide)).mono
          (by simp [scratch0, scratch1]) (by simp),
        by simp [scratch0]⟩

/-- An address operand brought into a base register other than `sp` and `x17`. -/
private theorem Runs.address (body : InBody target base size state) {addr : Lin.Operand (Loc Reg)}
    (ok : target.OperandOk ctx.frame addr) {a : BitVec 64}
    (held : target.srcValue state (ctx.src addr) = some a) (width : Width) (offset : Nat) :
    let at_ := addressFor width (A64.toReg scratch0 (ctx.src addr)).reg offset
    ∃ next b,
      Runs ((A64.toReg scratch0 (ctx.src addr)).code ++ at_.code) [.x16, .x17] [] state next ∧
        next.regs at_.base = some b ∧
        b + BitVec.ofNat 64 at_.offset = a + BitVec.ofNat 64 offset ∧
        at_.base ≠ .sp ∧ at_.base ≠ .x17 := by
  obtain ⟨_, run1, addrIn⟩ := Runs.toReg body (scratch := scratch0) (by decide) held
  obtain ⟨_, b, run2, bHeld, eq, ne'⟩ := addressAt_runs addrIn (toReg_ne ok) width offset
  exact ⟨_, b, (run1.append run2).mono (by simp [scratch0]) (by simp), bHeld, eq, ne'⟩

/-- Finish a store pattern after running `pre` and executing one store instruction. -/
public theorem Runs.finishStore {pre : List Instr} {instr : Instr} {regs : List Reg}
    {state mid : MachState} {addr : Nat} {width : Width} {value : BitVec 64} {mem : Memory}
    (run : Runs pre regs [] state mid) (scratch : ∀ r ∈ regs, r ∈ target.kit.conv.scratch)
    (plain : target.ctl instr = .plain)
    (stored : storeWord state.mem width.bytes addr value = some mem)
    (ran : execBasic mid mid.pc instr = some { mid with mem }) :
    ∃ next,
      target.Straight (pre ++ [instr]) state next ∧
        target.mem next = mem ∧
        (∀ a, target.undef next a = false) ∧
        ∃ regs, target.RegWrites regs state next ∧ ∀ r ∈ regs, r ∈ target.kit.conv.scratch := by
  have all :=
    run.append
      (Runs.store plain (by cases width <;> decide)
        ((show mid.mem = state.mem from run.2.mem_eq) ▸ stored) ran)
  exact ⟨_, all.1, rfl, fun _ => rfl, _, all.2.toRegWrites, by simpa using scratch⟩

/-! ## Binary operations -/

/-- The left operand brought into a register, after which the right operand keeps its word. -/
private theorem Runs.lhsIn {lhs rhs : Lin.Operand (Loc Reg)} {x y : BitVec 64}
    (body : InBody target base ctx.frame.stackBytes state) (rhsOk : target.OperandOk ctx.frame rhs)
    (held :
      target.srcValue state (ctx.src lhs) = some x ∧ target.srcValue state (ctx.src rhs) = some y) :
    ∃ next,
      Runs (A64.toReg scratch0 (ctx.src lhs)).code [scratch0] [] state next ∧
        next.regs (A64.toReg scratch0 (ctx.src lhs)).reg = some x ∧
        InBody target base ctx.frame.stackBytes next ∧
        target.srcValue next (ctx.src rhs) = some y := by
  obtain ⟨next, run, lhsIn⟩ := Runs.toReg body (scratch := scratch0) (by decide) held.1
  exact
    ⟨next, run, lhsIn, body.of_writes run.2 run.1.sp,
      (srcValue_kept run.2 run.1.sp (operand_apart rhsOk (by simp [scratch0]))).trans held.2⟩

private theorem smallImm_val {state : MachState} {src : Src} {imm : Nat} {y : BitVec 64}
    (h :
      (match src with
        | .imm v => if wordOf v < 4096 then some (wordOf v) else none
        | _ => none) =
        some imm)
    (held : target.srcValue state src = some y) : y = BitVec.ofNat 64 imm := by
  rcases src with _ | v; · cases h
  by_cases lt : wordOf v < 4096 <;> simp [lt] at h; subst h;
  simpa [SelTarget.srcValue, ofNat_wordOf] using held.symm

/-- **A binary operation puts its value in its destination.** A comparison sets 0 or 1 after a
compare, and the remainder is the dividend less the quotient, in `x30`, times the divisor. -/
public theorem bin_runs :
    ∀ (ctx : SelCtx) pc base state dst op lhs rhs x y,
      target.InBody base ctx.frame.stackBytes state →
        target.LocOk ctx.frame dst →
        target.OperandOk ctx.frame lhs →
        target.OperandOk ctx.frame rhs →
        target.srcValue state (ctx.src lhs) = some x →
        target.srcValue state (ctx.src rhs) = some y →
        target.KeptHeld ctx pc (ctx.spot dst) state →
        (target.kit.frameConv.needsSaves (.bin dst op lhs rhs) = true →
          ctx.frame.saveSlots = target.kit.saveOrder.length) →
        ∃ steps next,
          steps ≤ (target.kit.bin ctx pc (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs)).length ∧
            target.CodeStepsIn (target.kit.bin ctx pc (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs))
              base.toNat base.toNat steps 0 state
              (target.kit.bin ctx pc (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs)).length next ∧
            target.regs next target.sp = some base ∧
            target.spotValue next (ctx.spot dst) = some (op.eval x y) ∧
            target.PatDone ctx pc base (ctx.spot dst) state next := by
  intro ctx pc base state dst op lhs rhs x y body ok lhsOk rhsOk xHeld yHeld _ _
  obtain ⟨s1, run1, lhsIn, body1, y1⟩ := Runs.lhsIn body rhsOk ⟨xHeld, yHeld⟩
  suffices
    ∃ next,
      target.Straight (selectBin (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs)) state next ∧
        target.spotValue next (ctx.spot dst) = some (op.eval x y) ∧
        target.PatDone ctx pc base (ctx.spot dst) state next
    by
    obtain ⟨next, run, value, done⟩ := this
    have steps :=
      run.codeSteps (code := selectBin (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs)) (start := 0)
        (fun _ _ => by simp) ⟨base, body.sp, Nat.le_refl _, Nat.le_refl _⟩
    refine ⟨_, next, ?_, by simpa [kit] using steps, run.sp.trans body.sp, value, done⟩; simp [kit]
  unfold selectBin; split
  · rename_i regOp selected; unfold selectRegOp; dsimp only; split
    case h_3 =>
      obtain ⟨s2, run2, rhsIn⟩ := Runs.toReg body1 (scratch := scratch1) (by decide) y1
      simpa [List.append_assoc] using
        Runs.result (pc := pc) body ok ⟨run1.append run2, by simp [scratch0, scratch1]⟩ (value :=
          op.eval x y)
          ⟨rfl, by
            simp [execBasic,
              show s2.regs _ = some x from
                  (run2.2.regs _ (by simpa [scratch1] using (toReg_ne lhsOk).2)).trans lhsIn,
              rhsIn, regOpOf_eval selected];
            rfl⟩
    all_goals
      simpa [List.append_assoc] using
        Runs.result body ok ⟨run1, by simp [scratch0]⟩
          ⟨rfl, by
            simp [execBasic, lhsIn, ← regOpOf_eval selected, RegOp.eval, smallImm_val ‹_› yHeld];
            rfl⟩
  · rename_i cond _ selected;
    obtain ⟨_, run2, flags⟩ := Runs.compare body1 ⟨lhsIn, (toReg_ne lhsOk).2⟩ y1
    obtain ⟨holds, eval, value⟩ := condOfBinOp_eval selected x y
    simpa [selectCset] using
      Runs.result body ok ⟨run1.append run2, by simp [scratch0]⟩
        ⟨rfl, by
          simp [execBasic, flags ▸ eval, ← value]; rfl⟩
  · rename_i hreg hcond
    have lhsIn := Runs.moveToReg body (dst := scratch0) (by decide) xHeld
    have rhsIn :=
      Runs.moveToReg (body.of_writes lhsIn.2 lhsIn.1.sp) (dst := scratch1) (by decide)
        ((srcValue_kept lhsIn.2 lhsIn.1.sp (operand_apart rhsOk (by simp [scratch0]))).trans yHeld)
    by_cases hrol : op = .rol32
    · subst hrol
      let m32 : BitVec 64 := BitVec.ofNat 64 (2 ^ 32 - 1)
      let x32 : BitVec 64 := x &&& m32
      let k : BitVec 64 := y &&& BitVec.ofNat 64 31
      let nk : BitVec 64 := BitVec.ofNat 64 32 - k
      have hk : k.toNat = y.toNat % 32 := by
        simp only [k, BitVec.toNat_and, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by decide), show (31 : Nat) = 2 ^ 5 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]
      have hnk : nk.toNat = 32 - y.toNat % 32 := by
        have hkl : k.toNat < 32 := by
          rw [hk]; exact Nat.mod_lt _ (by decide)
        simp only [nk, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      have value :
        (((x32 <<< (k.toNat % 64)) ||| (x32 >>> (nk.toNat % 64))) &&& m32) =
          BinOp.eval .rol32 x y := by
        have hkl : k.toNat < 32 := by
          rw [hk]; exact Nat.mod_lt _ (by decide)
        have hk64 : k.toNat % 64 = y.toNat % 32 := by omega
        have hnk64 : nk.toNat % 64 = 32 - y.toNat % 32 := by omega
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, hk64, hnk64, x32, m32, BinOp.eval,
          Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
          hi, Nat.testBit_two_pow_sub_one]
        dsimp only [BitVec.getLsbD]
        by_cases hi32 : i < 32
        · by_cases hik : y.toNat % 32 ≤ i
          · simp [hi32, hik, show ¬(i < y.toNat % 32) by omega,
              show ¬(32 - y.toNat % 32 + i < 32) by omega, show i - y.toNat % 32 < 32 by omega,
              show i - y.toNat % 32 < 64 by omega]
          · simp [hi32, hik, show i < y.toNat % 32 by omega,
              show i + (32 - y.toNat % 32) < 32 by omega,
              show i + (32 - y.toNat % 32) < 64 by omega, Nat.add_comm (32 - y.toNat % 32) i]
        · simp [hi32, show ¬(32 - y.toNat % 32 + i < 32) by omega]
      have hmask :
        (BitVec.ofNat 64 0xffff &&& ~~~wideMask 1) ||| BitVec.ofNat 64 (0xffff * 2 ^ 16) = m32 := by
        decide
      have r :=
        Runs.then_setReg
          (Runs.then_setReg
            (Runs.then_setReg
              (Runs.then_setReg
                (Runs.then_setReg
                  (Runs.then_setReg
                    (Runs.then_setReg
                      (Runs.then_setReg
                        (Runs.then_setReg
                          (Runs.then_setReg
                            (Runs.then_setReg
                              (Runs.then_setReg (lhsIn.append rhsIn) (instr := .movz .x30 0xffff 0)
                                (r := .x30) (value := BitVec.ofNat 64 0xffff) rfl
                                (by
                                  simp [execBasic]; rfl)
                                (by decide))
                              (instr := .movk .x30 0xffff 1) (r := .x30) (value := m32) rfl
                              (by
                                simp [execBasic, hmask]; rfl)
                              (by decide))
                            (instr := .reg .and scratch0 scratch0 .x30) (r := scratch0) (value :=
                            x32) rfl
                            (by
                              simp [execBasic, scratch0, scratch1, RegOp.eval]; rfl)
                            (by decide))
                          (instr := .movz .x30 31 0) (r := .x30) (value := BitVec.ofNat 64 31) rfl
                          (by
                            simp [execBasic]; rfl)
                          (by decide))
                        (instr := .reg .and scratch1 scratch1 .x30) (r := scratch1) (value := k) rfl
                        (by
                          simp [execBasic, scratch0, scratch1, RegOp.eval]; rfl)
                        (by decide))
                      (instr := .movz .x30 32 0) (r := .x30) (value := BitVec.ofNat 64 32) rfl
                      (by
                        simp [execBasic]; rfl)
                      (by decide))
                    (instr := .reg .sub .x30 .x30 scratch1) (r := .x30) (value := nk) rfl
                    (by
                      simp [execBasic, scratch0, scratch1, RegOp.eval]; rfl)
                    (by decide))
                  (instr := .reg .lsrv .x30 scratch0 .x30) (r := .x30) (value :=
                  x32 >>> (nk.toNat % 64)) rfl
                  (by
                    simp [execBasic, scratch0, scratch1, RegOp.eval]; rfl)
                  (by decide))
                (instr := .reg .lslv scratch0 scratch0 scratch1) (r := scratch0) (value :=
                x32 <<< (k.toNat % 64)) rfl
                (by
                  simp [execBasic, scratch0, scratch1, RegOp.eval]; rfl)
                (by decide))
              (instr := .reg .orr scratch0 scratch0 .x30) (r := scratch0) (value :=
              (x32 <<< (k.toNat % 64)) ||| (x32 >>> (nk.toNat % 64))) rfl
              (by
                simp [execBasic, scratch0, scratch1, RegOp.eval]; rfl)
              (by decide))
            (instr := .movz .x30 0xffff 0) (r := .x30) (value := BitVec.ofNat 64 0xffff) rfl
            (by
              simp [execBasic]; rfl)
            (by decide))
          (instr := .movk .x30 0xffff 1) (r := .x30) (value := m32) rfl
          (by
            simp [execBasic, hmask]; rfl)
          (by decide)
      simpa [selectRol32, List.append_assoc] using
        Runs.result body ok ⟨r, by simp [scratch0, scratch1]⟩
          ⟨rfl, by
            simp [execBasic, scratch0, RegOp.eval, ← value]; rfl⟩
    · have value : (x - (divOfRem op).eval x y * y) * (if y = 0 then 0 else 1) = op.eval x y := by
        simp only [regOpOf, condOfBinOp] at hreg hcond
        rcases
            (by
              cases op <;>
                first
                | exact .inl rfl
                | exact .inr rfl
                | simp_all :
              op = .urem ∨ op = .srem) with
            rfl | rfl <;>
          by_cases zero : y = 0 <;>
          simp_all [divOfRem, RegOp.eval, BinOp.eval, sub_udiv_mul, sub_sdiv_mul]
      have r :=
        Runs.then_setReg (lhsIn.append rhsIn) (instr := .reg (divOfRem op) .x30 scratch0 scratch1)
                (r := .x30) (value := (divOfRem op).eval x y) rfl
                (by
                  simp [execBasic, scratch0, scratch1]; rfl)
                (by decide) |>.then_setReg
              (instr := .msub scratch0 .x30 scratch1 scratch0) (r := scratch0) (value :=
              x - (divOfRem op).eval x y * y) rfl
              (by
                simp [execBasic, scratch0, scratch1]; rfl)
              (by decide) |>.then_flags
            (instr := .cmpImm scratch1 0) (flags := Flags.ofCompare y 0) rfl
            (by simp [execBasic, scratch0, scratch1]) |>.then_setReg
          (instr := .cset .x30 .ne) (r := .x30) (value := if y = 0 then 0 else 1) rfl
          (by by_cases zero : y = 0 <;> simp [execBasic, Cond.eval, Flags.ofCompare, zero] <;> rfl)
          (by decide)
      simpa [selectRem, hrol, List.append_assoc] using
        Runs.result body ok ⟨r, by simp [scratch0, scratch1]⟩
          ⟨rfl, by
            simp [execBasic, scratch0, ← value]; rfl⟩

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
  simp only [addressFor]; split <;> (try split) <;> simp

/-- `compare` defines no label. -/
@[simp]
public theorem label_not_mem_compare (lhs : Reg) (rhs : Src) (l : Nat) :
    Instr.label l ∉ compare lhs rhs := by
  simp only [compare]; split <;> (try split) <;> simp

/-- **A binary operation defines no label.** -/
public theorem bin_labels :
    ∀ (ctx : SelCtx) pc dst op lhs rhs,
      ∀ instr ∈ target.kit.bin ctx pc dst op lhs rhs,
        ∀ l, target.ctl instr = .label l → l = ctx.freshBase + pc := by
  intro ctx pc dst op lhs rhs instr mem l isLabel
  rw [target_ctl_label] at isLabel; subst isLabel
  have hmove : ∀ d s, Instr.label l ∉ moveTo d s := fun d s h => moveTo_plain d s _ h l rfl
  simp only [kit, selectBin] at mem
  split at mem <;> simp only [selectRegOp, selectCset, selectRem, selectRol32] at mem <;>
    (repeat' split at mem) <;>
    simp [hmove] at mem

/-- **The address of a frame word goes to the destination.** -/
public theorem frameAddr_runs :
    ∀ (ctx : SelCtx) pc base state dst total code,
      target.kit.frameAddr ctx (ctx.spot dst) total = .ok code →
        target.InBody base ctx.frame.stackBytes state →
        target.LocOk ctx.frame dst →
        ∃ next,
          target.Straight code state next ∧
            target.spotValue next (ctx.spot dst) = some (BitVec.ofNat 64 (base.toNat + total)) ∧
            target.PatDone ctx pc base (ctx.spot dst) state next := by
  intro ctx pc base state dst total code selected body ok; cases selected
  have sum : base + BitVec.ofNat 64 total = BitVec.ofNat 64 (base.toNat + total) :=
    BitVec.eq_of_toNat_eq (by simp);
  have sp : state.regs .sp = some base := body.sp
  unfold selectFrameAddr; split
  · simpa using
      Runs.result body ok ⟨.nil (t := target) (regs := []) state, by simp⟩
        ⟨rfl, by
          simp [execBasic, sp, sum]; rfl⟩
  · simpa using
      Runs.result body ok
        ⟨(Runs.movImm (dst := scratch1) (by decide) state total).then_setReg (instr :=
            .addImm (resultReg (ctx.spot dst)) .sp 0) (r := resultReg (ctx.spot dst)) (value :=
            base) rfl
            (by
              simp [execBasic, scratch1, sp]; rfl)
            (locOk_dst ok).2.1,
          by rcases ctx.spot dst <;> simp [scratch1, resultReg, scratch0, SelTarget.spotRegs]⟩
        ⟨rfl, by
          simp [execBasic, scratch1, (locOk_dst ok).2.2.1.symm, RegOp.eval, sum]; rfl⟩

/-- **A load puts the word it reads in the destination.** -/
public theorem load_runs :
    ∀ (ctx : SelCtx) pc base state dst width addr offset code a value,
      target.kit.load ctx (ctx.spot dst) width (ctx.src addr) offset = .ok code →
        target.InBody base ctx.frame.stackBytes state →
        target.LocOk ctx.frame dst →
        target.OperandOk ctx.frame addr →
        target.srcValue state (ctx.src addr) = some a →
        loadWord 64 (target.mem state) width.bytes (effectiveAddr a offset) = some value →
        ∃ next,
          target.Straight code state next ∧
            target.spotValue next (ctx.spot dst) = some value ∧
            target.PatDone ctx pc base (ctx.spot dst) state next := by
  intro ctx pc base state dst width addr offset code a value selected body ok addrOk held loaded;
  cases selected
  obtain ⟨s2, b, run2, bHeld, sum, notSp, -⟩ := Runs.address body addrOk held width offset
  simp [← show s2.mem = state.mem from run2.2.mem_eq, effectiveAddr] at loaded
  simpa [selectLoad] using
    Runs.result body ok ⟨run2, by simp⟩
      ⟨rfl, by
        simp [execBasic, MachState.load, MachState.addr_reg notSp bHeld, sum, loaded]; rfl⟩

/-- **A store writes the memory as Lin's store does**, and changes only scratch registers. -/
public theorem store_runs :
    ∀ (ctx : SelCtx) base state width addr offset src code a value mem,
      target.kit.store ctx width (ctx.src addr) offset (ctx.src src) = .ok code →
        target.InBody base ctx.frame.stackBytes state →
        target.OperandOk ctx.frame addr →
        target.OperandOk ctx.frame src →
        target.srcValue state (ctx.src addr) = some a →
        target.srcValue state (ctx.src src) = some value →
        storeWord (target.mem state) width.bytes (effectiveAddr a offset) value = some mem →
        ∃ next,
          target.Straight code state next ∧
            target.mem next = mem ∧
            (∀ a, target.undef next a = false) ∧
            ∃ regs, target.RegWrites regs state next ∧ ∀ r ∈ regs, r ∈ target.kit.conv.scratch := by
  intro ctx base state width addr offset src code a value mem selected body addrOk srcOk held
    srcHeld stored;
  cases selected
  obtain ⟨_, b, run2, bHeld, sum, notSp, notX17⟩ := Runs.address body addrOk held width offset
  obtain ⟨s3, run3, srcIn⟩ :=
    Runs.toReg (body.of_writes run2.2 run2.1.sp) (scratch := scratch1) (by decide)
      ((srcValue_kept run2.2 run2.1.sp (operand_apart srcOk (by simp))).trans srcHeld)
  have stored' : storeWord s3.mem width.bytes (effectiveAddr a offset) value = some mem :=
    (show s3.mem = target.mem state from (run2.append run3).2.mem_eq) ▸ stored
  simp [effectiveAddr] at stored'
  simpa [selectStore] using
    Runs.finishStore (run2.append run3) (by simp [kit, moves, regConv, scratch0, scratch1]) rfl
      stored
      (by
        simp [execBasic, MachState.store,
          MachState.addr_reg notSp ((run3.2.regs _ (by simpa [scratch1] using notX17)).trans bHeld),
          sum, srcIn, stored'])

/-- **A conditional jump on a register or frame word ends in a branch taken when it is nonzero.** -/
public theorem jnz_runs :
    ∀ (ctx : SelCtx) base state loc l value,
      target.InBody base ctx.frame.stackBytes state →
        target.LocOk ctx.frame loc →
        target.spotValue state (ctx.spot loc) = some value →
        ∃ pre branch holds next,
          target.kit.jnz (.loc (ctx.spot loc)) l = pre ++ [branch] ∧
            target.ctl branch = .branch holds l ∧
            target.Straight pre state next ∧
            holds next = some (value != 0) ∧
            ∃ regs, target.Writes regs [] state next ∧ ∀ r ∈ regs, r ∈ target.kit.conv.scratch := by
  intro ctx base state loc l value body ok held
  obtain ⟨_, run1, condIn⟩ :=
    Runs.toReg body (scratch := scratch0) (src := .loc (ctx.spot loc)) (by decide) held
  have run :=
    run1.then_flags (instr := .cmpImm (toReg scratch0 (.loc (ctx.spot loc))).reg 0) (flags :=
      Flags.ofCompare value 0) rfl (by simp [execBasic, condIn])
  exact
    ⟨_, .bcond .ne l, _, _, by simp [kit], rfl, run.1, by simp [Cond.eval, Flags.ofCompare, bne], _,
      run.2, by simp [kit, moves, regConv, scratch0]⟩

/-- **A comparison and jump ends in a branch taken when the comparison holds.** -/
public theorem jcmp_runs :
    ∀ (ctx : SelCtx) base state cmp lhs rhs l x y,
      target.InBody base ctx.frame.stackBytes state →
        target.OperandOk ctx.frame lhs →
        target.OperandOk ctx.frame rhs →
        target.srcValue state (ctx.src lhs) = some x →
        target.srcValue state (ctx.src rhs) = some y →
        ∃ pre branch holds next,
          target.kit.jcmp cmp (ctx.src lhs) (ctx.src rhs) l = pre ++ [branch] ∧
            target.ctl branch = .branch holds l ∧
            target.Straight pre state next ∧
            holds next = some (cmp.eval x y) ∧
            ∃ regs, target.Writes regs [] state next ∧ ∀ r ∈ regs, r ∈ target.kit.conv.scratch := by
  intro ctx base state cmp lhs rhs l x y body lhsOk rhsOk xHeld yHeld
  obtain ⟨_, run1, lhsIn, body1, y1⟩ := Runs.lhsIn body rhsOk ⟨xHeld, yHeld⟩
  obtain ⟨_, run2, flags⟩ := Runs.compare body1 ⟨lhsIn, (toReg_ne lhsOk).2⟩ y1
  exact
    ⟨_, .bcond (condOfCmp cmp) l, _, _, by simp [kit], rfl, (run1.append run2).1, by
      simp [flags, condOfCmp_eval], _, (run1.append run2).2, by
      simp [kit, moves, regConv, scratch0]⟩

end Millipede.A64
