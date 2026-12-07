module

public import Millipede.Target.A64.SelPatterns

/-!
# The AArch64 patterns that compute, load, store and branch

The patterns of the AArch64 selector that run on their own from a state in the body of a function:
`bin_runs`, `frameAddr_runs`, `load_runs`, `store_runs`, `jnz_runs` and `jcmp_runs`, with the
label facts `bin_labels` and `pieces_noLabels`.

A pattern brings its operands into registers, `Runs.toReg`, computes in the destination's
register or `x16`, and stores the result, `Computes.of_result`. The operands of a Lin instruction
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

/-- A difference is zero exactly when the words are equal. -/
theorem sub_eq_zero_iff {x y : BitVec 64} : x - y = 0 ↔ x = y :=
  ⟨fun h => by rw [← BitVec.sub_add_cancel x y, h]; simp, fun h => by simp [h]⟩

/-- A register operation computes the Lin operation it is selected for. -/
theorem regOpOf_eval {op : BinOp} {regOp : RegOp} (selected : regOpOf op = some regOp)
    (x y : BitVec 64) : regOp.eval x y = op.eval x y := by
  cases op <;> simp [regOpOf] at selected <;> subst selected <;> rfl

/-- The condition of a Lin comparison holds after a compare exactly when the comparison does. -/
theorem condOfCmp_eval (cmp : Lin.Cmp) (x y : BitVec 64) :
    (condOfCmp cmp).eval (Flags.ofCompare x y) = some (cmp.eval x y) := by
  have := @sub_eq_zero_iff x y
  have := @BitVec.toNat_inj 64 x y
  cases cmp <;> simp [condOfCmp, Cond.eval, Flags.ofCompare, Lin.Cmp.eval] <;>
    first | grind | omega | (by_cases x = y <;> simp_all <;> omega)

/-- A comparison operation's condition, set as 0 or 1, is the Lin operation's word. -/
theorem condOfBinOp_eval {op : BinOp} {cond : Cond} (selected : condOfBinOp op = some cond)
    (x y : BitVec 64) : ∃ holds, cond.eval (Flags.ofCompare x y) = some holds ∧
      (if holds then 1 else 0 : BitVec 64) = op.eval x y := by
  cases op <;> simp [condOfBinOp] at selected <;> subst selected
  · exact ⟨_, condOfCmp_eval .eq x y, by simp [Lin.Cmp.eval, BinOp.eval]⟩
  · exact ⟨_, condOfCmp_eval .ne x y, by simp [Lin.Cmp.eval, BinOp.eval]⟩
  · exact ⟨_, condOfCmp_eval .ult x y, by simp [Lin.Cmp.eval, BinOp.eval]⟩
  · exact ⟨_, condOfCmp_eval .ule x y, by simp [Lin.Cmp.eval, BinOp.eval]⟩

/-- The remainder is the dividend less the quotient times the divisor. -/
theorem sub_udiv_mul (x y : BitVec 64) : x - x / y * y = x % y := by
  have le : x.toNat / y.toNat * y.toNat ≤ x.toNat := Nat.div_mul_le_self _ _
  have mul : (x / y * y).toNat = x.toNat / y.toNat * y.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_udiv]; exact Nat.mod_eq_of_lt (by have := x.isLt; omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, mul, le]), mul, BitVec.toNat_umod,
    Nat.mod_def, Nat.mul_comm]

/-! ## Operands -/

/-- A flag-setting instruction runs straight and writes no register. -/
theorem Runs.flags {instr : Instr} {state : MachState} {flags : Flags}
    (plain : target.ctl instr = .plain)
    (ran : execBasic state state.pc instr = some { state with flags }) :
    Runs [instr] [] [] state { state with flags } :=
  ⟨.cons _ _ _ _ _ plain ran rfl (.nil _), ⟨⟨fun _ _ => rfl, fun _ h => h, rfl, rfl⟩,
    fun _ _ => rfl, rfl, fun _ _ => rfl⟩⟩

/-- A source brought into a register is there after its code, which writes only the scratch
register. -/
theorem Runs.toReg {state : MachState} {base : BitVec 64} {size : Nat}
    (body : InBody target base size state) {scratch : Reg} (notSp : scratch ≠ .sp) {src : Src}
    {value : BitVec 64} (held : target.srcValue state src = some value) :
    ∃ next, Runs (toReg scratch src).code [scratch] [] state next ∧
      next.regs (toReg scratch src).reg = some value := by
  rcases src with (r | o) | imm
  · exact ⟨state, .nil (t := target) state, held⟩
  all_goals exact ⟨_, Runs.moveToReg body notSp held, by simp [A64.toReg]⟩

/-- A source that names no register code writes keeps its word, when the code keeps `sp` and
writes no memory. -/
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
    ∀ r, ctx.src op = .loc (.reg r) → r ∈ regConv.allocatable := by
  intro r e
  rcases op with (r' | n) | imm <;> simp [SelCtx.src, SelCtx.spot] at e
  subst e; exact ok

/-- No register of a source of a Lin operand is a scratch register or `x30`. -/
theorem operand_apart {ctx : SelCtx} {op : Lin.Operand (Loc Reg)} (ok : target.OperandOk ctx.frame op)
    {regs : List Reg} (scratch : ∀ r ∈ regs, r = .x16 ∨ r = .x17 ∨ r = .x30) :
    ∀ r, ctx.src op = .loc (.reg r) → r ∉ regs := fun r e mem => by
  have := operand_reg ok r e
  rcases scratch r mem with rfl | rfl | rfl <;> simp [regConv] at this

/-- A Lin operand's source brought into a register by `toReg` is in the scratch register or an
allocatable one. -/
theorem toReg_reg {ctx : SelCtx} {op : Lin.Operand (Loc Reg)} (ok : target.OperandOk ctx.frame op)
    (scratch : Reg) : (toReg scratch (ctx.src op)).reg = scratch ∨
      (toReg scratch (ctx.src op)).reg ∈ regConv.allocatable := by
  rcases h : ctx.src op with (r | o) | imm
  · exact .inr (operand_reg ok r h)
  all_goals exact .inl rfl

/-- A Lin destination's spot may be written by a move, and its register is not `sp`. -/
theorem locOk_dst {ctx : SelCtx} {dst : Loc Reg} (ok : target.LocOk ctx.frame dst) :
    target.DstOk ctx.frame.stackBytes (ctx.spot dst) ∧ resultReg (ctx.spot dst) ≠ .sp ∧
      resultReg (ctx.spot dst) ≠ .x17 ∧ ∀ r ∈ target.spotRegs (ctx.spot dst), r ≠ .sp := by
  rcases dst with r | n
  · have : r ≠ .sp ∧ r ≠ .x17 := by
      constructor <;> (intro e; subst e; simp [SelTarget.LocOk, kit, moves, regConv] at ok)
    exact ⟨.inl ok, this.1, this.2, by simpa [SelCtx.spot, SelTarget.spotRegs] using this.1⟩
  · have := SelTarget.dataOffset_le ctx.frame
    have := ctx.frame.spill_below_data n ok
    refine ⟨show ctx.frame.spillOffset n + 8 ≤ ctx.frame.stackBytes by omega,
      by simp [SelCtx.spot, resultReg, scratch0], by simp [SelCtx.spot, resultReg, scratch0],
      by simp [SelCtx.spot, SelTarget.spotRegs]⟩

/-! ## The result -/

/-- Code that leaves `value` in the spot of the Lin destination `dst`, and writes nothing but the
destination's register or word, `x16`, `x17` and `x30`. This is proof-only evidence. -/
def Computes (ctx : SelCtx) (base : BitVec 64) (dst : Loc Reg) (code : List Instr)
    (value : BitVec 64) (state : MachState) : Prop :=
  ∃ next regs, Runs code regs (target.spotWords base (ctx.spot dst)) state next ∧
    target.spotValue next (ctx.spot dst) = some value ∧
    ∀ r ∈ regs, r ∈ target.spotRegs (ctx.spot dst) ∨ r = .x16 ∨ r = .x17 ∨ r = .x30

/-- **Code that ends computing a word into the destination's register, and then stores it,
computes the word**, when the code before writes only the destination's register and scratch
registers. -/
theorem Computes.of_result {ctx : SelCtx} {base : BitVec 64} {state middle : MachState}
    {dst : Loc Reg} (body : InBody target base ctx.frame.stackBytes state)
    (ok : target.LocOk ctx.frame dst) {pre : List Instr} {regs : List Reg}
    (first : Runs pre regs [] state middle ∧
      ∀ r ∈ regs, r ∈ target.spotRegs (ctx.spot dst) ∨ r = .x16 ∨ r = .x17 ∨ r = .x30)
    {instr : Instr} {value : BitVec 64}
    (last : target.ctl instr = .plain ∧ execBasic middle middle.pc instr =
      some (middle.setReg (resultReg (ctx.spot dst)) value)) :
    Computes ctx base dst (pre ++ instr :: finish (ctx.spot dst)) value state := by
  obtain ⟨dstOk, resultNotSp, -, spotNotSp⟩ := locOk_dst ok
  have noSp : Reg.sp ∉ regs := fun mem => by
    rcases first.2 _ mem with h | h | h | h
    · exact spotNotSp _ h rfl
    all_goals cases h
  have bodyMiddle := body.of_writes first.1.2 ((first.1.2.regs _ noSp))
  have ran := Runs.setReg last.1 last.2 resultNotSp
  obtain ⟨next, run, stored, regs', writes, which⟩ := moveTo_runs base _ _ _
    (.loc (.reg (resultReg (ctx.spot dst)))) value
    (bodyMiddle.of_writes ran.2 ran.1.sp) dstOk (by simp [SelTarget.srcValue, SelTarget.spotValue])
  refine ⟨next, regs ++ [resultReg (ctx.spot dst)] ++ regs',
    by simpa [finish] using (first.1.append ran).append ⟨run, writes⟩, stored, fun r mem => ?_⟩
  simp only [List.mem_append, List.mem_singleton] at mem
  rcases mem with (mem | rfl) | mem
  · exact first.2 r mem
  · rcases h : ctx.spot dst <;> simp [resultReg, scratch0, SelTarget.spotRegs]
  · rcases which r mem with h | ⟨rfl, -⟩ | ⟨h, -⟩
    · exact .inl h
    · simp [kit, moves, scratch1]
    · simp [kit, moves, regConv] at h; rcases h with rfl | rfl <;> simp

/-- What a computing pattern writes is what a pattern that writes its destination may write. -/
theorem Computes.patDone {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {dst : Loc Reg}
    (ok : target.LocOk ctx.frame dst) {state next : MachState} {regs : List Reg}
    (writes : target.Writes regs (target.spotWords base (ctx.spot dst)) state next)
    (which : ∀ r ∈ regs, r ∈ target.spotRegs (ctx.spot dst) ∨ r = .x16 ∨ r = .x17 ∨ r = .x30) :
    target.PatDone ctx pc base (ctx.spot dst) state next := by
  refine ⟨regs, _, writes, fun mem => ?_, fun r mem => ?_, fun w mem => .inl mem⟩
  · rcases which _ mem with h | h | h | h
    · exact (locOk_dst ok).2.2.2 _ h rfl
    all_goals cases h
  · rcases which r mem with h | rfl | rfl | rfl
    · exact .inl h
    · exact .inr (.inl (by simp [kit, moves, regConv]))
    · exact .inr (.inl (by simp [kit, moves, regConv]))
    · exact .inr (.inr (.inl (by simp [kit, moves, regConv])))

/-! ## Comparisons and addresses -/

/-- A compare of a register with a source sets the flags as their difference, writing only
`x17`. -/
theorem Runs.compare {state : MachState} {base : BitVec 64} {size : Nat}
    (body : InBody target base size state) {lhs : Reg} {x y : BitVec 64}
    (held : state.regs lhs = some x ∧ lhs ≠ .x17) {rhs : Src}
    (rhsHeld : target.srcValue state rhs = some y) :
    ∃ next, Runs (compare lhs rhs) [.x17] [] state next ∧ next.flags = Flags.ofCompare x y := by
  rcases rhs with spot | value
  · obtain ⟨next, run, rhsIn⟩ := Runs.toReg body (scratch := scratch1) (by decide) rhsHeld
    have lhsKept : next.regs lhs = some x := by
      exact (run.2.regs lhs (by simpa [scratch1] using held.2)).trans held.1
    exact ⟨_, (run.append (Runs.flags rfl (by simp [execBasic, lhsKept, rhsIn]; rfl))).mono
      (by simp [scratch1]) (by simp), rfl⟩
  · cases rhsHeld
    by_cases small : wordOf value < 4096
    · exact ⟨_, by simpa [A64.compare, small] using (Runs.flags (instr := .cmpImm lhs (wordOf value))
        (state := state) (flags := Flags.ofCompare x (BitVec.ofNat 64 value)) rfl
        (by simp [execBasic, held.1, ofNat_wordOf])).mono (by simp) (by simp), rfl⟩
    · have first := Runs.movImm (dst := scratch1) (by decide) state value
      exact ⟨_, by simpa [A64.compare, small] using (first.append (Runs.flags rfl
        (by simp [execBasic, held.1, held.2, scratch1]; rfl))).mono (by simp [scratch1]) (by simp), rfl⟩

/-- The code of an access through a register other than `sp` and `x17` leaves in its base the
address less its offset, writing only `x16` and `x17`. -/
theorem Runs.address {state : MachState} (width : Width) {base : Reg} {a : BitVec 64}
    (held : state.regs base = some a ∧ base ≠ .sp ∧ base ≠ .x17) (offset : Nat) :
    let at_ := addressFor width base offset
    ∃ next b, Runs at_.code [.x16, .x17] [] state next ∧ next.regs at_.base = some b ∧
      b + BitVec.ofNat 64 at_.offset = a + BitVec.ofNat 64 offset ∧ at_.base ≠ .sp ∧
      at_.base ≠ .x17 := by
  simp only [addressFor]
  split
  · exact ⟨state, a, .nil (t := target) state, held.1, rfl, held.2.1, held.2.2⟩
  split
  · exact ⟨_, a + BitVec.ofNat 64 offset, (Runs.setReg (instr := .addImm scratch0 base offset) (state := state)
      (value := a + BitVec.ofNat 64 offset) rfl (by simp [execBasic, held.1]; rfl) (by decide)).mono
      (by simp [scratch0]) (by simp), by simp [scratch0], by simp, by simp [scratch0], by simp [scratch0]⟩
  · have first := Runs.movImm (dst := scratch1) (by decide) state offset
    have add := Runs.setReg (instr := .reg .add scratch0 base scratch1)
      (state := state.setReg scratch1 (BitVec.ofNat 64 offset))
      (value := a + BitVec.ofNat 64 offset) rfl
      (by simp [execBasic, held.1, held.2.2, scratch1, RegOp.eval]; rfl) (by decide)
    exact ⟨_, a + BitVec.ofNat 64 offset, (first.append add).mono (by simp [scratch0, scratch1]) (by simp),
      by simp [scratch0], by simp, by simp [scratch0], by simp [scratch0]⟩

/-! ## Binary operations -/

/-- The operands of a binary operation: its Lin destination and operands, and the operands'
words. This is data. -/
structure BinArgs where
  /-- the destination -/
  dst : Loc Reg
  /-- the left operand -/
  lhs : Lin.Operand (Loc Reg)
  /-- the right operand -/
  rhs : Lin.Operand (Loc Reg)
  /-- the left operand's word -/
  x : BitVec 64
  /-- the right operand's word -/
  y : BitVec 64

/-- A binary operation's operands at a state in the body of a frame: the destination and operands
are ones selection accepts and the operands hold their words. This is proof-only evidence. -/
structure BinArgs.Ready (args : BinArgs) (ctx : SelCtx) (base : BitVec 64) (state : MachState) :
    Prop where
  /-- the state is in the body of the frame -/
  body : InBody target base ctx.frame.stackBytes state
  /-- the destination is accepted -/
  dst : target.LocOk ctx.frame args.dst
  /-- so are the operands -/
  lhs : target.OperandOk ctx.frame args.lhs
  rhs : target.OperandOk ctx.frame args.rhs
  /-- and they hold their words -/
  x : target.srcValue state (ctx.src args.lhs) = some args.x
  y : target.srcValue state (ctx.src args.rhs) = some args.y

/-- The left operand of a pattern brought into a register, from where the right operand keeps its
word. -/
theorem Runs.lhsIn {ctx : SelCtx} {base : BitVec 64} {state : MachState}
    {lhs rhs : Lin.Operand (Loc Reg)} {x y : BitVec 64}
    (body : InBody target base ctx.frame.stackBytes state) (rhsOk : target.OperandOk ctx.frame rhs)
    (held : target.srcValue state (ctx.src lhs) = some x ∧ target.srcValue state (ctx.src rhs) = some y) :
    ∃ next, Runs (A64.toReg scratch0 (ctx.src lhs)).code [scratch0] [] state next ∧
      next.regs (A64.toReg scratch0 (ctx.src lhs)).reg = some x ∧
      InBody target base ctx.frame.stackBytes next ∧ target.srcValue next (ctx.src rhs) = some y := by
  obtain ⟨next, run, lhsIn⟩ := Runs.toReg body (scratch := scratch0) (by decide) held.1
  exact ⟨next, run, lhsIn, body.of_writes run.2 run.1.sp, by
    rw [srcValue_kept run.2 run.1.sp (operand_apart rhsOk (by simp [scratch0])), held.2]⟩

/-- The register that holds a Lin operand after `toReg` is not `sp` or `x17`. -/
theorem toReg_ne {ctx : SelCtx} {op : Lin.Operand (Loc Reg)} (ok : target.OperandOk ctx.frame op) :
    (toReg scratch0 (ctx.src op)).reg ≠ .sp ∧ (toReg scratch0 (ctx.src op)).reg ≠ .x17 := by
  rcases toReg_reg ok scratch0 with h | h
  · rw [h]; decide
  · constructor <;> (intro e; rw [e] at h; simp [regConv] at h)

/-- A register operation computes its value, in one instruction for an immediate below 4096
added or subtracted. -/
theorem selectRegOp_computes {args : BinArgs} {ctx : SelCtx} {base : BitVec 64}
    {state : MachState} (ready : args.Ready ctx base state) {op : BinOp} {regOp : RegOp}
    (selected : regOpOf op = some regOp) :
    Computes ctx base args.dst
      (selectRegOp regOp (ctx.spot args.dst) (ctx.src args.lhs) (ctx.src args.rhs))
      (op.eval args.x args.y) state := by
  obtain ⟨s1, run1, lhsIn, body1, y1⟩ := Runs.lhsIn ready.body ready.rhs ⟨ready.x, ready.y⟩
  -- the general pattern: the right operand to a register too, then the operation
  have general : Computes ctx base args.dst ((toReg scratch0 (ctx.src args.lhs)).code ++
      (toReg scratch1 (ctx.src args.rhs)).code ++ [.reg regOp (resultReg (ctx.spot args.dst))
        (toReg scratch0 (ctx.src args.lhs)).reg (toReg scratch1 (ctx.src args.rhs)).reg] ++
      finish (ctx.spot args.dst)) (op.eval args.x args.y) state := by
    obtain ⟨s2, run2, rhsIn⟩ := Runs.toReg body1 (scratch := scratch1) (by decide) y1
    have lhs2 : s2.regs _ = some args.x :=
      (run2.2.regs _ (by simpa [scratch1] using (toReg_ne ready.lhs).2)).trans lhsIn
    simpa using Computes.of_result ready.body ready.dst ⟨run1.append run2, by simp [scratch0, scratch1]⟩
      ⟨rfl, by simp [execBasic, lhs2, rhsIn, regOpOf_eval selected]; rfl⟩
  unfold selectRegOp
  rcases hrhs : ctx.src args.rhs with spot | value
  · rw [hrhs] at general; simpa using general
  have y : args.y = BitVec.ofNat 64 (wordOf value) := by
    have := ready.y; rw [hrhs] at this; simp [SelTarget.srcValue] at this
    rw [← this, ofNat_wordOf]
  rw [hrhs] at general
  by_cases lt : wordOf value < 4096
  · cases regOp <;> simp only [lt, ite_true] <;> try (simpa using general)
    all_goals
      simpa using Computes.of_result ready.body ready.dst ⟨run1, by simp [scratch0]⟩
        ⟨rfl, by simp [execBasic, lhsIn, ← regOpOf_eval selected, RegOp.eval, y]; rfl⟩
  · simpa [lt] using general

/-- A comparison operation computes its condition as 0 or 1 after a compare. -/
theorem selectCset_computes {args : BinArgs} {ctx : SelCtx} {base : BitVec 64}
    {state : MachState} (ready : args.Ready ctx base state) {op : BinOp} {cond : Cond}
    (selected : condOfBinOp op = some cond) :
    Computes ctx base args.dst
      (selectCset cond (ctx.spot args.dst) (ctx.src args.lhs) (ctx.src args.rhs))
      (op.eval args.x args.y) state := by
  obtain ⟨s1, run1, lhsIn, body1, y1⟩ := Runs.lhsIn ready.body ready.rhs ⟨ready.x, ready.y⟩
  obtain ⟨s2, run2, flags⟩ := Runs.compare body1 ⟨lhsIn, (toReg_ne ready.lhs).2⟩ y1
  obtain ⟨holds, eval, value⟩ := condOfBinOp_eval selected args.x args.y
  have eval : cond.eval s2.flags = some holds := flags ▸ eval
  simpa [selectCset] using Computes.of_result ready.body ready.dst
    ⟨run1.append run2, by simp [scratch0]⟩ ⟨rfl, by simp [execBasic, eval, ← value]; rfl⟩

/-- The remainder divides into `x30`, subtracts the product from the dividend, and multiplies
the result by whether the divisor is nonzero. -/
theorem selectRem_computes {args : BinArgs} {ctx : SelCtx} {base : BitVec 64}
    {state : MachState} (ready : args.Ready ctx base state) :
    Computes ctx base args.dst
      (selectRem (ctx.spot args.dst) (ctx.src args.lhs) (ctx.src args.rhs))
      (BinOp.urem.eval args.x args.y) state := by
  -- the operands to `x16` and `x17`
  have lhsIn := Runs.moveToReg ready.body (dst := scratch0) (by decide) ready.x
  have rhsIn := Runs.moveToReg (ready.body.of_writes lhsIn.2 lhsIn.1.sp) (dst := scratch1)
    (by decide) ((srcValue_kept lhsIn.2 lhsIn.1.sp
      (operand_apart ready.rhs (by simp [scratch0]))).trans ready.y)
  -- the quotient, the remainder and whether the divisor is nonzero
  let moved := (state.setReg scratch0 args.x).setReg scratch1 args.y
  let quotient := RegOp.udiv.eval args.x args.y
  let divided := (moved.setReg .x30 quotient).setReg scratch0 (args.x - quotient * args.y)
  have udiv := Runs.setReg (instr := .reg .udiv .x30 scratch0 scratch1) (state := moved)
    (value := quotient) rfl (by simp [execBasic, moved, scratch0, scratch1]; rfl) (by decide)
  have msub := Runs.setReg (instr := .msub scratch0 .x30 scratch1 scratch0)
    (state := moved.setReg .x30 quotient) (value := args.x - quotient * args.y) rfl
    (by simp [execBasic, moved, scratch0, scratch1]; rfl) (by decide)
  have cmp := Runs.flags (instr := .cmpImm scratch1 0) (state := divided)
    (flags := Flags.ofCompare args.y 0) rfl (by simp [execBasic, divided, moved, scratch1]; rfl)
  have cset := Runs.setReg (instr := .cset .x30 .ne) (state := { divided with flags := Flags.ofCompare args.y 0 })
    (r := .x30) (value := if args.y = 0 then 0 else 1) rfl
    (by by_cases zero : args.y = 0 <;> simp [execBasic, Cond.eval, Flags.ofCompare, zero] <;> rfl)
    (by decide)
  have value : (args.x - quotient * args.y) * (if args.y = 0 then 0 else 1) =
      BinOp.urem.eval args.x args.y := by
    by_cases zero : args.y = 0 <;> simp_all [quotient, RegOp.eval, BinOp.eval, sub_udiv_mul]
  simpa [selectRem] using Computes.of_result ready.body ready.dst
    ⟨(lhsIn.append rhsIn).append (((udiv.append msub).append cmp).append cset),
      by simp [scratch0, scratch1]⟩
    ⟨rfl, by simp [execBasic, divided, moved, scratch0, ← value]; rfl⟩

/-- **A binary operation puts its value in its destination.** -/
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
  intro ctx pc base state dst op lhs rhs x y body ok lhsOk rhsOk xHeld yHeld _ _
  have ready : BinArgs.Ready ⟨dst, lhs, rhs, x, y⟩ ctx base state :=
    ⟨body, ok, lhsOk, rhsOk, xHeld, yHeld⟩
  obtain ⟨next, regs, run, value, which⟩ :
      Computes ctx base dst (selectBin (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs))
        (op.eval x y) state := by
    unfold selectBin
    split
    · exact selectRegOp_computes ready ‹_›
    · exact selectCset_computes ready ‹_›
    · obtain rfl : op = .urem := by cases op <;> simp_all [regOpOf, condOfBinOp]
      exact selectRem_computes ready
  have steps := run.1.codeSteps (code := selectBin (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs))
    (start := 0) (fun i h => by simp) ⟨base, body.sp, Nat.le_refl _, Nat.le_refl _⟩
  rw [Nat.zero_add] at steps
  exact ⟨next, steps, run.1.sp.trans body.sp, value,
    Computes.patDone ok run.2 which⟩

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
  have notSp := (locOk_dst ok).2.1
  obtain ⟨next, regs, run, value, which⟩ :
      Computes ctx base dst (selectFrameAddr (ctx.spot dst) total)
        (BitVec.ofNat 64 (base.toNat + total)) state := by
    unfold selectFrameAddr
    split
    · simpa using Computes.of_result body ok ⟨.nil (t := target) (regs := []) state, by simp⟩
        ⟨rfl, by simp [execBasic, show state.regs .sp = some base from body.sp, sum]; rfl⟩
    · let loaded := state.setReg scratch1 (BitVec.ofNat 64 total)
      have frame := Runs.setReg (instr := .addImm (resultReg (ctx.spot dst)) .sp 0)
        (state := loaded) (value := base) rfl
        (by simp [execBasic, loaded, scratch1, show state.regs .sp = some base from body.sp]; rfl)
        notSp
      simpa using Computes.of_result body ok
        ⟨(Runs.movImm (dst := scratch1) (by decide) state total).append frame, by
          rcases h : ctx.spot dst <;> simp [scratch1, resultReg, scratch0, SelTarget.spotRegs]⟩
        ⟨rfl, by simp [execBasic, loaded, scratch1, (locOk_dst ok).2.2.1.symm, RegOp.eval, sum]; rfl⟩
  exact ⟨next, run.1, value, Computes.patDone ok run.2 which⟩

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
  -- the address to a register, then its base and offset
  obtain ⟨s1, run1, addrIn⟩ := Runs.toReg body (scratch := scratch0) (by decide) held
  obtain ⟨s2, b, run2, bHeld, sum, notSp, -⟩ :=
    Runs.address (state := s1) width ⟨addrIn, toReg_ne addrOk⟩ offset
  have mem : s2.mem = state.mem := (run1.append run2).2.mem_eq
  obtain ⟨next, regs, run, loadedValue, which⟩ := Computes.of_result (value := value)
    (instr := .ldr width (resultReg (ctx.spot dst))
      (addressFor width (toReg scratch0 (ctx.src addr)).reg offset).base
      (addressFor width (toReg scratch0 (ctx.src addr)).reg offset).offset) body ok
    ⟨run1.append run2, by simp [scratch0]⟩ ⟨rfl, by
      simp only [← mem, effectiveAddr] at loaded; simp at loaded
      simp [execBasic, MachState.load, MachState.addr_reg notSp bHeld, sum, loaded]; rfl⟩
  exact ⟨next, by simpa [selectLoad] using run.1, loadedValue, Computes.patDone ok run.2 which⟩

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
  -- the address to a register, then its base and offset, then the source to a register
  obtain ⟨s1, run1, addrIn⟩ := Runs.toReg body (scratch := scratch0) (by decide) held
  obtain ⟨s2, b, run2, bHeld, sum, notSp, notX17⟩ :=
    Runs.address (state := s1) width ⟨addrIn, toReg_ne addrOk⟩ offset
  have run12 := run1.append run2
  obtain ⟨s3, run3, srcIn⟩ := Runs.toReg (body.of_writes run12.2 run12.1.sp) (scratch := scratch1)
    (by decide) ((srcValue_kept run12.2 run12.1.sp
      (operand_apart srcOk (by simp [scratch0]))).trans srcHeld)
  have run123 := run12.append run3
  have b3 : s3.regs _ = some b := (run3.2.regs _ (by simpa [scratch1] using notX17)).trans bHeld
  have mem3 : s3.mem = state.mem := run123.2.mem_eq
  -- the store
  refine ⟨{ s3 with mem }, ?_, rfl, fun _ => rfl, _, ⟨run123.2.regs, run123.2.defRegs, run123.2.world,
    run123.2.exitStatus⟩, by simp [kit, moves, regConv, scratch0, scratch1]⟩
  have ran : execBasic s3 s3.pc (.str width (toReg scratch1 (ctx.src src)).reg
      (addressFor width (toReg scratch0 (ctx.src addr)).reg offset).base
      (addressFor width (toReg scratch0 (ctx.src addr)).reg offset).offset) = some { s3 with mem } := by
    simp [effectiveAddr] at stored
    simp [execBasic, MachState.store, MachState.addr_reg notSp b3, sum, mem3, srcIn, stored]
  simpa [selectStore] using run123.1.append (.cons _ _ _ { s3 with mem } _ rfl ran rfl (.nil _))

/-- **A conditional jump on a register or frame word ends in a branch taken when it is
nonzero.** -/
theorem jnz_runs : ∀ (ctx : SelCtx) base state loc l value,
    target.InBody base ctx.frame.stackBytes state → target.LocOk ctx.frame loc →
    target.spotValue state (ctx.spot loc) = some value →
    ∃ pre branch holds next, target.kit.jnz (.loc (ctx.spot loc)) l = pre ++ [branch] ∧
      target.ctl branch = .branch holds l ∧ target.Straight pre state next ∧
      holds next = some (value != 0) ∧
      ∃ regs, target.Writes regs [] state next ∧ ∀ r ∈ regs, r ∈ target.kit.conv.scratch := by
  intro ctx base state loc l value body ok held
  obtain ⟨s1, run1, condIn⟩ :=
    Runs.toReg body (scratch := scratch0) (src := .loc (ctx.spot loc)) (by decide) held
  have cmp := Runs.flags (instr := .cmpImm (toReg scratch0 (.loc (ctx.spot loc))).reg 0)
    (state := s1) (flags := Flags.ofCompare value 0) rfl (by simp [execBasic, condIn])
  exact ⟨_, .bcond .ne l, _, _, by simp [kit], rfl, (run1.append cmp).1,
    by simp [Cond.eval, Flags.ofCompare, bne], _, (run1.append cmp).2,
    by simp [kit, moves, regConv, scratch0]⟩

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
    by simp [flags, condOfCmp_eval], _, (run1.append run2).2,
    by simp [kit, moves, regConv, scratch0]⟩

end Millipede.A64
