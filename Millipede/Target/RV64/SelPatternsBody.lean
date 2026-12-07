module

public import Millipede.Target.RV64.SelPatterns

/-!
# RISC-V patterns of the body on the machine

The patterns of RISC-V's `Backend.SelTarget.Patterns` that compute in the body of a function:
`bin_runs` and `bin_labels`, `frameAddr_runs`, `load_runs`, `store_runs`, `jnz_runs` and
`jcmp_runs`. Each brings its operands into registers with `toReg_runs` or `toReg_two`, computes,
and stores a result bound for memory with `finish_runs`, which is a move; `binOpCode_runs`
computes a binary operation, and `Runs.patDone` says what such a pattern changes.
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

/-- A location selection accepts is a spot a move may write, whose register is neither `sp`,
`zero` nor scratch. -/
theorem locOk_spot {ctx : SelCtx} {loc : Loc Reg} (ok : target.LocOk ctx.frame loc) :
    target.DstOk ctx.frame.stackBytes (ctx.spot loc) ∧ resultReg (ctx.spot loc) ≠ .sp ∧
      resultReg (ctx.spot loc) ≠ .zero ∧ ∀ r, ctx.spot loc = .reg r → r ∉ regConv.scratch := by
  cases loc with
  | reg r =>
    have ok : r ∈ regConv.allocatable := ok
    exact ⟨.inl ok, show r ≠ _ by revert ok; cases r <;> decide,
      show r ≠ _ by revert ok; cases r <;> decide, fun r' e => by cases e; revert ok; cases r <;> decide⟩
  | stack n =>
    have := ctx.frame.spill_below_data n ok
    have := SelTarget.dataOffset_le ctx.frame
    exact ⟨show _ + 8 ≤ _ by omega, by simp [Backend.SelCtx.spot, resultReg, scratch0],
      by simp [Backend.SelCtx.spot, resultReg, scratch0], fun _ e => by cases e⟩

/-- The register `toReg` brings an operand into is no scratch register but `scratch`. -/
theorem toReg_not_mem {scratch : Reg} {src : Src}
    (regOk : ∀ r, src = .loc (.reg r) → r ∈ regConv.allocatable) {regs : List Reg}
    (others : ∀ r ∈ regs, r ∈ [Reg.t4, .t5, .t6] ∧ r ≠ scratch) : (toReg scratch src).reg ∉ regs :=
  fun mem => by
    have other := others _ mem
    rcases src with (r | o) | v
    · have ok := regOk r rfl; have other : r ∈ [Reg.t4, .t5, .t6] := other.1
      revert ok other; cases r <;> decide
    · exact other.2 rfl
    · simp only [toReg] at other; split at other <;> simp_all

/-- **Two operands come into registers**, the first through `first` and then the second through
`second`, the other scratch register: the second reads its source as before, and does not write
the first's register. -/
theorem toReg_two {state : MachState} {first second : Reg}
    (scratch : first = .t5 ∧ second = .t6 ∨ first = .t6 ∧ second = .t5) {a b : Src} {x y : BitVec 64}
    (aReg : ∀ r, a = .loc (.reg r) → r ∈ regConv.allocatable)
    (bReg : ∀ r, b = .loc (.reg r) → r ∈ regConv.allocatable)
    (held : target.srcValue state a = some x ∧ target.srcValue state b = some y) :
    ∃ next, Runs ((toReg first a).code ++ (toReg second b).code) [.t4, .t5, .t6] [] state next ∧
      next.get (toReg first a).reg = some x ∧ next.get (toReg second b).reg = some y := by
  obtain ⟨one, runA, holdsA⟩ := toReg_runs (scratch := first)
    (by rcases scratch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) held.1
  have keptB : target.srcValue one b = some y := by
    rcases b with (r | o) | v
    · exact (runA.get (toReg_not_mem (scratch := second) bReg
        (by rcases scratch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide))).trans held.2
    · have sp : one.get .sp = state.get .sp := runA.straight.sp
      rw [← held.2]; show target.spotValue one (.slot o) = target.spotValue state (.slot o)
      have mem : one.mem = state.mem := runA.writes.mem_eq
      rw [spotValue_slot, spotValue_slot, sp, mem]
    · exact held.2
  obtain ⟨two, runB, holdsB⟩ := toReg_runs (scratch := second)
    (by rcases scratch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) keptB
  refine ⟨two, (runA.append runB).mono ?_ (fun _ h => h), (runB.get (toReg_not_mem aReg ?_)).trans
    holdsA, holdsB⟩ <;> rcases scratch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-! ## What a pattern changes -/

/-- The scratch registers are `t4`, `t5` and `t6`. -/
theorem mem_scratch {r : Reg} (h : r ∈ [Reg.t4, .t5, .t6]) : r ∈ target.kit.conv.scratch := by
  show r ∈ [Reg.t5, .t6, .t4]; simp at h ⊢; rcases h with h | h | h <;> simp [h]

/-- **A result goes to its destination**: code that leaves a word in the pattern's register, then
the move that ends the pattern, puts the word in the destination. -/
theorem finish_runs {ctx : SelCtx} {loc : Loc Reg} {base : BitVec 64} {code : List Instr}
    {state computed : MachState} {value : BitVec 64}
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame loc)
    (compute : Runs code [.t4, .t5, .t6, resultReg (ctx.spot loc)] [] state computed)
    (holds : computed.get (resultReg (ctx.spot loc)) = some value) :
    ∃ next, Runs (code ++ finish (ctx.spot loc)) [.t4, .t5, .t6, resultReg (ctx.spot loc)]
        (target.spotWords base (ctx.spot loc)) state next ∧
      target.spotValue next (ctx.spot loc) = some value := by
  obtain ⟨dstOk, -, -, notScratch⟩ := locOk_spot ok
  generalize ctx.spot loc = dst at dstOk notScratch compute holds ⊢
  obtain ⟨next, run, value, regs, writes, which⟩ := moveTo_runs base _ computed dst
    (.loc (.reg (resultReg dst))) value (body.of_writes compute.writes compute.straight.sp) dstOk
    (fun r e hs => by
      cases e; cases dst with
      | reg d => exact absurd hs (notScratch d rfl)
      | slot _ => exact .inl rfl) holds
  -- the move writes the destination's register, `t6` and scratch registers
  have regsOk : ∀ r : Reg, r ∈ regs → r ∈ ([.t4, .t5, .t6, resultReg dst] : List Reg) := fun r hr => by
    rcases which r hr with h | ⟨h, -⟩ | ⟨h, -⟩
    · cases dst with
      | reg d => have h : r ∈ [d] := h; simp_all [resultReg]
      | slot _ => cases h
    · have h : r = .t6 := h; simp [h]
    · have h : r ∈ [Reg.t5, .t6, .t4] := h; simp at h; rcases h with rfl | rfl | rfl <;> simp
  exact ⟨next, (compute.append ⟨run, writes.mono regsOk (fun _ h => h)⟩).mono (by simp) (by simp),
    value⟩

/-- Code that writes only scratch registers, the destination's register and word, keeping
`sp`, changes what a pattern that writes the destination may change. -/
theorem Runs.patDone {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {dst : Spot} {code : List Instr}
    {state next : MachState} (notSp : resultReg dst ≠ .sp)
    (run : Runs code [.t4, .t5, .t6, resultReg dst] (target.spotWords base dst) state next) :
    target.PatDone ctx pc base dst state next := by
  refine ⟨_, _, run.writes, show Reg.sp ∉ [Reg.t4, .t5, .t6, resultReg dst] by simp [Ne.symm notSp],
    fun (r : Reg) hr => ?_, fun w hw => .inl hw⟩
  have hr : r ∈ [Reg.t4, .t5, .t6, resultReg dst] := hr
  by_cases scratch : r ∈ [Reg.t4, .t5, .t6]
  · exact .inr (.inl (mem_scratch scratch))
  · cases dst with
    | reg d => exact .inl (show r ∈ [d] by simp_all [resultReg])
    | slot _ => exact (scratch (by simp [resultReg, scratch0] at hr ⊢; rcases hr with h | h | h | h <;> simp [h])).elim

/-! ## Binary operations -/

/-- The register operation of a Lin operation computes it. -/
theorem regOpOf_eval {op : BinOp} {regOp : RegOp} (h : regOpOf op = some regOp)
    (x y : BitVec 64) : regOp.eval x y = op.eval x y := by
  cases op <;> simp [regOpOf] at h <;> subst h <;> rfl

/-- **A binary operation on two registers** leaves its value in the target register, writing only
it, `t5` and `t6`. A division multiplies the machine's quotient by whether the divisor is nonzero,
which `sltu t6, zero, divisor` gives; an equality asks whether the exclusive or is below 1. -/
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
    -- each run, then its value: a division masks the quotient by whether the divisor is nonzero,
    -- and an equality compares the exclusive or with 0
    have hy' : ∀ v, (state.setReg .t5 v).get rhs = some y := fun v => by simp [rhsNotT5, hy]
    have xor := Runs.reg (op := .xor) (dst := .t5) hx hy (by decide)
    have masked := fun divOp : RegOp => ((Runs.reg (op := divOp) (dst := .t5) hx hy (by decide)).append
      (Runs.reg (op := .sltu) (dst := .t6) (state.setReg .t5 _).get_zero (hy' _) (by decide))).append
      (Runs.reg (op := .mul) (lhs := .t5) (rhs := .t6) (x := divOp.eval x y)
        (y := RegOp.sltu.eval 0 y) (by simp) (by simp) notSp)
    have toNat_zero : ∀ z : BitVec 64, z.toNat = 0 ↔ z = 0 :=
      fun z => ⟨fun h => BitVec.eq_of_toNat_eq (by simp [h]), fun h => by simp [h]⟩
    cases op <;> simp only [regOpOf, reduceCtorEq] at hop <;> dsimp only
    case' udiv => refine ⟨_, (masked .divu).mono (by simp) (by simp), ?_⟩
    case' urem => refine ⟨_, (masked .remu).mono (by simp) (by simp), ?_⟩
    case' eq => refine ⟨_, (xor.append (Runs.imm (op := .sltiu) (dst := dst) (src := .t5) (imm := 1)
        (x := RegOp.xor.eval x y) (by simp) notSp)).mono (by simp) (by simp), ?_⟩
    case' ne => refine ⟨_, (xor.append (Runs.reg (op := .sltu) (dst := dst) (rhs := .t5)
        (y := RegOp.xor.eval x y) (state.setReg .t5 _).get_zero (by simp) notSp)).mono (by simp)
        (by simp), ?_⟩
    case ule => -- not the reverse comparison
      refine ⟨_, ((Runs.reg (op := .sltu) (dst := dst) hy hx notSp).append
        (Runs.imm (op := .xori) (dst := dst) (src := dst) (imm := 1) (x := RegOp.sltu.eval y x)
          (by simp [notZero]) notSp)).mono (by simp) (by simp), ?_⟩
      by_cases below : y.toNat < x.toNat <;>
        simp [notZero, RegOp.eval, ImmOp.eval, Flat.BinOp.eval, below] <;> omega
    all_goals by_cases zero : y = 0#64 <;> by_cases same : x = y <;> simp [notZero, RegOp.eval,
      ImmOp.eval, Flat.BinOp.eval, zero, same, Nat.pos_iff_ne_zero, toNat_zero, -BitVec.toNat_xor,
      BitVec.xor_eq_zero_iff]

/-- An addition or subtraction of a small constant by `addi` computes the operation. -/
theorem addImmOf_eval {state : MachState} {op : BinOp} {rhs : Src} {imm : Int} {y : BitVec 64}
    (h : addImmOf op rhs = some imm) (hy : target.srcValue state rhs = some y) (x : BitVec 64) :
    ImmOp.addi.eval x imm = op.eval x y := by
  rcases rhs with _ | v
  · cases op <;> simp [addImmOf] at h
  · cases hy
    cases op <;> simp [addImmOf] at h <;> obtain ⟨-, rfl⟩ := h <;>
      apply BitVec.eq_of_toNat_eq <;> simp [ImmOp.eval, Flat.BinOp.eval, wordOf] <;> omega

/-- **A binary operation runs**, as `Patterns.bin_runs` says for RISC-V: the operands into
registers, the operation, or `addi` of a small constant, and the result to the destination. -/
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
  obtain ⟨-, notSp, notZero, -⟩ := locOk_spot dstOk
  obtain ⟨next, run, holds⟩ : ∃ next, Runs (selectBin (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs))
      [.t4, .t5, .t6, resultReg (ctx.spot dst)] (target.spotWords base (ctx.spot dst)) state next ∧
      target.spotValue next (ctx.spot dst) = some (op.eval x y) := by
    dsimp only [selectBin]
    cases himm : addImmOf op (ctx.src rhs) with
    | some imm =>
      -- the left operand into `t5` or its own register, and `addi` of a small constant
      obtain ⟨lhsIn, runLhs, holdsLhs⟩ := toReg_runs (.inl rfl) hx
      have add := Runs.imm (op := .addi) (dst := resultReg (ctx.spot dst)) (imm := imm) holdsLhs notSp
      exact finish_runs body dstOk ((runLhs.append add).mono (by simp) (by simp))
        (by simp [notZero, addImmOf_eval himm hy])
    | none =>
      -- both operands into registers, the operation, and the result
      obtain ⟨both, runBoth, holdsLhs, holdsRhs⟩ := toReg_two (.inl ⟨rfl, rfl⟩)
        (operandOk_reg lhsOk) (operandOk_reg rhsOk) ⟨hx, hy⟩
      obtain ⟨computed, compute, value⟩ := binOpCode_runs (op := op) holdsLhs holdsRhs notZero notSp
        (List.ne_of_not_mem_cons (toReg_not_mem (operandOk_reg rhsOk) (regs := [.t5]) (by decide)))
      exact finish_runs body dstOk ((runBoth.append compute).mono (by simp) (by simp)) value
  have steps := run.straight.codeSteps (code := selectBin (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs))
    (start := 0) (fun i h => by rw [Nat.zero_add]; exact List.getElem?_eq_getElem h)
    ⟨base, body.sp, Nat.le_refl _, Nat.le_refl _⟩
  rw [Nat.zero_add] at steps
  exact ⟨next, steps, run.straight.sp.trans body.sp, holds, run.patDone notSp⟩

/-! ## Frame addresses, loads, stores and conditional jumps -/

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
  obtain ⟨-, notSp, notZero, -⟩ := locOk_spot dstOk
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
  obtain ⟨next, run, holds⟩ := finish_runs body dstOk compute value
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
  obtain ⟨-, notSp, notZero, -⟩ := locOk_spot dstOk
  obtain ⟨addrIn, runAddr, holdsAddr⟩ := toReg_runs (.inl rfl) ha
  obtain ⟨read, load, value⟩ := loadAt_runs (width := width)
    (toReg_not_mem (operandOk_reg addrOk) (by decide)) notZero notSp holdsAddr offset
    (by rw [show addrIn.mem = state.mem from runAddr.writes.mem_eq]; exact loaded)
  obtain ⟨next, run, holds⟩ := finish_runs body dstOk ((runAddr.append load).mono (by simp)
    (by simp)) value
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
  obtain ⟨both, runBoth, holdsSrc, holdsAddr⟩ := toReg_two (.inr ⟨rfl, rfl⟩) (operandOk_reg srcOk)
    (operandOk_reg addrOk) ⟨hv, ha⟩
  have mem : both.mem = state.mem := runBoth.writes.mem_eq
  obtain ⟨next, store, memNext⟩ := storeAt_runs (width := width)
    (toReg_not_mem (operandOk_reg addrOk) (by decide)) (toReg_not_mem (operandOk_reg srcOk)
    (by decide)) holdsAddr holdsSrc offset (by rw [mem]; exact writable)
  have run := (runBoth.append store).mono (regs' := [.t4, .t5, .t6]) (by simp) (fun _ h => h)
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
  obtain ⟨next, run, holdsReg⟩ := toReg_runs (src := .loc (ctx.spot loc)) (value := value) (.inl rfl)
    holds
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
  obtain ⟨both, run, holdsLhs, holdsRhs⟩ := toReg_two (.inl ⟨rfl, rfl⟩) (operandOk_reg lhsOk)
    (operandOk_reg rhsOk) ⟨hx, hy⟩
  refine ⟨_, branchOf cmp (toReg .t5 (ctx.src lhs)).reg (toReg .t6 (ctx.src rhs)).reg l,
    match target.ctl (branchOf cmp (toReg .t5 (ctx.src lhs)).reg (toReg .t6 (ctx.src rhs)).reg l) with
      | .branch holds _ => holds
      | _ => fun _ => none, both, rfl, ?_, run.straight, ?_, _, run.writes,
    fun r hr => mem_scratch hr⟩
  all_goals cases cmp <;> simp [branchOf, target, holdsLhs, holdsRhs, Cond.eval, Lin.Cmp.eval]
  all_goals omega

end Millipede.RV64
