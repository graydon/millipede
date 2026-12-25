module

public import Millipede.Target.RV32.SelPatterns

/-!
# RISC-V 32 patterns of the body on the machine

The patterns of RISC-V 32's `Backend.SelTarget.Patterns` that compute in the body of a function:
`bin_runs` and `bin_labels`, `frameAddr_runs`, `load_runs`, `store_runs`, `jnz_runs` and
`jcmp_runs`. Each brings its operands into registers with `toReg_runs` or `toReg_two`, computes,
and ends with `finish_runs`, a move of the result that says what the pattern changes;
`binOpCode_runs` computes a binary operation.
-/

namespace Millipede.RV32

open Millipede.Lin (Loc)
open Millipede.Flat (BinOp Width)
open Millipede.Backend (SelTarget Spot Src)

/-! ## Operands -/

/-- A register an operand selection accepts is allocatable. -/
private theorem operandOk_reg {ctx : SelCtx} {op : Lin.Operand (Loc Reg)}
    (ok : target.OperandOk ctx.frame op) :
    ∀ r, ctx.src op = .loc (.reg r) → r ∈ regConv.allocatable := by
  intro r e; rcases op with (_ | _) | _ <;> simp [Backend.SelCtx.src, Backend.SelCtx.spot] at e
  subst e; exact ok

/-- The scratch registers are `t4`, `t5` and `t6`. -/
private theorem mem_scratch {r : Reg} (h : r ∈ [Reg.t4, .t5, .t6]) : r ∈ target.kit.conv.scratch := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> exact show _ ∈ regConv.scratch by decide

/-- A location selection accepts is a spot a move may write, whose register is neither `sp`,
`zero` nor scratch. -/
private theorem locOk_spot {ctx : SelCtx} {loc : Loc Reg} (ok : target.LocOk ctx.frame loc) :
    target.DstOk ctx.frame.stackBytes (ctx.spot loc) ∧
      resultReg (ctx.spot loc) ≠ .sp ∧
      resultReg (ctx.spot loc) ≠ .zero ∧ ∀ r, ctx.spot loc = .reg r → r ∉ regConv.scratch := by
  cases loc with
  | reg r =>
    have h := allocatable_ne ok;
    exact
      ⟨.inl ok, h.2.1, h.1, fun _ e => by
        cases e; exact h.2.2⟩
  | stack n =>
    have := ctx.frame.spill_below_data n ok; have := SelTarget.dataOffset_le ctx.frame
    have hstack : ctx.frame.bodyBytes + 16 ≤ ctx.frame.stackBytes := by
      simp [Backend.Frame.stackBytes, Backend.Frame.rbpOffset]
    refine ⟨show _ + 4 ≤ _ by omega, ?_, ?_, fun _ e => by cases e⟩ <;>
      simp [Backend.SelCtx.spot, resultReg, scratch0]

/-- The register `toReg` brings an operand into is no scratch register but `scratch`. -/
private theorem toReg_not_mem {scratch : Reg} {src : Src}
    (regOk : ∀ r, src = .loc (.reg r) → r ∈ regConv.allocatable) {regs : List Reg}
    (others : ∀ r ∈ regs, r ∈ [Reg.t4, .t5, .t6] ∧ r ≠ scratch) : (toReg scratch src).reg ∉ regs :=
  fun mem => by
  have other := others _ mem; rcases src with (r | _) | _
  · exact (allocatable_ne (regOk r rfl)).2.2 (mem_scratch other.1)
  · exact other.2 rfl
  · simp only [toReg] at other
    split at other <;>
      first
      | exact absurd other.1 (by decide)
      | exact other.2 rfl

/-- **Two operands come into registers**, the first through `first` and then the second through
`second`, the other scratch register: the second reads its source as before, and does not write
the first's register. -/
private theorem toReg_two {state : MachState} {first second : Reg}
    (scratch : first = .t5 ∧ second = .t6 ∨ first = .t6 ∧ second = .t5) {a b : Src}
    {x y : BitVec 32} (aReg : ∀ r, a = .loc (.reg r) → r ∈ regConv.allocatable)
    (bReg : ∀ r, b = .loc (.reg r) → r ∈ regConv.allocatable)
    (held : target.srcValue state a = some x ∧ target.srcValue state b = some y) :
    ∃ next,
      Runs ((toReg first a).code ++ (toReg second b).code) [.t4, .t5, .t6] [] state next ∧
        next.get (toReg first a).reg = some x ∧ next.get (toReg second b).reg = some y := by
  rcases scratch with ⟨h1, h2⟩ | ⟨h1, h2⟩
  all_goals
    obtain ⟨one, runA, holdsA⟩ := toReg_runs (scratch := first) (by simp [h1]) held.1
    have keptB : target.srcValue one b = some y := by
      rcases b with (r | o) | v
      · exact (runA.get (toReg_not_mem (scratch := second) bReg (by simp [h1, h2]))).trans held.2
      · rw [← held.2]; show target.spotValue one (.slot o) = target.spotValue state (.slot o)
        rw [spotValue_slot, spotValue_slot, show one.get .sp = state.get .sp from runA.straight.sp,
          show one.mem = state.mem from runA.writes.mem_eq]
      · exact held.2
    obtain ⟨two, runB, holdsB⟩ := toReg_runs (scratch := second) (by simp [h2]) keptB
    exact
      ⟨two, (runA.append runB).mono (by simp [h1, h2]) (by simp),
        (runB.get (toReg_not_mem (scratch := first) aReg (by simp [h1, h2]))).trans holdsA, holdsB⟩

/-! ## What a pattern changes -/

/-- **A result goes to its destination**: code that leaves a word in the pattern's register and
writes only scratch registers and that register, then the move that ends the pattern, puts the
word in the destination and changes what such a pattern may change. -/
private theorem finish_runs {ctx : SelCtx} (pc : Nat) {loc : Loc Reg} {base : BitVec 32} {code : List Instr}
    {state computed : MachState} {value : BitVec 32}
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame loc)
    (compute : Runs code [.t4, .t5, .t6, resultReg (ctx.spot loc)] [] state computed)
    (holds : computed.get (resultReg (ctx.spot loc)) = some value) :
    ∃ next,
      target.Straight (code ++ finish (ctx.spot loc)) state next ∧
        target.spotValue next (ctx.spot loc) = some value ∧
        target.PatDone ctx pc base (ctx.spot loc) state next := by
  obtain ⟨dstOk, notSp, -, notScratch⟩ := locOk_spot ok
  generalize ctx.spot loc = dst at dstOk notSp notScratch compute holds ⊢
  obtain ⟨next, run, value, regs, writes, which⟩ :=
    moveTo_runs base _ computed dst (.loc (.reg (resultReg dst))) value
      (body.of_writes compute.writes compute.straight.sp) dstOk
      (fun r e hs => by
        cases e;
        cases dst with
        | reg d => exact absurd hs (notScratch d rfl)
        | slot _ => exact .inl rfl)
      holds
  have regsOk : ∀ r : Reg, r ∈ regs → r ∈ ([.t4, .t5, .t6, resultReg dst] : List Reg) := by
    intro r hr; rcases which r hr with h | ⟨rfl, -⟩ | ⟨h, -⟩
    · cases dst with
      | reg d =>
        have h : r ∈ [d] := h; simp_all [resultReg]
      | slot _ => cases h
    · simp [target, kit, moves, scratch1]
    · change r ∈ [Reg.t5, .t6, .t4] at h;
      rcases (by simpa [List.mem_cons] using h : r = .t5 ∨ r = .t6 ∨ r = .t4) with rfl | rfl |
          rfl <;>
        simp
  have run :=
    (compute.append ⟨run, writes.mono regsOk (fun _ h => h)⟩).mono (by simp) (by simp) (regs' :=
      [.t4, .t5, .t6, resultReg dst]) (words' := target.spotWords base dst)
  refine
    ⟨next, run.straight, value, _, _, run.writes,
      show Reg.sp ∉ [Reg.t4, .t5, .t6, resultReg dst] by simp [Ne.symm notSp], ?_, fun _ hw =>
      .inl hw⟩
  intro (r : Reg) (hr : r ∈ ([.t4, .t5, .t6, resultReg dst] : List Reg))
  rcases (by simpa [List.mem_cons] using hr : r = .t4 ∨ r = .t5 ∨ r = .t6 ∨ r = resultReg dst) with
    rfl | rfl | rfl | rfl
  · exact .inr (.inl (mem_scratch (by simp)))
  · exact .inr (.inl (mem_scratch (by simp)))
  · exact .inr (.inl (mem_scratch (by simp)))
  · cases dst <;>
      first
      | exact .inl (List.mem_singleton_self _)
      | exact .inr (.inl (mem_scratch (by simp [resultReg, scratch0])))

/-! ## Binary operations -/

/-- **A binary operation on two registers** leaves its value in the target register, writing only
it, `t4`, `t5` and `t6`. A division multiplies the machine's quotient by whether the divisor is
nonzero, which `sltu t6, zero, divisor` gives, signed or not; an equality asks whether the
exclusive or is below 1. -/
private theorem binOpCode_runs {state : MachState} {op : BinOp} {dst lhs rhs : Reg} {x y : BitVec 32}
    (hx : state.get lhs = some x) (hy : state.get rhs = some y) (notZero : dst ≠ .zero)
    (notSp : dst ≠ .sp) (rhsNotT5 : rhs ≠ .t5) (rhsNotT4 : rhs ≠ .t4) :
    ∃ next,
      Runs (binOpCode op dst lhs rhs) [.t4, .t5, .t6, dst] [] state next ∧
        next.get dst = some (op.eval x y) := by
  unfold binOpCode;
  cases hop : regOpOf op with
  | some regOp =>
    refine
      ⟨_, (Runs.reg (op := regOp) hx hy notSp).mono (by simp) (by simp), by
        cases op <;> cases hop <;> simp [notZero] <;> rfl⟩
  | none =>
    have toNat_zero : ∀ z : BitVec 32, z.toNat = 0 ↔ z = 0 := fun _ => by simp [BitVec.toNat_eq]
    have xor := Runs.reg (op := .xor) (dst := .t5) hx hy (by decide)
    cases op <;> simp only [regOpOf, reduceCtorEq] at hop <;> dsimp only
    case udiv | urem | sdiv |
      srem =>
      refine
        ⟨_,
          (((Runs.reg (op := _) (dst := .t5) hx hy (by decide)).append
                    (Runs.reg (op := .sltu) (dst := .t6) (rhs := rhs) (y := y)
                      (state.setReg .t5 _).get_zero (by simp [rhsNotT5, hy]) (by decide))).append
                (Runs.reg (op := .mul) (lhs := .t5) (rhs := .t6) (y := RegOp.sltu.eval 0 y)
                  (by
                    simp; exact rfl)
                  (by simp) notSp)).mono
            (by simp) (by simp),
          ?_⟩
      by_cases zero : y = 0#32 <;>
        simp [notZero, RegOp.eval, Flat.BinOp.eval, zero, Nat.pos_iff_ne_zero, toNat_zero]
    case
      eq =>
      refine
        ⟨_,
          (xor.append
                (Runs.imm (op := .sltiu) (dst := dst) (src := .t5) (imm := 1) (x :=
                  RegOp.xor.eval x y) (by simp) notSp)).mono
            (by simp) (by simp),
          ?_⟩
      by_cases same : x = y <;>
        simp [notZero, RegOp.eval, ImmOp.eval, Flat.BinOp.eval, same, toNat_zero, -BitVec.toNat_xor,
          BitVec.xor_eq_zero_iff]
    case
      ne =>
      refine
        ⟨_,
          (xor.append
                (Runs.reg (op := .sltu) (dst := dst) (rhs := .t5) (y := RegOp.xor.eval x y)
                  (state.setReg .t5 _).get_zero (by simp) notSp)).mono
            (by simp) (by simp),
          ?_⟩
      by_cases same : x = y <;>
        simp [notZero, RegOp.eval, Flat.BinOp.eval, same, Nat.pos_iff_ne_zero, toNat_zero,
          -BitVec.toNat_xor, BitVec.xor_eq_zero_iff]
    case ule |
      sle =>
      refine
        ⟨_,
          ((Runs.reg (op := _) (dst := dst) hy hx notSp).append
                (Runs.imm (op := .xori) (dst := dst) (src := dst) (imm := 1)
                  (by
                    simp [notZero]; exact rfl)
                  notSp)).mono
            (by simp) (by simp),
          ?_⟩
      simp [notZero, RegOp.eval, ImmOp.eval, Flat.BinOp.eval, BitVec.slt, BitVec.sle]
      split <;> simp <;> omega
    case rol32 =>
      let k : BitVec 32 := y &&& BitVec.ofNat 32 31
      let nk : BitVec 32 := BitVec.ofNat 32 32 - k
      have hk : k.toNat = y.toNat % 32 := by
        simp only [k, BitVec.toNat_and, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by decide), show (31 : Nat) = 2 ^ 5 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]
      have hnk : nk.toNat = 32 - y.toNat % 32 := by
        have hkl : k.toNat < 32 := by
          rw [hk]; exact Nat.mod_lt _ (by decide)
        simp only [nk, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      have hval :
        ((x <<< (k.toNat % 32)) ||| (x >>> (nk.toNat % 32))) = Flat.BinOp.eval .rol32 x y := by
        have hkl : k.toNat < 32 := by
          rw [hk]; exact Nat.mod_lt _ (by decide)
        have hk32 : k.toNat % 32 = y.toNat % 32 := by omega
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
          BitVec.getLsbD_ofNat, hk32, Flat.BinOp.eval, Nat.testBit_or, Nat.testBit_mod_two_pow,
          Nat.testBit_shiftLeft, Nat.testBit_shiftRight, hi]
        dsimp only [BitVec.getLsbD]
        by_cases hy0 : y.toNat % 32 = 0
        · have hnk0 : nk.toNat % 32 = 0 := by rw [hnk, hy0]
          simp [hy0, hnk0, hi, show ¬(32 + i < 32) by omega]
        · have hnk32 : nk.toNat % 32 = 32 - y.toNat % 32 := by
            rw [hnk]; exact Nat.mod_eq_of_lt (by omega)
          rw [hnk32]
          by_cases hik : y.toNat % 32 ≤ i
          · have hbig : x.toNat.testBit (32 - y.toNat % 32 + i) = false :=
              Nat.testBit_lt_two_pow
                (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
            simp [hik, hbig, show ¬(i < y.toNat % 32) by omega, show i - y.toNat % 32 < 32 by omega]
          · simp [hik, show i < y.toNat % 32 by omega,
              show i + (32 - y.toNat % 32) < 32 by omega, Nat.add_comm (32 - y.toNat % 32) i]
      have r1 :=
        Runs.imm (op := .addi) (dst := .t4) (src := lhs) (imm := 0) hx (by decide)
      have r2 :=
        r1.append
          (Runs.imm (op := .addi) (dst := .t5) (src := .zero) (x := 0) (MachState.get_zero _)
            (by decide) (imm := 31))
      have r3 :=
        r2.append
          (Runs.reg (op := .and) (dst := .t5) (lhs := rhs) (rhs := .t5) (x := y)
            (y := ImmOp.addi.eval 0 31)
            (by simp [rhsNotT4, rhsNotT5, hy]) (by simp) (by decide))
      have r4 :=
        r3.append
          (Runs.imm (op := .addi) (dst := .t6) (src := .zero) (x := 0) (MachState.get_zero _)
            (by decide) (imm := 32))
      have r5 :=
        r4.append
          (Runs.reg (op := .sub) (dst := .t6) (lhs := .t6) (rhs := .t5)
            (x := ImmOp.addi.eval 0 32) (y := k) (by simp)
            (by simp [k, RegOp.eval, ImmOp.eval]) (by decide))
      have r6 :=
        r5.append
          (Runs.reg (op := .sll) (dst := .t5) (lhs := .t4) (rhs := .t5) (x := x) (y := k)
            (by simp [ImmOp.eval]) (by simp [k, RegOp.eval, ImmOp.eval]) (by decide))
      have r7 :=
        r6.append
          (Runs.reg (op := .srl) (dst := .t6) (lhs := .t4) (rhs := .t6) (x := x) (y := nk)
            (by simp [ImmOp.eval]) (by simp [nk, k, RegOp.eval, ImmOp.eval]) (by decide))
      have r8 :=
        r7.append
          (Runs.reg (op := .or) (dst := dst) (lhs := .t5) (rhs := .t6)
            (x := x <<< (k.toNat % 32)) (y := x >>> (nk.toNat % 32))
            (by simp [RegOp.eval]) (by simp [RegOp.eval]) notSp)
      refine ⟨_, r8.mono (by simp) (by simp), ?_⟩
      simp [notZero, RegOp.eval, hval]

/-- An addition or subtraction of a small constant by `addi` computes the operation. -/
private theorem addImmOf_eval {state : MachState} {op : BinOp} {rhs : Src} {imm : Int} {y : BitVec 32}
    (h : addImmOf op rhs = some imm) (hy : target.srcValue state rhs = some y) (x : BitVec 32) :
    ImmOp.addi.eval x imm = op.eval x y := by
  rcases rhs with _ | v
  · cases op <;> cases h
  · cases hy;
    cases op <;> simp only [addImmOf] at h <;>
      first
      | cases h
      |
        (split at h <;> cases h;
         exact
           BitVec.eq_of_toNat_eq
             (by
               simp only [ImmOp.eval, Flat.BinOp.eval, wordOf32, Backend.wordOf, BitVec.toNat_add,
                 BitVec.toNat_sub, BitVec.toNat_ofInt, BitVec.toNat_ofNat];
               omega))

/-- **A binary operation runs**, as `Patterns.bin_runs` says for RISC-V 32: the operands into
registers, the operation, or `addi` of a small constant, and the result to the destination. -/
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
  intro ctx pc base (state : MachState) dst op lhs rhs x y body dstOk lhsOk rhsOk hx hy _ _
  obtain ⟨-, notSp, notZero, -⟩ := locOk_spot dstOk
  obtain ⟨next, run, holds, done⟩ :
    ∃ next,
      target.Straight (selectBin (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs)) state next ∧
        target.spotValue next (ctx.spot dst) = some (op.eval x y) ∧
        target.PatDone ctx pc base (ctx.spot dst) state next :=
    by
    dsimp only [selectBin];
    cases himm : addImmOf op (ctx.src rhs) with
    | some imm =>
      obtain ⟨lhsIn, runLhs, holdsLhs⟩ := toReg_runs (.inl rfl) hx
      exact
        finish_runs pc body dstOk
          ((runLhs.append
                (Runs.imm (op := .addi) (dst := resultReg (ctx.spot dst)) (imm := imm) holdsLhs
                  notSp)).mono
            (by simp) (by simp))
          (by simp [notZero, addImmOf_eval himm hy])
    | none =>
      obtain ⟨both, runBoth, holdsLhs, holdsRhs⟩ :=
        toReg_two (.inl ⟨rfl, rfl⟩) (operandOk_reg lhsOk) (operandOk_reg rhsOk) ⟨hx, hy⟩
      obtain ⟨computed, compute, value⟩ :=
        binOpCode_runs (op := op) holdsLhs holdsRhs notZero notSp
          (List.ne_of_not_mem_cons
            (toReg_not_mem (operandOk_reg rhsOk) (regs := [.t5]) (by decide)))
          (List.ne_of_not_mem_cons
            (toReg_not_mem (operandOk_reg rhsOk) (regs := [.t4]) (by decide)))
      exact finish_runs pc body dstOk ((runBoth.append compute).mono (by simp) (by simp)) value
  have steps :=
    run.codeSteps (code := selectBin (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs)) (start := 0)
      (fun _ h => by simp [List.getElem?_eq_getElem h])
      ⟨base, body.sp, Nat.le_refl _, Nat.le_refl _⟩
  exact ⟨_, next, Nat.le_refl _, by rwa [Nat.zero_add] at steps, run.sp.trans body.sp, holds, done⟩

/-! ## Frame addresses, loads, stores and conditional jumps -/

/-- **The address of a frame word goes to the destination**, through `t6` when the offset does not
fit 12 bits. -/
public theorem frameAddr_runs :
    ∀ (ctx : SelCtx) pc base state dst total code,
      target.kit.frameAddr ctx (ctx.spot dst) total = .ok code →
        target.InBody base ctx.frame.stackBytes state →
        target.LocOk ctx.frame dst →
        ∃ next,
          target.Straight code state next ∧
            target.spotValue next (ctx.spot dst) = some (BitVec.ofNat 32 (base.toNat + total)) ∧
            target.PatDone ctx pc base (ctx.spot dst) state next := by
  intro ctx pc base (state : MachState) dst total code hcode body dstOk; cases hcode
  obtain ⟨-, notSp, notZero, -⟩ := locOk_spot dstOk; dsimp only [selectFrameAddr]; split
  · exact
      finish_runs pc body dstOk
        ((Runs.imm (op := .addi) (imm := total) (by exact body.sp) notSp).mono (by simp) (by simp))
        (by simp [notZero, ImmOp.eval, ← BitVec.toNat_inj])
  · obtain ⟨built, run, holds⟩ := movImm_runs (dst := .t6) (by decide) (by decide) total state
    exact
      finish_runs pc body dstOk
        ((run.append
              (Runs.reg (op := .add) (dst := resultReg (ctx.spot dst)) (lhs := .sp) (rhs := .t6)
                (by
                  rw [run.get (by decide)]; exact body.sp)
                holds notSp)).mono
          (by simp) (by simp))
        (by simp [notZero, RegOp.eval, ← BitVec.toNat_inj])

/-- **A load puts the word it reads in the destination**: the address into a register, the load
through `addressFor`, and the result to the destination. -/
public theorem load_runs :
    ∀ (ctx : SelCtx) pc base state dst width addr offset code a value,
      target.kit.load ctx (ctx.spot dst) width (ctx.src addr) offset = .ok code →
        target.InBody base ctx.frame.stackBytes state →
        target.LocOk ctx.frame dst →
        target.OperandOk ctx.frame addr →
        target.srcValue state (ctx.src addr) = some a →
        loadWord 32 (target.mem state) width.bytes (effectiveAddr a offset) = some value →
        ∃ next,
          target.Straight code state next ∧
            target.spotValue next (ctx.spot dst) = some value ∧
            target.PatDone ctx pc base (ctx.spot dst) state next := by
  intro ctx pc base (state : MachState) dst width addr offset code a value hcode body dstOk addrOk
    ha loaded
  cases hmw : MemWidth.ofFlat? width with
  | none => simp [kit, hmw, Backend.SelCtx.refuse] at hcode
  | some mw =>
    simp only [kit, hmw, Except.ok.injEq] at hcode; subst hcode
    obtain ⟨-, notSp, notZero, -⟩ := locOk_spot dstOk
    obtain ⟨addrIn, runAddr, holdsAddr⟩ := toReg_runs (.inl rfl) ha
    have loaded' :
        loadWord 32 addrIn.mem mw.bytes (a + BitVec.ofNat 32 offset).toNat = some value := by
      rw [show addrIn.mem = target.mem addrIn from rfl, runAddr.writes.mem_eq,
        MemWidth.ofFlat?_bytes hmw]
      exact loaded
    obtain ⟨read, load, value⟩ :=
      loadAt_runs (width := mw) (toReg_not_mem (operandOk_reg addrOk) (by decide)) notZero notSp
        holdsAddr offset loaded'
    obtain ⟨next, run, holds, done⟩ :=
      finish_runs pc body dstOk ((runAddr.append load).mono (by simp) (by simp)) value
    exact ⟨next, by simpa only [selectLoad, scratch0, List.append_assoc] using run, holds, done⟩

/-- **A store writes the memory as Lin's store does**: the stored word into `t6` or its own
register, the address into `t5` or its own, and the store through `addressFor`. -/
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
  intro ctx base (state : MachState) width addr offset src code a value mem hcode body addrOk srcOk
    ha hv stored
  cases hmw : MemWidth.ofFlat? width with
  | none => simp [kit, hmw, Backend.SelCtx.refuse] at hcode
  | some mw =>
    simp only [kit, hmw, Except.ok.injEq] at hcode; subst hcode
    obtain ⟨writable, rfl⟩ := SelTarget.storeWord_some.mp stored
    obtain ⟨both, runBoth, holdsSrc, holdsAddr⟩ :=
      toReg_two (.inr ⟨rfl, rfl⟩) (operandOk_reg srcOk) (operandOk_reg addrOk) ⟨hv, ha⟩
    have memEq : both.mem = state.mem := runBoth.writes.mem_eq
    have hbytes := MemWidth.ofFlat?_bytes hmw
    obtain ⟨next, store, memNext⟩ :=
      storeAt_runs (width := mw) (toReg_not_mem (operandOk_reg addrOk) (by decide))
        (toReg_not_mem (operandOk_reg srcOk) (by decide)) holdsAddr holdsSrc offset
        (by rw [memEq, hbytes]; exact writable)
    have run := (runBoth.append store).mono (regs' := [.t4, .t5, .t6]) (by simp) (fun _ h => h)
    refine
      ⟨next, by simpa only [selectStore, scratch0, scratch1, List.append_assoc] using run.straight,
        by rw [target_mem, memNext, memEq, hbytes]; rfl, fun _ => rfl, _,
        run.writes.toRegWrites, fun _ hr => mem_scratch hr⟩

/-- **A conditional jump on a register or frame word** branches when it is nonzero, after
bringing it into a register. -/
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
  intro ctx base (state : MachState) loc l value body locOk holds;
  obtain ⟨next, run, holdsReg⟩ :=
    toReg_runs (src := .loc (ctx.spot loc)) (value := value) (.inl rfl) holds
  exact
    ⟨_, .branch .ne (toReg .t5 (.loc (ctx.spot loc))).reg .zero l, _, next, rfl, rfl, run.straight,
      by simp [holdsReg, Cond.eval], _,
      (run.mono (regs' := [.t4, .t5, .t6]) (by simp) (fun _ h => h)).writes, fun _ hr =>
      mem_scratch hr⟩

/-- **A comparison and jump** branches when the comparison holds, after bringing both operands
into registers. -/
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
  intro ctx base (state : MachState) cmp lhs rhs l x y body lhsOk rhsOk hx hy
  obtain ⟨both, run, holdsLhs, holdsRhs⟩ :=
    toReg_two (.inl ⟨rfl, rfl⟩) (operandOk_reg lhsOk) (operandOk_reg rhsOk) ⟨hx, hy⟩
  cases cmp <;>
    refine
      ⟨_, _, _, both, rfl, rfl, run.straight, ?_, _, run.writes, fun _ hr => mem_scratch hr⟩ <;>
    simp [scratch0, scratch1, holdsLhs, holdsRhs, Cond.eval, Lin.Cmp.eval] <;>
    omega

end Millipede.RV32
