module

public import Millipede.Target.RV.SelPatterns

/-!
# Shared RISC-V patterns of the body on the machine

`bin_runs`, `frameAddr_runs`, `load_runs`, `store_runs`, `jnz_runs`, and `jcmp_runs` for any
`TargetSpec W xlen`, plus `rol32_runs_32`, `rol32_runs_64`, and `divRem_runs` extracted from
`binOpCode_runs`.
-/

namespace Millipede.RV

open Millipede.Lin (Loc)
open Millipede.Flat (BinOp Width)
open Millipede.Backend (SelTarget Spot Src wordOf)

/-! ## Operands -/

/-- A register an operand selection accepts is allocatable. -/
private theorem operandOk_reg {W : Type} {xlen : Nat} {spec : TargetSpec W xlen} {ctx : SelCtx}
    {op : Lin.Operand (Loc Reg)} (ok : spec.target.OperandOk ctx.frame op) :
    ∀ r, ctx.src op = .loc (.reg r) → r ∈ regConv.allocatable := by
  intro r e; rcases op with (_ | _) | _ <;> simp [Backend.SelCtx.src, Backend.SelCtx.spot] at e
  subst e; exact ok

/-- The scratch registers are `t4`, `t5` and `t6`. -/
private theorem mem_scratch {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) {r : Reg}
    (h : r ∈ [Reg.t4, .t5, .t6]) : r ∈ spec.target.kit.conv.scratch := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> exact show _ ∈ regConv.scratch by decide

/-- A location selection accepts is a spot a move may write, whose register is neither `sp`,
`zero` nor scratch. -/
private theorem locOk_spot {W : Type} {xlen : Nat} {spec : TargetSpec W xlen} {ctx : SelCtx}
    {loc : Loc Reg} (ok : spec.target.LocOk ctx.frame loc) :
    spec.target.DstOk ctx.frame.stackBytes (ctx.spot loc) ∧
      resultReg (ctx.spot loc) ≠ .sp ∧
      resultReg (ctx.spot loc) ≠ .zero ∧ ∀ r, ctx.spot loc = .reg r → r ∉ regConv.scratch := by
  cases loc with
  | reg r =>
    have h := allocatable_ne ok
    exact ⟨.inl ok, h.2.1, h.1, fun _ e => by cases e; exact h.2.2⟩
  | stack n =>
    have hwb : spec.wordBytes ≤ 16 := by
      rcases spec.xlen_eq with rfl | rfl <;> rw [spec.wordBytes_eq] <;> decide
    have := ctx.frame.spill_below_data n ok
    have := SelTarget.dataOffset_le ctx.frame
    have hstack : ctx.frame.bodyBytes + 16 ≤ ctx.frame.stackBytes := by
      simp [Backend.Frame.stackBytes, Backend.Frame.rbpOffset]
    refine ⟨by simp only [SelTarget.DstOk, TargetSpec.target_wordBytes, Backend.SelCtx.spot]; omega,
      ?_, ?_, fun _ e => by cases e⟩ <;>
      simp [Backend.SelCtx.spot, resultReg, scratch0]

/-- The register `toReg` brings an operand into is no scratch register but `scratch`. -/
private theorem toReg_not_mem {W : Type} {xlen : Nat} (spec : TargetSpec W xlen)
    {scratch : Reg} {src : Src}
    (regOk : ∀ r, src = .loc (.reg r) → r ∈ regConv.allocatable) {regs : List Reg}
    (others : ∀ r ∈ regs, r ∈ [Reg.t4, .t5, .t6] ∧ r ≠ scratch) :
    (toRegWith xlen spec.nDigits spec.wordWidth scratch src).reg ∉ regs :=
  fun mem => by
  have other := others _ mem; rcases src with (r | _) | _
  · exact (allocatable_ne (regOk r rfl)).2.2 (mem_scratch spec other.1)
  · exact other.2 rfl
  · simp only [toRegWith] at other
    split at other
    · rcases other with ⟨h1, _⟩; dsimp at h1; revert h1; decide
    · exact other.2 rfl

/-- **Two operands come into registers**, the first through `first` and then the second through
`second`, the other scratch register: the second reads its source as before, and does not write
the first's register. -/
private theorem toReg_two {W : Type} {xlen : Nat} {spec : TargetSpec W xlen}
    {state : MachState xlen} {first second : Reg}
    (scratch : first = .t5 ∧ second = .t6 ∨ first = .t6 ∧ second = .t5) {a b : Src}
    {x y : BitVec xlen} (aReg : ∀ r, a = .loc (.reg r) → r ∈ regConv.allocatable)
    (bReg : ∀ r, b = .loc (.reg r) → r ∈ regConv.allocatable)
    (held : spec.target.srcValue state a = some x ∧ spec.target.srcValue state b = some y) :
    ∃ next,
      Runs spec ((toRegWith xlen spec.nDigits spec.wordWidth first a).code ++
          (toRegWith xlen spec.nDigits spec.wordWidth second b).code) [.t4, .t5, .t6] [] state next ∧
        next.get (toRegWith xlen spec.nDigits spec.wordWidth first a).reg = some x ∧
        next.get (toRegWith xlen spec.nDigits spec.wordWidth second b).reg = some y := by
  rcases scratch with ⟨h1, h2⟩ | ⟨h1, h2⟩
  all_goals
    obtain ⟨one, runA, holdsA⟩ := toReg_runs (spec := spec) (scratch := first) (by simp [h1]) held.1
    have keptB : spec.target.srcValue one b = some y := by
      rcases b with (r | o) | v
      · exact (runA.get (toReg_not_mem spec (scratch := second) bReg (by simp [h1, h2]))).trans
          held.2
      · rw [← held.2]
        show spec.target.spotValue one (.slot o) = spec.target.spotValue state (.slot o)
        rw [spotValue_slot, spotValue_slot, show one.get .sp = state.get .sp from runA.straight.sp,
          show one.mem = state.mem from runA.writes.mem_eq]
      · exact held.2
    obtain ⟨two, runB, holdsB⟩ := toReg_runs (spec := spec) (scratch := second) (by simp [h2]) keptB
    exact
      ⟨two, (runA.append runB).mono (by simp [h1, h2]) (by simp),
        (runB.get (toReg_not_mem spec (scratch := first) aReg (by simp [h1, h2]))).trans holdsA,
        holdsB⟩

/-! ## What a pattern changes -/

/-- **A result goes to its destination**: code that leaves a word in the pattern's register and
writes only scratch registers and that register, then the move that ends the pattern, puts the
word in the destination and changes what such a pattern may change. -/
private theorem finish_runs {W : Type} {xlen : Nat} {spec : TargetSpec W xlen}
    {ctx : SelCtx} (pc : Nat) {loc : Loc Reg} {base : BitVec xlen} {code : List (Instr W)}
    {state computed : MachState xlen} {value : BitVec xlen}
    (body : spec.target.InBody base ctx.frame.stackBytes state) (ok : spec.target.LocOk ctx.frame loc)
    (compute : Runs spec code [.t4, .t5, .t6, resultReg (ctx.spot loc)] [] state computed)
    (holds : computed.get (resultReg (ctx.spot loc)) = some value) :
    ∃ next,
      spec.target.Straight (code ++ finishWith xlen spec.nDigits spec.wordWidth (ctx.spot loc))
          state next ∧
        spec.target.spotValue next (ctx.spot loc) = some value ∧
        spec.target.PatDone ctx pc base (ctx.spot loc) state next := by
  obtain ⟨dstOk, notSp, -, notScratch⟩ := locOk_spot ok
  generalize ctx.spot loc = dst at dstOk notSp notScratch compute holds ⊢
  obtain ⟨next, run, value, regs, writes, which⟩ :=
    moveTo_runs spec base _ computed dst (.loc (.reg (resultReg dst))) value
      (body.of_writes compute.writes compute.straight.sp) dstOk
      (fun r e hs => by
        cases e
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
    · simp [TargetSpec.target, TargetSpec.kit, kitWith, movesWith, scratch1]
    · change r ∈ [Reg.t5, .t6, .t4] at h
      rcases (by simpa [List.mem_cons] using h : r = .t5 ∨ r = .t6 ∨ r = .t4) with rfl | rfl |
          rfl <;>
        simp
  have run :=
    (compute.append ⟨run, writes.mono regsOk (fun _ h => h)⟩).mono (by simp) (by simp) (regs' :=
      [.t4, .t5, .t6, resultReg dst]) (words' := spec.target.spotWords base dst)
  refine
    ⟨next, run.straight, value, _, _, run.writes,
      show Reg.sp ∉ [Reg.t4, .t5, .t6, resultReg dst] by simp [Ne.symm notSp], ?_, fun _ hw =>
      .inl hw⟩
  intro (r : Reg) (hr : r ∈ ([.t4, .t5, .t6, resultReg dst] : List Reg))
  rcases (by simpa [List.mem_cons] using hr : r = .t4 ∨ r = .t5 ∨ r = .t6 ∨ r = resultReg dst) with
    rfl | rfl | rfl | rfl
  · exact .inr (.inl (mem_scratch spec (by simp)))
  · exact .inr (.inl (mem_scratch spec (by simp)))
  · exact .inr (.inl (mem_scratch spec (by simp)))
  · cases dst <;>
      first
      | exact .inl (List.mem_singleton_self _)
      | exact .inr (.inl (mem_scratch spec (by simp [resultReg, scratch0])))

/-! ## Binary operations -/

/-- The 3-instruction masked division/remainder sequence computes `op.eval x y`. -/
private theorem divRem_runs {W : Type} {xlen : Nat} {spec : TargetSpec W xlen}
    {state : MachState xlen} {op : BinOp} {drOp : RegOp} {dst lhs rhs : Reg} {x y : BitVec xlen}
    (hdr : divRemOpOf op = some drOp) (hx : state.get lhs = some x) (hy : state.get rhs = some y)
    (notZero : dst ≠ .zero) (notSp : dst ≠ .sp) (rhsNotT5 : rhs ≠ .t5) :
    ∃ next,
      Runs spec [.reg drOp scratch0 lhs rhs, .reg .sltu scratch1 .zero rhs,
          .reg .mul dst scratch0 scratch1] [.t4, .t5, .t6, dst] [] state next ∧
        next.get dst = some (op.eval x y) := by
  have toNat_zero : ∀ z : BitVec xlen, z.toNat = 0 ↔ z = 0 := fun _ => by simp [BitVec.toNat_eq]
  have r1 : Runs spec [.reg drOp .t5 lhs rhs] [.t5] [] state
      (state.setReg .t5 (RegOp.eval xlen drOp x y)) :=
    Runs.reg hx hy (by decide)
  have r2 := r1.append
    (Runs.reg (spec := spec) (op := .sltu) (dst := .t6) (rhs := rhs) (y := y)
      (state.setReg .t5 _).get_zero (by simp [rhsNotT5, hy]) (by decide))
  have r3 := r2.append
    (Runs.reg (spec := spec) (op := .mul) (dst := dst) (lhs := .t5) (rhs := .t6)
      (x := RegOp.eval xlen drOp x y) (y := RegOp.eval xlen .sltu 0 y)
      (by simp) (by simp) notSp)
  refine ⟨_, r3.mono (by simp) (by simp), ?_⟩
  cases op <;> simp only [divRemOpOf, Option.some.injEq, reduceCtorEq] at hdr <;> subst hdr
  all_goals
    by_cases zero : y = 0#xlen <;>
      simp [notZero, RegOp.eval, Flat.BinOp.eval, zero, Nat.pos_iff_ne_zero, toNat_zero]

/-- Helper for `rol32`: masking by `31` gives `y.toNat % 32` and subtracting from `32` gives
`32 - y.toNat % 32`. -/
private theorem rol32_shift_counts {xlen : Nat} (hx : 6 ≤ xlen) (y : BitVec xlen) :
    (y &&& BitVec.ofNat xlen 31).toNat = y.toNat % 32 ∧
      (BitVec.ofNat xlen 32 - (y &&& BitVec.ofNat xlen 31)).toNat = 32 - y.toNat % 32 := by
  have h32 : 32 < 2 ^ xlen :=
    Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 6) (Nat.pow_le_pow_right (by decide) hx)
  have hk : (y &&& BitVec.ofNat xlen 31).toNat = y.toNat % 32 := by
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), show (31 : Nat) = 2 ^ 5 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hkl : (y &&& BitVec.ofNat xlen 31).toNat < 32 := by rw [hk]; exact Nat.mod_lt _ (by decide)
  refine ⟨hk, ?_⟩
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32]; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32, hk]

/-- **32-bit `rol32` on RV32** rotates `x` left by `y % 32`. -/
public theorem rol32_runs_32 {W : Type} (spec : TargetSpec W 32)
    (hrol : spec.rol32Code = fun target lhs rhs =>
      [.imm .addi .t4 lhs 0, .imm .addi .t5 .zero 31, .reg .and .t5 rhs .t5,
        .imm .addi .t6 .zero 32, .reg .sub .t6 .t6 .t5, .reg .sll .t5 .t4 .t5,
        .reg .srl .t6 .t4 .t6, .reg .or target .t5 .t6])
    {state : MachState 32} {dst lhs rhs : Reg} {x y : BitVec 32}
    (hx : state.get lhs = some x) (hy : state.get rhs = some y) (notZero : dst ≠ .zero)
    (notSp : dst ≠ .sp) (rhsNotT5 : rhs ≠ .t5) (rhsNotT4 : rhs ≠ .t4) :
    ∃ next,
      Runs spec (spec.rol32Code dst lhs rhs) [.t4, .t5, .t6, dst] [] state next ∧
        next.get dst = some (BinOp.eval .rol32 x y) := by
  let k : BitVec 32 := y &&& BitVec.ofNat 32 31
  let nk : BitVec 32 := BitVec.ofNat 32 32 - k
  obtain ⟨hk, hnk⟩ := rol32_shift_counts (by decide) y
  have hkl : k.toNat < 32 := by rw [hk]; exact Nat.mod_lt _ (by decide)
  have hval :
      ((x <<< (k.toNat % 32)) ||| (x >>> (nk.toNat % 32))) = Flat.BinOp.eval .rol32 x y := by
    have hk32 : k.toNat % 32 = y.toNat % 32 := by rw [hk]; omega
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
  have r1 := Runs.imm (spec := spec) (op := .addi) (dst := .t4) (src := lhs) (imm := 0) hx
    (by decide)
  have r2 := r1.append (Runs.imm (spec := spec) (op := .addi) (dst := .t5) (src := .zero) (x := 0)
    (MachState.get_zero _) (by decide) (imm := 31))
  have r3 := r2.append (Runs.reg (spec := spec) (op := .and) (dst := .t5) (lhs := rhs)
    (rhs := .t5) (x := y) (y := ImmOp.eval 32 .addi 0 31)
    (by simp [rhsNotT4, rhsNotT5, hy]) (by simp) (by decide))
  have r4 := r3.append (Runs.imm (spec := spec) (op := .addi) (dst := .t6) (src := .zero) (x := 0)
    (MachState.get_zero _) (by decide) (imm := 32))
  have r5 := r4.append (Runs.reg (spec := spec) (op := .sub) (dst := .t6) (lhs := .t6)
    (rhs := .t5) (x := ImmOp.eval 32 .addi 0 32) (y := k) (by simp)
    (by simp [k, RegOp.eval, ImmOp.eval]) (by decide))
  have r6 := r5.append (Runs.reg (spec := spec) (op := .sll) (dst := .t5) (lhs := .t4)
    (rhs := .t5) (x := x) (y := k) (by simp [ImmOp.eval])
    (by simp [k, RegOp.eval, ImmOp.eval]) (by decide))
  have r7 := r6.append (Runs.reg (spec := spec) (op := .srl) (dst := .t6) (lhs := .t4)
    (rhs := .t6) (x := x) (y := nk) (by simp [ImmOp.eval])
    (by simp [nk, k, RegOp.eval, ImmOp.eval]) (by decide))
  have r8 := r7.append (Runs.reg (spec := spec) (op := .or) (dst := dst) (lhs := .t5)
    (rhs := .t6) (x := x <<< (k.toNat % 32)) (y := x >>> (nk.toNat % 32))
    (by simp [RegOp.eval]) (by simp [RegOp.eval]) notSp)
  rw [hrol]
  refine ⟨_, r8.mono (by simp) (by simp), ?_⟩
  simp [notZero, RegOp.eval, hval]

/-- **32-bit `rol32` on RV64** masks `x` and the rotated result to 32 bits. -/
public theorem rol32_runs_64 {W : Type} (spec : TargetSpec W 64)
    (hrol : spec.rol32Code = fun target lhs rhs =>
      [.imm .addi .t4 .zero 1, .slli .t4 .t4 32, .imm .addi .t4 .t4 (-1), .reg .and .t4 lhs .t4,
        .imm .addi .t5 .zero 31, .reg .and .t5 rhs .t5, .imm .addi .t6 .zero 32,
        .reg .sub .t6 .t6 .t5, .reg .sll .t5 .t4 .t5, .reg .srl .t6 .t4 .t6, .reg .or .t5 .t5 .t6,
        .imm .addi .t4 .zero 1, .slli .t4 .t4 32, .imm .addi .t4 .t4 (-1), .reg .and target .t5 .t4])
    {state : MachState 64} {dst lhs rhs : Reg} {x y : BitVec 64}
    (hx : state.get lhs = some x) (hy : state.get rhs = some y) (notZero : dst ≠ .zero)
    (notSp : dst ≠ .sp) (rhsNotT5 : rhs ≠ .t5) (lhsNotT4 : lhs ≠ .t4) (rhsNotT4 : rhs ≠ .t4) :
    ∃ next,
      Runs spec (spec.rol32Code dst lhs rhs) [.t4, .t5, .t6, dst] [] state next ∧
        next.get dst = some (BinOp.eval .rol32 x y) := by
  let m32 : BitVec 64 := BitVec.ofNat 64 (2 ^ 32 - 1)
  let x32 : BitVec 64 := x &&& m32
  let k : BitVec 64 := y &&& BitVec.ofNat 64 31
  let nk : BitVec 64 := BitVec.ofNat 64 32 - k
  obtain ⟨hk, hnk⟩ := rol32_shift_counts (by decide) y
  have hkl : k.toNat < 32 := by rw [hk]; exact Nat.mod_lt _ (by decide)
  have hm32 : ∀ s : MachState 64,
      ∃ s', Runs spec [.imm .addi .t4 .zero 1, .slli .t4 .t4 32, .imm .addi .t4 .t4 (-1)]
          [.t4] [] s s' ∧ s'.get .t4 = some m32 ∧
        (∀ r, r ≠ .t4 → s'.get r = s.get r) := fun s => by
    have s1 : Runs spec [.imm .addi .t4 .zero 1] [.t4] [] s (s.setReg .t4 1) :=
      Runs.imm (spec := spec) (MachState.get_zero _) (by decide)
    have s2 := s1.append (Runs.setReg (spec := spec) (instr := .slli .t4 .t4 32) (dst := .t4)
      (value := BitVec.ofNat 64 (2 ^ 32)) rfl (by simp [execBasic, MachState.setReg, MachState.get])
      (by decide))
    have s3 := s2.append (Runs.imm (spec := spec) (op := .addi) (dst := .t4) (src := .t4)
      (imm := -1) (x := BitVec.ofNat 64 (2 ^ 32)) (by simp) (by decide))
    exact ⟨_, s3.mono (by simp) (by simp),
      by simp [m32, ImmOp.eval],
      fun r hr => s3.get (by simp [hr])⟩
  have hx32 : ∀ i, i < 64 → x32.toNat.testBit i = (decide (i < 32) && x.toNat.testBit i) :=
    fun i hi => by
    simpa only [BitVec.getLsbD] using show x32.getLsbD i = (decide (i < 32) && x.getLsbD i) by
      simp only [x32, m32, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi,
        show (2 ^ 32 - 1 : Nat).testBit i = decide (i < 32) by
          rw [show (2 ^ 32 - 1 : Nat) = 2 ^ 32 - 1 from rfl, Nat.testBit_two_pow_sub_one]]
      cases hi32 : decide (i < 32) <;> simp
  have hval :
      (((x32 <<< (k.toNat % 64)) ||| (x32 >>> (nk.toNat % 64))) &&& m32) =
        Flat.BinOp.eval .rol32 x y := by
    have hk64 : k.toNat % 64 = y.toNat % 32 := by rw [hk]; omega
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, hk64, m32, Flat.BinOp.eval,
      Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, hi,
      show (2 ^ 32 - 1 : Nat).testBit i = decide (i < 32) by
        rw [show (2 ^ 32 - 1 : Nat) = 2 ^ 32 - 1 from rfl, Nat.testBit_two_pow_sub_one]]
    by_cases hi32 : i < 32
    · simp only [hi32, decide_true, Bool.true_and, Bool.and_true]
      by_cases hy0 : y.toNat % 32 = 0
      · have hnk0 : nk.toNat % 64 = 32 := by rw [hnk, hy0]
        simp [hy0, hnk0, hx32 i hi, hi32, hx32 (32 + i) (by omega),
          show ¬(32 + i < 32) by omega, BitVec.getLsbD]
      · have hnk64 : nk.toNat % 64 = 32 - y.toNat % 32 := by
          rw [hnk]; exact Nat.mod_eq_of_lt (by omega)
        rw [hnk64]
        by_cases hik : y.toNat % 32 ≤ i
        · have h1 : i - y.toNat % 32 < 64 := by omega
          simp [hik, hx32 (i - y.toNat % 32) h1,
            show i - y.toNat % 32 < 32 by omega,
            show ¬(32 - y.toNat % 32 + i < 32) by omega,
            show ¬(i < y.toNat % 32) by omega,
            hx32 (32 - y.toNat % 32 + i) (by omega), BitVec.getLsbD]
        · have h2 : 32 - y.toNat % 32 + i < 64 := by omega
          simp [hik, show i < y.toNat % 32 by omega,
            show 32 - y.toNat % 32 + i < 32 by omega,
            hx32 (32 - y.toNat % 32 + i) h2, BitVec.getLsbD]
    · simp [hi32, show ¬(32 - y.toNat % 32 + i < 32) by omega]
  obtain ⟨s1, r1, h1m, h1k⟩ := hm32 state
  have r2 := r1.append (Runs.reg (spec := spec) (op := .and) (dst := .t4) (lhs := lhs)
    (rhs := .t4) (x := x) (y := m32) ((h1k lhs lhsNotT4).trans hx) h1m (by decide))
  have r3 := r2.append (Runs.imm (spec := spec) (op := .addi) (dst := .t5) (src := .zero) (x := 0)
    (MachState.get_zero _) (by decide) (imm := 31))
  have r4 := r3.append (Runs.reg (spec := spec) (op := .and) (dst := .t5) (lhs := rhs)
    (rhs := .t5) (x := y) (y := ImmOp.eval 64 .addi 0 31)
    (by simp [rhsNotT4, rhsNotT5, (h1k rhs rhsNotT4).trans hy]) (by simp) (by decide))
  have r5 := r4.append (Runs.imm (spec := spec) (op := .addi) (dst := .t6) (src := .zero) (x := 0)
    (MachState.get_zero _) (by decide) (imm := 32))
  have r6 := r5.append (Runs.reg (spec := spec) (op := .sub) (dst := .t6) (lhs := .t6)
    (rhs := .t5) (x := ImmOp.eval 64 .addi 0 32) (y := k) (by simp)
    (by simp [k, RegOp.eval, ImmOp.eval]) (by decide))
  have r7 := r6.append (Runs.reg (spec := spec) (op := .sll) (dst := .t5) (lhs := .t4)
    (rhs := .t5) (x := x32) (y := k) (by simp [x32, RegOp.eval])
    (by simp [k, RegOp.eval, ImmOp.eval]) (by decide))
  have r8 := r7.append (Runs.reg (spec := spec) (op := .srl) (dst := .t6) (lhs := .t4)
    (rhs := .t6) (x := x32) (y := nk) (by simp [x32, RegOp.eval])
    (by simp [nk, k, RegOp.eval, ImmOp.eval]) (by decide))
  have r9 := r8.append (Runs.reg (spec := spec) (op := .or) (dst := .t5) (lhs := .t5)
    (rhs := .t6) (x := x32 <<< (k.toNat % 64)) (y := x32 >>> (nk.toNat % 64))
    (by simp [RegOp.eval]) (by simp [RegOp.eval]) (by decide))
  obtain ⟨s10, r10_step, h10m, h10k⟩ := hm32 _
  have r10 := r9.append r10_step
  have r11 := r10.append (Runs.reg (spec := spec) (op := .and) (dst := dst) (lhs := .t5)
    (rhs := .t4) (x := (x32 <<< (k.toNat % 64)) ||| (x32 >>> (nk.toNat % 64))) (y := m32)
    (by simp [h10k .t5 (by decide), RegOp.eval]) h10m notSp)
  rw [hrol]
  refine ⟨_, r11.mono (by simp) (by simp), ?_⟩
  simp [notZero, RegOp.eval, hval]

/-- **A binary operation on two registers** leaves its value in the target register, writing only
it, `t4`, `t5` and `t6`. -/
private theorem binOpCode_runs {W : Type} {xlen : Nat} {spec : TargetSpec W xlen}
    (hrol : ∀ {state : MachState xlen} {dst lhs rhs : Reg} {x y : BitVec xlen},
      state.get lhs = some x → state.get rhs = some y → dst ≠ .zero → dst ≠ .sp →
        rhs ≠ .t5 → lhs ≠ .t4 → rhs ≠ .t4 →
        ∃ next, Runs spec (spec.rol32Code dst lhs rhs) [.t4, .t5, .t6, dst] [] state next ∧
          next.get dst = some (BinOp.eval .rol32 x y))
    {state : MachState xlen} {op : BinOp} {dst lhs rhs : Reg} {x y : BitVec xlen}
    (hx : state.get lhs = some x) (hy : state.get rhs = some y) (notZero : dst ≠ .zero)
    (notSp : dst ≠ .sp) (rhsNotT5 : rhs ≠ .t5) (lhsNotT4 : lhs ≠ .t4) (rhsNotT4 : rhs ≠ .t4) :
    ∃ next,
      Runs spec (binOpCodeWith spec.rol32Code op dst lhs rhs) [.t4, .t5, .t6, dst] [] state next ∧
        next.get dst = some (op.eval x y) := by
  unfold binOpCodeWith
  cases hop : regOpOf op with
  | some regOp =>
    refine ⟨_, (Runs.reg (spec := spec) (op := regOp) hx hy notSp).mono (by simp) (by simp), by
      cases op <;> cases hop <;> simp [notZero, RegOp.eval, Flat.BinOp.eval]⟩
  | none =>
    cases hdr : divRemOpOf op with
    | some drOp => exact divRem_runs hdr hx hy notZero notSp rhsNotT5
    | none =>
      have toNat_zero : ∀ z : BitVec xlen, z.toNat = 0 ↔ z = 0 := fun _ => by simp [BitVec.toNat_eq]
      have xor := Runs.reg (spec := spec) (op := .xor) (dst := .t5) hx hy (by decide)
      cases op <;> simp only [regOpOf, divRemOpOf, reduceCtorEq] at hop hdr <;> dsimp only
      case eq =>
        refine
          ⟨_,
            (xor.append
                  (Runs.imm (spec := spec) (op := .sltiu) (dst := dst) (src := .t5) (imm := 1)
                    (x := RegOp.eval xlen .xor x y) (by simp) notSp)).mono
              (by simp) (by simp),
            ?_⟩
        have h1mod : 1 % 2 ^ xlen = 1 :=
          Nat.mod_eq_of_lt (by rcases spec.xlen_eq with rfl | rfl <;> decide)
        by_cases same : x = y <;>
          simp [notZero, RegOp.eval, ImmOp.eval, Flat.BinOp.eval, same, h1mod, toNat_zero,
            -BitVec.toNat_xor, BitVec.xor_eq_zero_iff]
      case ne =>
        refine
          ⟨_,
            (xor.append
                  (Runs.reg (spec := spec) (op := .sltu) (dst := dst) (rhs := .t5)
                    (y := RegOp.eval xlen .xor x y) (state.setReg .t5 _).get_zero
                    (by simp) notSp)).mono
              (by simp) (by simp),
            ?_⟩
        by_cases same : x = y <;>
          simp [notZero, RegOp.eval, Flat.BinOp.eval, same, Nat.pos_iff_ne_zero, toNat_zero,
            -BitVec.toNat_xor, BitVec.xor_eq_zero_iff]
      case ule | sle =>
        refine
          ⟨_,
            ((Runs.reg (spec := spec) (op := _) (dst := dst) hy hx notSp).append
                  (Runs.imm (spec := spec) (op := .xori) (dst := dst) (src := dst) (imm := 1)
                    (by simp [notZero]; exact rfl) notSp)).mono
              (by simp) (by simp),
            ?_⟩
        simp [notZero, RegOp.eval, ImmOp.eval, Flat.BinOp.eval, BitVec.slt, BitVec.sle]
        split <;> simp <;> omega
      case rol32 => exact hrol hx hy notZero notSp rhsNotT5 lhsNotT4 rhsNotT4

/-- An addition or subtraction of a small constant by `addi` computes the operation. -/
private theorem addImmOf_eval {W : Type} {xlen : Nat} (spec : TargetSpec W xlen)
    {state : MachState xlen} {op : BinOp} {rhs : Src} {imm : Int} {y : BitVec xlen}
    (h : addImmOfWith xlen op rhs = some imm) (hy : spec.target.srcValue state rhs = some y)
    (x : BitVec xlen) :
    ImmOp.eval xlen .addi x imm = op.eval x y := by
  rcases rhs with _ | v
  · cases op <;> cases h
  · cases hy
    cases op <;> simp only [addImmOfWith] at h <;>
      first
      | cases h
      | (split at h <;> cases h
         exact BitVec.eq_of_toNat_eq (by
           simp only [ImmOp.eval, Flat.BinOp.eval, wordOf, BitVec.toNat_add, BitVec.toNat_sub,
             BitVec.toNat_ofInt, BitVec.toNat_ofNat]
           rcases spec.xlen_eq with rfl | rfl <;> omega))

/-- Shared signature of `bin_runs` for any RISC-V `TargetSpec`. -/
public abbrev BinRuns {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) : Prop :=
  ∀ (ctx : SelCtx) pc base state dst op lhs rhs x y,
    spec.target.InBody base ctx.frame.stackBytes state →
      spec.target.LocOk ctx.frame dst →
      spec.target.OperandOk ctx.frame lhs →
      spec.target.OperandOk ctx.frame rhs →
      spec.target.srcValue state (ctx.src lhs) = some x →
      spec.target.srcValue state (ctx.src rhs) = some y →
      spec.target.KeptHeld ctx pc (ctx.spot dst) state →
      (spec.target.kit.frameConv.needsSaves (.bin dst op lhs rhs) = true →
        ctx.frame.saveSlots = spec.target.kit.saveOrder.length) →
      ∃ steps next,
        steps ≤ (spec.target.kit.bin ctx pc (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs)).length ∧
          spec.target.CodeStepsIn (spec.target.kit.bin ctx pc (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs))
            base.toNat base.toNat steps 0 state
            (spec.target.kit.bin ctx pc (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs)).length next ∧
          spec.target.regs next spec.target.sp = some base ∧
          spec.target.spotValue next (ctx.spot dst) = some (op.eval x y) ∧
          spec.target.PatDone ctx pc base (ctx.spot dst) state next

/-- **A binary operation runs**, as `Patterns.bin_runs` says for RISC-V. -/
public theorem bin_runs {W : Type} {xlen : Nat} (spec : TargetSpec W xlen)
    (hrol : ∀ {state : MachState xlen} {dst lhs rhs : Reg} {x y : BitVec xlen},
      state.get lhs = some x → state.get rhs = some y → dst ≠ .zero → dst ≠ .sp →
        rhs ≠ .t5 → lhs ≠ .t4 → rhs ≠ .t4 →
        ∃ next, Runs spec (spec.rol32Code dst lhs rhs) [.t4, .t5, .t6, dst] [] state next ∧
          next.get dst = some (BinOp.eval .rol32 x y)) :
    BinRuns spec := by
  intro ctx pc base (state : MachState xlen) dst op lhs rhs x y body dstOk lhsOk rhsOk hx hy _ _
  obtain ⟨-, notSp, notZero, -⟩ := locOk_spot dstOk
  obtain ⟨next, run, holds, done⟩ :
    ∃ next,
      spec.target.Straight
          (selectBinWith xlen spec.nDigits spec.wordWidth spec.rol32Code
            (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs)) state next ∧
        spec.target.spotValue next (ctx.spot dst) = some (op.eval x y) ∧
        spec.target.PatDone ctx pc base (ctx.spot dst) state next := by
    dsimp only [selectBinWith]
    cases himm : addImmOfWith xlen op (ctx.src rhs) with
    | some imm =>
      obtain ⟨lhsIn, runLhs, holdsLhs⟩ := toReg_runs (spec := spec) (.inl rfl) hx
      exact finish_runs pc body dstOk
        ((runLhs.append (Runs.imm (spec := spec) (op := .addi) (dst := resultReg (ctx.spot dst))
          (imm := imm) holdsLhs notSp)).mono (by simp) (by simp))
        (by simp [notZero, addImmOf_eval spec himm hy])
    | none =>
      obtain ⟨both, runBoth, holdsLhs, holdsRhs⟩ :=
        toReg_two (spec := spec) (.inl ⟨rfl, rfl⟩) (operandOk_reg lhsOk) (operandOk_reg rhsOk)
          ⟨hx, hy⟩
      obtain ⟨computed, compute, value⟩ :=
        binOpCode_runs (spec := spec) hrol (op := op) holdsLhs holdsRhs notZero notSp
          (List.ne_of_not_mem_cons
            (toReg_not_mem spec (operandOk_reg rhsOk) (regs := [.t5]) (by decide)))
          (List.ne_of_not_mem_cons
            (toReg_not_mem spec (operandOk_reg lhsOk) (regs := [.t4]) (by decide)))
          (List.ne_of_not_mem_cons
            (toReg_not_mem spec (operandOk_reg rhsOk) (regs := [.t4]) (by decide)))
      exact finish_runs pc body dstOk ((runBoth.append compute).mono (by simp) (by simp)) value
  have steps :=
    run.codeSteps
      (code := selectBinWith xlen spec.nDigits spec.wordWidth spec.rol32Code
        (ctx.spot dst) op (ctx.src lhs) (ctx.src rhs))
      (start := 0) (fun _ h => by simp [List.getElem?_eq_getElem h])
      ⟨base, body.sp, Nat.le_refl _, Nat.le_refl _⟩
  exact ⟨_, next, Nat.le_refl _, by rwa [Nat.zero_add] at steps, run.sp.trans body.sp, holds, done⟩

/-! ## Frame addresses, loads, stores and conditional jumps -/

/-- Shared signature of `frameAddr_runs` for any RISC-V `TargetSpec`. -/
public abbrev FrameAddrRuns {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) : Prop :=
  ∀ (ctx : SelCtx) pc base state dst total code,
    spec.target.kit.frameAddr ctx (ctx.spot dst) total = .ok code →
      spec.target.InBody base ctx.frame.stackBytes state →
      spec.target.LocOk ctx.frame dst →
      ∃ next,
        spec.target.Straight code state next ∧
          spec.target.spotValue next (ctx.spot dst) = some (BitVec.ofNat xlen (base.toNat + total)) ∧
          spec.target.PatDone ctx pc base (ctx.spot dst) state next

/-- **The address of a frame word goes to the destination**, through `t6` when the offset does not
fit 12 bits. -/
public theorem frameAddr_runs {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) :
    FrameAddrRuns spec := by
  intro ctx pc base (state : MachState xlen) dst total code hcode body dstOk; cases hcode
  obtain ⟨-, notSp, notZero, -⟩ := locOk_spot dstOk
  dsimp only [selectFrameAddrWith]; split
  · exact finish_runs pc body dstOk
      ((Runs.imm (spec := spec) (op := .addi) (imm := total) (by exact body.sp) notSp).mono
        (by simp) (by simp))
      (by simp [notZero, ImmOp.eval, ← BitVec.toNat_inj])
  · obtain ⟨built, run, holds⟩ :=
      movImm_runs (spec := spec) (dst := .t6) (by decide) (by decide) total state
    exact finish_runs pc body dstOk
      ((run.append (Runs.reg (spec := spec) (op := .add) (dst := resultReg (ctx.spot dst))
        (lhs := .sp) (rhs := .t6) (by rw [run.get (by decide)]; exact body.sp)
        holds notSp)).mono (by simp) (by simp))
      (by simp [notZero, RegOp.eval, ← BitVec.toNat_inj])

/-- Shared signature of `load_runs` for any RISC-V `TargetSpec`. -/
public abbrev LoadRuns {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) : Prop :=
  ∀ (ctx : SelCtx) pc base state dst width addr offset code a value,
    spec.target.kit.load ctx (ctx.spot dst) width (ctx.src addr) offset = .ok code →
      spec.target.InBody base ctx.frame.stackBytes state →
      spec.target.LocOk ctx.frame dst →
      spec.target.OperandOk ctx.frame addr →
      spec.target.srcValue state (ctx.src addr) = some a →
      loadWord xlen (spec.target.mem state) width.bytes (effectiveAddr a offset) = some value →
      ∃ next,
        spec.target.Straight code state next ∧
          spec.target.spotValue next (ctx.spot dst) = some value ∧
          spec.target.PatDone ctx pc base (ctx.spot dst) state next

/-- **A load puts the word it reads in the destination**. -/
public theorem load_runs {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) :
    LoadRuns spec := by
  intro ctx pc base (state : MachState xlen) dst width addr offset code a value hcode body dstOk addrOk
    ha loaded
  simp only [TargetSpec.target, TargetSpec.kit, kitWith, bind, Except.bind, pure, Except.pure]
    at hcode
  cases htw : spec.toWidth ctx width with
  | error e => simp [htw] at hcode
  | ok mw =>
    simp only [htw, Except.ok.injEq] at hcode
    subst hcode
    obtain ⟨-, notSp, notZero, -⟩ := locOk_spot dstOk
    obtain ⟨addrIn, runAddr, holdsAddr⟩ := toReg_runs (spec := spec) (.inl rfl) ha
    have hw := spec.toWidth_bytes htw
    obtain ⟨read, load, value⟩ :=
      loadAt_runs (spec := spec) (width := mw)
        (toReg_not_mem spec (operandOk_reg addrOk) (by decide)) notZero notSp
        holdsAddr offset (by rw [hw]; exact runAddr.writes.mem_eq ▸ loaded)
    obtain ⟨next, run, holds, done⟩ :=
      finish_runs pc body dstOk ((runAddr.append load).mono (by simp) (by simp)) value
    exact ⟨next, by simpa only [selectLoadWith, scratch0, List.append_assoc] using run, holds, done⟩

/-- Shared signature of `store_runs` for any RISC-V `TargetSpec`. -/
public abbrev StoreRuns {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) : Prop :=
  ∀ (ctx : SelCtx) base state width addr offset src code a value mem,
    spec.target.kit.store ctx width (ctx.src addr) offset (ctx.src src) = .ok code →
      spec.target.InBody base ctx.frame.stackBytes state →
      spec.target.OperandOk ctx.frame addr →
      spec.target.OperandOk ctx.frame src →
      spec.target.srcValue state (ctx.src addr) = some a →
      spec.target.srcValue state (ctx.src src) = some value →
      storeWord (spec.target.mem state) width.bytes (effectiveAddr a offset) value = some mem →
      ∃ next,
        spec.target.Straight code state next ∧
          spec.target.mem next = mem ∧
          (∀ a, spec.target.undef next a = false) ∧
          ∃ regs, spec.target.RegWrites regs state next ∧
            ∀ r ∈ regs, r ∈ spec.target.kit.conv.scratch

/-- **A store writes the memory as Lin's store does**. -/
public theorem store_runs {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) :
    StoreRuns spec := by
  intro ctx base (state : MachState xlen) width addr offset src code a value mem hcode body addrOk
    srcOk ha hv stored
  simp only [TargetSpec.target, TargetSpec.kit, kitWith, bind, Except.bind, pure, Except.pure]
    at hcode
  cases htw : spec.toWidth ctx width with
  | error e => simp [htw] at hcode
  | ok mw =>
    simp only [htw, Except.ok.injEq] at hcode
    subst hcode
    obtain ⟨writable, rfl⟩ := SelTarget.storeWord_some.mp stored
    obtain ⟨both, runBoth, holdsSrc, holdsAddr⟩ :=
      toReg_two (spec := spec) (.inr ⟨rfl, rfl⟩) (operandOk_reg srcOk) (operandOk_reg addrOk)
        ⟨hv, ha⟩
    have hmem : both.mem = state.mem := runBoth.writes.mem_eq
    have hw := spec.toWidth_bytes htw
    obtain ⟨next, store, memNext⟩ :=
      storeAt_runs (spec := spec) (width := mw)
        (toReg_not_mem spec (operandOk_reg addrOk) (by decide))
        (toReg_not_mem spec (operandOk_reg srcOk) (by decide))
        holdsAddr holdsSrc offset (by rw [hw]; exact hmem ▸ writable)
    have run := (runBoth.append store).mono (regs' := [.t4, .t5, .t6]) (by simp) (fun _ h => h)
    refine
      ⟨next, by simpa only [selectStoreWith, scratch0, scratch1, List.append_assoc] using
          run.straight,
        by rw [TargetSpec.target_mem, memNext, hmem, hw]; rfl,
        fun _ => rfl, _, run.writes.toRegWrites, fun _ hr => mem_scratch spec hr⟩

/-- Shared signature of `jnz_runs` for any RISC-V `TargetSpec`. -/
public abbrev JnzRuns {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) : Prop :=
  ∀ (ctx : SelCtx) base state loc l value,
    spec.target.InBody base ctx.frame.stackBytes state →
      spec.target.LocOk ctx.frame loc →
      spec.target.spotValue state (ctx.spot loc) = some value →
      ∃ pre branch holds next,
        spec.target.kit.jnz (.loc (ctx.spot loc)) l = pre ++ [branch] ∧
          spec.target.ctl branch = .branch holds l ∧
          spec.target.Straight pre state next ∧
          holds next = some (value != 0) ∧
          ∃ regs, spec.target.Writes regs [] state next ∧
            ∀ r ∈ regs, r ∈ spec.target.kit.conv.scratch

/-- **A conditional jump on a register or frame word** branches when it is nonzero. -/
public theorem jnz_runs {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) :
    JnzRuns spec := by
  intro ctx base (state : MachState xlen) loc l value body locOk holds
  obtain ⟨next, run, holdsReg⟩ :=
    toReg_runs (spec := spec) (src := .loc (ctx.spot loc)) (value := value) (.inl rfl) holds
  exact
    ⟨_, .branch .ne (toRegWith xlen spec.nDigits spec.wordWidth .t5 (.loc (ctx.spot loc))).reg
        .zero l,
      _, next, rfl, rfl, run.straight, by simp [holdsReg, Cond.eval], _,
      (run.mono (regs' := [.t4, .t5, .t6]) (by simp) (fun _ h => h)).writes,
      fun _ hr => mem_scratch spec hr⟩

/-- Shared signature of `jcmp_runs` for any RISC-V `TargetSpec`. -/
public abbrev JcmpRuns {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) : Prop :=
  ∀ (ctx : SelCtx) base state cmp lhs rhs l x y,
    spec.target.InBody base ctx.frame.stackBytes state →
      spec.target.OperandOk ctx.frame lhs →
      spec.target.OperandOk ctx.frame rhs →
      spec.target.srcValue state (ctx.src lhs) = some x →
      spec.target.srcValue state (ctx.src rhs) = some y →
      ∃ pre branch holds next,
        spec.target.kit.jcmp cmp (ctx.src lhs) (ctx.src rhs) l = pre ++ [branch] ∧
          spec.target.ctl branch = .branch holds l ∧
          spec.target.Straight pre state next ∧
          holds next = some (cmp.eval x y) ∧
          ∃ regs, spec.target.Writes regs [] state next ∧
            ∀ r ∈ regs, r ∈ spec.target.kit.conv.scratch

/-- **A comparison and jump** branches when the comparison holds. -/
public theorem jcmp_runs {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) :
    JcmpRuns spec := by
  intro ctx base (state : MachState xlen) cmp lhs rhs l x y body lhsOk rhsOk hx hy
  obtain ⟨both, run, holdsLhs, holdsRhs⟩ :=
    toReg_two (spec := spec) (.inl ⟨rfl, rfl⟩) (operandOk_reg lhsOk) (operandOk_reg rhsOk)
      ⟨hx, hy⟩
  cases cmp <;>
    refine
      ⟨_, _, _, both, rfl, rfl, run.straight, ?_, _, run.writes, fun _ hr => mem_scratch spec hr⟩ <;>
    simp [scratch0, scratch1, holdsLhs, holdsRhs, Cond.eval, Lin.Cmp.eval] <;>
    omega

end Millipede.RV
