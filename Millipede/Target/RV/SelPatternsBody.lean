module

public import Millipede.Target.RV.SelPatterns

/-!
# Shared RISC-V patterns of the body on the machine

This module proves soundness of the straight-line body patterns shared between RV32 and RV64:
binary operations, frame-address computation, loads, stores, and conditional branches.

Operand loading (`riscSel.toReg_runs`, `riscSel.toReg_two`), destination checks
(`riscSel.locOk_dst`), result finalization (`riscSel.finish_runs`), and store completion
(`riscSel.store_done`) come from `Backend.RiscSel` in `FixedAsmRuns`. This module proves only
RISC-V's ALU, rotation, comparison, addressing, and branch instruction sequences.
-/

namespace Millipede.RV

open Millipede.Lin (Loc)
open Millipede.Flat (BinOp Width)
open Millipede.Backend (SelTarget Spot Src wordOf rol32_bitvec_64)
open Millipede.Backend.SelTarget (PatSite BinInputs BinOperands BinOutcome BinDoneSite StraightBin
  StoreOut BranchData BranchOut)

/-! ## Small RISC-V helpers -/

/-- The result register of a valid Lin destination is writable (`≠ zero` and `≠ sp`). -/
private theorem locOk_writable {spec : TargetSpec} {ctx : SelCtx} {loc : Loc Reg}
    (ok : spec.target.LocOk ctx.frame loc) : WritableReg (resultReg (ctx.spot loc)) := by
  have props := (riscSel spec).locOk_dst ok
  cases loc with
  | reg r => exact ⟨(allocatable_ne ok).notZero, (allocatable_ne ok).notSp⟩
  | stack _ =>
    exact ⟨by simp [Backend.SelCtx.spot, resultReg, scratch0], by simpa using props.resultNotSp⟩

/-- Appends one register-register instruction to a straight run. -/
private theorem Runs.thenReg {spec : TargetSpec} {pre : List (Instr spec.W)} {regs : List Reg}
    {state mid : MachState spec.xlen} (run : Runs spec pre regs [] state mid) :
    ∀ (op : RegOp) (dst lhs rhs : Reg) {x y : BitVec spec.xlen},
      mid.get lhs = some x →
        mid.get rhs = some y →
        dst ≠ .sp →
        Runs spec (pre ++ [.reg op dst lhs rhs]) (regs ++ [dst]) [] state
          (mid.setReg dst (RegOp.eval spec.xlen op x y)) :=
  fun op dst lhs rhs _ _ hl hr hsp => run.append (Runs.reg op dst lhs rhs hl hr hsp)

/-- Appends one immediate instruction to a straight run. -/
private theorem Runs.thenImm {spec : TargetSpec} {pre : List (Instr spec.W)} {regs : List Reg}
    {state mid : MachState spec.xlen} (run : Runs spec pre regs [] state mid) :
    ∀ (op : ImmOp) (dst src : Reg) (imm : Int) {x : BitVec spec.xlen},
      mid.get src = some x →
        dst ≠ .sp →
        Runs spec (pre ++ [.imm op dst src imm]) (regs ++ [dst]) [] state
          (mid.setReg dst (ImmOp.eval spec.xlen op x imm)) :=
  fun op dst src imm _ hs hsp => run.append (Runs.imm (step := ⟨op, dst, src, imm, _⟩) ⟨hs, hsp⟩)

/-- Finishes any computation leaving `value` in `resultReg site.dst` into `StraightBin`. -/
private theorem finish_site {spec : TargetSpec} {site : spec.target.PatSite} {loc : Loc Reg}
    (dstEq : site.dst = site.ctx.spot loc)
    (body : spec.target.InBody site.base site.ctx.frame.stackBytes site.state)
    (locOk : spec.target.LocOk site.ctx.frame loc) :
    ∀ {code : List (Instr spec.W)} {computed : MachState spec.xlen} {value : BitVec spec.xlen},
      Runs spec code [.t4, .t5, .t6, resultReg site.dst] [] site.state computed →
        computed.get (resultReg site.dst) = some value →
        ∃ next,
          StraightBin site (code ++ finishWith spec.xlen spec.nDigits spec.wordWidth site.dst) value
            next := by
  intro code computed value compute holds
  have regsOk :
    ∀ r ∈ [Reg.t4, .t5, .t6, resultReg site.dst],
      r ∈ spec.target.spotRegs site.dst ∨ r ∈ (riscSel spec).clobbers := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact .inr (by simp)
    · exact .inr (by simp)
    · exact .inr (by simp)
    · simpa using (riscSel spec).resultReg_mem site.dst
  simpa using
    (riscSel spec).finish_runs (site := site) (task :=
      ⟨loc, code, [.t4, .t5, .t6, resultReg site.dst], computed, value⟩)
      ⟨dstEq, body, locOk, compute, regsOk, by simpa using holds⟩

/-! ## Binary operations -/

/-- Register-level inputs for a binary-operation code sequence. This is data. -/
public structure BinRegReq (spec : TargetSpec) where
  /-- entry machine state -/
  state : MachState spec.xlen
  /-- destination register -/
  dst : Reg
  /-- left operand register -/
  lhs : Reg
  /-- right operand register -/
  rhs : Reg
  /-- word held in `lhs` -/
  lhsVal : BitVec spec.xlen
  /-- word held in `rhs` -/
  rhsVal : BitVec spec.xlen

/-- Preconditions for executing a register-level binary operation on `req`. This is proof-only
evidence. -/
public structure BinRegReq.Ready {spec : TargetSpec} (req : BinRegReq spec) : Prop where
  /-- `lhs` holds `req.lhsVal` -/
  lhsHeld : req.state.get req.lhs = some req.lhsVal
  /-- `rhs` holds `req.rhsVal` -/
  rhsHeld : req.state.get req.rhs = some req.rhsVal
  /-- `dst` is writable -/
  dstWritable : WritableReg req.dst
  /-- `rhs` is not `t5` -/
  rhsNotT5 : req.rhs ≠ .t5
  /-- `lhs` is not `t4` -/
  lhsNotT4 : req.lhs ≠ .t4
  /-- `rhs` is not `t4` -/
  rhsNotT4 : req.rhs ≠ .t4

/-- Soundness contract for the target-specific `rol32Code` sequence of `spec`. -/
@[expose]
public def Rol32Runs (spec : TargetSpec) : Prop :=
  ∀ (req : BinRegReq spec),
    req.Ready →
      ∃ next,
        Runs spec (spec.rol32Code req.dst req.lhs req.rhs) [.t4, .t5, .t6, req.dst] [] req.state
            next ∧
          next.get req.dst = some (BinOp.eval .rol32 req.lhsVal req.rhsVal)

/-- The 3-instruction masked division/remainder sequence computes `op.eval req.lhsVal req.rhsVal`.
-/
private theorem divRem_runs {spec : TargetSpec} {op : BinOp} {drOp : RegOp}
    (hdr : divRemOpOf op = some drOp) {req : BinRegReq spec} (ready : req.Ready) :
    ∃ next,
      Runs spec
          [.reg drOp scratch0 req.lhs req.rhs, .reg .sltu scratch1 .zero req.rhs,
            .reg .mul req.dst scratch0 scratch1]
          [.t4, .t5, .t6, req.dst] [] req.state next ∧
        next.get req.dst = some (op.eval req.lhsVal req.rhsVal) := by
  have toNat_zero : ∀ z : BitVec spec.xlen, z.toNat = 0 ↔ z = 0 := fun _ => by
    simp [BitVec.toNat_eq]
  have r1 :=
    Runs.thenReg (Runs.nil (regs := []) req.state) drOp .t5 req.lhs req.rhs ready.lhsHeld
      ready.rhsHeld (by decide)
  have r2 :=
    Runs.thenReg r1 .sltu .t6 .zero req.rhs (y := req.rhsVal) (MachState.get_zero _)
      (by simp [ready.rhsNotT5, ready.rhsHeld]) (by decide)
  have r3 :=
    Runs.thenReg r2 .mul req.dst .t5 .t6 (x := RegOp.eval spec.xlen drOp req.lhsVal req.rhsVal)
      (y := RegOp.eval spec.xlen .sltu 0 req.rhsVal) (by simp) (by simp) ready.dstWritable.notSp
  refine ⟨_, r3.mono (by simp) (by simp), ?_⟩
  cases op <;> simp only [divRemOpOf, Option.some.injEq, reduceCtorEq] at hdr <;> subst hdr
  all_goals
    by_cases zero : req.rhsVal = 0#spec.xlen <;>
      simp [ready.dstWritable.notZero, RegOp.eval, Flat.BinOp.eval, zero, Nat.pos_iff_ne_zero,
        toNat_zero]

/-- Bit-level correctness of 32-bit left rotation by shifts on 32-bit words. -/
private theorem rol32_val_32 {xlen : Nat} (hx : xlen = 32) (x y : BitVec xlen) :
    let k := y &&& BitVec.ofNat xlen 31
    let nk := BitVec.ofNat xlen 32 - k
    ((x <<< (k.toNat % xlen)) ||| (x >>> (nk.toNat % xlen))) = BinOp.eval .rol32 x y := by
  subst hx
  intro k nk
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
      rw [hnk]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hnk32]
    by_cases hik : y.toNat % 32 ≤ i
    · have hbig : x.toNat.testBit (32 - y.toNat % 32 + i) = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hik, hbig, show ¬(i < y.toNat % 32) by omega, show i - y.toNat % 32 < 32 by omega]
    · simp [hik, show i < y.toNat % 32 by omega, show i + (32 - y.toNat % 32) < 32 by omega,
        Nat.add_comm (32 - y.toNat % 32) i]

/-- The seven shift-and-combine instructions of `rol32` start from `xVal` in `t4` and `rhsVal` in
`rhs` and leave `(xVal <<< k) ||| (xVal >>> (32 - k))` in `outReg`. -/
private theorem rol32_shift_core_runs {spec : TargetSpec} {state : MachState spec.xlen}
    (outReg rhs : Reg) {xVal rhsVal : BitVec spec.xlen} :
    state.get .t4 = some xVal →
      state.get rhs = some rhsVal →
        rhs ≠ .t5 →
          WritableReg outReg →
            let k : BitVec spec.xlen := rhsVal &&& BitVec.ofNat spec.xlen 31
            let nk : BitVec spec.xlen := BitVec.ofNat spec.xlen 32 - k
            ∃ next,
              Runs spec
                  [.imm .addi .t5 .zero 31, .reg .and .t5 rhs .t5, .imm .addi .t6 .zero 32,
                    .reg .sub .t6 .t6 .t5, .reg .sll .t5 .t4 .t5, .reg .srl .t6 .t4 .t6,
                    .reg .or outReg .t5 .t6]
                  [.t5, .t6, outReg] [] state next ∧
                next.get outReg =
                  some
                    ((xVal <<< (k.toNat % spec.xlen)) ||| (xVal >>> (nk.toNat % spec.xlen))) := by
  intro t4Held rhsHeld rhsNotT5 outW
  let k : BitVec spec.xlen := rhsVal &&& BitVec.ofNat spec.xlen 31
  let nk : BitVec spec.xlen := BitVec.ofNat spec.xlen 32 - k
  have r1 :=
    Runs.thenImm (Runs.nil (regs := []) state) .addi .t5 .zero 31 (MachState.get_zero _) (by decide)
  have r2 :=
    Runs.thenReg r1 .and .t5 rhs .t5 (x := rhsVal) (y := BitVec.ofNat spec.xlen 31)
      (by simp [rhsNotT5, rhsHeld]) (by simp [ImmOp.eval]) (by decide)
  have r3 := Runs.thenImm r2 .addi .t6 .zero 32 (MachState.get_zero _) (by decide)
  have r4 :=
    Runs.thenReg r3 .sub .t6 .t6 .t5 (x := BitVec.ofNat spec.xlen 32) (y := k)
      (by simp [ImmOp.eval]) (by simp [k, RegOp.eval]) (by decide)
  have r5 :=
    Runs.thenReg r4 .sll .t5 .t4 .t5 (x := xVal) (y := k) (by simp [t4Held])
      (by simp [k, RegOp.eval]) (by decide)
  have r6 :=
    Runs.thenReg r5 .srl .t6 .t4 .t6 (x := xVal) (y := nk) (by simp [t4Held])
      (by simp [nk, k, RegOp.eval]) (by decide)
  have r7 :=
    Runs.thenReg r6 .or outReg .t5 .t6 (x := xVal <<< (k.toNat % spec.xlen)) (y :=
      xVal >>> (nk.toNat % spec.xlen)) (by simp [RegOp.eval]) (by simp [RegOp.eval]) outW.notSp
  refine ⟨_, r7.mono (by simp) (by simp), ?_⟩
  simp [outW.notZero, RegOp.eval, k, nk]

/-- 32-bit `rol32` on RV32 rotates `lhs` left by `rhs % 32`. -/
public theorem rol32_runs_32 (spec : TargetSpec) (hxlen : spec.xlen = 32)
    (hrol :
      spec.rol32Code = fun target lhs rhs =>
        [.imm .addi .t4 lhs 0, .imm .addi .t5 .zero 31, .reg .and .t5 rhs .t5,
          .imm .addi .t6 .zero 32, .reg .sub .t6 .t6 .t5, .reg .sll .t5 .t4 .t5,
          .reg .srl .t6 .t4 .t6, .reg .or target .t5 .t6]) :
    Rol32Runs spec := by
  intro req ready
  have r1 :=
    Runs.thenImm (Runs.nil (regs := []) req.state) .addi .t4 req.lhs 0 ready.lhsHeld (by decide)
  obtain ⟨next, rCore, hval⟩ :=
    rol32_shift_core_runs (spec := spec) (state :=
      req.state.setReg .t4 (ImmOp.eval spec.xlen .addi req.lhsVal 0)) req.dst req.rhs (xVal :=
      req.lhsVal) (rhsVal := req.rhsVal) (by simp [ImmOp.eval])
      (by simp [ready.rhsNotT4, ready.rhsHeld]) ready.rhsNotT5 ready.dstWritable
  rw [hrol]
  refine ⟨next, (r1.append rCore).mono (by simp) (by simp), ?_⟩
  rw [hval, rol32_val_32 hxlen req.lhsVal req.rhsVal]

/-- Loading the 32-bit mask `2^32 - 1` into `t4` on RV64 writes only `t4`. -/
private theorem load_mask32_runs (spec : TargetSpec) (hxlen : spec.xlen = 64)
    (state : MachState spec.xlen) :
    ∃ next,
      Runs spec [.imm .addi .t4 .zero 1, .slli .t4 .t4 32, .imm .addi .t4 .t4 (-1)] [.t4] [] state
          next ∧
        next.get .t4 = some (BitVec.ofNat spec.xlen (2 ^ 32 - 1)) := by
  have h1 : (BitVec.ofNat spec.xlen 1) <<< 32 = BitVec.ofNat spec.xlen (2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    simp [hxlen]
  have hsub :
    ImmOp.eval spec.xlen .addi (BitVec.ofNat spec.xlen (2 ^ 32)) (-1) =
      BitVec.ofNat spec.xlen (2 ^ 32 - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp [ImmOp.eval, hxlen]
  have s1 :=
    Runs.thenImm (Runs.nil (regs := []) state) .addi .t4 .zero 1 (MachState.get_zero _) (by decide)
  have s2 :=
    s1.append
      (Runs.setReg (spec := spec) (.slli .t4 .t4 32) .t4 (BitVec.ofNat spec.xlen (2 ^ 32)) rfl
        (by simp [execBasic, MachState.setReg, MachState.get, ImmOp.eval, h1]) (by decide))
  have s3 :=
    Runs.thenImm s2 .addi .t4 .t4 (-1) (x := BitVec.ofNat spec.xlen (2 ^ 32)) (by simp) (by decide)
  exact ⟨_, s3.mono (by simp) (by simp), by simp [hsub]⟩

/-- Bit-level correctness of masked 32-bit left rotation on 64-bit words. -/
private theorem rol32_val_64 {xlen : Nat} (hx : xlen = 64) (x y : BitVec xlen) :
    let m32 := BitVec.ofNat xlen (2 ^ 32 - 1)
    let x32 := x &&& m32
    let k := y &&& BitVec.ofNat xlen 31
    let nk := BitVec.ofNat xlen 32 - k
    (((x32 <<< (k.toNat % xlen)) ||| (x32 >>> (nk.toNat % xlen))) &&& m32) =
      BinOp.eval .rol32 x y := by
  subst hx
  exact rol32_bitvec_64 x y

/-- 32-bit `rol32` on RV64 masks `lhs` and the rotated result to 32 bits. -/
public theorem rol32_runs_64 (spec : TargetSpec) (hxlen : spec.xlen = 64)
    (hrol :
      spec.rol32Code = fun target lhs rhs =>
        [.imm .addi .t4 .zero 1, .slli .t4 .t4 32, .imm .addi .t4 .t4 (-1), .reg .and .t4 lhs .t4,
          .imm .addi .t5 .zero 31, .reg .and .t5 rhs .t5, .imm .addi .t6 .zero 32,
          .reg .sub .t6 .t6 .t5, .reg .sll .t5 .t4 .t5, .reg .srl .t6 .t4 .t6, .reg .or .t5 .t5 .t6,
          .imm .addi .t4 .zero 1, .slli .t4 .t4 32, .imm .addi .t4 .t4 (-1),
          .reg .and target .t5 .t4]) :
    Rol32Runs spec := by
  intro req ready
  let m32 : BitVec spec.xlen := BitVec.ofNat spec.xlen (2 ^ 32 - 1)
  let x32 : BitVec spec.xlen := req.lhsVal &&& m32
  let k : BitVec spec.xlen := req.rhsVal &&& BitVec.ofNat spec.xlen 31
  let nk : BitVec spec.xlen := BitVec.ofNat spec.xlen 32 - k
  obtain ⟨s1, r1, h1m⟩ := load_mask32_runs spec hxlen req.state
  have h1lhs : s1.get req.lhs = some req.lhsVal :=
    (r1.writes.regs req.lhs (by simp [ready.lhsNotT4])).trans ready.lhsHeld
  have h1rhs : s1.get req.rhs = some req.rhsVal :=
    (r1.writes.regs req.rhs (by simp [ready.rhsNotT4])).trans ready.rhsHeld
  have r2 := Runs.thenReg r1 .and .t4 req.lhs .t4 h1lhs h1m (by decide)
  obtain ⟨sCore, rCore, hCoreT5⟩ :=
    rol32_shift_core_runs (spec := spec) (state :=
      s1.setReg .t4 (RegOp.eval spec.xlen .and req.lhsVal m32)) .t5 req.rhs (xVal := x32) (rhsVal :=
      req.rhsVal) (by simp [RegOp.eval, x32]) (by simp [ready.rhsNotT4, h1rhs]) ready.rhsNotT5
      ⟨by decide, by decide⟩
  obtain ⟨s10, r10Step, h10m⟩ := load_mask32_runs spec hxlen sCore
  have h10t5 :
    s10.get .t5 = some ((x32 <<< (k.toNat % spec.xlen)) ||| (x32 >>> (nk.toNat % spec.xlen))) :=
    (r10Step.writes.regs .t5 (show Reg.t5 ∉ [Reg.t4] by decide)).trans hCoreT5
  have r11 :=
    Runs.thenReg ((r2.append rCore).append r10Step) .and req.dst .t5 .t4 h10t5 h10m
      ready.dstWritable.notSp
  rw [hrol]
  refine ⟨_, r11.mono (by simp) (by simp), ?_⟩
  simpa [ready.dstWritable.notZero, RegOp.eval, m32, x32, k, nk] using
    rol32_val_64 hxlen req.lhsVal req.rhsVal

/-- The comparison binary operations `eq`, `ne`, `ule`, and `sle` evaluate via two instructions into
`req.dst`, writing only `t4`, `t5`, `t6`, and `req.dst`. -/
private theorem cmpBinOp_runs {spec : TargetSpec} {op : BinOp} {req : BinRegReq spec}
    (h : regOpOf op = none ∧ divRemOpOf op = none ∧ op ≠ .rol32) (ready : req.Ready) :
    ∃ next,
      Runs spec (binOpCodeWith spec.rol32Code op req.dst req.lhs req.rhs) [.t4, .t5, .t6, req.dst]
          [] req.state next ∧
        next.get req.dst = some (op.eval req.lhsVal req.rhsVal) := by
  obtain ⟨hnReg, hnDr, hneRol⟩ := h
  have toNat_zero : ∀ z : BitVec spec.xlen, z.toNat = 0 ↔ z = 0 := fun _ => by
    simp [BitVec.toNat_eq]
  have xorRun :=
    Runs.thenReg (Runs.nil (regs := []) req.state) .xor .t5 req.lhs req.rhs ready.lhsHeld
      ready.rhsHeld (by decide)
  unfold binOpCodeWith
  rw [hnReg, hnDr]
  cases op <;> simp only [regOpOf, divRemOpOf, reduceCtorEq] at hnReg hnDr <;> dsimp only
  case rol32 => exact absurd rfl hneRol
  case
    eq =>
    have sltRun :=
      Runs.thenImm xorRun .sltiu req.dst .t5 1 (x :=
        RegOp.eval spec.xlen .xor req.lhsVal req.rhsVal) (by simp) ready.dstWritable.notSp
    refine ⟨_, sltRun.mono (by simp) (by simp), ?_⟩
    have h1mod : 1 % 2 ^ spec.xlen = 1 :=
      Nat.mod_eq_of_lt (by rcases spec.xlen_eq with hx | hx <;> rw [hx] <;> decide)
    by_cases same : req.lhsVal = req.rhsVal <;>
      simp [ready.dstWritable.notZero, RegOp.eval, ImmOp.eval, Flat.BinOp.eval, same, h1mod,
        toNat_zero, -BitVec.toNat_xor, BitVec.xor_eq_zero_iff]
  case
    ne =>
    have sltRun :=
      Runs.thenReg xorRun .sltu req.dst .zero .t5 (y :=
        RegOp.eval spec.xlen .xor req.lhsVal req.rhsVal) (MachState.get_zero _) (by simp)
        ready.dstWritable.notSp
    refine ⟨_, sltRun.mono (by simp) (by simp), ?_⟩
    by_cases same : req.lhsVal = req.rhsVal <;>
      simp [ready.dstWritable.notZero, RegOp.eval, Flat.BinOp.eval, same, Nat.pos_iff_ne_zero,
        toNat_zero, -BitVec.toNat_xor, BitVec.xor_eq_zero_iff]
  case ule |
    sle =>
    have cmpStep (cmpOp : RegOp) :=
      Runs.thenImm
        (Runs.thenReg (Runs.nil (regs := []) req.state) cmpOp req.dst req.rhs req.lhs ready.rhsHeld
          ready.lhsHeld ready.dstWritable.notSp)
        .xori req.dst req.dst 1 (x := RegOp.eval spec.xlen cmpOp req.rhsVal req.lhsVal)
        (by simp [ready.dstWritable.notZero]) ready.dstWritable.notSp
    refine ⟨_, (cmpStep _).mono (by simp) (by simp), ?_⟩
    simp [ready.dstWritable.notZero, RegOp.eval, ImmOp.eval, Flat.BinOp.eval, BitVec.slt,
      BitVec.sle]
    split <;> simp <;> omega

/-- A binary operation on two registers leaves its result in `req.dst`, writing only `t4`, `t5`,
`t6`, and `req.dst`. -/
private theorem binOpCode_runs {spec : TargetSpec} (hrol : Rol32Runs spec) (op : BinOp)
    {req : BinRegReq spec} (ready : req.Ready) :
    ∃ next,
      Runs spec (binOpCodeWith spec.rol32Code op req.dst req.lhs req.rhs) [.t4, .t5, .t6, req.dst]
          [] req.state next ∧
        next.get req.dst = some (op.eval req.lhsVal req.rhsVal) := by
  cases hop : regOpOf op with
  | some regOp =>
    unfold binOpCodeWith
    rw [hop]
    have r :=
      Runs.reg (spec := spec) regOp req.dst req.lhs req.rhs ready.lhsHeld ready.rhsHeld
        ready.dstWritable.notSp
    refine ⟨_, r.mono (by simp) (by simp), ?_⟩
    cases op <;> cases hop <;> simp [ready.dstWritable.notZero, RegOp.eval, Flat.BinOp.eval]
  | none =>
    cases hdr : divRemOpOf op with
    | some drOp =>
      unfold binOpCodeWith
      rw [hop, hdr]
      exact divRem_runs hdr ready
    | none =>
      by_cases hrolOp : op = .rol32
      · subst hrolOp
        exact hrol req ready
      · exact cmpBinOp_runs ⟨hop, hdr, hrolOp⟩ ready

/-- `addImmOfWith` only succeeds on an immediate source operand. -/
private theorem addImmOf_isImm {xlen : Nat} {op : BinOp} {rhs : Src} {imm : Int}
    (h : addImmOfWith xlen op rhs = some imm) : ∃ v, rhs = .imm v := by
  rcases rhs with _ | v
  · cases op <;> cases h
  · exact ⟨v, rfl⟩

/-- An addition or subtraction of a small immediate constant by `addi` computes `op.eval`. -/
private theorem addImmOf_eval (spec : TargetSpec) {op : BinOp} {v : Nat} {imm : Int}
    (h : addImmOfWith spec.xlen op (.imm v) = some imm) (x : BitVec spec.xlen) :
    ImmOp.eval spec.xlen .addi x imm = op.eval x (BitVec.ofNat spec.xlen v) := by
  cases op <;> simp only [addImmOfWith] at h <;>
    first
    | cases h
    | ( split at h <;> cases h
        apply BitVec.eq_of_toNat_eq
        simp only [ImmOp.eval, Flat.BinOp.eval, wordOf, BitVec.toNat_add, BitVec.toNat_sub,
          BitVec.toNat_ofInt, BitVec.toNat_ofNat]
        generalize x.toNat = xn
        rcases spec.xlen_eq with hx | hx <;> rw [hx] at * <;> omega)

/-- `t4`, `t5`, and `t6` are all scratch registers in `spec.kit.conv.scratch`. -/
private theorem scratch_mem {spec : TargetSpec} {r : Reg} (h : r ∈ [Reg.t4, .t5, .t6]) :
    r ∈ spec.kit.conv.scratch := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> simp [TargetSpec.kit, kitWith, movesWith, regConv]

/-- Executing a selected binop at `site` computes `op.eval` into `site.dst` and satisfies
`BinDoneSite`. -/
public theorem bin_runs_site {spec : TargetSpec} (hrol : Rol32Runs spec)
    (site : spec.target.PatSite) (op : BinOp) {dstLoc : Loc Reg} :
    ∀ {inputs : spec.target.BinInputs},
      site.dst = site.ctx.spot dstLoc →
        spec.target.InBody site.base site.ctx.frame.stackBytes site.state →
        spec.target.LocOk site.ctx.frame dstLoc →
        BinOperands site inputs →
        BinDoneSite site
          (selectBinWith spec.xlen spec.nDigits spec.wordWidth spec.rol32Code site.dst op
            (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs))
          (op.eval inputs.lhsVal inputs.rhsVal) := by
  intro inputs dstEq body dstOk ops
  have dstW : WritableReg (resultReg site.dst) := by
    rw [dstEq]
    exact locOk_writable dstOk
  suffices
    ∃ next,
      StraightBin site
        (selectBinWith spec.xlen spec.nDigits spec.wordWidth spec.rol32Code site.dst op
          (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs))
        (op.eval inputs.lhsVal inputs.rhsVal) next
    by
    obtain ⟨next, sb⟩ := this
    exact ⟨next, BinOutcome.ofStraight sb⟩
  dsimp only [selectBinWith]
  cases himm : addImmOfWith spec.xlen op (site.ctx.src inputs.rhs) with
  | some imm =>
    obtain ⟨v, hv⟩ := addImmOf_isImm himm
    have hy : inputs.rhsVal = BitVec.ofNat spec.xlen v := by
      have hheld := ops.rhsHeld
      rw [hv] at hheld
      exact (Option.some.inj hheld).symm
    rw [hv] at himm
    obtain ⟨lhsIn, runLhs, holdsLhs⟩ := toReg_runs (spec := spec) (.inl rfl) ops.lhsHeld
    have addStep := Runs.thenImm runLhs .addi (resultReg site.dst) _ imm holdsLhs dstW.notSp
    exact
      finish_site dstEq body dstOk (addStep.mono (by simp) (by simp))
        (by simp [dstW.notZero, hy, addImmOf_eval spec himm])
  | none =>
    obtain ⟨both, twoOut⟩ := (riscSel spec).toReg_two false body ops
    obtain ⟨computed, compute, value⟩ :=
      binOpCode_runs hrol op (req :=
        ⟨both, resultReg site.dst,
          (toRegWith spec.xlen spec.nDigits spec.wordWidth .t5 (site.ctx.src inputs.lhs)).reg,
          (toRegWith spec.xlen spec.nDigits spec.wordWidth .t6 (site.ctx.src inputs.rhs)).reg,
          inputs.lhsVal, inputs.rhsVal⟩)
        { lhsHeld := twoOut.lhsHeld
          rhsHeld := twoOut.rhsHeld
          dstWritable := dstW
          rhsNotT5 :=
            List.ne_of_not_mem_cons
              ((riscSel spec).toReg_not_mem ops.rhsOk (regs := [.t5])
                (by simp [TargetSpec.target, TargetSpec.kit, kitWith, movesWith, scratch1]))
          lhsNotT4 :=
            List.ne_of_not_mem_cons
              ((riscSel spec).toReg_not_mem ops.lhsOk (regs := [.t4])
                (by simp [TargetSpec.target, TargetSpec.kit, kitWith, movesWith, scratch0]))
          rhsNotT4 :=
            List.ne_of_not_mem_cons
              ((riscSel spec).toReg_not_mem ops.rhsOk (regs := [.t4])
                (by simp [TargetSpec.target, TargetSpec.kit, kitWith, movesWith, scratch1])) }
    simpa [TargetSpec.target, TargetSpec.kit, kitWith, movesWith, scratch0, scratch1] using
      finish_site dstEq body dstOk
        ((twoOut.ran.append compute).mono
          (by simp [TargetSpec.target, TargetSpec.kit, kitWith, movesWith, scratch0, scratch1])
          (by simp))
        value

/-! ## Frame addresses, loads, stores, and conditional jumps -/

/-- Computing the address of a frame word puts `site.base + total` in `site.dst` via `t6` when
the offset does not fit 12 bits. -/
public theorem frameAddr_runs_site {spec : TargetSpec} (site : spec.target.PatSite) {dst : Loc Reg}
    (total : Nat) (dstEq : site.dst = site.ctx.spot dst) :
    spec.target.InBody site.base site.ctx.frame.stackBytes site.state →
      spec.target.LocOk site.ctx.frame dst →
      ∃ next,
        StraightBin site (selectFrameAddrWith spec.xlen spec.nDigits spec.wordWidth site.dst total)
          (BitVec.ofNat spec.xlen (site.base.toNat + total)) next := by
  intro body locOk
  have dstW : WritableReg (resultReg site.dst) := by
    rw [dstEq]
    exact locOk_writable locOk
  dsimp only [selectFrameAddrWith]
  split
  · have addStep :=
      Runs.imm (spec := spec) (state := site.state) (step :=
        ⟨.addi, resultReg site.dst, .sp, (total : Int), site.base⟩) ⟨body.sp, dstW.notSp⟩
    exact
      finish_site dstEq body locOk (addStep.mono (by simp) (by simp))
        (by simp [dstW.notZero, ImmOp.eval, ← BitVec.toNat_inj])
  · obtain ⟨built, run, holds⟩ :=
      movImm_runs (spec := spec) (dst := .t6) ⟨by decide, by decide⟩ total site.state
    have addStep :=
      Runs.thenReg run .add (resultReg site.dst) .sp .t6
        ((run.writes.regs .sp (show Reg.sp ∉ [Reg.t6] by decide)).trans body.sp) holds dstW.notSp
    exact
      finish_site dstEq body locOk (addStep.mono (by simp) (by simp))
        (by simp [dstW.notZero, RegOp.eval, ← BitVec.toNat_inj])

/-- Executing a selected load puts `value` in `site.dst` and satisfies `StraightBin`. -/
public theorem load_runs_site {spec : TargetSpec} (site : spec.target.PatSite) {dstLoc : Loc Reg}
    (width : Width) (offset : Nat) (dstEq : site.dst = site.ctx.spot dstLoc) :
    ∀ {addr : Lin.Operand (Loc Reg)} {code : List (Instr spec.W)}
      {addrVal value : BitVec spec.xlen},
      spec.target.kit.load site.ctx site.dst width (site.ctx.src addr) offset = .ok code →
        spec.target.InBody site.base site.ctx.frame.stackBytes site.state →
        spec.target.LocOk site.ctx.frame dstLoc →
        spec.target.OperandOk site.ctx.frame addr →
        spec.target.srcValue site.state (site.ctx.src addr) = some addrVal →
        loadWord spec.xlen (spec.target.mem site.state) width.bytes (effectiveAddr addrVal offset) =
          some value →
        ∃ next, StraightBin site code value next := by
  intro addr code addrVal value selected body dstOk addrOk addrHeld loaded
  simp only [TargetSpec.target, TargetSpec.kit, kitWith, bind, Except.bind, pure,
    Except.pure] at selected
  cases htw : spec.toWidth site.ctx width with
  | error e => simp [htw] at selected
  | ok mw =>
    simp only [htw, Except.ok.injEq] at selected
    obtain ⟨addrIn, runAddr, holdsAddr⟩ := toReg_runs (spec := spec) (.inl rfl) addrHeld
    have hmem : addrIn.mem = site.state.mem := runAddr.writes.mem_eq
    obtain ⟨read, load, valueHeld⟩ :=
      loadAt_runs mw (toRegWith spec.xlen spec.nDigits spec.wordWidth .t5 (site.ctx.src addr)).reg
        (resultReg site.dst) offset
        ((riscSel spec).toReg_not_mem addrOk
          (by simp [TargetSpec.target, TargetSpec.kit, kitWith, movesWith, scratch0]))
        (by
          rw [dstEq]
          exact locOk_writable dstOk)
        holdsAddr
        (by
          rw [spec.toWidth_bytes htw, hmem]
          exact loaded)
    obtain ⟨next, sb⟩ :=
      finish_site dstEq body dstOk ((runAddr.append load).mono (by simp) (by simp)) valueHeld
    refine ⟨next, { sb with run := ?_ }⟩
    rw [← selected]
    simpa only [selectLoadWith, scratch0, List.append_assoc] using sb.run

/-- Executing a selected store updates memory to `mem` and modifies only scratch registers. -/
public theorem store_runs_site {spec : TargetSpec} (site : spec.target.PatSite) (width : Width)
    (offset : Nat) (body : spec.target.InBody site.base site.ctx.frame.stackBytes site.state) :
    ∀ {addr src : Lin.Operand (Loc Reg)} {code : List (Instr spec.W)}
      {addrVal srcVal : BitVec spec.xlen} {mem : Memory},
      spec.target.kit.store site.ctx width (site.ctx.src addr) offset (site.ctx.src src) =
          .ok code →
        spec.target.OperandOk site.ctx.frame addr →
        spec.target.OperandOk site.ctx.frame src →
        spec.target.srcValue site.state (site.ctx.src addr) = some addrVal →
        spec.target.srcValue site.state (site.ctx.src src) = some srcVal →
        storeWord (spec.target.mem site.state) width.bytes (effectiveAddr addrVal offset) srcVal =
          some mem →
        ∃ next, StoreOut spec.target code site.state mem next := by
  intro addr src code addrVal srcVal mem selected addrOk srcOk addrHeld srcHeld stored
  simp only [TargetSpec.target, TargetSpec.kit, kitWith, bind, Except.bind, pure,
    Except.pure] at selected
  cases htw : spec.toWidth site.ctx width with
  | error e => simp [htw] at selected
  | ok mw =>
    simp only [htw, Except.ok.injEq] at selected
    obtain ⟨writable, hmemEq⟩ := SelTarget.storeWord_some.mp stored
    obtain ⟨both, twoOut⟩ :=
      (riscSel spec).toReg_two true (site := site) (inputs := ⟨src, addr, srcVal, addrVal⟩) body
        ⟨srcOk, addrOk, srcHeld, addrHeld⟩
    have hmem : both.mem = site.state.mem := twoOut.ran.writes.mem_eq
    obtain ⟨next, store, memNext⟩ :=
      storeAt_runs
        ⟨mw, (toRegWith spec.xlen spec.nDigits spec.wordWidth .t5 (site.ctx.src addr)).reg,
          (toRegWith spec.xlen spec.nDigits spec.wordWidth .t6 (site.ctx.src src)).reg, addrVal,
          srcVal, offset⟩
        { baseNotT4 :=
            (riscSel spec).toReg_not_mem addrOk
              (by simp [TargetSpec.target, TargetSpec.kit, kitWith, movesWith, scratch0])
          srcNotT4 :=
            (riscSel spec).toReg_not_mem srcOk
              (by simp [TargetSpec.target, TargetSpec.kit, kitWith, movesWith, scratch1])
          baseHeld := twoOut.rhsHeld
          srcHeld := twoOut.lhsHeld
          writable := by
            rw [spec.toWidth_bytes htw, hmem]
            exact writable }
    have fullRun :=
      (twoOut.ran.append store).mono (regs' := [.t4, .t5, .t6])
        (by simp [TargetSpec.target, TargetSpec.kit, kitWith, movesWith, scratch0, scratch1])
        (fun _ h => h)
    have out :=
      (riscSel spec).store_done fullRun (fun _ hr => scratch_mem hr) (mem := mem)
        (by
          rw [TargetSpec.target_mem, memNext, hmem, spec.toWidth_bytes htw]
          exact hmemEq.symm)
    exact
      ⟨next,
        { out with
          ran := by
            rw [← selected]
            simpa only [selectStoreWith, TargetSpec.target, TargetSpec.kit, kitWith, movesWith,
              scratch0, scratch1, ↓reduceIte, List.append_assoc] using out.ran }⟩

/-- A conditional jump on a register or frame word branches when the word is nonzero. -/
public theorem jnz_runs_site {spec : TargetSpec} (site : spec.target.PatSite) {loc : Loc Reg}
    (label : Nat) {value : BitVec spec.xlen}
    (holds : spec.target.spotValue site.state (site.ctx.spot loc) = some value) :
    ∃ res : BranchData spec.target,
      BranchOut spec.target (spec.target.kit.jnz (.loc (site.ctx.spot loc)) label) label
        (value != 0) site.state res := by
  obtain ⟨next, run, holdsReg⟩ :=
    toReg_runs (spec := spec) (.inl rfl) (src := .loc (site.ctx.spot loc)) holds
  let srcReg := (toRegWith spec.xlen spec.nDigits spec.wordWidth .t5 (.loc (site.ctx.spot loc))).reg
  exact
    ⟨⟨_, .branch .ne srcReg .zero label, fun s => do
        let lv ← s.get srcReg
        let rv ← s.get .zero
        return Cond.eval spec.xlen .ne lv rv, next⟩,
      ⟨rfl, rfl, run.straight, by simp [srcReg, holdsReg, Cond.eval], [.t4, .t5, .t6],
        (run.mono (regs' := [.t4, .t5, .t6]) (by simp) (fun _ h => h)).writes, fun _ hr =>
        scratch_mem hr⟩⟩

/-- A comparison and jump branches when `cmp.eval inputs.lhsVal inputs.rhsVal` holds. -/
public theorem jcmp_runs_site {spec : TargetSpec} (site : spec.target.PatSite) (cmp : Lin.Cmp)
    (label : Nat) :
    ∀ {inputs : spec.target.BinInputs},
      spec.target.InBody site.base site.ctx.frame.stackBytes site.state →
        BinOperands site inputs →
        ∃ res : BranchData spec.target,
          BranchOut spec.target
            (spec.target.kit.jcmp cmp (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs) label)
            label (cmp.eval inputs.lhsVal inputs.rhsVal) site.state res := by
  intro inputs body ops
  obtain ⟨both, twoOut⟩ := (riscSel spec).toReg_two false body ops
  have hl := twoOut.lhsHeld
  have hr := twoOut.rhsHeld
  simp only [Bool.false_eq_true, ↓reduceIte, TargetSpec.target, TargetSpec.kit, kitWith, movesWith,
    scratch0, scratch1] at hl hr
  cases cmp <;>
    exact
      ⟨⟨_, _, _, both⟩,
        ⟨rfl, rfl, twoOut.ran.straight, by
          simp [scratch0, scratch1, hl, hr, Cond.eval, Lin.Cmp.eval]
          try omega, _, twoOut.ran.writes, fun r hr =>
          scratch_mem
            (by
              simpa [TargetSpec.target, TargetSpec.kit, kitWith, movesWith, scratch0,
                scratch1] using hr)⟩⟩

end Millipede.RV
