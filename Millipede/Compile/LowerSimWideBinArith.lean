module

public import Millipede.Compile.LowerSimWide
import Millipede.Core.Sem

/-!
# Simulation of wide 64-bit binary operations on 32-bit targets

Simulation proofs for arithmetic and bitwise cases of `binWideCode`, driven by `LowerSimHoare`
pure-block lifting (`WidePairPost.of_isPure` and `FlatSpec.of_isPure`) and the limb homomorphism
and Core-to-`BitVec 64` bridge in `LowerSimLimb64`. `binWide_add_reaches` handles 64-bit `add`
and `addW`, `binWide_sub_reaches` handles `sub` and `subW`, `binWide_mul_reaches` handles `mul`
and `mulW`, `binWide_mulHi_reaches` handles the upper 64 bits of unsigned 64×64 multiplication,
and `binWide_bits_reaches` handles `band`, `bor`, and `bxor`.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-- Shared proof obligations for all 2-slot wide 64-bit binary operations. This is proof-only
evidence. -/
public structure WideBinReq (c : WideBinCtx) : Prop where
  /-- scalar type is 64-bit -/
  tyWide : c.scalarTy = .u64 ∨ c.scalarTy = .i64
  /-- `binWideCode` lowered to `c.code` and `c.after` -/
  lowered :
    binWideCode c.op c.scalarTy c.dstLo c.dstHi c.lhsLo c.lhsHi c.rhsLo c.rhsHi c.alloc =
      .ok (c.code, c.after)
  /-- operand slots, disjointness, and input limb values -/
  args :
    WideBinArgs c.alloc c.dstLo c.dstHi c.lhsLo c.lhsHi c.rhsLo c.rhsHi c.startState.frame c.lhsVal
      c.rhsVal
  /-- Core binary operator evaluated to `c.resultVal` -/
  applied : Core.BinOp.apply .w32 c.op c.scalarTy c.lhsVal c.rhsVal = some c.resultVal

/-- Bridges any `pair64` identity matching the 64-bit Flat operator directly to both result-limb
equalities for `c.resultVal`. -/
private theorem WideBinReq.limbs {c : WideBinCtx} (req : WideBinReq c) {lo hi : BitVec 32}
    (hPair :
      pair64 lo hi =
        (binOpOf .w64 c.op c.scalarTy).1.eval (BitVec.ofNat 64 c.lhsVal)
          (BitVec.ofNat 64 c.rhsVal)) :
    lo = BitVec.ofNat 32 (valNumber c.resultVal % 2 ^ 32) ∧
      hi = BitVec.ofNat 32 (valNumber c.resultVal / 2 ^ 32) := by
  have hB :=
    binApply_w32_wide (bin := ⟨c.op, c.scalarTy, c.lhsVal, c.rhsVal, c.resultVal⟩) req.tyWide
      ⟨req.args.ha, req.args.hb⟩ req.applied
  exact limbs_of_pair64 hPair hB.1 hB.2

/-- Input operand evaluations expressed via `lo32` and `hi32` of the 64-bit operands. This is
proof-only evidence. -/
private structure WideBinLimbs (c : WideBinCtx) : Prop where
  /-- low 32-bit limb of the left operand -/
  alo : c.lhsLo.eval c.startState.frame = lo32 (BitVec.ofNat 64 c.lhsVal)
  /-- high 32-bit limb of the left operand -/
  ahi : c.lhsHi.eval c.startState.frame = hi32 (BitVec.ofNat 64 c.lhsVal)
  /-- low 32-bit limb of the right operand -/
  blo : c.rhsLo.eval c.startState.frame = lo32 (BitVec.ofNat 64 c.rhsVal)
  /-- high 32-bit limb of the right operand -/
  bhi : c.rhsHi.eval c.startState.frame = hi32 (BitVec.ofNat 64 c.rhsVal)

/-- Evaluates the four 32-bit input operands as `lo32`/`hi32` limbs. -/
private theorem wideBin_eval_limbs {c : WideBinCtx} (req : WideBinReq c) : WideBinLimbs c :=
  ⟨req.args.halo.trans (lo32_ofNat _).symm, req.args.hahi.trans (hi32_ofNat req.args.ha).symm,
    req.args.hblo.trans (lo32_ofNat _).symm, req.args.hbhi.trans (hi32_ofNat req.args.hb).symm⟩

/-- Simulation proof for 64-bit `add` and `addW` lowered by `binWideCode`. -/
public theorem binWide_add_reaches {c : WideBinCtx} (req : WideBinReq c)
    (hop : c.op = .add ∨ c.op = .addW) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have args := req.args
  have hL := req.lowered
  have hLow :
    seqs
          [.bin c.dstLo .add c.lhsLo c.rhsLo, .bin c.alloc.nextSlot .ult (.slot c.dstLo) c.lhsLo,
            .bin c.dstHi .add c.lhsHi c.rhsHi,
            .bin c.dstHi .add (.slot c.dstHi) (.slot c.alloc.nextSlot)] =
        c.code ∧
      { c.alloc with nextSlot := c.alloc.nextSlot + 1 } = c.after := by
    rcases hop with hOp | hOp <;>
      · rw [hOp] at hL
        exact Prod.mk.inj (Except.ok.inj hL)
  have hIn := wideBin_eval_limbs req
  have hLimbs :=
    req.limbs
      (by
        rcases hop with hOp | hOp <;> rcases req.tyWide with hTy | hTy <;>
          simpa [hOp, hTy, binOpOf, Flat.BinOp.eval] using
            pair64_add_carry (BitVec.ofNat 64 c.lhsVal) (BitVec.ofNat 64 c.rhsVal))
  have hrLoLt := args.hrlo_lt
  have hrHiLt := args.hrhi_lt
  refine
    WidePairPost.of_isPure
      ⟨by
        rw [← hLow.2]
        dsimp only
        omega, by rw [← hLow.2]⟩
      ⟨by
        rw [← hLow.1]
        rfl, fun d hd => by
        rw [← hLow.1] at hd
        simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
        simp only [Footprint.pair]
        omega⟩
      ⟨?_, ?_⟩
  · rw [← hLow.1]
    dsimp only [runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, args.hrNe, hIn.alo,
      hIn.blo]
    exact hLimbs.1
  · rw [← hLow.1]
    dsimp only [runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
      operand_eval_set_ge args.ahiBelow, operand_eval_set_ge args.bhiBelow,
      operand_eval_set_not_mem args.rloNot.alo, operand_eval_set_not_mem args.rloNot.ahi,
      operand_eval_set_not_mem args.rloNot.bhi, hIn.alo, hIn.ahi, hIn.blo, hIn.bhi]
    exact hLimbs.2

/-- Simulation proof for 64-bit `sub` and `subW` lowered by `binWideCode`. -/
public theorem binWide_sub_reaches {c : WideBinCtx} (req : WideBinReq c)
    (hop : c.op = .sub ∨ c.op = .subW) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have args := req.args
  have hL := req.lowered
  have hLow :
    seqs
          [.bin c.alloc.nextSlot .ult c.lhsLo c.rhsLo, .bin c.dstLo .sub c.lhsLo c.rhsLo,
            .bin c.dstHi .sub c.lhsHi c.rhsHi,
            .bin c.dstHi .sub (.slot c.dstHi) (.slot c.alloc.nextSlot)] =
        c.code ∧
      { c.alloc with nextSlot := c.alloc.nextSlot + 1 } = c.after := by
    rcases hop with hOp | hOp <;>
      · rw [hOp] at hL
        exact Prod.mk.inj (Except.ok.inj hL)
  have hIn := wideBin_eval_limbs req
  have hLimbs :=
    req.limbs
      (by
        rcases hop with hOp | hOp <;> rcases req.tyWide with hTy | hTy <;>
          simpa [hOp, hTy, binOpOf, Flat.BinOp.eval] using
            pair64_sub_borrow (BitVec.ofNat 64 c.lhsVal) (BitVec.ofNat 64 c.rhsVal))
  have hrLoLt := args.hrlo_lt
  have hrHiLt := args.hrhi_lt
  refine
    WidePairPost.of_isPure
      ⟨by
        rw [← hLow.2]
        dsimp only
        omega, by rw [← hLow.2]⟩
      ⟨by
        rw [← hLow.1]
        rfl, fun d hd => by
        rw [← hLow.1] at hd
        simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
        simp only [Footprint.pair]
        omega⟩
      ⟨?_, ?_⟩
  · rw [← hLow.1]
    dsimp only [runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ↓reduceIte, args.hrNe,
      operand_eval_set_ge args.aloBelow, operand_eval_set_ge args.bloBelow, hIn.alo, hIn.blo]
    exact hLimbs.1
  · rw [← hLow.1]
    dsimp only [runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
      operand_eval_set_ge args.ahiBelow, operand_eval_set_ge args.bhiBelow,
      operand_eval_set_not_mem args.rloNot.ahi, operand_eval_set_not_mem args.rloNot.bhi, hIn.alo,
      hIn.ahi, hIn.blo, hIn.bhi]
    exact hLimbs.2

/-- Simulation proof for 64-bit `mul` and `mulW` lowered by `binWideCode`. -/
public theorem binWide_mul_reaches {c : WideBinCtx} (req : WideBinReq c)
    (hop : c.op = .mul ∨ c.op = .mulW) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have args := req.args
  have hL := req.lowered
  have hLow :
    seqs
          [.bin c.dstLo .mul c.lhsLo c.rhsLo, .bin c.alloc.nextSlot .mulhu c.lhsLo c.rhsLo,
            .bin (c.alloc.nextSlot + 1) .mul c.lhsLo c.rhsHi,
            .bin (c.alloc.nextSlot + 2) .mul c.lhsHi c.rhsLo,
            .bin c.dstHi .add (.slot c.alloc.nextSlot) (.slot (c.alloc.nextSlot + 1)),
            .bin c.dstHi .add (.slot c.dstHi) (.slot (c.alloc.nextSlot + 2))] =
        c.code ∧
      { c.alloc with nextSlot := c.alloc.nextSlot + 3 } = c.after := by
    rcases hop with hOp | hOp <;>
      · rw [hOp] at hL
        exact Prod.mk.inj (Except.ok.inj hL)
  have hIn := wideBin_eval_limbs req
  have hLimbs :=
    req.limbs
      (by
        rcases hop with hOp | hOp <;> rcases req.tyWide with hTy | hTy <;>
          simpa [hOp, hTy, binOpOf, Flat.BinOp.eval] using
            pair64_mul (BitVec.ofNat 64 c.lhsVal) (BitVec.ofNat 64 c.rhsVal))
  have hrLoLt := args.hrlo_lt
  have hrHiLt := args.hrhi_lt
  refine
    WidePairPost.of_isPure
      ⟨by
        rw [← hLow.2]
        dsimp only
        omega, by rw [← hLow.2]⟩
      ⟨by
        rw [← hLow.1]
        rfl, fun d hd => by
        rw [← hLow.1] at hd
        simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
        simp only [Footprint.pair]
        omega⟩
      ⟨?_, ?_⟩
  · rw [← hLow.1]
    dsimp only [runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, args.hrNe, hIn.alo,
      hIn.blo]
    exact hLimbs.1
  · rw [← hLow.1]
    dsimp only [runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
      operand_eval_set_ge args.aloBelow, operand_eval_set_ge args.ahiBelow,
      operand_eval_set_ge args.bloBelow, operand_eval_set_ge args.bhiBelow,
      operand_eval_set_not_mem args.rloNot.alo, operand_eval_set_not_mem args.rloNot.ahi,
      operand_eval_set_not_mem args.rloNot.blo, operand_eval_set_not_mem args.rloNot.bhi, hIn.alo,
      hIn.ahi, hIn.blo, hIn.bhi]
    exact hLimbs.2

/-- Stage 1 statement list of `binWide_mulHi_reaches`: the seven 32-bit partial products. -/
private def mulHiStmts1 (c : WideBinCtx) : List Flat.Stmt :=
  [.bin c.alloc.nextSlot .mulhu c.lhsLo c.rhsLo, .bin (c.alloc.nextSlot + 1) .mul c.lhsLo c.rhsHi,
    .bin (c.alloc.nextSlot + 2) .mulhu c.lhsLo c.rhsHi,
    .bin (c.alloc.nextSlot + 3) .mul c.lhsHi c.rhsLo,
    .bin (c.alloc.nextSlot + 4) .mulhu c.lhsHi c.rhsLo,
    .bin (c.alloc.nextSlot + 5) .mul c.lhsHi c.rhsHi,
    .bin (c.alloc.nextSlot + 6) .mulhu c.lhsHi c.rhsHi]

/-- Stage 2a statement list of `binWide_mulHi_reaches`: middle-column carry sum `cmid`. -/
private def mulHiStmts2a (c : WideBinCtx) : List Flat.Stmt :=
  [.bin (c.alloc.nextSlot + 7) .add (.slot c.alloc.nextSlot) (.slot (c.alloc.nextSlot + 1)),
    .bin (c.alloc.nextSlot + 8) .ult (.slot (c.alloc.nextSlot + 7)) (.slot c.alloc.nextSlot),
    .bin (c.alloc.nextSlot + 9) .add (.slot (c.alloc.nextSlot + 7)) (.slot (c.alloc.nextSlot + 3)),
    .bin (c.alloc.nextSlot + 10) .ult (.slot (c.alloc.nextSlot + 9)) (.slot (c.alloc.nextSlot + 7)),
    .bin (c.alloc.nextSlot + 11) .add (.slot (c.alloc.nextSlot + 8))
      (.slot (c.alloc.nextSlot + 10))]

/-- Stage 2b statement list of `binWide_mulHi_reaches`: high-limb accumulation into `(dstLo, dstHi)`. -/
private def mulHiStmts2b (c : WideBinCtx) : List Flat.Stmt :=
  [.bin (c.alloc.nextSlot + 12) .add (.slot (c.alloc.nextSlot + 2)) (.slot (c.alloc.nextSlot + 4)),
    .bin (c.alloc.nextSlot + 13) .ult (.slot (c.alloc.nextSlot + 12))
      (.slot (c.alloc.nextSlot + 2)),
    .bin (c.alloc.nextSlot + 14) .add (.slot (c.alloc.nextSlot + 12))
      (.slot (c.alloc.nextSlot + 5)),
    .bin (c.alloc.nextSlot + 15) .ult (.slot (c.alloc.nextSlot + 14))
      (.slot (c.alloc.nextSlot + 12)),
    .bin c.dstLo .add (.slot (c.alloc.nextSlot + 14)) (.slot (c.alloc.nextSlot + 11)),
    .bin (c.alloc.nextSlot + 16) .ult (.slot c.dstLo) (.slot (c.alloc.nextSlot + 14)),
    .bin (c.alloc.nextSlot + 17) .add (.slot (c.alloc.nextSlot + 13))
      (.slot (c.alloc.nextSlot + 15)),
    .bin (c.alloc.nextSlot + 17) .add (.slot (c.alloc.nextSlot + 17))
      (.slot (c.alloc.nextSlot + 16)),
    .bin c.dstHi .add (.slot (c.alloc.nextSlot + 6)) (.slot (c.alloc.nextSlot + 17))]

/-- Postcondition after Stage 1 of `binWide_mulHi_reaches`. This is proof-only evidence. -/
private structure MulHiStage1 (c : WideBinCtx) (st : Flat.State 32) : Prop where
  /-- `p00h` slot value -/
  p00h :
    st.frame.slots c.alloc.nextSlot =
      Flat.BinOp.mulhu.eval (lo32 (BitVec.ofNat 64 c.lhsVal)) (lo32 (BitVec.ofNat 64 c.rhsVal))
  /-- `p01l` slot value -/
  p01l :
    st.frame.slots (c.alloc.nextSlot + 1) =
      lo32 (BitVec.ofNat 64 c.lhsVal) * hi32 (BitVec.ofNat 64 c.rhsVal)
  /-- `p01h` slot value -/
  p01h :
    st.frame.slots (c.alloc.nextSlot + 2) =
      Flat.BinOp.mulhu.eval (lo32 (BitVec.ofNat 64 c.lhsVal)) (hi32 (BitVec.ofNat 64 c.rhsVal))
  /-- `p10l` slot value -/
  p10l :
    st.frame.slots (c.alloc.nextSlot + 3) =
      hi32 (BitVec.ofNat 64 c.lhsVal) * lo32 (BitVec.ofNat 64 c.rhsVal)
  /-- `p10h` slot value -/
  p10h :
    st.frame.slots (c.alloc.nextSlot + 4) =
      Flat.BinOp.mulhu.eval (hi32 (BitVec.ofNat 64 c.lhsVal)) (lo32 (BitVec.ofNat 64 c.rhsVal))
  /-- `p11l` slot value -/
  p11l :
    st.frame.slots (c.alloc.nextSlot + 5) =
      hi32 (BitVec.ofNat 64 c.lhsVal) * hi32 (BitVec.ofNat 64 c.rhsVal)
  /-- `p11h` slot value -/
  p11h :
    st.frame.slots (c.alloc.nextSlot + 6) =
      Flat.BinOp.mulhu.eval (hi32 (BitVec.ofNat 64 c.lhsVal)) (hi32 (BitVec.ofNat 64 c.rhsVal))

/-- Postcondition after Stage 2a of `binWide_mulHi_reaches`. This is proof-only evidence. -/
private structure MulHiStage2a (c : WideBinCtx) (st : Flat.State 32) : Prop where
  /-- `p01h` slot value -/
  p01h :
    st.frame.slots (c.alloc.nextSlot + 2) =
      Flat.BinOp.mulhu.eval (lo32 (BitVec.ofNat 64 c.lhsVal)) (hi32 (BitVec.ofNat 64 c.rhsVal))
  /-- `p10h` slot value -/
  p10h :
    st.frame.slots (c.alloc.nextSlot + 4) =
      Flat.BinOp.mulhu.eval (hi32 (BitVec.ofNat 64 c.lhsVal)) (lo32 (BitVec.ofNat 64 c.rhsVal))
  /-- `p11l` slot value -/
  p11l :
    st.frame.slots (c.alloc.nextSlot + 5) =
      hi32 (BitVec.ofNat 64 c.lhsVal) * hi32 (BitVec.ofNat 64 c.rhsVal)
  /-- `p11h` slot value -/
  p11h :
    st.frame.slots (c.alloc.nextSlot + 6) =
      Flat.BinOp.mulhu.eval (hi32 (BitVec.ofNat 64 c.lhsVal)) (hi32 (BitVec.ofNat 64 c.rhsVal))
  /-- middle-column carry sum `cmid` -/
  cmid :
    let a := BitVec.ofNat 64 c.lhsVal
    let b := BitVec.ofNat 64 c.rhsVal
    let p00h := Flat.BinOp.mulhu.eval (lo32 a) (lo32 b)
    let p01l := lo32 a * hi32 b
    st.frame.slots (c.alloc.nextSlot + 11) =
      carry32 p00h p01l + carry32 (p00h + p01l) (hi32 a * lo32 b)

/-- Stage 1 Hoare spec for `binWide_mulHi_reaches`. -/
private theorem mulHi_stage1_spec {c : WideBinCtx} (req : WideBinReq c) :
    FlatSpec c.flatCtx (Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi) 0
      (fun st => st = c.startState) (seqs (mulHiStmts1 c)) (MulHiStage1 c) := by
  have args := req.args
  have hIn := wideBin_eval_limbs req
  have hWrites :
    ∀ d ∈ pureWrites (seqs (mulHiStmts1 c)),
      (Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi).slots d :=
    fun d hd => by
    simp only [mulHiStmts1, pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
    simp only [Footprint.pair]
    omega
  refine FlatSpec.of_isPure rfl hWrites fun st hEq => ?_
  subst hEq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    dsimp only [mulHiStmts1, runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte,
      operand_eval_set_ge args.aloBelow, operand_eval_set_ge args.ahiBelow,
      operand_eval_set_ge args.bloBelow, operand_eval_set_ge args.bhiBelow, hIn.alo, hIn.ahi,
      hIn.blo, hIn.bhi]
    try rfl

/-- Stage 2a Hoare spec for `binWide_mulHi_reaches`. -/
private theorem mulHi_stage2a_spec {c : WideBinCtx} :
    FlatSpec c.flatCtx (Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi) 0 (MulHiStage1 c)
      (seqs (mulHiStmts2a c)) (MulHiStage2a c) := by
  let fp : Footprint := ⟨fun k => c.alloc.nextSlot + 7 ≤ k, false⟩
  have hWrites : ∀ d ∈ pureWrites (seqs (mulHiStmts2a c)), fp.slots d := fun d hd => by
    simp only [mulHiStmts2a, pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
    simp only [fp]
    omega
  have hLe : fp.Le (Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi) :=
    ⟨fun k hk => by
      simp only [fp, Footprint.pair] at hk ⊢
      omega, id⟩
  refine (FlatSpec.of_isPure (fp := fp) rfl hWrites fun st s1 => ?_).weaken hLe
  have hFp := FramePreserved.of_isPure (fp := fp) (st := st) rfl hWrites
  have hKeep : ∀ k < c.alloc.nextSlot + 7, ¬fp.slots k := fun k hk => by
    dsimp only [fp]
    omega
  refine
    ⟨(hFp.slots _ (hKeep _ (by omega))).trans s1.p01h,
      (hFp.slots _ (hKeep _ (by omega))).trans s1.p10h,
      (hFp.slots _ (hKeep _ (by omega))).trans s1.p11l,
      (hFp.slots _ (hKeep _ (by omega))).trans s1.p11h, ?_⟩
  dsimp only [mulHiStmts2a, runPure, seqs]
  simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot, s1.p00h,
    s1.p01l, s1.p10l]
  rfl

/-- Stage 2b Hoare spec for `binWide_mulHi_reaches`. -/
private theorem mulHi_stage2b_spec {c : WideBinCtx} (req : WideBinReq c) :
    FlatSpec c.flatCtx (Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi) 0 (MulHiStage2a c)
      (seqs (mulHiStmts2b c))
      (fun st =>
        st.frame.slots c.dstLo =
            (mul128Limbs (BitVec.ofNat 64 c.lhsVal) (BitVec.ofNat 64 c.rhsVal)).limb2 ∧
          st.frame.slots c.dstHi =
            (mul128Limbs (BitVec.ofNat 64 c.lhsVal) (BitVec.ofNat 64 c.rhsVal)).limb3) := by
  have hrLoLt := req.args.hrlo_lt
  have hrHiLt := req.args.hrhi_lt
  have hrNe := req.args.hrNe
  have hWrites :
    ∀ d ∈ pureWrites (seqs (mulHiStmts2b c)),
      (Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi).slots d :=
    fun d hd => by
    simp only [mulHiStmts2b, pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
    simp only [Footprint.pair]
    omega
  refine FlatSpec.of_isPure rfl hWrites fun st s2 => ⟨?_, ?_⟩
  · dsimp only [mulHiStmts2b, runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
      s2.p01h, s2.p10h, s2.p11l, s2.cmid]
    rfl
  · dsimp only [mulHiStmts2b, runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
      s2.p01h, s2.p10h, s2.p11l, s2.p11h, s2.cmid]
    rfl

/-- Simulation proof for 64-bit unsigned `mulHi` lowered by `binWideCode`. -/
public theorem binWide_mulHi_reaches {c : WideBinCtx} (req : WideBinReq c) (hop : c.op = .mulHi) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have hU64 : c.scalarTy = .u64 := by
    rcases req.tyWide with hTy | hTy
    · exact hTy
    · have hApp := req.applied
      simp [hop, hTy, Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed, Core.BinOp.isSigned,
        Scalar.result] at hApp
  have hL := req.lowered
  rw [hop] at hL
  obtain ⟨hcode, hafter⟩ := Prod.mk.inj (Except.ok.inj hL)
  have hLimbs :=
    req.limbs
      (by
        simpa [hop, hU64, binOpOf] using
          pair64_mulHi (BitVec.ofNat 64 c.lhsVal) (BitVec.ofNat 64 c.rhsVal))
  have hSpec :=
    (((mulHi_stage1_spec req).seqs_append mulHi_stage2a_spec).seqs_append
          (mulHi_stage2b_spec req)).conseq
      (fun _ h => h) (fun _ h => And.intro (h.1.trans hLimbs.1) (h.2.trans hLimbs.2))
  refine
    WidePairPost.of_flatSpec
      (by
        rw [← hafter]
        dsimp only
        omega)
      (by
        rw [← hafter]
        exact Nat.le_refl _)
      ?_
  rw [← hcode]
  exact
    hSpec.castCost
      (by
        rw [← hafter]
        simp)

/-- Simulation proof for 64-bit `band`, `bor`, and `bxor` lowered by `binWideCode`. -/
public theorem binWide_bits_reaches {c : WideBinCtx} (req : WideBinReq c)
    (hop : c.op = .band ∨ c.op = .bor ∨ c.op = .bxor) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have args := req.args
  let flatOp : Flat.BinOp :=
    match c.op with
    | .band => .band
    | .bor => .bor
    | _ => .bxor
  have hLow :
    seqs [.bin c.dstLo flatOp c.lhsLo c.rhsLo, .bin c.dstHi flatOp c.lhsHi c.rhsHi] = c.code ∧
      c.alloc = c.after := by
    have hL := req.lowered
    rcases hop with hOp | hOp | hOp <;>
      · simp only [hOp, flatOp] at hL ⊢
        exact Prod.mk.inj (Except.ok.inj hL)
  have hIn := wideBin_eval_limbs req
  have hLimbs :
    flatOp.eval (lo32 (BitVec.ofNat 64 c.lhsVal)) (lo32 (BitVec.ofNat 64 c.rhsVal)) =
        BitVec.ofNat 32 (valNumber c.resultVal % 2 ^ 32) ∧
      flatOp.eval (hi32 (BitVec.ofNat 64 c.lhsVal)) (hi32 (BitVec.ofNat 64 c.rhsVal)) =
        BitVec.ofNat 32 (valNumber c.resultVal / 2 ^ 32) :=
    req.limbs
      (by
        rcases hop with hOp | hOp | hOp <;> rcases req.tyWide with hTy | hTy
        · simpa [hOp, hTy, flatOp, binOpOf, Flat.BinOp.eval] using
            pair64_and (BitVec.ofNat 64 c.lhsVal) (BitVec.ofNat 64 c.rhsVal)
        · simpa [hOp, hTy, flatOp, binOpOf, Flat.BinOp.eval] using
            pair64_and (BitVec.ofNat 64 c.lhsVal) (BitVec.ofNat 64 c.rhsVal)
        · simpa [hOp, hTy, flatOp, binOpOf, Flat.BinOp.eval] using
            pair64_or (BitVec.ofNat 64 c.lhsVal) (BitVec.ofNat 64 c.rhsVal)
        · simpa [hOp, hTy, flatOp, binOpOf, Flat.BinOp.eval] using
            pair64_or (BitVec.ofNat 64 c.lhsVal) (BitVec.ofNat 64 c.rhsVal)
        · simpa [hOp, hTy, flatOp, binOpOf, Flat.BinOp.eval] using
            pair64_xor (BitVec.ofNat 64 c.lhsVal) (BitVec.ofNat 64 c.rhsVal)
        · simpa [hOp, hTy, flatOp, binOpOf, Flat.BinOp.eval] using
            pair64_xor (BitVec.ofNat 64 c.lhsVal) (BitVec.ofNat 64 c.rhsVal))
  refine
    WidePairPost.of_isPure
      ⟨by
        rw [← hLow.2]
        exact Nat.le_refl _, by rw [← hLow.2]⟩
      ⟨by
        rw [← hLow.1]
        rfl, fun d hd => by
        rw [← hLow.1] at hd
        simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
        simp only [Footprint.pair]
        omega⟩
      ⟨?_, ?_⟩
  · rw [← hLow.1]
    dsimp only [runPure, seqs]
    simp only [Frame.set_slots, ↓reduceIte, args.hrNe, hIn.alo, hIn.blo]
    exact hLimbs.1
  · rw [← hLow.1]
    dsimp only [runPure, seqs]
    simp only [Frame.set_slots, ↓reduceIte, operand_eval_set_not_mem args.rloNot.ahi,
      operand_eval_set_not_mem args.rloNot.bhi, hIn.ahi, hIn.bhi]
    exact hLimbs.2

end Millipede.Lower.Sim
