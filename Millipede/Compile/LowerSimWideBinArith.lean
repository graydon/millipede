module

public import Millipede.Compile.LowerSimWide
import Millipede.Core.Sem

/-!
# Simulation of wide 64-bit binary operations on 32-bit targets

Simulation proofs for arithmetic and bitwise cases of `binWideCode`, driven by the limb
homomorphism and Core-to-`BitVec 64` bridge in `LowerSimLimb64`. `binWide_add_reaches` handles
64-bit `add` and `addW`, `binWide_sub_reaches` handles `sub` and `subW`, `binWide_mul_reaches`
handles `mul` and `mulW`, `binWide_mulHi_reaches` handles the upper 64 bits of unsigned 64×64
multiplication, and `binWide_bits_reaches` handles `band`, `bor`, and `bxor`.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-- Right-shifting a natural number never increases it past a strict upper bound. -/
public theorem shiftRight_lt_of_lt {x n : Nat} (hx : x < n) (b : Nat) : x >>> b < n := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx

/-- Frame-preservation bundle for `binWide_hop_eval`. This is data. -/
public structure WideFrameHop where
  /-- allocator whose `nextSlot` bounds operand slots -/
  alloc : Alloc
  /-- low destination slot -/
  dstLo : Nat
  /-- high destination slot -/
  dstHi : Nat
  /-- operand being evaluated -/
  opnd : Flat.Operand
  /-- frame before executing updates -/
  frameBefore : Flat.Frame 32
  /-- frame after executing updates -/
  frameAfter : Flat.Frame 32

/-- An operand evaluates identically across frames that agree on pre-existing non-destination slots. -/
public theorem binWide_hop_eval {hop : WideFrameHop}
    (hBelow : ∀ m ∈ operandSlots hop.opnd, m < hop.alloc.nextSlot)
    (hNot : hop.dstLo ∉ operandSlots hop.opnd ∧ hop.dstHi ∉ operandSlots hop.opnd)
    (hPres :
      ∀ k < hop.alloc.nextSlot,
        k ≠ hop.dstLo → k ≠ hop.dstHi → hop.frameAfter.slots k = hop.frameBefore.slots k) :
    hop.opnd.eval hop.frameAfter = hop.opnd.eval hop.frameBefore := by
  cases hOp : hop.opnd with
  | imm _ => rfl
  | slot n =>
    rw [hOp] at hBelow hNot
    simp only [operandSlots, List.mem_singleton, forall_eq] at hBelow hNot
    exact hPres n hBelow (fun e => hNot.1 e.symm) (fun e => hNot.2 e.symm)

/-- Signed `i64` interpretation expressed as a piecewise cast around `2 ^ 63`. -/
public theorem toInt_i64_eq (a : Nat) :
    Scalar.toInt .w32 .i64 a = if a < 2 ^ 63 then (a : Int) else (a : Int) - 2 ^ 64 := by
  unfold Scalar.toInt
  change (if decide (2 ^ 64 ≤ 2 * a) = true then (a : Int) - (2 ^ 64 : Nat) else (a : Int)) = _
  by_cases h63 : a < 2 ^ 63
  · rw [ite_eq_right
        (by
          rw [decide_eq_true_eq]
          omega),
      ite_eq_left h63]
  · rw [ite_eq_left
        (by
          rw [decide_eq_true_eq]
          omega),
      ite_eq_right h63]
    rfl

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

/-- Writing a slot absent from an operand leaves its evaluation unchanged. -/
private theorem operand_eval_set_not_mem {f : Flat.Frame 32} {op : Flat.Operand} {s : Nat}
    {v : Word 32} (hnot : s ∉ operandSlots op) : op.eval (f.set s v) = op.eval f :=
  operand_eval_congr op (fun k hk => by simp [Frame.set_slots, ne_of_not_mem hnot hk])

/-- Writing a slot at or above an operand's slot bound leaves its evaluation unchanged. -/
private theorem operand_eval_set_ge {f : Flat.Frame 32} {op : Flat.Operand} {n s : Nat}
    {v : Word 32} (hbel : ∀ k ∈ operandSlots op, k < n) (hge : n ≤ s) :
    op.eval (f.set s v) = op.eval f :=
  operand_eval_congr op
    (fun k hk => by
      have := hbel k hk
      simp [Frame.set_slots, show k ≠ s by omega])

/-- Proof obligations for lifting a single pure `WideBinCtx` execution into `WidePairPost`. This is
proof-only evidence. -/
private structure WidePureReq (c : WideBinCtx) (slotsAdded : Nat) (finalFrame : Flat.Frame 32) :
    Prop where
  /-- allocator advances only `nextSlot` by `slotsAdded` -/
  afterEq : { c.alloc with nextSlot := c.alloc.nextSlot + slotsAdded } = c.after
  /-- pure execution yields `finalFrame` -/
  exec : execPure c.startState.frame c.code = some finalFrame
  /-- all written slots are `dstLo`, `dstHi`, or fresh temporaries -/
  writes : ∀ d ∈ pureWrites c.code, d = c.dstLo ∨ d = c.dstHi ∨ c.alloc.nextSlot ≤ d
  /-- low destination slot holds the low result limb -/
  loVal : finalFrame.slots c.dstLo = BitVec.ofNat 32 (valNumber c.resultVal % 2 ^ 32)
  /-- high destination slot holds the high result limb -/
  hiVal : finalFrame.slots c.dstHi = BitVec.ofNat 32 (valNumber c.resultVal / 2 ^ 32)

/-- Lifts a pure frame execution with matching result limbs into `WidePairPost`. -/
private theorem binWide_pure_ok {c : WideBinCtx} {slotsAdded : Nat} {finalFrame : Flat.Frame 32}
    (req : WidePureReq c slotsAdded finalFrame) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal :=
  ⟨{ c.startState with frame := finalFrame }, by
    rw [← req.afterEq]
    dsimp
    omega, by
    rw [← req.afterEq]
    exact Nat.le_refl _, Reaches.of_execPure req.exec, fun k hk h1 h2 =>
    execPure_slots req.exec fun hmem => by rcases req.writes k hmem with rfl | rfl | hge <;> omega,
    execPure_dataAddr req.exec, rfl, rfl, by
    rw [← req.afterEq]
    simp, req.loVal, req.hiVal⟩

/-- Input operand evaluations expressed via `lo32` and `hi32` of the 64-bit operands. -/
private theorem wideBin_eval_limbs {c : WideBinCtx} (req : WideBinReq c) :
    c.lhsLo.eval c.startState.frame = lo32 (BitVec.ofNat 64 c.lhsVal) ∧
      c.lhsHi.eval c.startState.frame = hi32 (BitVec.ofNat 64 c.lhsVal) ∧
      c.rhsLo.eval c.startState.frame = lo32 (BitVec.ofNat 64 c.rhsVal) ∧
      c.rhsHi.eval c.startState.frame = hi32 (BitVec.ofNat 64 c.rhsVal) :=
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
  let carry := c.alloc.nextSlot
  let s1 :=
    c.startState.frame.set c.dstLo
      (Flat.BinOp.add.eval (c.lhsLo.eval c.startState.frame) (c.rhsLo.eval c.startState.frame))
  let s2 := s1.set carry (Flat.BinOp.ult.eval (s1.slots c.dstLo) (c.lhsLo.eval s1))
  let s3 := s2.set c.dstHi (Flat.BinOp.add.eval (c.lhsHi.eval s2) (c.rhsHi.eval s2))
  let s4 := s3.set c.dstHi (Flat.BinOp.add.eval (s3.slots c.dstHi) (s3.slots carry))
  have hexec : execPure c.startState.frame c.code = some s4 := by
    rw [← hLow.1]
    simp only [execPure, seqs, Option.bind_some]
    rfl
  have hIn := wideBin_eval_limbs req
  have halo1 : c.lhsLo.eval s1 = lo32 (BitVec.ofNat 64 c.lhsVal) := by
    rw [operand_eval_set_not_mem args.rloNot.alo, hIn.1]
  have hahi2 : c.lhsHi.eval s2 = hi32 (BitVec.ofNat 64 c.lhsVal) := by
    rw [operand_eval_set_ge args.ahiBelow (Nat.le_refl _), operand_eval_set_not_mem args.rloNot.ahi,
      hIn.2.1]
  have hbhi2 : c.rhsHi.eval s2 = hi32 (BitVec.ofNat 64 c.rhsVal) := by
    rw [operand_eval_set_ge args.bhiBelow (Nat.le_refl _), operand_eval_set_not_mem args.rloNot.bhi,
      hIn.2.2.2]
  have hLimbs :=
    req.limbs
      (by
        rcases hop with hOp | hOp <;> rcases req.tyWide with hTy | hTy <;>
          simpa [hOp, hTy, binOpOf, Flat.BinOp.eval] using
            pair64_add_carry (BitVec.ofNat 64 c.lhsVal) (BitVec.ofNat 64 c.rhsVal))
  have hrLoLt := args.hrlo_lt
  have hrHiLt := args.hrhi_lt
  refine
    binWide_pure_ok
      ⟨hLow.2, hexec, fun d hd => by
        rw [← hLow.1] at hd
        simp [pureWrites, seqs] at hd
        rcases hd with rfl | rfl | rfl <;> omega, ?_, ?_⟩
  · simp (disch := omega) only [s4, s3, s2, s1, Frame.set_slots, ite_eq_right, ↓reduceIte,
      args.hrNe, hIn.1, hIn.2.2.1]
    exact hLimbs.1
  · simp (disch := omega) only [s4, s3, Frame.set_slots, ite_eq_right, ↓reduceIte, hahi2, hbhi2]
    simp only [s2, Frame.set_slots, ↓reduceIte, halo1]
    simp only [s1, Frame.set_slots, ↓reduceIte, hIn.1, hIn.2.2.1]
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
  let brw := c.alloc.nextSlot
  let s1 :=
    c.startState.frame.set brw
      (Flat.BinOp.ult.eval (c.lhsLo.eval c.startState.frame) (c.rhsLo.eval c.startState.frame))
  let s2 := s1.set c.dstLo (Flat.BinOp.sub.eval (c.lhsLo.eval s1) (c.rhsLo.eval s1))
  let s3 := s2.set c.dstHi (Flat.BinOp.sub.eval (c.lhsHi.eval s2) (c.rhsHi.eval s2))
  let s4 := s3.set c.dstHi (Flat.BinOp.sub.eval (s3.slots c.dstHi) (s3.slots brw))
  have hexec : execPure c.startState.frame c.code = some s4 := by
    rw [← hLow.1]
    simp only [execPure, seqs, Option.bind_some]
    rfl
  have hIn := wideBin_eval_limbs req
  have halo1 : c.lhsLo.eval s1 = lo32 (BitVec.ofNat 64 c.lhsVal) := by
    rw [operand_eval_set_ge args.aloBelow (Nat.le_refl _), hIn.1]
  have hblo1 : c.rhsLo.eval s1 = lo32 (BitVec.ofNat 64 c.rhsVal) := by
    rw [operand_eval_set_ge args.bloBelow (Nat.le_refl _), hIn.2.2.1]
  have hahi2 : c.lhsHi.eval s2 = hi32 (BitVec.ofNat 64 c.lhsVal) := by
    rw [operand_eval_set_not_mem args.rloNot.ahi, operand_eval_set_ge args.ahiBelow (Nat.le_refl _),
      hIn.2.1]
  have hbhi2 : c.rhsHi.eval s2 = hi32 (BitVec.ofNat 64 c.rhsVal) := by
    rw [operand_eval_set_not_mem args.rloNot.bhi, operand_eval_set_ge args.bhiBelow (Nat.le_refl _),
      hIn.2.2.2]
  have hLimbs :=
    req.limbs
      (by
        rcases hop with hOp | hOp <;> rcases req.tyWide with hTy | hTy <;>
          simpa [hOp, hTy, binOpOf, Flat.BinOp.eval] using
            pair64_sub_borrow (BitVec.ofNat 64 c.lhsVal) (BitVec.ofNat 64 c.rhsVal))
  have hrLoLt := args.hrlo_lt
  have hrHiLt := args.hrhi_lt
  refine
    binWide_pure_ok
      ⟨hLow.2, hexec, fun d hd => by
        rw [← hLow.1] at hd
        simp [pureWrites, seqs] at hd
        rcases hd with rfl | rfl | rfl <;> omega, ?_, ?_⟩
  · simp (disch := omega) only [s4, s3, s2, Frame.set_slots, ite_eq_right, ↓reduceIte, args.hrNe,
      halo1, hblo1]
    exact hLimbs.1
  · simp (disch := omega) only [s4, s3, Frame.set_slots, ite_eq_right, ↓reduceIte, hahi2, hbhi2]
    simp (disch := omega) only [s2, s1, Frame.set_slots, ite_eq_right, ↓reduceIte, hIn.1, hIn.2.2.1]
    exact hLimbs.2

/-- Frame produced by the 6-instruction low-64-bit multiplication sequence in `binWideCode`. -/
private def binWideMulFrame (c : WideBinCtx) (a b : BitVec 64) : Flat.Frame 32 :=
  let hi1 := Flat.BinOp.mulhu.eval (lo32 a) (lo32 b) + lo32 a * hi32 b
  let n := c.alloc.nextSlot
  (((((c.startState.frame.set c.dstLo (lo32 a * lo32 b)).set n
                    (Flat.BinOp.mulhu.eval (lo32 a) (lo32 b))).set
                (n + 1) (lo32 a * hi32 b)).set
            (n + 2) (hi32 a * lo32 b)).set
        c.dstHi hi1).set
    c.dstHi (hi1 + hi32 a * lo32 b)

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
  let a := BitVec.ofNat 64 c.lhsVal
  let b := BitVec.ofNat 64 c.rhsVal
  let s6 := binWideMulFrame c a b
  have hIn := wideBin_eval_limbs req
  have hrLoLt := args.hrlo_lt
  have hrHiLt := args.hrhi_lt
  have hrNe := args.hrNe
  have hexec : execPure c.startState.frame c.code = some s6 := by
    rw [← hLow.1]
    unfold s6 binWideMulFrame
    refine
      execPure_seq (execPure_bin ?_)
        (execPure_seq (execPure_bin ?_)
          (execPure_seq (execPure_bin ?_)
            (execPure_seq (execPure_bin ?_) (execPure_seq (execPure_bin ?_) (execPure_bin ?_)))))
    all_goals
      simp (disch := omega) only [eval_slot, set_slots_self, set_slots_ne,
        operand_eval_set_not_mem args.rloNot.alo, operand_eval_set_not_mem args.rloNot.ahi,
        operand_eval_set_not_mem args.rloNot.blo, operand_eval_set_not_mem args.rloNot.bhi,
        operand_eval_set_ge args.aloBelow, operand_eval_set_ge args.ahiBelow,
        operand_eval_set_ge args.bloBelow, operand_eval_set_ge args.bhiBelow, hIn.1, hIn.2.1,
        hIn.2.2.1, hIn.2.2.2]
    all_goals rfl
  have hLimbs :=
    req.limbs (lo := lo32 a * lo32 b) (hi :=
      Flat.BinOp.mulhu.eval (lo32 a) (lo32 b) + lo32 a * hi32 b + hi32 a * lo32 b)
      (by
        rcases hop with hOp | hOp <;> rcases req.tyWide with hTy | hTy <;>
          · rw [hOp, hTy]
            exact pair64_mul a b)
  refine
    binWide_pure_ok
      ⟨hLow.2, hexec, fun d hd => by
        rw [← hLow.1] at hd
        simp [pureWrites, seqs] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega, ?_, ?_⟩
  · simp (disch := omega) only [s6, binWideMulFrame, set_slots_self, set_slots_ne]
    exact hLimbs.1
  · simp only [s6, binWideMulFrame, set_slots_self]
    exact hLimbs.2

/-- First-stage 32-bit partial-product sequence for `binWide_mulHi_reaches`. -/
private def mulHiCode1 (c : WideBinCtx) : Flat.Stmt :=
  seqs
    [.bin c.alloc.nextSlot .mulhu c.lhsLo c.rhsLo, .bin (c.alloc.nextSlot + 1) .mul c.lhsLo c.rhsHi,
      .bin (c.alloc.nextSlot + 2) .mulhu c.lhsLo c.rhsHi,
      .bin (c.alloc.nextSlot + 3) .mul c.lhsHi c.rhsLo,
      .bin (c.alloc.nextSlot + 4) .mulhu c.lhsHi c.rhsLo,
      .bin (c.alloc.nextSlot + 5) .mul c.lhsHi c.rhsHi,
      .bin (c.alloc.nextSlot + 6) .mulhu c.lhsHi c.rhsHi]

/-- Second-stage middle-column carry and high-limb accumulation sequence for
`binWide_mulHi_reaches`. -/
private def mulHiCode2 (c : WideBinCtx) : Flat.Stmt :=
  seqs
    [.bin (c.alloc.nextSlot + 7) .add (.slot c.alloc.nextSlot) (.slot (c.alloc.nextSlot + 1)),
      .bin (c.alloc.nextSlot + 8) .ult (.slot (c.alloc.nextSlot + 7)) (.slot c.alloc.nextSlot),
      .bin (c.alloc.nextSlot + 9) .add (.slot (c.alloc.nextSlot + 7))
        (.slot (c.alloc.nextSlot + 3)),
      .bin (c.alloc.nextSlot + 10) .ult (.slot (c.alloc.nextSlot + 9))
        (.slot (c.alloc.nextSlot + 7)),
      .bin (c.alloc.nextSlot + 11) .add (.slot (c.alloc.nextSlot + 8))
        (.slot (c.alloc.nextSlot + 10)),
      .bin (c.alloc.nextSlot + 12) .add (.slot (c.alloc.nextSlot + 2))
        (.slot (c.alloc.nextSlot + 4)),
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

/-- Postcondition after Stage 1 of `binWide_mulHi_reaches`, holding all seven 32-bit partial
products directly as `BitVec 32` terms. This is proof-only evidence. -/
private structure MulHiStage1Out (c : WideBinCtx) (f7 : Flat.Frame 32) : Prop where
  /-- stage 1 pure execution yields `f7` -/
  exec : execPure c.startState.frame (mulHiCode1 c) = some f7
  /-- `p00h` slot value -/
  p00h :
    f7.slots c.alloc.nextSlot =
      Flat.BinOp.mulhu.eval (lo32 (BitVec.ofNat 64 c.lhsVal)) (lo32 (BitVec.ofNat 64 c.rhsVal))
  /-- `p01l` slot value -/
  p01l :
    f7.slots (c.alloc.nextSlot + 1) =
      lo32 (BitVec.ofNat 64 c.lhsVal) * hi32 (BitVec.ofNat 64 c.rhsVal)
  /-- `p01h` slot value -/
  p01h :
    f7.slots (c.alloc.nextSlot + 2) =
      Flat.BinOp.mulhu.eval (lo32 (BitVec.ofNat 64 c.lhsVal)) (hi32 (BitVec.ofNat 64 c.rhsVal))
  /-- `p10l` slot value -/
  p10l :
    f7.slots (c.alloc.nextSlot + 3) =
      hi32 (BitVec.ofNat 64 c.lhsVal) * lo32 (BitVec.ofNat 64 c.rhsVal)
  /-- `p10h` slot value -/
  p10h :
    f7.slots (c.alloc.nextSlot + 4) =
      Flat.BinOp.mulhu.eval (hi32 (BitVec.ofNat 64 c.lhsVal)) (lo32 (BitVec.ofNat 64 c.rhsVal))
  /-- `p11l` slot value -/
  p11l :
    f7.slots (c.alloc.nextSlot + 5) =
      hi32 (BitVec.ofNat 64 c.lhsVal) * hi32 (BitVec.ofNat 64 c.rhsVal)
  /-- `p11h` slot value -/
  p11h :
    f7.slots (c.alloc.nextSlot + 6) =
      Flat.BinOp.mulhu.eval (hi32 (BitVec.ofNat 64 c.lhsVal)) (hi32 (BitVec.ofNat 64 c.rhsVal))

/-- Computes all seven 32-bit partial products in Stage 1 of `binWide_mulHi_reaches`. -/
private theorem mulHi_stage1 {c : WideBinCtx} (req : WideBinReq c) : ∃ f7, MulHiStage1Out c f7 := by
  have args := req.args
  have hIn := wideBin_eval_limbs req
  let n := c.alloc.nextSlot
  let a := BitVec.ofNat 64 c.lhsVal
  let b := BitVec.ofNat 64 c.rhsVal
  let p00h := Flat.BinOp.mulhu.eval (lo32 a) (lo32 b)
  let p01l := lo32 a * hi32 b
  let p01h := Flat.BinOp.mulhu.eval (lo32 a) (hi32 b)
  let p10l := hi32 a * lo32 b
  let p10h := Flat.BinOp.mulhu.eval (hi32 a) (lo32 b)
  let p11l := hi32 a * hi32 b
  let p11h := Flat.BinOp.mulhu.eval (hi32 a) (hi32 b)
  let f1 := c.startState.frame.set n p00h
  let f2 := f1.set (n + 1) p01l
  let f3 := f2.set (n + 2) p01h
  let f4 := f3.set (n + 3) p10l
  let f5 := f4.set (n + 4) p10h
  let f6 := f5.set (n + 5) p11l
  let f7 := f6.set (n + 6) p11h
  have hEv :
    ∀ (op : Flat.Operand) (w : BitVec 32),
      (∀ m ∈ operandSlots op, m < n) →
        op.eval c.startState.frame = w →
        op.eval f1 = w ∧
          op.eval f2 = w ∧ op.eval f3 = w ∧ op.eval f4 = w ∧ op.eval f5 = w ∧ op.eval f6 = w :=
    fun op w hBel h0 => by
    have h1 : op.eval f1 = w := (operand_eval_set_ge hBel (by omega)).trans h0
    have h2 : op.eval f2 = w := (operand_eval_set_ge hBel (by omega)).trans h1
    have h3 : op.eval f3 = w := (operand_eval_set_ge hBel (by omega)).trans h2
    have h4 : op.eval f4 = w := (operand_eval_set_ge hBel (by omega)).trans h3
    have h5 : op.eval f5 = w := (operand_eval_set_ge hBel (by omega)).trans h4
    have h6 : op.eval f6 = w := (operand_eval_set_ge hBel (by omega)).trans h5
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  have hAlo := hEv c.lhsLo _ args.aloBelow hIn.1
  have hAhi := hEv c.lhsHi _ args.ahiBelow hIn.2.1
  have hBlo := hEv c.rhsLo _ args.bloBelow hIn.2.2.1
  have hBhi := hEv c.rhsHi _ args.bhiBelow hIn.2.2.2
  have hex1 : execPure c.startState.frame (mulHiCode1 c) = some f7 :=
    execPure_seq (execPure_bin (v := p00h) (congr (congrArg Flat.BinOp.mulhu.eval hIn.1) hIn.2.2.1))
      (execPure_seq (execPure_bin (v := p01l) (congr (congrArg Flat.BinOp.mul.eval hAlo.1) hBhi.1))
        (execPure_seq
          (execPure_bin (v := p01h) (congr (congrArg Flat.BinOp.mulhu.eval hAlo.2.1) hBhi.2.1))
          (execPure_seq
            (execPure_bin (v := p10l) (congr (congrArg Flat.BinOp.mul.eval hAhi.2.2.1) hBlo.2.2.1))
            (execPure_seq
              (execPure_bin (v := p10h)
                (congr (congrArg Flat.BinOp.mulhu.eval hAhi.2.2.2.1) hBlo.2.2.2.1))
              (execPure_seq
                (execPure_bin (v := p11l)
                  (congr (congrArg Flat.BinOp.mul.eval hAhi.2.2.2.2.1) hBhi.2.2.2.2.1))
                (execPure_bin (v := p11h)
                  (congr (congrArg Flat.BinOp.mulhu.eval hAhi.2.2.2.2.2) hBhi.2.2.2.2.2)))))))
  refine ⟨f7, hex1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp (disch := omega) only [f7, f6, f5, f4, f3, f2, f1, n, set_slots_self, set_slots_ne]
    rfl

/-- Postcondition after Stage 2 of `binWide_mulHi_reaches`, holding the upper two limbs of
`mul128Limbs` in `dstLo` and `dstHi`. This is proof-only evidence. -/
private structure MulHiStage2Out (c : WideBinCtx) (f7 f21 : Flat.Frame 32) : Prop where
  /-- stage 2 pure execution yields `f21` -/
  exec : execPure f7 (mulHiCode2 c) = some f21
  /-- `dstLo` holds bits 64..95 of the product -/
  loVal :
    f21.slots c.dstLo = (mul128Limbs (BitVec.ofNat 64 c.lhsVal) (BitVec.ofNat 64 c.rhsVal)).limb2
  /-- `dstHi` holds bits 96..127 of the product -/
  hiVal :
    f21.slots c.dstHi = (mul128Limbs (BitVec.ofNat 64 c.lhsVal) (BitVec.ofNat 64 c.rhsVal)).limb3

/-- Frame produced by Stage 2 of `binWide_mulHi_reaches` from Stage 1 frame `f7`. -/
private def mulHiStage2Frame (c : WideBinCtx) (f7 : Flat.Frame 32) (a b : BitVec 64) :
    Flat.Frame 32 :=
  let p00h := Flat.BinOp.mulhu.eval (lo32 a) (lo32 b)
  let p01l := lo32 a * hi32 b
  let p01h := Flat.BinOp.mulhu.eval (lo32 a) (hi32 b)
  let p10l := hi32 a * lo32 b
  let p10h := Flat.BinOp.mulhu.eval (hi32 a) (lo32 b)
  let p11l := hi32 a * hi32 b
  let p11h := Flat.BinOp.mulhu.eval (hi32 a) (hi32 b)
  let s1 := p00h + p01l
  let c1 := carry32 p00h p01l
  let s2 := s1 + p10l
  let c2 := carry32 s1 p10l
  let cmid := c1 + c2
  let t1 := p01h + p10h
  let d1 := carry32 p01h p10h
  let t2 := t1 + p11l
  let d2 := carry32 t1 p11l
  let rlo := t2 + cmid
  let d3 := carry32 t2 cmid
  let chi1 := d1 + d2
  let chi := chi1 + d3
  let n := c.alloc.nextSlot
  (((((((((((((f7.set (n + 7) s1).set (n + 8) c1).set (n + 9) s2).set (n + 10) c2).set (n + 11)
                                        cmid).set
                                    (n + 12) t1).set
                                (n + 13) d1).set
                            (n + 14) t2).set
                        (n + 15) d2).set
                    c.dstLo rlo).set
                (n + 16) d3).set
            (n + 17) chi1).set
        (n + 17) chi).set
    c.dstHi (p11h + chi)

/-- Computes the carry-propagated high 64-bit limbs `limb2` and `limb3` of `mul128Limbs` in Stage
2. -/
private theorem mulHi_stage2 {c : WideBinCtx} {f7 : Flat.Frame 32} (req : WideBinReq c)
    (st1 : MulHiStage1Out c f7) : ∃ f21, MulHiStage2Out c f7 f21 := by
  let a := BitVec.ofNat 64 c.lhsVal
  let b := BitVec.ofNat 64 c.rhsVal
  let f21 := mulHiStage2Frame c f7 a b
  have hrLoLt := req.args.hrlo_lt
  have hrHiLt := req.args.hrhi_lt
  have hex2 : execPure f7 (mulHiCode2 c) = some f21 := by
    unfold mulHiCode2 f21 mulHiStage2Frame
    refine
      execPure_seq (execPure_bin ?_)
        (execPure_seq (execPure_bin ?_)
          (execPure_seq (execPure_bin ?_)
            (execPure_seq (execPure_bin ?_)
              (execPure_seq (execPure_bin ?_)
                (execPure_seq (execPure_bin ?_)
                  (execPure_seq (execPure_bin ?_)
                    (execPure_seq (execPure_bin ?_)
                      (execPure_seq (execPure_bin ?_)
                        (execPure_seq (execPure_bin ?_)
                          (execPure_seq (execPure_bin ?_)
                            (execPure_seq (execPure_bin ?_)
                              (execPure_seq (execPure_bin ?_) (execPure_bin ?_)))))))))))))
    all_goals
      simp (disch := omega) only [eval_slot, set_slots_self, set_slots_ne, st1.p00h, st1.p01l,
        st1.p01h, st1.p10l, st1.p10h, st1.p11l, st1.p11h]
    all_goals rfl
  have hrNe := req.args.hrNe
  refine ⟨f21, hex2, ?_, ?_⟩
  · simp (disch := omega) only [f21, mulHiStage2Frame, set_slots_self, set_slots_ne]
    rfl
  · simp only [f21, mulHiStage2Frame, set_slots_self]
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
  obtain ⟨f7, st1⟩ := mulHi_stage1 req
  obtain ⟨f21, st2⟩ := mulHi_stage2 req st1
  have hLimbs :=
    req.limbs
      (by
        simpa [hop, hU64, binOpOf] using
          pair64_mulHi (BitVec.ofNat 64 c.lhsVal) (BitVec.ofNat 64 c.rhsVal))
  have hreach : Reaches c.flatCtx c.code c.startState { c.startState with frame := f21 } := by
    rw [← hcode]
    exact
      Reaches.seqs_append (Reaches.of_execPure (ctx := c.flatCtx) (st := c.startState) st1.exec)
        (Reaches.of_execPure (ctx := c.flatCtx) (st := { c.startState with frame := f7 }) st2.exec)
  have hpres :
    ∀ k < c.alloc.nextSlot,
      k ≠ c.dstLo → k ≠ c.dstHi → f21.slots k = c.startState.frame.slots k := by
    intro k hk h1 h2
    have hk1 : k ∉ pureWrites (mulHiCode1 c) := by
      simp [mulHiCode1, pureWrites, seqs]
      omega
    have hk2 : k ∉ pureWrites (mulHiCode2 c) := by
      simp [mulHiCode2, pureWrites, seqs, h1, h2]
      omega
    exact (execPure_slots st2.exec hk2).trans (execPure_slots st1.exec hk1)
  exact
    ⟨{ c.startState with frame := f21 }, by
      rw [← hafter]
      dsimp only
      omega, by
      rw [← hafter]
      exact Nat.le_refl _, hreach, hpres,
      (execPure_dataAddr st2.exec).trans (execPure_dataAddr st1.exec), rfl, rfl, by
      rw [show c.after.work = c.alloc.work by rw [← hafter], Nat.sub_self, Nat.add_zero],
      st2.loVal.trans hLimbs.1, st2.hiVal.trans hLimbs.2⟩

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
  let s1 :=
    c.startState.frame.set c.dstLo
      (flatOp.eval (c.lhsLo.eval c.startState.frame) (c.rhsLo.eval c.startState.frame))
  let s2 := s1.set c.dstHi (flatOp.eval (c.lhsHi.eval s1) (c.rhsHi.eval s1))
  have hexec : execPure c.startState.frame c.code = some s2 := by
    rw [← hLow.1]
    simp only [execPure, seqs, Option.bind_some]
    rfl
  have hIn := wideBin_eval_limbs req
  have hahi1 : c.lhsHi.eval s1 = hi32 (BitVec.ofNat 64 c.lhsVal) := by
    rw [operand_eval_set_not_mem args.rloNot.ahi, hIn.2.1]
  have hbhi1 : c.rhsHi.eval s1 = hi32 (BitVec.ofNat 64 c.rhsVal) := by
    rw [operand_eval_set_not_mem args.rloNot.bhi, hIn.2.2.2]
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
    binWide_pure_ok (slotsAdded := 0)
      ⟨by simpa using hLow.2, hexec, fun d hd => by
        rw [← hLow.1] at hd
        simp [pureWrites, seqs] at hd
        rcases hd with rfl | rfl <;> omega, ?_, ?_⟩
  · simp only [s2, s1, Frame.set_slots, ↓reduceIte, args.hrNe, hIn.1, hIn.2.2.1]
    exact hLimbs.1
  · simp only [s2, Frame.set_slots, ↓reduceIte, hahi1, hbhi1]
    exact hLimbs.2

end Millipede.Lower.Sim
