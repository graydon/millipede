module

public import Millipede.Compile.LowerSimCopy
public import Millipede.Compile.LowerSimHoare
public import Millipede.Compile.LowerSimLimb64

/-!
# Simulation of wide 64-bit operations on 32-bit targets

When `width.bits = 32`, 64-bit unsigned and signed scalars are lowered into pairs of 32-bit words
by `neg64Code`, `udiv64Code`, `binWideCode`, and `binWideCmpCode`. This module proves that the
helper sequences for negation, comparison, and restoring unsigned division compute the exact
64-bit Core results using `LowerSimHoare` Hoare triples and the `BitVec 32 × BitVec 32 ≃ BitVec 64`
limb homomorphism in `LowerSimLimb64`.

`WidePairOut`, `WidePairPost`, `WidePairPost.of_flatSpec`, and `WidePairPost.of_isPure` bridge
`FlatSpec` proofs into the shared 2-slot wide operation postcondition. `neg64Code_spec` proves
64-bit two's-complement negation on two 32-bit limbs as a `FlatSpec`. `binWideCmpCode_reaches`
proves 64-bit equality and signed or unsigned ordering comparisons. `udiv64Code_reaches` proves
64-iteration restoring unsigned 64-bit division and remainder via `FlatSpec.loopCount`.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## Shared wide-operation bundles and Hoare bridges -/

/-- Execution outcome of a 2-slot wide 64-bit operation on a 32-bit target. This is proof-only
evidence. -/
public structure WidePairOut (ctx : Flat.Ctx 32) (alloc after : Alloc) (code : Flat.Stmt)
    (rlo rhi : Nat) (st st' : Flat.State 32) (v : Val) : Prop where
  /-- slot counter does not decrease -/
  nextLe : alloc.nextSlot ≤ after.nextSlot
  /-- work bound does not decrease -/
  workLe : alloc.work ≤ after.work
  /-- lowered statement reaches `st'` -/
  reach : Reaches ctx code st st'
  /-- unmodified slots, `dataAddr`, memory, world, and cost delta are preserved -/
  frame : FramePreserved (Footprint.pair alloc.nextSlot rlo rhi) (after.work - alloc.work) st st'
  /-- low destination slot holds the low 32-bit limb of `v` -/
  loVal : st'.frame.slots rlo = BitVec.ofNat 32 (valNumber v % 2 ^ 32)
  /-- high destination slot holds the high 32-bit limb of `v` -/
  hiVal : st'.frame.slots rhi = BitVec.ofNat 32 (valNumber v / 2 ^ 32)

/-- Common postcondition for 2-slot wide 64-bit operations on 32-bit targets. -/
@[expose]
public def WidePairPost (ctx : Flat.Ctx 32) (alloc after : Alloc) (code : Flat.Stmt) (rlo rhi : Nat)
    (st : Flat.State 32) (v : Val) : Prop :=
  ∃ st', WidePairOut ctx alloc after code rlo rhi st st' v

/-- Shared context bundle for 2-slot wide 64-bit binary operation proofs. This is data. -/
public structure WideBinCtx where
  /-- Flat execution context -/
  flatCtx : Flat.Ctx 32
  /-- allocator before lowering -/
  alloc : Alloc
  /-- allocator after lowering -/
  after : Alloc
  /-- lowered Flat statement -/
  code : Flat.Stmt
  /-- Core binary operator -/
  op : Core.BinOp
  /-- wide scalar type -/
  scalarTy : Scalar
  /-- low destination slot -/
  dstLo : Nat
  /-- high destination slot -/
  dstHi : Nat
  /-- low left-hand operand -/
  lhsLo : Flat.Operand
  /-- high left-hand operand -/
  lhsHi : Flat.Operand
  /-- low right-hand operand -/
  rhsLo : Flat.Operand
  /-- high right-hand operand -/
  rhsHi : Flat.Operand
  /-- initial Flat state -/
  startState : Flat.State 32
  /-- unsigned 64-bit left-hand value -/
  lhsVal : Nat
  /-- unsigned 64-bit right-hand value -/
  rhsVal : Nat
  /-- expected Core result value -/
  resultVal : Val

/-- Lifts a `FlatSpec` on `Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi` into `WidePairPost`. -/
public theorem WidePairPost.of_flatSpec {c : WideBinCtx}
    (hNext : c.alloc.nextSlot ≤ c.after.nextSlot) (hWork : c.alloc.work ≤ c.after.work)
    (hSpec :
      FlatSpec c.flatCtx (Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi)
        (c.after.work - c.alloc.work) (fun s => s = c.startState) c.code
        (fun s =>
          s.frame.slots c.dstLo = BitVec.ofNat 32 (valNumber c.resultVal % 2 ^ 32) ∧
            s.frame.slots c.dstHi = BitVec.ofNat 32 (valNumber c.resultVal / 2 ^ 32))) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  obtain ⟨st', r⟩ := hSpec c.startState rfl
  exact ⟨st', hNext, hWork, r.reach, r.frame, r.post.1, r.post.2⟩

/-- Lifts a straight-line register-only `WideBinCtx` statement directly into `WidePairPost`. -/
public theorem WidePairPost.of_isPure {c : WideBinCtx}
    (hAlloc : c.alloc.nextSlot ≤ c.after.nextSlot ∧ c.after.work = c.alloc.work)
    (hPure :
      isPure c.code = true ∧
        ∀ d ∈ pureWrites c.code, (Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi).slots d)
    (hLimbs :
      let fr := runPure c.startState.frame c.code
      fr.slots c.dstLo = BitVec.ofNat 32 (valNumber c.resultVal % 2 ^ 32) ∧
        fr.slots c.dstHi = BitVec.ofNat 32 (valNumber c.resultVal / 2 ^ 32)) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal :=
  WidePairPost.of_flatSpec hAlloc.1 (by omega)
    ((FlatSpec.of_isPure hPure.1 hPure.2 fun st hEq => by
          subst hEq
          exact hLimbs).castCost
      (by omega))

/-- Slot `slot` is absent from all four 32-bit operand halves of a binary operation. This is
proof-only evidence. -/
public structure NotInWideOps (slot : Nat) (alo ahi blo bhi : Flat.Operand) : Prop where
  /-- `slot` is not in the low left-hand operand -/
  alo : slot ∉ operandSlots alo
  /-- `slot` is not in the high left-hand operand -/
  ahi : slot ∉ operandSlots ahi
  /-- `slot` is not in the low right-hand operand -/
  blo : slot ∉ operandSlots blo
  /-- `slot` is not in the high right-hand operand -/
  bhi : slot ∉ operandSlots bhi

/-- Bundled operand, slot-disjointness, and input-value hypotheses for 2-slot wide 64-bit binops.
This is proof-only evidence. -/
public structure WideBinArgs (alloc : Alloc) (rlo rhi : Nat) (alo ahi blo bhi : Flat.Operand)
    (fr : Flat.Frame 32) (a b : Nat) : Prop where
  /-- low destination slot is allocated -/
  hrlo_lt : rlo < alloc.nextSlot
  /-- high destination slot is allocated -/
  hrhi_lt : rhi < alloc.nextSlot
  /-- destination slots are distinct -/
  hrNe : rlo ≠ rhi
  /-- low left-hand operand slots are allocated -/
  aloBelow : ∀ m ∈ operandSlots alo, m < alloc.nextSlot
  /-- high left-hand operand slots are allocated -/
  ahiBelow : ∀ m ∈ operandSlots ahi, m < alloc.nextSlot
  /-- low right-hand operand slots are allocated -/
  bloBelow : ∀ m ∈ operandSlots blo, m < alloc.nextSlot
  /-- high right-hand operand slots are allocated -/
  bhiBelow : ∀ m ∈ operandSlots bhi, m < alloc.nextSlot
  /-- low destination slot is disjoint from all input operands -/
  rloNot : NotInWideOps rlo alo ahi blo bhi
  /-- high destination slot is disjoint from all input operands -/
  rhiNot : NotInWideOps rhi alo ahi blo bhi
  /-- left-hand value fits in 64 bits -/
  ha : a < 2 ^ 64
  /-- right-hand value fits in 64 bits -/
  hb : b < 2 ^ 64
  /-- low left-hand operand evaluates to `a % 2 ^ 32` -/
  halo : alo.eval fr = BitVec.ofNat 32 (a % 2 ^ 32)
  /-- high left-hand operand evaluates to `a / 2 ^ 32` -/
  hahi : ahi.eval fr = BitVec.ofNat 32 (a / 2 ^ 32)
  /-- low right-hand operand evaluates to `b % 2 ^ 32` -/
  hblo : blo.eval fr = BitVec.ofNat 32 (b % 2 ^ 32)
  /-- high right-hand operand evaluates to `b / 2 ^ 32` -/
  hbhi : bhi.eval fr = BitVec.ofNat 32 (b / 2 ^ 32)

/-! ## Wide 64-bit negation -/

/-- Parameters for `neg64Code_spec`. This is data. -/
public structure Neg64Spec where
  /-- Flat execution context -/
  flatCtx : Flat.Ctx 32
  /-- allocator before lowering -/
  alloc : Alloc
  /-- allocator after lowering -/
  after : Alloc
  /-- lowered Flat statement -/
  code : Flat.Stmt
  /-- low input operand -/
  srcLo : Flat.Operand
  /-- high input operand -/
  srcHi : Flat.Operand
  /-- low destination slot -/
  dstLo : Nat
  /-- high destination slot -/
  dstHi : Nat
  /-- unsigned 64-bit input value -/
  inputVal : Nat

/-- Input hypotheses for `neg64Code_spec`. This is proof-only evidence. -/
public structure Neg64Req (spec : Neg64Spec) : Prop where
  /-- `neg64Code` lowered to `spec.code` and `spec.after` -/
  lowered :
    neg64Code spec.srcLo spec.srcHi spec.dstLo spec.dstHi spec.alloc = .ok (spec.code, spec.after)
  /-- destination slots are distinct -/
  dstNe : spec.dstLo ≠ spec.dstHi
  /-- low destination slot is allocated -/
  dstLoLt : spec.dstLo < spec.alloc.nextSlot
  /-- high destination slot is allocated -/
  dstHiLt : spec.dstHi < spec.alloc.nextSlot
  /-- low input operand slots are allocated -/
  srcLoBelow : ∀ n ∈ operandSlots spec.srcLo, n < spec.alloc.nextSlot
  /-- high input operand slots are allocated -/
  srcHiBelow : ∀ n ∈ operandSlots spec.srcHi, n < spec.alloc.nextSlot
  /-- high input operand does not read `dstLo` -/
  srcHiNotDstLo : spec.dstLo ∉ operandSlots spec.srcHi
  /-- input value fits in 64 bits -/
  inputLt : spec.inputVal < 2 ^ 64

/-- Two's-complement 64-bit negation `(2 ^ 64 - x) % 2 ^ 64`. -/
@[expose]
public def neg64Val (x : Nat) : Nat :=
  (2 ^ 64 - x) % 2 ^ 64

/-- Hoare triple paired with monotonic allocator slot growth and exact work accounting. This is
proof-only evidence. -/
public structure AllocFlatSpec {w : Nat} (ctx : Flat.Ctx w) (fp : Footprint) (cost : Nat)
    (alloc after : Alloc) (P : Flat.State w → Prop) (code : Flat.Stmt) (Q : Flat.State w → Prop) :
    Prop where
  /-- slot counter does not decrease -/
  nextLe : alloc.nextSlot ≤ after.nextSlot
  /-- work bound increases by `cost` -/
  workEq : after.work = alloc.work + cost
  /-- lowered statement satisfies the Hoare triple -/
  spec : FlatSpec ctx fp cost P code Q

/-- `neg64Code` satisfies a zero-cost `AllocFlatSpec` computing the 64-bit two's complement
`neg64Val spec.inputVal` into `(dstLo, dstHi)`. -/
public theorem neg64Code_spec {spec : Neg64Spec} (req : Neg64Req spec) :
    AllocFlatSpec spec.flatCtx (Footprint.pair spec.alloc.nextSlot spec.dstLo spec.dstHi) 0
      spec.alloc spec.after
      (fun st =>
        spec.srcLo.eval st.frame = BitVec.ofNat 32 (spec.inputVal % 2 ^ 32) ∧
          spec.srcHi.eval st.frame = BitVec.ofNat 32 (spec.inputVal / 2 ^ 32))
      spec.code
      (fun st =>
        st.frame.slots spec.dstLo = BitVec.ofNat 32 (neg64Val spec.inputVal % 2 ^ 32) ∧
          st.frame.slots spec.dstHi = BitVec.ofNat 32 (neg64Val spec.inputVal / 2 ^ 32)) := by
  have hPureEq := freshSlot_bind_ok (by simpa only [neg64Code] using req.lowered)
  obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 hPureEq
  have hLimbs :=
    limbs_of_pair64 (pair64_neg (BitVec.ofNat 64 spec.inputVal)) (neg_ofNat64 req.inputLt).symm
      (Nat.mod_lt _ (by decide))
  have hDstLoLt := req.dstLoLt
  have hDstHiLt := req.dstHiLt
  have hDstNe := req.dstNe
  refine
    ⟨by
      rw [← hAfter]
      simp, by
      rw [← hAfter]
      rfl,
      FlatSpec.of_isPure
        (by
          rw [← hCode]
          rfl)
        (fun d hd => by
          rw [← hCode] at hd
          simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
          simp only [Footprint.pair]
          omega)
        fun st hPre => ?_⟩
  have hloX : spec.srcLo.eval st.frame = lo32 (BitVec.ofNat 64 spec.inputVal) :=
    hPre.1.trans (lo32_ofNat _).symm
  have hhiX : spec.srcHi.eval st.frame = hi32 (BitVec.ofNat 64 spec.inputVal) :=
    hPre.2.trans (hi32_ofNat req.inputLt).symm
  rw [← hCode]
  dsimp only [runPure, seqs]
  exact
    ⟨by
      simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_imm,
        operand_eval_set_ge req.srcLoBelow, hloX]
      exact hLimbs.1, by
      simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
        Operand.eval_imm, operand_eval_set_not_mem req.srcHiNotDstLo,
        operand_eval_set_ge req.srcHiBelow, hloX, hhiX]
      exact hLimbs.2⟩

/-! ## Wide 64-bit comparisons -/

/-- Post-state predicate for `binWideCmpCode_reaches`. This is proof-only evidence. -/
public structure BinWideCmpPost (ctx : Flat.Ctx 32) (alloc after : Alloc) (code : Flat.Stmt)
    (t : Nat) (st : Flat.State 32) (v : Val) (st' : Flat.State 32) : Prop where
  /-- slot counter does not decrease -/
  nextLe : alloc.nextSlot ≤ after.nextSlot
  /-- work bound is unchanged -/
  workEq : after.work = alloc.work
  /-- comparison statement reaches `st'` -/
  reach : Reaches ctx code st st'
  /-- unmodified slots, `dataAddr`, memory, world, and cost are preserved -/
  frame : FramePreserved (Footprint.slot alloc.nextSlot t) 0 st st'
  /-- Core result is a boolean scalar -/
  valEq : v = .scalar .bool (valNumber v)
  /-- boolean result fits in `< 2` -/
  valLt : valNumber v < 2
  /-- destination slot holds the boolean result -/
  slotEq : st'.frame.slots t = BitVec.ofNat 32 (valNumber v)

/-- Inputs of a 64-bit comparison lowered on a 32-bit target. This is data. -/
public structure BinWideCmpSite where
  /-- Flat execution context -/
  ctx : Flat.Ctx 32
  /-- allocator state before lowering the comparison -/
  alloc : Alloc
  /-- allocator state after lowering the comparison -/
  after : Alloc
  /-- lowered Flat comparison code -/
  code : Flat.Stmt
  /-- Core comparison operator -/
  op : BinOp
  /-- 64-bit operand scalar type -/
  ty : Scalar
  /-- destination slot for the boolean result -/
  dst : Nat
  /-- left low-word operand -/
  alo : Flat.Operand
  /-- left high-word operand -/
  ahi : Flat.Operand
  /-- right low-word operand -/
  blo : Flat.Operand
  /-- right high-word operand -/
  bhi : Flat.Operand
  /-- starting Flat state -/
  st : Flat.State 32
  /-- left 64-bit numeric value -/
  lhs : Nat
  /-- right 64-bit numeric value -/
  rhs : Nat
  /-- Core comparison result value -/
  val : Val

/-- Proof obligations for `binWideCmpCode_reaches`. This is proof-only evidence. -/
public structure BinWideCmpReq (s : BinWideCmpSite) : Prop where
  /-- `binWideCmpCode` lowered to `(s.code, s.after)` -/
  lowered : binWideCmpCode s.op s.ty s.dst s.alo s.ahi s.blo s.bhi s.alloc = .ok (s.code, s.after)
  /-- left low operand slots lie below `s.alloc.nextSlot` -/
  aloBelow : ∀ n ∈ operandSlots s.alo, n < s.alloc.nextSlot
  /-- left high operand slots lie below `s.alloc.nextSlot` -/
  ahiBelow : ∀ n ∈ operandSlots s.ahi, n < s.alloc.nextSlot
  /-- right low operand slots lie below `s.alloc.nextSlot` -/
  bloBelow : ∀ n ∈ operandSlots s.blo, n < s.alloc.nextSlot
  /-- right high operand slots lie below `s.alloc.nextSlot` -/
  bhiBelow : ∀ n ∈ operandSlots s.bhi, n < s.alloc.nextSlot
  /-- left low operand holds `s.lhs % 2 ^ 32` -/
  halo : s.alo.eval s.st.frame = BitVec.ofNat 32 (s.lhs % 2 ^ 32)
  /-- left high operand holds `s.lhs / 2 ^ 32` -/
  hahi : s.ahi.eval s.st.frame = BitVec.ofNat 32 (s.lhs / 2 ^ 32)
  /-- right low operand holds `s.rhs % 2 ^ 32` -/
  hblo : s.blo.eval s.st.frame = BitVec.ofNat 32 (s.rhs % 2 ^ 32)
  /-- right high operand holds `s.rhs / 2 ^ 32` -/
  hbhi : s.bhi.eval s.st.frame = BitVec.ofNat 32 (s.rhs / 2 ^ 32)
  /-- left value fits in 64 bits -/
  lhsLt : s.lhs < 2 ^ 64
  /-- right value fits in 64 bits -/
  rhsLt : s.rhs < 2 ^ 64
  /-- Core operator yields `s.val` -/
  applied : s.op.apply ⟨32, Or.inl rfl⟩ s.ty s.lhs s.rhs = some s.val
  /-- scalar type is 64-bit -/
  tyWide : s.ty = .u64 ∨ s.ty = .i64

/-- Every 64-bit comparison returns a `.bool` scalar with numeric payload `< 2`. -/
private theorem cmp_result_bool {s : BinWideCmpSite} (req : BinWideCmpReq s)
    (hop : s.op = .eq ∨ s.op = .ne ∨ s.op = .lt ∨ s.op = .le) :
    s.val = .scalar .bool (valNumber s.val) ∧ valNumber s.val < 2 := by
  have hApp := req.applied
  rcases hop with hOp | hOp | hOp | hOp <;> rcases req.tyWide with hTy | hTy <;>
    ( simp only [hOp, hTy, BinOp.apply, BinOp.applyNat, BinOp.applySigned, Scalar.signed,
        BinOp.isSigned, Bool.false_and, Bool.and_false, Bool.and_self, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq] at hApp
      rw [← hApp]
      exact
        ⟨rfl, by
          simp only [valNumber]
          split <;> omega⟩)

/-- Bridges a 64-bit comparison result to `lo32` of the corresponding 64-bit Flat operator. -/
private theorem cmp_val_eq_lo32 {s : BinWideCmpSite} (req : BinWideCmpReq s)
    (hLt2 : valNumber s.val < 2) :
    lo32 ((binOpOf .w64 s.op s.ty).1.eval (BitVec.ofNat 64 s.lhs) (BitVec.ofNat 64 s.rhs)) =
      BitVec.ofNat 32 (valNumber s.val) := by
  have hBridge :=
    binApply_w32_wide (bin := ⟨s.op, s.ty, s.lhs, s.rhs, s.val⟩) req.tyWide ⟨req.lhsLt, req.rhsLt⟩
      req.applied
  rw [← hBridge.1, lo32_ofNat, Nat.mod_eq_of_lt (by omega : valNumber s.val < 2 ^ 32)]

/-- `binWideCmpCode` computes a 64-bit comparison into slot `s.dst`, writing only `s.dst` and
slots at or above `s.alloc.nextSlot`. -/
public theorem binWideCmpCode_reaches (s : BinWideCmpSite) (req : BinWideCmpReq s) :
    ∃ st', BinWideCmpPost s.ctx s.alloc s.after s.code s.dst s.st s.val st' := by
  have hLow := req.lowered
  simp only [binWideCmpCode] at hLow
  have h1 := freshSlot_bind_ok hLow
  have h2 := freshSlot_bind_ok h1
  have rest := freshSlot_bind_ok h2
  have hAlo : s.alo.eval s.st.frame = lo32 (BitVec.ofNat 64 s.lhs) := by rw [req.halo, lo32_ofNat]
  have hBlo : s.blo.eval s.st.frame = lo32 (BitVec.ofNat 64 s.rhs) := by rw [req.hblo, lo32_ofNat]
  have hAhi : s.ahi.eval s.st.frame = hi32 (BitVec.ofNat 64 s.lhs) := by
    rw [req.hahi, hi32_ofNat req.lhsLt]
  have hBhi : s.bhi.eval s.st.frame = hi32 (BitVec.ofNat 64 s.rhs) := by
    rw [req.hbhi, hi32_ofNat req.rhsLt]
  cases hop : s.op
  case eq | ne | lt | le =>
    rw [hop] at rest
    obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 rest
    have hBool := cmp_result_bool req (by simp [hop])
    have hPure : isPure s.code = true := by simp [← hCode, isPure, seqs]
    refine
      ⟨_, by
        rw [← hAfter]
        dsimp only
        omega, by rw [← hAfter], Reaches.of_isPure hPure,
        FramePreserved.of_isPure hPure fun d hd => by
          rw [← hCode] at hd
          simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
          simp only [Footprint.slot]
          omega,
        hBool.1, hBool.2, (?_ : _ = _).trans (cmp_val_eq_lo32 req hBool.2)⟩
    rw [← hCode]
    dsimp only [runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
      operand_eval_set_ge req.aloBelow, operand_eval_set_ge req.ahiBelow,
      operand_eval_set_ge req.bloBelow, operand_eval_set_ge req.bhiBelow, hAlo, hBlo, hAhi, hBhi]
    rcases req.tyWide with hTy | hTy <;>
      simp only [hop, hTy, Scalar.signed, Bool.false_eq_true, ↓reduceIte, binOpOf, Flat.BinOp.eval]
    all_goals
      first
      | exact pair64_cmp_eq _ _
      | exact pair64_cmp_ne _ _
      | exact pair64_cmp_ult _ _
      | exact pair64_cmp_slt _ _
      | exact pair64_cmp_ule _ _
      | exact pair64_cmp_sle _ _
  all_goals
    rw [hop] at rest
    simp [refuse, throw, throwThe, MonadExceptOf.throw, StateT.lift, bind, Except.bind] at rest

/-! ## Wide 64-bit unsigned restoring division -/

/-- Bit 63 of `BitVec.ofNat 64 x <<< k` equals bit `63 - k` of `x`. -/
private theorem udiv64_top_bit {x k : Nat} (hk : k < 64) :
    (BitVec.ofNat 64 x <<< k).toNat / 2 ^ 63 = (x / 2 ^ (63 - k)) % 2 := by
  have hMod : (BitVec.ofNat 64 x <<< k).toNat / 2 ^ 63 < 2 := by
    have := (BitVec.ofNat 64 x <<< k).isLt
    omega
  have hBit :
    ((BitVec.ofNat 64 x <<< k).toNat / 2 ^ 63).testBit 0 = ((x / 2 ^ (63 - k)) % 2).testBit 0 := by
    rw [Nat.testBit_div_two_pow, show (2 : Nat) = 2 ^ 1 by decide, Nat.testBit_mod_two_pow,
      Nat.testBit_div_two_pow]
    change (BitVec.ofNat 64 x <<< k).getLsbD 63 = _
    rw [BitVec.getLsbD_shiftLeft]
    simp only [show ¬(63 < k) by omega, decide_false, Bool.not_false, Bool.true_and,
      show 63 - k < 64 by omega, decide_true, BitVec.getLsbD_ofNat, show (63 : Nat) < 64 by decide,
      show (0 : Nat) < 1 by decide, Nat.zero_add]
  simp only [Nat.testBit_zero, decide_eq_decide] at hBit
  omega

/-- Shifting a 64-bit word below `2 ^ 63` left by 1 and ORing a single bit `b < 2` equals
`BitVec.ofNat 64 (2 * a + b)`. -/
private theorem shl1_or_ofNat64 {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2) :
    (BitVec.ofNat 64 a <<< 1) ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (2 * a + b) := by
  apply BitVec.eq_of_toNat_eq
  have hEq : (a <<< 1) ||| b = 2 * a + b := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero =>
      simp only [Nat.testBit_zero, show ¬(1 ≤ 0) by omega, decide_false, Bool.false_and,
        Bool.false_or]
      rw [show (2 * a + b) % 2 = b % 2 by omega]
    | succ
      j =>
      simp only [Nat.testBit_succ, show b / 2 = 0 by omega, Nat.zero_testBit, Bool.or_false,
        show 1 ≤ j + 1 by omega, decide_true, Bool.true_and, Nat.add_sub_cancel]
      rw [show (2 * a + b) / 2 = a by omega]
  have hShlLt : a <<< 1 < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    omega
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt hShlLt, Nat.mod_eq_of_lt (show 2 * a + b < 2 ^ 64 by omega), hEq]

/-- Subtracting two 64-bit words when `y ≤ r'` produces `BitVec.ofNat 64 (r' - y)`. -/
private theorem sub_ofNat64_of_le {r' y : Nat} (hr : r' < 2 ^ 64) (hle : y ≤ r') :
    BitVec.ofNat 64 r' - BitVec.ofNat 64 y = BitVec.ofNat 64 (r' - y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr,
    Nat.mod_eq_of_lt (show y < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show r' - y < 2 ^ 64 by omega)]
  omega

/-- Arithmetic step properties for one iteration of restoring 64-bit unsigned division. This is
proof-only evidence. -/
private structure Udiv64StepMath (x y k : Nat) : Prop where
  /-- current remainder fits in 63 bits -/
  remLt63 : (x / 2 ^ (64 - k)) % y < 2 ^ 63
  /-- current quotient fits in 63 bits -/
  quotLt63 : (x / 2 ^ (64 - k)) / y < 2 ^ 63
  /-- shifted remainder fits in 64 bits -/
  remShiftLt64 : 2 * ((x / 2 ^ (64 - k)) % y) + (BitVec.ofNat 64 x <<< k).toNat / 2 ^ 63 < 2 ^ 64
  /-- updated remainder matches iteration `k + 1` -/
  remNext :
    (let r' := 2 * ((x / 2 ^ (64 - k)) % y) + (BitVec.ofNat 64 x <<< k).toNat / 2 ^ 63
      if y ≤ r' then r' - y else r') =
      (x / 2 ^ (64 - (k + 1))) % y
  /-- updated quotient matches iteration `k + 1` -/
  quotNext :
    (let r' := 2 * ((x / 2 ^ (64 - k)) % y) + (BitVec.ofNat 64 x <<< k).toNat / 2 ^ 63
      let q := (x / 2 ^ (64 - k)) / y
      if y ≤ r' then 2 * q + 1 else 2 * q) =
      (x / 2 ^ (64 - (k + 1))) / y

/-- Derives the arithmetic invariant step for restoring 64-bit division at iteration `k`. -/
private theorem udiv64_step_math {x y k : Nat} (hk : k < 64) (hx : x < 2 ^ 64) (hy : 0 < y)
    (hy64 : y < 2 ^ 64) : Udiv64StepMath x y k := by
  have h1 : 2 ^ (64 - k) = 2 * 2 ^ (63 - k) := by
    rw [show 64 - k = (63 - k) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hdiv : x / 2 ^ (64 - k) < 2 ^ k := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega)), ← Nat.pow_add,
      show k + (64 - k) = 64 by omega]
    exact hx
  have hpowk : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
  have hrlt : (x / 2 ^ (64 - k)) % y ≤ x / 2 ^ (64 - k) := Nat.mod_le _ _
  have hqlt : (x / 2 ^ (64 - k)) / y ≤ x / 2 ^ (64 - k) := Nat.div_le_self _ _
  have htop : (BitVec.ofNat 64 x <<< k).toNat / 2 ^ 63 = (x / 2 ^ (63 - k)) % 2 := udiv64_top_bit hk
  have hrNext : 2 * ((x / 2 ^ (64 - k)) % y) + (x / 2 ^ (63 - k)) % 2 < 2 * y := by
    have := Nat.mod_lt (x / 2 ^ (64 - k)) hy
    have := Nat.mod_lt (x / 2 ^ (63 - k)) (by omega : 0 < 2)
    omega
  have hstepEq : x / 2 ^ (64 - (k + 1)) = 2 * (x / 2 ^ (64 - k)) + (x / 2 ^ (63 - k)) % 2 := by
    rw [show 64 - (k + 1) = 63 - k by omega,
      show x / 2 ^ (64 - k) = (x / 2 ^ (63 - k)) / 2 by
        rw [h1, Nat.mul_comm, ← Nat.div_div_eq_div_mul],
      Nat.div_add_mod]
  have h2r :
    2 * (x / 2 ^ (64 - k)) + x / 2 ^ (63 - k) % 2 =
      (2 * (x / 2 ^ (64 - k) / y)) * y + (2 * (x / 2 ^ (64 - k) % y) + x / 2 ^ (63 - k) % 2) := by
    have hd := Nat.div_add_mod (x / 2 ^ (64 - k)) y
    rw [← Nat.add_assoc, Nat.mul_assoc, Nat.mul_comm _ y, ← Nat.mul_add, hd]
  let r' := 2 * (x / 2 ^ (64 - k) % y) + x / 2 ^ (63 - k) % 2
  refine
    ⟨by omega, by omega, by
      rw [htop]
      omega, ?_, ?_⟩
  · dsimp only
    rw [htop, hstepEq, h2r, Nat.mul_add_mod_self_right]
    change (if y ≤ r' then r' - y else r') = r' % y
    by_cases hle : y ≤ r'
    · rw [ite_eq_left hle, Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega : r' - y < y)]
    · rw [ite_eq_right hle, Nat.mod_eq_of_lt (by omega : r' < y)]
  · dsimp only
    rw [htop, hstepEq, h2r, Nat.mul_comm (_ * _) y, Nat.mul_add_div hy]
    change (if y ≤ r' then 2 * _ + 1 else 2 * _) = 2 * _ + r' / y
    by_cases hle : y ≤ r'
    · rw [ite_eq_left hle,
        show r' / y = 1 by
          rw [Nat.div_eq_iff (by omega)]
          omega]
    · rw [ite_eq_right hle, Nat.div_eq_of_lt (by omega : r' < y), Nat.add_zero]

/-- Parameters for `udiv64Code_reaches`, writing quotient into `(outBase, outBase + 1)` and
remainder into `(outBase + 2, outBase + 3)`. This is data. -/
public structure Udiv64Spec where
  /-- Flat execution context -/
  flatCtx : Flat.Ctx 32
  /-- allocator before lowering -/
  alloc : Alloc
  /-- allocator after lowering -/
  after : Alloc
  /-- lowered Flat statement -/
  code : Flat.Stmt
  /-- low dividend operand -/
  numLo : Flat.Operand
  /-- high dividend operand -/
  numHi : Flat.Operand
  /-- low divisor operand -/
  denLo : Flat.Operand
  /-- high divisor operand -/
  denHi : Flat.Operand
  /-- base slot for the four consecutive output slots `(qlo, qhi, remLo, remHi)` -/
  outBase : Nat
  /-- initial Flat state -/
  startState : Flat.State 32
  /-- unsigned 64-bit dividend -/
  dividend : Nat
  /-- unsigned 64-bit divisor -/
  divisor : Nat

/-- Write-footprint of `udiv64Code`: the four output slots at `outBase..outBase+3` plus fresh
temporaries. -/
@[expose]
public def Udiv64Spec.footprint (spec : Udiv64Spec) : Footprint :=
  ⟨fun k => (spec.outBase ≤ k ∧ k < spec.outBase + 4) ∨ spec.alloc.nextSlot ≤ k, false⟩

/-- Input hypotheses for `udiv64Code_reaches`. This is proof-only evidence. -/
public structure Udiv64Req (spec : Udiv64Spec) : Prop where
  /-- `udiv64Code` lowered to `spec.code` and `spec.after` -/
  lowered :
    udiv64Code spec.numLo spec.numHi spec.denLo spec.denHi spec.outBase (spec.outBase + 1)
        (spec.outBase + 2) (spec.outBase + 3) spec.alloc =
      .ok (spec.code, spec.after)
  /-- all four output slots lie below `spec.alloc.nextSlot` -/
  outLt : spec.outBase + 4 ≤ spec.alloc.nextSlot
  /-- all four output slots are disjoint from all four input operands -/
  outDisj : ∀ k < 4, NotInWideOps (spec.outBase + k) spec.numLo spec.numHi spec.denLo spec.denHi
  /-- all input operand slots lie below `spec.alloc.nextSlot` -/
  opsBelow :
    ∀ op ∈ [spec.numLo, spec.numHi, spec.denLo, spec.denHi],
      ∀ m ∈ operandSlots op, m < spec.alloc.nextSlot
  /-- low dividend operand evaluates to `dividend % 2 ^ 32` -/
  numLoVal : spec.numLo.eval spec.startState.frame = BitVec.ofNat 32 (spec.dividend % 2 ^ 32)
  /-- high dividend operand evaluates to `dividend / 2 ^ 32` -/
  numHiVal : spec.numHi.eval spec.startState.frame = BitVec.ofNat 32 (spec.dividend / 2 ^ 32)
  /-- low divisor operand evaluates to `divisor % 2 ^ 32` -/
  denLoVal : spec.denLo.eval spec.startState.frame = BitVec.ofNat 32 (spec.divisor % 2 ^ 32)
  /-- high divisor operand evaluates to `divisor / 2 ^ 32` -/
  denHiVal : spec.denHi.eval spec.startState.frame = BitVec.ofNat 32 (spec.divisor / 2 ^ 32)
  /-- dividend fits in 64 bits -/
  dividendLt : spec.dividend < 2 ^ 64
  /-- divisor fits in 64 bits -/
  divisorLt : spec.divisor < 2 ^ 64
  /-- divisor is positive -/
  divisorPos : 0 < spec.divisor

/-- Postcondition for `udiv64Code_reaches`. This is proof-only evidence. -/
public structure Udiv64Out (spec : Udiv64Spec) (endState : Flat.State 32) : Prop where
  /-- slot counter does not decrease -/
  nextLe : spec.alloc.nextSlot ≤ spec.after.nextSlot
  /-- work bound increases by 64 -/
  workEq : spec.after.work = spec.alloc.work + 64
  /-- lowered division statement reaches `endState` -/
  reach : Reaches spec.flatCtx spec.code spec.startState endState
  /-- unmodified slots, `dataAddr`, memory, world, and cost delta are preserved -/
  frame : FramePreserved spec.footprint 64 spec.startState endState
  /-- low quotient slot holds `(dividend / divisor) % 2 ^ 32` -/
  quotLoVal :
    endState.frame.slots spec.outBase = BitVec.ofNat 32 ((spec.dividend / spec.divisor) % 2 ^ 32)
  /-- high quotient slot holds `(dividend / divisor) / 2 ^ 32` -/
  quotHiVal :
    endState.frame.slots (spec.outBase + 1) =
      BitVec.ofNat 32 ((spec.dividend / spec.divisor) / 2 ^ 32)
  /-- low remainder slot holds `(dividend % divisor) % 2 ^ 32` -/
  remLoVal :
    endState.frame.slots (spec.outBase + 2) =
      BitVec.ofNat 32 ((spec.dividend % spec.divisor) % 2 ^ 32)
  /-- high remainder slot holds `(dividend % divisor) / 2 ^ 32` -/
  remHiVal :
    endState.frame.slots (spec.outBase + 3) =
      BitVec.ofNat 32 ((spec.dividend % spec.divisor) / 2 ^ 32)

/-- Register state invariant for restoring 64-bit division, tracking the three 64-bit loop
registers (`x`, `q`, `r`) and the divisor operands. This is proof-only evidence. -/
private structure Udiv64Regs (spec : Udiv64Spec) (shiftIter quotVal remVal : Nat)
    (cur : Flat.State 32) : Prop where
  /-- shifted dividend low word -/
  xlo : cur.frame.slots spec.alloc.nextSlot = lo32 (BitVec.ofNat 64 spec.dividend <<< shiftIter)
  /-- shifted dividend high word -/
  xhi :
    cur.frame.slots (spec.alloc.nextSlot + 1) = hi32 (BitVec.ofNat 64 spec.dividend <<< shiftIter)
  /-- quotient low word -/
  qlo : cur.frame.slots spec.outBase = lo32 (BitVec.ofNat 64 quotVal)
  /-- quotient high word -/
  qhi : cur.frame.slots (spec.outBase + 1) = hi32 (BitVec.ofNat 64 quotVal)
  /-- remainder low word -/
  rlo : cur.frame.slots (spec.outBase + 2) = lo32 (BitVec.ofNat 64 remVal)
  /-- remainder high word -/
  rhi : cur.frame.slots (spec.outBase + 3) = hi32 (BitVec.ofNat 64 remVal)
  /-- low divisor operand holds `lo32 divisor` -/
  denLo : spec.denLo.eval cur.frame = lo32 (BitVec.ofNat 64 spec.divisor)
  /-- high divisor operand holds `hi32 divisor` -/
  denHi : spec.denHi.eval cur.frame = hi32 (BitVec.ofNat 64 spec.divisor)

/-- `Udiv64Regs` is preserved when the 6 loop slots and divisor operands evaluate identically. -/
private theorem Udiv64Regs.congr {spec : Udiv64Spec} {s q r : Nat} {st₁ st₂ : Flat.State 32}
    (h : Udiv64Regs spec s q r st₁)
    (hSlots :
      ∀ k,
        (k = spec.alloc.nextSlot ∨
            k = spec.alloc.nextSlot + 1 ∨ (spec.outBase ≤ k ∧ k < spec.outBase + 4)) →
          st₂.frame.slots k = st₁.frame.slots k)
    (hDen :
      spec.denLo.eval st₂.frame = spec.denLo.eval st₁.frame ∧
        spec.denHi.eval st₂.frame = spec.denHi.eval st₁.frame) :
    Udiv64Regs spec s q r st₂ :=
  ⟨(hSlots _ (by omega)).trans h.xlo, (hSlots _ (by omega)).trans h.xhi,
    (hSlots _ (by omega)).trans h.qlo, (hSlots _ (by omega)).trans h.qhi,
    (hSlots _ (by omega)).trans h.rlo, (hSlots _ (by omega)).trans h.rhi, hDen.1.trans h.denLo,
    hDen.2.trans h.denHi⟩

/-- Loop invariant at iteration `iter` for the 64-step restoring division loop. -/
private abbrev Udiv64Inv (spec : Udiv64Spec) (iter : Nat) (cur : Flat.State 32) : Prop :=
  Udiv64Regs spec iter ((spec.dividend / 2 ^ (64 - iter)) / spec.divisor)
    ((spec.dividend / 2 ^ (64 - iter)) % spec.divisor) cur

/-- Shifted state after shifting `(r, x, q)` left by 1 during iteration `iter`. -/
private abbrev Udiv64Shifted (spec : Udiv64Spec) (iter : Nat) (cur : Flat.State 32) : Prop :=
  Udiv64Regs spec (iter + 1) (2 * ((spec.dividend / 2 ^ (64 - iter)) / spec.divisor))
    (2 * ((spec.dividend / 2 ^ (64 - iter)) % spec.divisor) +
      (BitVec.ofNat 64 spec.dividend <<< iter).toNat / 2 ^ 63)
    cur

/-- Initialization statements before the restoring division loop. -/
private def udiv64InitStmts (spec : Udiv64Spec) : List Flat.Stmt :=
  [.mov spec.alloc.nextSlot spec.numLo, .mov (spec.alloc.nextSlot + 1) spec.numHi,
    .mov spec.outBase (.imm 0), .mov (spec.outBase + 1) (.imm 0), .mov (spec.outBase + 2) (.imm 0),
    .mov (spec.outBase + 3) (.imm 0), .mov (spec.alloc.nextSlot + 2) (.imm 0)]

/-- Remainder-shift statements (extracting `topX` and shifting `(remLo, remHi)`). -/
private def udiv64ShiftRStmts (spec : Udiv64Spec) : List Flat.Stmt :=
  [.bin (spec.alloc.nextSlot + 4) .shr (.slot (spec.alloc.nextSlot + 1)) (.imm 31),
    .bin (spec.outBase + 3) .shl (.slot (spec.outBase + 3)) (.imm 1),
    .bin (spec.alloc.nextSlot + 5) .shr (.slot (spec.outBase + 2)) (.imm 31),
    .bin (spec.outBase + 3) .bor (.slot (spec.outBase + 3)) (.slot (spec.alloc.nextSlot + 5)),
    .bin (spec.outBase + 2) .shl (.slot (spec.outBase + 2)) (.imm 1),
    .bin (spec.outBase + 2) .bor (.slot (spec.outBase + 2)) (.slot (spec.alloc.nextSlot + 4))]

/-- Dividend- and quotient-shift statements. -/
private def udiv64ShiftXQStmts (spec : Udiv64Spec) : List Flat.Stmt :=
  [.bin (spec.alloc.nextSlot + 5) .shr (.slot spec.alloc.nextSlot) (.imm 31),
    .bin (spec.alloc.nextSlot + 1) .shl (.slot (spec.alloc.nextSlot + 1)) (.imm 1),
    .bin (spec.alloc.nextSlot + 1) .bor (.slot (spec.alloc.nextSlot + 1))
      (.slot (spec.alloc.nextSlot + 5)),
    .bin spec.alloc.nextSlot .shl (.slot spec.alloc.nextSlot) (.imm 1),
    .bin (spec.alloc.nextSlot + 5) .shr (.slot spec.outBase) (.imm 31),
    .bin (spec.outBase + 1) .shl (.slot (spec.outBase + 1)) (.imm 1),
    .bin (spec.outBase + 1) .bor (.slot (spec.outBase + 1)) (.slot (spec.alloc.nextSlot + 5)),
    .bin spec.outBase .shl (.slot spec.outBase) (.imm 1)]

/-- Comparison statements testing `divisor ≤ r'`. -/
private def udiv64GeStmts (spec : Udiv64Spec) : List Flat.Stmt :=
  [.bin (spec.alloc.nextSlot + 7) .ult spec.denHi (.slot (spec.outBase + 3)),
    .bin (spec.alloc.nextSlot + 8) .eq spec.denHi (.slot (spec.outBase + 3)),
    .bin (spec.alloc.nextSlot + 9) .ule spec.denLo (.slot (spec.outBase + 2)),
    .bin (spec.alloc.nextSlot + 6) .band (.slot (spec.alloc.nextSlot + 8))
      (.slot (spec.alloc.nextSlot + 9)),
    .bin (spec.alloc.nextSlot + 7) .bor (.slot (spec.alloc.nextSlot + 7))
      (.slot (spec.alloc.nextSlot + 6))]

/-- Conditional subtraction block inside the division loop. -/
private def udiv64SubCode (spec : Udiv64Spec) : Flat.Stmt :=
  seqs
    [.bin (spec.alloc.nextSlot + 10) .ult (.slot (spec.outBase + 2)) spec.denLo,
      .bin (spec.outBase + 2) .sub (.slot (spec.outBase + 2)) spec.denLo,
      .bin (spec.outBase + 3) .sub (.slot (spec.outBase + 3)) spec.denHi,
      .bin (spec.outBase + 3) .sub (.slot (spec.outBase + 3)) (.slot (spec.alloc.nextSlot + 10)),
      .bin spec.outBase .bor (.slot spec.outBase) (.imm 1)]

/-- Branch site for a boolean flag-tested `Flat.Stmt.ite`: flag slot, boolean condition, and
then/else statements. This is data. -/
public structure BoolBranch where
  /-- slot holding `1#32` when `cond` is true and `0#32` otherwise -/
  flag : Nat
  /-- boolean branch condition -/
  cond : Bool
  /-- statement executed when `cond = true` -/
  thenStmt : Flat.Stmt
  /-- statement executed when `cond = false` -/
  elseStmt : Flat.Stmt

/-- Hoare rule for branching on a slot holding `1#32` when `br.cond = true` and `0#32` when
`br.cond = false`. -/
public theorem FlatSpec.ite_bool {ctx : Flat.Ctx 32} {fp : Footprint} {P Q : Flat.State 32 → Prop}
    {br : BoolBranch} (ht : br.cond = true → FlatSpec ctx fp 0 P br.thenStmt Q)
    (he : br.cond = false → FlatSpec ctx fp 0 P br.elseStmt Q) :
    FlatSpec ctx fp 0 (fun st => P st ∧ st.frame.slots br.flag = if br.cond then 1#32 else 0#32)
      (.ite (.slot br.flag) br.thenStmt br.elseStmt) Q := by
  cases hCond : br.cond
  · refine FlatSpec.ite ?_ (fun st hPre => he hCond st hPre.1.1)
    intro st hPre
    exact absurd (by simpa [Flat.Operand.eval, hCond] using hPre.1.2) hPre.2
  · refine FlatSpec.ite (fun st hPre => ht hCond st hPre.1.1) ?_
    intro st hPre
    have h0 : st.frame.slots br.flag = 0#32 := by simpa [Flat.Operand.eval] using hPre.2
    have h1 := hPre.1.2
    simp only [↓reduceIte] at h1
    rw [h1] at h0
    cases h0

/-- Divisor operands are disjoint from `spec.footprint`. -/
private theorem udiv64_den_disj {spec : Udiv64Spec} (req : Udiv64Req spec) :
    (∀ m ∈ operandSlots spec.denLo, ¬spec.footprint.slots m) ∧
      (∀ m ∈ operandSlots spec.denHi, ¬spec.footprint.slots m) := by
  have aux :
    ∀ op ∈ [spec.denLo, spec.denHi],
      (∀ k < 4, spec.outBase + k ∉ operandSlots op) →
        ∀ m ∈ operandSlots op, ¬spec.footprint.slots m :=
    fun op hMem hNot m hm hMod => by
    have hLt := req.opsBelow op (by simp_all) m hm
    rcases hMod with ⟨hLo, hHi⟩ | hGe
    · exact hNot (m - spec.outBase) (by omega) (by rwa [Nat.add_sub_cancel' hLo])
    · omega
  exact
    ⟨aux spec.denLo (by simp) (fun k hk => (req.outDisj k hk).blo),
      aux spec.denHi (by simp) (fun k hk => (req.outDisj k hk).bhi)⟩

/-- Pure sub-block inside `udiv64` together with its local footprint and inclusion in
`spec.footprint`. This is a mix of data and proof obligations. -/
private structure Udiv64PureStep (spec : Udiv64Spec) where
  /-- local write-footprint of `code` -/
  fp : Footprint
  /-- straight-line register-only Flat statement -/
  code : Flat.Stmt
  /-- `code` is accepted by `isPure` -/
  pure : isPure code = true
  /-- every write of `code` lies inside `fp` -/
  writes : ∀ d ∈ pureWrites code, fp.slots d
  /-- local footprint lies inside `spec.footprint` -/
  le : fp.Le spec.footprint

/-- Pure Hoare step inside `udiv64` whose write footprint lies within `spec.footprint`, providing
frame preservation on `step.fp` and divisor operand preservation. -/
private theorem udiv64_pure_step {spec : Udiv64Spec} {P Q : Flat.State 32 → Prop}
    (req : Udiv64Req spec) (step : Udiv64PureStep spec)
    (hPost :
      ∀ st,
        P st →
          FramePreserved step.fp 0 st { st with frame := runPure st.frame step.code } →
          (spec.denLo.eval (runPure st.frame step.code) = spec.denLo.eval st.frame ∧
            spec.denHi.eval (runPure st.frame step.code) = spec.denHi.eval st.frame) →
          Q { st with frame := runPure st.frame step.code }) :
    FlatSpec spec.flatCtx spec.footprint 0 P step.code Q := by
  have hDen := udiv64_den_disj req
  refine (FlatSpec.of_isPure (fp := step.fp) step.pure step.writes fun st hP => ?_).weaken step.le
  have hFp := FramePreserved.of_isPure (fp := step.fp) (st := st) step.pure step.writes
  exact
    hPost st hP hFp ⟨(hFp.mono step.le rfl).eval_eq hDen.1, (hFp.mono step.le rfl).eval_eq hDen.2⟩

/-- Hoare spec for `udiv64InitStmts`, establishing `Udiv64Inv spec 0` and `cnt = 0`. -/
private theorem udiv64_init_spec {spec : Udiv64Spec} (req : Udiv64Req spec) :
    FlatSpec spec.flatCtx spec.footprint 0 (fun st => st = spec.startState)
      (seqs (udiv64InitStmts spec))
      (fun st => Udiv64Inv spec 0 st ∧ st.frame.slots (spec.alloc.nextSlot + 2) = 0) := by
  have hOut := req.outLt
  have hZero : spec.dividend / 2 ^ 64 = 0 := Nat.div_eq_of_lt req.dividendLt
  have hNumHiBelow := req.opsBelow spec.numHi (by simp)
  refine
    udiv64_pure_step req
      ⟨spec.footprint, seqs (udiv64InitStmts spec), rfl, fun d hd => by
        simp only [udiv64InitStmts, pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
        simp only [Udiv64Spec.footprint]
        omega, ⟨fun _ => id, id⟩⟩
      fun st hEq _ hDen => ?_
  subst hEq
  refine
    ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hDen.1.trans (by rw [req.denLoVal, lo32_ofNat]),
        hDen.2.trans (by rw [req.denHiVal, hi32_ofNat req.divisorLt])⟩,
      by simp [udiv64InitStmts, runPure, seqs]⟩
  · dsimp only [udiv64InitStmts, runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, req.numLoVal,
      BitVec.shiftLeft_zero, lo32_ofNat]
  · dsimp only [udiv64InitStmts, runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte,
      operand_eval_set_ge hNumHiBelow, req.numHiVal, BitVec.shiftLeft_zero,
      hi32_ofNat req.dividendLt]
  all_goals
    dsimp only [udiv64InitStmts, runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, hZero, Nat.zero_div,
      Nat.zero_mod]
    rfl

/-- Shifted remainder candidate `2 * r + topBit(dividend <<< iter)` in one division iteration. -/
private abbrev udiv64RNext (dividend divisor iter : Nat) : Nat :=
  2 * ((dividend / 2 ^ (64 - iter)) % divisor) + (BitVec.ofNat 64 dividend <<< iter).toNat / 2 ^ 63

/-- Hoare spec for shifting `(remLo, remHi)` left by 1 with incoming bit `topX`. -/
private theorem udiv64_shiftR_spec {spec : Udiv64Spec} {iter : Nat} (req : Udiv64Req spec)
    (hMath : Udiv64StepMath spec.dividend spec.divisor iter) :
    FlatSpec spec.flatCtx spec.footprint 0
      (fun st =>
        Udiv64Inv spec iter st ∧ st.frame.slots (spec.alloc.nextSlot + 2) = BitVec.ofNat 32 iter)
      (seqs (udiv64ShiftRStmts spec))
      (fun st =>
        Udiv64Regs spec iter ((spec.dividend / 2 ^ (64 - iter)) / spec.divisor)
            (udiv64RNext spec.dividend spec.divisor iter) st ∧
          st.frame.slots (spec.alloc.nextSlot + 2) = BitVec.ofNat 32 iter) := by
  let fpR : Footprint :=
    ⟨fun k =>
      k = spec.outBase + 2 ∨
        k = spec.outBase + 3 ∨ k = spec.alloc.nextSlot + 4 ∨ k = spec.alloc.nextSlot + 5,
      false⟩
  have hOut := req.outLt
  have hTopLt : (BitVec.ofNat 64 spec.dividend <<< iter).toNat / 2 ^ 63 < 2 := by
    have := (BitVec.ofNat 64 spec.dividend <<< iter).isLt
    omega
  have hPair :=
    (pair64_shl1_or (BitVec.ofNat 64 ((spec.dividend / 2 ^ (64 - iter)) % spec.divisor))
          hTopLt).trans
      (shl1_or_ofNat64 hMath.remLt63 hTopLt)
  refine
    udiv64_pure_step req
      ⟨fpR, seqs (udiv64ShiftRStmts spec), rfl, fun d hd => by
        simp only [udiv64ShiftRStmts, pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
        simp only [fpR]
        omega,
        ⟨fun k hk => by
          simp only [fpR, Udiv64Spec.footprint] at hk ⊢
          omega, id⟩⟩
      fun st hPre hFp hDen => ?_
  have hInv := hPre.1
  have keep :
    ∀ k,
      (k < spec.outBase + 2 ∨ (spec.alloc.nextSlot ≤ k ∧ k < spec.alloc.nextSlot + 4)) →
        (runPure st.frame (seqs (udiv64ShiftRStmts spec))).slots k = st.frame.slots k :=
    fun k hk => hFp.slots k (by rintro (rfl | rfl | rfl | rfl) <;> omega)
  refine
    ⟨⟨(keep _ (by omega)).trans hInv.xlo, (keep _ (by omega)).trans hInv.xhi,
        (keep _ (by omega)).trans hInv.qlo, (keep _ (by omega)).trans hInv.qhi, ?_, ?_,
        hDen.1.trans hInv.denLo, hDen.2.trans hInv.denHi⟩,
      (keep _ (by omega)).trans hPre.2⟩
  all_goals
    dsimp only [udiv64ShiftRStmts, runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
      Operand.eval_imm, hInv.rlo, hInv.rhi, hInv.xhi, Flat.BinOp.eval]
  · change (lo32 _ <<< 1 ||| hi32 _ >>> 31) = _
    rw [hi32_shr31, ← hPair, lo32_pair64]
  · change (hi32 _ <<< 1 ||| lo32 _ >>> 31) = _
    rw [← hPair, hi32_pair64]

/-- Pair-level shift-left-by-1 identities for the dividend and quotient in one division step. -/
private theorem udiv64_shiftXQ_pairs {dividend divisor iter : Nat}
    (hMath : Udiv64StepMath dividend divisor iter) :
    pair64 (lo32 (BitVec.ofNat 64 dividend <<< iter) <<< 1)
          ((hi32 (BitVec.ofNat 64 dividend <<< iter) <<< 1) |||
            (lo32 (BitVec.ofNat 64 dividend <<< iter) >>> 31)) =
        BitVec.ofNat 64 dividend <<< (iter + 1) ∧
      pair64 (lo32 (BitVec.ofNat 64 ((dividend / 2 ^ (64 - iter)) / divisor)) <<< 1)
          ((hi32 (BitVec.ofNat 64 ((dividend / 2 ^ (64 - iter)) / divisor)) <<< 1) |||
            (lo32 (BitVec.ofNat 64 ((dividend / 2 ^ (64 - iter)) / divisor)) >>> 31)) =
        BitVec.ofNat 64 (2 * ((dividend / 2 ^ (64 - iter)) / divisor)) := by
  refine ⟨by rw [pair64_shl_lt32 _ (k := 1) (by omega) (by omega), BitVec.shiftLeft_add], ?_⟩
  have h := shl1_or_ofNat64 (b := 0) hMath.quotLt63 (by omega)
  rw [BitVec.or_zero, Nat.add_zero] at h
  exact (pair64_shl_lt32 _ (k := 1) (by omega) (by omega)).trans h

/-- Hoare spec for shifting `(xlo, xhi)` and `(quotLo, quotHi)` left by 1. -/
private theorem udiv64_shiftXQ_spec {spec : Udiv64Spec} {iter rNext : Nat} (req : Udiv64Req spec)
    (hMath : Udiv64StepMath spec.dividend spec.divisor iter) :
    FlatSpec spec.flatCtx spec.footprint 0
      (fun st =>
        Udiv64Regs spec iter ((spec.dividend / 2 ^ (64 - iter)) / spec.divisor) rNext st ∧
          st.frame.slots (spec.alloc.nextSlot + 2) = BitVec.ofNat 32 iter)
      (seqs (udiv64ShiftXQStmts spec))
      (fun st =>
        Udiv64Regs spec (iter + 1) (2 * ((spec.dividend / 2 ^ (64 - iter)) / spec.divisor)) rNext
            st ∧
          st.frame.slots (spec.alloc.nextSlot + 2) = BitVec.ofNat 32 iter) := by
  let fpXQ : Footprint :=
    ⟨fun k =>
      k = spec.outBase ∨
        k = spec.outBase + 1 ∨
        k = spec.alloc.nextSlot ∨ k = spec.alloc.nextSlot + 1 ∨ k = spec.alloc.nextSlot + 5,
      false⟩
  have hOut := req.outLt
  have hPairs := udiv64_shiftXQ_pairs hMath
  refine
    udiv64_pure_step req
      ⟨fpXQ, seqs (udiv64ShiftXQStmts spec), rfl, fun d hd => by
        simp only [udiv64ShiftXQStmts, pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
        simp only [fpXQ]
        omega,
        ⟨fun k hk => by
          simp only [fpXQ, Udiv64Spec.footprint] at hk ⊢
          omega, id⟩⟩
      fun st hPre hFp hDen => ?_
  have hRegs := hPre.1
  have keep :
    ∀ k,
      (k = spec.outBase + 2 ∨ k = spec.outBase + 3 ∨ k = spec.alloc.nextSlot + 2) →
        (runPure st.frame (seqs (udiv64ShiftXQStmts spec))).slots k = st.frame.slots k :=
    fun k hk => hFp.slots k (by rintro (rfl | rfl | rfl | rfl | rfl) <;> omega)
  refine
    ⟨⟨?_, ?_, ?_, ?_, (keep _ (by omega)).trans hRegs.rlo, (keep _ (by omega)).trans hRegs.rhi,
        hDen.1.trans hRegs.denLo, hDen.2.trans hRegs.denHi⟩,
      (keep _ (by omega)).trans hPre.2⟩
  all_goals
    dsimp only [udiv64ShiftXQStmts, runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
      Operand.eval_imm, hRegs.xlo, hRegs.xhi, hRegs.qlo, hRegs.qhi, Flat.BinOp.eval]
  · change lo32 _ <<< 1 = _
    rw [← hPairs.1, lo32_pair64]
  · change (hi32 _ <<< 1 ||| lo32 _ >>> 31) = _
    rw [← hPairs.1, hi32_pair64]
  · change lo32 _ <<< 1 = _
    rw [← hPairs.2, lo32_pair64]
  · change (hi32 _ <<< 1 ||| lo32 _ >>> 31) = _
    rw [← hPairs.2, hi32_pair64]

/-- State after shifting `(r, x, q)` and comparing `divisor ≤ rNext` during iteration `iter`. This
is proof-only evidence. -/
private structure Udiv64IterState (spec : Udiv64Spec) (iter : Nat) (st : Flat.State 32) : Prop where
  /-- shifted loop registers -/
  shifted : Udiv64Shifted spec iter st
  /-- loop counter slot holds `iter` -/
  cnt : st.frame.slots (spec.alloc.nextSlot + 2) = BitVec.ofNat 32 iter
  /-- comparison result slot holds `1` iff `divisor ≤ rNext` -/
  geFlag :
    st.frame.slots (spec.alloc.nextSlot + 7) =
      if
          spec.divisor ≤
            2 * ((spec.dividend / 2 ^ (64 - iter)) % spec.divisor) +
              (BitVec.ofNat 64 spec.dividend <<< iter).toNat / 2 ^ 63 then
        1#32
      else 0#32

/-- Hoare spec for evaluating `divisor ≤ r'` into `spec.alloc.nextSlot + 7`. -/
private theorem udiv64_ge_spec {spec : Udiv64Spec} {iter : Nat} (req : Udiv64Req spec)
    (hMath : Udiv64StepMath spec.dividend spec.divisor iter) :
    FlatSpec spec.flatCtx spec.footprint 0
      (fun st =>
        Udiv64Shifted spec iter st ∧
          st.frame.slots (spec.alloc.nextSlot + 2) = BitVec.ofNat 32 iter)
      (seqs (udiv64GeStmts spec)) (Udiv64IterState spec iter) := by
  let fpGe : Footprint := ⟨fun k => spec.alloc.nextSlot + 6 ≤ k, false⟩
  have hOut := req.outLt
  have hDenLoB := req.opsBelow spec.denLo (by simp)
  have hDenHiB := req.opsBelow spec.denHi (by simp)
  refine
    udiv64_pure_step req
      ⟨fpGe, seqs (udiv64GeStmts spec), rfl, fun d hd => by
        simp only [udiv64GeStmts, pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
        simp only [fpGe]
        omega,
        ⟨fun k hk => by
          simp only [fpGe, Udiv64Spec.footprint] at hk ⊢
          omega, id⟩⟩
      fun st hPre hFp hDen => ?_
  refine
    ⟨hPre.1.congr (fun k hk => hFp.slots k (Nat.not_le.2 (by omega))) hDen,
      (hFp.slots _ (Nat.not_le.2 (by omega))).trans hPre.2, ?_⟩
  have hSh := hPre.1
  dsimp only [udiv64GeStmts, runPure, seqs]
  simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
    operand_eval_set_ge hDenHiB, operand_eval_set_ge hDenLoB, hSh.denLo, hSh.denHi, hSh.rlo,
    hSh.rhi, Flat.BinOp.eval]
  change
    (Flat.BinOp.ult.eval (hi32 _) (hi32 _) |||
        (Flat.BinOp.eq.eval (hi32 _) (hi32 _) &&& Flat.BinOp.ule.eval (lo32 _) (lo32 _))) =
      _
  rw [pair64_cmp_ule]
  simp only [Flat.BinOp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt req.divisorLt,
    Nat.mod_eq_of_lt hMath.remShiftLt64]
  split <;> rfl

/-- Pair-level subtraction and quotient-bit identities when `divisor ≤ rNext`. -/
private theorem udiv64_sub_pairs {dividend divisor iter : Nat}
    (hMath : Udiv64StepMath dividend divisor iter)
    (hle : divisor ≤ udiv64RNext dividend divisor iter) :
    pair64
          (lo32 (BitVec.ofNat 64 (udiv64RNext dividend divisor iter)) -
            lo32 (BitVec.ofNat 64 divisor))
          (hi32 (BitVec.ofNat 64 (udiv64RNext dividend divisor iter)) -
            hi32 (BitVec.ofNat 64 divisor) -
            borrow32 (lo32 (BitVec.ofNat 64 (udiv64RNext dividend divisor iter)))
              (lo32 (BitVec.ofNat 64 divisor))) =
        BitVec.ofNat 64 ((dividend / 2 ^ (64 - (iter + 1))) % divisor) ∧
      pair64 (lo32 (BitVec.ofNat 64 (2 * ((dividend / 2 ^ (64 - iter)) / divisor))) ||| 1#32)
          (hi32 (BitVec.ofNat 64 (2 * ((dividend / 2 ^ (64 - iter)) / divisor)))) =
        BitVec.ofNat 64 ((dividend / 2 ^ (64 - (iter + 1))) / divisor) := by
  refine
    ⟨by
      rw [pair64_sub_borrow, sub_ofNat64_of_le hMath.remShiftLt64 hle, ← hMath.remNext,
        ite_eq_left hle],
      ?_⟩
  have h0 := shl1_or_ofNat64 (b := 0) hMath.quotLt63 (by omega)
  rw [BitVec.or_zero, Nat.add_zero] at h0
  have h1 := shl1_or_ofNat64 (b := 1) hMath.quotLt63 (by omega)
  have hOr := pair64_or (BitVec.ofNat 64 (2 * ((dividend / 2 ^ (64 - iter)) / divisor))) 1#64
  rw [← hMath.quotNext, ite_eq_left hle, ← h1, h0]
  simpa [lo32, hi32] using hOr

/-- Hoare spec for the taken subtraction branch (`divisor ≤ rNext`) of one division iteration. -/
private theorem udiv64_sub_taken_spec {spec : Udiv64Spec} {iter : Nat} (req : Udiv64Req spec)
    (hMath : Udiv64StepMath spec.dividend spec.divisor iter) :
    FlatSpec spec.flatCtx spec.footprint 0
      (fun st =>
        Udiv64IterState spec iter st ∧ spec.divisor ≤ udiv64RNext spec.dividend spec.divisor iter)
      (udiv64SubCode spec)
      (fun st =>
        Udiv64Inv spec (iter + 1) st ∧
          st.frame.slots (spec.alloc.nextSlot + 2) = BitVec.ofNat 32 iter) := by
  let fpSub : Footprint :=
    ⟨fun k =>
      k = spec.outBase + 2 ∨ k = spec.outBase + 3 ∨ k = spec.outBase ∨ k = spec.alloc.nextSlot + 10,
      false⟩
  have hOut := req.outLt
  have hDenLoB := req.opsBelow spec.denLo (by simp)
  have hDenHiB := req.opsBelow spec.denHi (by simp)
  have hRemLoNotBhi := (req.outDisj 2 (by decide)).bhi
  refine
    udiv64_pure_step req
      ⟨fpSub, udiv64SubCode spec, rfl, fun d hd => by
        simp only [udiv64SubCode, pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
        simp only [fpSub]
        omega,
        ⟨fun k hk => by
          simp only [fpSub, Udiv64Spec.footprint] at hk ⊢
          omega, id⟩⟩
      fun st hPre hFp hDen => ?_
  have hSh := hPre.1.shifted
  have hPairs := udiv64_sub_pairs hMath hPre.2
  have keep :
    ∀ k,
      (k = spec.outBase + 1 ∨ (spec.alloc.nextSlot ≤ k ∧ k < spec.alloc.nextSlot + 10)) →
        (runPure st.frame (udiv64SubCode spec)).slots k = st.frame.slots k :=
    fun k hk => hFp.slots k (by rintro (rfl | rfl | rfl | rfl) <;> omega)
  refine
    ⟨⟨(keep _ (by omega)).trans hSh.xlo, (keep _ (by omega)).trans hSh.xhi, ?_,
        ((keep _ (by omega)).trans hSh.qhi).trans (by rw [← hPairs.2, hi32_pair64]), ?_, ?_,
        hDen.1.trans hSh.denLo, hDen.2.trans hSh.denHi⟩,
      (keep _ (by omega)).trans hPre.1.cnt⟩
  all_goals
    dsimp only [udiv64SubCode, runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
      Operand.eval_imm, operand_eval_set_not_mem hRemLoNotBhi, operand_eval_set_ge hDenLoB,
      operand_eval_set_ge hDenHiB, hSh.qlo, hSh.rlo, hSh.rhi, hSh.denLo, hSh.denHi, Flat.BinOp.eval]
  · rw [← hPairs.2, lo32_pair64]
  · change lo32 _ - lo32 _ = _
    rw [← hPairs.1, lo32_pair64]
  · change hi32 _ - hi32 _ - borrow32 (lo32 _) (lo32 _) = _
    rw [← hPairs.1, hi32_pair64]

/-- Hoare spec for the conditional subtract branch of one restoring division iteration. -/
private theorem udiv64_sub_spec {spec : Udiv64Spec} {iter : Nat} (req : Udiv64Req spec)
    (hMath : Udiv64StepMath spec.dividend spec.divisor iter) :
    FlatSpec spec.flatCtx spec.footprint 0 (Udiv64IterState spec iter)
      (.ite (.slot (spec.alloc.nextSlot + 7)) (udiv64SubCode spec) .skip)
      (fun st =>
        Udiv64Inv spec (iter + 1) st ∧
          st.frame.slots (spec.alloc.nextSlot + 2) = BitVec.ofNat 32 iter) :=
  (FlatSpec.ite_bool (br :=
        ⟨spec.alloc.nextSlot + 7,
          decide (spec.divisor ≤ udiv64RNext spec.dividend spec.divisor iter), udiv64SubCode spec,
          .skip⟩)
        (fun hle =>
          (udiv64_sub_taken_spec req hMath).conseq (fun _ h => ⟨h, of_decide_eq_true hle⟩)
            fun _ h => h)
        fun hNot =>
        FlatSpec.skip.conseq
          (fun _ h => by
            have hGt := of_decide_eq_false hNot
            rw [Udiv64Inv, ← hMath.quotNext, ← hMath.remNext, ite_eq_right hGt, ite_eq_right hGt]
            exact ⟨h.shifted, h.cnt⟩)
          fun _ h => h).conseq
    (fun _ h => ⟨h, by simpa [udiv64RNext] using h.geFlag⟩) fun _ h => h

/-- Body statement list of the 64-iteration restoring division loop. -/
private def udiv64BodyStmts (spec : Udiv64Spec) : List Flat.Stmt :=
  [.tick 1] ++ udiv64ShiftRStmts spec ++ udiv64ShiftXQStmts spec ++ udiv64GeStmts spec ++
    [.ite (.slot (spec.alloc.nextSlot + 7)) (udiv64SubCode spec) .skip]

/-- Single iteration Hoare spec for the restoring division loop body. -/
private theorem udiv64_body_spec {spec : Udiv64Spec} (req : Udiv64Req spec) {iter : Nat}
    (hi : iter < 64) :
    FlatSpec spec.flatCtx spec.footprint 1
      (fun st =>
        Udiv64Inv spec iter st ∧ st.frame.slots (spec.alloc.nextSlot + 2) = BitVec.ofNat 32 iter)
      (seqs (udiv64BodyStmts spec))
      (fun st =>
        Udiv64Inv spec (iter + 1) st ∧
          st.frame.slots (spec.alloc.nextSlot + 2) = BitVec.ofNat 32 iter) := by
  have hMath := udiv64_step_math hi req.dividendLt req.divisorPos req.divisorLt
  let P := fun st : Flat.State 32 =>
    Udiv64Inv spec iter st ∧ st.frame.slots (spec.alloc.nextSlot + 2) = BitVec.ofNat 32 iter
  have hTick : FlatSpec spec.flatCtx spec.footprint 1 P (seqs [.tick 1]) P :=
    FlatSpec.tick.conseq (fun _ h => ⟨h.1.congr (fun _ _ => rfl) ⟨rfl, rfl⟩, h.2⟩) fun _ h => h
  exact
    ((((hTick.seqs_append (udiv64_shiftR_spec req hMath)).seqs_append
                  (udiv64_shiftXQ_spec req hMath)).seqs_append
              (udiv64_ge_spec req hMath)).seqs_append
          (ys := [_]) (udiv64_sub_spec req hMath)).castCost
      (d₂ := 1) rfl

/-- `udiv64Code` divides 64-bit `(numLo, numHi)` by `(denLo, denHi)` in 64 iterations, charging 64
cost. -/
public theorem udiv64Code_reaches {spec : Udiv64Spec} (req : Udiv64Req spec) :
    ∃ endState, Udiv64Out spec endState := by
  obtain ⟨hCode, hAfter⟩ := Prod.mk.inj (Except.ok.inj req.lowered)
  have hOut := req.outLt
  have hDenLoB := req.opsBelow spec.denLo (by simp)
  have hDenHiB := req.opsBelow spec.denHi (by simp)
  let loopSpec : LoopCountSpec 32 :=
    ⟨spec.flatCtx, spec.footprint, 1, spec.alloc.nextSlot + 2, spec.alloc.nextSlot + 3, 64,
      udiv64BodyStmts spec, Udiv64Inv spec⟩
  have hLoop :
    FlatSpec spec.flatCtx spec.footprint 64
      (fun st => Udiv64Inv spec 0 st ∧ st.frame.slots (spec.alloc.nextSlot + 2) = 0)
      (seqs [loopSpec.stmt])
      (fun st =>
        Udiv64Inv spec 64 st ∧ st.frame.slots (spec.alloc.nextSlot + 2) = BitVec.ofNat 32 64) :=
    (FlatSpec.loopCount (spec := loopSpec)
          ⟨by
            dsimp [loopSpec]
            omega, by simp [loopSpec, Udiv64Spec.footprint], by
            simp [loopSpec, Udiv64Spec.footprint], by
            dsimp [loopSpec]
            decide, fun _ _ k _ _ hk hInv => by
            dsimp only [loopSpec] at hk ⊢
            rcases hk with rfl | rfl <;>
              exact
                hInv.congr (fun _ _ => set_slots_ne (by omega))
                  ⟨operand_eval_set_ge hDenLoB (by omega), operand_eval_set_ge hDenHiB (by omega)⟩,
            fun _ hi => udiv64_body_spec req hi⟩).castCost
      rfl
  obtain ⟨endState, hRun⟩ :=
    ((udiv64_init_spec req).seqs_append hLoop).castCost (d₂ := 64) rfl spec.startState rfl
  have hqLt : spec.dividend / spec.divisor < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) req.dividendLt
  have hrLt : spec.dividend % spec.divisor < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mod_le _ _) req.dividendLt
  refine
    ⟨endState, by
      rw [← hAfter]
      dsimp [udiv64Code, Bind.bind, Pure.pure, freshSlot, addWork]
      omega, by rw [← hAfter], by
      rw [← hCode]
      exact hRun.reach, hRun.frame, by simpa [lo32_ofNat] using hRun.post.1.qlo, by
      simpa [hi32_ofNat hqLt] using hRun.post.1.qhi, by simpa [lo32_ofNat] using hRun.post.1.rlo, by
      simpa [hi32_ofNat hrLt] using hRun.post.1.rhi⟩

end Millipede.Lower.Sim
