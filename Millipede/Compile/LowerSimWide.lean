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
`FlatSpec` proofs into the shared 2-slot wide operation postcondition. `neg64Code_reaches` proves
64-bit two's-complement negation on two 32-bit limbs. `binWideCmpCode_reaches` proves 64-bit
equality and signed or unsigned ordering comparisons. `udiv64Code_reaches` proves 64-iteration
restoring unsigned 64-bit division and remainder via `FlatSpec.loopCount`.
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

/-- Common zero-cost 2-slot wide operation postcondition on 32-bit targets. This is proof-only
evidence. -/
public structure WideOpOut (ctx : Flat.Ctx 32) (slotBound : Nat) (code : Flat.Stmt)
    (dstLo dstHi : Nat) (startState endState : Flat.State 32) (outVal : Nat) : Prop where
  /-- lowered statement reaches `endState` -/
  reach : Reaches ctx code startState endState
  /-- unmodified slots, `dataAddr`, memory, world, and cost are preserved -/
  frame : FramePreserved (Footprint.pair slotBound dstLo dstHi) 0 startState endState
  /-- low destination slot holds `outVal % 2 ^ 32` -/
  dstLoVal : endState.frame.slots dstLo = BitVec.ofNat 32 (outVal % 2 ^ 32)
  /-- high destination slot holds `outVal / 2 ^ 32` -/
  dstHiVal : endState.frame.slots dstHi = BitVec.ofNat 32 (outVal / 2 ^ 32)

/-- Allocator-tracked zero-cost 2-slot wide operation postcondition on 32-bit targets. This is
proof-only evidence. -/
public structure WideAllocOpOut (ctx : Flat.Ctx 32) (alloc after : Alloc) (slotBound : Nat)
    (code : Flat.Stmt) (dstLo dstHi : Nat) (startState endState : Flat.State 32) (outVal : Nat) :
    Prop where
  /-- slot counter does not decrease -/
  nextLe : alloc.nextSlot ≤ after.nextSlot
  /-- work bound is unchanged -/
  workEq : after.work = alloc.work
  /-- execution and limb-value postcondition -/
  op : WideOpOut ctx slotBound code dstLo dstHi startState endState outVal

/-! ## Wide 64-bit negation -/

/-- Parameters for `neg64Code_reaches`. This is data. -/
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
  /-- initial Flat state -/
  startState : Flat.State 32
  /-- unsigned 64-bit input value -/
  inputVal : Nat

/-- Input hypotheses for `neg64Code_reaches`. This is proof-only evidence. -/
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
  srcHiNeDstLo : spec.srcHi ≠ .slot spec.dstLo
  /-- low input operand evaluates to `inputVal % 2 ^ 32` -/
  srcLoVal : spec.srcLo.eval spec.startState.frame = BitVec.ofNat 32 (spec.inputVal % 2 ^ 32)
  /-- high input operand evaluates to `inputVal / 2 ^ 32` -/
  srcHiVal : spec.srcHi.eval spec.startState.frame = BitVec.ofNat 32 (spec.inputVal / 2 ^ 32)
  /-- input value fits in 64 bits -/
  inputLt : spec.inputVal < 2 ^ 64

/-- An operand not equal to `.slot s` contains no slot index equal to `s`. -/
private theorem operand_ne_of_ne_slot {op : Flat.Operand} {s : Nat} (hne : op ≠ .slot s) :
    ∀ m ∈ operandSlots op, m ≠ s := by
  intro m hm eq
  cases hOp : op with
  | imm _ => simp [hOp, operandSlots] at hm
  | slot k =>
    simp only [hOp, operandSlots, List.mem_singleton] at hm
    subst hm eq
    exact hne hOp

/-- `neg64Code` computes the 64-bit two's complement `(2 ^ 64 - x) % 2 ^ 64` into `(dstLo, dstHi)`,
writing only `dstLo`, `dstHi`, and slots at or above `alloc.nextSlot`. -/
public theorem neg64Code_reaches {spec : Neg64Spec} (req : Neg64Req spec) :
    ∃ endState,
      WideAllocOpOut spec.flatCtx spec.alloc spec.after spec.alloc.nextSlot spec.code spec.dstLo
        spec.dstHi spec.startState endState ((2 ^ 64 - spec.inputVal) % 2 ^ 64) := by
  have hLowered := req.lowered
  simp only [neg64Code] at hLowered
  have hBind := freshSlot_bind_ok hLowered
  obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 hBind
  let x := BitVec.ofNat 64 spec.inputVal
  have hloX : spec.srcLo.eval spec.startState.frame = lo32 x := by rw [req.srcLoVal, lo32_ofNat]
  have hhiX : spec.srcHi.eval spec.startState.frame = hi32 x := by
    rw [req.srcHiVal, hi32_ofNat req.inputLt]
  have hPure : isPure spec.code = true := by
    rw [← hCode]
    rfl
  have hWrites :
    ∀ d ∈ pureWrites spec.code,
      (Footprint.pair spec.alloc.nextSlot spec.dstLo spec.dstHi).slots d :=
    fun d hd => by
    rw [← hCode] at hd
    simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
    simp only [Footprint.pair]
    omega
  have hLimbs :=
    limbs_of_pair64 (pair64_neg x) (neg_ofNat64 req.inputLt).symm (Nat.mod_lt _ (by decide))
  have hDstLoLt := req.dstLoLt
  have hDstHiLt := req.dstHiLt
  have hDstNe := req.dstNe
  have hHiNe := operand_ne_of_ne_slot req.srcHiNeDstLo
  refine
    ⟨_, by
      rw [← hAfter]
      simp, by rw [← hAfter],
      ⟨Reaches.of_isPure hPure, FramePreserved.of_isPure hPure hWrites, ?_, ?_⟩⟩
  · rw [← hCode]
    dsimp only [runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_imm,
      operand_eval_set_ge req.srcLoBelow, hloX]
    exact hLimbs.1
  · rw [← hCode]
    dsimp only [runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
      Operand.eval_imm, operand_eval_set_ne hHiNe, operand_eval_set_ge req.srcHiBelow, hloX, hhiX]
    exact hLimbs.2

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

/-- Simulates the equality and inequality branches of `binWideCmpCode`. -/
private theorem binWideCmp_eq_ne {s : BinWideCmpSite} (req : BinWideCmpReq s)
    (hop : s.op = .eq ∨ s.op = .ne)
    (hCode :
      seqs
          [.bin s.alloc.nextSlot (if s.op = .eq then .eq else .ne) s.alo s.blo,
            .bin (s.alloc.nextSlot + 1) (if s.op = .eq then .eq else .ne) s.ahi s.bhi,
            .bin s.dst (if s.op = .eq then .band else .bor) (.slot s.alloc.nextSlot)
              (.slot (s.alloc.nextSlot + 1))] =
        s.code)
    (hAfter : { s.alloc with nextSlot := s.alloc.nextSlot + 3 } = s.after) :
    ∃ st', BinWideCmpPost s.ctx s.alloc s.after s.code s.dst s.st s.val st' := by
  have hBool := cmp_result_bool req (hop.imp id .inl)
  have hPure : isPure s.code = true := by
    rw [← hCode]
    rfl
  have hWrites : ∀ d ∈ pureWrites s.code, (Footprint.slot s.alloc.nextSlot s.dst).slots d :=
    fun d hd => by
    rw [← hCode] at hd
    simp [pureWrites, seqs, Footprint.slot] at hd ⊢
    rcases hd with rfl | rfl | rfl <;> omega
  have hAlo : s.alo.eval s.st.frame = lo32 (BitVec.ofNat 64 s.lhs) := by rw [req.halo, lo32_ofNat]
  have hBlo : s.blo.eval s.st.frame = lo32 (BitVec.ofNat 64 s.rhs) := by rw [req.hblo, lo32_ofNat]
  have hAhi : s.ahi.eval s.st.frame = hi32 (BitVec.ofNat 64 s.lhs) := by
    rw [req.hahi, hi32_ofNat req.lhsLt]
  have hBhi : s.bhi.eval s.st.frame = hi32 (BitVec.ofNat 64 s.rhs) := by
    rw [req.hbhi, hi32_ofNat req.rhsLt]
  refine
    ⟨_, by
      rw [← hAfter]
      dsimp only
      omega, by rw [← hAfter], Reaches.of_isPure hPure, FramePreserved.of_isPure hPure hWrites,
      hBool.1, hBool.2, ?_⟩
  rw [← hCode, ← cmp_val_eq_lo32 req hBool.2]
  simp (disch := omega) only [runPure, seqs, set_slots_self, set_slots_ne, Operand.eval_slot,
    operand_eval_set_ge req.ahiBelow, operand_eval_set_ge req.bhiBelow, hAlo, hBlo, hAhi, hBhi]
  rcases hop with hOp | hOp <;> rcases req.tyWide with hTy | hTy <;>
    simp only [hOp, ↓reduceIte, reduceCtorEq, binOpOf]
  · exact pair64_cmp_eq (BitVec.ofNat 64 s.lhs) (BitVec.ofNat 64 s.rhs)
  · exact pair64_cmp_eq (BitVec.ofNat 64 s.lhs) (BitVec.ofNat 64 s.rhs)
  · exact pair64_cmp_ne (BitVec.ofNat 64 s.lhs) (BitVec.ofNat 64 s.rhs)
  · exact pair64_cmp_ne (BitVec.ofNat 64 s.lhs) (BitVec.ofNat 64 s.rhs)

/-- Simulates the `<` and `≤` branches of `binWideCmpCode`. -/
private theorem binWideCmp_lt_le {s : BinWideCmpSite} (req : BinWideCmpReq s)
    (hop : s.op = .lt ∨ s.op = .le)
    (hCode :
      seqs
          [.bin s.alloc.nextSlot (if s.ty.signed then .slt else .ult) s.ahi s.bhi,
            .bin (s.alloc.nextSlot + 1) .eq s.ahi s.bhi,
            .bin (s.alloc.nextSlot + 2) (if s.op = .lt then .ult else .ule) s.alo s.blo,
            .bin (s.alloc.nextSlot + 1) .band (.slot (s.alloc.nextSlot + 1))
              (.slot (s.alloc.nextSlot + 2)),
            .bin s.dst .bor (.slot s.alloc.nextSlot) (.slot (s.alloc.nextSlot + 1))] =
        s.code)
    (hAfter : { s.alloc with nextSlot := s.alloc.nextSlot + 3 } = s.after) :
    ∃ st', BinWideCmpPost s.ctx s.alloc s.after s.code s.dst s.st s.val st' := by
  have hBool := cmp_result_bool req (.inr (.inr hop))
  have hPure : isPure s.code = true := by
    rw [← hCode]
    rfl
  have hWrites : ∀ d ∈ pureWrites s.code, (Footprint.slot s.alloc.nextSlot s.dst).slots d :=
    fun d hd => by
    rw [← hCode] at hd
    simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
    simp only [Footprint.slot]
    omega
  have hAlo : s.alo.eval s.st.frame = lo32 (BitVec.ofNat 64 s.lhs) := by rw [req.halo, lo32_ofNat]
  have hBlo : s.blo.eval s.st.frame = lo32 (BitVec.ofNat 64 s.rhs) := by rw [req.hblo, lo32_ofNat]
  have hAhi : s.ahi.eval s.st.frame = hi32 (BitVec.ofNat 64 s.lhs) := by
    rw [req.hahi, hi32_ofNat req.lhsLt]
  have hBhi : s.bhi.eval s.st.frame = hi32 (BitVec.ofNat 64 s.rhs) := by
    rw [req.hbhi, hi32_ofNat req.rhsLt]
  refine
    ⟨_, by
      rw [← hAfter]
      dsimp only
      omega, by rw [← hAfter], Reaches.of_isPure hPure, FramePreserved.of_isPure hPure hWrites,
      hBool.1, hBool.2, ?_⟩
  rw [← hCode, ← cmp_val_eq_lo32 req hBool.2]
  dsimp only [runPure, seqs]
  simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
    operand_eval_set_ge req.aloBelow, operand_eval_set_ge req.ahiBelow,
    operand_eval_set_ge req.bloBelow, operand_eval_set_ge req.bhiBelow, hAlo, hBlo, hAhi, hBhi]
  rcases hop with hOp | hOp <;> rcases req.tyWide with hTy | hTy <;>
    simp only [hOp, hTy, Scalar.signed, Bool.false_eq_true, reduceCtorEq, ↓reduceIte, binOpOf,
      Flat.BinOp.eval]
  · exact pair64_cmp_ult (BitVec.ofNat 64 s.lhs) (BitVec.ofNat 64 s.rhs)
  · exact pair64_cmp_slt (BitVec.ofNat 64 s.lhs) (BitVec.ofNat 64 s.rhs)
  · exact pair64_cmp_ule (BitVec.ofNat 64 s.lhs) (BitVec.ofNat 64 s.rhs)
  · exact pair64_cmp_sle (BitVec.ofNat 64 s.lhs) (BitVec.ofNat 64 s.rhs)

/-- `binWideCmpCode` computes a 64-bit comparison into slot `s.dst`, writing only `s.dst` and
slots at or above `s.alloc.nextSlot`. -/
public theorem binWideCmpCode_reaches (s : BinWideCmpSite) (req : BinWideCmpReq s) :
    ∃ st', BinWideCmpPost s.ctx s.alloc s.after s.code s.dst s.st s.val st' := by
  have lowered := req.lowered
  simp only [binWideCmpCode] at lowered
  have h1 := freshSlot_bind_ok lowered
  have h2 := freshSlot_bind_ok h1
  have rest := freshSlot_bind_ok h2
  cases hop : s.op
  case eq =>
    rw [hop] at rest
    obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 rest
    exact
      binWideCmp_eq_ne req (.inl hop) (by simpa [hop, Nat.add_assoc] using hCode)
        (by simpa [Nat.add_assoc] using hAfter)
  case ne =>
    rw [hop] at rest
    obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 rest
    exact
      binWideCmp_eq_ne req (.inr hop) (by simpa [hop, Nat.add_assoc] using hCode)
        (by simpa [Nat.add_assoc] using hAfter)
  case lt =>
    rw [hop] at rest
    obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 rest
    exact
      binWideCmp_lt_le req (.inl hop) (by simpa [hop, Nat.add_assoc] using hCode)
        (by simpa [Nat.add_assoc] using hAfter)
  case le =>
    rw [hop] at rest
    obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 rest
    exact
      binWideCmp_lt_le req (.inr hop) (by simpa [hop, Nat.add_assoc] using hCode)
        (by simpa [Nat.add_assoc] using hAfter)
  all_goals
    rw [hop] at rest
    simp only [M.refuse_ok] at rest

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
  have h1 :
    (BitVec.ofNat 64 x <<< k).toNat / 2 ^ 63 = 0 ∨
      (BitVec.ofNat 64 x <<< k).toNat / 2 ^ 63 = 1 := by
    omega
  have h2 : (x / 2 ^ (63 - k)) % 2 = 0 ∨ (x / 2 ^ (63 - k)) % 2 = 1 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · rw [h1, h2]
  · rw [h1, h2] at hBit
    cases hBit
  · rw [h1, h2] at hBit
    cases hBit
  · rw [h1, h2]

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
  have h64 : 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) := by rw [← Nat.pow_add, show k + (64 - k) = 64 by omega]
  have hdiv : x / 2 ^ (64 - k) < 2 ^ k := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega)), ← h64]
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
    rw [show 64 - (k + 1) = 63 - k by omega]
    have hdiv2 : x / 2 ^ (64 - k) = (x / 2 ^ (63 - k)) / 2 := by
      rw [h1, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    rw [hdiv2, Nat.div_add_mod]
  have h2r :
    2 * (x / 2 ^ (64 - k)) + x / 2 ^ (63 - k) % 2 =
      (2 * (x / 2 ^ (64 - k) / y)) * y + (2 * (x / 2 ^ (64 - k) % y) + x / 2 ^ (63 - k) % 2) := by
    have hd := Nat.div_add_mod (x / 2 ^ (64 - k)) y
    rw [← Nat.add_assoc, Nat.mul_assoc, Nat.mul_comm _ y, ← Nat.mul_add, hd]
  refine
    ⟨by omega, by omega, by
      rw [htop]
      omega, ?_, ?_⟩
  · dsimp only
    rw [htop, hstepEq, h2r, Nat.mul_add_mod_self_right]
    by_cases hle : y ≤ 2 * (x / 2 ^ (64 - k) % y) + x / 2 ^ (63 - k) % 2
    · rw [ite_eq_left hle]
      have hsub :
        2 * (x / 2 ^ (64 - k) % y) + x / 2 ^ (63 - k) % 2 =
          y * 1 + (2 * (x / 2 ^ (64 - k) % y) + x / 2 ^ (63 - k) % 2 - y) := by
        omega
      have hmod := congrArg (· % y) hsub
      rw [Nat.mul_add_mod_self_left,
        Nat.mod_eq_of_lt
          (show 2 * (x / 2 ^ (64 - k) % y) + x / 2 ^ (63 - k) % 2 - y < y by omega)] at hmod
      exact hmod.symm
    · rw [ite_eq_right hle]
      exact (Nat.mod_eq_of_lt (by omega)).symm
  · dsimp only
    rw [htop, hstepEq, h2r, Nat.mul_comm (_ * _) y, Nat.mul_add_div hy]
    by_cases hle : y ≤ 2 * (x / 2 ^ (64 - k) % y) + x / 2 ^ (63 - k) % 2
    · rw [ite_eq_left hle]
      have hdiv1 : (2 * (x / 2 ^ (64 - k) % y) + x / 2 ^ (63 - k) % 2) / y = 1 := by
        rw [Nat.div_eq_iff (by omega)]
        omega
      omega
    · rw [ite_eq_right hle]
      have hdiv0 : (2 * (x / 2 ^ (64 - k) % y) + x / 2 ^ (63 - k) % 2) / y = 0 :=
        Nat.div_eq_of_lt (by omega)
      omega

/-- Parameters for `udiv64Code_reaches`. This is data. -/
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
  /-- low quotient destination slot -/
  quotLo : Nat
  /-- high quotient destination slot -/
  quotHi : Nat
  /-- low remainder destination slot -/
  remLo : Nat
  /-- high remainder destination slot -/
  remHi : Nat
  /-- initial Flat state -/
  startState : Flat.State 32
  /-- unsigned 64-bit dividend -/
  dividend : Nat
  /-- unsigned 64-bit divisor -/
  divisor : Nat

/-- Write-footprint of `udiv64Code`: the four output slots plus fresh temporaries. -/
@[expose]
public def Udiv64Spec.footprint (spec : Udiv64Spec) : Footprint :=
  ⟨fun k =>
    k = spec.quotLo ∨ k = spec.quotHi ∨ k = spec.remLo ∨ k = spec.remHi ∨ spec.alloc.nextSlot ≤ k,
    false⟩

/-- Input hypotheses for `udiv64Code_reaches`. This is proof-only evidence. -/
public structure Udiv64Req (spec : Udiv64Spec) : Prop where
  /-- `udiv64Code` lowered to `spec.code` and `spec.after` -/
  lowered :
    udiv64Code spec.numLo spec.numHi spec.denLo spec.denHi spec.quotLo spec.quotHi spec.remLo
        spec.remHi spec.alloc =
      .ok (spec.code, spec.after)
  /-- low quotient slot is allocated -/
  quotLoLt : spec.quotLo < spec.alloc.nextSlot
  /-- high quotient slot is allocated -/
  quotHiLt : spec.quotHi < spec.alloc.nextSlot
  /-- low remainder slot is allocated -/
  remLoLt : spec.remLo < spec.alloc.nextSlot
  /-- high remainder slot is allocated -/
  remHiLt : spec.remHi < spec.alloc.nextSlot
  /-- quotient slots are distinct -/
  quotNe : spec.quotLo ≠ spec.quotHi
  /-- remainder slots are distinct -/
  remNe : spec.remLo ≠ spec.remHi
  /-- low quotient and low remainder slots are distinct -/
  qrLoLo : spec.quotLo ≠ spec.remLo
  /-- low quotient and high remainder slots are distinct -/
  qrLoHi : spec.quotLo ≠ spec.remHi
  /-- high quotient and low remainder slots are distinct -/
  qrHiLo : spec.quotHi ≠ spec.remLo
  /-- high quotient and high remainder slots are distinct -/
  qrHiHi : spec.quotHi ≠ spec.remHi
  /-- low quotient slot is disjoint from all input operands -/
  quotLoNot : NotInWideOps spec.quotLo spec.numLo spec.numHi spec.denLo spec.denHi
  /-- high quotient slot is disjoint from all input operands -/
  quotHiNot : NotInWideOps spec.quotHi spec.numLo spec.numHi spec.denLo spec.denHi
  /-- low remainder slot is disjoint from all input operands -/
  remLoNot : NotInWideOps spec.remLo spec.numLo spec.numHi spec.denLo spec.denHi
  /-- high remainder slot is disjoint from all input operands -/
  remHiNot : NotInWideOps spec.remHi spec.numLo spec.numHi spec.denLo spec.denHi
  /-- low dividend operand slots are allocated -/
  numLoBelow : ∀ m ∈ operandSlots spec.numLo, m < spec.alloc.nextSlot
  /-- high dividend operand slots are allocated -/
  numHiBelow : ∀ m ∈ operandSlots spec.numHi, m < spec.alloc.nextSlot
  /-- low divisor operand slots are allocated -/
  denLoBelow : ∀ m ∈ operandSlots spec.denLo, m < spec.alloc.nextSlot
  /-- high divisor operand slots are allocated -/
  denHiBelow : ∀ m ∈ operandSlots spec.denHi, m < spec.alloc.nextSlot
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
    endState.frame.slots spec.quotLo = BitVec.ofNat 32 ((spec.dividend / spec.divisor) % 2 ^ 32)
  /-- high quotient slot holds `(dividend / divisor) / 2 ^ 32` -/
  quotHiVal :
    endState.frame.slots spec.quotHi = BitVec.ofNat 32 ((spec.dividend / spec.divisor) / 2 ^ 32)
  /-- low remainder slot holds `(dividend % divisor) % 2 ^ 32` -/
  remLoVal :
    endState.frame.slots spec.remLo = BitVec.ofNat 32 ((spec.dividend % spec.divisor) % 2 ^ 32)
  /-- high remainder slot holds `(dividend % divisor) / 2 ^ 32` -/
  remHiVal :
    endState.frame.slots spec.remHi = BitVec.ofNat 32 ((spec.dividend % spec.divisor) / 2 ^ 32)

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
  qlo : cur.frame.slots spec.quotLo = lo32 (BitVec.ofNat 64 quotVal)
  /-- quotient high word -/
  qhi : cur.frame.slots spec.quotHi = hi32 (BitVec.ofNat 64 quotVal)
  /-- remainder low word -/
  rlo : cur.frame.slots spec.remLo = lo32 (BitVec.ofNat 64 remVal)
  /-- remainder high word -/
  rhi : cur.frame.slots spec.remHi = hi32 (BitVec.ofNat 64 remVal)
  /-- low divisor operand holds `lo32 divisor` -/
  denLo : spec.denLo.eval cur.frame = lo32 (BitVec.ofNat 64 spec.divisor)
  /-- high divisor operand holds `hi32 divisor` -/
  denHi : spec.denHi.eval cur.frame = hi32 (BitVec.ofNat 64 spec.divisor)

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
    .mov spec.quotLo (.imm 0), .mov spec.quotHi (.imm 0), .mov spec.remLo (.imm 0),
    .mov spec.remHi (.imm 0), .mov (spec.alloc.nextSlot + 2) (.imm 0)]

/-- Remainder-shift statements (extracting `topX` and shifting `(remLo, remHi)`). -/
private def udiv64ShiftRStmts (spec : Udiv64Spec) : List Flat.Stmt :=
  [.bin (spec.alloc.nextSlot + 4) .shr (.slot (spec.alloc.nextSlot + 1)) (.imm 31),
    .bin spec.remHi .shl (.slot spec.remHi) (.imm 1),
    .bin (spec.alloc.nextSlot + 5) .shr (.slot spec.remLo) (.imm 31),
    .bin spec.remHi .bor (.slot spec.remHi) (.slot (spec.alloc.nextSlot + 5)),
    .bin spec.remLo .shl (.slot spec.remLo) (.imm 1),
    .bin spec.remLo .bor (.slot spec.remLo) (.slot (spec.alloc.nextSlot + 4))]

/-- Dividend- and quotient-shift statements. -/
private def udiv64ShiftXQStmts (spec : Udiv64Spec) : List Flat.Stmt :=
  [.bin (spec.alloc.nextSlot + 5) .shr (.slot spec.alloc.nextSlot) (.imm 31),
    .bin (spec.alloc.nextSlot + 1) .shl (.slot (spec.alloc.nextSlot + 1)) (.imm 1),
    .bin (spec.alloc.nextSlot + 1) .bor (.slot (spec.alloc.nextSlot + 1))
      (.slot (spec.alloc.nextSlot + 5)),
    .bin spec.alloc.nextSlot .shl (.slot spec.alloc.nextSlot) (.imm 1),
    .bin (spec.alloc.nextSlot + 5) .shr (.slot spec.quotLo) (.imm 31),
    .bin spec.quotHi .shl (.slot spec.quotHi) (.imm 1),
    .bin spec.quotHi .bor (.slot spec.quotHi) (.slot (spec.alloc.nextSlot + 5)),
    .bin spec.quotLo .shl (.slot spec.quotLo) (.imm 1)]

/-- Comparison statements testing `divisor ≤ r'`. -/
private def udiv64GeStmts (spec : Udiv64Spec) : List Flat.Stmt :=
  [.bin (spec.alloc.nextSlot + 7) .ult spec.denHi (.slot spec.remHi),
    .bin (spec.alloc.nextSlot + 8) .eq spec.denHi (.slot spec.remHi),
    .bin (spec.alloc.nextSlot + 9) .ule spec.denLo (.slot spec.remLo),
    .bin (spec.alloc.nextSlot + 6) .band (.slot (spec.alloc.nextSlot + 8))
      (.slot (spec.alloc.nextSlot + 9)),
    .bin (spec.alloc.nextSlot + 7) .bor (.slot (spec.alloc.nextSlot + 7))
      (.slot (spec.alloc.nextSlot + 6))]

/-- Conditional subtraction block inside the division loop. -/
private def udiv64SubCode (spec : Udiv64Spec) : Flat.Stmt :=
  seqs
    [.bin (spec.alloc.nextSlot + 10) .ult (.slot spec.remLo) spec.denLo,
      .bin spec.remLo .sub (.slot spec.remLo) spec.denLo,
      .bin spec.remHi .sub (.slot spec.remHi) spec.denHi,
      .bin spec.remHi .sub (.slot spec.remHi) (.slot (spec.alloc.nextSlot + 10)),
      .bin spec.quotLo .bor (.slot spec.quotLo) (.imm 1)]

/-- Divisor operands are disjoint from `spec.footprint`. -/
private theorem udiv64_den_disj {spec : Udiv64Spec} (req : Udiv64Req spec) :
    (∀ m ∈ operandSlots spec.denLo, ¬spec.footprint.slots m) ∧
      (∀ m ∈ operandSlots spec.denHi, ¬spec.footprint.slots m) := by
  refine ⟨fun m hm hMod => ?_, fun m hm hMod => ?_⟩
  · have hLt := req.denLoBelow m hm
    rcases hMod with rfl | rfl | rfl | rfl | hGe
    · exact req.quotLoNot.blo hm
    · exact req.quotHiNot.blo hm
    · exact req.remLoNot.blo hm
    · exact req.remHiNot.blo hm
    · omega
  · have hLt := req.denHiBelow m hm
    rcases hMod with rfl | rfl | rfl | rfl | hGe
    · exact req.quotLoNot.bhi hm
    · exact req.quotHiNot.bhi hm
    · exact req.remLoNot.bhi hm
    · exact req.remHiNot.bhi hm
    · omega

/-- Hoare spec for `udiv64InitStmts`, establishing `Udiv64Inv spec 0` and `cnt = 0`. -/
private theorem udiv64_init_spec {spec : Udiv64Spec} (req : Udiv64Req spec) :
    FlatSpec spec.flatCtx spec.footprint 0 (fun st => st = spec.startState)
      (seqs (udiv64InitStmts spec))
      (fun st => Udiv64Inv spec 0 st ∧ st.frame.slots (spec.alloc.nextSlot + 2) = 0) := by
  have hWrites : ∀ d ∈ pureWrites (seqs (udiv64InitStmts spec)), spec.footprint.slots d :=
    fun d hd => by
    simp only [udiv64InitStmts, pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
    simp only [Udiv64Spec.footprint]
    omega
  have hqLo := req.quotLoLt
  have hqHi := req.quotHiLt
  have hrLo := req.remLoLt
  have hrHi := req.remHiLt
  have hZero : spec.dividend / 2 ^ 64 = 0 := Nat.div_eq_of_lt req.dividendLt
  have hDenDisj := udiv64_den_disj req
  refine FlatSpec.of_isPure rfl hWrites fun st hEq => ?_
  subst hEq
  have hFp := FramePreserved.of_isPure (st := spec.startState) rfl hWrites
  refine
    ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, (hFp.eval_eq hDenDisj.1).trans (by rw [req.denLoVal, lo32_ofNat]),
        (hFp.eval_eq hDenDisj.2).trans (by rw [req.denHiVal, hi32_ofNat req.divisorLt])⟩,
      by simp [udiv64InitStmts, runPure, seqs]⟩
  · dsimp only [udiv64InitStmts, runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, req.numLoVal,
      BitVec.shiftLeft_zero, lo32_ofNat]
  · dsimp only [udiv64InitStmts, runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte,
      operand_eval_set_ge req.numHiBelow, req.numHiVal, BitVec.shiftLeft_zero,
      hi32_ofNat req.dividendLt]
  · dsimp only [udiv64InitStmts, runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, req.qrLoLo, req.qrLoHi,
      req.quotNe, hZero, Nat.zero_div]
    rfl
  · dsimp only [udiv64InitStmts, runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, req.qrHiLo, req.qrHiHi,
      hZero, Nat.zero_div]
    rfl
  · dsimp only [udiv64InitStmts, runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, req.remNe, hZero,
      Nat.zero_mod]
    rfl
  · dsimp only [udiv64InitStmts, runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, hZero, Nat.zero_mod]
    rfl

/-- Hoare spec for shifting `(remLo, remHi)` left by 1 with incoming bit `topX`. -/
private theorem udiv64_shiftR_spec {spec : Udiv64Spec} {iter : Nat} (req : Udiv64Req spec)
    (hMath : Udiv64StepMath spec.dividend spec.divisor iter) :
    let rNext :=
      2 * ((spec.dividend / 2 ^ (64 - iter)) % spec.divisor) +
        (BitVec.ofNat 64 spec.dividend <<< iter).toNat / 2 ^ 63
    FlatSpec spec.flatCtx spec.footprint 0
      (fun st =>
        Udiv64Inv spec iter st ∧ st.frame.slots (spec.alloc.nextSlot + 2) = BitVec.ofNat 32 iter)
      (seqs (udiv64ShiftRStmts spec))
      (fun st =>
        Udiv64Regs spec iter ((spec.dividend / 2 ^ (64 - iter)) / spec.divisor) rNext st ∧
          st.frame.slots (spec.alloc.nextSlot + 2) = BitVec.ofNat 32 iter) := by
  let fpR : Footprint :=
    ⟨fun k =>
      k = spec.remLo ∨ k = spec.remHi ∨ k = spec.alloc.nextSlot + 4 ∨ k = spec.alloc.nextSlot + 5,
      false⟩
  have hWrites : ∀ d ∈ pureWrites (seqs (udiv64ShiftRStmts spec)), fpR.slots d := fun d hd => by
    simp only [udiv64ShiftRStmts, pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
    simp only [fpR]
    omega
  have hrLo := req.remLoLt
  have hrHi := req.remHiLt
  have hqLo := req.quotLoLt
  have hqHi := req.quotHiLt
  have hTopLt : (BitVec.ofNat 64 spec.dividend <<< iter).toNat / 2 ^ 63 < 2 := by
    have := (BitVec.ofNat 64 spec.dividend <<< iter).isLt
    omega
  have hPair :=
    (pair64_shl1_or (BitVec.ofNat 64 ((spec.dividend / 2 ^ (64 - iter)) % spec.divisor))
          hTopLt).trans
      (shl1_or_ofNat64 hMath.remLt63 hTopLt)
  have hDenDisj := udiv64_den_disj req
  have hLe : fpR.Le spec.footprint :=
    ⟨fun k hk => by
      simp only [fpR, Udiv64Spec.footprint] at hk ⊢
      omega, id⟩
  have hNotQLo : ¬fpR.slots spec.quotLo := fun h => by
    rcases h with h | h | h | h
    · exact req.qrLoLo h
    · exact req.qrLoHi h
    · omega
    · omega
  have hNotQHi : ¬fpR.slots spec.quotHi := fun h => by
    rcases h with h | h | h | h
    · exact req.qrHiLo h
    · exact req.qrHiHi h
    · omega
    · omega
  have hKeepR : ∀ k, spec.alloc.nextSlot ≤ k → k < spec.alloc.nextSlot + 4 → ¬fpR.slots k := by
    intro k _ _ h
    simp only [fpR] at h
    omega
  refine (FlatSpec.of_isPure (fp := fpR) rfl hWrites fun st hPre => ?_).weaken hLe
  have hInv := hPre.1
  have hFp := FramePreserved.of_isPure (fp := fpR) (st := st) rfl hWrites
  refine
    ⟨⟨(hFp.slots _ (hKeepR _ (Nat.le_refl _) (by omega))).trans hInv.xlo,
        (hFp.slots _ (hKeepR _ (by omega) (by omega))).trans hInv.xhi,
        (hFp.slots _ hNotQLo).trans hInv.qlo, (hFp.slots _ hNotQHi).trans hInv.qhi, ?_, ?_,
        ((hFp.mono hLe rfl).eval_eq hDenDisj.1).trans hInv.denLo,
        ((hFp.mono hLe rfl).eval_eq hDenDisj.2).trans hInv.denHi⟩,
      (hFp.slots _ (hKeepR _ (by omega) (by omega))).trans hPre.2⟩
  · dsimp only [udiv64ShiftRStmts, runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
      Operand.eval_imm, req.remNe, hInv.rlo, hInv.xhi, Flat.BinOp.eval]
    change (lo32 _ <<< 1 ||| hi32 _ >>> 31) = _
    rw [hi32_shr31, ← hPair, lo32_pair64]
  · dsimp only [udiv64ShiftRStmts, runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
      Operand.eval_imm, req.remNe, req.remNe.symm, hInv.rlo, hInv.rhi, Flat.BinOp.eval]
    change (hi32 _ <<< 1 ||| lo32 _ >>> 31) = _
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
      k = spec.quotLo ∨
        k = spec.quotHi ∨
        k = spec.alloc.nextSlot ∨ k = spec.alloc.nextSlot + 1 ∨ k = spec.alloc.nextSlot + 5,
      false⟩
  have hWrites : ∀ d ∈ pureWrites (seqs (udiv64ShiftXQStmts spec)), fpXQ.slots d := fun d hd => by
    simp only [udiv64ShiftXQStmts, pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
    simp only [fpXQ]
    omega
  have hqLo := req.quotLoLt
  have hqHi := req.quotHiLt
  have hrLo := req.remLoLt
  have hrHi := req.remHiLt
  have hPairs := udiv64_shiftXQ_pairs hMath
  have hDenDisj := udiv64_den_disj req
  have hLe : fpXQ.Le spec.footprint :=
    ⟨fun k hk => by
      simp only [fpXQ, Udiv64Spec.footprint] at hk ⊢
      omega, id⟩
  have hKeepXQ :
    ∀ k, k = spec.remLo ∨ k = spec.remHi ∨ k = spec.alloc.nextSlot + 2 → ¬fpXQ.slots k := by
    have := req.qrLoLo.symm
    have := req.qrHiLo.symm
    have := req.qrLoHi.symm
    have := req.qrHiHi.symm
    intro k hk hMod
    simp only [fpXQ] at hMod
    omega
  refine (FlatSpec.of_isPure (fp := fpXQ) rfl hWrites fun st hPre => ?_).weaken hLe
  have hRegs := hPre.1
  have hFp := FramePreserved.of_isPure (fp := fpXQ) (st := st) rfl hWrites
  refine
    ⟨⟨?_, ?_, ?_, ?_, (hFp.slots _ (hKeepXQ _ (.inl rfl))).trans hRegs.rlo,
        (hFp.slots _ (hKeepXQ _ (.inr (.inl rfl)))).trans hRegs.rhi,
        ((hFp.mono hLe rfl).eval_eq hDenDisj.1).trans hRegs.denLo,
        ((hFp.mono hLe rfl).eval_eq hDenDisj.2).trans hRegs.denHi⟩,
      (hFp.slots _ (hKeepXQ _ (.inr (.inr rfl)))).trans hPre.2⟩
  · dsimp only [udiv64ShiftXQStmts, runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
      Operand.eval_imm, hRegs.xlo, Flat.BinOp.eval]
    change lo32 _ <<< 1 = _
    rw [← hPairs.1, lo32_pair64]
  · dsimp only [udiv64ShiftXQStmts, runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
      Operand.eval_imm, hRegs.xlo, hRegs.xhi, Flat.BinOp.eval]
    change (hi32 _ <<< 1 ||| lo32 _ >>> 31) = _
    rw [← hPairs.1, hi32_pair64]
  · dsimp only [udiv64ShiftXQStmts, runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
      Operand.eval_imm, req.quotNe, hRegs.qlo, Flat.BinOp.eval]
    change lo32 _ <<< 1 = _
    rw [← hPairs.2, lo32_pair64]
  · dsimp only [udiv64ShiftXQStmts, runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
      Operand.eval_imm, req.quotNe, req.quotNe.symm, hRegs.qlo, hRegs.qhi, Flat.BinOp.eval]
    change (hi32 _ <<< 1 ||| lo32 _ >>> 31) = _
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

/-- Preserves `Udiv64Shifted` and the loop counter across steps writing only slots `≥ nextSlot + 6`. -/
private theorem udiv64_preserve_ge {spec : Udiv64Spec} {iter : Nat} (req : Udiv64Req spec)
    {st st' : Flat.State 32}
    (hFp : FramePreserved ⟨fun k => spec.alloc.nextSlot + 6 ≤ k, false⟩ 0 st st')
    (h :
      Udiv64Shifted spec iter st ∧
        st.frame.slots (spec.alloc.nextSlot + 2) = BitVec.ofNat 32 iter) :
    Udiv64Shifted spec iter st' ∧
      st'.frame.slots (spec.alloc.nextSlot + 2) = BitVec.ofNat 32 iter := by
  have hrLo := req.remLoLt
  have hrHi := req.remHiLt
  have hqLo := req.quotLoLt
  have hqHi := req.quotHiLt
  have hKeep : ∀ k < spec.alloc.nextSlot + 6, ¬(spec.alloc.nextSlot + 6 ≤ k) := fun _ hk =>
    Nat.not_le.2 hk
  exact
    ⟨⟨(hFp.slots _ (hKeep _ (by omega))).trans h.1.xlo,
        (hFp.slots _ (hKeep _ (by omega))).trans h.1.xhi,
        (hFp.slots _ (hKeep _ (by omega))).trans h.1.qlo,
        (hFp.slots _ (hKeep _ (by omega))).trans h.1.qhi,
        (hFp.slots _ (hKeep _ (by omega))).trans h.1.rlo,
        (hFp.slots _ (hKeep _ (by omega))).trans h.1.rhi,
        (hFp.eval_eq fun m hm => hKeep m (Nat.lt_trans (req.denLoBelow m hm) (by omega))).trans
          h.1.denLo,
        (hFp.eval_eq fun m hm => hKeep m (Nat.lt_trans (req.denHiBelow m hm) (by omega))).trans
          h.1.denHi⟩,
      (hFp.slots _ (hKeep _ (by omega))).trans h.2⟩

/-- Hoare spec for evaluating `divisor ≤ r'` into `spec.alloc.nextSlot + 7`. -/
private theorem udiv64_ge_spec {spec : Udiv64Spec} {iter : Nat} (req : Udiv64Req spec)
    (hMath : Udiv64StepMath spec.dividend spec.divisor iter) :
    FlatSpec spec.flatCtx spec.footprint 0
      (fun st =>
        Udiv64Shifted spec iter st ∧
          st.frame.slots (spec.alloc.nextSlot + 2) = BitVec.ofNat 32 iter)
      (seqs (udiv64GeStmts spec)) (Udiv64IterState spec iter) := by
  let fpGe : Footprint := ⟨fun k => spec.alloc.nextSlot + 6 ≤ k, false⟩
  have hrLo := req.remLoLt
  have hrHi := req.remHiLt
  have hWrites : ∀ d ∈ pureWrites (seqs (udiv64GeStmts spec)), fpGe.slots d := fun d hd => by
    simp only [udiv64GeStmts, pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
    simp only [fpGe]
    omega
  have hCore :
    FlatSpec spec.flatCtx fpGe 0 (fun st => Udiv64Shifted spec iter st) (seqs (udiv64GeStmts spec))
      (fun st =>
        st.frame.slots (spec.alloc.nextSlot + 7) =
          if
              spec.divisor ≤
                2 * ((spec.dividend / 2 ^ (64 - iter)) % spec.divisor) +
                  (BitVec.ofNat 64 spec.dividend <<< iter).toNat / 2 ^ 63 then
            1#32
          else 0#32) := by
    refine FlatSpec.of_isPure rfl hWrites fun st hSh => ?_
    dsimp only [udiv64GeStmts, runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
      operand_eval_set_ge req.denHiBelow, operand_eval_set_ge req.denLoBelow, hSh.denLo, hSh.denHi,
      hSh.rlo, hSh.rhi, Flat.BinOp.eval]
    change
      (Flat.BinOp.ult.eval (hi32 _) (hi32 _) |||
          (Flat.BinOp.eq.eval (hi32 _) (hi32 _) &&& Flat.BinOp.ule.eval (lo32 _) (lo32 _))) =
        _
    rw [pair64_cmp_ule]
    simp only [Flat.BinOp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt req.divisorLt,
      Nat.mod_eq_of_lt hMath.remShiftLt64]
    split <;> rfl
  exact
    ((hCore.frame (R := fun st =>
              Udiv64Shifted spec iter st ∧
                st.frame.slots (spec.alloc.nextSlot + 2) = BitVec.ofNat 32 iter)
              fun _ _ => udiv64_preserve_ge req).weaken
          (fp₂ := spec.footprint)
          ⟨fun k hk => by
            simp only [fpGe, Udiv64Spec.footprint] at hk ⊢
            omega, id⟩).conseq
      (fun _ h => ⟨h.1, h⟩) (fun _ h => ⟨h.2.1, h.2.2, h.1⟩)

/-- Pair-level subtraction and quotient-bit identities when `divisor ≤ rNext`. -/
private theorem udiv64_sub_pairs {dividend divisor iter : Nat}
    (hMath : Udiv64StepMath dividend divisor iter)
    (hle :
      divisor ≤
        2 * ((dividend / 2 ^ (64 - iter)) % divisor) +
          (BitVec.ofNat 64 dividend <<< iter).toNat / 2 ^ 63) :
    let rNext :=
      2 * ((dividend / 2 ^ (64 - iter)) % divisor) +
        (BitVec.ofNat 64 dividend <<< iter).toNat / 2 ^ 63
    pair64 (lo32 (BitVec.ofNat 64 rNext) - lo32 (BitVec.ofNat 64 divisor))
          (hi32 (BitVec.ofNat 64 rNext) - hi32 (BitVec.ofNat 64 divisor) -
            borrow32 (lo32 (BitVec.ofNat 64 rNext)) (lo32 (BitVec.ofNat 64 divisor))) =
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
    let rNext :=
      2 * ((spec.dividend / 2 ^ (64 - iter)) % spec.divisor) +
        (BitVec.ofNat 64 spec.dividend <<< iter).toNat / 2 ^ 63
    FlatSpec spec.flatCtx spec.footprint 0
      (fun st => Udiv64IterState spec iter st ∧ spec.divisor ≤ rNext) (udiv64SubCode spec)
      (fun st =>
        Udiv64Inv spec (iter + 1) st ∧
          st.frame.slots (spec.alloc.nextSlot + 2) = BitVec.ofNat 32 iter) := by
  let fpSub : Footprint :=
    ⟨fun k => k = spec.remLo ∨ k = spec.remHi ∨ k = spec.quotLo ∨ k = spec.alloc.nextSlot + 10,
      false⟩
  have hWrites : ∀ d ∈ pureWrites (udiv64SubCode spec), fpSub.slots d := fun d hd => by
    simp only [udiv64SubCode, pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
    simp only [fpSub]
    omega
  have hrLo := req.remLoLt
  have hrHi := req.remHiLt
  have hqLo := req.quotLoLt
  have hqHi := req.quotHiLt
  have hDenDisj := udiv64_den_disj req
  have hLe : fpSub.Le spec.footprint :=
    ⟨fun k hk => by
      simp only [fpSub, Udiv64Spec.footprint] at hk ⊢
      omega, id⟩
  have hNotQHi : ¬fpSub.slots spec.quotHi := fun h => by
    rcases h with h | h | h | h
    · exact req.qrHiLo h
    · exact req.qrHiHi h
    · exact req.quotNe h.symm
    · omega
  have hKeepSub : ∀ k, spec.alloc.nextSlot ≤ k → k < spec.alloc.nextSlot + 10 → ¬fpSub.slots k := by
    intro k _ _ h
    simp only [fpSub] at h
    omega
  refine (FlatSpec.of_isPure (fp := fpSub) rfl hWrites fun st hPre => ?_).weaken hLe
  have hSh := hPre.1.shifted
  have hPairs := udiv64_sub_pairs hMath hPre.2
  have hFp := FramePreserved.of_isPure (fp := fpSub) (st := st) rfl hWrites
  refine
    ⟨⟨(hFp.slots _ (hKeepSub _ (Nat.le_refl _) (by omega))).trans hSh.xlo,
        (hFp.slots _ (hKeepSub _ (by omega) (by omega))).trans hSh.xhi, ?_, ?_, ?_, ?_,
        ((hFp.mono hLe rfl).eval_eq hDenDisj.1).trans hSh.denLo,
        ((hFp.mono hLe rfl).eval_eq hDenDisj.2).trans hSh.denHi⟩,
      (hFp.slots _ (hKeepSub _ (by omega) (by omega))).trans hPre.1.cnt⟩
  · dsimp only [udiv64SubCode, runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
      Operand.eval_imm, req.qrLoLo, req.qrLoHi, hSh.qlo, Flat.BinOp.eval]
    rw [← hPairs.2, lo32_pair64]
  · rw [(hFp.slots _ hNotQHi).trans hSh.qhi, ← hPairs.2, hi32_pair64]
  · dsimp only [udiv64SubCode, runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
      req.qrLoLo.symm, req.remNe, operand_eval_set_ge req.denLoBelow, hSh.rlo, hSh.denLo,
      Flat.BinOp.eval]
    change lo32 _ - lo32 _ = _
    rw [← hPairs.1, lo32_pair64]
  · dsimp only [udiv64SubCode, runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_slot,
      req.qrLoHi.symm, req.remNe.symm, operand_eval_set_not_mem req.remLoNot.bhi,
      operand_eval_set_ge req.denHiBelow, hSh.rlo, hSh.rhi, hSh.denLo, hSh.denHi, Flat.BinOp.eval]
    change hi32 _ - hi32 _ - borrow32 (lo32 _) (lo32 _) = _
    rw [← hPairs.1, hi32_pair64]

/-- Hoare spec for the conditional subtract branch of one restoring division iteration. -/
private theorem udiv64_sub_spec {spec : Udiv64Spec} {iter : Nat} (req : Udiv64Req spec)
    (hMath : Udiv64StepMath spec.dividend spec.divisor iter) :
    FlatSpec spec.flatCtx spec.footprint 0 (Udiv64IterState spec iter)
      (.ite (.slot (spec.alloc.nextSlot + 7)) (udiv64SubCode spec) .skip)
      (fun st =>
        Udiv64Inv spec (iter + 1) st ∧
          st.frame.slots (spec.alloc.nextSlot + 2) = BitVec.ofNat 32 iter) := by
  refine FlatSpec.ite ?_ ?_
  · refine (udiv64_sub_taken_spec req hMath).conseq (fun st hPre => ⟨hPre.1, ?_⟩) (fun _ h => h)
    by_cases hle :
      spec.divisor ≤
        2 * ((spec.dividend / 2 ^ (64 - iter)) % spec.divisor) +
          (BitVec.ofNat 64 spec.dividend <<< iter).toNat / 2 ^ 63
    · exact hle
    · have h0 : st.frame.slots (spec.alloc.nextSlot + 7) = 0#32 :=
        hPre.1.geFlag.trans (ite_eq_right hle)
      exact absurd (by simpa [Flat.Operand.eval] using h0) hPre.2
  · refine FlatSpec.skip.conseq (fun st hPre => ?_) (fun _ h => h)
    have hNot :
      ¬spec.divisor ≤
          2 * ((spec.dividend / 2 ^ (64 - iter)) % spec.divisor) +
            (BitVec.ofNat 64 spec.dividend <<< iter).toNat / 2 ^ 63 := by
      intro hle
      have h1 : st.frame.slots (spec.alloc.nextSlot + 7) = 1#32 :=
        hPre.1.geFlag.trans (ite_eq_left hle)
      have h0 : st.frame.slots (spec.alloc.nextSlot + 7) = 0#32 := by
        simpa [Flat.Operand.eval] using hPre.2
      rw [h1] at h0
      cases h0
    have hSh := hPre.1.shifted
    refine ⟨⟨hSh.xlo, hSh.xhi, ?_, ?_, ?_, ?_, hSh.denLo, hSh.denHi⟩, hPre.1.cnt⟩
    · rw [← hMath.quotNext, ite_eq_right hNot]
      exact hSh.qlo
    · rw [← hMath.quotNext, ite_eq_right hNot]
      exact hSh.qhi
    · rw [← hMath.remNext, ite_eq_right hNot]
      exact hSh.rlo
    · rw [← hMath.remNext, ite_eq_right hNot]
      exact hSh.rhi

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
  have hTick :
    FlatSpec spec.flatCtx spec.footprint 1
      (fun st =>
        Udiv64Inv spec iter st ∧ st.frame.slots (spec.alloc.nextSlot + 2) = BitVec.ofNat 32 iter)
      (seqs [.tick 1])
      (fun st =>
        Udiv64Inv spec iter st ∧ st.frame.slots (spec.alloc.nextSlot + 2) = BitVec.ofNat 32 iter) :=
    FlatSpec.tick.conseq
      (fun _ h =>
        ⟨⟨h.1.xlo, h.1.xhi, h.1.qlo, h.1.qhi, h.1.rlo, h.1.rhi, h.1.denLo, h.1.denHi⟩, h.2⟩)
      (fun _ h => h)
  exact
    ((((hTick.seqs_append (udiv64_shiftR_spec req hMath)).seqs_append
                  (udiv64_shiftXQ_spec req hMath)).seqs_append
              (udiv64_ge_spec req hMath)).seqs_append
          (udiv64_sub_spec req hMath)).castCost
      (by omega)

/-- `udiv64Code` divides 64-bit `(numLo, numHi)` by `(denLo, denHi)` in 64 iterations, charging 64
cost. -/
public theorem udiv64Code_reaches {spec : Udiv64Spec} (req : Udiv64Req spec) :
    ∃ endState, Udiv64Out spec endState := by
  obtain ⟨hCode, hAfter⟩ := Prod.mk.inj (Except.ok.inj req.lowered)
  have hqLo := req.quotLoLt
  have hqHi := req.quotHiLt
  have hrLo := req.remLoLt
  have hrHi := req.remHiLt
  let loopSpec : LoopCountSpec 32 :=
    ⟨spec.flatCtx, spec.footprint, 1, spec.alloc.nextSlot + 2, spec.alloc.nextSlot + 3, 64,
      udiv64BodyStmts spec, Udiv64Inv spec⟩
  have hLoopReq : LoopCountReq loopSpec :=
    ⟨by
      dsimp only [loopSpec]
      omega, by simp [loopSpec, Udiv64Spec.footprint], by simp [loopSpec, Udiv64Spec.footprint], by
      dsimp only [loopSpec]
      decide, fun _ _ k _ _ hk hInv => by
      dsimp only [loopSpec] at hk ⊢
      rcases hk with rfl | rfl <;>
        exact
          ⟨(set_slots_ne (by omega)).trans hInv.xlo, (set_slots_ne (by omega)).trans hInv.xhi,
            (set_slots_ne (by omega)).trans hInv.qlo, (set_slots_ne (by omega)).trans hInv.qhi,
            (set_slots_ne (by omega)).trans hInv.rlo, (set_slots_ne (by omega)).trans hInv.rhi,
            (operand_eval_set_ge req.denLoBelow (by omega)).trans hInv.denLo,
            (operand_eval_set_ge req.denHiBelow (by omega)).trans hInv.denHi⟩,
      fun _ hi => udiv64_body_spec req hi⟩
  have hLoop :
    FlatSpec spec.flatCtx spec.footprint 64
      (fun st => Udiv64Inv spec 0 st ∧ st.frame.slots (spec.alloc.nextSlot + 2) = 0)
      (seqs [loopSpec.stmt])
      (fun st =>
        Udiv64Inv spec 64 st ∧ st.frame.slots (spec.alloc.nextSlot + 2) = BitVec.ofNat 32 64) :=
    (FlatSpec.loopCount hLoopReq).castCost (by dsimp only [loopSpec])
  have hFull := ((udiv64_init_spec req).seqs_append hLoop).castCost (d₂ := 64) rfl
  obtain ⟨endState, hRun⟩ := hFull spec.startState rfl
  have hqLt : spec.dividend / spec.divisor < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) req.dividendLt
  have hrLt : spec.dividend % spec.divisor < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mod_le _ _) req.dividendLt
  have hqLoVal := hRun.post.1.qlo
  have hqHiVal := hRun.post.1.qhi
  have hrLoVal := hRun.post.1.rlo
  have hrHiVal := hRun.post.1.rhi
  simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one, lo32_ofNat, hi32_ofNat hqLt,
    hi32_ofNat hrLt] at hqLoVal hqHiVal hrLoVal hrHiVal
  refine
    ⟨endState, by
      rw [← hAfter]
      dsimp [udiv64Code, Bind.bind, Pure.pure, freshSlot, addWork]
      omega, by rw [← hAfter], by
      rw [← hCode]
      exact hRun.reach, hRun.frame, hqLoVal, hqHiVal, hrLoVal, hrHiVal⟩

end Millipede.Lower.Sim
