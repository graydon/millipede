module

public import Millipede.Compile.LowerSimCopy
public import Millipede.Compile.LowerSimLimb64

/-!
# Simulation of wide 64-bit operations on 32-bit targets

When `width.bits = 32`, 64-bit unsigned and signed scalars are lowered into pairs of 32-bit words
by `neg64Code`, `udiv64Code`, `binWideCode`, and `binWideCmpCode`. This module proves that the
helper sequences for negation, comparison, and restoring unsigned division compute the exact
64-bit Core results using the `BitVec 32 × BitVec 32 ≃ BitVec 64` limb homomorphism in
`LowerSimLimb64`.

`WidePairPost.of_execPure` lifts straight-line register-only executions into `WidePairPost`.
`neg64Code_reaches` proves 64-bit two's-complement negation on two 32-bit limbs.
`binWideCmpCode_reaches` proves 64-bit equality and signed or unsigned ordering comparisons.
`udiv64Code_reaches` proves 64-iteration restoring unsigned 64-bit division and remainder.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-- Numeric value of `2 ^ 32`. -/
public theorem two_pow_32 : (2 : Nat) ^ 32 = 4294967296 := by decide

/-- Numeric value of `2 ^ 64` expressed as a square of `2 ^ 32`. -/
public theorem two_pow_64 : (2 : Nat) ^ 64 = 4294967296 * 4294967296 := by decide

/-- Any 64-bit natural number has an upper 32-bit limb below `2 ^ 32`. -/
public theorem div_pow32_lt {x : Nat} (hx : x < 2 ^ 64) : x / 2 ^ 32 < 2 ^ 32 := by omega

/-- Any natural number reduced modulo `2 ^ 32` is below `2 ^ 32`. -/
public theorem mod_pow32_lt (x : Nat) : x % 2 ^ 32 < 2 ^ 32 :=
  Nat.mod_lt x (by decide)

/-- An element of a list is distinct from any value absent from that list. -/
public theorem ne_of_not_mem {a b : Nat} {xs : List Nat} (hNot : a ∉ xs) (hMem : b ∈ xs) :
    b ≠ a := by
  intro hEq
  subst hEq
  exact hNot hMem

/-- Updating a slot absent from an operand leaves that operand's evaluation unchanged. -/
private theorem eval_set_ne {w : Nat} (fr : Flat.Frame w) (op : Flat.Operand) {k : Nat}
    (val : Word w) (hne : ∀ m ∈ operandSlots op, m ≠ k) : op.eval (fr.set k val) = op.eval fr := by
  cases op with
  | imm _ => rfl
  | slot m =>
    have hm : m ≠ k := hne m (by simp [operandSlots])
    simp [Flat.Operand.eval, Frame.set_slots, hm]

/-- Runs a straight-line register-only `Flat.Stmt` on a frame. -/
@[expose]
public def execPure {w : Nat} (fr : Flat.Frame w) : Flat.Stmt → Option (Flat.Frame w)
  | .skip => some fr
  | .mov dst src => some (fr.set dst (src.eval fr))
  | .bin dst op lhs rhs => some (fr.set dst (op.eval (lhs.eval fr) (rhs.eval fr)))
  | .seq first second => (execPure fr first).bind (execPure · second)
  | _ => none

/-- Reading back the slot just written to a frame returns the written value. -/
public theorem set_slots_self {f : Flat.Frame 32} {s : Nat} {v : Word 32} :
    (f.set s v).slots s = v := by simp [Frame.set_slots]

/-- Reading any distinct slot from a frame after a write preserves the previous value. -/
public theorem set_slots_ne {f : Flat.Frame 32} {s k : Nat} {v : Word 32} (h : k ≠ s) :
    (f.set s v).slots k = f.slots k := by simp [Frame.set_slots, h]

/-- Evaluating a slot operand reads the corresponding slot without unfolding unknown operands. -/
public theorem eval_slot {f : Flat.Frame 32} {s : Nat} : (Flat.Operand.slot s).eval f = f.slots s :=
  rfl

/-- Evaluating an immediate operand produces its 32-bit word without unfolding unknown operands. -/
public theorem eval_imm {f : Flat.Frame 32} {v : Nat} :
    (Flat.Operand.imm v).eval f = BitVec.ofNat 32 v :=
  rfl

/-- Composes two pure executions across `.seq`. -/
public theorem execPure_seq {f f1 f2 : Flat.Frame 32} {s t : Flat.Stmt}
    (h1 : execPure f s = some f1) (h2 : execPure f1 t = some f2) :
    execPure f (.seq s t) = some f2 := by simp only [execPure, h1, Option.bind_some, h2]

/-- Evaluates a single `.bin` statement in `execPure` from an operand-evaluation equality. -/
public theorem execPure_bin {f : Flat.Frame 32} {d : Nat} {op : Flat.BinOp} {a b : Flat.Operand}
    {v : BitVec 32} (hv : op.eval (a.eval f) (b.eval f) = v) :
    execPure f (.bin d op a b) = some (f.set d v) := by simp only [execPure, hv]

/-- Lists the slot indices written by a straight-line register-only `Flat.Stmt`. -/
@[expose]
public def pureWrites : Flat.Stmt → List Nat
  | .mov dst _ => [dst]
  | .bin dst _ _ _ => [dst]
  | .seq first second => pureWrites first ++ pureWrites second
  | _ => []

/-- Any successful `execPure` run yields a `Reaches` derivation updating only the frame. -/
public theorem Reaches.of_execPure {w : Nat} {ctx : Flat.Ctx w} {code : Flat.Stmt}
    {st : Flat.State w} {fr' : Flat.Frame w} (h : execPure st.frame code = some fr') :
    Reaches ctx code st { st with frame := fr' } := by
  induction code generalizing st fr' with
  | skip =>
    cases h
    exact Reaches.skip st
  | mov dst src =>
    cases h
    exact Reaches.mov st dst src
  | bin dst op lhs rhs =>
    cases h
    exact Reaches.bin st dst op lhs rhs
  | seq first second ihFirst ihSecond =>
    simp only [execPure] at h
    cases hFirst : execPure st.frame first with
    | none => simp [hFirst] at h
    | some frMid =>
      simp only [hFirst, Option.bind_some] at h
      exact Reaches.seq (ihFirst hFirst) (ihSecond (st := { st with frame := frMid }) h)
  | frameAddr
  | load
  | store
  | call
  | syscall
  | ite
  | block
  | loop
  | br
  | ret
  | tick => cases h

/-- Straight-line register execution preserves `dataAddr`. -/
public theorem execPure_dataAddr {w : Nat} {fr fr' : Flat.Frame w} {code : Flat.Stmt}
    (h : execPure fr code = some fr') : fr'.dataAddr = fr.dataAddr := by
  induction code generalizing fr fr' with
  | skip
  | mov
  | bin =>
    cases h
    rfl
  | seq first second ihFirst ihSecond =>
    simp only [execPure] at h
    cases hFirst : execPure fr first with
    | none => simp [hFirst] at h
    | some frMid =>
      simp only [hFirst, Option.bind_some] at h
      rw [ihSecond h, ihFirst hFirst]
  | frameAddr
  | load
  | store
  | call
  | syscall
  | ite
  | block
  | loop
  | br
  | ret
  | tick => cases h

/-- Straight-line register execution preserves any slot absent from `pureWrites`. -/
public theorem execPure_slots {w : Nat} {fr fr' : Flat.Frame w} {code : Flat.Stmt} {k : Nat}
    (h : execPure fr code = some fr') (hk : k ∉ pureWrites code) : fr'.slots k = fr.slots k := by
  induction code generalizing fr fr' with
  | skip =>
    cases h
    rfl
  | mov
  | bin =>
    cases h
    simp only [pureWrites, List.mem_singleton] at hk
    simp [Frame.set_slots, hk]
  | seq first second ihFirst ihSecond =>
    simp only [execPure] at h
    simp only [pureWrites, List.mem_append, not_or] at hk
    cases hFirst : execPure fr first with
    | none => simp [hFirst] at h
    | some frMid =>
      simp only [hFirst, Option.bind_some] at h
      rw [ihSecond h hk.2, ihFirst hFirst hk.1]
  | frameAddr
  | load
  | store
  | call
  | syscall
  | ite
  | block
  | loop
  | br
  | ret
  | tick => cases h

/-- An operand evaluates identically in two frames that agree on `operandSlots op`. -/
public theorem operand_eval_congr {w : Nat} {f₁ f₂ : Flat.Frame w} (op : Flat.Operand)
    (h : ∀ m ∈ operandSlots op, f₁.slots m = f₂.slots m) : op.eval f₁ = op.eval f₂ := by
  cases op with
  | imm _ => rfl
  | slot m => exact h m (by simp [operandSlots])

/-- Common postcondition for 2-slot wide 64-bit operations on 32-bit targets. -/
@[expose]
public def WidePairPost (ctx : Flat.Ctx 32) (alloc after : Alloc) (code : Flat.Stmt) (rlo rhi : Nat)
    (st : Flat.State 32) (v : Val) : Prop :=
  ∃ st',
    alloc.nextSlot ≤ after.nextSlot ∧
      alloc.work ≤ after.work ∧
      Reaches ctx code st st' ∧
      (∀ k < alloc.nextSlot, k ≠ rlo → k ≠ rhi → st'.frame.slots k = st.frame.slots k) ∧
      st'.frame.dataAddr = st.frame.dataAddr ∧
      st'.mem = st.mem ∧
      st'.world = st.world ∧
      st'.cost = st.cost + (after.work - alloc.work) ∧
      st'.frame.slots rlo = BitVec.ofNat 32 (valNumber v % 2 ^ 32) ∧
      st'.frame.slots rhi = BitVec.ofNat 32 (valNumber v / 2 ^ 32)

/-- Parameters for lifting a pure branch execution into `WidePairPost`. This is data. -/
public structure PureLiftSpec where
  /-- Flat execution context -/
  flatCtx : Flat.Ctx 32
  /-- allocator before lowering -/
  alloc : Alloc
  /-- allocator after lowering -/
  after : Alloc
  /-- full lowered statement -/
  code : Flat.Stmt
  /-- straight-line branch statement executed on `midState` -/
  branch : Flat.Stmt
  /-- low result slot -/
  dstLo : Nat
  /-- high result slot -/
  dstHi : Nat
  /-- initial Flat state -/
  startState : Flat.State 32
  /-- intermediate Flat state entering `branch` -/
  midState : Flat.State 32
  /-- resulting frame after `branch` -/
  finalFrame : Flat.Frame 32
  /-- expected Core result value -/
  resultVal : Val

/-- Proof obligations for `WidePairPost.of_execPure`. This is proof-only evidence. -/
public structure PureLiftReq (spec : PureLiftSpec) : Prop where
  /-- slot counter does not decrease -/
  nextLe : spec.alloc.nextSlot ≤ spec.after.nextSlot
  /-- work bound does not decrease -/
  workLe : spec.alloc.work ≤ spec.after.work
  /-- work bound is unchanged -/
  workEq : spec.after.work = spec.alloc.work
  /-- full statement reaches the final frame -/
  reach :
    Reaches spec.flatCtx spec.code spec.startState { spec.midState with frame := spec.finalFrame }
  /-- pure execution of `branch` yields `finalFrame` -/
  exec : execPure spec.midState.frame spec.branch = some spec.finalFrame
  /-- intermediate state preserves pre-existing non-destination slots -/
  midSlots :
    ∀ k < spec.alloc.nextSlot,
      k ≠ spec.dstLo → k ≠ spec.dstHi → spec.midState.frame.slots k = spec.startState.frame.slots k
  /-- intermediate state preserves `dataAddr` -/
  midDataAddr : spec.midState.frame.dataAddr = spec.startState.frame.dataAddr
  /-- intermediate state preserves memory -/
  midMem : spec.midState.mem = spec.startState.mem
  /-- intermediate state preserves external world -/
  midWorld : spec.midState.world = spec.startState.world
  /-- intermediate state preserves cost -/
  midCost : spec.midState.cost = spec.startState.cost
  /-- `branch` writes no pre-existing non-destination slot -/
  writesOk : ∀ k < spec.alloc.nextSlot, k ≠ spec.dstLo → k ≠ spec.dstHi → k ∉ pureWrites spec.branch
  /-- low destination slot holds the low 32-bit limb -/
  dstLoVal : spec.finalFrame.slots spec.dstLo = BitVec.ofNat 32 (valNumber spec.resultVal % 2 ^ 32)
  /-- high destination slot holds the high 32-bit limb -/
  dstHiVal : spec.finalFrame.slots spec.dstHi = BitVec.ofNat 32 (valNumber spec.resultVal / 2 ^ 32)

/-- Lifts a straight-line `execPure` execution on `midState` into `WidePairPost`. -/
public theorem WidePairPost.of_execPure {spec : PureLiftSpec} (req : PureLiftReq spec) :
    WidePairPost spec.flatCtx spec.alloc spec.after spec.code spec.dstLo spec.dstHi spec.startState
      spec.resultVal :=
  ⟨{ spec.midState with frame := spec.finalFrame }, req.nextLe, req.workLe, req.reach,
    fun k hk h1 h2 =>
    (execPure_slots req.exec (req.writesOk k hk h1 h2)).trans (req.midSlots k hk h1 h2),
    (execPure_dataAddr req.exec).trans req.midDataAddr, req.midMem, req.midWorld, by
    simp [req.workEq, req.midCost], req.dstLoVal, req.dstHiVal⟩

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
  /-- pre-existing non-destination slots below `slotBound` are preserved -/
  preserved :
    ∀ k < slotBound, k ≠ dstLo → k ≠ dstHi → endState.frame.slots k = startState.frame.slots k
  /-- `dataAddr` is preserved -/
  dataAddr : endState.frame.dataAddr = startState.frame.dataAddr
  /-- memory is preserved -/
  mem : endState.mem = startState.mem
  /-- external world is preserved -/
  world : endState.world = startState.world
  /-- cost is preserved -/
  cost : endState.cost = startState.cost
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
  have hPure := freshSlot_bind_ok hLowered
  obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 hPure
  let n0 := spec.alloc.nextSlot
  let x := BitVec.ofNat 64 spec.inputVal
  have hloX : spec.srcLo.eval spec.startState.frame = lo32 x := by rw [req.srcLoVal, lo32_ofNat]
  have hhiX : spec.srcHi.eval spec.startState.frame = hi32 x := by
    rw [req.srcHiVal, hi32_ofNat req.inputLt]
  let s1 :=
    spec.startState.frame.set n0 (Flat.BinOp.ne.eval (spec.srcLo.eval spec.startState.frame) 0#32)
  let s2 := s1.set spec.dstLo (Flat.BinOp.sub.eval 0#32 (spec.srcLo.eval s1))
  let s3 := s2.set spec.dstHi (Flat.BinOp.sub.eval 0#32 (spec.srcHi.eval s2))
  let fr' := s3.set spec.dstHi (Flat.BinOp.sub.eval (s3.slots spec.dstHi) (s3.slots n0))
  have hReach :
    Reaches spec.flatCtx spec.code spec.startState { spec.startState with frame := fr' } := by
    rw [← hCode]
    exact
      Reaches.of_execPure
        (by
          simp only [execPure, seqs, Option.bind_some]
          rfl)
  have hlo1 : spec.srcLo.eval s1 = lo32 x := by
    rw [eval_set_ne _ _ _ (fun m hm => Nat.ne_of_lt (req.srcLoBelow m hm)), hloX]
  have hhi2 : spec.srcHi.eval s2 = hi32 x := by
    dsimp only [s2, s1]
    rw [eval_set_ne _ _ _ (operand_ne_of_ne_slot req.srcHiNeDstLo),
      eval_set_ne _ _ _ (fun m hm => Nat.ne_of_lt (req.srcHiBelow m hm)), hhiX]
  have hDstLoLt := req.dstLoLt
  have hDstHiLt := req.dstHiLt
  have hLimbs :=
    limbs_of_pair64 (pair64_neg x) (neg_ofNat64 req.inputLt).symm (Nat.mod_lt _ (by decide))
  refine
    ⟨{ spec.startState with frame := fr' }, by
      rw [← hAfter]
      simp, by rw [← hAfter],
      ⟨hReach, fun k hk h1 h2 => by
        simp [fr', s3, s2, s1, Frame.set_slots, h1, h2, show k ≠ n0 by omega], rfl, rfl, rfl, rfl,
        ?_, ?_⟩⟩
  · simp only [fr', s3, s2, Frame.set_slots, req.dstNe, ↓reduceIte, hlo1]
    exact hLimbs.1
  · simp only [fr', s3, Frame.set_slots, ↓reduceIte, ite_eq_right (show n0 ≠ spec.dstHi by omega),
      hhi2]
    simp only [s2, s1, Frame.set_slots, ↓reduceIte, ite_eq_right (show n0 ≠ spec.dstLo by omega),
      hloX]
    exact hLimbs.2

/-! ## Wide 64-bit comparisons -/

/-- Post-state predicate for `binWideCmpCode_reaches`, kept as a definitional conjunction chain for
downstream callers in `LowerSimValueProofs`. -/
@[expose]
public def BinWideCmpPost (ctx : Flat.Ctx 32) (alloc after : Alloc) (code : Flat.Stmt) (t : Nat)
    (st : Flat.State 32) (v : Val) (st' : Flat.State 32) : Prop :=
  alloc.nextSlot ≤ after.nextSlot ∧
    after.work = alloc.work ∧
    Reaches ctx code st st' ∧
    (∀ k < alloc.nextSlot, k ≠ t → st'.frame.slots k = st.frame.slots k) ∧
    st'.frame.dataAddr = st.frame.dataAddr ∧
    st'.mem = st.mem ∧
    st'.world = st.world ∧
    st'.cost = st.cost ∧
    v = .scalar .bool (valNumber v) ∧
    valNumber v < 2 ∧ st'.frame.slots t = BitVec.ofNat 32 (valNumber v)

/-- Any slot strictly below `n` is distinct from every `k ≥ n`. -/
private theorem operand_ne_of_below_ge {op : Flat.Operand} {n k : Nat}
    (hbel : ∀ m ∈ operandSlots op, m < n) (hge : n ≤ k) : ∀ m ∈ operandSlots op, m ≠ k :=
  fun m hm => Nat.ne_of_lt (Nat.lt_of_lt_of_le (hbel m hm) hge)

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
  let t0 := s.alloc.nextSlot
  let t1 := s.alloc.nextSlot + 1
  let elemOp : Flat.BinOp := if s.op = .eq then .eq else .ne
  let combOp : Flat.BinOp := if s.op = .eq then .band else .bor
  let st1 := s.st.frame.set t0 (elemOp.eval (s.alo.eval s.st.frame) (s.blo.eval s.st.frame))
  let st2 := st1.set t1 (elemOp.eval (s.ahi.eval st1) (s.bhi.eval st1))
  let st3 := st2.set s.dst (combOp.eval (st2.slots t0) (st2.slots t1))
  have hBool :=
    cmp_result_bool req
      (by
        rcases hop with h | h
        · exact .inl h
        · exact .inr (.inl h))
  have hReach : Reaches s.ctx s.code s.st { s.st with frame := st3 } := by
    rw [← hCode]
    exact
      Reaches.of_execPure
        (by
          simp only [execPure, seqs, Option.bind_some]
          rfl)
  refine
    ⟨{ s.st with frame := st3 }, by
      rw [← hAfter]
      dsimp only
      omega, by rw [← hAfter], hReach, fun k hk ht => by
      simp [st3, st2, st1, Frame.set_slots, ht, show k ≠ t0 by omega, show k ≠ t1 by omega], rfl,
      rfl, rfl, rfl, hBool.1, hBool.2, ?_⟩
  have hVal := cmp_val_eq_lo32 req hBool.2
  have hAhi1 : s.ahi.eval st1 = hi32 (BitVec.ofNat 64 s.lhs) := by
    rw [eval_set_ne _ _ _ (operand_ne_of_below_ge req.ahiBelow (Nat.le_refl _)), req.hahi,
      hi32_ofNat req.lhsLt]
  have hBhi1 : s.bhi.eval st1 = hi32 (BitVec.ofNat 64 s.rhs) := by
    rw [eval_set_ne _ _ _ (operand_ne_of_below_ge req.bhiBelow (Nat.le_refl _)), req.hbhi,
      hi32_ofNat req.rhsLt]
  have hAlo0 : s.alo.eval s.st.frame = lo32 (BitVec.ofNat 64 s.lhs) := by rw [req.halo, lo32_ofNat]
  have hBlo0 : s.blo.eval s.st.frame = lo32 (BitVec.ofNat 64 s.rhs) := by rw [req.hblo, lo32_ofNat]
  simp only [st3, st2, Frame.set_slots, ↓reduceIte, show t0 ≠ t1 by omega, hAhi1, hBhi1]
  simp only [st1, Frame.set_slots, ↓reduceIte, hAlo0, hBlo0, elemOp, combOp]
  rw [← hVal]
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
  let t0 := s.alloc.nextSlot
  let t1 := s.alloc.nextSlot + 1
  let t2 := s.alloc.nextSlot + 2
  let hiOp : Flat.BinOp := if s.ty.signed then .slt else .ult
  let loOp : Flat.BinOp := if s.op = .lt then .ult else .ule
  let st1 := s.st.frame.set t0 (hiOp.eval (s.ahi.eval s.st.frame) (s.bhi.eval s.st.frame))
  let st2 := st1.set t1 (Flat.BinOp.eq.eval (s.ahi.eval st1) (s.bhi.eval st1))
  let st3 := st2.set t2 (loOp.eval (s.alo.eval st2) (s.blo.eval st2))
  let st4 := st3.set t1 (Flat.BinOp.band.eval (st3.slots t1) (st3.slots t2))
  let st5 := st4.set s.dst (Flat.BinOp.bor.eval (st4.slots t0) (st4.slots t1))
  have hBool :=
    cmp_result_bool req
      (by
        rcases hop with h | h
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h)))
  have hReach : Reaches s.ctx s.code s.st { s.st with frame := st5 } := by
    rw [← hCode]
    exact
      Reaches.of_execPure
        (by
          simp only [execPure, seqs, Option.bind_some]
          rfl)
  refine
    ⟨{ s.st with frame := st5 }, by
      rw [← hAfter]
      dsimp only
      omega, by rw [← hAfter], hReach, fun k hk ht => by
      simp [st5, st4, st3, st2, st1, Frame.set_slots, ht, show k ≠ t0 by omega,
        show k ≠ t1 by omega, show k ≠ t2 by omega],
      rfl, rfl, rfl, rfl, hBool.1, hBool.2, ?_⟩
  have hVal := cmp_val_eq_lo32 req hBool.2
  have hAhi0 : s.ahi.eval s.st.frame = hi32 (BitVec.ofNat 64 s.lhs) := by
    rw [req.hahi, hi32_ofNat req.lhsLt]
  have hBhi0 : s.bhi.eval s.st.frame = hi32 (BitVec.ofNat 64 s.rhs) := by
    rw [req.hbhi, hi32_ofNat req.rhsLt]
  have hAhi1 : s.ahi.eval st1 = hi32 (BitVec.ofNat 64 s.lhs) := by
    rw [eval_set_ne _ _ _ (operand_ne_of_below_ge req.ahiBelow (Nat.le_refl _)), hAhi0]
  have hBhi1 : s.bhi.eval st1 = hi32 (BitVec.ofNat 64 s.rhs) := by
    rw [eval_set_ne _ _ _ (operand_ne_of_below_ge req.bhiBelow (Nat.le_refl _)), hBhi0]
  have hAlo2 : s.alo.eval st2 = lo32 (BitVec.ofNat 64 s.lhs) := by
    rw [eval_set_ne _ _ _ (operand_ne_of_below_ge req.aloBelow (Nat.le_succ _)),
      eval_set_ne _ _ _ (operand_ne_of_below_ge req.aloBelow (Nat.le_refl _)), req.halo, lo32_ofNat]
  have hBlo2 : s.blo.eval st2 = lo32 (BitVec.ofNat 64 s.rhs) := by
    rw [eval_set_ne _ _ _ (operand_ne_of_below_ge req.bloBelow (Nat.le_succ _)),
      eval_set_ne _ _ _ (operand_ne_of_below_ge req.bloBelow (Nat.le_refl _)), req.hblo, lo32_ofNat]
  simp only [st5, st4, st3, Frame.set_slots, ↓reduceIte, show t0 ≠ t1 by omega,
    show t0 ≠ t2 by omega, show t1 ≠ t2 by omega, hAlo2, hBlo2]
  simp only [st2, Frame.set_slots, ↓reduceIte, show t0 ≠ t1 by omega, hAhi1, hBhi1]
  simp only [st1, Frame.set_slots, ↓reduceIte, hAhi0, hBhi0, hiOp, loOp]
  rw [← hVal]
  rcases hop with hOp | hOp <;> rcases req.tyWide with hTy | hTy <;>
    simp only [hOp, hTy, Scalar.signed, Bool.false_eq_true, reduceCtorEq, ↓reduceIte, binOpOf]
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
  /-- pre-existing non-destination slots are preserved -/
  preserved :
    ∀ k < spec.alloc.nextSlot,
      k ≠ spec.quotLo →
        k ≠ spec.quotHi →
        k ≠ spec.remLo → k ≠ spec.remHi → endState.frame.slots k = spec.startState.frame.slots k
  /-- `dataAddr` is preserved -/
  dataAddr : endState.frame.dataAddr = spec.startState.frame.dataAddr
  /-- memory is preserved -/
  mem : endState.mem = spec.startState.mem
  /-- external world is preserved -/
  world : endState.world = spec.startState.world
  /-- cost increases by 64 -/
  cost : endState.cost = spec.startState.cost + 64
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

/-- Parameterized loop-register state for the 64-step restoring division loop, tracking each 64-bit
register via `lo32`/`hi32`. This is proof-only evidence. -/
private structure Udiv64LoopState (spec : Udiv64Spec)
    (iter costDelta shiftIter quotVal remVal : Nat) (cur : Flat.State 32) : Prop where
  /-- `dataAddr` is preserved -/
  dataAddr : cur.frame.dataAddr = spec.startState.frame.dataAddr
  /-- memory is preserved -/
  mem : cur.mem = spec.startState.mem
  /-- external world is preserved -/
  world : cur.world = spec.startState.world
  /-- cost has increased by `costDelta` -/
  cost : cur.cost = spec.startState.cost + costDelta
  /-- pre-existing non-destination slots are preserved -/
  preserved :
    ∀ k < spec.alloc.nextSlot,
      k ≠ spec.quotLo →
        k ≠ spec.quotHi →
        k ≠ spec.remLo → k ≠ spec.remHi → cur.frame.slots k = spec.startState.frame.slots k
  /-- iteration counter slot equals `iter` -/
  cntVal : cur.frame.slots (spec.alloc.nextSlot + 2) = BitVec.ofNat 32 iter
  /-- shifted dividend low word -/
  xloVal : cur.frame.slots spec.alloc.nextSlot = lo32 (BitVec.ofNat 64 spec.dividend <<< shiftIter)
  /-- shifted dividend high word -/
  xhiVal :
    cur.frame.slots (spec.alloc.nextSlot + 1) = hi32 (BitVec.ofNat 64 spec.dividend <<< shiftIter)
  /-- quotient low word -/
  qloVal : cur.frame.slots spec.quotLo = lo32 (BitVec.ofNat 64 quotVal)
  /-- quotient high word -/
  qhiVal : cur.frame.slots spec.quotHi = hi32 (BitVec.ofNat 64 quotVal)
  /-- remainder low word -/
  rloVal : cur.frame.slots spec.remLo = lo32 (BitVec.ofNat 64 remVal)
  /-- remainder high word -/
  rhiVal : cur.frame.slots spec.remHi = hi32 (BitVec.ofNat 64 remVal)

/-- Loop invariant at iteration `iter` for the 64-step restoring division loop. -/
private abbrev Udiv64Inv (spec : Udiv64Spec) (iter : Nat) (cur : Flat.State 32) : Prop :=
  Udiv64LoopState spec iter iter iter ((spec.dividend / 2 ^ (64 - iter)) / spec.divisor)
    ((spec.dividend / 2 ^ (64 - iter)) % spec.divisor) cur

/-- Intermediate state after shifting `(r, x, q)` in a division loop iteration. -/
private abbrev Udiv64Shifted (spec : Udiv64Spec) (iter : Nat) (cur : Flat.State 32) : Prop :=
  Udiv64LoopState spec iter (iter + 1) (iter + 1)
    (2 * ((spec.dividend / 2 ^ (64 - iter)) / spec.divisor))
    (2 * ((spec.dividend / 2 ^ (64 - iter)) % spec.divisor) +
      (BitVec.ofNat 64 spec.dividend <<< iter).toNat / 2 ^ 63)
    cur

/-- State after shifting `(r, x, q)` and evaluating the `divisor ≤ r'` comparison flag. This is
proof-only evidence. -/
private structure Udiv64PreSub (spec : Udiv64Spec) (iter : Nat) (cur : Flat.State 32) : Prop where
  /-- shifted loop-register state -/
  shifted : Udiv64Shifted spec iter cur
  /-- comparison flag equals 1 iff `divisor ≤ r'` -/
  geVal :
    cur.frame.slots (spec.alloc.nextSlot + 7) =
      BitVec.ofNat 32
        (if
            spec.divisor ≤
              2 * ((spec.dividend / 2 ^ (64 - iter)) % spec.divisor) +
                (BitVec.ofNat 64 spec.dividend <<< iter).toNat / 2 ^ 63 then
          1
        else 0)

/-- Statement sequence that initializes the 7 slots before the division loop. -/
private def udiv64InitCode (spec : Udiv64Spec) : Flat.Stmt :=
  seqs
    [.mov spec.alloc.nextSlot spec.numLo, .mov (spec.alloc.nextSlot + 1) spec.numHi,
      .mov spec.quotLo (.imm 0), .mov spec.quotHi (.imm 0), .mov spec.remLo (.imm 0),
      .mov spec.remHi (.imm 0), .mov (spec.alloc.nextSlot + 2) (.imm 0)]

/-- Statement sequence for the conditional subtraction branch inside the division loop. -/
private def udiv64SubCode (spec : Udiv64Spec) : Flat.Stmt :=
  seqs
    [.bin (spec.alloc.nextSlot + 10) .ult (.slot spec.remLo) spec.denLo,
      .bin spec.remLo .sub (.slot spec.remLo) spec.denLo,
      .bin spec.remHi .sub (.slot spec.remHi) spec.denHi,
      .bin spec.remHi .sub (.slot spec.remHi) (.slot (spec.alloc.nextSlot + 10)),
      .bin spec.quotLo .bor (.slot spec.quotLo) (.imm 1)]

/-- Statement sequence for shifting the remainder register left by 1 with incoming bit `topX`. -/
private def udiv64ShiftRCode (spec : Udiv64Spec) : Flat.Stmt :=
  seqs
    [.bin spec.remHi .shl (.slot spec.remHi) (.imm 1),
      .bin (spec.alloc.nextSlot + 5) .shr (.slot spec.remLo) (.imm 31),
      .bin spec.remHi .bor (.slot spec.remHi) (.slot (spec.alloc.nextSlot + 5)),
      .bin spec.remLo .shl (.slot spec.remLo) (.imm 1),
      .bin spec.remLo .bor (.slot spec.remLo) (.slot (spec.alloc.nextSlot + 4))]

/-- Statement sequence for shifting the remaining dividend and quotient registers left by 1. -/
private def udiv64ShiftXQCode (spec : Udiv64Spec) : Flat.Stmt :=
  seqs
    [.bin (spec.alloc.nextSlot + 5) .shr (.slot spec.alloc.nextSlot) (.imm 31),
      .bin (spec.alloc.nextSlot + 1) .shl (.slot (spec.alloc.nextSlot + 1)) (.imm 1),
      .bin (spec.alloc.nextSlot + 1) .bor (.slot (spec.alloc.nextSlot + 1))
        (.slot (spec.alloc.nextSlot + 5)),
      .bin spec.alloc.nextSlot .shl (.slot spec.alloc.nextSlot) (.imm 1),
      .bin (spec.alloc.nextSlot + 5) .shr (.slot spec.quotLo) (.imm 31),
      .bin spec.quotHi .shl (.slot spec.quotHi) (.imm 1),
      .bin spec.quotHi .bor (.slot spec.quotHi) (.slot (spec.alloc.nextSlot + 5)),
      .bin spec.quotLo .shl (.slot spec.quotLo) (.imm 1)]

/-- Statement sequence computing whether the divisor is less than or equal to the shifted remainder. -/
private def udiv64GeCode (spec : Udiv64Spec) : Flat.Stmt :=
  seqs
    [.bin (spec.alloc.nextSlot + 7) .ult spec.denHi (.slot spec.remHi),
      .bin (spec.alloc.nextSlot + 8) .eq spec.denHi (.slot spec.remHi),
      .bin (spec.alloc.nextSlot + 9) .ule spec.denLo (.slot spec.remLo),
      .bin (spec.alloc.nextSlot + 6) .band (.slot (spec.alloc.nextSlot + 8))
        (.slot (spec.alloc.nextSlot + 9)),
      .bin (spec.alloc.nextSlot + 7) .bor (.slot (spec.alloc.nextSlot + 7))
        (.slot (spec.alloc.nextSlot + 6))]

/-- Full body of the 64-iteration restoring division loop. -/
private def udiv64LoopBody (spec : Udiv64Spec) : Flat.Stmt :=
  seqs
    [.bin (spec.alloc.nextSlot + 3) .ult (.slot (spec.alloc.nextSlot + 2)) (.imm 64),
      .ite (.slot (spec.alloc.nextSlot + 3)) .skip (.br 1), .tick 1,
      .bin (spec.alloc.nextSlot + 4) .shr (.slot (spec.alloc.nextSlot + 1)) (.imm 31),
      .bin spec.remHi .shl (.slot spec.remHi) (.imm 1),
      .bin (spec.alloc.nextSlot + 5) .shr (.slot spec.remLo) (.imm 31),
      .bin spec.remHi .bor (.slot spec.remHi) (.slot (spec.alloc.nextSlot + 5)),
      .bin spec.remLo .shl (.slot spec.remLo) (.imm 1),
      .bin spec.remLo .bor (.slot spec.remLo) (.slot (spec.alloc.nextSlot + 4)),
      .bin (spec.alloc.nextSlot + 5) .shr (.slot spec.alloc.nextSlot) (.imm 31),
      .bin (spec.alloc.nextSlot + 1) .shl (.slot (spec.alloc.nextSlot + 1)) (.imm 1),
      .bin (spec.alloc.nextSlot + 1) .bor (.slot (spec.alloc.nextSlot + 1))
        (.slot (spec.alloc.nextSlot + 5)),
      .bin spec.alloc.nextSlot .shl (.slot spec.alloc.nextSlot) (.imm 1),
      .bin (spec.alloc.nextSlot + 5) .shr (.slot spec.quotLo) (.imm 31),
      .bin spec.quotHi .shl (.slot spec.quotHi) (.imm 1),
      .bin spec.quotHi .bor (.slot spec.quotHi) (.slot (spec.alloc.nextSlot + 5)),
      .bin spec.quotLo .shl (.slot spec.quotLo) (.imm 1),
      .bin (spec.alloc.nextSlot + 7) .ult spec.denHi (.slot spec.remHi),
      .bin (spec.alloc.nextSlot + 8) .eq spec.denHi (.slot spec.remHi),
      .bin (spec.alloc.nextSlot + 9) .ule spec.denLo (.slot spec.remLo),
      .bin (spec.alloc.nextSlot + 6) .band (.slot (spec.alloc.nextSlot + 8))
        (.slot (spec.alloc.nextSlot + 9)),
      .bin (spec.alloc.nextSlot + 7) .bor (.slot (spec.alloc.nextSlot + 7))
        (.slot (spec.alloc.nextSlot + 6)),
      .ite (.slot (spec.alloc.nextSlot + 7)) (udiv64SubCode spec) .skip,
      .bin (spec.alloc.nextSlot + 2) .add (.slot (spec.alloc.nextSlot + 2)) (.imm 1), .br 0]

/-- Divisor operands retain their original limb values whenever non-destination slots are preserved. -/
private theorem udiv64_eval_den {spec : Udiv64Spec} (req : Udiv64Req spec) {cur : Flat.State 32}
    (hPres :
      ∀ k < spec.alloc.nextSlot,
        k ≠ spec.quotLo →
          k ≠ spec.quotHi →
          k ≠ spec.remLo → k ≠ spec.remHi → cur.frame.slots k = spec.startState.frame.slots k) :
    spec.denLo.eval cur.frame = lo32 (BitVec.ofNat 64 spec.divisor) ∧
      spec.denHi.eval cur.frame = hi32 (BitVec.ofNat 64 spec.divisor) := by
  refine ⟨?_, ?_⟩
  · rw [operand_eval_congr spec.denLo (f₂ := spec.startState.frame) fun m hm =>
        hPres m (req.denLoBelow m hm) (ne_of_not_mem req.quotLoNot.blo hm)
          (ne_of_not_mem req.quotHiNot.blo hm) (ne_of_not_mem req.remLoNot.blo hm)
          (ne_of_not_mem req.remHiNot.blo hm),
      req.denLoVal, lo32_ofNat]
  · rw [operand_eval_congr spec.denHi (f₂ := spec.startState.frame) fun m hm =>
        hPres m (req.denHiBelow m hm) (ne_of_not_mem req.quotLoNot.bhi hm)
          (ne_of_not_mem req.quotHiNot.bhi hm) (ne_of_not_mem req.remLoNot.bhi hm)
          (ne_of_not_mem req.remHiNot.bhi hm),
      req.denHiVal, hi32_ofNat req.divisorLt]

/-- Executing `udiv64InitCode` establishes the restoring division loop invariant at iteration 0. -/
private theorem udiv64_init {spec : Udiv64Spec} (req : Udiv64Req spec) :
    ∃ initState,
      Reaches spec.flatCtx (udiv64InitCode spec) spec.startState initState ∧
        Udiv64Inv spec 0 initState := by
  let xlo := spec.alloc.nextSlot
  let xhi := spec.alloc.nextSlot + 1
  let cnt := spec.alloc.nextSlot + 2
  let st1 := spec.startState.frame.set xlo (spec.numLo.eval spec.startState.frame)
  let st2 := st1.set xhi (spec.numHi.eval st1)
  let st7 :=
    ((((st2.set spec.quotLo 0#32).set spec.quotHi 0#32).set spec.remLo 0#32).set spec.remHi
          0#32).set
      cnt 0#32
  have hInit :
    Reaches spec.flatCtx (udiv64InitCode spec) spec.startState
      { spec.startState with frame := st7 } :=
    Reaches.of_execPure
      (by
        simp only [udiv64InitCode, execPure, seqs, Option.bind_some]
        rfl)
  have hqLo := req.quotLoLt
  have hqHi := req.quotHiLt
  have hrLo := req.remLoLt
  have hrHi := req.remHiLt
  have hZero : spec.dividend / 2 ^ 64 = 0 := Nat.div_eq_of_lt req.dividendLt
  refine
    ⟨{ spec.startState with frame := st7 }, hInit, rfl, rfl, rfl, rfl, fun k hk h1 h2 h3 h4 => by
      simp (disch := omega) [st7, st2, st1, xlo, xhi, cnt, Frame.set_slots, ite_eq_right, h1, h2,
        h3, h4],
      by simp [st7, cnt, Frame.set_slots], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := omega) only [st7, st2, st1, xlo, xhi, cnt, Frame.set_slots, ite_eq_right,
      ↓reduceIte, req.numLoVal, BitVec.shiftLeft_zero, lo32_ofNat]
  · simp (disch := omega) only [st7, st2, st1, xlo, xhi, cnt, Frame.set_slots, ite_eq_right,
      ↓reduceIte, eval_set_ne _ _ _ (fun m hm => Nat.ne_of_lt (req.numHiBelow m hm)), req.numHiVal,
      BitVec.shiftLeft_zero, hi32_ofNat req.dividendLt]
  · simp (disch := omega) only [st7, cnt, Frame.set_slots, ite_eq_right, ↓reduceIte, req.qrLoLo,
      req.qrLoHi, req.quotNe, hZero, Nat.zero_div]
    rfl
  · simp (disch := omega) only [st7, cnt, Frame.set_slots, ite_eq_right, ↓reduceIte, req.qrHiLo,
      req.qrHiHi, hZero, Nat.zero_div]
    rfl
  · simp (disch := omega) only [st7, cnt, Frame.set_slots, ite_eq_right, ↓reduceIte, req.remNe,
      hZero, Nat.zero_mod]
    rfl
  · simp (disch := omega) only [st7, cnt, Frame.set_slots, ite_eq_right, ↓reduceIte, hZero,
      Nat.zero_mod]
    rfl

/-- Pure frame produced by executing `udiv64ShiftRCode` on `fr`. -/
private def udiv64ShiftRFrame (spec : Udiv64Spec) (fr : Flat.Frame 32) : Flat.Frame 32 :=
  let topX := spec.alloc.nextSlot + 4
  let t1 := spec.alloc.nextSlot + 5
  let f1 := fr.set spec.remHi (Flat.BinOp.shl.eval (fr.slots spec.remHi) 1#32)
  let f2 := f1.set t1 (Flat.BinOp.shr.eval (f1.slots spec.remLo) 31#32)
  let f3 := f2.set spec.remHi (Flat.BinOp.bor.eval (f2.slots spec.remHi) (f2.slots t1))
  let f4 := f3.set spec.remLo (Flat.BinOp.shl.eval (f3.slots spec.remLo) 1#32)
  f4.set spec.remLo (Flat.BinOp.bor.eval (f4.slots spec.remLo) (f4.slots topX))

/-- Pure frame produced by executing `udiv64ShiftXQCode` on `fr`. -/
private def udiv64ShiftXQFrame (spec : Udiv64Spec) (fr : Flat.Frame 32) : Flat.Frame 32 :=
  let xlo := spec.alloc.nextSlot
  let xhi := spec.alloc.nextSlot + 1
  let t1 := spec.alloc.nextSlot + 5
  let f1 := fr.set t1 (Flat.BinOp.shr.eval (fr.slots xlo) 31#32)
  let f2 := f1.set xhi (Flat.BinOp.shl.eval (f1.slots xhi) 1#32)
  let f3 := f2.set xhi (Flat.BinOp.bor.eval (f2.slots xhi) (f2.slots t1))
  let f4 := f3.set xlo (Flat.BinOp.shl.eval (f3.slots xlo) 1#32)
  let f5 := f4.set t1 (Flat.BinOp.shr.eval (f4.slots spec.quotLo) 31#32)
  let f6 := f5.set spec.quotHi (Flat.BinOp.shl.eval (f5.slots spec.quotHi) 1#32)
  let f7 := f6.set spec.quotHi (Flat.BinOp.bor.eval (f6.slots spec.quotHi) (f6.slots t1))
  f7.set spec.quotLo (Flat.BinOp.shl.eval (f7.slots spec.quotLo) 1#32)

/-- Executing `udiv64ShiftRCode` shifts the 64-bit remainder left by 1 and shifts in `topX`. -/
private theorem udiv64_shift_r_limbs {spec : Udiv64Spec} {iter : Nat} {sTop : Flat.State 32}
    (req : Udiv64Req spec) (hMath : Udiv64StepMath spec.dividend spec.divisor iter)
    (hSlots :
      sTop.frame.slots (spec.alloc.nextSlot + 4) =
          BitVec.ofNat 32 ((BitVec.ofNat 64 spec.dividend <<< iter).toNat / 2 ^ 63) ∧
        sTop.frame.slots spec.remLo =
          lo32 (BitVec.ofNat 64 ((spec.dividend / 2 ^ (64 - iter)) % spec.divisor)) ∧
        sTop.frame.slots spec.remHi =
          hi32 (BitVec.ofNat 64 ((spec.dividend / 2 ^ (64 - iter)) % spec.divisor))) :
    let fR := udiv64ShiftRFrame spec sTop.frame
    let rNext :=
      2 * ((spec.dividend / 2 ^ (64 - iter)) % spec.divisor) +
        (BitVec.ofNat 64 spec.dividend <<< iter).toNat / 2 ^ 63
    fR.slots spec.remLo = lo32 (BitVec.ofNat 64 rNext) ∧
      fR.slots spec.remHi = hi32 (BitVec.ofNat 64 rNext) := by
  have hrLo := req.remLoLt
  have hrHi := req.remHiLt
  have hTopLt : (BitVec.ofNat 64 spec.dividend <<< iter).toNat / 2 ^ 63 < 2 := by
    have := (BitVec.ofNat 64 spec.dividend <<< iter).isLt
    omega
  have hPair :=
    (pair64_shl1_or (BitVec.ofNat 64 ((spec.dividend / 2 ^ (64 - iter)) % spec.divisor))
          hTopLt).trans
      (shl1_or_ofNat64 hMath.remLt63 hTopLt)
  refine ⟨?_, ?_⟩
  · simp (disch := omega) only [udiv64ShiftRFrame, Frame.set_slots, ite_eq_right, ↓reduceIte,
      req.remNe, hSlots.2.1, hSlots.1, Flat.BinOp.eval]
    rw [← hPair, lo32_pair64]
    rfl
  · simp (disch := omega) only [udiv64ShiftRFrame, Frame.set_slots, ite_eq_right, ↓reduceIte,
      req.remNe, req.remNe.symm, hSlots.2.1, hSlots.2.2, Flat.BinOp.eval]
    rw [← hPair, hi32_pair64]
    rfl

/-- Executing `udiv64ShiftXQCode` shifts the remaining 64-bit dividend and quotient left by 1. -/
private theorem udiv64_shift_xq_limbs {spec : Udiv64Spec} {iter : Nat} {fR : Flat.Frame 32}
    (req : Udiv64Req spec) (hMath : Udiv64StepMath spec.dividend spec.divisor iter)
    (hSlots :
      (fR.slots spec.alloc.nextSlot = lo32 (BitVec.ofNat 64 spec.dividend <<< iter) ∧
          fR.slots (spec.alloc.nextSlot + 1) = hi32 (BitVec.ofNat 64 spec.dividend <<< iter)) ∧
        fR.slots spec.quotLo =
          lo32 (BitVec.ofNat 64 ((spec.dividend / 2 ^ (64 - iter)) / spec.divisor)) ∧
        fR.slots spec.quotHi =
          hi32 (BitVec.ofNat 64 ((spec.dividend / 2 ^ (64 - iter)) / spec.divisor))) :
    let fQ := udiv64ShiftXQFrame spec fR
    fQ.slots spec.alloc.nextSlot = lo32 (BitVec.ofNat 64 spec.dividend <<< (iter + 1)) ∧
      fQ.slots (spec.alloc.nextSlot + 1) = hi32 (BitVec.ofNat 64 spec.dividend <<< (iter + 1)) ∧
      fQ.slots spec.quotLo =
        lo32 (BitVec.ofNat 64 (2 * ((spec.dividend / 2 ^ (64 - iter)) / spec.divisor))) ∧
      fQ.slots spec.quotHi =
        hi32 (BitVec.ofNat 64 (2 * ((spec.dividend / 2 ^ (64 - iter)) / spec.divisor))) := by
  have hqLo := req.quotLoLt
  have hqHi := req.quotHiLt
  have hXPair :
    pair64 (lo32 (BitVec.ofNat 64 spec.dividend <<< iter) <<< 1)
        ((hi32 (BitVec.ofNat 64 spec.dividend <<< iter) <<< 1) |||
          (lo32 (BitVec.ofNat 64 spec.dividend <<< iter) >>> 31)) =
      BitVec.ofNat 64 spec.dividend <<< (iter + 1) := by
    rw [pair64_shl_lt32 _ (k := 1) (by omega) (by omega), BitVec.shiftLeft_add]
  have hQPair :
    pair64 (lo32 (BitVec.ofNat 64 ((spec.dividend / 2 ^ (64 - iter)) / spec.divisor)) <<< 1)
        ((hi32 (BitVec.ofNat 64 ((spec.dividend / 2 ^ (64 - iter)) / spec.divisor)) <<< 1) |||
          (lo32 (BitVec.ofNat 64 ((spec.dividend / 2 ^ (64 - iter)) / spec.divisor)) >>> 31)) =
      BitVec.ofNat 64 (2 * ((spec.dividend / 2 ^ (64 - iter)) / spec.divisor)) := by
    have h := shl1_or_ofNat64 (b := 0) hMath.quotLt63 (by omega)
    rw [BitVec.or_zero, Nat.add_zero] at h
    exact (pair64_shl_lt32 _ (k := 1) (by omega) (by omega)).trans h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp (disch := omega) only [udiv64ShiftXQFrame, Frame.set_slots, ite_eq_right, ↓reduceIte,
      hSlots.1.1, Flat.BinOp.eval]
    rw [← hXPair, lo32_pair64]
    rfl
  · simp (disch := omega) only [udiv64ShiftXQFrame, Frame.set_slots, ite_eq_right, ↓reduceIte,
      hSlots.1.1, hSlots.1.2, Flat.BinOp.eval]
    rw [← hXPair, hi32_pair64]
    rfl
  · simp (disch := omega) only [udiv64ShiftXQFrame, Frame.set_slots, ite_eq_right, ↓reduceIte,
      req.quotNe, hSlots.2.1, Flat.BinOp.eval]
    rw [← hQPair, lo32_pair64]
    rfl
  · simp (disch := omega) only [udiv64ShiftXQFrame, Frame.set_slots, ite_eq_right, ↓reduceIte,
      req.quotNe, req.quotNe.symm, hSlots.2.1, hSlots.2.2, Flat.BinOp.eval]
    rw [← hQPair, hi32_pair64]
    rfl

/-- Pure-execution witness for `udiv64ShiftRCode` and `udiv64ShiftXQCode`. -/
private theorem udiv64_shift_exec (spec : Udiv64Spec) (fr : Flat.Frame 32) :
    execPure fr (udiv64ShiftRCode spec) = some (udiv64ShiftRFrame spec fr) ∧
      execPure (udiv64ShiftRFrame spec fr) (udiv64ShiftXQCode spec) =
        some (udiv64ShiftXQFrame spec (udiv64ShiftRFrame spec fr)) := by
  refine ⟨?_, ?_⟩
  · simp only [udiv64ShiftRCode, udiv64ShiftRFrame, execPure, seqs, Option.bind_some]
    rfl
  · simp only [udiv64ShiftXQCode, udiv64ShiftXQFrame, execPure, seqs, Option.bind_some]
    rfl

/-- The shift prefix of one restoring division iteration reaches `Udiv64Shifted`. -/
private theorem udiv64_shift_phase {spec : Udiv64Spec} {iter : Nat} {sTk : Flat.State 32}
    (req : Udiv64Req spec) (hMath : Udiv64StepMath spec.dividend spec.divisor iter)
    (hInv :
      Udiv64Inv spec iter { sTk with cost := spec.startState.cost + iter } ∧
        sTk.cost = spec.startState.cost + (iter + 1)) :
    ∃ sShift,
      Reaches spec.flatCtx
          (seqs
            [.bin (spec.alloc.nextSlot + 4) .shr (.slot (spec.alloc.nextSlot + 1)) (.imm 31),
              .bin spec.remHi .shl (.slot spec.remHi) (.imm 1),
              .bin (spec.alloc.nextSlot + 5) .shr (.slot spec.remLo) (.imm 31),
              .bin spec.remHi .bor (.slot spec.remHi) (.slot (spec.alloc.nextSlot + 5)),
              .bin spec.remLo .shl (.slot spec.remLo) (.imm 1),
              .bin spec.remLo .bor (.slot spec.remLo) (.slot (spec.alloc.nextSlot + 4)),
              .bin (spec.alloc.nextSlot + 5) .shr (.slot spec.alloc.nextSlot) (.imm 31),
              .bin (spec.alloc.nextSlot + 1) .shl (.slot (spec.alloc.nextSlot + 1)) (.imm 1),
              .bin (spec.alloc.nextSlot + 1) .bor (.slot (spec.alloc.nextSlot + 1))
                (.slot (spec.alloc.nextSlot + 5)),
              .bin spec.alloc.nextSlot .shl (.slot spec.alloc.nextSlot) (.imm 1),
              .bin (spec.alloc.nextSlot + 5) .shr (.slot spec.quotLo) (.imm 31),
              .bin spec.quotHi .shl (.slot spec.quotHi) (.imm 1),
              .bin spec.quotHi .bor (.slot spec.quotHi) (.slot (spec.alloc.nextSlot + 5)),
              .bin spec.quotLo .shl (.slot spec.quotLo) (.imm 1)])
          sTk sShift ∧
        Udiv64Shifted spec iter sShift := by
  let n := spec.alloc.nextSlot
  have hInv0 := hInv.1
  let sTop : Flat.State 32 :=
    { sTk with
      frame := sTk.frame.set (n + 4) (Flat.BinOp.shr.eval (sTk.frame.slots (n + 1)) 31#32) }
  have hTopXVal :
    sTop.frame.slots (n + 4) =
      BitVec.ofNat 32 ((BitVec.ofNat 64 spec.dividend <<< iter).toNat / 2 ^ 63) := by
    simp only [sTop, set_slots_self, Flat.BinOp.eval,
      show sTk.frame.slots (n + 1) = hi32 (BitVec.ofNat 64 spec.dividend <<< iter) from
          hInv0.xhiVal]
    exact hi32_shr31 (BitVec.ofNat 64 spec.dividend <<< iter)
  let fR := udiv64ShiftRFrame spec sTop.frame
  let fQ := udiv64ShiftXQFrame spec fR
  have hex := udiv64_shift_exec spec sTop.frame
  have hKeepR :
    ∀ k, k ≠ spec.remLo → k ≠ spec.remHi → k ≠ n + 4 → k ≠ n + 5 → fR.slots k = sTk.frame.slots k :=
    fun k h1 h2 h4 h5 =>
    (execPure_slots hex.1 (by simp [udiv64ShiftRCode, pureWrites, seqs, h1, h2, h5, n])).trans
      (set_slots_ne h4)
  have hKeepQ :
    ∀ k,
      k ≠ spec.quotLo → k ≠ spec.quotHi → k ≠ n → k ≠ n + 1 → k ≠ n + 5 → fQ.slots k = fR.slots k :=
    fun k h1 h2 h3 h4 h5 =>
    execPure_slots hex.2 (by simp [udiv64ShiftXQCode, pureWrites, seqs, h1, h2, h3, h4, h5, n])
  have hrLo := req.remLoLt
  have hrHi := req.remHiLt
  have hqLo := req.quotLoLt
  have hqHi := req.quotHiLt
  have hKeepRBase : ∀ k, k < n → k ≠ spec.remLo → k ≠ spec.remHi → fR.slots k = sTk.frame.slots k :=
    fun k hk h1 h2 => hKeepR k h1 h2 (by omega) (by omega)
  have hKeepQBase : ∀ k, k < n → k ≠ spec.quotLo → k ≠ spec.quotHi → fQ.slots k = fR.slots k :=
    fun k hk h1 h2 => hKeepQ k h1 h2 (by omega) (by omega) (by omega)
  have hRLimbs :=
    udiv64_shift_r_limbs req hMath
      ⟨hTopXVal, (set_slots_ne (by omega)).trans hInv0.rloVal,
        (set_slots_ne (by omega)).trans hInv0.rhiVal⟩
  have hQLimbs :=
    udiv64_shift_xq_limbs req hMath
      ⟨⟨(hKeepR n (by omega) (by omega) (by omega) (by omega)).trans hInv0.xloVal,
          (hKeepR (n + 1) (by omega) (by omega) (by omega) (by omega)).trans hInv0.xhiVal⟩,
        (hKeepRBase spec.quotLo hqLo req.qrLoLo req.qrLoHi).trans hInv0.qloVal,
        (hKeepRBase spec.quotHi hqHi req.qrHiLo req.qrHiHi).trans hInv0.qhiVal⟩
  refine
    ⟨{ sTop with frame := fQ },
      Reaches.seqs_cons (Reaches.bin sTk (n + 4) .shr (.slot (n + 1)) (.imm 31))
        (Reaches.seqs_append (Reaches.of_execPure hex.1) (Reaches.of_execPure hex.2)),
      (execPure_dataAddr hex.2).trans ((execPure_dataAddr hex.1).trans hInv0.dataAddr), hInv0.mem,
      hInv0.world, hInv.2, fun k hk h1 h2 h3 h4 =>
      (hKeepQBase k hk h1 h2).trans
        ((hKeepRBase k hk h3 h4).trans (hInv0.preserved k hk h1 h2 h3 h4)),
      (hKeepQ (n + 2) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        ((hKeepR (n + 2) (by omega) (by omega) (by omega) (by omega)).trans hInv0.cntVal),
      hQLimbs.1, hQLimbs.2.1, hQLimbs.2.2.1, hQLimbs.2.2.2,
      (hKeepQBase spec.remLo hrLo req.qrLoLo.symm req.qrHiLo.symm).trans hRLimbs.1,
      (hKeepQBase spec.remHi hrHi req.qrLoHi.symm req.qrHiHi.symm).trans hRLimbs.2⟩

/-- Pure-execution frame produced by `udiv64GeCode` for 64-bit operands `d` and `r'`. -/
private def udiv64GeFrame (spec : Udiv64Spec) (fr : Flat.Frame 32) (d r' : BitVec 64) :
    Flat.Frame 32 :=
  let vGe := Flat.BinOp.ult.eval (hi32 d) (hi32 r')
  let vEq := Flat.BinOp.eq.eval (hi32 d) (hi32 r')
  let vLe := Flat.BinOp.ule.eval (lo32 d) (lo32 r')
  let vAnd := vEq &&& vLe
  let n := spec.alloc.nextSlot
  ((((fr.set (n + 7) vGe).set (n + 8) vEq).set (n + 9) vLe).set (n + 6) vAnd).set (n + 7)
    (vGe ||| vAnd)

/-- Pure-execution witness for `udiv64GeCode` on a frame holding the shifted remainder and divisor. -/
private theorem udiv64_ge_exec {spec : Udiv64Spec} {iter : Nat} {sShift : Flat.State 32}
    (req : Udiv64Req spec) (hShift : Udiv64Shifted spec iter sShift) :
    let d := BitVec.ofNat 64 spec.divisor
    let r' :=
      BitVec.ofNat 64
        (2 * ((spec.dividend / 2 ^ (64 - iter)) % spec.divisor) +
          (BitVec.ofNat 64 spec.dividend <<< iter).toNat / 2 ^ 63)
    execPure sShift.frame (udiv64GeCode spec) = some (udiv64GeFrame spec sShift.frame d r') := by
  have hDen0 := udiv64_eval_den req hShift.preserved
  have hrLo := req.remLoLt
  have hrHi := req.remHiLt
  have hEvalGe :
    ∀ {f : Flat.Frame 32} {op : Flat.Operand} {k : Nat} {v : Word 32},
      (∀ m ∈ operandSlots op, m < spec.alloc.nextSlot) →
        spec.alloc.nextSlot ≤ k → op.eval (f.set k v) = op.eval f :=
    fun hBel hk => eval_set_ne _ _ _ (operand_ne_of_below_ge hBel hk)
  unfold udiv64GeCode udiv64GeFrame
  refine
    execPure_seq (execPure_bin ?_)
      (execPure_seq (execPure_bin ?_)
        (execPure_seq (execPure_bin ?_) (execPure_seq (execPure_bin ?_) (execPure_bin ?_))))
  all_goals
    simp (disch := omega) only [eval_slot, set_slots_self, set_slots_ne, hEvalGe req.denHiBelow,
      hEvalGe req.denLoBelow, hDen0.1, hDen0.2, hShift.rloVal, hShift.rhiVal]
  all_goals rfl

/-- Evaluating `udiv64GeCode` computes the `divisor ≤ r'` flag and reaches `Udiv64PreSub`. -/
private theorem udiv64_ge_phase {spec : Udiv64Spec} {iter : Nat} {sShift : Flat.State 32}
    (req : Udiv64Req spec) (hMath : Udiv64StepMath spec.dividend spec.divisor iter)
    (hShift : Udiv64Shifted spec iter sShift) :
    ∃ sGe, Reaches spec.flatCtx (udiv64GeCode spec) sShift sGe ∧ Udiv64PreSub spec iter sGe := by
  let d := BitVec.ofNat 64 spec.divisor
  let r' :=
    BitVec.ofNat 64
      (2 * ((spec.dividend / 2 ^ (64 - iter)) % spec.divisor) +
        (BitVec.ofNat 64 spec.dividend <<< iter).toNat / 2 ^ 63)
  let n := spec.alloc.nextSlot
  let f5 := udiv64GeFrame spec sShift.frame d r'
  have hexGe : execPure sShift.frame (udiv64GeCode spec) = some f5 := udiv64_ge_exec req hShift
  have hKeep : ∀ k, k < n + 6 → f5.slots k = sShift.frame.slots k := fun k hk =>
    execPure_slots hexGe
      (by
        simp [udiv64GeCode, pureWrites, seqs]
        omega)
  have hGeVal :
    f5.slots (n + 7) =
      BitVec.ofNat 32
        (if
            spec.divisor ≤
              2 * ((spec.dividend / 2 ^ (64 - iter)) % spec.divisor) +
                (BitVec.ofNat 64 spec.dividend <<< iter).toNat / 2 ^ 63 then
          1
        else 0) := by
    rw [show
        f5.slots (n + 7) =
          (Flat.BinOp.ult.eval (hi32 d) (hi32 r') |||
            (Flat.BinOp.eq.eval (hi32 d) (hi32 r') &&& Flat.BinOp.ule.eval (lo32 d) (lo32 r')))
        from set_slots_self,
      pair64_cmp_ule]
    simp only [d, r', Flat.BinOp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt req.divisorLt,
      Nat.mod_eq_of_lt hMath.remShiftLt64]
    split <;> rfl
  exact
    ⟨{ sShift with frame := f5 }, Reaches.of_execPure hexGe,
      ⟨(execPure_dataAddr hexGe).trans hShift.dataAddr, hShift.mem, hShift.world, hShift.cost,
        fun k hk h1 h2 h3 h4 => (hKeep k (by omega)).trans (hShift.preserved k hk h1 h2 h3 h4),
        (hKeep _ (by omega)).trans hShift.cntVal, (hKeep _ (by omega)).trans hShift.xloVal,
        (hKeep _ (by omega)).trans hShift.xhiVal,
        (hKeep _ (Nat.lt_trans req.quotLoLt (by omega))).trans hShift.qloVal,
        (hKeep _ (Nat.lt_trans req.quotHiLt (by omega))).trans hShift.qhiVal,
        (hKeep _ (Nat.lt_trans req.remLoLt (by omega))).trans hShift.rloVal,
        (hKeep _ (Nat.lt_trans req.remHiLt (by omega))).trans hShift.rhiVal⟩,
      hGeVal⟩

/-- Outcome of the conditional subtract step in `udiv64_sub_branch`. This is proof-only evidence. -/
private structure Udiv64SubOut (spec : Udiv64Spec) (iter : Nat) (code : Flat.Stmt)
    (sGe sAfter : Flat.State 32) : Prop where
  /-- subtraction code reaches `sAfter` -/
  reach : Reaches spec.flatCtx code sGe sAfter
  /-- incrementing the counter restores the loop invariant for `iter + 1` -/
  nextInv :
    Udiv64Inv spec (iter + 1)
      { sAfter with
        frame := sAfter.frame.set (spec.alloc.nextSlot + 2) (BitVec.ofNat 32 (iter + 1)) }
  /-- loop counter slot still holds `iter` before the increment -/
  cntVal : sAfter.frame.slots (spec.alloc.nextSlot + 2) = BitVec.ofNat 32 iter

/-- Pure frame produced by executing `udiv64SubCode` from `sGe`. -/
private def udiv64SubFrame (spec : Udiv64Spec) (sGe : Flat.State 32) : Flat.Frame 32 :=
  let brw := spec.alloc.nextSlot + 10
  let f1 :=
    sGe.frame.set brw (Flat.BinOp.ult.eval (sGe.frame.slots spec.remLo) (spec.denLo.eval sGe.frame))
  let f2 := f1.set spec.remLo (Flat.BinOp.sub.eval (f1.slots spec.remLo) (spec.denLo.eval f1))
  let f3 := f2.set spec.remHi (Flat.BinOp.sub.eval (f2.slots spec.remHi) (spec.denHi.eval f2))
  let f4 := f3.set spec.remHi (Flat.BinOp.sub.eval (f3.slots spec.remHi) (f3.slots brw))
  f4.set spec.quotLo (Flat.BinOp.bor.eval (f4.slots spec.quotLo) 1#32)

/-- Algebraic limb identities for the next remainder and quotient when the subtract branch is
taken. -/
private theorem udiv64_sub_taken_pairs {dividend divisor iter : Nat}
    (hMath : Udiv64StepMath dividend divisor iter)
    (hle :
      divisor ≤
        2 * ((dividend / 2 ^ (64 - iter)) % divisor) +
          (BitVec.ofNat 64 dividend <<< iter).toNat / 2 ^ 63) :
    pair64
          (lo32
              (BitVec.ofNat 64
                (2 * ((dividend / 2 ^ (64 - iter)) % divisor) +
                  (BitVec.ofNat 64 dividend <<< iter).toNat / 2 ^ 63)) -
            lo32 (BitVec.ofNat 64 divisor))
          (hi32
              (BitVec.ofNat 64
                (2 * ((dividend / 2 ^ (64 - iter)) % divisor) +
                  (BitVec.ofNat 64 dividend <<< iter).toNat / 2 ^ 63)) -
            hi32 (BitVec.ofNat 64 divisor) -
            borrow32
              (lo32
                (BitVec.ofNat 64
                  (2 * ((dividend / 2 ^ (64 - iter)) % divisor) +
                    (BitVec.ofNat 64 dividend <<< iter).toNat / 2 ^ 63)))
              (lo32 (BitVec.ofNat 64 divisor))) =
        BitVec.ofNat 64 ((dividend / 2 ^ (64 - (iter + 1))) % divisor) ∧
      pair64 (lo32 (BitVec.ofNat 64 (2 * ((dividend / 2 ^ (64 - iter)) / divisor))) ||| 1#32)
          (hi32 (BitVec.ofNat 64 (2 * ((dividend / 2 ^ (64 - iter)) / divisor)))) =
        BitVec.ofNat 64 ((dividend / 2 ^ (64 - (iter + 1))) / divisor) := by
  refine ⟨?_, ?_⟩
  · rw [pair64_sub_borrow, sub_ofNat64_of_le hMath.remShiftLt64 hle, ← hMath.remNext,
      ite_eq_left hle]
  · have h0 := shl1_or_ofNat64 (b := 0) hMath.quotLt63 (by omega)
    rw [BitVec.or_zero, Nat.add_zero] at h0
    have h1 := shl1_or_ofNat64 (b := 1) hMath.quotLt63 (by omega)
    have hOr := pair64_or (BitVec.ofNat 64 (2 * ((dividend / 2 ^ (64 - iter)) / divisor))) 1#64
    rw [← hMath.quotNext, ite_eq_left hle, ← h1, h0]
    simpa [lo32, hi32] using hOr

/-- Post-branch frame with the incremented loop counter after `udiv64SubFrame`. -/
private def udiv64SubNextFrame (spec : Udiv64Spec) (iter : Nat) (sGe : Flat.State 32) :
    Flat.Frame 32 :=
  (udiv64SubFrame spec sGe).set (spec.alloc.nextSlot + 2) (BitVec.ofNat 32 (iter + 1))

/-- Quotient and remainder limb values in `udiv64SubNextFrame` when the subtract branch is
taken. -/
private theorem udiv64_sub_taken_limbs {spec : Udiv64Spec} {iter : Nat} {sGe : Flat.State 32}
    (req : Udiv64Req spec) (hMath : Udiv64StepMath spec.dividend spec.divisor iter)
    (hState :
      Udiv64PreSub spec iter sGe ∧
        spec.divisor ≤
          2 * ((spec.dividend / 2 ^ (64 - iter)) % spec.divisor) +
            (BitVec.ofNat 64 spec.dividend <<< iter).toNat / 2 ^ 63) :
    (udiv64SubNextFrame spec iter sGe).slots spec.quotLo =
        lo32 (BitVec.ofNat 64 ((spec.dividend / 2 ^ (64 - (iter + 1))) / spec.divisor)) ∧
      (udiv64SubNextFrame spec iter sGe).slots spec.quotHi =
        hi32 (BitVec.ofNat 64 ((spec.dividend / 2 ^ (64 - (iter + 1))) / spec.divisor)) ∧
      (udiv64SubNextFrame spec iter sGe).slots spec.remLo =
        lo32 (BitVec.ofNat 64 ((spec.dividend / 2 ^ (64 - (iter + 1))) % spec.divisor)) ∧
      (udiv64SubNextFrame spec iter sGe).slots spec.remHi =
        hi32 (BitVec.ofNat 64 ((spec.dividend / 2 ^ (64 - (iter + 1))) % spec.divisor)) := by
  have hSh := hState.1.shifted
  have hPairs := udiv64_sub_taken_pairs hMath hState.2
  let brw := spec.alloc.nextSlot + 10
  let f1 :=
    sGe.frame.set brw (Flat.BinOp.ult.eval (sGe.frame.slots spec.remLo) (spec.denLo.eval sGe.frame))
  let f2 := f1.set spec.remLo (Flat.BinOp.sub.eval (f1.slots spec.remLo) (spec.denLo.eval f1))
  have hDen0 := udiv64_eval_den req hSh.preserved
  have hDenLo1 : spec.denLo.eval f1 = lo32 (BitVec.ofNat 64 spec.divisor) :=
    (udiv64_eval_den req (cur := { sGe with frame := f1 }) fun k hk h1 h2 h3 h4 => by
        simpa [f1, Frame.set_slots, show k ≠ brw by omega] using hSh.preserved k hk h1 h2 h3 h4).1
  have hDenHi2 : spec.denHi.eval f2 = hi32 (BitVec.ofNat 64 spec.divisor) :=
    (udiv64_eval_den req (cur := { sGe with frame := f2 }) fun k hk h1 h2 h3 h4 => by
        simpa [f2, f1, Frame.set_slots, h3, show k ≠ brw by omega] using
          hSh.preserved k hk h1 h2 h3 h4).2
  have hqLo := req.quotLoLt
  have hqHi := req.quotHiLt
  have hrLo := req.remLoLt
  have hrHi := req.remHiLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp (disch := omega) only [udiv64SubNextFrame, udiv64SubFrame, Frame.set_slots, ite_eq_right,
      ↓reduceIte, req.qrLoHi, req.qrLoLo, hSh.qloVal, Flat.BinOp.eval]
    rw [← hPairs.2, lo32_pair64]
  · simp (disch := omega) only [udiv64SubNextFrame, udiv64SubFrame, Frame.set_slots, ite_eq_right,
      ↓reduceIte, req.quotNe.symm, req.qrHiHi, req.qrHiLo, hSh.qhiVal]
    rw [← hPairs.2, hi32_pair64]
  · dsimp only [udiv64SubNextFrame, udiv64SubFrame]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, req.qrLoLo.symm,
      req.remNe]
    rw [show spec.denLo.eval f1 = _ from hDenLo1, hSh.rloVal]
    change lo32 _ - lo32 _ = _
    rw [← hPairs.1, lo32_pair64]
  · let f3 := f2.set spec.remHi (Flat.BinOp.sub.eval (f2.slots spec.remHi) (spec.denHi.eval f2))
    let f4 := f3.set spec.remHi (Flat.BinOp.sub.eval (f3.slots spec.remHi) (f3.slots brw))
    let f5 := f4.set spec.quotLo (Flat.BinOp.bor.eval (f4.slots spec.quotLo) 1#32)
    change (f5.set (spec.alloc.nextSlot + 2) (BitVec.ofNat 32 (iter + 1))).slots spec.remHi = _
    simp (disch := omega) only [f5, f4, f3, Frame.set_slots, ite_eq_right, ↓reduceIte,
      req.qrLoHi.symm, hDenHi2]
    simp (disch := omega) only [f2, f1, brw, Frame.set_slots, ite_eq_right, ↓reduceIte,
      req.remNe.symm, hDen0.1, hSh.rhiVal, hSh.rloVal]
    change hi32 _ - hi32 _ - borrow32 (lo32 _) (lo32 _) = _
    rw [← hPairs.1, hi32_pair64]

/-- Executes the taken subtraction branch of one restoring division iteration. -/
private theorem udiv64_sub_taken {spec : Udiv64Spec} {iter : Nat} {sGe : Flat.State 32}
    (req : Udiv64Req spec) (hMath : Udiv64StepMath spec.dividend spec.divisor iter)
    (hState :
      Udiv64PreSub spec iter sGe ∧
        spec.divisor ≤
          2 * ((spec.dividend / 2 ^ (64 - iter)) % spec.divisor) +
            (BitVec.ofNat 64 spec.dividend <<< iter).toNat / 2 ^ 63) :
    ∃ sAfter, Udiv64SubOut spec iter (udiv64SubCode spec) sGe sAfter := by
  have hSh := hState.1.shifted
  have hqLo := req.quotLoLt
  have hrLo := req.remLoLt
  have hrHi := req.remHiLt
  let brw := spec.alloc.nextSlot + 10
  let cnt := spec.alloc.nextSlot + 2
  let f5 := udiv64SubFrame spec sGe
  have hexSub : execPure sGe.frame (udiv64SubCode spec) = some f5 := by
    simp only [udiv64SubCode, udiv64SubFrame, execPure, seqs, Option.bind_some, f5]
    rfl
  have hKeep :
    ∀ k,
      k ≠ spec.quotLo →
        k ≠ spec.remLo → k ≠ spec.remHi → k ≠ brw → f5.slots k = sGe.frame.slots k :=
    fun k h1 h2 h3 h4 =>
    execPure_slots hexSub (by simp [udiv64SubCode, pureWrites, seqs, h1, h2, h3, h4, brw])
  have hLimbs := udiv64_sub_taken_limbs req hMath hState
  refine
    ⟨{ sGe with frame := f5 }, Reaches.of_execPure hexSub,
      ⟨(execPure_dataAddr hexSub).trans hSh.dataAddr, hSh.mem, hSh.world, hSh.cost,
        fun k hk h1 h2 h3 h4 => by
        rw [Frame.set_slots, ite_eq_right (by omega), hKeep k h1 h3 h4 (by omega)]
        exact hSh.preserved k hk h1 h2 h3 h4, by simp [Frame.set_slots], by
        rw [Frame.set_slots, ite_eq_right (by omega),
          hKeep _ (by omega) (by omega) (by omega) (by omega)]
        exact hSh.xloVal, by
        rw [Frame.set_slots, ite_eq_right (by omega),
          hKeep _ (by omega) (by omega) (by omega) (by omega)]
        exact hSh.xhiVal, hLimbs.1, hLimbs.2.1, hLimbs.2.2.1, hLimbs.2.2.2⟩,
      (hKeep cnt (by omega) (by omega) (by omega) (by omega)).trans hSh.cntVal⟩

/-- Executes the conditional subtraction branch of one restoring division iteration. -/
private theorem udiv64_sub_branch {spec : Udiv64Spec} {iter : Nat} {sGe : Flat.State 32}
    (req : Udiv64Req spec) (hMath : Udiv64StepMath spec.dividend spec.divisor iter)
    (hPre : Udiv64PreSub spec iter sGe) :
    ∃ sAfter,
      Udiv64SubOut spec iter (.ite (.slot (spec.alloc.nextSlot + 7)) (udiv64SubCode spec) .skip) sGe
        sAfter := by
  have hSh := hPre.shifted
  have hqLo := req.quotLoLt
  have hqHi := req.quotHiLt
  have hrLo := req.remLoLt
  have hrHi := req.remHiLt
  by_cases hle :
    spec.divisor ≤
      2 * ((spec.dividend / 2 ^ (64 - iter)) % spec.divisor) +
        (BitVec.ofNat 64 spec.dividend <<< iter).toNat / 2 ^ 63
  · obtain ⟨sAfter, hOut⟩ := udiv64_sub_taken req hMath ⟨hPre, hle⟩
    have hGe1 : sGe.frame.slots (spec.alloc.nextSlot + 7) = 1#32 := by
      rw [hPre.geVal, ite_eq_left hle]
    exact
      ⟨sAfter, Reaches.ite_true (by simp [Flat.Operand.eval, hGe1]) hOut.reach, hOut.nextInv,
        hOut.cntVal⟩
  · have hGe0 : sGe.frame.slots (spec.alloc.nextSlot + 7) = 0#32 := by
      rw [hPre.geVal, ite_eq_right hle]
    refine
      ⟨sGe, Reaches.ite_false (by simp [Flat.Operand.eval, hGe0]) (Reaches.skip sGe),
        ⟨hSh.dataAddr, hSh.mem, hSh.world, hSh.cost, fun k hk h1 h2 h3 h4 => by
          simpa [Frame.set_slots, show k ≠ spec.alloc.nextSlot + 2 by omega] using
            hSh.preserved k hk h1 h2 h3 h4,
          by simp [Frame.set_slots], by simpa [Frame.set_slots] using hSh.xloVal, by
          simpa [Frame.set_slots] using hSh.xhiVal, by
          rw [← hMath.quotNext, ite_eq_right hle]
          simpa [Frame.set_slots, show spec.quotLo ≠ spec.alloc.nextSlot + 2 by omega] using
            hSh.qloVal,
          by
          rw [← hMath.quotNext, ite_eq_right hle]
          simpa [Frame.set_slots, show spec.quotHi ≠ spec.alloc.nextSlot + 2 by omega] using
            hSh.qhiVal,
          by
          rw [← hMath.remNext, ite_eq_right hle]
          simpa [Frame.set_slots, show spec.remLo ≠ spec.alloc.nextSlot + 2 by omega] using
            hSh.rloVal,
          by
          rw [← hMath.remNext, ite_eq_right hle]
          simpa [Frame.set_slots, show spec.remHi ≠ spec.alloc.nextSlot + 2 by omega] using
            hSh.rhiVal⟩,
        hSh.cntVal⟩

/-- Updating the loop-test temporary slot preserves `Udiv64Inv`. -/
private theorem udiv64_inv_set_test {spec : Udiv64Spec} {iter : Nat} {cur : Flat.State 32}
    (req : Udiv64Req spec) (hInv : Udiv64Inv spec iter cur) (v : Word 32) :
    Udiv64Inv spec iter { cur with frame := cur.frame.set (spec.alloc.nextSlot + 3) v } := by
  have hqLo := req.quotLoLt
  have hqHi := req.quotHiLt
  have hrLo := req.remLoLt
  have hrHi := req.remHiLt
  refine
    ⟨hInv.dataAddr, hInv.mem, hInv.world, hInv.cost, fun k hk h1 h2 h3 h4 => by
      simpa [Frame.set_slots, show k ≠ spec.alloc.nextSlot + 3 by omega] using
        hInv.preserved k hk h1 h2 h3 h4,
      by simpa [Frame.set_slots] using hInv.cntVal, by simpa [Frame.set_slots] using hInv.xloVal, by
      simpa [Frame.set_slots] using hInv.xhiVal, by
      simpa [Frame.set_slots, show spec.quotLo ≠ spec.alloc.nextSlot + 3 by omega] using
        hInv.qloVal,
      by
      simpa [Frame.set_slots, show spec.quotHi ≠ spec.alloc.nextSlot + 3 by omega] using
        hInv.qhiVal,
      by
      simpa [Frame.set_slots, show spec.remLo ≠ spec.alloc.nextSlot + 3 by omega] using hInv.rloVal,
      by
      simpa [Frame.set_slots, show spec.remHi ≠ spec.alloc.nextSlot + 3 by omega] using hInv.rhiVal⟩

/-- Loop exit condition for `udiv64_loop_step`. Proof-only evidence. -/
private structure Udiv64LoopExit (spec : Udiv64Spec) (cur : Flat.State 32) (out : Flat.Outcome 32) :
    Prop where
  /-- loop body ends with `out` -/
  ends : Ends spec.flatCtx (udiv64LoopBody spec) cur out
  /-- outcome is not a loop-continue branch -/
  notContinue : ∀ s', out ≠ .branch 0 s'
  /-- exit state carries the iteration-64 invariant -/
  done : ∃ endState, out = .branch 1 endState ∧ Udiv64Inv spec 64 endState

/-- Executes one continuing iteration (`iter < 64`) of `udiv64LoopBody`. -/
private theorem udiv64_loop_step_iter {spec : Udiv64Spec} (req : Udiv64Req spec) {iter : Nat}
    {cur : Flat.State 32} (hilt : iter < 64) (hInv : Udiv64Inv spec iter cur) :
    ∃ next,
      Ends spec.flatCtx (udiv64LoopBody spec) cur (.branch 0 next) ∧
        Udiv64Inv spec (iter + 1) next := by
  let cnt := spec.alloc.nextSlot + 2
  let test := spec.alloc.nextSlot + 3
  have hTest := Reaches.bin (ctx := spec.flatCtx) cur test .ult (.slot cnt) (.imm 64)
  let s0 :=
    { cur with frame := cur.frame.set test (Flat.BinOp.ult.eval (cur.frame.slots cnt) 64#32) }
  have hInv0 : Udiv64Inv spec iter s0 := udiv64_inv_set_test req hInv _
  have hTest1 : s0.frame.slots test = 1#32 := by
    simp [s0, cnt, Frame.set_slots, hInv.cntVal, Flat.BinOp.eval, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : iter < 2 ^ 32), hilt]
  have hSkip : Reaches spec.flatCtx (.ite (.slot test) .skip (.br 1)) s0 s0 :=
    Reaches.ite_true (by simp [Flat.Operand.eval, hTest1]) (Reaches.skip s0)
  have hTick := Reaches.tick (ctx := spec.flatCtx) s0 1
  let sTk := { s0 with cost := s0.cost + 1 }
  have hInvTk : Udiv64Inv spec iter { sTk with cost := spec.startState.cost + iter } := by
    have h := hInv0
    simpa only [sTk, ← hInv0.cost] using h
  have hMath := udiv64_step_math hilt req.dividendLt req.divisorPos req.divisorLt
  obtain ⟨sShift, hShiftReach, hShift⟩ :=
    udiv64_shift_phase req hMath ⟨hInvTk, by simp [sTk, s0, hInv.cost, Nat.add_assoc]⟩
  obtain ⟨sGe, hGeReach, hPre⟩ := udiv64_ge_phase req hMath hShift
  obtain ⟨sAfter, hSubOut⟩ := udiv64_sub_branch req hMath hPre
  have hCntStep := Reaches.bin (ctx := spec.flatCtx) sAfter cnt .add (.slot cnt) (.imm 1)
  let sNext :=
    { sAfter with
      frame := sAfter.frame.set cnt (Flat.BinOp.add.eval (sAfter.frame.slots cnt) 1#32) }
  have hAddEq : Flat.BinOp.add.eval (sAfter.frame.slots cnt) 1#32 = BitVec.ofNat 32 (iter + 1) := by
    rw [hSubOut.cntVal]
    apply BitVec.eq_of_toNat_eq
    simp [Flat.BinOp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : iter < 2 ^ 32)]
  have hEndTail :
    Ends spec.flatCtx
      (seqs
        [.ite (.slot (spec.alloc.nextSlot + 7)) (udiv64SubCode spec) .skip,
          .bin cnt .add (.slot cnt) (.imm 1), .br 0])
      sGe (.branch 0 sNext) :=
    Ends.seqs_cons hSubOut.reach (Ends.seqs_cons hCntStep (by simpa [seqs] using Ends.br sNext 0))
  have hBody : Ends spec.flatCtx (udiv64LoopBody spec) cur (.branch 0 sNext) :=
    Ends.seqs_cons hTest
      (Ends.seqs_cons hSkip
        (Ends.seqs_cons hTick
          (Ends.seqs_append (Reaches.seqs_append hShiftReach hGeReach) hEndTail (by simp))))
  refine ⟨sNext, hBody, ?_⟩
  simpa only [sNext, hAddEq] using hSubOut.nextInv

/-- Advances `udiv64LoopBody` by one iteration when `iter < 64` or exits at `iter = 64`. -/
private theorem udiv64_loop_step {spec : Udiv64Spec} (req : Udiv64Req spec) {iter : Nat}
    {cur : Flat.State 32} (hi : iter ≤ 64) (hInv : Udiv64Inv spec iter cur) :
    (iter < 64 ∧
        ∃ next,
          Ends spec.flatCtx (udiv64LoopBody spec) cur (.branch 0 next) ∧
            Udiv64Inv spec (iter + 1) next) ∨
      ∃ out, Udiv64LoopExit spec cur out := by
  by_cases hilt : iter < 64
  · exact Or.inl ⟨hilt, udiv64_loop_step_iter req hilt hInv⟩
  · right
    have hi64 : iter = 64 := by omega
    subst hi64
    let cnt := spec.alloc.nextSlot + 2
    let test := spec.alloc.nextSlot + 3
    have hTest := Reaches.bin (ctx := spec.flatCtx) cur test .ult (.slot cnt) (.imm 64)
    let s0 :=
      { cur with frame := cur.frame.set test (Flat.BinOp.ult.eval (cur.frame.slots cnt) 64#32) }
    have hInv0 : Udiv64Inv spec 64 s0 := udiv64_inv_set_test req hInv _
    have hTest0 : s0.frame.slots test = 0#32 := by
      dsimp only [s0, cnt]
      rw [Frame.set_slots]
      simp only [↓reduceIte, hInv.cntVal]
      decide
    exact
      ⟨.branch 1 s0,
        Ends.seqs_cons hTest
          (Ends.seqs_stop
            (Ends.ite_false
              (by
                change Flat.Operand.eval s0.frame (.slot test) = 0#32
                rw [Flat.Operand.eval, hTest0])
              (Ends.br s0 1))
            (fun _ eq => by cases eq)),
        (fun _ eq => by cases eq), s0, rfl, hInv0⟩

/-- `udiv64Code` divides 64-bit `(numLo, numHi)` by `(denLo, denHi)` in 64 iterations, charging 64
cost. -/
public theorem udiv64Code_reaches {spec : Udiv64Spec} (req : Udiv64Req spec) :
    ∃ endState, Udiv64Out spec endState := by
  obtain ⟨hCode, hAfter⟩ := Prod.mk.inj (Except.ok.inj req.lowered)
  have hAfterNext : spec.alloc.nextSlot ≤ spec.after.nextSlot := by
    rw [← hAfter]
    dsimp [udiv64Code, Bind.bind, Pure.pure, freshSlot, addWork]
    omega
  have hAfterWork : spec.after.work = spec.alloc.work + 64 := by rw [← hAfter]
  obtain ⟨initState, hInit, hInv0⟩ := udiv64_init req
  obtain ⟨out, hLoopEnds, hLoopRes⟩ :=
    Ends.loop (ctx := spec.flatCtx) (body := udiv64LoopBody spec) (Udiv64Inv spec)
      (fun out => ∃ st', out = .branch 1 st' ∧ Udiv64Inv spec 64 st') 64
      (fun _ _ hi hInv => by
        rcases udiv64_loop_step req hi hInv with hCont | ⟨out, hExit⟩
        · exact Or.inl hCont
        · exact Or.inr ⟨out, hExit.ends, hExit.notContinue, hExit.done⟩)
      0 initState (by omega) hInv0
  obtain ⟨endState, hOutEq, hInv64⟩ := hLoopRes
  subst hOutEq
  have hReachLoop :
    Reaches spec.flatCtx (.block (.loop (udiv64LoopBody spec))) initState endState :=
    (Ends.block hLoopEnds).2
  have hReach : Reaches spec.flatCtx spec.code spec.startState endState := by
    rw [← hCode]
    exact
      Reaches.seqs_append hInit
        (hReachLoop :
          Reaches spec.flatCtx (seqs [.block (.loop (udiv64LoopBody spec))]) initState endState)
  have hqLt : spec.dividend / spec.divisor < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) req.dividendLt
  have hrLt : spec.dividend % spec.divisor < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mod_le _ _) req.dividendLt
  have hqLo := hInv64.qloVal
  have hqHi := hInv64.qhiVal
  have hrLo := hInv64.rloVal
  have hrHi := hInv64.rhiVal
  simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one, lo32_ofNat, hi32_ofNat hqLt,
    hi32_ofNat hrLt] at hqLo hqHi hrLo hrHi
  exact
    ⟨endState, hAfterNext, hAfterWork, hReach, hInv64.preserved, hInv64.dataAddr, hInv64.mem,
      hInv64.world, hInv64.cost, hqLo, hqHi, hrLo, hrHi⟩

end Millipede.Lower.Sim
