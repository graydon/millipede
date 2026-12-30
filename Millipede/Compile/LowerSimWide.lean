module

public import Millipede.Compile.LowerSimCopy

/-!
# Simulation of wide 64-bit operations on 32-bit targets

When `width.bits = 32`, 64-bit unsigned and signed scalars are lowered into pairs of 32-bit words
by `neg64Code`, `udiv64Code`, `binWideCode`, and `binWideCmpCode`. This module proves that the
helper sequences for negation, comparison, and restoring unsigned division compute the exact
64-bit Core results.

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
public theorem div_pow32_lt {x : Nat} (hx : x < 2 ^ 64) : x / 2 ^ 32 < 2 ^ 32 := by
  have hBound : x < 2 ^ 32 * 2 ^ 32 := by
    rw [show (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 by decide]
    exact hx
  exact Nat.div_lt_of_lt_mul hBound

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

/-- Subtracting the low limb from zero yields the low limb of the 64-bit two's complement. -/
private theorem neg64_lo_eq {x : Nat} (hx : x < 2 ^ 64) :
    0#32 - BitVec.ofNat 32 (x % 2 ^ 32) = BitVec.ofNat 32 (((2 ^ 64 - x) % 2 ^ 64) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  have hlt : x % 2 ^ 32 < 2 ^ 32 := mod_pow32_lt x
  have h32 := two_pow_32
  have h64 := two_pow_64
  have hdivmod := Nat.div_add_mod x (2 ^ 32)
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt hlt]
  by_cases hx0 : x = 0
  · subst hx0
    simp
  · by_cases hmod0 : x % 2 ^ 32 = 0
    · simp [hmod0]
      omega
    · have h1 : (2 ^ 64 - x) % 2 ^ 64 % 2 ^ 32 = 2 ^ 32 - x % 2 ^ 32 := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
      omega

/-- Subtracting the high limb and low-limb borrow from zero yields the negated high limb. -/
private theorem neg64_hi_eq {x : Nat} (hx : x < 2 ^ 64) :
    (0#32 - BitVec.ofNat 32 (x / 2 ^ 32)) - BitVec.ofNat 32 (if x % 2 ^ 32 = 0 then 0 else 1) =
      BitVec.ofNat 32 (((2 ^ 64 - x) % 2 ^ 64) / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  have hlt1 : x % 2 ^ 32 < 2 ^ 32 := mod_pow32_lt x
  have hlt2 : x / 2 ^ 32 < 2 ^ 32 := div_pow32_lt hx
  have h32 := two_pow_32
  have h64 := two_pow_64
  have hdivmod := Nat.div_add_mod x (2 ^ 32)
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt hlt2]
  by_cases hx0 : x = 0
  · subst hx0
    simp
  · by_cases hmod0 : x % 2 ^ 32 = 0
    · simp [hmod0]
      by_cases hdiv0 : x / 2 ^ 32 = 0
      · omega
      · have h1 : (2 ^ 64 - x) % 2 ^ 64 / 2 ^ 32 = 2 ^ 32 - x / 2 ^ 32 := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega)]
    · simp [hmod0]
      have h1 : (2 ^ 64 - x) % 2 ^ 64 / 2 ^ 32 = 2 ^ 32 - 1 - x / 2 ^ 32 := by omega
      rw [h1]
      by_cases hdiv0 : x / 2 ^ 32 = 0
      · simp [hdiv0]
      · have h2 : (2 ^ 32 - 1 - x / 2 ^ 32) % 2 ^ 32 = 2 ^ 32 - 1 - x / 2 ^ 32 :=
          Nat.mod_eq_of_lt (by omega)
        rw [h2]
        simp
        omega

/-- Comparing the low limb against zero yields the 0/1 borrow flag for 64-bit negation. -/
private theorem neg64_brw_val {x : Nat} :
    Flat.BinOp.ne.eval (BitVec.ofNat 32 (x % 2 ^ 32)) 0#32 =
      BitVec.ofNat 32 (if x % 2 ^ 32 = 0 then 0 else 1) := by
  simp only [Flat.BinOp.eval]
  have hlt : x % 2 ^ 32 < 2 ^ 32 := mod_pow32_lt x
  by_cases hz : x % 2 ^ 32 = 0
  · simp [hz]
  · have hne0 : BitVec.ofNat 32 (x % 2 ^ 32) ≠ 0#32 := by
      intro eq
      have hToNat := congrArg BitVec.toNat eq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hToNat
      exact hz hToNat
    simp [hz, hne0]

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
  have hloNe : ∀ m ∈ operandSlots spec.srcLo, m ≠ n0 := fun m hm =>
    Nat.ne_of_lt (req.srcLoBelow m hm)
  have hhiNe : ∀ m ∈ operandSlots spec.srcHi, m ≠ n0 := fun m hm =>
    Nat.ne_of_lt (req.srcHiBelow m hm)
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
  have hlo1 : spec.srcLo.eval s1 = BitVec.ofNat 32 (spec.inputVal % 2 ^ 32) := by
    rw [eval_set_ne _ _ _ hloNe, req.srcLoVal]
  have hhi2 : spec.srcHi.eval s2 = BitVec.ofNat 32 (spec.inputVal / 2 ^ 32) := by
    dsimp only [s2, s1]
    rw [eval_set_ne _ _ _ (operand_ne_of_ne_slot req.srcHiNeDstLo), eval_set_ne _ _ _ hhiNe,
      req.srcHiVal]
  have hDstLoLt := req.dstLoLt
  have hDstHiLt := req.dstHiLt
  have hBrwVal : s3.slots n0 = BitVec.ofNat 32 (if spec.inputVal % 2 ^ 32 = 0 then 0 else 1) := by
    simp only [s3, s2, s1, Frame.set_slots, ite_eq_right (show n0 ≠ spec.dstHi by omega),
      ite_eq_right (show n0 ≠ spec.dstLo by omega), req.srcLoVal]
    exact neg64_brw_val
  refine
    ⟨{ spec.startState with frame := fr' }, ?_, by rw [← hAfter],
      ⟨hReach, fun k hk h1 h2 => ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩⟩
  · rw [← hAfter]
    simp
  · simp [fr', s3, s2, s1, Frame.set_slots, h1, h2, show k ≠ n0 by omega]
  · simp only [fr', s3, s2, Frame.set_slots, req.dstNe, ↓reduceIte, Flat.BinOp.eval, hlo1]
    exact neg64_lo_eq req.inputLt
  · simp only [fr', Frame.set_slots, ↓reduceIte]
    rw [hBrwVal]
    simp only [s3, Frame.set_slots, ↓reduceIte, hhi2, Flat.BinOp.eval]
    exact neg64_hi_eq req.inputLt

/-- Signed 32-bit comparison matches signed integer order on the two's-complement interpretations. -/
private theorem slt32_iff {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a).slt (BitVec.ofNat 32 b) =
      decide
        ((if a < 2 ^ 31 then (a : Int) else (a : Int) - 2 ^ 32) <
          if b < 2 ^ 31 then (b : Int) else (b : Int) - 2 ^ 32) := by
  simp only [BitVec.slt, BitVec.toInt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases ha' : a < 2 ^ 31 <;> by_cases hb' : b < 2 ^ 31 <;> simp [ha', hb'] <;> omega

/-- Signed 64-bit interpretation of a 64-bit natural splits at `2 ^ 63`. -/
private theorem toInt_i64_piecewise (z : Nat) (hz : z < 2 ^ 64) :
    Scalar.i64.toInt ⟨32, Or.inl rfl⟩ z = if z < 2 ^ 63 then (z : Int) else (z : Int) - 2 ^ 64 := by
  have hsz : Scalar.size ⟨32, Or.inl rfl⟩ .i64 = 2 ^ 64 := rfl
  simp only [Scalar.toInt, Scalar.signed, hsz]
  by_cases h63 : z < 2 ^ 63
  · have hnot : ¬(2 ^ 64 ≤ 2 * z) := by omega
    simp [h63, hnot]
  · have hle : 2 ^ 64 ≤ 2 * z := by omega
    simp [h63, hle]

/-- Parameters for wide 64-bit comparison branch proofs. This is data. -/
private structure CmpSpec where
  /-- Flat execution context -/
  flatCtx : Flat.Ctx 32
  /-- destination slot for the boolean result -/
  dstSlot : Nat
  /-- first temporary slot -/
  tmp0 : Nat
  /-- second temporary slot -/
  tmp1 : Nat
  /-- third temporary slot -/
  tmp2 : Nat
  /-- Core comparison operator -/
  op : BinOp
  /-- wide scalar type -/
  scalarTy : Scalar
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

/-- Shared hypotheses for wide 64-bit comparison branch proofs. This is proof-only evidence. -/
private structure CmpReq (spec : CmpSpec) : Prop where
  /-- low left-hand operand avoids `tmp0` -/
  lhsLoNe0 : ∀ m ∈ operandSlots spec.lhsLo, m ≠ spec.tmp0
  /-- low left-hand operand avoids `tmp1` -/
  lhsLoNe1 : ∀ m ∈ operandSlots spec.lhsLo, m ≠ spec.tmp1
  /-- high left-hand operand avoids `tmp0` -/
  lhsHiNe0 : ∀ m ∈ operandSlots spec.lhsHi, m ≠ spec.tmp0
  /-- low right-hand operand avoids `tmp0` -/
  rhsLoNe0 : ∀ m ∈ operandSlots spec.rhsLo, m ≠ spec.tmp0
  /-- low right-hand operand avoids `tmp1` -/
  rhsLoNe1 : ∀ m ∈ operandSlots spec.rhsLo, m ≠ spec.tmp1
  /-- high right-hand operand avoids `tmp0` -/
  rhsHiNe0 : ∀ m ∈ operandSlots spec.rhsHi, m ≠ spec.tmp0
  /-- `tmp0` and `tmp1` are distinct -/
  ne01 : spec.tmp0 ≠ spec.tmp1
  /-- `tmp0` and `tmp2` are distinct -/
  ne02 : spec.tmp0 ≠ spec.tmp2
  /-- `tmp1` and `tmp2` are distinct -/
  ne12 : spec.tmp1 ≠ spec.tmp2
  /-- slots below `tmp0` avoid all temporaries -/
  belowAvoids : ∀ k < spec.tmp0, k ≠ spec.dstSlot → k ≠ spec.tmp0 ∧ k ≠ spec.tmp1 ∧ k ≠ spec.tmp2
  /-- low left-hand operand value -/
  lhsLoVal : spec.lhsLo.eval spec.startState.frame = BitVec.ofNat 32 (spec.lhsVal % 2 ^ 32)
  /-- high left-hand operand value -/
  lhsHiVal : spec.lhsHi.eval spec.startState.frame = BitVec.ofNat 32 (spec.lhsVal / 2 ^ 32)
  /-- low right-hand operand value -/
  rhsLoVal : spec.rhsLo.eval spec.startState.frame = BitVec.ofNat 32 (spec.rhsVal % 2 ^ 32)
  /-- high right-hand operand value -/
  rhsHiVal : spec.rhsHi.eval spec.startState.frame = BitVec.ofNat 32 (spec.rhsVal / 2 ^ 32)
  /-- left-hand value fits in 64 bits -/
  lhsLt : spec.lhsVal < 2 ^ 64
  /-- right-hand value fits in 64 bits -/
  rhsLt : spec.rhsVal < 2 ^ 64
  /-- Core evaluation returns `resultVal` -/
  applied :
    spec.op.apply ⟨32, Or.inl rfl⟩ spec.scalarTy spec.lhsVal spec.rhsVal = some spec.resultVal
  /-- scalar type is 64-bit -/
  tyWide : spec.scalarTy = .u64 ∨ spec.scalarTy = .i64

/-- Outcome bundle for a wide comparison branch. This is proof-only evidence. -/
private structure CmpOut (spec : CmpSpec) (code : Flat.Stmt) (endState : Flat.State 32) : Prop where
  /-- comparison code reaches `endState` -/
  reach : Reaches spec.flatCtx code spec.startState endState
  /-- slots below `tmp0` other than `dstSlot` are preserved -/
  preserved :
    ∀ k < spec.tmp0, k ≠ spec.dstSlot → endState.frame.slots k = spec.startState.frame.slots k
  /-- `dataAddr` is preserved -/
  dataAddr : endState.frame.dataAddr = spec.startState.frame.dataAddr
  /-- memory is preserved -/
  mem : endState.mem = spec.startState.mem
  /-- external world is preserved -/
  world : endState.world = spec.startState.world
  /-- cost is preserved -/
  cost : endState.cost = spec.startState.cost
  /-- Core value is a boolean scalar -/
  isBool : spec.resultVal = .scalar .bool (valNumber spec.resultVal)
  /-- boolean value is 0 or 1 -/
  valLt2 : valNumber spec.resultVal < 2
  /-- destination slot holds the boolean value -/
  dstVal : endState.frame.slots spec.dstSlot = BitVec.ofNat 32 (valNumber spec.resultVal)

/-- Combining low and high limb equality or inequality matches 64-bit equality or inequality. -/
private theorem cmp_eq_ne_limbs {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) {op : BinOp}
    (hop : op = .eq ∨ op = .ne) :
    (if op = .eq then Flat.BinOp.band else Flat.BinOp.bor).eval
        ((if op = .eq then Flat.BinOp.eq else Flat.BinOp.ne).eval (BitVec.ofNat 32 (x % 2 ^ 32))
          (BitVec.ofNat 32 (y % 2 ^ 32)))
        ((if op = .eq then Flat.BinOp.eq else Flat.BinOp.ne).eval (BitVec.ofNat 32 (x / 2 ^ 32))
          (BitVec.ofNat 32 (y / 2 ^ 32))) =
      BitVec.ofNat 32 (if (if op = .eq then x = y else x ≠ y) then 1 else 0) := by
  have hloNe :
    x % 2 ^ 32 ≠ y % 2 ^ 32 → BitVec.ofNat 32 (x % 2 ^ 32) ≠ BitVec.ofNat 32 (y % 2 ^ 32) := by
    intro hne eq
    have hNat := congrArg BitVec.toNat eq
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (mod_pow32_lt x),
      Nat.mod_eq_of_lt (mod_pow32_lt y)] at hNat
    exact hne hNat
  have hhiNe :
    x / 2 ^ 32 ≠ y / 2 ^ 32 → BitVec.ofNat 32 (x / 2 ^ 32) ≠ BitVec.ofNat 32 (y / 2 ^ 32) := by
    intro hne eq
    have hNat := congrArg BitVec.toNat eq
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (div_pow32_lt hx),
      Nat.mod_eq_of_lt (div_pow32_lt hy)] at hNat
    exact hne hNat
  rcases hop with rfl | rfl
  all_goals
    simp only [↓reduceIte, reduceCtorEq, Flat.BinOp.eval]
    apply BitVec.eq_of_toNat_eq
    by_cases hxy : x = y
    · rw [hxy]
      simp [BitVec.toNat_ofNat]
    · have hSplit : x % 2 ^ 32 ≠ y % 2 ^ 32 ∨ x / 2 ^ 32 ≠ y / 2 ^ 32 := by omega
      rcases hSplit with hne | hne
      · have hneq := hloNe hne
        by_cases hhi : BitVec.ofNat 32 (x / 2 ^ 32) = BitVec.ofNat 32 (y / 2 ^ 32) <;>
          simp [hxy, hneq, hhi] <;>
          decide
      · have hneq := hhiNe hne
        by_cases hlo : BitVec.ofNat 32 (x % 2 ^ 32) = BitVec.ofNat 32 (y % 2 ^ 32) <;>
          simp [hxy, hneq, hlo] <;>
          decide

/-- Simulates the equality and inequality branches of `binWideCmpCode`. -/
private theorem binWideCmp_eq_ne {spec : CmpSpec} (req : CmpReq spec)
    (hop : spec.op = .eq ∨ spec.op = .ne) :
    ∃ endState,
      CmpOut spec
        (seqs
          [.bin spec.tmp0 (if spec.op = .eq then .eq else .ne) spec.lhsLo spec.rhsLo,
            .bin spec.tmp1 (if spec.op = .eq then .eq else .ne) spec.lhsHi spec.rhsHi,
            .bin spec.dstSlot (if spec.op = .eq then .band else .bor) (.slot spec.tmp0)
              (.slot spec.tmp1)])
        endState := by
  let elemOp : Flat.BinOp := if spec.op = .eq then .eq else .ne
  let combOp : Flat.BinOp := if spec.op = .eq then .band else .bor
  let st1 :=
    spec.startState.frame.set spec.tmp0
      (elemOp.eval (spec.lhsLo.eval spec.startState.frame) (spec.rhsLo.eval spec.startState.frame))
  let st2 := st1.set spec.tmp1 (elemOp.eval (spec.lhsHi.eval st1) (spec.rhsHi.eval st1))
  let st3 := st2.set spec.dstSlot (combOp.eval (st2.slots spec.tmp0) (st2.slots spec.tmp1))
  have hReach :
    Reaches spec.flatCtx
      (seqs
        [.bin spec.tmp0 elemOp spec.lhsLo spec.rhsLo, .bin spec.tmp1 elemOp spec.lhsHi spec.rhsHi,
          .bin spec.dstSlot combOp (.slot spec.tmp0) (.slot spec.tmp1)])
      spec.startState { spec.startState with frame := st3 } :=
    Reaches.of_execPure
      (by
        simp only [execPure, seqs, Option.bind_some]
        rfl)
  have hApplied := req.applied
  rcases hop with hOp | hOp <;> rcases req.tyWide with hTy | hTy
  all_goals
    simp only [hOp, hTy, BinOp.apply, BinOp.applyNat, Scalar.signed, Bool.false_and, Bool.true_and,
      BinOp.isSigned, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hApplied
    refine
      ⟨{ spec.startState with frame := st3 }, hReach, fun k hk ht => ?_, rfl, rfl, rfl, rfl, by
        rw [← hApplied]
        rfl, by
        rw [← hApplied]
        dsimp only [valNumber]
        split <;> omega, ?_⟩
    · have hAv := req.belowAvoids k hk ht
      simp [st3, st2, st1, Frame.set_slots, ht, hAv.1, hAv.2.1]
    · rw [← hApplied]
      simp only [st3, st2, st1, Frame.set_slots, ↓reduceIte, req.ne01,
        eval_set_ne _ _ _ req.lhsHiNe0, eval_set_ne _ _ _ req.rhsHiNe0, elemOp, combOp,
        req.lhsLoVal, req.rhsLoVal, req.lhsHiVal, req.rhsHiVal, valNumber]
      have hLimbs :=
        cmp_eq_ne_limbs req.lhsLt req.rhsLt
          (by
            first
            | exact .inl hOp
            | exact .inr hOp)
      simp only [hOp, ↓reduceIte, reduceCtorEq] at hLimbs
      simpa only [hOp, ↓reduceIte, reduceCtorEq, beq_iff_eq, bne_iff_ne] using hLimbs

/-- Combining unsigned high and low 32-bit comparisons matches 64-bit unsigned `<` and `≤`. -/
private theorem cmp_unsigned_limbs {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    let hiLt := Flat.BinOp.ult.eval (BitVec.ofNat 32 (x / 2 ^ 32)) (BitVec.ofNat 32 (y / 2 ^ 32))
    let hiEq := Flat.BinOp.eq.eval (BitVec.ofNat 32 (x / 2 ^ 32)) (BitVec.ofNat 32 (y / 2 ^ 32))
    let loLt := Flat.BinOp.ult.eval (BitVec.ofNat 32 (x % 2 ^ 32)) (BitVec.ofNat 32 (y % 2 ^ 32))
    let loLe := Flat.BinOp.ule.eval (BitVec.ofNat 32 (x % 2 ^ 32)) (BitVec.ofNat 32 (y % 2 ^ 32))
    Flat.BinOp.bor.eval hiLt (Flat.BinOp.band.eval hiEq loLt) =
        BitVec.ofNat 32 (if x < y then 1 else 0) ∧
      Flat.BinOp.bor.eval hiLt (Flat.BinOp.band.eval hiEq loLe) =
        BitVec.ofNat 32 (if x ≤ y then 1 else 0) := by
  have hx1 := mod_pow32_lt x
  have hx2 := div_pow32_lt hx
  have hy1 := mod_pow32_lt y
  have hy2 := div_pow32_lt hy
  have hdx := Nat.div_add_mod x (2 ^ 32)
  have hdy := Nat.div_add_mod y (2 ^ 32)
  have heqHi :
    (BitVec.ofNat 32 (x / 2 ^ 32) = BitVec.ofNat 32 (y / 2 ^ 32)) ↔ x / 2 ^ 32 = y / 2 ^ 32 := by
    constructor
    · intro eq
      have hNat := congrArg BitVec.toNat eq
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx2, Nat.mod_eq_of_lt hy2] using hNat
    · intro eq
      simp [eq]
  have hltHi :
    ((BitVec.ofNat 32 (x / 2 ^ 32)).toNat < (BitVec.ofNat 32 (y / 2 ^ 32)).toNat) ↔
      x / 2 ^ 32 < y / 2 ^ 32 := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx2, Nat.mod_eq_of_lt hy2]
  have hltLo :
    ((BitVec.ofNat 32 (x % 2 ^ 32)).toNat < (BitVec.ofNat 32 (y % 2 ^ 32)).toNat) ↔
      x % 2 ^ 32 < y % 2 ^ 32 := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1]
  have hleLo :
    ((BitVec.ofNat 32 (x % 2 ^ 32)).toNat ≤ (BitVec.ofNat 32 (y % 2 ^ 32)).toNat) ↔
      x % 2 ^ 32 ≤ y % 2 ^ 32 := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1]
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [Flat.BinOp.eval, heqHi, hltHi, hltLo]
    by_cases h1 : x / 2 ^ 32 < y / 2 ^ 32 <;> by_cases h2 : x / 2 ^ 32 = y / 2 ^ 32 <;>
      by_cases h3 : x % 2 ^ 32 < y % 2 ^ 32 <;>
      by_cases h4 : x < y
    all_goals
      first
      | omega
      | (simp [h1, h2, h3, h4] <;> decide)
  · apply BitVec.eq_of_toNat_eq
    simp only [Flat.BinOp.eval, heqHi, hltHi, hleLo]
    by_cases h1 : x / 2 ^ 32 < y / 2 ^ 32 <;> by_cases h2 : x / 2 ^ 32 = y / 2 ^ 32 <;>
      by_cases h3 : x % 2 ^ 32 ≤ y % 2 ^ 32 <;>
      by_cases h4 : x ≤ y
    all_goals
      first
      | omega
      | (simp [h1, h2, h3, h4] <;> decide)

/-- Combining signed high and unsigned low 32-bit comparisons matches 64-bit signed `<` and `≤`. -/
private theorem cmp_signed_limbs {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    let sx := Scalar.i64.toInt ⟨32, Or.inl rfl⟩ x
    let sy := Scalar.i64.toInt ⟨32, Or.inl rfl⟩ y
    let hiLt := Flat.BinOp.slt.eval (BitVec.ofNat 32 (x / 2 ^ 32)) (BitVec.ofNat 32 (y / 2 ^ 32))
    let hiEq := Flat.BinOp.eq.eval (BitVec.ofNat 32 (x / 2 ^ 32)) (BitVec.ofNat 32 (y / 2 ^ 32))
    let loLt := Flat.BinOp.ult.eval (BitVec.ofNat 32 (x % 2 ^ 32)) (BitVec.ofNat 32 (y % 2 ^ 32))
    let loLe := Flat.BinOp.ule.eval (BitVec.ofNat 32 (x % 2 ^ 32)) (BitVec.ofNat 32 (y % 2 ^ 32))
    Flat.BinOp.bor.eval hiLt (Flat.BinOp.band.eval hiEq loLt) =
        BitVec.ofNat 32 (if sx < sy then 1 else 0) ∧
      Flat.BinOp.bor.eval hiLt (Flat.BinOp.band.eval hiEq loLe) =
        BitVec.ofNat 32 (if sx ≤ sy then 1 else 0) := by
  have hx1 := mod_pow32_lt x
  have hx2 := div_pow32_lt hx
  have hy1 := mod_pow32_lt y
  have hy2 := div_pow32_lt hy
  have hdx := Nat.div_add_mod x (2 ^ 32)
  have hdy := Nat.div_add_mod y (2 ^ 32)
  have heqHi :
    (BitVec.ofNat 32 (x / 2 ^ 32) = BitVec.ofNat 32 (y / 2 ^ 32)) ↔ x / 2 ^ 32 = y / 2 ^ 32 := by
    constructor
    · intro eq
      have hNat := congrArg BitVec.toNat eq
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx2, Nat.mod_eq_of_lt hy2] using hNat
    · intro eq
      simp [eq]
  have hltLo :
    ((BitVec.ofNat 32 (x % 2 ^ 32)).toNat < (BitVec.ofNat 32 (y % 2 ^ 32)).toNat) ↔
      x % 2 ^ 32 < y % 2 ^ 32 := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1]
  have hleLo :
    ((BitVec.ofNat 32 (x % 2 ^ 32)).toNat ≤ (BitVec.ofNat 32 (y % 2 ^ 32)).toNat) ↔
      x % 2 ^ 32 ≤ y % 2 ^ 32 := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1]
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [toInt_i64_piecewise x hx, toInt_i64_piecewise y hy]
    simp only [Flat.BinOp.eval, slt32_iff hx2 hy2, heqHi, hltLo]
    by_cases h1 :
        (if x / 2 ^ 32 < 2 ^ 31 then ((x / 2 ^ 32 : Nat) : Int)
          else ((x / 2 ^ 32 : Nat) : Int) - 2 ^ 32) <
          if y / 2 ^ 32 < 2 ^ 31 then ((y / 2 ^ 32 : Nat) : Int)
          else ((y / 2 ^ 32 : Nat) : Int) - 2 ^ 32 <;>
      by_cases h2 : x / 2 ^ 32 = y / 2 ^ 32 <;>
      by_cases h3 : x % 2 ^ 32 < y % 2 ^ 32 <;>
      by_cases hs :
        (if x < 2 ^ 63 then (x : Int) else (x : Int) - 2 ^ 64) <
          if y < 2 ^ 63 then (y : Int) else (y : Int) - 2 ^ 64
    all_goals
      first
      | omega
      | ( simp only [h1, h2, h3, hs, Int.lt_irrefl, decide_true, decide_false, ↓reduceIte]
          decide)
  · apply BitVec.eq_of_toNat_eq
    rw [toInt_i64_piecewise x hx, toInt_i64_piecewise y hy]
    simp only [Flat.BinOp.eval, slt32_iff hx2 hy2, heqHi, hleLo]
    by_cases h1 :
        (if x / 2 ^ 32 < 2 ^ 31 then ((x / 2 ^ 32 : Nat) : Int)
          else ((x / 2 ^ 32 : Nat) : Int) - 2 ^ 32) <
          if y / 2 ^ 32 < 2 ^ 31 then ((y / 2 ^ 32 : Nat) : Int)
          else ((y / 2 ^ 32 : Nat) : Int) - 2 ^ 32 <;>
      by_cases h2 : x / 2 ^ 32 = y / 2 ^ 32 <;>
      by_cases h3 : x % 2 ^ 32 ≤ y % 2 ^ 32 <;>
      by_cases hs :
        (if x < 2 ^ 63 then (x : Int) else (x : Int) - 2 ^ 64) ≤
          if y < 2 ^ 63 then (y : Int) else (y : Int) - 2 ^ 64
    all_goals
      first
      | omega
      | ( simp only [h1, h2, h3, hs, Int.lt_irrefl, decide_true, decide_false, ↓reduceIte]
          decide)

/-- Matches the combined 32-bit ordering comparison against the Core `<` or `≤` result value. -/
private theorem cmp_lt_le_val {spec : CmpSpec} (req : CmpReq spec)
    (hop : spec.op = .lt ∨ spec.op = .le) :
    Flat.BinOp.bor.eval
        ((if spec.scalarTy.signed then Flat.BinOp.slt else Flat.BinOp.ult).eval
          (BitVec.ofNat 32 (spec.lhsVal / 2 ^ 32)) (BitVec.ofNat 32 (spec.rhsVal / 2 ^ 32)))
        (Flat.BinOp.band.eval
          (Flat.BinOp.eq.eval (BitVec.ofNat 32 (spec.lhsVal / 2 ^ 32))
            (BitVec.ofNat 32 (spec.rhsVal / 2 ^ 32)))
          ((if spec.op = .lt then Flat.BinOp.ult else Flat.BinOp.ule).eval
            (BitVec.ofNat 32 (spec.lhsVal % 2 ^ 32)) (BitVec.ofNat 32 (spec.rhsVal % 2 ^ 32)))) =
      BitVec.ofNat 32 (valNumber spec.resultVal) := by
  have hApp := req.applied
  rcases hop with hOp | hOp <;> rcases req.tyWide with hTy | hTy
  · simp only [hOp, hTy, BinOp.apply, BinOp.applyNat, Scalar.signed, BinOp.isSigned, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hApp
    rw [← hApp]
    simpa only [hOp, hTy, Scalar.signed, Bool.false_eq_true, ↓reduceIte, valNumber,
      decide_eq_true_eq] using (cmp_unsigned_limbs req.lhsLt req.rhsLt).1
  · simp only [hOp, hTy, BinOp.apply, BinOp.applySigned, Scalar.signed, BinOp.isSigned,
      Bool.and_self, ↓reduceIte, Option.some.injEq] at hApp
    rw [← hApp]
    simpa only [hOp, hTy, Scalar.signed, ↓reduceIte, valNumber, decide_eq_true_eq] using
      (cmp_signed_limbs req.lhsLt req.rhsLt).1
  · simp only [hOp, hTy, BinOp.apply, BinOp.applyNat, Scalar.signed, BinOp.isSigned, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hApp
    rw [← hApp]
    simpa only [hOp, hTy, Scalar.signed, Bool.false_eq_true, reduceCtorEq, ↓reduceIte, valNumber,
      decide_eq_true_eq] using (cmp_unsigned_limbs req.lhsLt req.rhsLt).2
  · simp only [hOp, hTy, BinOp.apply, BinOp.applySigned, Scalar.signed, BinOp.isSigned,
      Bool.and_self, ↓reduceIte, Option.some.injEq] at hApp
    rw [← hApp]
    simpa only [hOp, hTy, Scalar.signed, reduceCtorEq, ↓reduceIte, valNumber,
      decide_eq_true_eq] using (cmp_signed_limbs req.lhsLt req.rhsLt).2

/-- Simulates the `<` and `≤` branches of `binWideCmpCode`. -/
private theorem binWideCmp_lt_le {spec : CmpSpec} (req : CmpReq spec)
    (hop : spec.op = .lt ∨ spec.op = .le) :
    ∃ endState,
      CmpOut spec
        (seqs
          [.bin spec.tmp0 (if spec.scalarTy.signed then .slt else .ult) spec.lhsHi spec.rhsHi,
            .bin spec.tmp1 .eq spec.lhsHi spec.rhsHi,
            .bin spec.tmp2 (if spec.op = .lt then .ult else .ule) spec.lhsLo spec.rhsLo,
            .bin spec.tmp1 .band (.slot spec.tmp1) (.slot spec.tmp2),
            .bin spec.dstSlot .bor (.slot spec.tmp0) (.slot spec.tmp1)])
        endState := by
  let hiOp : Flat.BinOp := if spec.scalarTy.signed then .slt else .ult
  let loOp : Flat.BinOp := if spec.op = .lt then .ult else .ule
  let st1 :=
    spec.startState.frame.set spec.tmp0
      (hiOp.eval (spec.lhsHi.eval spec.startState.frame) (spec.rhsHi.eval spec.startState.frame))
  let st2 := st1.set spec.tmp1 (Flat.BinOp.eq.eval (spec.lhsHi.eval st1) (spec.rhsHi.eval st1))
  let st3 := st2.set spec.tmp2 (loOp.eval (spec.lhsLo.eval st2) (spec.rhsLo.eval st2))
  let st4 := st3.set spec.tmp1 (Flat.BinOp.band.eval (st3.slots spec.tmp1) (st3.slots spec.tmp2))
  let st5 := st4.set spec.dstSlot (Flat.BinOp.bor.eval (st4.slots spec.tmp0) (st4.slots spec.tmp1))
  have hReach :
    Reaches spec.flatCtx
      (seqs
        [.bin spec.tmp0 hiOp spec.lhsHi spec.rhsHi, .bin spec.tmp1 .eq spec.lhsHi spec.rhsHi,
          .bin spec.tmp2 loOp spec.lhsLo spec.rhsLo,
          .bin spec.tmp1 .band (.slot spec.tmp1) (.slot spec.tmp2),
          .bin spec.dstSlot .bor (.slot spec.tmp0) (.slot spec.tmp1)])
      spec.startState { spec.startState with frame := st5 } :=
    Reaches.of_execPure
      (by
        simp only [execPure, seqs, Option.bind_some]
        rfl)
  have hBool :
    spec.resultVal = .scalar .bool (valNumber spec.resultVal) ∧ valNumber spec.resultVal < 2 := by
    have hApp := req.applied
    rcases hop with hOp | hOp <;> rcases req.tyWide with hTy | hTy
    all_goals
      simp only [hOp, hTy, BinOp.apply, BinOp.applyNat, BinOp.applySigned, Scalar.signed,
        BinOp.isSigned, Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at hApp
      rw [← hApp]
      exact
        ⟨rfl, by
          simp only [valNumber]
          split <;> omega⟩
  refine
    ⟨{ spec.startState with frame := st5 }, hReach, fun k hk ht => ?_, rfl, rfl, rfl, rfl, hBool.1,
      hBool.2, ?_⟩
  · have hAv := req.belowAvoids k hk ht
    simp [st5, st4, st3, st2, st1, Frame.set_slots, ht, hAv.1, hAv.2.1, hAv.2.2]
  · simp only [st5, st4, st3, st2, st1, Frame.set_slots, ↓reduceIte, req.ne01, req.ne02, req.ne12,
      eval_set_ne _ _ _ req.lhsHiNe0, eval_set_ne _ _ _ req.rhsHiNe0,
      eval_set_ne _ _ _ req.lhsLoNe1, eval_set_ne _ _ _ req.lhsLoNe0,
      eval_set_ne _ _ _ req.rhsLoNe1, eval_set_ne _ _ _ req.rhsLoNe0, req.lhsLoVal, req.rhsLoVal,
      req.lhsHiVal, req.rhsHiVal]
    exact cmp_lt_le_val req hop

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

/-- `binWideCmpCode` computes a 64-bit comparison into slot `s.dst`, writing only `s.dst` and
slots at or above `s.alloc.nextSlot`. -/
public theorem binWideCmpCode_reaches (s : BinWideCmpSite) (req : BinWideCmpReq s) :
    ∃ st', BinWideCmpPost s.ctx s.alloc s.after s.code s.dst s.st s.val st' := by
  have lowered := req.lowered
  simp only [binWideCmpCode] at lowered
  have h1 := freshSlot_bind_ok lowered
  have h2 := freshSlot_bind_ok h1
  have rest := freshSlot_bind_ok h2
  have cmpReq :
    CmpReq
      ⟨s.ctx, s.dst, s.alloc.nextSlot, s.alloc.nextSlot + 1, s.alloc.nextSlot + 1 + 1, s.op, s.ty,
        s.alo, s.ahi, s.blo, s.bhi, s.st, s.lhs, s.rhs, s.val⟩ :=
    ⟨operand_ne_of_below_ge req.aloBelow (Nat.le_refl _),
      operand_ne_of_below_ge req.aloBelow (Nat.le_succ _),
      operand_ne_of_below_ge req.ahiBelow (Nat.le_refl _),
      operand_ne_of_below_ge req.bloBelow (Nat.le_refl _),
      operand_ne_of_below_ge req.bloBelow (Nat.le_succ _),
      operand_ne_of_below_ge req.bhiBelow (Nat.le_refl _), Nat.ne_of_lt (Nat.lt_succ_self _),
      Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)),
      Nat.ne_of_lt (Nat.lt_succ_self _), fun k hk _ =>
      ⟨Nat.ne_of_lt hk, Nat.ne_of_lt (Nat.lt_trans hk (Nat.lt_succ_self _)),
        Nat.ne_of_lt (Nat.lt_trans hk (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)))⟩,
      req.halo, req.hahi, req.hblo, req.hbhi, req.lhsLt, req.rhsLt, req.applied, req.tyWide⟩
  cases hop : s.op
  case eq | ne =>
    rw [hop] at rest
    obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 rest
    rw [← hCode, ← hAfter]
    obtain ⟨st', out⟩ :=
      binWideCmp_eq_ne cmpReq
        (by
          first
          | exact .inl hop
          | exact .inr hop)
    exact
      ⟨st', by
        dsimp only
        omega, rfl, by simpa [hop] using out.reach, out.preserved, out.dataAddr, out.mem, out.world,
        out.cost, out.isBool, out.valLt2, out.dstVal⟩
  case lt | le =>
    rw [hop] at rest
    obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 rest
    rw [← hCode, ← hAfter]
    obtain ⟨st', out⟩ :=
      binWideCmp_lt_le cmpReq
        (by
          first
          | exact .inl hop
          | exact .inr hop)
    exact
      ⟨st', by
        dsimp only
        omega, rfl, by simpa [hop] using out.reach, out.preserved, out.dataAddr, out.mem, out.world,
        out.cost, out.isBool, out.valLt2, out.dstVal⟩
  all_goals
    rw [hop] at rest
    simp only [M.refuse_ok] at rest

/-- Setting bit 0 of an even natural number adds 1. -/
private theorem two_mul_or_one (k : Nat) : (2 * k) ||| 1 = 2 * k + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ j =>
    rw [Nat.testBit_or]
    simp only [Nat.testBit_succ, show (1 : Nat) / 2 = 0 by decide, Nat.zero_testBit, Bool.or_false,
      Nat.mul_div_right k (by omega : 0 < 2), Nat.mul_add_div (by omega : 0 < 2), Nat.add_zero]

/-- Shifting a low 32-bit limb left by 1 computes `(2 * a) % 2 ^ 32`. -/
private theorem shl1_only (a : Nat) :
    Flat.BinOp.shl.eval (BitVec.ofNat 32 (a % 2 ^ 32)) 1#32 =
      BitVec.ofNat 32 ((2 * a) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  have ham : a % 2 ^ 32 < 2 ^ 32 := mod_pow32_lt a
  simp only [Flat.BinOp.eval, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ham,
    show (1 : Nat) % 2 ^ 32 = 1 by decide, Nat.shiftLeft_eq, Nat.pow_one]
  omega

/-- Setting bit 0 of `(2 * a) % 2 ^ 32` equals `(2 * a + 1) % 2 ^ 32`. -/
private theorem two_mul_mod_or_one (a : Nat) : (2 * a % 2 ^ 32) ||| 1 = (2 * a + 1) % 2 ^ 32 := by
  rw [show 2 * a % 2 ^ 32 = 2 * (a % 2 ^ 31) by omega, two_mul_or_one]
  omega

/-- Shifting a low 32-bit limb left by 1 and ORing bit `b` gives `(2 * a + b) % 2 ^ 32`. -/
private theorem shl1_lo {a b : Nat} (hb : b < 2) :
    Flat.BinOp.bor.eval (Flat.BinOp.shl.eval (BitVec.ofNat 32 (a % 2 ^ 32)) 1#32)
        (BitVec.ofNat 32 b) =
      BitVec.ofNat 32 ((2 * a + b) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  have ham : a % 2 ^ 32 < 2 ^ 32 := mod_pow32_lt a
  simp only [Flat.BinOp.eval, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ham, Nat.mod_eq_of_lt (by omega : b < 2 ^ 32),
    show (1 : Nat) % 2 ^ 32 = 1 by decide, Nat.shiftLeft_eq, Nat.pow_one]
  have hlo : (a % 2 ^ 32) * 2 % 2 ^ 32 = 2 * (a % 2 ^ 31) := by omega
  rw [hlo]
  by_cases hb0 : b = 0
  · subst hb0
    simp
    omega
  · have hb1 : b = 1 := by omega
    subst hb1
    rw [two_mul_or_one]
    omega

/-- Shifting a high 32-bit limb left by 1 with the carry from the low limb gives `(2 * a + b) / 2 ^ 32`. -/
private theorem shl1_hi {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2) :
    Flat.BinOp.bor.eval (Flat.BinOp.shl.eval (BitVec.ofNat 32 (a / 2 ^ 32)) 1#32)
        (Flat.BinOp.shr.eval (BitVec.ofNat 32 (a % 2 ^ 32)) 31#32) =
      BitVec.ofNat 32 ((2 * a + b) / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  have ha1 : a % 2 ^ 32 < 2 ^ 32 := mod_pow32_lt a
  have ha2 : a / 2 ^ 32 < 2 ^ 32 := by omega
  simp only [Flat.BinOp.eval, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2,
    show (1 : Nat) % 2 ^ 32 = 1 by decide, show (31 : Nat) % 2 ^ 32 = 31 by decide,
    Nat.shiftLeft_eq, Nat.pow_one, Nat.shiftRight_eq_div_pow]
  have h1 : (a / 2 ^ 32) * 2 % 2 ^ 32 = 2 * (a / 2 ^ 32) := by omega
  have h2 : (a % 2 ^ 32) / 2 ^ 31 < 2 := by omega
  rw [h1]
  by_cases hb0 : (a % 2 ^ 32) / 2 ^ 31 = 0
  · rw [hb0]
    simp
    omega
  · have hb1 : (a % 2 ^ 32) / 2 ^ 31 = 1 := by omega
    rw [hb1, two_mul_or_one]
    omega

/-- Bit 63 of `(x * 2 ^ k) % 2 ^ 64` equals bit `63 - k` of `x`. -/
private theorem udiv64_top_bit {x k : Nat} (hk : k < 64) :
    ((x * 2 ^ k) % 2 ^ 64) / 2 ^ 63 = (x / 2 ^ (63 - k)) % 2 := by
  have h1 : 2 ^ (64 - k) = 2 * 2 ^ (63 - k) := by
    rw [show 64 - k = (63 - k) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have h64 : 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) := by rw [← Nat.pow_add, show k + (64 - k) = 64 by omega]
  have h63 : 2 ^ 63 = 2 ^ k * 2 ^ (63 - k) := by rw [← Nat.pow_add, show k + (63 - k) = 63 by omega]
  have hmul : x * 2 ^ k = (x / 2 ^ (64 - k)) * 2 ^ 64 + (x % 2 ^ (64 - k)) * 2 ^ k := by
    have hmul0 := congrArg (· * 2 ^ k) (Nat.div_add_mod x (2 ^ (64 - k))).symm
    rw [Nat.add_mul, Nat.mul_comm (2 ^ (64 - k)) (x / 2 ^ (64 - k)), Nat.mul_assoc,
      Nat.mul_comm (2 ^ (64 - k)) (2 ^ k), ← h64] at hmul0
    exact hmul0
  have hmodLt : (x % 2 ^ (64 - k)) * 2 ^ k < 2 ^ 64 := by
    rw [h64, Nat.mul_comm (2 ^ k)]
    exact
      Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
  rw [hmul, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hmodLt, h63,
    Nat.mul_comm (2 ^ k) (2 ^ (63 - k)), Nat.mul_div_mul_right _ _ (Nat.pow_pos (by omega : 0 < 2)),
    h1]
  have hd := Nat.div_add_mod x (2 ^ (63 - k))
  have h2 := Nat.div_add_mod (x / 2 ^ (63 - k)) 2
  have hltRem : ((x / 2 ^ (63 - k)) % 2) * 2 ^ (63 - k) + x % 2 ^ (63 - k) < 2 * 2 ^ (63 - k) := by
    have hltM1 := Nat.mod_lt (x / 2 ^ (63 - k)) (by omega : 0 < 2)
    have hltM2 := Nat.mod_lt x (Nat.pow_pos (by omega) : 0 < 2 ^ (63 - k))
    have : ((x / 2 ^ (63 - k)) % 2) * 2 ^ (63 - k) ≤ 2 ^ (63 - k) := by
      simpa using Nat.mul_le_mul_right (2 ^ (63 - k)) (show (x / 2 ^ (63 - k)) % 2 ≤ 1 by omega)
    omega
  have hdecomp :
    x =
      (2 * 2 ^ (63 - k)) * (x / 2 ^ (63 - k) / 2) +
        ((x / 2 ^ (63 - k) % 2) * 2 ^ (63 - k) + x % 2 ^ (63 - k)) := by
    have h0 :
      x =
        2 ^ (63 - k) * (2 * (x / 2 ^ (63 - k) / 2) + x / 2 ^ (63 - k) % 2) + x % 2 ^ (63 - k) := by
      rw [h2, hd]
    rw [Nat.mul_add, Nat.mul_left_comm (2 ^ (63 - k)) 2,
      Nat.mul_comm (2 ^ (63 - k)) (x / 2 ^ (63 - k) % 2), Nat.add_assoc, ← Nat.mul_assoc] at h0
    exact h0
  have hmod :
    x % (2 * 2 ^ (63 - k)) = (x / 2 ^ (63 - k) % 2) * 2 ^ (63 - k) + x % 2 ^ (63 - k) := by
    have h1' := congrArg (· % (2 * 2 ^ (63 - k))) hdecomp
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hltRem] at h1'
    exact h1'
  rw [hmod, Nat.mul_comm (x / 2 ^ (63 - k) % 2) (2 ^ (63 - k)),
    Nat.mul_add_div (Nat.pow_pos (by omega)),
    Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.pow_pos (by omega))), Nat.add_zero]

/-- Arithmetic step properties for one iteration of restoring 64-bit unsigned division. This is
proof-only evidence. -/
private structure Udiv64StepMath (x y k : Nat) : Prop where
  /-- current remainder fits in 63 bits -/
  remLt63 : (x / 2 ^ (64 - k)) % y < 2 ^ 63
  /-- current quotient fits in 63 bits -/
  quotLt63 : (x / 2 ^ (64 - k)) / y < 2 ^ 63
  /-- shifted remainder fits in 64 bits -/
  remShiftLt64 : 2 * ((x / 2 ^ (64 - k)) % y) + ((x * 2 ^ k) % 2 ^ 64) / 2 ^ 63 < 2 ^ 64
  /-- updated remainder matches iteration `k + 1` -/
  remNext :
    (let r' := 2 * ((x / 2 ^ (64 - k)) % y) + ((x * 2 ^ k) % 2 ^ 64) / 2 ^ 63
      if y ≤ r' then r' - y else r') =
      (x / 2 ^ (64 - (k + 1))) % y
  /-- updated quotient matches iteration `k + 1` -/
  quotNext :
    (let r' := 2 * ((x / 2 ^ (64 - k)) % y) + ((x * 2 ^ k) % 2 ^ 64) / 2 ^ 63
      let q := (x / 2 ^ (64 - k)) / y
      if y ≤ r' then 2 * q + 1 else 2 * q) =
      (x / 2 ^ (64 - (k + 1))) / y
  /-- shifted dividend matches iteration `k + 1` -/
  numNext : ((x * 2 ^ k) % 2 ^ 64 * 2) % 2 ^ 64 = (x * 2 ^ (k + 1)) % 2 ^ 64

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
  have htop : ((x * 2 ^ k) % 2 ^ 64) / 2 ^ 63 = (x / 2 ^ (63 - k)) % 2 := udiv64_top_bit hk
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
      omega, ?_, ?_, ?_⟩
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
  · rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_succ]

/-- Unsigned 64-bit limb comparison evaluates `y ≤ r'` to 0 or 1. -/
private theorem udiv64_ge_eval {y r' : Nat} (hy : y < 2 ^ 64) (hr'lt : r' < 2 ^ 64) :
    Flat.BinOp.bor.eval
        (Flat.BinOp.ult.eval (BitVec.ofNat 32 (y / 2 ^ 32)) (BitVec.ofNat 32 (r' / 2 ^ 32)))
        (Flat.BinOp.band.eval
          (Flat.BinOp.eq.eval (BitVec.ofNat 32 (y / 2 ^ 32)) (BitVec.ofNat 32 (r' / 2 ^ 32)))
          (Flat.BinOp.ule.eval (BitVec.ofNat 32 (y % 2 ^ 32)) (BitVec.ofNat 32 (r' % 2 ^ 32)))) =
      BitVec.ofNat 32 (if y ≤ r' then 1 else 0) :=
  (cmp_unsigned_limbs hy hr'lt).2

/-- Subtracting low limbs yields the low limb of `r' - y` when `y ≤ r'`. -/
private theorem udiv64_sub_lo {y r' : Nat} (hle : y ≤ r') :
    BitVec.ofNat 32 (r' % 2 ^ 32) - BitVec.ofNat 32 (y % 2 ^ 32) =
      BitVec.ofNat 32 ((r' - y) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  have hr1 : r' % 2 ^ 32 < 2 ^ 32 := mod_pow32_lt r'
  have hy1 : y % 2 ^ 32 < 2 ^ 32 := mod_pow32_lt y
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hy1]
  have hdr := Nat.div_add_mod r' (2 ^ 32)
  have hdy := Nat.div_add_mod y (2 ^ 32)
  have hdm := Nat.div_add_mod (r' - y) (2 ^ 32)
  have hmodLt : (r' - y) % 2 ^ 32 < 2 ^ 32 := mod_pow32_lt (r' - y)
  by_cases hbrw : r' % 2 ^ 32 < y % 2 ^ 32
  · have h1 : 2 ^ 32 - y % 2 ^ 32 + r' % 2 ^ 32 < 2 ^ 32 := by omega
    have hleHi : y / 2 ^ 32 < r' / 2 ^ 32 := by omega
    have hmul :
      2 ^ 32 * (r' / 2 ^ 32 - y / 2 ^ 32 - 1) + 2 ^ 32 + 2 ^ 32 * (y / 2 ^ 32) =
        2 ^ 32 * (r' / 2 ^ 32) := by
      rw [← Nat.mul_succ, ← Nat.mul_add]
      congr 1
      omega
    have hsubEq :
      r' - y = 2 ^ 32 * (r' / 2 ^ 32 - y / 2 ^ 32 - 1) + (2 ^ 32 + r' % 2 ^ 32 - y % 2 ^ 32) := by
      calc
        r' - y
        _ = (2 ^ 32 * (r' / 2 ^ 32) + r' % 2 ^ 32) - (2 ^ 32 * (y / 2 ^ 32) + y % 2 ^ 32) := by
          rw [hdr, hdy]
        _ = 2 ^ 32 * (r' / 2 ^ 32 - y / 2 ^ 32 - 1) + (2 ^ 32 + r' % 2 ^ 32 - y % 2 ^ 32) := by
          rw [← hmul]
          omega
    have hlt : 2 ^ 32 + r' % 2 ^ 32 - y % 2 ^ 32 < 2 ^ 32 := by omega
    have h2 : (r' - y) % 2 ^ 32 = 2 ^ 32 + r' % 2 ^ 32 - y % 2 ^ 32 := by
      rw [hsubEq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [Nat.mod_eq_of_lt h1, h2, Nat.mod_eq_of_lt hlt]
    omega
  · have h1 : 2 ^ 32 - y % 2 ^ 32 + r' % 2 ^ 32 = 2 ^ 32 + (r' % 2 ^ 32 - y % 2 ^ 32) := by omega
    have h2 : r' % 2 ^ 32 - y % 2 ^ 32 < 2 ^ 32 := by omega
    have h3 : (r' - y) % 2 ^ 32 = r' % 2 ^ 32 - y % 2 ^ 32 := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt h2, h3, Nat.mod_eq_of_lt h2]

/-- Subtracting high limbs with the low-limb borrow yields the high limb of `r' - y`. -/
private theorem udiv64_sub_hi {y r' : Nat} (hy : y < 2 ^ 64) (hr'lt : r' < 2 ^ 64) (hle : y ≤ r') :
    (BitVec.ofNat 32 (r' / 2 ^ 32) - BitVec.ofNat 32 (y / 2 ^ 32)) -
        Flat.BinOp.ult.eval (BitVec.ofNat 32 (r' % 2 ^ 32)) (BitVec.ofNat 32 (y % 2 ^ 32)) =
      BitVec.ofNat 32 ((r' - y) / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  have hr1 : r' % 2 ^ 32 < 2 ^ 32 := mod_pow32_lt r'
  have hr2 : r' / 2 ^ 32 < 2 ^ 32 := div_pow32_lt hr'lt
  have hy1 : y % 2 ^ 32 < 2 ^ 32 := mod_pow32_lt y
  have hy2 : y / 2 ^ 32 < 2 ^ 32 := div_pow32_lt hy
  have hdr := Nat.div_add_mod r' (2 ^ 32)
  have hdy := Nat.div_add_mod y (2 ^ 32)
  have hdm := Nat.div_add_mod (r' - y) (2 ^ 32)
  have hmodLt : (r' - y) % 2 ^ 32 < 2 ^ 32 := mod_pow32_lt (r' - y)
  simp only [Flat.BinOp.eval]
  by_cases hbrw : r' % 2 ^ 32 < y % 2 ^ 32
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hy1, hbrw, ↓reduceIte,
      BitVec.toNat_sub, Nat.mod_eq_of_lt hr2, Nat.mod_eq_of_lt hy2,
      show BitVec.toNat (1 : BitVec 32) = 1 by decide]
    have hleHi : y / 2 ^ 32 < r' / 2 ^ 32 := by omega
    have hmodSub : (2 ^ 32 - y / 2 ^ 32 + r' / 2 ^ 32) % 2 ^ 32 = r' / 2 ^ 32 - y / 2 ^ 32 := by
      rw [show 2 ^ 32 - y / 2 ^ 32 + r' / 2 ^ 32 = 2 ^ 32 + (r' / 2 ^ 32 - y / 2 ^ 32) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hmodSub2 :
      (2 ^ 32 - 1 + (r' / 2 ^ 32 - y / 2 ^ 32)) % 2 ^ 32 = r' / 2 ^ 32 - y / 2 ^ 32 - 1 := by
      rw [show 2 ^ 32 - 1 + (r' / 2 ^ 32 - y / 2 ^ 32) = 2 ^ 32 + (r' / 2 ^ 32 - y / 2 ^ 32 - 1) by
          omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmodSub, hmodSub2, Nat.mod_eq_of_lt (by omega : (r' - y) / 2 ^ 32 < 2 ^ 32)]
    have hmul :
      2 ^ 32 * (r' / 2 ^ 32 - y / 2 ^ 32 - 1) + 2 ^ 32 + 2 ^ 32 * (y / 2 ^ 32) =
        2 ^ 32 * (r' / 2 ^ 32) := by
      rw [← Nat.mul_succ, ← Nat.mul_add]
      congr 1
      omega
    omega
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hy1, hbrw, ↓reduceIte,
      BitVec.toNat_sub, Nat.mod_eq_of_lt hr2, Nat.mod_eq_of_lt hy2,
      show BitVec.toNat (0 : BitVec 32) = 0 by decide]
    have hleHi : y / 2 ^ 32 ≤ r' / 2 ^ 32 := by omega
    have hmodSub : (2 ^ 32 - y / 2 ^ 32 + r' / 2 ^ 32) % 2 ^ 32 = r' / 2 ^ 32 - y / 2 ^ 32 := by
      rw [show 2 ^ 32 - y / 2 ^ 32 + r' / 2 ^ 32 = 2 ^ 32 + (r' / 2 ^ 32 - y / 2 ^ 32) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hmodSub2 :
      (2 ^ 32 - 0 + (r' / 2 ^ 32 - y / 2 ^ 32)) % 2 ^ 32 = r' / 2 ^ 32 - y / 2 ^ 32 := by
      rw [show 2 ^ 32 - 0 + (r' / 2 ^ 32 - y / 2 ^ 32) = 2 ^ 32 + (r' / 2 ^ 32 - y / 2 ^ 32) by
          omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmodSub, hmodSub2, Nat.mod_eq_of_lt (by omega : (r' - y) / 2 ^ 32 < 2 ^ 32)]
    have hmul :
      2 ^ 32 * (r' / 2 ^ 32 - y / 2 ^ 32) + 2 ^ 32 * (y / 2 ^ 32) = 2 ^ 32 * (r' / 2 ^ 32) := by
      rw [← Nat.mul_add]
      congr 1
      omega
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

/-- Parameterized loop-register state for the 64-step restoring division loop. This is proof-only
evidence. -/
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
  xloVal :
    cur.frame.slots spec.alloc.nextSlot =
      BitVec.ofNat 32 (((spec.dividend * 2 ^ shiftIter) % 2 ^ 64) % 2 ^ 32)
  /-- shifted dividend high word -/
  xhiVal :
    cur.frame.slots (spec.alloc.nextSlot + 1) =
      BitVec.ofNat 32 (((spec.dividend * 2 ^ shiftIter) % 2 ^ 64) / 2 ^ 32)
  /-- quotient low word -/
  qloVal : cur.frame.slots spec.quotLo = BitVec.ofNat 32 (quotVal % 2 ^ 32)
  /-- quotient high word -/
  qhiVal : cur.frame.slots spec.quotHi = BitVec.ofNat 32 (quotVal / 2 ^ 32)
  /-- remainder low word -/
  rloVal : cur.frame.slots spec.remLo = BitVec.ofNat 32 (remVal % 2 ^ 32)
  /-- remainder high word -/
  rhiVal : cur.frame.slots spec.remHi = BitVec.ofNat 32 (remVal / 2 ^ 32)

/-- Loop invariant at iteration `iter` for the 64-step restoring division loop. -/
private abbrev Udiv64Inv (spec : Udiv64Spec) (iter : Nat) (cur : Flat.State 32) : Prop :=
  Udiv64LoopState spec iter iter iter ((spec.dividend / 2 ^ (64 - iter)) / spec.divisor)
    ((spec.dividend / 2 ^ (64 - iter)) % spec.divisor) cur

/-- Intermediate state after shifting `(r, x, q)` in a division loop iteration. -/
private abbrev Udiv64Shifted (spec : Udiv64Spec) (iter : Nat) (cur : Flat.State 32) : Prop :=
  Udiv64LoopState spec iter (iter + 1) (iter + 1)
    (2 * ((spec.dividend / 2 ^ (64 - iter)) / spec.divisor))
    (2 * ((spec.dividend / 2 ^ (64 - iter)) % spec.divisor) +
      ((spec.dividend * 2 ^ iter) % 2 ^ 64) / 2 ^ 63)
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
                ((spec.dividend * 2 ^ iter) % 2 ^ 64) / 2 ^ 63 then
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

/-- Statement sequence for shifting remainder, dividend, and quotient before comparing. -/
private def udiv64ShiftRCode (spec : Udiv64Spec) : Flat.Stmt :=
  seqs
    [.bin spec.remHi .shl (.slot spec.remHi) (.imm 1),
      .bin (spec.alloc.nextSlot + 5) .shr (.slot spec.remLo) (.imm 31),
      .bin spec.remHi .bor (.slot spec.remHi) (.slot (spec.alloc.nextSlot + 5)),
      .bin spec.remLo .shl (.slot spec.remLo) (.imm 1),
      .bin spec.remLo .bor (.slot spec.remLo) (.slot (spec.alloc.nextSlot + 4))]

/-- Statement sequence for shifting the remaining dividend and quotient registers. -/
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
    spec.denLo.eval cur.frame = BitVec.ofNat 32 (spec.divisor % 2 ^ 32) ∧
      spec.denHi.eval cur.frame = BitVec.ofNat 32 (spec.divisor / 2 ^ 32) := by
  refine ⟨?_, ?_⟩
  · rw [operand_eval_congr spec.denLo (f₂ := spec.startState.frame) fun m hm =>
        hPres m (req.denLoBelow m hm) (ne_of_not_mem req.quotLoNot.blo hm)
          (ne_of_not_mem req.quotHiNot.blo hm) (ne_of_not_mem req.remLoNot.blo hm)
          (ne_of_not_mem req.remHiNot.blo hm),
      req.denLoVal]
  · rw [operand_eval_congr spec.denHi (f₂ := spec.startState.frame) fun m hm =>
        hPres m (req.denHiBelow m hm) (ne_of_not_mem req.quotLoNot.bhi hm)
          (ne_of_not_mem req.quotHiNot.bhi hm) (ne_of_not_mem req.remLoNot.bhi hm)
          (ne_of_not_mem req.remHiNot.bhi hm),
      req.denHiVal]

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
  let st3 := st2.set spec.quotLo 0#32
  let st4 := st3.set spec.quotHi 0#32
  let st5 := st4.set spec.remLo 0#32
  let st6 := st5.set spec.remHi 0#32
  let st7 := st6.set cnt 0#32
  have hInit :
    Reaches spec.flatCtx (udiv64InitCode spec) spec.startState
      { spec.startState with frame := st7 } :=
    Reaches.of_execPure
      (by
        simp only [udiv64InitCode, execPure, seqs, Option.bind_some]
        rfl)
  have hNumHiNe : ∀ m ∈ operandSlots spec.numHi, m ≠ xlo := by
    intro m hm
    have := req.numHiBelow m hm
    omega
  have hqLo := req.quotLoLt
  have hqHi := req.quotHiLt
  have hrLo := req.remLoLt
  have hrHi := req.remHiLt
  refine
    ⟨{ spec.startState with frame := st7 }, hInit, rfl, rfl, rfl, rfl, fun k hk h1 h2 h3 h4 => ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [st7, st6, st5, st4, st3, st2, st1, Frame.set_slots, h1, h2, h3, h4, show k ≠ xlo by omega,
      show k ≠ xhi by omega, show k ≠ cnt by omega]
  · simp [st7, cnt, Frame.set_slots]
  · simp [st7, st6, st5, st4, st3, st2, st1, xlo, xhi, cnt, Frame.set_slots, req.numLoVal,
      Nat.mod_eq_of_lt req.dividendLt, show spec.alloc.nextSlot ≠ spec.remHi by omega,
      show spec.alloc.nextSlot ≠ spec.remLo by omega,
      show spec.alloc.nextSlot ≠ spec.quotHi by omega,
      show spec.alloc.nextSlot ≠ spec.quotLo by omega]
  · simp [st7, st6, st5, st4, st3, st2, st1, xlo, xhi, cnt, Frame.set_slots,
      eval_set_ne _ _ _ hNumHiNe, req.numHiVal, Nat.mod_eq_of_lt req.dividendLt,
      show spec.alloc.nextSlot + 1 ≠ spec.remHi by omega,
      show spec.alloc.nextSlot + 1 ≠ spec.remLo by omega,
      show spec.alloc.nextSlot + 1 ≠ spec.quotHi by omega,
      show spec.alloc.nextSlot + 1 ≠ spec.quotLo by omega]
  · simp [st7, st6, st5, st4, st3, Frame.set_slots, req.qrLoLo, req.qrLoHi, req.quotNe,
      show spec.quotLo ≠ cnt by omega, Nat.div_eq_of_lt req.dividendLt]
  · simp [st7, st6, st5, st4, st3, Frame.set_slots, req.qrHiLo, req.qrHiHi,
      show spec.quotHi ≠ cnt by omega, Nat.div_eq_of_lt req.dividendLt]
  · simp [st7, st6, st5, st4, st3, Frame.set_slots, req.remNe, show spec.remLo ≠ cnt by omega,
      Nat.div_eq_of_lt req.dividendLt]
  · simp [st7, st6, st5, st4, st3, Frame.set_slots, show spec.remHi ≠ cnt by omega,
      Nat.div_eq_of_lt req.dividendLt]

/-- Shifting the high dividend limb left by 1 with the carry bit from the low limb advances the
shifted dividend to iteration `iter + 1`. -/
private theorem udiv64_shift_xhi_eq {x iter : Nat}
    (hxNext : ((x * 2 ^ iter) % 2 ^ 64 * 2) % 2 ^ 64 = (x * 2 ^ (iter + 1)) % 2 ^ 64) :
    Flat.BinOp.bor.eval
        (Flat.BinOp.shl.eval (BitVec.ofNat 32 (((x * 2 ^ iter) % 2 ^ 64) / 2 ^ 32)) 1#32)
        (Flat.BinOp.shr.eval (BitVec.ofNat 32 (((x * 2 ^ iter) % 2 ^ 64) % 2 ^ 32)) 31#32) =
      BitVec.ofNat 32 (((x * 2 ^ (iter + 1)) % 2 ^ 64) / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  have hm1 : (x * 2 ^ iter) % 2 ^ 64 % 2 ^ 32 < 2 ^ 32 := mod_pow32_lt _
  have hm2 : (x * 2 ^ iter) % 2 ^ 64 / 2 ^ 32 < 2 ^ 32 := div_pow32_lt (Nat.mod_lt _ (by decide))
  simp only [Flat.BinOp.eval, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2,
    show (1 : Nat) % 2 ^ 32 = 1 by decide, show (31 : Nat) % 2 ^ 32 = 31 by decide,
    Nat.shiftLeft_eq, Nat.pow_one, Nat.shiftRight_eq_div_pow]
  rw [← hxNext]
  have hlo1 :
    ((x * 2 ^ iter) % 2 ^ 64 / 2 ^ 32) * 2 % 2 ^ 32 =
      2 * (((x * 2 ^ iter) % 2 ^ 64 / 2 ^ 32) % 2 ^ 31) := by
    omega
  rw [hlo1]
  by_cases hb0 : (x * 2 ^ iter) % 2 ^ 64 % 2 ^ 32 / 2 ^ 31 = 0
  · rw [hb0]
    simp
    omega
  · have hb1 : (x * 2 ^ iter) % 2 ^ 64 % 2 ^ 32 / 2 ^ 31 = 1 := by omega
    rw [hb1, two_mul_or_one]
    omega

/-- Inputs for the remainder-shift substep of `udiv64_shift_phase`. This is proof-only evidence. -/
private structure Udiv64ShiftRIn (spec : Udiv64Spec) (iter : Nat) (sTop : Flat.State 32) :
    Prop where
  /-- step arithmetic facts -/
  math : Udiv64StepMath spec.dividend spec.divisor iter
  /-- extracted top bit of shifted dividend -/
  topXVal :
    sTop.frame.slots (spec.alloc.nextSlot + 4) =
      BitVec.ofNat 32 (((spec.dividend * 2 ^ iter) % 2 ^ 64) / 2 ^ 63)
  /-- current low remainder limb -/
  remLoVal :
    sTop.frame.slots spec.remLo =
      BitVec.ofNat 32 (((spec.dividend / 2 ^ (64 - iter)) % spec.divisor) % 2 ^ 32)
  /-- current high remainder limb -/
  remHiVal :
    sTop.frame.slots spec.remHi =
      BitVec.ofNat 32 (((spec.dividend / 2 ^ (64 - iter)) % spec.divisor) / 2 ^ 32)

/-- Outcome of the remainder-shift substep of `udiv64_shift_phase`. This is proof-only evidence. -/
private structure Udiv64ShiftROut (spec : Udiv64Spec) (iter : Nat) (sTop : Flat.State 32)
    (fR : Flat.Frame 32) : Prop where
  /-- pure execution of `udiv64ShiftRCode` produces `fR` -/
  exec : execPure sTop.frame (udiv64ShiftRCode spec) = some fR
  /-- updated low remainder limb -/
  remLoVal :
    fR.slots spec.remLo =
      BitVec.ofNat 32
        ((2 * ((spec.dividend / 2 ^ (64 - iter)) % spec.divisor) +
            ((spec.dividend * 2 ^ iter) % 2 ^ 64) / 2 ^ 63) %
          2 ^ 32)
  /-- updated high remainder limb -/
  remHiVal :
    fR.slots spec.remHi =
      BitVec.ofNat 32
        ((2 * ((spec.dividend / 2 ^ (64 - iter)) % spec.divisor) +
            ((spec.dividend * 2 ^ iter) % 2 ^ 64) / 2 ^ 63) /
          2 ^ 32)

/-- Executing `udiv64ShiftRCode` shifts the remainder left by 1 and shifts in `topX`. -/
private theorem udiv64_shift_r_step {spec : Udiv64Spec} {iter : Nat} {sTop : Flat.State 32}
    (req : Udiv64Req spec) (hIn : Udiv64ShiftRIn spec iter sTop) :
    ∃ fR, Udiv64ShiftROut spec iter sTop fR := by
  let topX := spec.alloc.nextSlot + 4
  let t1 := spec.alloc.nextSlot + 5
  let f1 := sTop.frame.set spec.remHi (Flat.BinOp.shl.eval (sTop.frame.slots spec.remHi) 1#32)
  let f2 := f1.set t1 (Flat.BinOp.shr.eval (f1.slots spec.remLo) 31#32)
  let f3 := f2.set spec.remHi (Flat.BinOp.bor.eval (f2.slots spec.remHi) (f2.slots t1))
  let f4 := f3.set spec.remLo (Flat.BinOp.shl.eval (f3.slots spec.remLo) 1#32)
  let f5 := f4.set spec.remLo (Flat.BinOp.bor.eval (f4.slots spec.remLo) (f4.slots topX))
  have hTopLt : ((spec.dividend * 2 ^ iter) % 2 ^ 64) / 2 ^ 63 < 2 := by
    have hMod : (spec.dividend * 2 ^ iter) % 2 ^ 64 < 2 ^ 63 * 2 := by
      rw [show (2 : Nat) ^ 63 * 2 = 2 ^ 64 by decide]
      exact Nat.mod_lt _ (by decide)
    exact Nat.div_lt_of_lt_mul hMod
  have hrLo := req.remLoLt
  have hrHi := req.remHiLt
  have hex : execPure sTop.frame (udiv64ShiftRCode spec) = some f5 := by
    simp only [udiv64ShiftRCode, execPure, seqs, Option.bind_some]
    rfl
  refine ⟨f5, hex, ?_, ?_⟩
  · simp only [f5, f4, f3, f2, f1, Frame.set_slots, ↓reduceIte, req.remNe,
      show spec.remLo ≠ t1 by omega, show topX ≠ spec.remHi by omega, show topX ≠ t1 by omega,
      show topX ≠ spec.remLo by omega, hIn.remLoVal]
    dsimp only [topX]
    rw [hIn.topXVal]
    exact shl1_lo hTopLt
  · simp only [f5, f4, f3, f2, f1, Frame.set_slots, ↓reduceIte, req.remNe, req.remNe.symm,
      show spec.remHi ≠ t1 by omega, show spec.remLo ≠ t1 by omega, hIn.remLoVal, hIn.remHiVal]
    exact shl1_hi hIn.math.remLt63 hTopLt

/-- Inputs for the dividend-and-quotient shift substep of `udiv64_shift_phase`. This is proof-only
evidence. -/
private structure Udiv64ShiftXQIn (spec : Udiv64Spec) (iter : Nat) (fR : Flat.Frame 32) : Prop where
  /-- step arithmetic facts -/
  math : Udiv64StepMath spec.dividend spec.divisor iter
  /-- current low dividend limb -/
  xloVal :
    fR.slots spec.alloc.nextSlot = BitVec.ofNat 32 (((spec.dividend * 2 ^ iter) % 2 ^ 64) % 2 ^ 32)
  /-- current high dividend limb -/
  xhiVal :
    fR.slots (spec.alloc.nextSlot + 1) =
      BitVec.ofNat 32 (((spec.dividend * 2 ^ iter) % 2 ^ 64) / 2 ^ 32)
  /-- current low quotient limb -/
  qloVal :
    fR.slots spec.quotLo =
      BitVec.ofNat 32 (((spec.dividend / 2 ^ (64 - iter)) / spec.divisor) % 2 ^ 32)
  /-- current high quotient limb -/
  qhiVal :
    fR.slots spec.quotHi =
      BitVec.ofNat 32 (((spec.dividend / 2 ^ (64 - iter)) / spec.divisor) / 2 ^ 32)

/-- Outcome of the dividend-and-quotient shift substep of `udiv64_shift_phase`. This is proof-only
evidence. -/
private structure Udiv64ShiftXQOut (spec : Udiv64Spec) (iter : Nat) (fR fQ : Flat.Frame 32) :
    Prop where
  /-- pure execution of `udiv64ShiftXQCode` produces `fQ` -/
  exec : execPure fR (udiv64ShiftXQCode spec) = some fQ
  /-- shifted low dividend limb -/
  xloVal :
    fQ.slots spec.alloc.nextSlot =
      BitVec.ofNat 32 (((spec.dividend * 2 ^ (iter + 1)) % 2 ^ 64) % 2 ^ 32)
  /-- shifted high dividend limb -/
  xhiVal :
    fQ.slots (spec.alloc.nextSlot + 1) =
      BitVec.ofNat 32 (((spec.dividend * 2 ^ (iter + 1)) % 2 ^ 64) / 2 ^ 32)
  /-- shifted low quotient limb -/
  qloVal :
    fQ.slots spec.quotLo =
      BitVec.ofNat 32 ((2 * ((spec.dividend / 2 ^ (64 - iter)) / spec.divisor)) % 2 ^ 32)
  /-- shifted high quotient limb -/
  qhiVal :
    fQ.slots spec.quotHi =
      BitVec.ofNat 32 ((2 * ((spec.dividend / 2 ^ (64 - iter)) / spec.divisor)) / 2 ^ 32)

/-- Executing `udiv64ShiftXQCode` shifts the remaining dividend and quotient left by 1. -/
private theorem udiv64_shift_xq_step {spec : Udiv64Spec} {iter : Nat} {fR : Flat.Frame 32}
    (req : Udiv64Req spec) (hIn : Udiv64ShiftXQIn spec iter fR) :
    ∃ fQ, Udiv64ShiftXQOut spec iter fR fQ := by
  let xlo := spec.alloc.nextSlot
  let xhi := spec.alloc.nextSlot + 1
  let t1 := spec.alloc.nextSlot + 5
  let f1 := fR.set t1 (Flat.BinOp.shr.eval (fR.slots xlo) 31#32)
  let f2 := f1.set xhi (Flat.BinOp.shl.eval (f1.slots xhi) 1#32)
  let f3 := f2.set xhi (Flat.BinOp.bor.eval (f2.slots xhi) (f2.slots t1))
  let f4 := f3.set xlo (Flat.BinOp.shl.eval (f3.slots xlo) 1#32)
  let f5 := f4.set t1 (Flat.BinOp.shr.eval (f4.slots spec.quotLo) 31#32)
  let f6 := f5.set spec.quotHi (Flat.BinOp.shl.eval (f5.slots spec.quotHi) 1#32)
  let f7 := f6.set spec.quotHi (Flat.BinOp.bor.eval (f6.slots spec.quotHi) (f6.slots t1))
  let f8 := f7.set spec.quotLo (Flat.BinOp.shl.eval (f7.slots spec.quotLo) 1#32)
  have hqLo := req.quotLoLt
  have hqHi := req.quotHiLt
  have hex : execPure fR (udiv64ShiftXQCode spec) = some f8 := by
    simp only [udiv64ShiftXQCode, execPure, seqs, Option.bind_some]
    rfl
  refine ⟨f8, hex, ?_, ?_, ?_, ?_⟩
  · simp only [f8, f7, f6, f5, f4, f3, f2, f1, xlo, xhi, t1, Frame.set_slots, ↓reduceIte,
      show spec.alloc.nextSlot ≠ spec.quotLo by omega,
      show spec.alloc.nextSlot ≠ spec.quotHi by omega,
      show spec.alloc.nextSlot ≠ spec.alloc.nextSlot + 5 by omega,
      show spec.alloc.nextSlot ≠ spec.alloc.nextSlot + 1 by omega, hIn.xloVal]
    rw [← hIn.math.numNext,
      show
        (((spec.dividend * 2 ^ iter) % 2 ^ 64 * 2) % 2 ^ 64) % 2 ^ 32 =
          (2 * ((spec.dividend * 2 ^ iter) % 2 ^ 64)) % 2 ^ 32
        by omega]
    exact shl1_only ((spec.dividend * 2 ^ iter) % 2 ^ 64)
  · simp only [f8, f7, f6, f5, f4, f3, f2, f1, xlo, xhi, t1, Frame.set_slots, ↓reduceIte,
      show spec.alloc.nextSlot + 1 ≠ spec.quotLo by omega,
      show spec.alloc.nextSlot + 1 ≠ spec.quotHi by omega,
      show spec.alloc.nextSlot + 1 ≠ spec.alloc.nextSlot + 5 by omega,
      show spec.alloc.nextSlot + 1 ≠ spec.alloc.nextSlot by omega,
      show spec.alloc.nextSlot + 5 ≠ spec.alloc.nextSlot + 1 by omega,
      show spec.alloc.nextSlot ≠ spec.alloc.nextSlot + 5 by omega, hIn.xloVal, hIn.xhiVal]
    exact udiv64_shift_xhi_eq hIn.math.numNext
  · simp only [f8, f7, f6, f5, f4, f3, f2, f1, Frame.set_slots, ↓reduceIte, req.quotNe,
      show spec.quotLo ≠ t1 by omega, show spec.quotLo ≠ xlo by omega,
      show spec.quotLo ≠ xhi by omega, hIn.qloVal]
    exact shl1_only ((spec.dividend / 2 ^ (64 - iter)) / spec.divisor)
  · simp only [f8, f7, f6, f5, f4, f3, f2, f1, Frame.set_slots, ↓reduceIte, req.quotNe,
      req.quotNe.symm, show spec.quotHi ≠ t1 by omega, show spec.quotHi ≠ xlo by omega,
      show spec.quotHi ≠ xhi by omega, show t1 ≠ spec.quotHi by omega,
      show spec.quotLo ≠ xlo by omega, show spec.quotLo ≠ xhi by omega,
      show spec.quotLo ≠ t1 by omega, hIn.qloVal, hIn.qhiVal]
    simpa using
      shl1_hi (a := (spec.dividend / 2 ^ (64 - iter)) / spec.divisor) (b := 0) hIn.math.quotLt63
        (by omega)

/-- Shifting the high dividend limb right by 31 extracts bit 63 of the shifted dividend. -/
private theorem udiv64_top_bit_eval {x iter : Nat} :
    Flat.BinOp.shr.eval (BitVec.ofNat 32 (((x * 2 ^ iter) % 2 ^ 64) / 2 ^ 32)) 31#32 =
      BitVec.ofNat 32 (((x * 2 ^ iter) % 2 ^ 64) / 2 ^ 63) := by
  simp only [Flat.BinOp.eval]
  apply BitVec.eq_of_toNat_eq
  have hxm : (x * 2 ^ iter) % 2 ^ 64 / 2 ^ 32 < 2 ^ 32 := div_pow32_lt (Nat.mod_lt _ (by decide))
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxm,
    show (31 : Nat) % 2 ^ 32 = 31 by decide, Nat.shiftRight_eq_div_pow]
  rw [Nat.div_div_eq_div_mul, show 2 ^ 32 * 2 ^ 31 = 2 ^ 63 by decide,
    Nat.mod_eq_of_lt
      (Nat.div_lt_of_lt_mul
        (by
          rw [show 2 ^ 63 * 2 ^ 32 = 2 ^ 95 by decide]
          exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)))]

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
  let xlo := spec.alloc.nextSlot
  let xhi := spec.alloc.nextSlot + 1
  let cnt := spec.alloc.nextSlot + 2
  let topX := spec.alloc.nextSlot + 4
  let t1 := spec.alloc.nextSlot + 5
  have hInv0 := hInv.1
  have hqLo := req.quotLoLt
  have hqHi := req.quotHiLt
  have hrLo := req.remLoLt
  have hrHi := req.remHiLt
  have bTopX := Reaches.bin (ctx := spec.flatCtx) sTk topX .shr (.slot xhi) (.imm 31)
  let sTop : Flat.State 32 :=
    { sTk with frame := sTk.frame.set topX (Flat.BinOp.shr.eval (sTk.frame.slots xhi) 31#32) }
  have hTopXVal :
    sTop.frame.slots topX = BitVec.ofNat 32 (((spec.dividend * 2 ^ iter) % 2 ^ 64) / 2 ^ 63) := by
    have hXhiTk :
      sTk.frame.slots xhi = BitVec.ofNat 32 (((spec.dividend * 2 ^ iter) % 2 ^ 64) / 2 ^ 32) :=
      hInv0.xhiVal
    simp only [sTop, Frame.set_slots, ↓reduceIte, hXhiTk]
    exact udiv64_top_bit_eval
  obtain ⟨fR, hROut⟩ :=
    udiv64_shift_r_step req
      ⟨hMath, hTopXVal, by
        simpa [sTop, Frame.set_slots, show spec.remLo ≠ topX by omega] using hInv0.rloVal, by
        simpa [sTop, Frame.set_slots, show spec.remHi ≠ topX by omega] using hInv0.rhiVal⟩
  have hKeepR : ∀ k, k ≠ spec.remLo → k ≠ spec.remHi → k ≠ t1 → fR.slots k = sTop.frame.slots k :=
    fun k h1 h2 h3 =>
    execPure_slots hROut.exec (by simp [udiv64ShiftRCode, pureWrites, seqs, h1, h2, h3, t1])
  obtain ⟨fQ, hQOut⟩ :=
    udiv64_shift_xq_step req
      ⟨hMath, by
        rw [hKeepR xlo (by omega) (by omega) (by omega)]
        simpa [sTop, Frame.set_slots, show xlo ≠ topX by omega] using hInv0.xloVal, by
        rw [hKeepR xhi (by omega) (by omega) (by omega)]
        simpa [sTop, Frame.set_slots, show xhi ≠ topX by omega] using hInv0.xhiVal, by
        rw [hKeepR spec.quotLo req.qrLoLo req.qrLoHi (by omega)]
        simpa [sTop, Frame.set_slots, show spec.quotLo ≠ topX by omega] using hInv0.qloVal, by
        rw [hKeepR spec.quotHi req.qrHiLo req.qrHiHi (by omega)]
        simpa [sTop, Frame.set_slots, show spec.quotHi ≠ topX by omega] using hInv0.qhiVal⟩
  have hKeepQ :
    ∀ k, k ≠ spec.quotLo → k ≠ spec.quotHi → k ≠ xlo → k ≠ xhi → k ≠ t1 → fQ.slots k = fR.slots k :=
    fun k h1 h2 h3 h4 h5 =>
    execPure_slots hQOut.exec
      (by simp [udiv64ShiftXQCode, pureWrites, seqs, h1, h2, h3, h4, h5, xlo, xhi, t1])
  refine
    ⟨{ sTop with frame := fQ },
      Reaches.seqs_cons bTopX
        (Reaches.seqs_append (Reaches.of_execPure hROut.exec) (Reaches.of_execPure hQOut.exec)),
      (execPure_dataAddr hQOut.exec).trans ((execPure_dataAddr hROut.exec).trans hInv0.dataAddr),
      hInv0.mem, hInv0.world, hInv.2, fun k hk h1 h2 h3 h4 => ?_, ?_, hQOut.xloVal, hQOut.xhiVal,
      hQOut.qloVal, hQOut.qhiVal,
      (hKeepQ spec.remLo req.qrLoLo.symm req.qrHiLo.symm (by omega) (by omega) (by omega)).trans
        hROut.remLoVal,
      (hKeepQ spec.remHi req.qrLoHi.symm req.qrHiHi.symm (by omega) (by omega) (by omega)).trans
        hROut.remHiVal⟩
  · rw [hKeepQ k h1 h2 (by omega) (by omega) (by omega), hKeepR k h3 h4 (by omega)]
    simpa [sTop, Frame.set_slots, show k ≠ topX by omega] using hInv0.preserved k hk h1 h2 h3 h4
  · rw [hKeepQ cnt (by omega) (by omega) (by omega) (by omega) (by omega),
      hKeepR cnt (by omega) (by omega) (by omega)]
    simpa [sTop, Frame.set_slots, show cnt ≠ topX by omega] using hInv0.cntVal

/-- Evaluating `udiv64GeCode` computes the `divisor ≤ r'` flag and reaches `Udiv64PreSub`. -/
private theorem udiv64_ge_phase {spec : Udiv64Spec} {iter : Nat} {sShift : Flat.State 32}
    (req : Udiv64Req spec) (hMath : Udiv64StepMath spec.dividend spec.divisor iter)
    (hShift : Udiv64Shifted spec iter sShift) :
    ∃ sGe, Reaches spec.flatCtx (udiv64GeCode spec) sShift sGe ∧ Udiv64PreSub spec iter sGe := by
  let t2 := spec.alloc.nextSlot + 6
  let ge := spec.alloc.nextSlot + 7
  let eqHi := spec.alloc.nextSlot + 8
  let leLo := spec.alloc.nextSlot + 9
  let f1 :=
    sShift.frame.set ge
      (Flat.BinOp.ult.eval (spec.denHi.eval sShift.frame) (sShift.frame.slots spec.remHi))
  let f2 := f1.set eqHi (Flat.BinOp.eq.eval (spec.denHi.eval f1) (f1.slots spec.remHi))
  let f3 := f2.set leLo (Flat.BinOp.ule.eval (spec.denLo.eval f2) (f2.slots spec.remLo))
  let f4 := f3.set t2 (Flat.BinOp.band.eval (f3.slots eqHi) (f3.slots leLo))
  let f5 := f4.set ge (Flat.BinOp.bor.eval (f4.slots ge) (f4.slots t2))
  have hexGe : execPure sShift.frame (udiv64GeCode spec) = some f5 := by
    simp only [udiv64GeCode, execPure, seqs, Option.bind_some]
    rfl
  have hKeep : ∀ k, k ≠ ge → k ≠ eqHi → k ≠ leLo → k ≠ t2 → f5.slots k = sShift.frame.slots k :=
    fun k h1 h2 h3 h4 =>
    execPure_slots hexGe
      (by simp [udiv64GeCode, pureWrites, seqs, h1, h2, h3, h4, ge, eqHi, leLo, t2])
  have hDen0 := udiv64_eval_den req hShift.preserved
  have hDenHi1 : spec.denHi.eval f1 = BitVec.ofNat 32 (spec.divisor / 2 ^ 32) :=
    (udiv64_eval_den req (cur := { sShift with frame := f1 }) fun k hk h1 h2 h3 h4 => by
        simpa [f1, Frame.set_slots, show k ≠ ge by omega] using hShift.preserved k hk h1 h2 h3 h4).2
  have hDenLo2 : spec.denLo.eval f2 = BitVec.ofNat 32 (spec.divisor % 2 ^ 32) :=
    (udiv64_eval_den req (cur := { sShift with frame := f2 }) fun k hk h1 h2 h3 h4 => by
        simpa [f2, f1, Frame.set_slots, show k ≠ eqHi by omega, show k ≠ ge by omega] using
          hShift.preserved k hk h1 h2 h3 h4).1
  have hrLo := req.remLoLt
  have hrHi := req.remHiLt
  have hGeVal :
    f5.slots ge =
      BitVec.ofNat 32
        (if
            spec.divisor ≤
              2 * ((spec.dividend / 2 ^ (64 - iter)) % spec.divisor) +
                ((spec.dividend * 2 ^ iter) % 2 ^ 64) / 2 ^ 63 then
          1
        else 0) := by
    simp only [f5, f4, f3, Frame.set_slots, ↓reduceIte, show ge ≠ t2 by omega,
      show ge ≠ leLo by omega, show eqHi ≠ leLo by omega]
    rw [hDenLo2]
    simp only [f2, Frame.set_slots, ↓reduceIte, show ge ≠ eqHi by omega,
      show spec.remLo ≠ eqHi by omega]
    rw [hDenHi1]
    simp only [f1, Frame.set_slots, ↓reduceIte, show spec.remHi ≠ ge by omega,
      show spec.remLo ≠ ge by omega, hDen0.2, hShift.rloVal, hShift.rhiVal]
    exact udiv64_ge_eval req.divisorLt hMath.remShiftLt64
  have hqLo := req.quotLoLt
  have hqHi := req.quotHiLt
  have hKeepPres : ∀ k, k < spec.alloc.nextSlot + 6 → f5.slots k = sShift.frame.slots k :=
    fun k hk => hKeep k (by omega) (by omega) (by omega) (by omega)
  refine
    ⟨{ sShift with frame := f5 }, Reaches.of_execPure hexGe,
      ⟨(execPure_dataAddr hexGe).trans hShift.dataAddr, hShift.mem, hShift.world, hShift.cost,
        fun k hk h1 h2 h3 h4 => (hKeepPres k (by omega)).trans (hShift.preserved k hk h1 h2 h3 h4),
        (hKeepPres _ (by omega)).trans hShift.cntVal, (hKeepPres _ (by omega)).trans hShift.xloVal,
        (hKeepPres _ (by omega)).trans hShift.xhiVal, (hKeepPres _ (by omega)).trans hShift.qloVal,
        (hKeepPres _ (by omega)).trans hShift.qhiVal, (hKeepPres _ (by omega)).trans hShift.rloVal,
        (hKeepPres _ (by omega)).trans hShift.rhiVal⟩,
      hGeVal⟩

/-- Inputs for the conditional subtract step of `udiv64_sub_branch`. This is proof-only evidence. -/
private structure Udiv64SubIn (spec : Udiv64Spec) (iter : Nat) (sGe : Flat.State 32) : Prop where
  /-- step arithmetic facts -/
  math : Udiv64StepMath spec.dividend spec.divisor iter
  /-- pre-subtract state invariant -/
  pre : Udiv64PreSub spec iter sGe
  /-- divisor fits in the shifted remainder -/
  fits :
    spec.divisor ≤
      2 * ((spec.dividend / 2 ^ (64 - iter)) % spec.divisor) +
        ((spec.dividend * 2 ^ iter) % 2 ^ 64) / 2 ^ 63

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

/-- Setting bit 0 of the low limb of `2 * q` produces the low limb of `2 * q + 1`. -/
private theorem udiv64_sub_quot_lo {q : Nat} :
    Flat.BinOp.bor.eval (BitVec.ofNat 32 ((2 * q) % 2 ^ 32)) 1#32 =
      BitVec.ofNat 32 ((2 * q + 1) % 2 ^ 32) := by
  simp only [Flat.BinOp.eval]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (mod_pow32_lt _),
    show (1 : Nat) % 2 ^ 32 = 1 by decide]
  rw [two_mul_mod_or_one]

/-- The high quotient word is unchanged when setting bit 0 of `2 * q`. -/
private theorem udiv64_sub_quot_hi (q : Nat) :
    BitVec.ofNat 32 (2 * q / 2 ^ 32) = BitVec.ofNat 32 ((2 * q + 1) / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  rw [show (2 * q + 1) / 2 ^ 32 = 2 * q / 2 ^ 32 by omega]

/-- Pure frame produced by executing `udiv64SubCode` from `sGe`. -/
private def udiv64SubFrame (spec : Udiv64Spec) (sGe : Flat.State 32) : Flat.Frame 32 :=
  let brw := spec.alloc.nextSlot + 10
  let f1 :=
    sGe.frame.set brw (Flat.BinOp.ult.eval (sGe.frame.slots spec.remLo) (spec.denLo.eval sGe.frame))
  let f2 := f1.set spec.remLo (Flat.BinOp.sub.eval (f1.slots spec.remLo) (spec.denLo.eval f1))
  let f3 := f2.set spec.remHi (Flat.BinOp.sub.eval (f2.slots spec.remHi) (spec.denHi.eval f2))
  let f4 := f3.set spec.remHi (Flat.BinOp.sub.eval (f3.slots spec.remHi) (f3.slots brw))
  f4.set spec.quotLo (Flat.BinOp.bor.eval (f4.slots spec.quotLo) 1#32)

/-- Quotient and remainder limb equations after taking the subtract branch. Proof-only evidence. -/
private structure Udiv64SubLimbs (spec : Udiv64Spec) (iter : Nat) (fNext : Flat.Frame 32) :
    Prop where
  /-- low quotient limb matches iteration `iter + 1` -/
  quotLo :
    fNext.slots spec.quotLo =
      BitVec.ofNat 32 ((spec.dividend / 2 ^ (64 - (iter + 1))) / spec.divisor % 2 ^ 32)
  /-- high quotient limb matches iteration `iter + 1` -/
  quotHi :
    fNext.slots spec.quotHi =
      BitVec.ofNat 32 ((spec.dividend / 2 ^ (64 - (iter + 1))) / spec.divisor / 2 ^ 32)
  /-- low remainder limb matches iteration `iter + 1` -/
  remLo :
    fNext.slots spec.remLo =
      BitVec.ofNat 32 ((spec.dividend / 2 ^ (64 - (iter + 1))) % spec.divisor % 2 ^ 32)
  /-- high remainder limb matches iteration `iter + 1` -/
  remHi :
    fNext.slots spec.remHi =
      BitVec.ofNat 32 ((spec.dividend / 2 ^ (64 - (iter + 1))) % spec.divisor / 2 ^ 32)

/-- Quotient and remainder limb values in `udiv64SubFrame` when the subtract branch is taken. -/
private theorem udiv64_sub_taken_limbs {spec : Udiv64Spec} {iter : Nat} {sGe : Flat.State 32}
    (req : Udiv64Req spec) (hIn : Udiv64SubIn spec iter sGe) :
    Udiv64SubLimbs spec iter
      ((udiv64SubFrame spec sGe).set (spec.alloc.nextSlot + 2) (BitVec.ofNat 32 (iter + 1))) := by
  have hPre := hIn.pre.shifted
  have hMath := hIn.math
  have hle := hIn.fits
  let brw := spec.alloc.nextSlot + 10
  let f1 :=
    sGe.frame.set brw (Flat.BinOp.ult.eval (sGe.frame.slots spec.remLo) (spec.denLo.eval sGe.frame))
  let f2 := f1.set spec.remLo (Flat.BinOp.sub.eval (f1.slots spec.remLo) (spec.denLo.eval f1))
  let f3 := f2.set spec.remHi (Flat.BinOp.sub.eval (f2.slots spec.remHi) (spec.denHi.eval f2))
  let f4 := f3.set spec.remHi (Flat.BinOp.sub.eval (f3.slots spec.remHi) (f3.slots brw))
  let f5 := f4.set spec.quotLo (Flat.BinOp.bor.eval (f4.slots spec.quotLo) 1#32)
  have hDen0 := udiv64_eval_den req hPre.preserved
  have hDenLo1 : spec.denLo.eval f1 = BitVec.ofNat 32 (spec.divisor % 2 ^ 32) :=
    (udiv64_eval_den req (cur := { sGe with frame := f1 }) fun k hk h1 h2 h3 h4 => by
        simpa [f1, Frame.set_slots, show k ≠ brw by omega] using hPre.preserved k hk h1 h2 h3 h4).1
  have hDenHi2 : spec.denHi.eval f2 = BitVec.ofNat 32 (spec.divisor / 2 ^ 32) :=
    (udiv64_eval_den req (cur := { sGe with frame := f2 }) fun k hk h1 h2 h3 h4 => by
        simpa [f2, f1, Frame.set_slots, h3, show k ≠ brw by omega] using
          hPre.preserved k hk h1 h2 h3 h4).2
  have hqLo := req.quotLoLt
  have hqHi := req.quotHiLt
  have hrLo := req.remLoLt
  have hrHi := req.remHiLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [udiv64SubFrame, Frame.set_slots, ↓reduceIte,
      show spec.quotLo ≠ spec.alloc.nextSlot + 2 by omega, req.qrLoHi, req.qrLoLo,
      show spec.quotLo ≠ spec.alloc.nextSlot + 10 by omega, hPre.qloVal]
    rw [← hMath.quotNext, ite_eq_left hle]
    exact udiv64_sub_quot_lo
  · simp only [udiv64SubFrame, Frame.set_slots, ↓reduceIte,
      show spec.quotHi ≠ spec.alloc.nextSlot + 2 by omega, req.quotNe.symm, req.qrHiHi, req.qrHiLo,
      show spec.quotHi ≠ spec.alloc.nextSlot + 10 by omega, hPre.qhiVal]
    rw [← hMath.quotNext, ite_eq_left hle]
    exact udiv64_sub_quot_hi _
  · change (f5.set (spec.alloc.nextSlot + 2) (BitVec.ofNat 32 (iter + 1))).slots spec.remLo = _
    simp only [Frame.set_slots, ↓reduceIte, show spec.remLo ≠ spec.alloc.nextSlot + 2 by omega, f5,
      f4, f3, f2, req.qrLoLo.symm, req.remNe]
    rw [hDenLo1]
    simp only [f1, Frame.set_slots, ↓reduceIte, show spec.remLo ≠ brw by omega, hPre.rloVal,
      Flat.BinOp.eval]
    rw [← hMath.remNext, ite_eq_left hle]
    exact udiv64_sub_lo hle
  · change (f5.set (spec.alloc.nextSlot + 2) (BitVec.ofNat 32 (iter + 1))).slots spec.remHi = _
    simp only [Frame.set_slots, ↓reduceIte, show spec.remHi ≠ spec.alloc.nextSlot + 2 by omega, f5,
      f4, f3, req.qrLoHi.symm]
    rw [hDenHi2]
    simp only [f2, f1, Frame.set_slots, ↓reduceIte, req.remNe.symm, show spec.remHi ≠ brw by omega,
      show brw ≠ spec.remHi by omega, show brw ≠ spec.remLo by omega, hPre.rhiVal, hPre.rloVal,
      hDen0.1, Flat.BinOp.eval]
    rw [← hMath.remNext, ite_eq_left hle]
    exact udiv64_sub_hi req.divisorLt hMath.remShiftLt64 hle

/-- Executes the taken subtraction branch of one restoring division iteration. -/
private theorem udiv64_sub_taken {spec : Udiv64Spec} {iter : Nat} {sGe : Flat.State 32}
    (req : Udiv64Req spec) (hIn : Udiv64SubIn spec iter sGe) :
    ∃ sAfter, Udiv64SubOut spec iter (udiv64SubCode spec) sGe sAfter := by
  have hPre := hIn.pre.shifted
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
  have hqLo := req.quotLoLt
  have hrLo := req.remLoLt
  have hrHi := req.remHiLt
  have hKeepCnt :
    ∀ k,
      k ≠ cnt →
        k ≠ spec.quotLo →
        k ≠ spec.remLo →
        k ≠ spec.remHi →
        k ≠ brw → (f5.set cnt (BitVec.ofNat 32 (iter + 1))).slots k = sGe.frame.slots k := by
    intro k h0 h1 h2 h3 h4
    rw [Frame.set_slots, ite_eq_right h0, hKeep k h1 h2 h3 h4]
  have hLimbs := udiv64_sub_taken_limbs req hIn
  exact
    ⟨{ sGe with frame := f5 }, Reaches.of_execPure hexSub,
      ⟨(execPure_dataAddr hexSub).trans hPre.dataAddr, hPre.mem, hPre.world, hPre.cost,
        fun k hk h1 h2 h3 h4 =>
        (hKeepCnt k (by omega) h1 h3 h4 (by omega)).trans (hPre.preserved k hk h1 h2 h3 h4), by
        simp [Frame.set_slots],
        (hKeepCnt _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans hPre.xloVal,
        (hKeepCnt _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans hPre.xhiVal,
        hLimbs.quotLo, hLimbs.quotHi, hLimbs.remLo, hLimbs.remHi⟩,
      (hKeep cnt (by omega) (by omega) (by omega) (by omega)).trans hPre.cntVal⟩

/-- Executes the conditional subtraction branch of one restoring division iteration. -/
private theorem udiv64_sub_branch {spec : Udiv64Spec} {iter : Nat} {sGe : Flat.State 32}
    (req : Udiv64Req spec) (hMath : Udiv64StepMath spec.dividend spec.divisor iter)
    (hPre : Udiv64PreSub spec iter sGe) :
    ∃ sAfter,
      Udiv64SubOut spec iter (.ite (.slot (spec.alloc.nextSlot + 7)) (udiv64SubCode spec) .skip) sGe
        sAfter := by
  by_cases hle :
    spec.divisor ≤
      2 * ((spec.dividend / 2 ^ (64 - iter)) % spec.divisor) +
        ((spec.dividend * 2 ^ iter) % 2 ^ 64) / 2 ^ 63
  · obtain ⟨sAfter, hOut⟩ := udiv64_sub_taken req ⟨hMath, hPre, hle⟩
    have hGe1 : sGe.frame.slots (spec.alloc.nextSlot + 7) = 1#32 := by simp [hPre.geVal, hle]
    exact
      ⟨sAfter, Reaches.ite_true (by simp [Flat.Operand.eval, hGe1]) hOut.reach, hOut.nextInv,
        hOut.cntVal⟩
  · have hGe0 : sGe.frame.slots (spec.alloc.nextSlot + 7) = 0#32 := by simp [hPre.geVal, hle]
    have hSh := hPre.shifted
    have hqLo := req.quotLoLt
    have hqHi := req.quotHiLt
    have hrLo := req.remLoLt
    have hrHi := req.remHiLt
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
  have hReachFull :
    Reaches spec.flatCtx
      (seqs
        [.mov spec.alloc.nextSlot spec.numLo, .mov (spec.alloc.nextSlot + 1) spec.numHi,
          .mov spec.quotLo (.imm 0), .mov spec.quotHi (.imm 0), .mov spec.remLo (.imm 0),
          .mov spec.remHi (.imm 0), .mov (spec.alloc.nextSlot + 2) (.imm 0),
          .block (.loop (udiv64LoopBody spec))])
      spec.startState endState :=
    Reaches.seqs_append hInit
      (hReachLoop :
        Reaches spec.flatCtx (seqs [.block (.loop (udiv64LoopBody spec))]) initState endState)
  have hCodeEq :
    seqs
        [.mov spec.alloc.nextSlot spec.numLo, .mov (spec.alloc.nextSlot + 1) spec.numHi,
          .mov spec.quotLo (.imm 0), .mov spec.quotHi (.imm 0), .mov spec.remLo (.imm 0),
          .mov spec.remHi (.imm 0), .mov (spec.alloc.nextSlot + 2) (.imm 0),
          .block (.loop (udiv64LoopBody spec))] =
      spec.code := by
    rw [← hCode]
    rfl
  have hReach : Reaches spec.flatCtx spec.code spec.startState endState := by
    rw [← hCodeEq]
    exact hReachFull
  have hqLo := hInv64.qloVal
  have hqHi := hInv64.qhiVal
  have hrLo := hInv64.rloVal
  have hrHi := hInv64.rhiVal
  simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one] at hqLo hqHi hrLo hrHi
  exact
    ⟨endState, hAfterNext, hAfterWork, hReach, hInv64.preserved, hInv64.dataAddr, hInv64.mem,
      hInv64.world, hInv64.cost, hqLo, hqHi, hrLo, hrHi⟩

end Millipede.Lower.Sim
