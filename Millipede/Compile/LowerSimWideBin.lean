module

public import Millipede.Compile.LowerSimWide
public import Millipede.Compile.LowerSimWideBinArith
import Millipede.Core.Sem

/-!
# Simulation of wide 64-bit binary operations on 32-bit targets

Simulation proofs for shifts, division, modulo, and top-level dispatch of `binWideCode`, driven by
`LowerSimHoare` Hoare triples and the limb homomorphism in `LowerSimLimb64`. `binWide_shl_reaches`
handles 64-bit left shifts, `binWide_shr_reaches` handles logical and arithmetic right shifts,
`binWide_udiv_reaches` and `binWide_sdiv_reaches` handle unsigned and signed 64-bit division and
modulo, and `binWideCode_reaches` dispatches all non-comparison 64-bit binary operators.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## Shared helpers for shifts and signed division -/

/-- A slot at or above an operand's slot bound is absent from `operandSlots`. -/
private theorem slot_not_mem_of_ge {a b : Nat} {op : Flat.Operand}
    (hBelow : ∀ m ∈ operandSlots op, m < a) (hGe : a ≤ b) : b ∉ operandSlots op := fun hm =>
  absurd (hBelow b hm) (Nat.not_lt.mpr hGe)

/-- Distinct slot indices do not collide in `operandSlots`. -/
private theorem slot_not_mem_ne {a b : Nat} (h : a ≠ b) : a ∉ operandSlots (.slot b) := by
  simp [operandSlots, h]

/-- Unsigned magnitude of a 64-bit two's-complement integer. -/
private def sdivAbs (x : Nat) : Nat :=
  if x < 2 ^ 63 then x else (2 ^ 64 - x) % 2 ^ 64

/-- Sign bit word (`1#32` when negative, `0#32` when non-negative) of a 64-bit integer. -/
private def sdivSign (x : Nat) : Word 32 :=
  if !(x < 2 ^ 63) then 1#32 else 0#32

/-- The unsigned magnitude of a signed 64-bit value fits in 64 bits. -/
private theorem sdiv_abs_lt {x : Nat} (hx : x < 2 ^ 64) : sdivAbs x < 2 ^ 64 := by
  unfold sdivAbs
  split
  · omega
  · exact Nat.mod_lt _ (by decide)

/-- The unsigned magnitude of a nonzero signed 64-bit value is positive. -/
private theorem sdiv_abs_pos {x : Nat} (hx : x < 2 ^ 64) (hne : x ≠ 0) : 0 < sdivAbs x := by
  unfold sdivAbs
  split
  · omega
  · rw [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - x < 2 ^ 64)]
    omega

/-- Shift amount `(32#32 - b#32).toNat % 32` equals `32 - b` when `0 < b < 32`. -/
private theorem bv32_sub_32_shift {b : Nat} (hbPos : 0 < b) (hb32 : b < 32) :
    (32#32 - BitVec.ofNat 32 b).toNat % 32 = 32 - b := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b < 2 ^ 32)]
  omega

/-- Shift amount `(b#32 - 32#32).toNat % 32` equals `b - 32` when `32 ≤ b < 64`. -/
private theorem bv32_sub_ge32_shift {b : Nat} (hbGe32 : 32 ≤ b) (hbLt64 : b < 64) :
    (BitVec.ofNat 32 b - 32#32).toNat % 32 = b - 32 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b < 2 ^ 32)]
  omega

/-! ## Wide 64-bit shifts -/

/-- Precondition holding the evaluated low/high limbs of `lhs` and low limb of `rhs` for shifts.
This is proof-only evidence. -/
private structure ShiftPre (c : WideBinCtx) (st : Flat.State 32) : Prop where
  /-- low 32-bit limb of `lhs` -/
  lhsLo : c.lhsLo.eval st.frame = lo32 (BitVec.ofNat 64 c.lhsVal)
  /-- high 32-bit limb of `lhs` -/
  lhsHi : c.lhsHi.eval st.frame = hi32 (BitVec.ofNat 64 c.lhsVal)
  /-- low 32-bit limb of `rhs` holding the shift amount -/
  rhsLo : c.rhsLo.eval st.frame = BitVec.ofNat 32 c.rhsVal

/-- Postcondition holding the low and high 32-bit limbs of `c.resultVal` in `(c.dstLo, c.dstHi)`. -/
private abbrev PairOut (c : WideBinCtx) (st : Flat.State 32) : Prop :=
  st.frame.slots c.dstLo = BitVec.ofNat 32 (valNumber c.resultVal % 2 ^ 32) ∧
    st.frame.slots c.dstHi = BitVec.ofNat 32 (valNumber c.resultVal / 2 ^ 32)

/-- Branch specification for the shared 3-way 64-bit shift `ite` dispatch (`b = 0`, `0 < b < 32`,
and `32 ≤ b < 64`). This is proof-only evidence. -/
private structure WideShiftBranches (c : WideBinCtx) (ltBranch geBranch : Flat.Stmt) : Prop where
  /-- lowered shift code has the standard 3-way `ite` shape -/
  codeEq :
    seqs
        [.bin c.alloc.nextSlot .eq c.rhsLo (.imm 0),
          .ite (.slot c.alloc.nextSlot) (seqs [.mov c.dstLo c.lhsLo, .mov c.dstHi c.lhsHi])
            (seqs
              [.bin (c.alloc.nextSlot + 1) .ult c.rhsLo (.imm 32),
                .ite (.slot (c.alloc.nextSlot + 1)) ltBranch geBranch])] =
      c.code
  /-- slot counter does not decrease -/
  slotsLe : c.alloc.nextSlot ≤ c.after.nextSlot
  /-- work bound is unchanged -/
  workEq : c.after.work = c.alloc.work
  /-- shift amount fits below 64 -/
  rhsLt64 : c.rhsVal < 64
  /-- zero shift preserves `lhsVal` -/
  onZero : c.rhsVal = 0 → valNumber c.resultVal = c.lhsVal
  /-- `0 < b < 32` branch satisfies its Hoare spec on the shift-guard post-state -/
  onLt32 :
    0 < c.rhsVal →
      c.rhsVal < 32 →
      FlatSpec c.flatCtx (Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi) 0 (ShiftPre c) ltBranch
        (PairOut c)
  /-- `32 ≤ b < 64` branch satisfies its Hoare spec on the shift-guard post-state -/
  onGe32 :
    32 ≤ c.rhsVal →
      FlatSpec c.flatCtx (Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi) 0 (ShiftPre c) geBranch
        (PairOut c)

/-- Pure Hoare step targeting `Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi`. -/
private theorem pure_pair_spec {c : WideBinCtx} {code : Flat.Stmt} {P Q : Flat.State 32 → Prop}
    (hPure : isPure code = true)
    (hWrites : ∀ d ∈ pureWrites code, d = c.dstLo ∨ d = c.dstHi ∨ c.alloc.nextSlot ≤ d)
    (hPost : ∀ st, P st → Q { st with frame := runPure st.frame code }) :
    FlatSpec c.flatCtx (Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi) 0 P code Q :=
  FlatSpec.of_isPure hPure
    (fun d hd => by
      have := hWrites d hd
      simp only [Footprint.pair]
      omega)
    hPost

/-- Hoare spec for the `rhsVal ≠ 0` inner `ite` of a 64-bit shift (`0 < b < 32` vs `32 ≤ b < 64`). -/
private theorem wideShift_nonzero_spec {c : WideBinCtx} {ltBranch geBranch : Flat.Stmt}
    (req : WideBinReq c) (br : WideShiftBranches c ltBranch geBranch) (hPos : 0 < c.rhsVal) :
    FlatSpec c.flatCtx (Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi) 0 (ShiftPre c)
      (seqs
        [.bin (c.alloc.nextSlot + 1) .ult c.rhsLo (.imm 32),
          .ite (.slot (c.alloc.nextSlot + 1)) ltBranch geBranch])
      (PairOut c) := by
  have args := req.args
  have hMod32 : c.rhsVal < 2 ^ 32 := Nat.lt_trans br.rhsLt64 (by decide)
  have hGuard :
    FlatSpec c.flatCtx (Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi) 0 (ShiftPre c)
      (.bin (c.alloc.nextSlot + 1) .ult c.rhsLo (.imm 32))
      (fun st =>
        ShiftPre c st ∧
          st.frame.slots (c.alloc.nextSlot + 1) = if c.rhsVal < 32 then 1#32 else 0#32) := by
    refine
      pure_pair_spec rfl
        (fun d hd => by
          simp only [pureWrites, List.mem_singleton] at hd
          omega)
        fun st hPre =>
        ⟨⟨(operand_eval_set_ge args.aloBelow (by omega)).trans hPre.lhsLo,
            (operand_eval_set_ge args.ahiBelow (by omega)).trans hPre.lhsHi,
            (operand_eval_set_ge args.bloBelow (by omega)).trans hPre.rhsLo⟩,
          by
          simp only [runPure, set_slots_self, Operand.eval_imm, hPre.rhsLo, Flat.BinOp.eval,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMod32, show (32#32).toNat = 32 by decide]
          split <;> rfl⟩
  exact
    (hGuard.seqs_cons (ss := [_])
          ((FlatSpec.ite_bool (br :=
                ⟨c.alloc.nextSlot + 1, decide (c.rhsVal < 32), ltBranch, geBranch⟩)
                (fun hlt => br.onLt32 hPos (of_decide_eq_true hlt)) fun hge =>
                br.onGe32 (Nat.le_of_not_lt (of_decide_eq_false hge))).conseq
            (fun _ h => ⟨h.1, by simpa using h.2⟩) fun _ h => h)).castCost
      rfl

/-- Hoare spec for the zero-shift check `.bin nextSlot .eq rhsLo (.imm 0)`. -/
private theorem wideShift_isZero_spec {c : WideBinCtx} (req : WideBinReq c)
    (hbLt64 : c.rhsVal < 64) :
    FlatSpec c.flatCtx (Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi) 0
      (fun st => st = c.startState) (.bin c.alloc.nextSlot .eq c.rhsLo (.imm 0))
      (fun st =>
        ShiftPre c st ∧ st.frame.slots c.alloc.nextSlot = if c.rhsVal = 0 then 1#32 else 0#32) := by
  have args := req.args
  have hMod32 : c.rhsVal < 2 ^ 32 := Nat.lt_trans hbLt64 (by decide)
  have hbloB : c.rhsLo.eval c.startState.frame = BitVec.ofNat 32 c.rhsVal := by
    rw [args.hblo, Nat.mod_eq_of_lt hMod32]
  refine
    pure_pair_spec rfl
      (fun d hd => by
        simp only [pureWrites, List.mem_singleton] at hd
        omega)
      fun st hEq => ?_
  subst hEq
  refine
    ⟨⟨(operand_eval_set_ge args.aloBelow (Nat.le_refl _)).trans (by rw [args.halo, lo32_ofNat]),
        (operand_eval_set_ge args.ahiBelow (Nat.le_refl _)).trans
          (by rw [args.hahi, hi32_ofNat args.ha]),
        (operand_eval_set_ge args.bloBelow (Nat.le_refl _)).trans hbloB⟩,
      ?_⟩
  simp only [runPure, set_slots_self, Operand.eval_imm, hbloB, Flat.BinOp.eval]
  by_cases h0 : c.rhsVal = 0
  · simp [h0]
  · have hne : BitVec.ofNat 32 c.rhsVal ≠ 0#32 := fun heq => by
      have hN := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMod32] at hN
      omega
    simp [h0, hne]

/-- Composes the 3-way shift guard and branch Hoare specs into `WidePairPost`. -/
private theorem wideShift_dispatch {c : WideBinCtx} {ltBranch geBranch : Flat.Stmt}
    (req : WideBinReq c) (br : WideShiftBranches c ltBranch geBranch) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have args := req.args
  have hCopy :
    FlatSpec c.flatCtx (Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi) 0
      (fun st => ShiftPre c st ∧ c.rhsVal = 0) (seqs [.mov c.dstLo c.lhsLo, .mov c.dstHi c.lhsHi])
      (PairOut c) := by
    refine
      pure_pair_spec rfl
        (fun d hd => by
          simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
          omega)
        fun st hPre => by
        have hVal0 := br.onZero hPre.2
        dsimp only [runPure, seqs]
        exact
          ⟨by simp only [Frame.set_slots, args.hrNe, ↓reduceIte, hPre.1.lhsLo, lo32_ofNat, hVal0],
            by
            simp only [Frame.set_slots, ↓reduceIte, operand_eval_set_not_mem args.rloNot.ahi,
              hPre.1.lhsHi, hi32_ofNat args.ha, hVal0]⟩
  have hIte :
    FlatSpec c.flatCtx (Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi) 0
      (fun st =>
        ShiftPre c st ∧ st.frame.slots c.alloc.nextSlot = if c.rhsVal = 0 then 1#32 else 0#32)
      (.ite (.slot c.alloc.nextSlot) (seqs [.mov c.dstLo c.lhsLo, .mov c.dstHi c.lhsHi])
        (seqs
          [.bin (c.alloc.nextSlot + 1) .ult c.rhsLo (.imm 32),
            .ite (.slot (c.alloc.nextSlot + 1)) ltBranch geBranch]))
      (PairOut c) :=
    (FlatSpec.ite_bool (br :=
          ⟨c.alloc.nextSlot, decide (c.rhsVal = 0),
            seqs [.mov c.dstLo c.lhsLo, .mov c.dstHi c.lhsHi],
            seqs
              [.bin (c.alloc.nextSlot + 1) .ult c.rhsLo (.imm 32),
                .ite (.slot (c.alloc.nextSlot + 1)) ltBranch geBranch]⟩)
          (fun h0 => hCopy.conseq (fun _ h => ⟨h, of_decide_eq_true h0⟩) fun _ h => h) fun hne =>
          wideShift_nonzero_spec req br (Nat.pos_of_ne_zero (of_decide_eq_false hne))).conseq
      (fun _ h => ⟨h.1, by simpa using h.2⟩) fun _ h => h
  have hWorkEq := br.workEq
  refine WidePairPost.of_flatSpec br.slotsLe (by omega) ?_
  rw [← br.codeEq]
  exact ((wideShift_isZero_spec req br.rhsLt64).seqs_cons (ss := [_]) hIte).castCost (by omega)

/-- Hoare spec for the `0 < rhsVal < 32` branch of 64-bit `shl`. -/
private theorem shl_lt32_spec {c : WideBinCtx} (req : WideBinReq c) (hop : c.op = .shl)
    (hbPos : 0 < c.rhsVal) (hb32 : c.rhsVal < 32) :
    FlatSpec c.flatCtx (Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi) 0 (ShiftPre c)
      (seqs
        [.bin (c.alloc.nextSlot + 2) .sub (.imm 32) c.rhsLo,
          .bin (c.alloc.nextSlot + 4) .shr c.lhsLo (.slot (c.alloc.nextSlot + 2)),
          .bin c.dstHi .shl c.lhsHi c.rhsLo,
          .bin c.dstHi .bor (.slot c.dstHi) (.slot (c.alloc.nextSlot + 4)),
          .bin c.dstLo .shl c.lhsLo c.rhsLo])
      (PairOut c) := by
  have args := req.args
  have hrLoLt := args.hrlo_lt
  have hrHiLt := args.hrhi_lt
  have hB :=
    binApply_w32_wide (bin := ⟨c.op, c.scalarTy, c.lhsVal, c.rhsVal, c.resultVal⟩) req.tyWide
      ⟨args.ha, args.hb⟩ req.applied
  have hRes64 :
    BitVec.ofNat 64 (valNumber c.resultVal) = BitVec.ofNat 64 c.lhsVal <<< c.rhsVal := by
    rcases req.tyWide with hTy | hTy <;>
      simpa [hop, hTy, binOpOf, Flat.BinOp.eval, Nat.mod_eq_of_lt (by omega : c.rhsVal < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : c.rhsVal < 64)] using hB.1
  refine
    pure_pair_spec rfl
      (fun d hd => by
        simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
        omega)
      fun st hPre => ?_
  have hLimbs := limbs_of_pair64 (pair64_shl_lt32 (BitVec.ofNat 64 c.lhsVal) hbPos hb32) hRes64 hB.2
  have hbMod : (BitVec.ofNat 32 c.rhsVal).toNat % 32 = c.rhsVal := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c.rhsVal < 2 ^ 32),
      Nat.mod_eq_of_lt hb32]
  refine ⟨?_, ?_⟩
  · dsimp only [runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ↓reduceIte, operand_eval_set_ge args.aloBelow,
      operand_eval_set_ge args.bloBelow, operand_eval_set_not_mem args.rhiNot.alo,
      operand_eval_set_not_mem args.rhiNot.blo, hPre.lhsLo, hPre.rhsLo, Flat.BinOp.eval, hbMod]
    exact hLimbs.1
  · dsimp only [runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, args.hrNe.symm,
      Operand.eval_slot, Operand.eval_imm, operand_eval_set_ge args.aloBelow,
      operand_eval_set_ge args.ahiBelow, operand_eval_set_ge args.bloBelow, hPre.lhsLo, hPre.lhsHi,
      hPre.rhsLo, Flat.BinOp.eval, hbMod, bv32_sub_32_shift hbPos hb32]
    exact hLimbs.2

/-- Extracts the `< 64` shift-amount bound for 64-bit `shl` and `shr`. -/
private theorem wideShift_rhsLt64 {c : WideBinCtx} (req : WideBinReq c)
    (hop : c.op = .shl ∨ c.op = .shr) : c.rhsVal < 64 := by
  have hApp := req.applied
  by_cases hb64 : c.rhsVal < 64
  · exact hb64
  · rcases hop with hOp | hOp <;> rcases req.tyWide with hTy | hTy <;>
      simp [hOp, hTy, Core.BinOp.apply, Core.BinOp.applyNat, Core.BinOp.applySigned, Scalar.signed,
        Core.BinOp.isSigned, Scalar.shiftBits, Scalar.hasWrap, hb64, Scalar.result] at hApp

/-- Extracts allocator slot growth and zero work cost from lowering 64-bit `shl` or `shr`. -/
private theorem wideShift_alloc {c : WideBinCtx} (req : WideBinReq c)
    (hop : c.op = .shl ∨ c.op = .shr) :
    c.alloc.nextSlot ≤ c.after.nextSlot ∧ c.after.work = c.alloc.work := by
  have hL := req.lowered
  rcases hop with hOp | hOp <;>
    · rw [hOp] at hL
      obtain ⟨-, hafter⟩ := Prod.mk.inj (Except.ok.inj hL)
      refine ⟨?_, ?_⟩
      · rw [← hafter]
        dsimp [binWideCode, freshSlot]
        omega
      · rw [← hafter]

/-- Simulation proof for 64-bit `shl` lowered by `binWideCode`. -/
private theorem binWide_shl_reaches {c : WideBinCtx} (req : WideBinReq c) (hop : c.op = .shl) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have args := req.args
  have hbLt64 := wideShift_rhsLt64 req (.inl hop)
  obtain ⟨hSlotsLe, hWorkEq⟩ := wideShift_alloc req (.inl hop)
  have hB :=
    binApply_w32_wide (bin := ⟨c.op, c.scalarTy, c.lhsVal, c.rhsVal, c.resultVal⟩) req.tyWide
      ⟨args.ha, args.hb⟩ req.applied
  have hRes64 :
    BitVec.ofNat 64 (valNumber c.resultVal) = BitVec.ofNat 64 c.lhsVal <<< c.rhsVal := by
    rcases req.tyWide with hTy | hTy <;>
      simpa [hop, hTy, binOpOf, Flat.BinOp.eval, Nat.mod_eq_of_lt (by omega : c.rhsVal < 2 ^ 64),
        Nat.mod_eq_of_lt hbLt64] using hB.1
  have hL := req.lowered
  rw [hop] at hL
  obtain ⟨hcode, -⟩ := Prod.mk.inj (Except.ok.inj hL)
  have hrLoLt := args.hrlo_lt
  have hrHiLt := args.hrhi_lt
  refine
    wideShift_dispatch req
      ⟨hcode, hSlotsLe, hWorkEq, hbLt64, fun hb0 => by
        have hNat := congrArg BitVec.toNat hRes64
        simpa [hb0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hB.2, Nat.mod_eq_of_lt args.ha] using hNat,
        fun hbPos hb32 => by simpa [Nat.add_assoc] using shl_lt32_spec req hop hbPos hb32,
        fun hbGe32 => ?_⟩
  refine
    pure_pair_spec rfl
      (fun d hd => by
        simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
        omega)
      fun st hPre => ?_
  have hLimbs :=
    limbs_of_pair64 (pair64_shl_ge32 (BitVec.ofNat 64 c.lhsVal) ⟨hbGe32, hbLt64⟩) hRes64 hB.2
  refine ⟨?_, ?_⟩
  · dsimp only [runPure, seqs]
    simp only [Frame.set_slots, ↓reduceIte]
    exact hLimbs.1
  · dsimp only [runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ↓reduceIte, args.hrNe.symm, Operand.eval_slot,
      Operand.eval_imm, operand_eval_set_ge args.aloBelow, hPre.lhsLo, hPre.rhsLo, Flat.BinOp.eval,
      bv32_sub_ge32_shift hbGe32 hbLt64]
    exact hLimbs.2

/-- Limb identities for 64-bit right shifts (`0 < b < 32` and `32 ≤ b < 64`), dispatching by
signedness. -/
private theorem shr_limbs {c : WideBinCtx} (req : WideBinReq c) (hop : c.op = .shr)
    (hbLt64 : c.rhsVal < 64) :
    (0 < c.rhsVal →
        c.rhsVal < 32 →
        ((lo32 (BitVec.ofNat 64 c.lhsVal) >>> c.rhsVal) |||
              (hi32 (BitVec.ofNat 64 c.lhsVal) <<< (32 - c.rhsVal))) =
            BitVec.ofNat 32 (valNumber c.resultVal % 2 ^ 32) ∧
          (if c.scalarTy.signed then Flat.BinOp.sar else Flat.BinOp.shr).eval
              (hi32 (BitVec.ofNat 64 c.lhsVal)) (BitVec.ofNat 32 c.rhsVal) =
            BitVec.ofNat 32 (valNumber c.resultVal / 2 ^ 32)) ∧
      (32 ≤ c.rhsVal →
        (c.scalarTy = .u64 →
            hi32 (BitVec.ofNat 64 c.lhsVal) >>> (c.rhsVal - 32) =
                BitVec.ofNat 32 (valNumber c.resultVal % 2 ^ 32) ∧
              0#32 = BitVec.ofNat 32 (valNumber c.resultVal / 2 ^ 32)) ∧
          (c.scalarTy = .i64 →
            (hi32 (BitVec.ofNat 64 c.lhsVal)).sshiftRight (c.rhsVal - 32) =
                BitVec.ofNat 32 (valNumber c.resultVal % 2 ^ 32) ∧
              (hi32 (BitVec.ofNat 64 c.lhsVal)).sshiftRight 31 =
                BitVec.ofNat 32 (valNumber c.resultVal / 2 ^ 32))) ∧
      (c.rhsVal = 0 → valNumber c.resultVal = c.lhsVal) := by
  have hB :=
    binApply_w32_wide (bin := ⟨c.op, c.scalarTy, c.lhsVal, c.rhsVal, c.resultVal⟩) req.tyWide
      ⟨req.args.ha, req.args.hb⟩ req.applied
  have hU :
    c.scalarTy = .u64 →
      BitVec.ofNat 64 (valNumber c.resultVal) = BitVec.ofNat 64 c.lhsVal >>> c.rhsVal :=
    fun hTy => by
    simpa [hop, hTy, binOpOf, Scalar.signed, Flat.BinOp.eval,
      Nat.mod_eq_of_lt (by omega : c.rhsVal < 2 ^ 64), Nat.mod_eq_of_lt hbLt64] using hB.1
  have hI :
    c.scalarTy = .i64 →
      BitVec.ofNat 64 (valNumber c.resultVal) = (BitVec.ofNat 64 c.lhsVal).sshiftRight c.rhsVal :=
    fun hTy => by
    simpa [hop, hTy, binOpOf, Scalar.signed, Flat.BinOp.eval,
      Nat.mod_eq_of_lt (by omega : c.rhsVal < 2 ^ 64), Nat.mod_eq_of_lt hbLt64] using hB.1
  refine ⟨fun hbPos hb32 => ?_, fun hbGe32 => ⟨fun hTy => ?_, fun hTy => ?_⟩, fun hb0 => ?_⟩
  · rcases req.tyWide with hTy | hTy
    · simpa [hTy, Scalar.signed, Flat.BinOp.eval, Nat.mod_eq_of_lt (by omega : c.rhsVal < 2 ^ 32),
        Nat.mod_eq_of_lt hb32] using
        limbs_of_pair64 (pair64_ushr_lt32 (BitVec.ofNat 64 c.lhsVal) hbPos hb32) (hU hTy) hB.2
    · simpa [hTy, Scalar.signed, Flat.BinOp.eval, Nat.mod_eq_of_lt (by omega : c.rhsVal < 2 ^ 32),
        Nat.mod_eq_of_lt hb32] using
        limbs_of_pair64 (pair64_sshr_lt32 (BitVec.ofNat 64 c.lhsVal) hbPos hb32) (hI hTy) hB.2
  · exact
      limbs_of_pair64 (pair64_ushr_ge32 (BitVec.ofNat 64 c.lhsVal) ⟨hbGe32, hbLt64⟩) (hU hTy) hB.2
  · exact
      limbs_of_pair64 (pair64_sshr_ge32 (BitVec.ofNat 64 c.lhsVal) ⟨hbGe32, hbLt64⟩) (hI hTy) hB.2
  · rcases req.tyWide with hTy | hTy
    · simpa [hb0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hB.2, Nat.mod_eq_of_lt req.args.ha] using
        congrArg BitVec.toNat (hU hTy)
    · simpa [hb0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hB.2, Nat.mod_eq_of_lt req.args.ha] using
        congrArg BitVec.toNat (hI hTy)

/-- Hoare spec for the `32 ≤ rhsVal < 64` branch of 64-bit `shr`. -/
private theorem shr_ge32_spec {c : WideBinCtx} (req : WideBinReq c) (hop : c.op = .shr)
    (hbGe : 32 ≤ c.rhsVal) (hbLt : c.rhsVal < 64) :
    FlatSpec c.flatCtx (Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi) 0 (ShiftPre c)
      (seqs
        [.bin (c.alloc.nextSlot + 3) .sub c.rhsLo (.imm 32),
          .bin c.dstLo (if c.scalarTy.signed then .sar else .shr) c.lhsHi
            (.slot (c.alloc.nextSlot + 3)),
          if c.scalarTy.signed then .bin c.dstHi .sar c.lhsHi (.imm 31) else .mov c.dstHi (.imm 0)])
      (PairOut c) := by
  have args := req.args
  have hrLoLt := args.hrlo_lt
  have hrHiLt := args.hrhi_lt
  have hShr := (shr_limbs req hop hbLt).2.1 hbGe
  rcases req.tyWide with hTy | hTy
  · simp only [hTy, Scalar.signed, Bool.false_eq_true, ↓reduceIte]
    refine
      pure_pair_spec rfl
        (fun d hd => by
          simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
          omega)
        fun st hPre => by
        dsimp only [PairOut, runPure, seqs]
        simpa (disch := omega) only [Frame.set_slots, ↓reduceIte, args.hrNe, Operand.eval_slot,
          Operand.eval_imm, operand_eval_set_not_mem args.rloNot.ahi,
          operand_eval_set_ge args.ahiBelow, hPre.lhsHi, hPre.rhsLo, Flat.BinOp.eval,
          bv32_sub_ge32_shift hbGe hbLt] using hShr.1 hTy
  · simp only [hTy, Scalar.signed, ↓reduceIte]
    refine
      pure_pair_spec rfl
        (fun d hd => by
          simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
          omega)
        fun st hPre => by
        dsimp only [PairOut, runPure, seqs]
        simpa (disch := omega) only [Frame.set_slots, ↓reduceIte, args.hrNe, Operand.eval_slot,
          Operand.eval_imm, operand_eval_set_not_mem args.rloNot.ahi,
          operand_eval_set_ge args.ahiBelow, hPre.lhsHi, hPre.rhsLo, Flat.BinOp.eval,
          bv32_sub_ge32_shift hbGe hbLt, show (31#32).toNat % 32 = 31 by decide] using hShr.2 hTy

/-- Simulation proof for 64-bit `shr` lowered by `binWideCode`. -/
private theorem binWide_shr_reaches {c : WideBinCtx} (req : WideBinReq c) (hop : c.op = .shr) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have args := req.args
  have hbLt64 := wideShift_rhsLt64 req (.inr hop)
  obtain ⟨hSlotsLe, hWorkEq⟩ := wideShift_alloc req (.inr hop)
  have hShr := shr_limbs req hop hbLt64
  have hL := req.lowered
  rw [hop] at hL
  obtain ⟨hcode, -⟩ := Prod.mk.inj (Except.ok.inj hL)
  have hrLoLt := args.hrlo_lt
  have hrHiLt := args.hrhi_lt
  refine
    wideShift_dispatch req
      ⟨hcode, hSlotsLe, hWorkEq, hbLt64, hShr.2.2, fun hbPos hb32 => ?_, fun hbGe32 => by
        simpa [Nat.add_assoc] using shr_ge32_spec req hop hbGe32 hbLt64⟩
  refine
    pure_pair_spec rfl
      (fun d hd => by
        simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
        omega)
      fun st hPre => ?_
  have hbMod : (BitVec.ofNat 32 c.rhsVal).toNat % 32 = c.rhsVal := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c.rhsVal < 2 ^ 32),
      Nat.mod_eq_of_lt hb32]
  refine ⟨?_, ?_⟩
  · dsimp only [runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, args.hrNe,
      Operand.eval_slot, Operand.eval_imm, operand_eval_set_ge args.aloBelow,
      operand_eval_set_ge args.ahiBelow, operand_eval_set_ge args.bloBelow, hPre.lhsLo, hPre.lhsHi,
      hPre.rhsLo, Flat.BinOp.eval, hbMod, bv32_sub_32_shift hbPos hb32]
    exact (hShr.1 hbPos hb32).1
  · dsimp only [runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ↓reduceIte, operand_eval_set_ge args.ahiBelow,
      operand_eval_set_ge args.bloBelow, operand_eval_set_not_mem args.rloNot.ahi,
      operand_eval_set_not_mem args.rloNot.blo, hPre.lhsHi, hPre.rhsLo]
    exact (hShr.1 hbPos hb32).2

/-! ## Wide 64-bit unsigned division and modulo -/

/-- Slot holding the low limb of the selected quotient or remainder after `udiv64Code`. -/
private def udivOutLo (op : Core.BinOp) (n : Nat) : Nat :=
  if op == Core.BinOp.div then n else n + 2

/-- Slot holding the high limb of the selected quotient or remainder after `udiv64Code`. -/
private def udivOutHi (op : Core.BinOp) (n : Nat) : Nat :=
  if op == Core.BinOp.div then n + 1 else n + 3

/-- Division or modulo operator, fixed scalar type, and nonzero divisor evidence. This is
proof-only evidence. -/
private structure DivModCase (c : WideBinCtx) (ty : Scalar) : Prop where
  /-- operator is `div` or `mod` -/
  op : c.op = .div ∨ c.op = .mod
  /-- scalar type equals `ty` -/
  tyEq : c.scalarTy = ty
  /-- divisor is nonzero -/
  rhsNe0 : c.rhsVal ≠ 0

/-- Unpacks the lowered monadic computation of unsigned 64-bit division or modulo. -/
private theorem udiv_lower_ok {c : WideBinCtx} (req : WideBinReq c) (hCase : DivModCase c .u64) :
    (do
        let (divCode, alloc1) ←
          udiv64Code c.lhsLo c.lhsHi c.rhsLo c.rhsHi c.alloc.nextSlot (c.alloc.nextSlot + 1)
              (c.alloc.nextSlot + 2) (c.alloc.nextSlot + 3)
              { c.alloc with nextSlot := c.alloc.nextSlot + 4 }
        .ok
            (seqs
                [divCode, .mov c.dstLo (.slot (udivOutLo c.op c.alloc.nextSlot)),
                  .mov c.dstHi (.slot (udivOutHi c.op c.alloc.nextSlot))],
              alloc1)) =
      .ok (c.code, c.after) := by
  have hL := req.lowered
  rw [hCase.tyEq] at hL
  rcases hCase.op with hOp | hOp <;>
    · rw [hOp] at hL ⊢
      simp only [binWideCode, Scalar.signed, ↓reduceIte, Bool.not_false] at hL
      dsimp only [Bind.bind, Pure.pure, freshSlot, StateT.bind, StateT.pure, Except.bind,
        Except.pure, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet] at hL
      rw [show c.alloc.nextSlot + 1 + 1 + 1 + 1 = c.alloc.nextSlot + 4 by omega] at hL
      simp only [udivOutLo, udivOutHi, beq_self_eq_true, ↓reduceIte,
        show (Core.BinOp.mod == Core.BinOp.div) = false by decide, Bool.false_eq_true]
      simp only [Nat.add_assoc] at hL ⊢
      exact hL

/-- Moves the selected quotient or remainder output limbs into `(c.dstLo, c.dstHi)`. -/
private theorem udiv_select_spec {c : WideBinCtx} {stDiv : Flat.State 32} (req : WideBinReq c)
    (hVals :
      stDiv.frame.slots (udivOutLo c.op c.alloc.nextSlot) =
          BitVec.ofNat 32 (valNumber c.resultVal % 2 ^ 32) ∧
        stDiv.frame.slots (udivOutHi c.op c.alloc.nextSlot) =
          BitVec.ofNat 32 (valNumber c.resultVal / 2 ^ 32)) :
    FlatSpec c.flatCtx (Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi) 0 (fun st => st = stDiv)
      (seqs
        [.mov c.dstLo (.slot (udivOutLo c.op c.alloc.nextSlot)),
          .mov c.dstHi (.slot (udivOutHi c.op c.alloc.nextSlot))])
      (PairOut c) := by
  have args := req.args
  have hrLoLt := args.hrlo_lt
  have hOutHiNe : udivOutHi c.op c.alloc.nextSlot ≠ c.dstLo := by
    unfold udivOutHi
    split <;> omega
  refine
    pure_pair_spec rfl
      (fun d hd => by
        simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
        omega)
      fun st hEq => by
      subst hEq
      dsimp only [runPure, seqs]
      exact
        ⟨by simpa only [Frame.set_slots, Operand.eval_slot, args.hrNe, ↓reduceIte] using hVals.1, by
          simp only [Frame.set_slots, Operand.eval_slot, ↓reduceIte]
          rw [ite_eq_right hOutHiNe]
          exact hVals.2⟩

/-- Selects the quotient or remainder limbs from `udiv64Code` matching `Core.BinOp.apply`. -/
private theorem udiv_selected_vals {c : WideBinCtx} {stDiv : Flat.State 32} (req : WideBinReq c)
    (hCase : DivModCase c .u64)
    (hQ :
      stDiv.frame.slots c.alloc.nextSlot = BitVec.ofNat 32 ((c.lhsVal / c.rhsVal) % 2 ^ 32) ∧
        stDiv.frame.slots (c.alloc.nextSlot + 1) = BitVec.ofNat 32 ((c.lhsVal / c.rhsVal) / 2 ^ 32))
    (hR :
      stDiv.frame.slots (c.alloc.nextSlot + 2) = BitVec.ofNat 32 ((c.lhsVal % c.rhsVal) % 2 ^ 32) ∧
        stDiv.frame.slots (c.alloc.nextSlot + 3) =
          BitVec.ofNat 32 ((c.lhsVal % c.rhsVal) / 2 ^ 32)) :
    stDiv.frame.slots (udivOutLo c.op c.alloc.nextSlot) =
        BitVec.ofNat 32 (valNumber c.resultVal % 2 ^ 32) ∧
      stDiv.frame.slots (udivOutHi c.op c.alloc.nextSlot) =
        BitVec.ofNat 32 (valNumber c.resultVal / 2 ^ 32) := by
  have hApp := req.applied
  rw [hCase.tyEq] at hApp
  rcases hCase.op with hOp | hOp
  · rw [hOp] at hApp
    simp [Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed, Core.BinOp.isSigned,
      Scalar.hasArith, hCase.rhsNe0, Scalar.result] at hApp
    rw [← hApp]
    exact
      ⟨by simpa [udivOutLo, hOp, valNumber] using hQ.1, by
        simpa [udivOutHi, hOp, valNumber] using hQ.2⟩
  · rw [hOp] at hApp
    simp [Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed, Core.BinOp.isSigned,
      Scalar.hasArith, hCase.rhsNe0, Scalar.result] at hApp
    rw [← hApp]
    exact
      ⟨by simpa [udivOutLo, hOp, valNumber] using hR.1, by
        simpa [udivOutHi, hOp, valNumber] using hR.2⟩

/-- Simulation proof for unsigned 64-bit `div` and `mod` lowered by `binWideCode`. -/
private theorem binWide_udiv_reaches {c : WideBinCtx} (req : WideBinReq c)
    (hCase : DivModCase c .u64) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have args := req.args
  let alloc0 : Alloc := { c.alloc with nextSlot := c.alloc.nextSlot + 4 }
  obtain ⟨res, hdiv, hlow⟩ := except_bind_ok.1 (udiv_lower_ok req hCase)
  rcases res with ⟨divCode, alloc1⟩
  obtain ⟨hcode, hafter⟩ := Prod.mk.inj (Except.ok.inj hlow)
  let uSpec : Udiv64Spec :=
    ⟨c.flatCtx, alloc0, alloc1, divCode, c.lhsLo, c.lhsHi, c.rhsLo, c.rhsHi, c.alloc.nextSlot,
      c.startState, c.lhsVal, c.rhsVal⟩
  obtain ⟨stDiv, hDiv⟩ :=
    udiv64Code_reaches (spec := uSpec)
      ⟨hdiv, Nat.le_refl _, fun k _ =>
        ⟨slot_not_mem_of_ge args.aloBelow (Nat.le_add_right _ k),
          slot_not_mem_of_ge args.ahiBelow (Nat.le_add_right _ k),
          slot_not_mem_of_ge args.bloBelow (Nat.le_add_right _ k),
          slot_not_mem_of_ge args.bhiBelow (Nat.le_add_right _ k)⟩,
        fun op hopM m hm => by
        simp only [uSpec, List.mem_cons, List.not_mem_nil, or_false] at hopM
        rcases hopM with rfl | rfl | rfl | rfl
        · exact Nat.lt_of_lt_of_le (args.aloBelow m hm) (Nat.le_add_right _ 4)
        · exact Nat.lt_of_lt_of_le (args.ahiBelow m hm) (Nat.le_add_right _ 4)
        · exact Nat.lt_of_lt_of_le (args.bloBelow m hm) (Nat.le_add_right _ 4)
        · exact Nat.lt_of_lt_of_le (args.bhiBelow m hm) (Nat.le_add_right _ 4), args.halo,
        args.hahi, args.hblo, args.hbhi, args.ha, args.hb, Nat.pos_of_ne_zero hCase.rhsNe0⟩
  have hDivSpec :
    FlatSpec c.flatCtx (Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi) 64
      (fun st => st = c.startState) divCode (fun st => st = stDiv) := by
    rintro st rfl
    exact
      ⟨stDiv, hDiv.reach,
        hDiv.frame.mono
          ⟨fun k hk => by
            simp only [Udiv64Spec.footprint, uSpec, alloc0, Footprint.pair] at hk ⊢
            omega, id⟩
          rfl,
        rfl⟩
  have hVals :=
    udiv_selected_vals req hCase ⟨hDiv.quotLoVal, hDiv.quotHiVal⟩ ⟨hDiv.remLoVal, hDiv.remHiVal⟩
  have hNext := hDiv.nextLe
  have hWork := hDiv.workEq
  dsimp only [uSpec, alloc0] at hNext hWork
  refine
    WidePairPost.of_flatSpec
      (by
        rw [← hafter]
        omega)
      (by
        rw [← hafter, hWork]
        omega)
      ?_
  rw [← hcode]
  exact
    (hDivSpec.seqs_cons (udiv_select_spec req hVals)).castCost
      (by
        rw [← hafter, hWork]
        omega)

/-! ## Wide 64-bit signed division and modulo -/

/-- Shifting the high 32-bit limb right by 31 extracts the 64-bit sign bit. -/
private theorem sdiv_sign_bit31 {x : Nat} (hx : x < 2 ^ 64) :
    Flat.BinOp.shr.eval (BitVec.ofNat 32 (x / 2 ^ 32)) 31#32 = sdivSign x := by
  rw [← hi32_ofNat hx]
  change hi32 (BitVec.ofNat 64 x) >>> 31 = sdivSign x
  rw [hi32_shr31, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  by_cases h : x < 2 ^ 63
  · simp [sdivSign, h, Nat.div_eq_of_lt h]
  · simp [sdivSign, h, show x / 2 ^ 63 = 1 by omega]

/-- Expresses conditional two's-complement magnitude of a 64-bit word via `BitVec.ofNat`. -/
private theorem abs_bv64_eq {x : Nat} (hx : x < 2 ^ 64) :
    (if x < 2 ^ 63 then BitVec.ofNat 64 x else -BitVec.ofNat 64 x) =
      BitVec.ofNat 64 (sdivAbs x) := by
  unfold sdivAbs
  split
  · rfl
  · exact neg_ofNat64 hx

/-- Unsigned quotient or remainder of operand magnitudes for signed 64-bit `div` or `mod`. -/
private def sdivMag (isDiv : Bool) (a b : Nat) : Nat :=
  if isDiv then sdivAbs a / sdivAbs b else sdivAbs a % sdivAbs b

/-- Whether signed 64-bit `div` or `mod` negates the unsigned magnitude result. -/
private def sdivDoNeg (isDiv : Bool) (a b : Nat) : Bool :=
  if isDiv then (a < 2 ^ 63) != (b < 2 ^ 63) else !(a < 2 ^ 63)

/-- Conditional 64-bit two's-complement negation. -/
private def condNeg64Val (doNeg : Bool) (x : Nat) : Nat :=
  if doNeg then neg64Val x else x

/-- Signed 64-bit division and modulo equal the sign-restored unsigned quotient or remainder of
the operand magnitudes. -/
private theorem sdiv_val_eq {isDiv : Bool} {a b : Nat} {v : Val} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (happly : Core.BinOp.apply .w32 (if isDiv then .div else .mod) .i64 a b = some v) :
    valNumber v = condNeg64Val (sdivDoNeg isDiv a b) (sdivMag isDiv a b) := by
  have hW :=
    binApply_w32_wide (bin := ⟨if isDiv then .div else .mod, .i64, a, b, v⟩) (.inr rfl) ⟨ha, hb⟩
      happly
  have haxLt : sdivAbs a < 2 ^ 64 := sdiv_abs_lt ha
  have hbxLt : sdivAbs b < 2 ^ 64 := sdiv_abs_lt hb
  have hbNe0 : BitVec.ofNat 64 b ≠ 0 := fun heq => by
    have hb0 : b = 0 := by
      have hN := congrArg BitVec.toNat heq
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] using hN
    subst hb0
    cases isDiv <;>
      simp [Core.BinOp.apply, Core.BinOp.applySigned, Scalar.signed, Core.BinOp.isSigned,
        Scalar.toInt, Scalar.size, Scalar.result] at happly
  have hMagLt : sdivMag isDiv a b < 2 ^ 64 := by
    unfold sdivMag
    cases isDiv
    · exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) haxLt
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) haxLt
  have hRes :
    BitVec.ofNat 64 (valNumber v) =
      if sdivDoNeg isDiv a b then -BitVec.ofNat 64 (sdivMag isDiv a b)
      else BitVec.ofNat 64 (sdivMag isDiv a b) := by
    have h1 := hW.1
    have hDivEq :
      BitVec.ofNat 64 (sdivAbs a) / BitVec.ofNat 64 (sdivAbs b) =
        BitVec.ofNat 64 (sdivAbs a / sdivAbs b) :=
      BitVec.eq_of_toNat_eq
        (by
          simp [BitVec.toNat_udiv, Nat.mod_eq_of_lt haxLt, Nat.mod_eq_of_lt hbxLt,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) haxLt)])
    have hModEq :
      BitVec.ofNat 64 (sdivAbs a) % BitVec.ofNat 64 (sdivAbs b) =
        BitVec.ofNat 64 (sdivAbs a % sdivAbs b) :=
      BitVec.eq_of_toNat_eq
        (by
          simp [BitVec.toNat_umod, Nat.mod_eq_of_lt haxLt, Nat.mod_eq_of_lt hbxLt,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) haxLt)])
    cases isDiv with
    | false =>
      simp only [binOpOf, Scalar.signed, Flat.BinOp.eval, hbNe0, Bool.false_eq_true,
        ↓reduceIte] at h1
      have hAbs := srem64_eq_abs (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, abs_bv64_eq ha,
        abs_bv64_eq hb] at hAbs
      simpa [sdivMag, sdivDoNeg, hModEq] using h1.trans hAbs
    | true =>
      simp only [binOpOf, Scalar.signed, Flat.BinOp.eval, hbNe0, ↓reduceIte] at h1
      have hAbs := sdiv64_eq_abs (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, abs_bv64_eq ha,
        abs_bv64_eq hb] at hAbs
      simpa [sdivMag, sdivDoNeg, hDivEq] using h1.trans hAbs
  have hToNat := congrArg BitVec.toNat hRes
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hW.2] at hToNat
  rw [hToNat]
  unfold condNeg64Val neg64Val
  split
  · rw [neg_ofNat64 hMagLt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMagLt]

/-- Unified Hoare spec for conditional 64-bit negation `.ite (.slot sign) negCode (mov dst src)`,
reused for extracting `|a|`, extracting `|b|`, and restoring the result sign in signed `div`/`mod`. -/
private theorem condNeg64_spec {s : Neg64Spec} {signSlot : Nat} {doNeg : Bool} (req : Neg64Req s) :
    AllocFlatSpec s.flatCtx (Footprint.pair s.alloc.nextSlot s.dstLo s.dstHi) 0 s.alloc s.after
      (fun st =>
        s.srcLo.eval st.frame = BitVec.ofNat 32 (s.inputVal % 2 ^ 32) ∧
          s.srcHi.eval st.frame = BitVec.ofNat 32 (s.inputVal / 2 ^ 32) ∧
          st.frame.slots signSlot = if doNeg then 1#32 else 0#32)
      (.ite (.slot signSlot) s.code (seqs [.mov s.dstLo s.srcLo, .mov s.dstHi s.srcHi]))
      (fun st =>
        st.frame.slots s.dstLo = BitVec.ofNat 32 (condNeg64Val doNeg s.inputVal % 2 ^ 32) ∧
          st.frame.slots s.dstHi = BitVec.ofNat 32 (condNeg64Val doNeg s.inputVal / 2 ^ 32)) := by
  have hNeg := neg64Code_spec req
  refine ⟨hNeg.nextLe, hNeg.workEq, ?_⟩
  refine
    (FlatSpec.ite_bool (br :=
          ⟨signSlot, doNeg, s.code, seqs [.mov s.dstLo s.srcLo, .mov s.dstHi s.srcHi]⟩)
          (fun hT => by
            dsimp only at hT
            simpa [condNeg64Val, hT] using hNeg.spec)
          fun hF =>
          FlatSpec.of_isPure rfl
            (fun d hd => by
              simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
              simp only [Footprint.pair]
              omega)
            fun st hPre => by
            dsimp only [runPure, seqs] at hF ⊢
            simpa [condNeg64Val, hF, Frame.set_slots, req.dstNe,
              operand_eval_set_not_mem req.srcHiNotDstLo] using hPre).conseq
      (fun _ h => And.intro (And.intro h.1 h.2.1) h.2.2) fun _ h => h

/-- Weakens `condNeg64_spec` from `s.alloc.nextSlot` down to an earlier base slot `n`. -/
private theorem condNeg64_spec_at {s : Neg64Spec} {n signSlot : Nat} {doNeg : Bool}
    (req : Neg64Req s) (hn : n ≤ s.alloc.nextSlot) :
    AllocFlatSpec s.flatCtx (Footprint.pair n s.dstLo s.dstHi) 0 s.alloc s.after
      (fun st =>
        s.srcLo.eval st.frame = BitVec.ofNat 32 (s.inputVal % 2 ^ 32) ∧
          s.srcHi.eval st.frame = BitVec.ofNat 32 (s.inputVal / 2 ^ 32) ∧
          st.frame.slots signSlot = if doNeg then 1#32 else 0#32)
      (.ite (.slot signSlot) s.code (seqs [.mov s.dstLo s.srcLo, .mov s.dstHi s.srcHi]))
      (fun st =>
        st.frame.slots s.dstLo = BitVec.ofNat 32 (condNeg64Val doNeg s.inputVal % 2 ^ 32) ∧
          st.frame.slots s.dstHi = BitVec.ofNat 32 (condNeg64Val doNeg s.inputVal / 2 ^ 32)) := by
  have h := condNeg64_spec (s := s) (signSlot := signSlot) (doNeg := doNeg) req
  exact
    ⟨h.nextLe, h.workEq,
      h.spec.weaken
        ⟨fun k hk => by
          simp only [Footprint.pair] at hk ⊢
          omega, id⟩⟩

/-- Expands `binWideCode` for signed 64-bit division and modulo. -/
private theorem binWideCode_divMod_i64 {op : Core.BinOp} (hop : op = .div ∨ op = .mod)
    (c : WideBinCtx) :
    binWideCode op .i64 c.dstLo c.dstHi c.lhsLo c.lhsHi c.rhsLo c.rhsHi c.alloc =
      (do
        let n := c.alloc.nextSlot
        let (negA, alloc1) ←
          neg64Code c.lhsLo c.lhsHi (n + 6) (n + 7) { c.alloc with nextSlot := n + 10 }
        let (negB, alloc2) ← neg64Code c.rhsLo c.rhsHi (n + 8) (n + 9) alloc1
        let (divCode, alloc3) ←
          udiv64Code (.slot (n + 6)) (.slot (n + 7)) (.slot (n + 8)) (.slot (n + 9)) n (n + 1)
              (n + 2) (n + 3) alloc2
        let pfx : List Flat.Stmt :=
          [.bin (n + 4) .shr c.lhsHi (.imm 31), .bin (n + 5) .shr c.rhsHi (.imm 31),
            .ite (.slot (n + 4)) negA (seqs [.mov (n + 6) c.lhsLo, .mov (n + 7) c.lhsHi]),
            .ite (.slot (n + 5)) negB (seqs [.mov (n + 8) c.rhsLo, .mov (n + 9) c.rhsHi]), divCode]
        if op == Core.BinOp.div then
          let (negQ, alloc5) ←
            neg64Code (.slot n) (.slot (n + 1)) c.dstLo c.dstHi
                { alloc3 with nextSlot := alloc3.nextSlot + 1 }
          .ok
              (seqs
                  (pfx ++
                    [.bin alloc3.nextSlot .bxor (.slot (n + 4)) (.slot (n + 5)),
                      .ite (.slot alloc3.nextSlot) negQ
                        (seqs [.mov c.dstLo (.slot n), .mov c.dstHi (.slot (n + 1))])]),
                alloc5)
        else
          let (negR, alloc4) ← neg64Code (.slot (n + 2)) (.slot (n + 3)) c.dstLo c.dstHi alloc3
          .ok
              (seqs
                  (pfx ++
                    [.ite (.slot (n + 4)) negR
                        (seqs [.mov c.dstLo (.slot (n + 2)), .mov c.dstHi (.slot (n + 3))])]),
                alloc4)) := by
  rcases hop with rfl | rfl <;> rfl

/-- Two 32-bit operands evaluating to the low and high limbs of `v`. -/
private abbrev LimbsAt (lo hi : Flat.Operand) (v : Nat) (st : Flat.State 32) : Prop :=
  lo.eval st.frame = BitVec.ofNat 32 (v % 2 ^ 32) ∧ hi.eval st.frame = BitVec.ofNat 32 (v / 2 ^ 32)

/-- Sign-bit slots `(n + 4, n + 5)` holding `sdivSign c.lhsVal` and `sdivSign c.rhsVal`. -/
private abbrev SdivSigns (c : WideBinCtx) (st : Flat.State 32) : Prop :=
  st.frame.slots (c.alloc.nextSlot + 4) = sdivSign c.lhsVal ∧
    st.frame.slots (c.alloc.nextSlot + 5) = sdivSign c.rhsVal

/-- Shared stage state for signed 64-bit `div`/`mod`: two 64-bit limb pairs plus both sign bits.
This is proof-only evidence. -/
private structure SdivPairs (c : WideBinCtx) (aLo aHi bLo bHi : Flat.Operand) (aVal bVal : Nat)
    (st : Flat.State 32) : Prop where
  /-- first 64-bit pair -/
  first : LimbsAt aLo aHi aVal st
  /-- second 64-bit pair -/
  second : LimbsAt bLo bHi bVal st
  /-- sign bits of `lhs` and `rhs` -/
  signs : SdivSigns c st

/-- Lowered sub-blocks and intermediate allocators for the signed division/modulo prefix. This is
data. -/
private structure SdivPrefix where
  /-- allocator after lowering `negA` -/
  alloc1 : Alloc
  /-- allocator after lowering `negB` -/
  alloc2 : Alloc
  /-- allocator after lowering `udiv64Code` -/
  alloc3 : Alloc
  /-- negation code for `lhs` -/
  negA : Flat.Stmt
  /-- negation code for `rhs` -/
  negB : Flat.Stmt
  /-- unsigned division code on magnitudes -/
  divCode : Flat.Stmt

/-- Lowering witnesses for the signed division/modulo prefix. -/
private abbrev SdivPrefixLower (c : WideBinCtx) (p : SdivPrefix) : Prop :=
  neg64Code c.lhsLo c.lhsHi (c.alloc.nextSlot + 6) (c.alloc.nextSlot + 7)
        { c.alloc with nextSlot := c.alloc.nextSlot + 10 } =
      .ok (p.negA, p.alloc1) ∧
    neg64Code c.rhsLo c.rhsHi (c.alloc.nextSlot + 8) (c.alloc.nextSlot + 9) p.alloc1 =
      .ok (p.negB, p.alloc2) ∧
    udiv64Code (.slot (c.alloc.nextSlot + 6)) (.slot (c.alloc.nextSlot + 7))
        (.slot (c.alloc.nextSlot + 8)) (.slot (c.alloc.nextSlot + 9)) c.alloc.nextSlot
        (c.alloc.nextSlot + 1) (c.alloc.nextSlot + 2) (c.alloc.nextSlot + 3) p.alloc2 =
      .ok (p.divCode, p.alloc3)

/-- Post-state of the 5-statement signed division/modulo prefix. -/
private abbrev SdivPrefixPost (c : WideBinCtx) (st : Flat.State 32) : Prop :=
  SdivPairs c (.slot c.alloc.nextSlot) (.slot (c.alloc.nextSlot + 1)) (.slot (c.alloc.nextSlot + 2))
    (.slot (c.alloc.nextSlot + 3)) (sdivAbs c.lhsVal / sdivAbs c.rhsVal)
    (sdivAbs c.lhsVal % sdivAbs c.rhsVal) st

/-- Hoare spec for extracting both sign bits `sa` and `sb` before magnitude negation. -/
private theorem sdiv_signs_spec {c : WideBinCtx} (req : WideBinReq c) :
    FlatSpec c.flatCtx (Footprint.fresh c.alloc.nextSlot) 0 (fun st => st = c.startState)
      (seqs
        [.bin (c.alloc.nextSlot + 4) .shr c.lhsHi (.imm 31),
          .bin (c.alloc.nextSlot + 5) .shr c.rhsHi (.imm 31)])
      (SdivPairs c c.lhsLo c.lhsHi c.rhsLo c.rhsHi c.lhsVal c.rhsVal) := by
  have args := req.args
  let n := c.alloc.nextSlot
  have hWrites :
    ∀
      d ∈
        pureWrites
          (seqs [.bin (n + 4) .shr c.lhsHi (.imm 31), .bin (n + 5) .shr c.rhsHi (.imm 31)]),
      (Footprint.fresh n).slots d :=
    fun d hd => by
    simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
    simp only [Footprint.fresh]
    omega
  refine FlatSpec.of_isPure rfl hWrites fun st hEq => ?_
  subst hEq
  have hFp := FramePreserved.of_isPure (fp := Footprint.fresh n) (st := c.startState) rfl hWrites
  have keepOp :
    ∀ {op},
      (∀ m ∈ operandSlots op, m < n) →
        op.eval (runPure c.startState.frame _) = op.eval c.startState.frame :=
    fun hB => hFp.eval_eq fun m hm => Nat.not_le.2 (hB m hm)
  refine
    ⟨⟨(keepOp args.aloBelow).trans args.halo, (keepOp args.ahiBelow).trans args.hahi⟩,
      ⟨(keepOp args.bloBelow).trans args.hblo, (keepOp args.bhiBelow).trans args.hbhi⟩, ?_, ?_⟩
  · dsimp only [runPure, seqs, n]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_imm,
      args.hahi, sdiv_sign_bit31 args.ha]
  · dsimp only [runPure, seqs, n]
    simp (disch := omega) only [Frame.set_slots, ↓reduceIte, Operand.eval_imm,
      operand_eval_set_ge args.bhiBelow (by omega : c.alloc.nextSlot ≤ c.alloc.nextSlot + 4),
      args.hbhi, sdiv_sign_bit31 args.hb]

/-- Conditional negation of `x` when `x ≥ 2 ^ 63` equals `sdivAbs x`. -/
private theorem sdivAbs_eq_ite (x : Nat) : condNeg64Val (!(x < 2 ^ 63)) x = sdivAbs x := by
  unfold condNeg64Val neg64Val sdivAbs
  by_cases h : x < 2 ^ 63 <;> simp [h]

/-- A pair footprint above `n` with both pair slots `≥ n` fits inside `Footprint.fresh n`. -/
private theorem footprint_pair_le_fresh {n m a b : Nat} (hm : n ≤ m) (ha : n ≤ a) (hb : n ≤ b) :
    (Footprint.pair m a b).Le (Footprint.fresh n) :=
  ⟨fun k hk => by
    simp only [Footprint.pair, Footprint.fresh] at hk ⊢
    omega, id⟩

/-- An operand whose slots lie below `k` evaluates identically when all slots below `k` agree. -/
private theorem operand_eval_of_lt {op : Flat.Operand} {f f' : Flat.Frame 32} {k : Nat}
    (hBelow : ∀ m ∈ operandSlots op, m < k) (hEq : ∀ m < k, f'.slots m = f.slots m) :
    op.eval f' = op.eval f := by
  cases op with
  | imm _ => rfl
  | slot j => exact hEq j (hBelow j (by simp [operandSlots]))

/-- A slot strictly below `m`, `a`, and `b` is outside `Footprint.pair m a b`. -/
private theorem not_pair_of_lt {m a b k : Nat} (hm : k < m) (ha : k < a) (hb : k < b) :
    ¬(Footprint.pair m a b).slots k := fun h => by
  simp only [Footprint.pair] at h
  omega

/-- Framed conditional negation of `x` into `(dstLo, dstHi)` with `sdivAbs` in the postcondition,
weakened to `Footprint.fresh s.dstLo`. -/
private theorem condNeg64_abs_spec {s : Neg64Spec} {signSlot : Nat} {R : Flat.State 32 → Prop}
    (req : Neg64Req s) (hDst : s.dstLo ≤ s.dstHi)
    (hFrame : ∀ st st', (∀ k < s.dstLo, st'.frame.slots k = st.frame.slots k) → R st → R st') :
    AllocFlatSpec s.flatCtx (Footprint.fresh s.dstLo) 0 s.alloc s.after
      (fun st =>
        (s.srcLo.eval st.frame = BitVec.ofNat 32 (s.inputVal % 2 ^ 32) ∧
            s.srcHi.eval st.frame = BitVec.ofNat 32 (s.inputVal / 2 ^ 32) ∧
            st.frame.slots signSlot = sdivSign s.inputVal) ∧
          R st)
      (.ite (.slot signSlot) s.code (seqs [.mov s.dstLo s.srcLo, .mov s.dstHi s.srcHi]))
      (fun st =>
        (st.frame.slots s.dstLo = BitVec.ofNat 32 (sdivAbs s.inputVal % 2 ^ 32) ∧
            st.frame.slots s.dstHi = BitVec.ofNat 32 (sdivAbs s.inputVal / 2 ^ 32)) ∧
          R st) := by
  have h := condNeg64_spec (s := s) (signSlot := signSlot) (doNeg := !(s.inputVal < 2 ^ 63)) req
  have hLoLt := req.dstLoLt
  exact
    ⟨h.nextLe, h.workEq,
      ((h.spec.conseq (fun _ p => p) fun _ q => by
                rw [sdivAbs_eq_ite] at q
                exact q).frame
            fun st st' hFp hR =>
            hFrame st st'
              (fun k hk => hFp.slots k (not_pair_of_lt (by omega) (by omega) (by omega))) hR).weaken
        (footprint_pair_le_fresh (by omega) (Nat.le_refl _) hDst)⟩

/-- Monotonicity of `Footprint.fresh`: enlarging the fresh region weakens the footprint. -/
private theorem footprint_fresh_le {n m : Nat} (h : n ≤ m) :
    (Footprint.fresh m).Le (Footprint.fresh n) :=
  ⟨fun k hk => by
    simp only [Footprint.fresh] at hk ⊢
    omega, id⟩

/-- Hoare spec for extracting signs and both absolute magnitudes before `udiv64Code`. -/
private theorem sdiv_abs_pair_spec {c : WideBinCtx} {p : SdivPrefix} (req : WideBinReq c)
    (hLow : SdivPrefixLower c p) :
    AllocFlatSpec c.flatCtx (Footprint.fresh c.alloc.nextSlot) 0
      { c.alloc with nextSlot := c.alloc.nextSlot + 10 } p.alloc2 (fun st => st = c.startState)
      (seqs
        [.bin (c.alloc.nextSlot + 4) .shr c.lhsHi (.imm 31),
          .bin (c.alloc.nextSlot + 5) .shr c.rhsHi (.imm 31),
          .ite (.slot (c.alloc.nextSlot + 4)) p.negA
            (seqs [.mov (c.alloc.nextSlot + 6) c.lhsLo, .mov (c.alloc.nextSlot + 7) c.lhsHi]),
          .ite (.slot (c.alloc.nextSlot + 5)) p.negB
            (seqs [.mov (c.alloc.nextSlot + 8) c.rhsLo, .mov (c.alloc.nextSlot + 9) c.rhsHi])])
      (SdivPairs c (.slot (c.alloc.nextSlot + 6)) (.slot (c.alloc.nextSlot + 7))
        (.slot (c.alloc.nextSlot + 8)) (.slot (c.alloc.nextSlot + 9)) (sdivAbs c.lhsVal)
        (sdivAbs c.rhsVal)) := by
  have args := req.args
  let n := c.alloc.nextSlot
  have hStepA :=
    condNeg64_abs_spec (s :=
      ⟨c.flatCtx, { c.alloc with nextSlot := n + 10 }, p.alloc1, p.negA, c.lhsLo, c.lhsHi, n + 6,
        n + 7, c.lhsVal⟩)
      (signSlot := n + 4) (R := fun st => LimbsAt c.rhsLo c.rhsHi c.rhsVal st ∧ SdivSigns c st)
      ⟨hLow.1, show n + 6 ≠ n + 7 by omega, show n + 6 < n + 10 by omega,
        show n + 7 < n + 10 by omega, fun m hm =>
        Nat.lt_trans (args.aloBelow m hm) (show n < n + 10 by omega), fun m hm =>
        Nat.lt_trans (args.ahiBelow m hm) (show n < n + 10 by omega),
        slot_not_mem_of_ge args.ahiBelow (Nat.le_add_right n 6), args.ha⟩
      (show n + 6 ≤ n + 7 by omega)
      (fun _ _ hEq hMid => by
        dsimp only at hEq
        exact
          ⟨⟨(operand_eval_of_lt (fun m hm => Nat.lt_trans (args.bloBelow m hm) (by omega))
                    hEq).trans
                hMid.1.1,
              (operand_eval_of_lt (fun m hm => Nat.lt_trans (args.bhiBelow m hm) (by omega))
                    hEq).trans
                hMid.1.2⟩,
            (hEq _ (by omega)).trans hMid.2.1, (hEq _ (by omega)).trans hMid.2.2⟩)
  have h1n := hStepA.nextLe
  have h1w := hStepA.workEq
  dsimp only at h1n h1w
  have hStepB :=
    condNeg64_abs_spec (s :=
      ⟨c.flatCtx, p.alloc1, p.alloc2, p.negB, c.rhsLo, c.rhsHi, n + 8, n + 9, c.rhsVal⟩)
      (signSlot := n + 5) (R := fun st =>
      LimbsAt (.slot (n + 6)) (.slot (n + 7)) (sdivAbs c.lhsVal) st ∧ SdivSigns c st)
      ⟨hLow.2.1, show n + 8 ≠ n + 9 by omega, show n + 8 < p.alloc1.nextSlot by omega,
        show n + 9 < p.alloc1.nextSlot by omega, fun m hm =>
        Nat.lt_of_lt_of_le (args.bloBelow m hm) (show n ≤ p.alloc1.nextSlot by omega), fun m hm =>
        Nat.lt_of_lt_of_le (args.bhiBelow m hm) (show n ≤ p.alloc1.nextSlot by omega),
        slot_not_mem_of_ge args.bhiBelow (Nat.le_add_right n 8), args.hb⟩
      (show n + 8 ≤ n + 9 by omega)
      (fun _ _ hEq hLeft => by
        dsimp only at hEq
        exact
          ⟨⟨(hEq _ (by omega)).trans hLeft.1.1, (hEq _ (by omega)).trans hLeft.1.2⟩,
            (hEq _ (by omega)).trans hLeft.2.1, (hEq _ (by omega)).trans hLeft.2.2⟩)
  have h2n := hStepB.nextLe
  have h2w := hStepB.workEq
  dsimp only at h2n h2w
  refine
    ⟨Nat.le_trans h1n h2n, by
      dsimp only
      omega, ?_⟩
  have hPref :=
    (sdiv_signs_spec req).seqs_append (ys := [_])
      ((hStepA.spec.weaken (footprint_fresh_le (show n ≤ n + 6 by omega))).conseq
        (fun _ h => ⟨⟨h.first.1, h.first.2, h.signs.1⟩, ⟨h.second, h.signs⟩⟩) fun _ h => h)
  exact
    (hPref.seqs_append (ys := [_])
          ((hStepB.spec.weaken (footprint_fresh_le (show n ≤ n + 8 by omega))).conseq
            (fun _ ⟨hAx, hRhs, hSigns⟩ => ⟨⟨hRhs.1, hRhs.2, hSigns.2⟩, ⟨hAx, hSigns⟩⟩)
            fun _ ⟨hBx, hAx, hSigns⟩ => ⟨hAx, hBx, hSigns⟩)).castCost
      rfl

/-- Hoare spec for the full 5-statement prefix of signed 64-bit `div` and `mod`. -/
private theorem sdiv_prefix_spec {c : WideBinCtx} {p : SdivPrefix} (req : WideBinReq c)
    (hbNe0 : c.rhsVal ≠ 0) (hLow : SdivPrefixLower c p) :
    AllocFlatSpec c.flatCtx (Footprint.fresh c.alloc.nextSlot) 64
      { c.alloc with nextSlot := c.alloc.nextSlot + 10 } p.alloc3 (fun st => st = c.startState)
      (seqs
        [.bin (c.alloc.nextSlot + 4) .shr c.lhsHi (.imm 31),
          .bin (c.alloc.nextSlot + 5) .shr c.rhsHi (.imm 31),
          .ite (.slot (c.alloc.nextSlot + 4)) p.negA
            (seqs [.mov (c.alloc.nextSlot + 6) c.lhsLo, .mov (c.alloc.nextSlot + 7) c.lhsHi]),
          .ite (.slot (c.alloc.nextSlot + 5)) p.negB
            (seqs [.mov (c.alloc.nextSlot + 8) c.rhsLo, .mov (c.alloc.nextSlot + 9) c.rhsHi]),
          p.divCode])
      (SdivPrefixPost c) := by
  have hAbs := sdiv_abs_pair_spec req hLow
  have h2n := hAbs.nextLe
  have h2w := hAbs.workEq
  dsimp only at h2n h2w
  let n := c.alloc.nextSlot
  have hDivAlloc : p.alloc2.nextSlot ≤ p.alloc3.nextSlot ∧ p.alloc3.work = p.alloc2.work + 64 := by
    obtain ⟨_, hA⟩ := Prod.mk.inj (Except.ok.inj hLow.2.2)
    rw [← hA]
    dsimp [udiv64Code, Bind.bind, Pure.pure, freshSlot, addWork]
    exact ⟨by omega, rfl⟩
  have hDivSpec :
    FlatSpec c.flatCtx (Footprint.fresh n) 64
      (SdivPairs c (.slot (n + 6)) (.slot (n + 7)) (.slot (n + 8)) (.slot (n + 9))
        (sdivAbs c.lhsVal) (sdivAbs c.rhsVal))
      (seqs [p.divCode]) (SdivPrefixPost c) :=
    fun st hPre => by
    let uSpec : Udiv64Spec :=
      ⟨c.flatCtx, p.alloc2, p.alloc3, p.divCode, .slot (n + 6), .slot (n + 7), .slot (n + 8),
        .slot (n + 9), n, st, sdivAbs c.lhsVal, sdivAbs c.rhsVal⟩
    obtain ⟨st', hDiv⟩ :=
      udiv64Code_reaches (spec := uSpec)
        ⟨hLow.2.2, by
          dsimp [uSpec]
          omega, fun k hk => by
          dsimp only [uSpec] at hk ⊢
          exact
            ⟨slot_not_mem_ne (by omega), slot_not_mem_ne (by omega), slot_not_mem_ne (by omega),
              slot_not_mem_ne (by omega)⟩,
          fun op hopM m hm => by
          simp only [uSpec, List.mem_cons, List.not_mem_nil, or_false] at hopM ⊢
          rcases hopM with rfl | rfl | rfl | rfl <;>
            · simp only [operandSlots, List.mem_singleton] at hm
              omega,
          hPre.first.1, hPre.first.2, hPre.second.1, hPre.second.2, sdiv_abs_lt req.args.ha,
          sdiv_abs_lt req.args.hb, sdiv_abs_pos req.args.hb hbNe0⟩
    have hKeepSa : ¬uSpec.footprint.slots (n + 4) := by
      simp only [Udiv64Spec.footprint, uSpec]
      omega
    have hKeepSb : ¬uSpec.footprint.slots (n + 5) := by
      simp only [Udiv64Spec.footprint, uSpec]
      omega
    exact
      ⟨st', hDiv.reach,
        hDiv.frame.mono
          ⟨fun k hk => by
            simp only [Udiv64Spec.footprint, uSpec, Footprint.fresh] at hk ⊢
            omega, id⟩
          rfl,
        ⟨hDiv.quotLoVal, hDiv.quotHiVal⟩, ⟨hDiv.remLoVal, hDiv.remHiVal⟩,
        (hDiv.frame.slots _ hKeepSa).trans hPre.signs.1,
        (hDiv.frame.slots _ hKeepSb).trans hPre.signs.2⟩
  exact
    ⟨by
      dsimp only
      omega, by
      dsimp only
      omega, (hAbs.spec.seqs_append hDivSpec).castCost (by omega)⟩

/-- Hoare spec for computing the signed-quotient negation sign `sa ^^^ sb`. -/
private theorem sdiv_xor_spec {c : WideBinCtx} {negSign : Nat}
    (hGe : c.alloc.nextSlot + 10 ≤ negSign) :
    FlatSpec c.flatCtx (Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi) 0 (SdivPrefixPost c)
      (.bin negSign .bxor (.slot (c.alloc.nextSlot + 4)) (.slot (c.alloc.nextSlot + 5)))
      (fun st =>
        st.frame.slots c.alloc.nextSlot =
            BitVec.ofNat 32 ((sdivAbs c.lhsVal / sdivAbs c.rhsVal) % 2 ^ 32) ∧
          st.frame.slots (c.alloc.nextSlot + 1) =
            BitVec.ofNat 32 ((sdivAbs c.lhsVal / sdivAbs c.rhsVal) / 2 ^ 32) ∧
          st.frame.slots negSign = if sdivDoNeg true c.lhsVal c.rhsVal then 1#32 else 0#32) := by
  let n := c.alloc.nextSlot
  refine
    pure_pair_spec rfl
      (fun d hd => by
        simp only [pureWrites, List.mem_singleton] at hd
        omega)
      fun st hP => ⟨?_, ?_, ?_⟩
  · dsimp only [runPure]
    rw [set_slots_ne (by omega)]
    exact hP.first.1
  · dsimp only [runPure]
    rw [set_slots_ne (by omega)]
    exact hP.first.2
  · dsimp only [runPure]
    simp only [set_slots_self, Operand.eval_slot, hP.signs.1, hP.signs.2, sdivSign, sdivDoNeg,
      Flat.BinOp.eval]
    by_cases ha63 : c.lhsVal < 2 ^ 63 <;> by_cases hb63 : c.rhsVal < 2 ^ 63 <;>
      simp [ha63, hb63] <;>
      rfl

/-- Turns a full signed `div`/`mod` Hoare triple into `WidePairPost` via `sdiv_val_eq`. -/
private theorem sdiv_to_post {c : WideBinCtx} {isDiv : Bool} (req : WideBinReq c)
    (hApp :
      Core.BinOp.apply .w32 (if isDiv then .div else .mod) .i64 c.lhsVal c.rhsVal =
        some c.resultVal)
    (hAlloc : c.alloc.nextSlot ≤ c.after.nextSlot ∧ c.after.work = c.alloc.work + 64)
    (hSpec :
      FlatSpec c.flatCtx (Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi) 64
        (fun st => st = c.startState) c.code
        (fun st =>
          st.frame.slots c.dstLo =
              BitVec.ofNat 32
                (condNeg64Val (sdivDoNeg isDiv c.lhsVal c.rhsVal)
                    (sdivMag isDiv c.lhsVal c.rhsVal) %
                  2 ^ 32) ∧
            st.frame.slots c.dstHi =
              BitVec.ofNat 32
                (condNeg64Val (sdivDoNeg isDiv c.lhsVal c.rhsVal)
                    (sdivMag isDiv c.lhsVal c.rhsVal) /
                  2 ^ 32))) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have hWork := hAlloc.2
  refine WidePairPost.of_flatSpec hAlloc.1 (by omega) ?_
  exact
    (hSpec.conseq (fun _ h => h) fun _ h => by
          rw [sdiv_val_eq (isDiv := isDiv) req.args.ha req.args.hb hApp]
          exact h).castCost
      (by omega)

/-- A single-slot operand whose slot is below `bound` has all operand slots below `bound`. -/
private theorem slot_below_of_lt {s bound : Nat} (h : s < bound) :
    ∀ m ∈ operandSlots (.slot s), m < bound := fun m hm => by
  simp only [operandSlots, List.mem_singleton] at hm
  omega

/-- `Footprint.fresh n` sits inside `Footprint.pair n a b`. -/
private theorem footprint_fresh_le_pair (n a b : Nat) :
    (Footprint.fresh n).Le (Footprint.pair n a b) :=
  ⟨fun k hk => by
    simp only [Footprint.fresh, Footprint.pair] at hk ⊢
    omega, id⟩

/-- Five-statement signed division/modulo prefix list. -/
private def sdivPrefixStmts (c : WideBinCtx) (p : SdivPrefix) : List Flat.Stmt :=
  [.bin (c.alloc.nextSlot + 4) .shr c.lhsHi (.imm 31),
    .bin (c.alloc.nextSlot + 5) .shr c.rhsHi (.imm 31),
    .ite (.slot (c.alloc.nextSlot + 4)) p.negA
      (seqs [.mov (c.alloc.nextSlot + 6) c.lhsLo, .mov (c.alloc.nextSlot + 7) c.lhsHi]),
    .ite (.slot (c.alloc.nextSlot + 5)) p.negB
      (seqs [.mov (c.alloc.nextSlot + 8) c.rhsLo, .mov (c.alloc.nextSlot + 9) c.rhsHi]),
    p.divCode]

/-- Remainder sign-restoration tail of signed 64-bit `mod`. -/
private theorem sdiv_mod_tail {c : WideBinCtx} {p : SdivPrefix} (req : WideBinReq c)
    (hOp : c.op = .mod ∧ c.scalarTy = .i64)
    (hPre :
      AllocFlatSpec c.flatCtx (Footprint.fresh c.alloc.nextSlot) 64
        { c.alloc with nextSlot := c.alloc.nextSlot + 10 } p.alloc3 (fun st => st = c.startState)
        (seqs (sdivPrefixStmts c p)) (SdivPrefixPost c))
    (hLow :
      (do
          let (negR, alloc4) ←
            neg64Code (.slot (c.alloc.nextSlot + 2)) (.slot (c.alloc.nextSlot + 3)) c.dstLo c.dstHi
                p.alloc3
          .ok
              (seqs
                  (sdivPrefixStmts c p ++
                    [Flat.Stmt.ite (.slot (c.alloc.nextSlot + 4)) negR
                        (seqs
                          [.mov c.dstLo (.slot (c.alloc.nextSlot + 2)),
                            .mov c.dstHi (.slot (c.alloc.nextSlot + 3))])]),
                alloc4)) =
        .ok (c.code, c.after)) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have h3n : c.alloc.nextSlot + 10 ≤ p.alloc3.nextSlot := hPre.nextLe
  have h3w : p.alloc3.work = c.alloc.work + 64 := hPre.workEq
  have args := req.args
  have hrLoLt := args.hrlo_lt
  have hrHiLt := args.hrhi_lt
  let n := c.alloc.nextSlot
  obtain ⟨resR, hnegR, hlow⟩ := except_bind_ok.1 hLow
  rcases resR with ⟨negR, allocR⟩
  obtain ⟨hCode, hAfter⟩ := Prod.mk.inj (Except.ok.inj hlow)
  rw [hAfter] at hnegR
  have hRest :=
    condNeg64_spec_at (n := n) (signSlot := n + 4) (doNeg := sdivDoNeg false c.lhsVal c.rhsVal)
      (s :=
      ⟨c.flatCtx, p.alloc3, c.after, negR, .slot (n + 2), .slot (n + 3), c.dstLo, c.dstHi,
        sdivMag false c.lhsVal c.rhsVal⟩)
      ⟨hnegR, args.hrNe, show c.dstLo < p.alloc3.nextSlot by omega,
        show c.dstHi < p.alloc3.nextSlot by omega,
        slot_below_of_lt (show n + 2 < p.alloc3.nextSlot by omega),
        slot_below_of_lt (show n + 3 < p.alloc3.nextSlot by omega),
        slot_not_mem_ne (show c.dstLo ≠ n + 3 by omega),
        Nat.lt_of_le_of_lt (Nat.mod_le _ _) (sdiv_abs_lt args.ha)⟩
      (show n ≤ p.alloc3.nextSlot by omega)
  have hNext : p.alloc3.nextSlot ≤ c.after.nextSlot := hRest.nextLe
  have hWork : c.after.work = p.alloc3.work + 0 := hRest.workEq
  have hApp : Core.BinOp.apply .w32 .mod .i64 c.lhsVal c.rhsVal = some c.resultVal := by
    simpa [hOp.1, hOp.2] using req.applied
  refine sdiv_to_post (isDiv := false) req hApp ⟨by omega, by omega⟩ ?_
  rw [← hCode]
  exact
    (hPre.spec.weaken (footprint_fresh_le_pair ..)).seqs_append (ys := [_])
      (hRest.spec.conseq (fun _ (h : SdivPrefixPost c _) => ⟨h.second.1, h.second.2, h.signs.1⟩)
        fun _ h => h)

/-- Simulation proof for signed 64-bit `div` and `mod` lowered by `binWideCode`. -/
private theorem binWide_sdiv_reaches {c : WideBinCtx} (req : WideBinReq c)
    (hCase : DivModCase c .i64) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have hlow := req.lowered
  rw [hCase.tyEq, binWideCode_divMod_i64 hCase.op c] at hlow
  obtain ⟨resA, hnegA, hlow⟩ := except_bind_ok.1 hlow
  obtain ⟨resB, hnegB, hlow⟩ := except_bind_ok.1 hlow
  obtain ⟨resD, hdiv, hlow⟩ := except_bind_ok.1 hlow
  let p : SdivPrefix := ⟨resA.2, resB.2, resD.2, resA.1, resB.1, resD.1⟩
  have hPre := sdiv_prefix_spec (p := p) req hCase.rhsNe0 ⟨hnegA, hnegB, hdiv⟩
  rcases hCase.op with hOp | hOp
  · rw [hOp] at hlow
    simp only [beq_self_eq_true, ↓reduceIte] at hlow
    have h3n := hPre.nextLe
    have h3w := hPre.workEq
    dsimp only [p] at h3n h3w
    have args := req.args
    have hrLoLt := args.hrlo_lt
    have hrHiLt := args.hrhi_lt
    let n := c.alloc.nextSlot
    obtain ⟨resQ, hnegQ, hlow⟩ := except_bind_ok.1 hlow
    rcases resQ with ⟨negQ, allocQ⟩
    obtain ⟨hCode, hAfter⟩ := Prod.mk.inj (Except.ok.inj hlow)
    dsimp only at hCode hAfter
    rw [hAfter] at hnegQ
    have hRest :=
      condNeg64_spec_at (n := n) (signSlot := resD.2.nextSlot) (doNeg :=
        sdivDoNeg true c.lhsVal c.rhsVal) (s :=
        ⟨c.flatCtx, { resD.2 with nextSlot := resD.2.nextSlot + 1 }, c.after, negQ, .slot n,
          .slot (n + 1), c.dstLo, c.dstHi, sdivMag true c.lhsVal c.rhsVal⟩)
        ⟨hnegQ, args.hrNe, show c.dstLo < resD.2.nextSlot + 1 by omega,
          show c.dstHi < resD.2.nextSlot + 1 by omega,
          slot_below_of_lt (show n < resD.2.nextSlot + 1 by omega),
          slot_below_of_lt (show n + 1 < resD.2.nextSlot + 1 by omega),
          slot_not_mem_ne (show c.dstLo ≠ n + 1 by omega),
          Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (sdiv_abs_lt args.ha)⟩
        (show n ≤ resD.2.nextSlot + 1 by omega)
    have hNext : resD.2.nextSlot + 1 ≤ c.after.nextSlot := hRest.nextLe
    have hWork : c.after.work = resD.2.work + 0 := hRest.workEq
    have hApp : Core.BinOp.apply .w32 .div .i64 c.lhsVal c.rhsVal = some c.resultVal := by
      simpa [hOp, hCase.tyEq] using req.applied
    refine sdiv_to_post (isDiv := true) req hApp ⟨by omega, by omega⟩ ?_
    rw [← hCode]
    exact
      (hPre.spec.weaken (footprint_fresh_le_pair ..)).seqs_append
        ((sdiv_xor_spec h3n).seqs_cons (ss := [_]) hRest.spec)
  · rw [hOp] at hlow
    simp only [show (Core.BinOp.mod == Core.BinOp.div) = false by decide, Bool.false_eq_true,
      ↓reduceIte] at hlow
    exact sdiv_mod_tail req ⟨hOp, hCase.tyEq⟩ hPre hlow

/-- Simulation proof for 64-bit `div` and `mod`, dispatching by signedness. -/
private theorem binWide_div_reaches {c : WideBinCtx} (req : WideBinReq c)
    (hop : c.op = .div ∨ c.op = .mod) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have hbNe0 : c.rhsVal ≠ 0 := by
    intro hb0
    have hApp := req.applied
    rw [hb0] at hApp
    rcases req.tyWide with hTy | hTy <;> rcases hop with hOp | hOp <;>
      simp [hTy, hOp, Core.BinOp.apply, Core.BinOp.applyNat, Core.BinOp.applySigned, Scalar.signed,
        Core.BinOp.isSigned, Scalar.toInt, Scalar.size, Scalar.hasArith, Scalar.result] at hApp
  rcases req.tyWide with hTy | hTy
  · exact binWide_udiv_reaches req ⟨hop, hTy, hbNe0⟩
  · exact binWide_sdiv_reaches req ⟨hop, hTy, hbNe0⟩

/-- Running `binWideCode` computes the 64-bit wide binary operation into `(c.dstLo, c.dstHi)`.
The proof dispatches by operator to the arithmetic, shift, and division lemmas. -/
public theorem binWideCode_reaches {c : WideBinCtx} (req : WideBinReq c)
    (hne : ¬(c.op = .eq ∨ c.op = .ne ∨ c.op = .lt ∨ c.op = .le)) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  cases hop : c.op with
  | eq
  | ne
  | lt
  | le => simp [hop] at hne
  | add => exact binWide_add_reaches req (.inl hop)
  | addW => exact binWide_add_reaches req (.inr hop)
  | sub => exact binWide_sub_reaches req (.inl hop)
  | subW => exact binWide_sub_reaches req (.inr hop)
  | mul => exact binWide_mul_reaches req (.inl hop)
  | mulW => exact binWide_mul_reaches req (.inr hop)
  | mulHi => exact binWide_mulHi_reaches req hop
  | band => exact binWide_bits_reaches req (.inl hop)
  | bor => exact binWide_bits_reaches req (.inr (.inl hop))
  | bxor => exact binWide_bits_reaches req (.inr (.inr hop))
  | shl => exact binWide_shl_reaches req hop
  | shr => exact binWide_shr_reaches req hop
  | div => exact binWide_div_reaches req (.inl hop)
  | mod => exact binWide_div_reaches req (.inr hop)

end Millipede.Lower.Sim
