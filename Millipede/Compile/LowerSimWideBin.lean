module

public import Millipede.Compile.LowerSimWide
public import Millipede.Compile.LowerSimWideBinArith
import Millipede.Core.Sem

/-!
# Simulation of wide 64-bit binary operations on 32-bit targets

Simulation proofs for shifts, division, modulo, and top-level dispatch of `binWideCode`, driven by
`LowerSimHoare` Hoare triples (`FlatSpec.seqs_cons`, `FlatSpec.ite`, `FlatSpec.frame`,
`FlatSpec.of_isPure`, `WidePairPost.of_flatSpec`) and the limb homomorphism in `LowerSimLimb64`.
`binWide_shl_reaches` handles 64-bit left shifts, `binWide_shr_reaches` handles logical and
arithmetic right shifts, `binWide_udiv_reaches` and `binWide_sdiv_reaches` handle unsigned and
signed 64-bit division and modulo, and `binWideCode_reaches` dispatches all non-comparison 64-bit
binary operators.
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

/-- The unsigned magnitude of a signed 64-bit value fits in 64 bits. -/
private theorem sdiv_abs_lt {x : Nat} (hx : x < 2 ^ 64) :
    (if x < 2 ^ 63 then x else (2 ^ 64 - x) % 2 ^ 64) < 2 ^ 64 := by
  split
  · omega
  · exact Nat.mod_lt _ (by decide)

/-- The unsigned magnitude of a nonzero signed 64-bit value is positive. -/
private theorem sdiv_abs_pos {x : Nat} (hx : x < 2 ^ 64) (hne : x ≠ 0) :
    0 < (if x < 2 ^ 63 then x else (2 ^ 64 - x) % 2 ^ 64) := by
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
  /-- slot counter does not decrease and work bound is unchanged -/
  allocOk : c.alloc.nextSlot ≤ c.after.nextSlot ∧ c.after.work = c.alloc.work
  /-- shift amount fits below 64 -/
  rhsLt64 : c.rhsVal < 64
  /-- zero shift preserves `lhsVal` -/
  onZero : c.rhsVal = 0 → valNumber c.resultVal = c.lhsVal
  /-- `0 < b < 32` branch satisfies its Hoare spec on the shift-guard post-state -/
  onLt32 :
    0 < c.rhsVal →
      c.rhsVal < 32 →
      FlatSpec c.flatCtx (Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi) 0
        (fun st =>
          c.lhsLo.eval st.frame = lo32 (BitVec.ofNat 64 c.lhsVal) ∧
            c.lhsHi.eval st.frame = hi32 (BitVec.ofNat 64 c.lhsVal) ∧
            c.rhsLo.eval st.frame = BitVec.ofNat 32 c.rhsVal)
        ltBranch
        (fun st =>
          st.frame.slots c.dstLo = BitVec.ofNat 32 (valNumber c.resultVal % 2 ^ 32) ∧
            st.frame.slots c.dstHi = BitVec.ofNat 32 (valNumber c.resultVal / 2 ^ 32))
  /-- `32 ≤ b < 64` branch satisfies its Hoare spec on the shift-guard post-state -/
  onGe32 :
    32 ≤ c.rhsVal →
      FlatSpec c.flatCtx (Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi) 0
        (fun st =>
          c.lhsLo.eval st.frame = lo32 (BitVec.ofNat 64 c.lhsVal) ∧
            c.lhsHi.eval st.frame = hi32 (BitVec.ofNat 64 c.lhsVal) ∧
            c.rhsLo.eval st.frame = BitVec.ofNat 32 c.rhsVal)
        geBranch
        (fun st =>
          st.frame.slots c.dstLo = BitVec.ofNat 32 (valNumber c.resultVal % 2 ^ 32) ∧
            st.frame.slots c.dstHi = BitVec.ofNat 32 (valNumber c.resultVal / 2 ^ 32))

/-- Hoare spec for the `rhsVal ≠ 0` inner `ite` of a 64-bit shift (`0 < b < 32` vs `32 ≤ b < 64`). -/
private theorem wideShift_nonzero_spec {c : WideBinCtx} {ltBranch geBranch : Flat.Stmt}
    (req : WideBinReq c) (br : WideShiftBranches c ltBranch geBranch) (hPos : 0 < c.rhsVal) :
    let fp := Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi
    FlatSpec c.flatCtx fp 0
      (fun st =>
        c.lhsLo.eval st.frame = lo32 (BitVec.ofNat 64 c.lhsVal) ∧
          c.lhsHi.eval st.frame = hi32 (BitVec.ofNat 64 c.lhsVal) ∧
          c.rhsLo.eval st.frame = BitVec.ofNat 32 c.rhsVal)
      (seqs
        [.bin (c.alloc.nextSlot + 1) .ult c.rhsLo (.imm 32),
          .ite (.slot (c.alloc.nextSlot + 1)) ltBranch geBranch])
      (fun st =>
        st.frame.slots c.dstLo = BitVec.ofNat 32 (valNumber c.resultVal % 2 ^ 32) ∧
          st.frame.slots c.dstHi = BitVec.ofNat 32 (valNumber c.resultVal / 2 ^ 32)) := by
  have args := req.args
  have hMod32 : c.rhsVal < 2 ^ 32 := Nat.lt_trans br.rhsLt64 (by decide)
  have hGuard :
    FlatSpec c.flatCtx (Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi) 0
      (fun st =>
        c.lhsLo.eval st.frame = lo32 (BitVec.ofNat 64 c.lhsVal) ∧
          c.lhsHi.eval st.frame = hi32 (BitVec.ofNat 64 c.lhsVal) ∧
          c.rhsLo.eval st.frame = BitVec.ofNat 32 c.rhsVal)
      (.bin (c.alloc.nextSlot + 1) .ult c.rhsLo (.imm 32))
      (fun st =>
        (c.lhsLo.eval st.frame = lo32 (BitVec.ofNat 64 c.lhsVal) ∧
            c.lhsHi.eval st.frame = hi32 (BitVec.ofNat 64 c.lhsVal) ∧
            c.rhsLo.eval st.frame = BitVec.ofNat 32 c.rhsVal) ∧
          st.frame.slots (c.alloc.nextSlot + 1) = if c.rhsVal < 32 then 1#32 else 0#32) := by
    refine
      FlatSpec.of_isPure rfl
        (fun d hd => by
          simp only [pureWrites, List.mem_singleton] at hd
          simp only [Footprint.pair]
          omega)
        fun st hPre => ?_
    refine
      ⟨⟨(operand_eval_set_ge args.aloBelow (by omega)).trans hPre.1,
          (operand_eval_set_ge args.ahiBelow (by omega)).trans hPre.2.1,
          (operand_eval_set_ge args.bloBelow (by omega)).trans hPre.2.2⟩,
        ?_⟩
    simp only [runPure, set_slots_self, Operand.eval_imm, hPre.2.2, Flat.BinOp.eval,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMod32, show (32#32).toNat = 32 by decide]
    split <;> rfl
  refine
    (hGuard.seqs_cons (ss := [_])
          (FlatSpec.ite
            (by
              intro st hPre
              by_cases hlt : c.rhsVal < 32
              · exact br.onLt32 hPos hlt st hPre.1.1
              · have h0 : st.frame.slots (c.alloc.nextSlot + 1) = 0#32 :=
                  hPre.1.2.trans (ite_eq_right hlt)
                exact absurd (by simpa [Flat.Operand.eval] using h0) hPre.2)
            (by
              intro st hPre
              by_cases hlt : c.rhsVal < 32
              · have h1 : st.frame.slots (c.alloc.nextSlot + 1) = 1#32 :=
                  hPre.1.2.trans (ite_eq_left hlt)
                have h0 : st.frame.slots (c.alloc.nextSlot + 1) = 0#32 := by
                  simpa [Flat.Operand.eval] using hPre.2
                rw [h1] at h0
                cases h0
              · exact br.onGe32 (by omega) st hPre.1.1))).castCost
      rfl

/-- Hoare spec for the zero-shift check `.bin nextSlot .eq rhsLo (.imm 0)`. -/
private theorem wideShift_isZero_spec {c : WideBinCtx} (req : WideBinReq c)
    (hbLt64 : c.rhsVal < 64) :
    FlatSpec c.flatCtx (Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi) 0
      (fun st => st = c.startState) (.bin c.alloc.nextSlot .eq c.rhsLo (.imm 0))
      (fun st =>
        (c.lhsLo.eval st.frame = lo32 (BitVec.ofNat 64 c.lhsVal) ∧
            c.lhsHi.eval st.frame = hi32 (BitVec.ofNat 64 c.lhsVal) ∧
            c.rhsLo.eval st.frame = BitVec.ofNat 32 c.rhsVal) ∧
          st.frame.slots c.alloc.nextSlot = if c.rhsVal = 0 then 1#32 else 0#32) := by
  have args := req.args
  have hMod32 : c.rhsVal < 2 ^ 32 := Nat.lt_trans hbLt64 (by decide)
  have hbloB : c.rhsLo.eval c.startState.frame = BitVec.ofNat 32 c.rhsVal := by
    rw [args.hblo, Nat.mod_eq_of_lt hMod32]
  refine
    FlatSpec.of_isPure rfl
      (fun d hd => by
        simp only [pureWrites, List.mem_singleton] at hd
        simp only [Footprint.pair]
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
      (fun st =>
        (c.lhsLo.eval st.frame = lo32 (BitVec.ofNat 64 c.lhsVal) ∧
            c.lhsHi.eval st.frame = hi32 (BitVec.ofNat 64 c.lhsVal) ∧
            c.rhsLo.eval st.frame = BitVec.ofNat 32 c.rhsVal) ∧
          c.rhsVal = 0)
      (seqs [.mov c.dstLo c.lhsLo, .mov c.dstHi c.lhsHi])
      (fun st =>
        st.frame.slots c.dstLo = BitVec.ofNat 32 (valNumber c.resultVal % 2 ^ 32) ∧
          st.frame.slots c.dstHi = BitVec.ofNat 32 (valNumber c.resultVal / 2 ^ 32)) := by
    refine
      FlatSpec.of_isPure rfl
        (fun d hd => by
          simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
          simp only [Footprint.pair]
          omega)
        fun st hPre => ?_
    have hVal0 := br.onZero hPre.2
    dsimp only [runPure, seqs]
    refine ⟨?_, ?_⟩
    · simp only [Frame.set_slots, args.hrNe, ↓reduceIte, hPre.1.1, lo32_ofNat, hVal0]
    · simp only [Frame.set_slots, ↓reduceIte, operand_eval_set_not_mem args.rloNot.ahi, hPre.1.2.1,
        hi32_ofNat args.ha, hVal0]
  have hIte :
    FlatSpec c.flatCtx (Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi) 0
      (fun st =>
        (c.lhsLo.eval st.frame = lo32 (BitVec.ofNat 64 c.lhsVal) ∧
            c.lhsHi.eval st.frame = hi32 (BitVec.ofNat 64 c.lhsVal) ∧
            c.rhsLo.eval st.frame = BitVec.ofNat 32 c.rhsVal) ∧
          st.frame.slots c.alloc.nextSlot = if c.rhsVal = 0 then 1#32 else 0#32)
      (.ite (.slot c.alloc.nextSlot) (seqs [.mov c.dstLo c.lhsLo, .mov c.dstHi c.lhsHi])
        (seqs
          [.bin (c.alloc.nextSlot + 1) .ult c.rhsLo (.imm 32),
            .ite (.slot (c.alloc.nextSlot + 1)) ltBranch geBranch]))
      (fun st =>
        st.frame.slots c.dstLo = BitVec.ofNat 32 (valNumber c.resultVal % 2 ^ 32) ∧
          st.frame.slots c.dstHi = BitVec.ofNat 32 (valNumber c.resultVal / 2 ^ 32)) := by
    refine FlatSpec.ite ?_ ?_
    · refine hCopy.conseq (fun st hPre => ⟨hPre.1.1, ?_⟩) (fun _ h => h)
      by_cases h0 : c.rhsVal = 0
      · exact h0
      · exact absurd (by simpa [Flat.Operand.eval] using hPre.1.2.trans (ite_eq_right h0)) hPre.2
    · intro st hPre
      by_cases h0 : c.rhsVal = 0
      · have h1 : st.frame.slots c.alloc.nextSlot = 1#32 := hPre.1.2.trans (ite_eq_left h0)
        have hz : st.frame.slots c.alloc.nextSlot = 0#32 := by
          simpa [Flat.Operand.eval] using hPre.2
        rw [h1] at hz
        cases hz
      · exact wideShift_nonzero_spec req br (by omega) st hPre.1.1
  have hWorkEq := br.allocOk.2
  refine WidePairPost.of_flatSpec br.allocOk.1 (by omega) ?_
  rw [← br.codeEq]
  exact ((wideShift_isZero_spec req br.rhsLt64).seqs_cons (ss := [_]) hIte).castCost (by omega)

/-- Hoare spec for the `0 < rhsVal < 32` branch of 64-bit `shl`. -/
private theorem shl_lt32_spec {c : WideBinCtx} (req : WideBinReq c)
    (hRes :
      BitVec.ofNat 64 (valNumber c.resultVal) = BitVec.ofNat 64 c.lhsVal <<< c.rhsVal ∧
        valNumber c.resultVal < 2 ^ 64)
    (hb : 0 < c.rhsVal ∧ c.rhsVal < 32) :
    FlatSpec c.flatCtx (Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi) 0
      (fun st =>
        c.lhsLo.eval st.frame = lo32 (BitVec.ofNat 64 c.lhsVal) ∧
          c.lhsHi.eval st.frame = hi32 (BitVec.ofNat 64 c.lhsVal) ∧
          c.rhsLo.eval st.frame = BitVec.ofNat 32 c.rhsVal)
      (seqs
        [.bin (c.alloc.nextSlot + 2) .sub (.imm 32) c.rhsLo,
          .bin (c.alloc.nextSlot + 4) .shr c.lhsLo (.slot (c.alloc.nextSlot + 2)),
          .bin c.dstHi .shl c.lhsHi c.rhsLo,
          .bin c.dstHi .bor (.slot c.dstHi) (.slot (c.alloc.nextSlot + 4)),
          .bin c.dstLo .shl c.lhsLo c.rhsLo])
      (fun st =>
        st.frame.slots c.dstLo = BitVec.ofNat 32 (valNumber c.resultVal % 2 ^ 32) ∧
          st.frame.slots c.dstHi = BitVec.ofNat 32 (valNumber c.resultVal / 2 ^ 32)) := by
  have args := req.args
  have hrLoLt := args.hrlo_lt
  have hrHiLt := args.hrhi_lt
  refine
    FlatSpec.of_isPure rfl
      (fun d hd => by
        simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
        simp only [Footprint.pair]
        omega)
      fun st hPre => ?_
  have hLimbs :=
    limbs_of_pair64 (pair64_shl_lt32 (BitVec.ofNat 64 c.lhsVal) hb.1 hb.2) hRes.1 hRes.2
  have hbMod : (BitVec.ofNat 32 c.rhsVal).toNat % 32 = c.rhsVal := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c.rhsVal < 2 ^ 32),
      Nat.mod_eq_of_lt hb.2]
  refine ⟨?_, ?_⟩
  · dsimp only [runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ↓reduceIte, operand_eval_set_ge args.aloBelow,
      operand_eval_set_ge args.bloBelow, operand_eval_set_not_mem args.rhiNot.alo,
      operand_eval_set_not_mem args.rhiNot.blo, hPre.1, hPre.2.2, Flat.BinOp.eval, hbMod]
    exact hLimbs.1
  · dsimp only [runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, args.hrNe.symm,
      Operand.eval_slot, Operand.eval_imm, operand_eval_set_ge args.aloBelow,
      operand_eval_set_ge args.ahiBelow, operand_eval_set_ge args.bloBelow, hPre.1, hPre.2.1,
      hPre.2.2, Flat.BinOp.eval, hbMod, bv32_sub_32_shift hb.1 hb.2]
    exact hLimbs.2

/-- Simulation proof for 64-bit `shl` lowered by `binWideCode`. -/
private theorem binWide_shl_reaches {c : WideBinCtx} (req : WideBinReq c) (hop : c.op = .shl) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have args := req.args
  have hApp := req.applied
  have hbLt64 : c.rhsVal < 64 := by
    by_cases hb64 : c.rhsVal < 64
    · exact hb64
    · rcases req.tyWide with hTy | hTy <;>
        simp [hop, hTy, Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed, Core.BinOp.isSigned,
          Scalar.shiftBits, Scalar.hasWrap, hb64, Scalar.result] at hApp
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
  obtain ⟨hcode, hafter⟩ := Prod.mk.inj (Except.ok.inj hL)
  have hAllocOk : c.alloc.nextSlot ≤ c.after.nextSlot ∧ c.after.work = c.alloc.work := by
    rw [← hafter]
    dsimp [binWideCode, freshSlot]
    exact ⟨by omega, rfl⟩
  have hrLoLt := args.hrlo_lt
  have hrHiLt := args.hrhi_lt
  refine
    wideShift_dispatch req
      ⟨hcode, hAllocOk, hbLt64, fun hb0 => by
        have hNat := congrArg BitVec.toNat hRes64
        simpa [hb0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hB.2, Nat.mod_eq_of_lt args.ha] using hNat,
        fun hbPos hb32 => by
        simpa [Nat.add_assoc] using shl_lt32_spec req ⟨hRes64, hB.2⟩ ⟨hbPos, hb32⟩, fun hbGe32 =>
        ?_⟩
  refine
    FlatSpec.of_isPure rfl
      (fun d hd => by
        simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
        simp only [Footprint.pair]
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
      Operand.eval_imm, operand_eval_set_ge args.aloBelow, hPre.1, hPre.2.2, Flat.BinOp.eval,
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
    · have hNat := congrArg BitVec.toNat (hU hTy)
      simpa [hb0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hB.2, Nat.mod_eq_of_lt req.args.ha] using
        hNat
    · have hNat := congrArg BitVec.toNat (hI hTy)
      simpa [hb0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hB.2, Nat.mod_eq_of_lt req.args.ha] using
        hNat

/-- Hoare spec for the `32 ≤ rhsVal < 64` branch of 64-bit `shr`. -/
private theorem shr_ge32_spec {c : WideBinCtx} (req : WideBinReq c) (hop : c.op = .shr)
    (hb : 32 ≤ c.rhsVal ∧ c.rhsVal < 64) :
    FlatSpec c.flatCtx (Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi) 0
      (fun st =>
        c.lhsLo.eval st.frame = lo32 (BitVec.ofNat 64 c.lhsVal) ∧
          c.lhsHi.eval st.frame = hi32 (BitVec.ofNat 64 c.lhsVal) ∧
          c.rhsLo.eval st.frame = BitVec.ofNat 32 c.rhsVal)
      (seqs
        [.bin (c.alloc.nextSlot + 3) .sub c.rhsLo (.imm 32),
          .bin c.dstLo (if c.scalarTy.signed then .sar else .shr) c.lhsHi
            (.slot (c.alloc.nextSlot + 3)),
          if c.scalarTy.signed then .bin c.dstHi .sar c.lhsHi (.imm 31) else .mov c.dstHi (.imm 0)])
      (fun st =>
        st.frame.slots c.dstLo = BitVec.ofNat 32 (valNumber c.resultVal % 2 ^ 32) ∧
          st.frame.slots c.dstHi = BitVec.ofNat 32 (valNumber c.resultVal / 2 ^ 32)) := by
  have args := req.args
  have hrLoLt := args.hrlo_lt
  have hrHiLt := args.hrhi_lt
  have hShr := (shr_limbs req hop hb.2).2.1 hb.1
  rcases req.tyWide with hTy | hTy <;>
    simp only [hTy, Scalar.signed, Bool.false_eq_true, ↓reduceIte]
  · refine
      FlatSpec.of_isPure rfl
        (fun d hd => by
          simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
          simp only [Footprint.pair]
          omega)
        fun st hPre => ⟨?_, ?_⟩
    · dsimp only [runPure, seqs]
      simp (disch := omega) only [Frame.set_slots, ↓reduceIte, args.hrNe, Operand.eval_slot,
        Operand.eval_imm, operand_eval_set_ge args.ahiBelow, hPre.2.1, hPre.2.2, Flat.BinOp.eval,
        bv32_sub_ge32_shift hb.1 hb.2]
      exact (hShr.1 hTy).1
    · dsimp only [runPure, seqs]
      simp only [Frame.set_slots, ↓reduceIte]
      exact (hShr.1 hTy).2
  · refine
      FlatSpec.of_isPure rfl
        (fun d hd => by
          simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
          simp only [Footprint.pair]
          omega)
        fun st hPre => ⟨?_, ?_⟩
    · dsimp only [runPure, seqs]
      simp (disch := omega) only [Frame.set_slots, ↓reduceIte, args.hrNe, Operand.eval_slot,
        Operand.eval_imm, operand_eval_set_ge args.ahiBelow, hPre.2.1, hPre.2.2, Flat.BinOp.eval,
        bv32_sub_ge32_shift hb.1 hb.2]
      exact (hShr.2 hTy).1
    · dsimp only [runPure, seqs]
      simp (disch := omega) only [Frame.set_slots, ↓reduceIte, Operand.eval_imm,
        operand_eval_set_not_mem args.rloNot.ahi, operand_eval_set_ge args.ahiBelow, hPre.2.1,
        Flat.BinOp.eval]
      exact (hShr.2 hTy).2

/-- Simulation proof for 64-bit `shr` lowered by `binWideCode`. -/
private theorem binWide_shr_reaches {c : WideBinCtx} (req : WideBinReq c) (hop : c.op = .shr) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have args := req.args
  have hApp := req.applied
  have hbLt64 : c.rhsVal < 64 := by
    by_cases hb64 : c.rhsVal < 64
    · exact hb64
    · rcases req.tyWide with hTy | hTy <;>
        simp [hop, hTy, Core.BinOp.apply, Core.BinOp.applyNat, Core.BinOp.applySigned,
          Scalar.signed, Core.BinOp.isSigned, Scalar.shiftBits, Scalar.hasWrap, hb64,
          Scalar.result] at hApp
  have hShr := shr_limbs req hop hbLt64
  have hL := req.lowered
  rw [hop] at hL
  obtain ⟨hcode, hafter⟩ := Prod.mk.inj (Except.ok.inj hL)
  have hAllocOk : c.alloc.nextSlot ≤ c.after.nextSlot ∧ c.after.work = c.alloc.work := by
    rw [← hafter]
    dsimp [binWideCode, freshSlot]
    exact ⟨by omega, rfl⟩
  have hrLoLt := args.hrlo_lt
  have hrHiLt := args.hrhi_lt
  refine
    wideShift_dispatch req
      ⟨hcode, hAllocOk, hbLt64, hShr.2.2, fun hbPos hb32 => ?_, fun hbGe32 => by
        simpa [Nat.add_assoc] using shr_ge32_spec req hop ⟨hbGe32, hbLt64⟩⟩
  refine
    FlatSpec.of_isPure rfl
      (fun d hd => by
        simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
        simp only [Footprint.pair]
        omega)
      fun st hPre => ?_
  have hbMod : (BitVec.ofNat 32 c.rhsVal).toNat % 32 = c.rhsVal := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c.rhsVal < 2 ^ 32),
      Nat.mod_eq_of_lt hb32]
  refine ⟨?_, ?_⟩
  · dsimp only [runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, args.hrNe,
      Operand.eval_slot, Operand.eval_imm, operand_eval_set_ge args.aloBelow,
      operand_eval_set_ge args.ahiBelow, operand_eval_set_ge args.bloBelow, hPre.1, hPre.2.1,
      hPre.2.2, Flat.BinOp.eval, hbMod, bv32_sub_32_shift hbPos hb32]
    exact (hShr.1 hbPos hb32).1
  · dsimp only [runPure, seqs]
    simp (disch := omega) only [Frame.set_slots, ↓reduceIte, operand_eval_set_ge args.ahiBelow,
      operand_eval_set_ge args.bloBelow, operand_eval_set_not_mem args.rloNot.ahi,
      operand_eval_set_not_mem args.rloNot.blo, hPre.2.1, hPre.2.2]
    exact (hShr.1 hbPos hb32).2

/-! ## Wide 64-bit unsigned division and modulo -/

/-- Unpacks the lowered monadic computation of unsigned 64-bit division or modulo. -/
private theorem udiv_lower_ok {c : WideBinCtx} (req : WideBinReq c)
    (hop : c.op = .div ∨ c.op = .mod) (hty : c.scalarTy = .u64) :
    (do
        let (divCode, alloc1) ←
          udiv64Code c.lhsLo c.lhsHi c.rhsLo c.rhsHi c.alloc.nextSlot (c.alloc.nextSlot + 1)
              (c.alloc.nextSlot + 2) (c.alloc.nextSlot + 3)
              { c.alloc with nextSlot := c.alloc.nextSlot + 4 }
        let outLo := if c.op == Core.BinOp.div then c.alloc.nextSlot else c.alloc.nextSlot + 2
        let outHi := if c.op == Core.BinOp.div then c.alloc.nextSlot + 1 else c.alloc.nextSlot + 3
        .ok (seqs [divCode, .mov c.dstLo (.slot outLo), .mov c.dstHi (.slot outHi)], alloc1)) =
      .ok (c.code, c.after) := by
  have hL := req.lowered
  rw [hty] at hL
  rcases hop with hOp | hOp <;>
    · rw [hOp] at hL ⊢
      simp only [binWideCode, Scalar.signed, ↓reduceIte, Bool.not_false] at hL
      dsimp only [Bind.bind, Pure.pure, freshSlot, StateT.bind, StateT.pure, Except.bind,
        Except.pure, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet] at hL
      rw [show c.alloc.nextSlot + 1 + 1 + 1 + 1 = c.alloc.nextSlot + 4 by omega] at hL
      exact hL

/-- Builds `Udiv64Req` for unsigned 64-bit division or modulo. -/
private theorem udiv_mk_req {c : WideBinCtx} {alloc1 : Alloc} {divCode : Flat.Stmt}
    (args :
      WideBinArgs c.alloc c.dstLo c.dstHi c.lhsLo c.lhsHi c.rhsLo c.rhsHi c.startState.frame
        c.lhsVal c.rhsVal)
    (hbNe0 : c.rhsVal ≠ 0)
    (hdiv :
      udiv64Code c.lhsLo c.lhsHi c.rhsLo c.rhsHi c.alloc.nextSlot (c.alloc.nextSlot + 1)
          (c.alloc.nextSlot + 2) (c.alloc.nextSlot + 3)
          { c.alloc with nextSlot := c.alloc.nextSlot + 4 } =
        .ok (divCode, alloc1)) :
    Udiv64Req
      ⟨c.flatCtx, { c.alloc with nextSlot := c.alloc.nextSlot + 4 }, alloc1, divCode, c.lhsLo,
        c.lhsHi, c.rhsLo, c.rhsHi, c.alloc.nextSlot, c.alloc.nextSlot + 1, c.alloc.nextSlot + 2,
        c.alloc.nextSlot + 3, c.startState, c.lhsVal, c.rhsVal⟩ := by
  refine
    ⟨hdiv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨slot_not_mem_of_ge args.aloBelow (Nat.le_refl _),
        slot_not_mem_of_ge args.ahiBelow (Nat.le_refl _),
        slot_not_mem_of_ge args.bloBelow (Nat.le_refl _),
        slot_not_mem_of_ge args.bhiBelow (Nat.le_refl _)⟩,
      ⟨slot_not_mem_of_ge args.aloBelow (Nat.le_add_right _ 1),
        slot_not_mem_of_ge args.ahiBelow (Nat.le_add_right _ 1),
        slot_not_mem_of_ge args.bloBelow (Nat.le_add_right _ 1),
        slot_not_mem_of_ge args.bhiBelow (Nat.le_add_right _ 1)⟩,
      ⟨slot_not_mem_of_ge args.aloBelow (Nat.le_add_right _ 2),
        slot_not_mem_of_ge args.ahiBelow (Nat.le_add_right _ 2),
        slot_not_mem_of_ge args.bloBelow (Nat.le_add_right _ 2),
        slot_not_mem_of_ge args.bhiBelow (Nat.le_add_right _ 2)⟩,
      ⟨slot_not_mem_of_ge args.aloBelow (Nat.le_add_right _ 3),
        slot_not_mem_of_ge args.ahiBelow (Nat.le_add_right _ 3),
        slot_not_mem_of_ge args.bloBelow (Nat.le_add_right _ 3),
        slot_not_mem_of_ge args.bhiBelow (Nat.le_add_right _ 3)⟩,
      fun m hm => Nat.lt_of_lt_of_le (args.aloBelow m hm) (Nat.le_add_right _ 4), fun m hm =>
      Nat.lt_of_lt_of_le (args.ahiBelow m hm) (Nat.le_add_right _ 4), fun m hm =>
      Nat.lt_of_lt_of_le (args.bloBelow m hm) (Nat.le_add_right _ 4), fun m hm =>
      Nat.lt_of_lt_of_le (args.bhiBelow m hm) (Nat.le_add_right _ 4), args.halo, args.hahi,
      args.hblo, args.hbhi, args.ha, args.hb, Nat.pos_of_ne_zero hbNe0⟩
  all_goals
    dsimp only
    omega

/-- Selects the quotient or remainder output limbs after `udiv64Code` for unsigned `div`/`mod`. -/
private theorem udiv_select_out {c : WideBinCtx} {stDiv : Flat.State 32} (req : WideBinReq c)
    (hCase : (c.op = .div ∨ c.op = .mod) ∧ c.scalarTy = .u64 ∧ c.rhsVal ≠ 0)
    (hDiv :
      (stDiv.frame.slots c.alloc.nextSlot = BitVec.ofNat 32 ((c.lhsVal / c.rhsVal) % 2 ^ 32) ∧
          stDiv.frame.slots (c.alloc.nextSlot + 1) =
            BitVec.ofNat 32 ((c.lhsVal / c.rhsVal) / 2 ^ 32)) ∧
        stDiv.frame.slots (c.alloc.nextSlot + 2) =
          BitVec.ofNat 32 ((c.lhsVal % c.rhsVal) % 2 ^ 32) ∧
        stDiv.frame.slots (c.alloc.nextSlot + 3) =
          BitVec.ofNat 32 ((c.lhsVal % c.rhsVal) / 2 ^ 32)) :
    let outLo := if c.op == Core.BinOp.div then c.alloc.nextSlot else c.alloc.nextSlot + 2
    let outHi := if c.op == Core.BinOp.div then c.alloc.nextSlot + 1 else c.alloc.nextSlot + 3
    FlatSpec c.flatCtx (Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi) 0 (fun st => st = stDiv)
      (seqs [.mov c.dstLo (.slot outLo), .mov c.dstHi (.slot outHi)])
      (fun st =>
        st.frame.slots c.dstLo = BitVec.ofNat 32 (valNumber c.resultVal % 2 ^ 32) ∧
          st.frame.slots c.dstHi = BitVec.ofNat 32 (valNumber c.resultVal / 2 ^ 32)) := by
  have args := req.args
  have hrLoLt := args.hrlo_lt
  have hApp := req.applied
  rw [hCase.2.1] at hApp
  let outLo := if c.op == Core.BinOp.div then c.alloc.nextSlot else c.alloc.nextSlot + 2
  let outHi := if c.op == Core.BinOp.div then c.alloc.nextSlot + 1 else c.alloc.nextSlot + 3
  have hVals :
    stDiv.frame.slots outLo = BitVec.ofNat 32 (valNumber c.resultVal % 2 ^ 32) ∧
      stDiv.frame.slots outHi = BitVec.ofNat 32 (valNumber c.resultVal / 2 ^ 32) ∧
      outHi ≠ c.dstLo := by
    rcases hCase.1 with hOp | hOp <;>
      · rw [hOp] at hApp
        simp [Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed, Core.BinOp.isSigned,
          Scalar.hasArith, hCase.2.2, Scalar.result] at hApp
        rw [← hApp]
        refine ⟨?_, ?_, ?_⟩
        · first
          | simpa [outLo, hOp, valNumber] using hDiv.1.1
          | simpa [outLo, hOp, valNumber] using hDiv.2.1
        · first
          | simpa [outHi, hOp, valNumber] using hDiv.1.2
          | simpa [outHi, hOp, valNumber] using hDiv.2.2
        · simp only [outHi, hOp]
          split <;> omega
  refine
    FlatSpec.of_isPure rfl
      (fun d hd => by
        simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
        simp only [Footprint.pair]
        omega)
      fun st hEq => ?_
  subst hEq
  dsimp only [runPure, seqs]
  dsimp only [outLo, outHi] at hVals
  exact
    ⟨by simp only [Frame.set_slots, Operand.eval_slot, args.hrNe, ↓reduceIte, hVals.1], by
      simp only [Frame.set_slots, Operand.eval_slot, ↓reduceIte, ite_eq_right hVals.2.2, hVals.2.1]⟩

/-- Simulation proof for unsigned 64-bit `div` and `mod` lowered by `binWideCode`. -/
private theorem binWide_udiv_reaches {c : WideBinCtx} (req : WideBinReq c)
    (hop : c.op = .div ∨ c.op = .mod) (hty : c.scalarTy = .u64) (hbNe0 : c.rhsVal ≠ 0) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have args := req.args
  let alloc0 : Alloc := { c.alloc with nextSlot := c.alloc.nextSlot + 4 }
  have hlow := udiv_lower_ok req hop hty
  dsimp only [Bind.bind, Except.bind] at hlow
  cases hdiv :
    udiv64Code c.lhsLo c.lhsHi c.rhsLo c.rhsHi c.alloc.nextSlot (c.alloc.nextSlot + 1)
      (c.alloc.nextSlot + 2) (c.alloc.nextSlot + 3) alloc0 with
  | error _ =>
    rw [hdiv] at hlow
    cases hlow
  | ok res =>
    rcases res with ⟨divCode, alloc1⟩
    rw [hdiv] at hlow
    dsimp only at hlow
    obtain ⟨hcode, hafter⟩ := Prod.mk.inj (Except.ok.inj hlow)
    obtain ⟨stDiv, hDiv⟩ := udiv64Code_reaches (udiv_mk_req args hbNe0 hdiv)
    let fp := Footprint.pair c.alloc.nextSlot c.dstLo c.dstHi
    have hDivSpec :
      FlatSpec c.flatCtx fp 64 (fun st => st = c.startState) divCode (fun st => st = stDiv) := by
      intro st hEq
      subst hEq
      exact
        ⟨stDiv, hDiv.reach,
          hDiv.frame.mono
            ⟨fun k hk => by
              simp only [Udiv64Spec.footprint, fp, Footprint.pair] at hk ⊢
              omega, id⟩
            rfl,
          rfl⟩
    have hNext := hDiv.nextLe
    have hWork := hDiv.workEq
    dsimp only [alloc0] at hNext hWork
    have hNextTot : c.alloc.nextSlot ≤ c.after.nextSlot := by
      rw [← hafter]
      omega
    have hWorkTot : c.after.work = c.alloc.work + 64 := by rw [← hafter, hWork]
    refine WidePairPost.of_flatSpec hNextTot (by omega) ?_
    rw [← hcode]
    exact
      (hDivSpec.seqs_cons
            (udiv_select_out req ⟨hop, hty, hbNe0⟩
              ⟨⟨hDiv.quotLoVal, hDiv.quotHiVal⟩, hDiv.remLoVal, hDiv.remHiVal⟩)).castCost
        (by omega)

/-! ## Wide 64-bit signed division and modulo -/

/-- Shifting the high 32-bit limb right by 31 extracts the 64-bit sign bit. -/
private theorem sdiv_sign_bit31 {x : Nat} (hx : x < 2 ^ 64) :
    Flat.BinOp.shr.eval (BitVec.ofNat 32 (x / 2 ^ 32)) 31#32 =
      if x < 2 ^ 63 then 0#32 else 1#32 := by
  rw [← hi32_ofNat hx]
  change hi32 (BitVec.ofNat 64 x) >>> 31 = _
  rw [hi32_shr31, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  by_cases h : x < 2 ^ 63
  · simp [h, Nat.div_eq_of_lt h]
  · simp [h, show x / 2 ^ 63 = 1 by omega]

/-- Expresses conditional two's-complement magnitude of a 64-bit word via `BitVec.ofNat`. -/
private theorem abs_bv64_eq {x : Nat} (hx : x < 2 ^ 64) :
    (if x < 2 ^ 63 then BitVec.ofNat 64 x else -BitVec.ofNat 64 x) =
      BitVec.ofNat 64 (if x < 2 ^ 63 then x else (2 ^ 64 - x) % 2 ^ 64) := by
  split
  · rfl
  · exact neg_ofNat64 hx

/-- Signed 64-bit division result equals the sign-restored quotient of the operand magnitudes. -/
private theorem sdiv_div_val_eq {a b : Nat} {v : Val} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (happly : Core.BinOp.apply .w32 .div .i64 a b = some v) :
    let ax := if a < 2 ^ 63 then a else (2 ^ 64 - a) % 2 ^ 64
    let bx := if b < 2 ^ 63 then b else (2 ^ 64 - b) % 2 ^ 64
    valNumber v =
      if (a < 2 ^ 63) != (b < 2 ^ 63) then (2 ^ 64 - ax / bx) % 2 ^ 64 else ax / bx := by
  intro ax bx
  have hW := binApply_w32_wide (bin := ⟨.div, .i64, a, b, v⟩) (.inr rfl) ⟨ha, hb⟩ happly
  have haxLt : ax < 2 ^ 64 := sdiv_abs_lt ha
  have hbxLt : bx < 2 ^ 64 := sdiv_abs_lt hb
  have hqLt : ax / bx < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) haxLt
  have hbNe0 : BitVec.ofNat 64 b ≠ 0 := fun heq => by
    have hb0 : b = 0 := by
      have hN := congrArg BitVec.toNat heq
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] using hN
    subst hb0
    simp [Core.BinOp.apply, Core.BinOp.applySigned, Scalar.signed, Core.BinOp.isSigned,
      Scalar.toInt, Scalar.size, Scalar.result] at happly
  have hDiv : BitVec.ofNat 64 ax / BitVec.ofNat 64 bx = BitVec.ofNat 64 (ax / bx) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_udiv, Nat.mod_eq_of_lt haxLt, Nat.mod_eq_of_lt hbxLt, Nat.mod_eq_of_lt hqLt]
  have hAbs := sdiv64_eq_abs (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, abs_bv64_eq ha,
    abs_bv64_eq hb] at hAbs
  change
    (BitVec.ofNat 64 a).sdiv (BitVec.ofNat 64 b) =
      if (a < 2 ^ 63) != (b < 2 ^ 63) then -(BitVec.ofNat 64 ax / BitVec.ofNat 64 bx)
      else BitVec.ofNat 64 ax / BitVec.ofNat 64 bx at hAbs
  rw [hDiv] at hAbs
  have hRes :
    BitVec.ofNat 64 (valNumber v) =
      if (a < 2 ^ 63) != (b < 2 ^ 63) then -BitVec.ofNat 64 (ax / bx)
      else BitVec.ofNat 64 (ax / bx) := by
    have h1 := hW.1
    simp only [binOpOf, Scalar.signed, Flat.BinOp.eval, hbNe0, ↓reduceIte] at h1
    exact h1.trans hAbs
  have hToNat := congrArg BitVec.toNat hRes
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hW.2] at hToNat
  rw [hToNat]
  split
  · rw [neg_ofNat64 hqLt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqLt]

/-- Signed 64-bit modulo result equals the sign-restored remainder of the operand magnitudes. -/
private theorem sdiv_mod_val_eq {a b : Nat} {v : Val} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (happly : Core.BinOp.apply .w32 .mod .i64 a b = some v) :
    let ax := if a < 2 ^ 63 then a else (2 ^ 64 - a) % 2 ^ 64
    let bx := if b < 2 ^ 63 then b else (2 ^ 64 - b) % 2 ^ 64
    valNumber v = if !(a < 2 ^ 63) then (2 ^ 64 - ax % bx) % 2 ^ 64 else ax % bx := by
  intro ax bx
  have hW := binApply_w32_wide (bin := ⟨.mod, .i64, a, b, v⟩) (.inr rfl) ⟨ha, hb⟩ happly
  have haxLt : ax < 2 ^ 64 := sdiv_abs_lt ha
  have hbxLt : bx < 2 ^ 64 := sdiv_abs_lt hb
  have hrLt : ax % bx < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) haxLt
  have hbNe0 : BitVec.ofNat 64 b ≠ 0 := fun heq => by
    have hb0 : b = 0 := by
      have hN := congrArg BitVec.toNat heq
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] using hN
    subst hb0
    simp [Core.BinOp.apply, Core.BinOp.applySigned, Scalar.signed, Core.BinOp.isSigned,
      Scalar.toInt, Scalar.size, Scalar.result] at happly
  have hMod : BitVec.ofNat 64 ax % BitVec.ofNat 64 bx = BitVec.ofNat 64 (ax % bx) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_umod, Nat.mod_eq_of_lt haxLt, Nat.mod_eq_of_lt hbxLt, Nat.mod_eq_of_lt hrLt]
  have hAbs := srem64_eq_abs (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, abs_bv64_eq ha,
    abs_bv64_eq hb] at hAbs
  change
    (BitVec.ofNat 64 a).srem (BitVec.ofNat 64 b) =
      if !(a < 2 ^ 63) then -(BitVec.ofNat 64 ax % BitVec.ofNat 64 bx)
      else BitVec.ofNat 64 ax % BitVec.ofNat 64 bx at hAbs
  rw [hMod] at hAbs
  have hRes :
    BitVec.ofNat 64 (valNumber v) =
      if !(a < 2 ^ 63) then -BitVec.ofNat 64 (ax % bx) else BitVec.ofNat 64 (ax % bx) := by
    have h1 := hW.1
    simp only [binOpOf, Scalar.signed, Flat.BinOp.eval, hbNe0, ↓reduceIte] at h1
    exact h1.trans hAbs
  have hToNat := congrArg BitVec.toNat hRes
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hW.2] at hToNat
  rw [hToNat]
  split
  · rw [neg_ofNat64 hrLt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrLt]

/-- Parameters for conditional two's-complement negation of a 64-bit value. This is data. -/
private structure CondNeg64Spec where
  /-- Flat execution context -/
  flatCtx : Flat.Ctx 32
  /-- allocator before `neg64Code` -/
  alloc : Alloc
  /-- allocator after `neg64Code` -/
  after : Alloc
  /-- lowered negation statement -/
  negCode : Flat.Stmt
  /-- low input operand -/
  srcLo : Flat.Operand
  /-- high input operand -/
  srcHi : Flat.Operand
  /-- sign flag slot -/
  signSlot : Nat
  /-- low destination slot -/
  dstLo : Nat
  /-- high destination slot -/
  dstHi : Nat
  /-- unsigned 64-bit input value -/
  val : Nat
  /-- whether negation is taken -/
  doNeg : Bool

/-- Input hypotheses for `condNeg64_spec`. This is proof-only evidence. -/
private structure CondNeg64Req (s : CondNeg64Spec) : Prop where
  /-- `neg64Code` lowered to `s.negCode` and `s.after` -/
  lowered : neg64Code s.srcLo s.srcHi s.dstLo s.dstHi s.alloc = .ok (s.negCode, s.after)
  /-- destination slots are distinct -/
  dstNe : s.dstLo ≠ s.dstHi
  /-- low destination slot is allocated -/
  dstLoLt : s.dstLo < s.alloc.nextSlot
  /-- high destination slot is allocated -/
  dstHiLt : s.dstHi < s.alloc.nextSlot
  /-- low input operand slots are allocated -/
  srcLoBelow : ∀ m ∈ operandSlots s.srcLo, m < s.alloc.nextSlot
  /-- high input operand slots are allocated -/
  srcHiBelow : ∀ m ∈ operandSlots s.srcHi, m < s.alloc.nextSlot
  /-- high input operand does not read `dstLo` -/
  srcHiNotDstLo : s.dstLo ∉ operandSlots s.srcHi
  /-- input value fits in 64 bits -/
  valLt : s.val < 2 ^ 64

/-- Unified Hoare spec for conditional 64-bit negation `.ite (.slot sign) negCode (mov dst src)`,
reused for extracting `|a|`, extracting `|b|`, and restoring the result sign in signed `div`/`mod`. -/
private theorem condNeg64_spec {s : CondNeg64Spec} (req : CondNeg64Req s) :
    let out := if s.doNeg then (2 ^ 64 - s.val) % 2 ^ 64 else s.val
    s.alloc.nextSlot ≤ s.after.nextSlot ∧
      s.after.work = s.alloc.work ∧
      FlatSpec s.flatCtx (Footprint.pair s.alloc.nextSlot s.dstLo s.dstHi) 0
        (fun st =>
          s.srcLo.eval st.frame = BitVec.ofNat 32 (s.val % 2 ^ 32) ∧
            s.srcHi.eval st.frame = BitVec.ofNat 32 (s.val / 2 ^ 32) ∧
            st.frame.slots s.signSlot = if s.doNeg then 1#32 else 0#32)
        (.ite (.slot s.signSlot) s.negCode (seqs [.mov s.dstLo s.srcLo, .mov s.dstHi s.srcHi]))
        (fun st =>
          st.frame.slots s.dstLo = BitVec.ofNat 32 (out % 2 ^ 32) ∧
            st.frame.slots s.dstHi = BitVec.ofNat 32 (out / 2 ^ 32)) := by
  have hAlloc : s.alloc.nextSlot ≤ s.after.nextSlot ∧ s.after.work = s.alloc.work := by
    have hL := req.lowered
    simp only [neg64Code] at hL
    have hB := freshSlot_bind_ok hL
    obtain ⟨_, hA⟩ := M.pure_ok.1 hB
    rw [← hA]
    exact ⟨Nat.le_succ _, rfl⟩
  refine ⟨hAlloc.1, hAlloc.2, FlatSpec.ite ?_ ?_⟩
  · -- Negation branch (`s.doNeg = true`)
    intro st hPre
    cases hFlag : s.doNeg
    · have h0 : st.frame.slots s.signSlot = 0#32 := by simpa [hFlag] using hPre.1.2.2
      exact absurd (by simpa [Flat.Operand.eval] using h0) hPre.2
    · have hHiNe : s.srcHi ≠ .slot s.dstLo := fun heq =>
        req.srcHiNotDstLo (by simp [heq, operandSlots])
      obtain ⟨st', hNeg⟩ :=
        neg64Code_reaches (spec :=
          ⟨s.flatCtx, s.alloc, s.after, s.negCode, s.srcLo, s.srcHi, s.dstLo, s.dstHi, st, s.val⟩)
          ⟨req.lowered, req.dstNe, req.dstLoLt, req.dstHiLt, req.srcLoBelow, req.srcHiBelow, hHiNe,
            hPre.1.1, hPre.1.2.1, req.valLt⟩
      exact
        ⟨st', hNeg.op.reach, hNeg.op.frame, by simpa [hFlag] using hNeg.op.dstLoVal, by
          simpa [hFlag] using hNeg.op.dstHiVal⟩
  · -- Copy branch (`s.doNeg = false`)
    refine
      FlatSpec.of_isPure rfl
        (fun d hd => by
          simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
          simp only [Footprint.pair]
          omega)
        fun st hPre => ?_
    cases hFlag : s.doNeg
    · dsimp only [runPure, seqs]
      exact
        ⟨by simp [Frame.set_slots, req.dstNe, hPre.1.1], by
          simp [Frame.set_slots, operand_eval_set_not_mem req.srcHiNotDstLo, hPre.1.2.1]⟩
    · have h1 : st.frame.slots s.signSlot = 1#32 := by simpa [hFlag] using hPre.1.2.2
      have h0 : st.frame.slots s.signSlot = 0#32 := by simpa [Flat.Operand.eval] using hPre.2
      rw [h1] at h0
      cases h0

/-- Expands `binWideCode` for signed 64-bit division and modulo. -/
private theorem binWideCode_divMod_i64 {op : Core.BinOp} (hop : op = .div ∨ op = .mod)
    (c : WideBinCtx) :
    binWideCode op .i64 c.dstLo c.dstHi c.lhsLo c.lhsHi c.rhsLo c.rhsHi c.alloc =
      (do
        let qlo := c.alloc.nextSlot
        let qhi := c.alloc.nextSlot + 1
        let remLo := c.alloc.nextSlot + 2
        let remHi := c.alloc.nextSlot + 3
        let sa := c.alloc.nextSlot + 4
        let sb := c.alloc.nextSlot + 5
        let axlo := c.alloc.nextSlot + 6
        let axhi := c.alloc.nextSlot + 7
        let bxlo := c.alloc.nextSlot + 8
        let bxhi := c.alloc.nextSlot + 9
        let alloc0 : Alloc := { c.alloc with nextSlot := c.alloc.nextSlot + 10 }
        let (negA, alloc1) ← neg64Code c.lhsLo c.lhsHi axlo axhi alloc0
        let (negB, alloc2) ← neg64Code c.rhsLo c.rhsHi bxlo bxhi alloc1
        let (divCode, alloc3) ←
          udiv64Code (.slot axlo) (.slot axhi) (.slot bxlo) (.slot bxhi) qlo qhi remLo remHi alloc2
        if op == Core.BinOp.div then
          let negSign := alloc3.nextSlot
          let alloc4 : Alloc := { alloc3 with nextSlot := alloc3.nextSlot + 1 }
          let (negQ, alloc5) ← neg64Code (.slot qlo) (.slot qhi) c.dstLo c.dstHi alloc4
          .ok
              (seqs
                  [.bin sa .shr c.lhsHi (.imm 31), .bin sb .shr c.rhsHi (.imm 31),
                    .ite (.slot sa) negA (seqs [.mov axlo c.lhsLo, .mov axhi c.lhsHi]),
                    .ite (.slot sb) negB (seqs [.mov bxlo c.rhsLo, .mov bxhi c.rhsHi]), divCode,
                    .bin negSign .bxor (.slot sa) (.slot sb),
                    .ite (.slot negSign) negQ
                      (seqs [.mov c.dstLo (.slot qlo), .mov c.dstHi (.slot qhi)])],
                alloc5)
        else
          let (negR, alloc4) ← neg64Code (.slot remLo) (.slot remHi) c.dstLo c.dstHi alloc3
          .ok
              (seqs
                  [.bin sa .shr c.lhsHi (.imm 31), .bin sb .shr c.rhsHi (.imm 31),
                    .ite (.slot sa) negA (seqs [.mov axlo c.lhsLo, .mov axhi c.lhsHi]),
                    .ite (.slot sb) negB (seqs [.mov bxlo c.rhsLo, .mov bxhi c.rhsHi]), divCode,
                    .ite (.slot sa) negR
                      (seqs [.mov c.dstLo (.slot remLo), .mov c.dstHi (.slot remHi)])],
                alloc4)) := by
  rcases hop with rfl | rfl <;> rfl

/-- Post-state of the shared sign-extraction, magnitude, and unsigned-division prefix of signed
`div` and `mod`. This is proof-only evidence. -/
private structure SdivPrefixPost (c : WideBinCtx) (st : Flat.State 32) : Prop where
  /-- sign of `lhs` -/
  sa : st.frame.slots (c.alloc.nextSlot + 4) = if !(c.lhsVal < 2 ^ 63) then 1#32 else 0#32
  /-- sign of `rhs` -/
  sb : st.frame.slots (c.alloc.nextSlot + 5) = if !(c.rhsVal < 2 ^ 63) then 1#32 else 0#32
  /-- low word of `|lhs| / |rhs|` -/
  qlo :
    let ax := if c.lhsVal < 2 ^ 63 then c.lhsVal else (2 ^ 64 - c.lhsVal) % 2 ^ 64
    let bx := if c.rhsVal < 2 ^ 63 then c.rhsVal else (2 ^ 64 - c.rhsVal) % 2 ^ 64
    st.frame.slots c.alloc.nextSlot = BitVec.ofNat 32 ((ax / bx) % 2 ^ 32)
  /-- high word of `|lhs| / |rhs|` -/
  qhi :
    let ax := if c.lhsVal < 2 ^ 63 then c.lhsVal else (2 ^ 64 - c.lhsVal) % 2 ^ 64
    let bx := if c.rhsVal < 2 ^ 63 then c.rhsVal else (2 ^ 64 - c.rhsVal) % 2 ^ 64
    st.frame.slots (c.alloc.nextSlot + 1) = BitVec.ofNat 32 ((ax / bx) / 2 ^ 32)
  /-- low word of `|lhs| % |rhs|` -/
  remLo :
    let ax := if c.lhsVal < 2 ^ 63 then c.lhsVal else (2 ^ 64 - c.lhsVal) % 2 ^ 64
    let bx := if c.rhsVal < 2 ^ 63 then c.rhsVal else (2 ^ 64 - c.rhsVal) % 2 ^ 64
    st.frame.slots (c.alloc.nextSlot + 2) = BitVec.ofNat 32 ((ax % bx) % 2 ^ 32)
  /-- high word of `|lhs| % |rhs|` -/
  remHi :
    let ax := if c.lhsVal < 2 ^ 63 then c.lhsVal else (2 ^ 64 - c.lhsVal) % 2 ^ 64
    let bx := if c.rhsVal < 2 ^ 63 then c.rhsVal else (2 ^ 64 - c.rhsVal) % 2 ^ 64
    st.frame.slots (c.alloc.nextSlot + 3) = BitVec.ofNat 32 ((ax % bx) / 2 ^ 32)

/-- Lowering witnesses for the signed division/modulo prefix. This is proof-only evidence. -/
private structure SdivPrefixLower (c : WideBinCtx) (alloc1 alloc2 alloc3 : Alloc)
    (negA negB divCode : Flat.Stmt) : Prop where
  /-- `neg64Code` for `lhs` -/
  negAOk :
    neg64Code c.lhsLo c.lhsHi (c.alloc.nextSlot + 6) (c.alloc.nextSlot + 7)
        { c.alloc with nextSlot := c.alloc.nextSlot + 10 } =
      .ok (negA, alloc1)
  /-- `neg64Code` for `rhs` -/
  negBOk :
    neg64Code c.rhsLo c.rhsHi (c.alloc.nextSlot + 8) (c.alloc.nextSlot + 9) alloc1 =
      .ok (negB, alloc2)
  /-- `udiv64Code` on absolute magnitudes -/
  divOk :
    udiv64Code (.slot (c.alloc.nextSlot + 6)) (.slot (c.alloc.nextSlot + 7))
        (.slot (c.alloc.nextSlot + 8)) (.slot (c.alloc.nextSlot + 9)) c.alloc.nextSlot
        (c.alloc.nextSlot + 1) (c.alloc.nextSlot + 2) (c.alloc.nextSlot + 3) alloc2 =
      .ok (divCode, alloc3)

/-- Outcome of the signed division/modulo prefix Hoare derivation. This is proof-only evidence. -/
private structure SdivPrefixSpecOut (c : WideBinCtx) (alloc3 : Alloc)
    (negA negB divCode : Flat.Stmt) : Prop where
  /-- allocator slot bound after prefix -/
  nextLe : c.alloc.nextSlot + 10 ≤ alloc3.nextSlot
  /-- allocator work increase after prefix -/
  workEq : alloc3.work = c.alloc.work + 64
  /-- Hoare spec for the 5-statement prefix -/
  spec :
    FlatSpec c.flatCtx (Footprint.fresh c.alloc.nextSlot) 64 (fun st => st = c.startState)
      (seqs
        [.bin (c.alloc.nextSlot + 4) .shr c.lhsHi (.imm 31),
          .bin (c.alloc.nextSlot + 5) .shr c.rhsHi (.imm 31),
          .ite (.slot (c.alloc.nextSlot + 4)) negA
            (seqs [.mov (c.alloc.nextSlot + 6) c.lhsLo, .mov (c.alloc.nextSlot + 7) c.lhsHi]),
          .ite (.slot (c.alloc.nextSlot + 5)) negB
            (seqs [.mov (c.alloc.nextSlot + 8) c.rhsLo, .mov (c.alloc.nextSlot + 9) c.rhsHi]),
          divCode])
      (SdivPrefixPost c)

/-- Hoare spec for extracting signs and both absolute magnitudes before `udiv64Code`. -/
private theorem sdiv_abs_pair_spec {c : WideBinCtx} {alloc1 alloc2 alloc3 : Alloc}
    {negA negB divCode : Flat.Stmt} (req : WideBinReq c)
    (hLow : SdivPrefixLower c alloc1 alloc2 alloc3 negA negB divCode) :
    let ax := if c.lhsVal < 2 ^ 63 then c.lhsVal else (2 ^ 64 - c.lhsVal) % 2 ^ 64
    let bx := if c.rhsVal < 2 ^ 63 then c.rhsVal else (2 ^ 64 - c.rhsVal) % 2 ^ 64
    c.alloc.nextSlot + 10 ≤ alloc2.nextSlot ∧
      alloc2.work = c.alloc.work ∧
      FlatSpec c.flatCtx (Footprint.fresh c.alloc.nextSlot) 0 (fun st => st = c.startState)
        (seqs
          [.bin (c.alloc.nextSlot + 4) .shr c.lhsHi (.imm 31),
            .bin (c.alloc.nextSlot + 5) .shr c.rhsHi (.imm 31),
            .ite (.slot (c.alloc.nextSlot + 4)) negA
              (seqs [.mov (c.alloc.nextSlot + 6) c.lhsLo, .mov (c.alloc.nextSlot + 7) c.lhsHi]),
            .ite (.slot (c.alloc.nextSlot + 5)) negB
              (seqs [.mov (c.alloc.nextSlot + 8) c.rhsLo, .mov (c.alloc.nextSlot + 9) c.rhsHi])])
        (fun st =>
          st.frame.slots (c.alloc.nextSlot + 4) = (if !(c.lhsVal < 2 ^ 63) then 1#32 else 0#32) ∧
            st.frame.slots (c.alloc.nextSlot + 5) = (if !(c.rhsVal < 2 ^ 63) then 1#32 else 0#32) ∧
            st.frame.slots (c.alloc.nextSlot + 6) = BitVec.ofNat 32 (ax % 2 ^ 32) ∧
            st.frame.slots (c.alloc.nextSlot + 7) = BitVec.ofNat 32 (ax / 2 ^ 32) ∧
            st.frame.slots (c.alloc.nextSlot + 8) = BitVec.ofNat 32 (bx % 2 ^ 32) ∧
            st.frame.slots (c.alloc.nextSlot + 9) = BitVec.ofNat 32 (bx / 2 ^ 32)) := by
  have args := req.args
  let n := c.alloc.nextSlot
  let alloc0 : Alloc := { c.alloc with nextSlot := n + 10 }
  -- Step 1: extract both sign bits
  have hSigns :
    FlatSpec c.flatCtx (Footprint.fresh n) 0 (fun st => st = c.startState)
      (seqs [.bin (n + 4) .shr c.lhsHi (.imm 31), .bin (n + 5) .shr c.rhsHi (.imm 31)])
      (fun st =>
        (c.lhsLo.eval st.frame = BitVec.ofNat 32 (c.lhsVal % 2 ^ 32) ∧
            c.lhsHi.eval st.frame = BitVec.ofNat 32 (c.lhsVal / 2 ^ 32) ∧
            st.frame.slots (n + 4) = if !(c.lhsVal < 2 ^ 63) then 1#32 else 0#32) ∧
          (c.rhsLo.eval st.frame = BitVec.ofNat 32 (c.rhsVal % 2 ^ 32) ∧
            c.rhsHi.eval st.frame = BitVec.ofNat 32 (c.rhsVal / 2 ^ 32) ∧
            st.frame.slots (n + 4) = (if !(c.lhsVal < 2 ^ 63) then 1#32 else 0#32) ∧
            st.frame.slots (n + 5) = if !(c.rhsVal < 2 ^ 63) then 1#32 else 0#32)) := by
    refine
      FlatSpec.of_isPure rfl
        (fun d hd => by
          simp only [pureWrites, seqs, List.mem_append, List.mem_singleton] at hd
          simp only [Footprint.fresh]
          omega)
        fun st hEq => ?_
    subst hEq
    have hSa :
      Flat.BinOp.shr.eval (BitVec.ofNat 32 (c.lhsVal / 2 ^ 32)) 31#32 =
        if !(c.lhsVal < 2 ^ 63) then 1#32 else 0#32 := by
      rw [sdiv_sign_bit31 args.ha]
      by_cases h : c.lhsVal < 2 ^ 63 <;> simp [h]
    have hSb :
      Flat.BinOp.shr.eval (BitVec.ofNat 32 (c.rhsVal / 2 ^ 32)) 31#32 =
        if !(c.rhsVal < 2 ^ 63) then 1#32 else 0#32 := by
      rw [sdiv_sign_bit31 args.hb]
      by_cases h : c.rhsVal < 2 ^ 63 <;> simp [h]
    dsimp only [runPure, seqs]
    have hA : (c.lhsHi.eval c.startState.frame) = _ := args.hahi
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · simp only [operand_eval_set_ge args.aloBelow (by omega : n ≤ n + 5),
        operand_eval_set_ge args.aloBelow (by omega : n ≤ n + 4), args.halo]
    · simp only [operand_eval_set_ge args.ahiBelow (by omega : n ≤ n + 5),
        operand_eval_set_ge args.ahiBelow (by omega : n ≤ n + 4), args.hahi]
    · simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_imm,
        args.hahi, hSa]
    · simp only [operand_eval_set_ge args.bloBelow (by omega : n ≤ n + 5),
        operand_eval_set_ge args.bloBelow (by omega : n ≤ n + 4), args.hblo]
    · simp only [operand_eval_set_ge args.bhiBelow (by omega : n ≤ n + 5),
        operand_eval_set_ge args.bhiBelow (by omega : n ≤ n + 4), args.hbhi]
    · simp (disch := omega) only [Frame.set_slots, ite_eq_right, ↓reduceIte, Operand.eval_imm,
        args.hahi, hSa]
    · simp (disch := omega) only [Frame.set_slots, ↓reduceIte, Operand.eval_imm,
        operand_eval_set_ge args.bhiBelow (by omega : n ≤ n + 4), args.hbhi, hSb]
  -- Step 2: compute `|lhs|` with frame preserving `rhs` and signs
  let sA : CondNeg64Spec :=
    ⟨c.flatCtx, alloc0, alloc1, negA, c.lhsLo, c.lhsHi, n + 4, n + 6, n + 7, c.lhsVal,
      !(c.lhsVal < 2 ^ 63)⟩
  have hReqA : CondNeg64Req sA := by
    refine
      ⟨hLow.negAOk, ?_, ?_, ?_, fun m hm => Nat.lt_of_lt_of_le (args.aloBelow m hm) ?_, fun m hm =>
        Nat.lt_of_lt_of_le (args.ahiBelow m hm) ?_, slot_not_mem_of_ge args.ahiBelow ?_, args.ha⟩
    all_goals
      dsimp only [sA, alloc0]
      omega
  have hAbsA := condNeg64_spec hReqA
  have hStepA :=
    (hAbsA.2.2.frame (R := fun st =>
          c.rhsLo.eval st.frame = BitVec.ofNat 32 (c.rhsVal % 2 ^ 32) ∧
            c.rhsHi.eval st.frame = BitVec.ofNat 32 (c.rhsVal / 2 ^ 32) ∧
            st.frame.slots (n + 4) = (if !(c.lhsVal < 2 ^ 63) then 1#32 else 0#32) ∧
            st.frame.slots (n + 5) = if !(c.rhsVal < 2 ^ 63) then 1#32 else 0#32)
          fun _ _ hFp hR =>
          ⟨(hFp.eval_eq fun m hm => by
                  have := args.bloBelow m hm
                  simp only [Footprint.pair, sA, alloc0]
                  omega).trans
              hR.1,
            (hFp.eval_eq fun m hm => by
                  have := args.bhiBelow m hm
                  simp only [Footprint.pair, sA, alloc0]
                  omega).trans
              hR.2.1,
            (hFp.slots _
                  (by
                    simp only [Footprint.pair, sA, alloc0]
                    omega)).trans
              hR.2.2.1,
            (hFp.slots _
                  (by
                    simp only [Footprint.pair, sA, alloc0]
                    omega)).trans
              hR.2.2.2⟩).weaken
      (fp₂ := Footprint.fresh n)
      ⟨fun k hk => by
        simp only [Footprint.pair, sA, alloc0] at hk
        simp only [Footprint.fresh]
        omega, id⟩
  -- Step 3: compute `|rhs|` with frame preserving `|lhs|` and signs
  have h1n := hAbsA.1
  dsimp only [sA, alloc0] at h1n
  let sB : CondNeg64Spec :=
    ⟨c.flatCtx, alloc1, alloc2, negB, c.rhsLo, c.rhsHi, n + 5, n + 8, n + 9, c.rhsVal,
      !(c.rhsVal < 2 ^ 63)⟩
  have hReqB : CondNeg64Req sB := by
    refine
      ⟨hLow.negBOk, ?_, ?_, ?_, fun m hm => Nat.lt_of_lt_of_le (args.bloBelow m hm) ?_, fun m hm =>
        Nat.lt_of_lt_of_le (args.bhiBelow m hm) ?_, slot_not_mem_of_ge args.bhiBelow ?_, args.hb⟩
    all_goals
      dsimp only [sB]
      omega
  have hAbsB := condNeg64_spec hReqB
  have hStepB :=
    (hAbsB.2.2.frame (R := fun st =>
          st.frame.slots (n + 4) = (if !(c.lhsVal < 2 ^ 63) then 1#32 else 0#32) ∧
            st.frame.slots (n + 5) = (if !(c.rhsVal < 2 ^ 63) then 1#32 else 0#32) ∧
            st.frame.slots (n + 6) =
              BitVec.ofNat 32
                ((if !(c.lhsVal < 2 ^ 63) then (2 ^ 64 - c.lhsVal) % 2 ^ 64 else c.lhsVal) %
                  2 ^ 32) ∧
            st.frame.slots (n + 7) =
              BitVec.ofNat 32
                ((if !(c.lhsVal < 2 ^ 63) then (2 ^ 64 - c.lhsVal) % 2 ^ 64 else c.lhsVal) /
                  2 ^ 32))
          fun _ _ hFp hR =>
          ⟨(hFp.slots _
                  (by
                    simp only [Footprint.pair, sB]
                    omega)).trans
              hR.1,
            (hFp.slots _
                  (by
                    simp only [Footprint.pair, sB]
                    omega)).trans
              hR.2.1,
            (hFp.slots _
                  (by
                    simp only [Footprint.pair, sB]
                    omega)).trans
              hR.2.2.1,
            (hFp.slots _
                  (by
                    simp only [Footprint.pair, sB]
                    omega)).trans
              hR.2.2.2⟩).weaken
      (fp₂ := Footprint.fresh n)
      ⟨fun k hk => by
        simp only [Footprint.pair, sB] at hk
        simp only [Footprint.fresh]
        omega, id⟩
  have hNormA :
    (if !(c.lhsVal < 2 ^ 63) then (2 ^ 64 - c.lhsVal) % 2 ^ 64 else c.lhsVal) =
      if c.lhsVal < 2 ^ 63 then c.lhsVal else (2 ^ 64 - c.lhsVal) % 2 ^ 64 := by
    by_cases h : c.lhsVal < 2 ^ 63 <;> simp [h]
  have hNormB :
    (if !(c.rhsVal < 2 ^ 63) then (2 ^ 64 - c.rhsVal) % 2 ^ 64 else c.rhsVal) =
      if c.rhsVal < 2 ^ 63 then c.rhsVal else (2 ^ 64 - c.rhsVal) % 2 ^ 64 := by
    by_cases h : c.rhsVal < 2 ^ 63 <;> simp [h]
  have hSeq :=
    ((hSigns.seqs_append (ys := [_]) hStepA).conseq (fun _ h => h)
          (fun _ h =>
            And.intro (And.intro h.2.1 (And.intro h.2.2.1 h.2.2.2.2))
              (And.intro h.2.2.2.1 (And.intro h.2.2.2.2 (And.intro h.1.1 h.1.2))))).seqs_append
      (ys := [_]) hStepB
  have h2n := hAbsB.1
  have h2w := hAbsB.2.1
  have h1w := hAbsA.2.1
  dsimp only [sA, sB, alloc0] at h2n h2w h1w
  refine ⟨by omega, h2w.trans h1w, ?_⟩
  exact
    (hSeq.castCost rfl).conseq (fun _ h => h) fun _ h => by
      dsimp only [sA, sB] at h
      rw [hNormA, hNormB] at h
      exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, h.1.1, h.1.2⟩

/-- Hoare spec for the full 5-statement prefix of signed 64-bit `div` and `mod`. -/
private theorem sdiv_prefix_spec {c : WideBinCtx} {alloc1 alloc2 alloc3 : Alloc}
    {negA negB divCode : Flat.Stmt} (req : WideBinReq c) (hbNe0 : c.rhsVal ≠ 0)
    (hLow : SdivPrefixLower c alloc1 alloc2 alloc3 negA negB divCode) :
    SdivPrefixSpecOut c alloc3 negA negB divCode := by
  obtain ⟨h2n, h2w, hAbsSpec⟩ := sdiv_abs_pair_spec req hLow
  let n := c.alloc.nextSlot
  let ax := if c.lhsVal < 2 ^ 63 then c.lhsVal else (2 ^ 64 - c.lhsVal) % 2 ^ 64
  let bx := if c.rhsVal < 2 ^ 63 then c.rhsVal else (2 ^ 64 - c.rhsVal) % 2 ^ 64
  have hDivAlloc : alloc2.nextSlot ≤ alloc3.nextSlot ∧ alloc3.work = alloc2.work + 64 := by
    have hD := hLow.divOk
    obtain ⟨_, hA⟩ := Prod.mk.inj (Except.ok.inj hD)
    rw [← hA]
    dsimp [udiv64Code, Bind.bind, Pure.pure, freshSlot, addWork]
    exact ⟨by omega, rfl⟩
  have hDivSpec :
    FlatSpec c.flatCtx (Footprint.fresh n) 64
      (fun st =>
        st.frame.slots (n + 4) = (if !(c.lhsVal < 2 ^ 63) then 1#32 else 0#32) ∧
          st.frame.slots (n + 5) = (if !(c.rhsVal < 2 ^ 63) then 1#32 else 0#32) ∧
          st.frame.slots (n + 6) = BitVec.ofNat 32 (ax % 2 ^ 32) ∧
          st.frame.slots (n + 7) = BitVec.ofNat 32 (ax / 2 ^ 32) ∧
          st.frame.slots (n + 8) = BitVec.ofNat 32 (bx % 2 ^ 32) ∧
          st.frame.slots (n + 9) = BitVec.ofNat 32 (bx / 2 ^ 32))
      (seqs [divCode]) (SdivPrefixPost c) := by
    intro st hPre
    let uSpec : Udiv64Spec :=
      ⟨c.flatCtx, alloc2, alloc3, divCode, .slot (n + 6), .slot (n + 7), .slot (n + 8),
        .slot (n + 9), n, n + 1, n + 2, n + 3, st, ax, bx⟩
    have hReq : Udiv64Req uSpec := by
      refine
        ⟨hLow.divOk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, hPre.2.2.1, hPre.2.2.2.1,
          hPre.2.2.2.2.1, hPre.2.2.2.2.2, sdiv_abs_lt req.args.ha, sdiv_abs_lt req.args.hb,
          sdiv_abs_pos req.args.hb hbNe0⟩
      all_goals
        first
        | ( intro m hm
            simp only [uSpec, operandSlots, List.mem_singleton] at hm
            dsimp only [uSpec]
            omega)
        | ( dsimp only [uSpec]
            exact slot_not_mem_ne (by omega))
        | ( dsimp only [uSpec]
            omega)
    obtain ⟨st', hDiv⟩ := udiv64Code_reaches hReq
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
        (hDiv.frame.slots _ hKeepSa).trans hPre.1, (hDiv.frame.slots _ hKeepSb).trans hPre.2.1,
        hDiv.quotLoVal, hDiv.quotHiVal, hDiv.remLoVal, hDiv.remHiVal⟩
  exact ⟨by omega, by omega, (hAbsSpec.seqs_append hDivSpec).castCost (by omega)⟩

/-- Hoare spec for computing the quotient-negation sign flag via `bxor`. -/
private theorem sdiv_xor_spec {c : WideBinCtx} {alloc3 : Alloc}
    (h3n : c.alloc.nextSlot + 10 ≤ alloc3.nextSlot) :
    let n := c.alloc.nextSlot
    let ax := if c.lhsVal < 2 ^ 63 then c.lhsVal else (2 ^ 64 - c.lhsVal) % 2 ^ 64
    let bx := if c.rhsVal < 2 ^ 63 then c.rhsVal else (2 ^ 64 - c.rhsVal) % 2 ^ 64
    FlatSpec c.flatCtx (Footprint.pair n c.dstLo c.dstHi) 0 (SdivPrefixPost c)
      (.bin alloc3.nextSlot .bxor (.slot (n + 4)) (.slot (n + 5)))
      (fun st =>
        st.frame.slots n = BitVec.ofNat 32 ((ax / bx) % 2 ^ 32) ∧
          st.frame.slots (n + 1) = BitVec.ofNat 32 ((ax / bx) / 2 ^ 32) ∧
          st.frame.slots alloc3.nextSlot =
            if (c.lhsVal < 2 ^ 63) != (c.rhsVal < 2 ^ 63) then 1#32 else 0#32) := by
  let n := c.alloc.nextSlot
  refine
    FlatSpec.of_isPure rfl
      (fun d hd => by
        simp only [pureWrites, List.mem_singleton] at hd
        simp only [Footprint.pair]
        omega)
      fun st hP => ⟨?_, ?_, ?_⟩
  · dsimp only [runPure, n]
    rw [set_slots_ne (by omega : c.alloc.nextSlot ≠ alloc3.nextSlot)]
    exact hP.qlo
  · dsimp only [runPure, n]
    rw [set_slots_ne (by omega : c.alloc.nextSlot + 1 ≠ alloc3.nextSlot)]
    exact hP.qhi
  · dsimp only [runPure, n]
    simp only [set_slots_self, Operand.eval_slot, hP.sa, hP.sb, Flat.BinOp.eval]
    by_cases ha63 : c.lhsVal < 2 ^ 63 <;> by_cases hb63 : c.rhsVal < 2 ^ 63 <;>
      simp [ha63, hb63] <;>
      rfl

/-- Completes signed 64-bit `div` from `SdivPrefixSpecOut`. -/
private theorem binWide_sdiv_div_tail {c : WideBinCtx} {alloc3 alloc5 : Alloc}
    {negA negB divCode negQ : Flat.Stmt} (req : WideBinReq c)
    (hPre : SdivPrefixSpecOut c alloc3 negA negB divCode)
    (hLow :
      Core.BinOp.apply .w32 .div .i64 c.lhsVal c.rhsVal = some c.resultVal ∧
        neg64Code (.slot c.alloc.nextSlot) (.slot (c.alloc.nextSlot + 1)) c.dstLo c.dstHi
            { alloc3 with nextSlot := alloc3.nextSlot + 1 } =
          .ok (negQ, alloc5) ∧
        seqs
            [.bin (c.alloc.nextSlot + 4) .shr c.lhsHi (.imm 31),
              .bin (c.alloc.nextSlot + 5) .shr c.rhsHi (.imm 31),
              .ite (.slot (c.alloc.nextSlot + 4)) negA
                (seqs [.mov (c.alloc.nextSlot + 6) c.lhsLo, .mov (c.alloc.nextSlot + 7) c.lhsHi]),
              .ite (.slot (c.alloc.nextSlot + 5)) negB
                (seqs [.mov (c.alloc.nextSlot + 8) c.rhsLo, .mov (c.alloc.nextSlot + 9) c.rhsHi]),
              divCode,
              .bin alloc3.nextSlot .bxor (.slot (c.alloc.nextSlot + 4))
                (.slot (c.alloc.nextSlot + 5)),
              .ite (.slot alloc3.nextSlot) negQ
                (seqs
                  [.mov c.dstLo (.slot c.alloc.nextSlot),
                    .mov c.dstHi (.slot (c.alloc.nextSlot + 1))])] =
          c.code ∧
        alloc5 = c.after) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have args := req.args
  have h3n := hPre.nextLe
  have hrLoLt := args.hrlo_lt
  have hrHiLt := args.hrhi_lt
  let n := c.alloc.nextSlot
  let ax := if c.lhsVal < 2 ^ 63 then c.lhsVal else (2 ^ 64 - c.lhsVal) % 2 ^ 64
  let bx := if c.rhsVal < 2 ^ 63 then c.rhsVal else (2 ^ 64 - c.rhsVal) % 2 ^ 64
  let fp := Footprint.pair n c.dstLo c.dstHi
  let negSpec : CondNeg64Spec :=
    ⟨c.flatCtx, { alloc3 with nextSlot := alloc3.nextSlot + 1 }, alloc5, negQ, .slot n,
      .slot (n + 1), alloc3.nextSlot, c.dstLo, c.dstHi, ax / bx,
      (c.lhsVal < 2 ^ 63) != (c.rhsVal < 2 ^ 63)⟩
  have hNegReq : CondNeg64Req negSpec := by
    refine
      ⟨hLow.2.1, args.hrNe, ?_, ?_, ?_, ?_, ?_,
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (sdiv_abs_lt args.ha)⟩
    all_goals
      first
      | ( intro m hm
          simp only [negSpec, operandSlots, List.mem_singleton] at hm
          dsimp only [negSpec]
          omega)
      | ( dsimp only [negSpec]
          exact slot_not_mem_ne (by omega))
      | ( dsimp only [negSpec]
          omega)
  have hNeg := condNeg64_spec hNegReq
  have hNegW :=
    (hNeg.2.2.weaken (fp₂ := fp)
          ⟨fun k hk => by
            simp only [Footprint.pair, fp, negSpec] at hk ⊢
            omega, id⟩).conseq
      (Q' := fun st =>
      st.frame.slots c.dstLo = BitVec.ofNat 32 (valNumber c.resultVal % 2 ^ 32) ∧
        st.frame.slots c.dstHi = BitVec.ofNat 32 (valNumber c.resultVal / 2 ^ 32))
      (fun _ h => h) fun _ h => by
      rw [sdiv_div_val_eq args.ha args.hb hLow.1]
      exact h
  have hPreW :=
    hPre.spec.weaken (fp₂ := fp)
      ⟨fun k hk => by
        simp only [Footprint.fresh, Footprint.pair, fp] at hk ⊢
        omega, id⟩
  have hFull := hPreW.seqs_append ((sdiv_xor_spec h3n).seqs_cons (ss := [_]) hNegW)
  have hNext5 := hNeg.1
  have hWork5 := hNeg.2.1
  dsimp only [negSpec] at hNext5 hWork5
  have hAfterEq := hLow.2.2.2
  have hWorkTot : c.after.work = c.alloc.work + 64 := by rw [← hAfterEq, hWork5, hPre.workEq]
  have hNextTot : c.alloc.nextSlot ≤ c.after.nextSlot := by
    rw [← hAfterEq]
    omega
  refine WidePairPost.of_flatSpec hNextTot (by omega) ?_
  rw [← hLow.2.2.1]
  exact hFull.castCost (by omega)

/-- Completes signed 64-bit `mod` from `SdivPrefixSpecOut`. -/
private theorem binWide_sdiv_mod_tail {c : WideBinCtx} {alloc3 alloc4 : Alloc}
    {negA negB divCode negR : Flat.Stmt} (req : WideBinReq c)
    (hPre : SdivPrefixSpecOut c alloc3 negA negB divCode)
    (hLow :
      Core.BinOp.apply .w32 .mod .i64 c.lhsVal c.rhsVal = some c.resultVal ∧
        neg64Code (.slot (c.alloc.nextSlot + 2)) (.slot (c.alloc.nextSlot + 3)) c.dstLo c.dstHi
            alloc3 =
          .ok (negR, alloc4) ∧
        seqs
            [.bin (c.alloc.nextSlot + 4) .shr c.lhsHi (.imm 31),
              .bin (c.alloc.nextSlot + 5) .shr c.rhsHi (.imm 31),
              .ite (.slot (c.alloc.nextSlot + 4)) negA
                (seqs [.mov (c.alloc.nextSlot + 6) c.lhsLo, .mov (c.alloc.nextSlot + 7) c.lhsHi]),
              .ite (.slot (c.alloc.nextSlot + 5)) negB
                (seqs [.mov (c.alloc.nextSlot + 8) c.rhsLo, .mov (c.alloc.nextSlot + 9) c.rhsHi]),
              divCode,
              .ite (.slot (c.alloc.nextSlot + 4)) negR
                (seqs
                  [.mov c.dstLo (.slot (c.alloc.nextSlot + 2)),
                    .mov c.dstHi (.slot (c.alloc.nextSlot + 3))])] =
          c.code ∧
        alloc4 = c.after) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have args := req.args
  have h3n := hPre.nextLe
  have hrLoLt := args.hrlo_lt
  have hrHiLt := args.hrhi_lt
  let n := c.alloc.nextSlot
  let ax := if c.lhsVal < 2 ^ 63 then c.lhsVal else (2 ^ 64 - c.lhsVal) % 2 ^ 64
  let bx := if c.rhsVal < 2 ^ 63 then c.rhsVal else (2 ^ 64 - c.rhsVal) % 2 ^ 64
  let fp := Footprint.pair n c.dstLo c.dstHi
  let negSpec : CondNeg64Spec :=
    ⟨c.flatCtx, alloc3, alloc4, negR, .slot (n + 2), .slot (n + 3), n + 4, c.dstLo, c.dstHi,
      ax % bx, !(c.lhsVal < 2 ^ 63)⟩
  have hNegReq : CondNeg64Req negSpec := by
    refine
      ⟨hLow.2.1, args.hrNe, ?_, ?_, ?_, ?_, ?_,
        Nat.lt_of_le_of_lt (Nat.mod_le _ _) (sdiv_abs_lt args.ha)⟩
    all_goals
      first
      | ( intro m hm
          simp only [negSpec, operandSlots, List.mem_singleton] at hm
          dsimp only [negSpec]
          omega)
      | ( dsimp only [negSpec]
          exact slot_not_mem_ne (by omega))
      | ( dsimp only [negSpec]
          omega)
  have hNeg := condNeg64_spec hNegReq
  have hNegW :=
    (hNeg.2.2.weaken (fp₂ := fp)
          ⟨fun k hk => by
            simp only [Footprint.pair, fp, negSpec] at hk ⊢
            omega, id⟩).conseq
      (Q' := fun st =>
      st.frame.slots c.dstLo = BitVec.ofNat 32 (valNumber c.resultVal % 2 ^ 32) ∧
        st.frame.slots c.dstHi = BitVec.ofNat 32 (valNumber c.resultVal / 2 ^ 32))
      (fun _ (h : SdivPrefixPost c _) => ⟨h.remLo, h.remHi, h.sa⟩) fun _ h => by
      rw [sdiv_mod_val_eq args.ha args.hb hLow.1]
      exact h
  have hPreW :=
    hPre.spec.weaken (fp₂ := fp)
      ⟨fun k hk => by
        simp only [Footprint.fresh, Footprint.pair, fp] at hk ⊢
        omega, id⟩
  have hFull := hPreW.seqs_append (ys := [_]) hNegW
  have hNext4 := hNeg.1
  have hWork4 := hNeg.2.1
  dsimp only [negSpec] at hNext4 hWork4
  have hAfterEq := hLow.2.2.2
  have hWorkTot : c.after.work = c.alloc.work + 64 := by rw [← hAfterEq, hWork4, hPre.workEq]
  have hNextTot : c.alloc.nextSlot ≤ c.after.nextSlot := by
    rw [← hAfterEq]
    omega
  refine WidePairPost.of_flatSpec hNextTot (by omega) ?_
  rw [← hLow.2.2.1]
  exact hFull.castCost (by omega)

/-- Simulation proof for signed 64-bit `div` and `mod` lowered by `binWideCode`. -/
private theorem binWide_sdiv_reaches {c : WideBinCtx} (req : WideBinReq c)
    (hop : c.op = .div ∨ c.op = .mod) (hty : c.scalarTy = .i64) (hbNe0 : c.rhsVal ≠ 0) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have hlow := req.lowered
  rw [hty, binWideCode_divMod_i64 hop c] at hlow
  obtain ⟨resA, hnegA, hlow⟩ := except_bind_ok.1 hlow
  obtain ⟨resB, hnegB, hlow⟩ := except_bind_ok.1 hlow
  obtain ⟨resD, hdiv, hlow⟩ := except_bind_ok.1 hlow
  have hPre := sdiv_prefix_spec req hbNe0 ⟨hnegA, hnegB, hdiv⟩
  have hApp := req.applied
  rw [hty] at hApp
  rcases hop with hOp | hOp
  · rw [hOp] at hlow hApp
    simp only [beq_self_eq_true, ↓reduceIte] at hlow
    obtain ⟨resQ, hnegQ, hlow⟩ := except_bind_ok.1 hlow
    obtain ⟨hCode, hAfter⟩ := Prod.mk.inj (Except.ok.inj hlow)
    exact binWide_sdiv_div_tail req hPre ⟨hApp, hnegQ, hCode, hAfter⟩
  · rw [hOp] at hlow hApp
    simp only [show (Core.BinOp.mod == Core.BinOp.div) = false by decide, Bool.false_eq_true,
      ↓reduceIte] at hlow
    obtain ⟨resR, hnegR, hlow⟩ := except_bind_ok.1 hlow
    obtain ⟨hCode, hAfter⟩ := Prod.mk.inj (Except.ok.inj hlow)
    exact binWide_sdiv_mod_tail req hPre ⟨hApp, hnegR, hCode, hAfter⟩

/-- Simulation proof for 64-bit `div` and `mod`, dispatching by signedness. -/
private theorem binWide_div_reaches {c : WideBinCtx} (req : WideBinReq c)
    (hop : c.op = .div ∨ c.op = .mod) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have hApp := req.applied
  have hbNe0 : c.rhsVal ≠ 0 := by
    rcases req.tyWide with hTy | hTy
    · simp only [hTy, Core.BinOp.apply, Scalar.signed, Core.BinOp.isSigned, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, Core.BinOp.applyNat, Scalar.hasArith, Bool.true_and,
        bne_iff_ne, ne_eq, Scalar.result] at hApp
      rcases hop with hOp | hOp <;>
        · rw [hOp] at hApp
          simp at hApp
          exact hApp.1
    · simp only [hTy, Core.BinOp.apply, Scalar.signed, Core.BinOp.isSigned, Core.BinOp.applySigned,
        bne_iff_ne, ne_eq, Scalar.result] at hApp
      rcases hop with hOp | hOp
      · rw [hOp] at hApp
        simp at hApp
        intro hb0
        rw [hb0] at hApp
        apply hApp.1.1
        simp [Scalar.toInt, Scalar.signed, Scalar.size]
      · rw [hOp] at hApp
        simp at hApp
        intro hb0
        rw [hb0] at hApp
        apply hApp.1
        simp [Scalar.toInt, Scalar.signed, Scalar.size]
  rcases req.tyWide with hTy | hTy
  · exact binWide_udiv_reaches req hop hTy hbNe0
  · exact binWide_sdiv_reaches req hop hTy hbNe0

/-- Running `binWideCode` computes the 64-bit wide binary operation into `(c.dstLo, c.dstHi)`. -/
public theorem binWideCode_reaches {c : WideBinCtx} (req : WideBinReq c)
    (hne : c.op ≠ .eq ∧ c.op ≠ .ne ∧ c.op ≠ .lt ∧ c.op ≠ .le) :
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
