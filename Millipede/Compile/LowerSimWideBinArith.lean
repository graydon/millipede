module

public import Millipede.Compile.LowerSimWide
import Millipede.Core.Sem

/-!
# Simulation of wide 64-bit binary operations on 32-bit targets

Simulation proofs for arithmetic and bitwise cases of `binWideCode`. `binWide_add_reaches` handles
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
  have hpow : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
  by_cases h63 : a < 2 ^ 63
  · have hGe : ¬decide (2 ^ 64 ≤ 2 * a) = true := by
      rw [decide_eq_true_eq]
      omega
    rw [ite_eq_right hGe, ite_eq_left h63]
  · have hGe : decide (2 ^ 64 ≤ 2 * a) = true := by
      rw [decide_eq_true_eq]
      omega
    rw [ite_eq_left hGe, ite_eq_right h63]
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

/-- Low-limb addition without carry matches 64-bit modular addition limbs. -/
private theorem add_carry_no_ov {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hov : a % 2 ^ 32 + b % 2 ^ 32 < 2 ^ 32) :
    let lo := (a % 2 ^ 32 + b % 2 ^ 32) % 2 ^ 32
    let c := if lo < a % 2 ^ 32 then 1 else 0
    lo = (a + b) % 2 ^ 64 % 2 ^ 32 ∧
      (a / 2 ^ 32 + b / 2 ^ 32 + c) % 2 ^ 32 = (a + b) % 2 ^ 64 / 2 ^ 32 := by
  have h64 := two_pow_64
  have h32 := two_pow_32
  have ha0 := Nat.div_add_mod a (2 ^ 32)
  have hb0 := Nat.div_add_mod b (2 ^ 32)
  have ha2 := div_pow32_lt ha
  have hb2 := div_pow32_lt hb
  have hlo : (a % 2 ^ 32 + b % 2 ^ 32) % 2 ^ 32 = a % 2 ^ 32 + b % 2 ^ 32 := Nat.mod_eq_of_lt hov
  have hnot : ¬(a % 2 ^ 32 + b % 2 ^ 32 < a % 2 ^ 32) := by omega
  simp only [hlo, hnot, ↓reduceIte]
  have hmod64 :
    (a + b) % 2 ^ 64 =
      2 ^ 32 * ((a / 2 ^ 32 + b / 2 ^ 32) % 2 ^ 32) + (a % 2 ^ 32 + b % 2 ^ 32) := by
    have h1 :
      a + b =
        2 ^ 64 * ((a / 2 ^ 32 + b / 2 ^ 32) / 2 ^ 32) +
          (2 ^ 32 * ((a / 2 ^ 32 + b / 2 ^ 32) % 2 ^ 32) + (a % 2 ^ 32 + b % 2 ^ 32)) := by
      have hdm := Nat.div_add_mod (a / 2 ^ 32 + b / 2 ^ 32) (2 ^ 32)
      have hmul :
        2 ^ 32 * (2 ^ 32 * ((a / 2 ^ 32 + b / 2 ^ 32) / 2 ^ 32)) =
          2 ^ 64 * ((a / 2 ^ 32 + b / 2 ^ 32) / 2 ^ 32) := by
        rw [← Nat.mul_assoc]
      omega
    have hlt :
      2 ^ 32 * ((a / 2 ^ 32 + b / 2 ^ 32) % 2 ^ 32) + (a % 2 ^ 32 + b % 2 ^ 32) < 2 ^ 64 := by
      have := mod_pow32_lt (a / 2 ^ 32 + b / 2 ^ 32)
      omega
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [hmod64]
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hov]
  · rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hov, Nat.add_zero]
    omega

/-- Low-limb addition with carry matches 64-bit modular addition limbs. -/
private theorem add_carry_ov {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hov : ¬(a % 2 ^ 32 + b % 2 ^ 32 < 2 ^ 32)) :
    let lo := (a % 2 ^ 32 + b % 2 ^ 32) % 2 ^ 32
    let c := if lo < a % 2 ^ 32 then 1 else 0
    lo = (a + b) % 2 ^ 64 % 2 ^ 32 ∧
      (a / 2 ^ 32 + b / 2 ^ 32 + c) % 2 ^ 32 = (a + b) % 2 ^ 64 / 2 ^ 32 := by
  have h64 := two_pow_64
  have h32 := two_pow_32
  have ha0 := Nat.div_add_mod a (2 ^ 32)
  have hb0 := Nat.div_add_mod b (2 ^ 32)
  have ha1 := mod_pow32_lt a
  have hb1 := mod_pow32_lt b
  have ha2 := div_pow32_lt ha
  have hb2 := div_pow32_lt hb
  have hrem : a % 2 ^ 32 + b % 2 ^ 32 - 2 ^ 32 < 2 ^ 32 := by omega
  have hlo : (a % 2 ^ 32 + b % 2 ^ 32) % 2 ^ 32 = a % 2 ^ 32 + b % 2 ^ 32 - 2 ^ 32 := by
    rw [show a % 2 ^ 32 + b % 2 ^ 32 = 2 ^ 32 + (a % 2 ^ 32 + b % 2 ^ 32 - 2 ^ 32) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt hrem]
    omega
  have hltA : a % 2 ^ 32 + b % 2 ^ 32 - 2 ^ 32 < a % 2 ^ 32 := by omega
  simp only [hlo, hltA, ↓reduceIte]
  have hmod64 :
    (a + b) % 2 ^ 64 =
      2 ^ 32 * ((a / 2 ^ 32 + b / 2 ^ 32 + 1) % 2 ^ 32) + (a % 2 ^ 32 + b % 2 ^ 32 - 2 ^ 32) := by
    have h1 :
      a + b =
        2 ^ 64 * ((a / 2 ^ 32 + b / 2 ^ 32 + 1) / 2 ^ 32) +
          (2 ^ 32 * ((a / 2 ^ 32 + b / 2 ^ 32 + 1) % 2 ^ 32) +
            (a % 2 ^ 32 + b % 2 ^ 32 - 2 ^ 32)) := by
      have hdm := Nat.div_add_mod (a / 2 ^ 32 + b / 2 ^ 32 + 1) (2 ^ 32)
      have hmul :
        2 ^ 32 * (2 ^ 32 * ((a / 2 ^ 32 + b / 2 ^ 32 + 1) / 2 ^ 32)) =
          2 ^ 64 * ((a / 2 ^ 32 + b / 2 ^ 32 + 1) / 2 ^ 32) := by
        rw [← Nat.mul_assoc]
      omega
    have hlt :
      2 ^ 32 * ((a / 2 ^ 32 + b / 2 ^ 32 + 1) % 2 ^ 32) + (a % 2 ^ 32 + b % 2 ^ 32 - 2 ^ 32) <
        2 ^ 64 := by
      have := mod_pow32_lt (a / 2 ^ 32 + b / 2 ^ 32 + 1)
      omega
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [hmod64]
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
  · rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hrem, Nat.add_zero]
    omega

/-- Carry-chain 32-bit addition computes the low and high limbs of `(a + b) % 2 ^ 64`. -/
private theorem add_carry_eq (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    let lo := (a % 2 ^ 32 + b % 2 ^ 32) % 2 ^ 32
    let c := if lo < a % 2 ^ 32 then 1 else 0
    lo = (a + b) % 2 ^ 64 % 2 ^ 32 ∧
      (a / 2 ^ 32 + b / 2 ^ 32 + c) % 2 ^ 32 = (a + b) % 2 ^ 64 / 2 ^ 32 := by
  by_cases hov : a % 2 ^ 32 + b % 2 ^ 32 < 2 ^ 32
  · exact add_carry_no_ov ha hb hov
  · exact add_carry_ov ha hb hov

/-- Decomposes `(a + 2 ^ 64 - b) % 2 ^ 64` into 32-bit limbs when the low limb borrows. -/
private theorem sub_borrow_yes_mod64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hbrw : a % 2 ^ 32 < b % 2 ^ 32) :
    (a + 2 ^ 64 - b) % 2 ^ 64 =
      2 ^ 32 * ((2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32 - 1) % 2 ^ 32) +
        (2 ^ 32 + a % 2 ^ 32 - b % 2 ^ 32) := by
  have h64 := two_pow_64
  have h32 := two_pow_32
  have ha0 := Nat.div_add_mod a (2 ^ 32)
  have hb0 := Nat.div_add_mod b (2 ^ 32)
  have ha1 := mod_pow32_lt a
  have hb1 := mod_pow32_lt b
  have ha2 := div_pow32_lt ha
  have hb2 := div_pow32_lt hb
  have h1 :
    a + 2 ^ 64 - b =
      2 ^ 64 * ((2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32 - 1) / 2 ^ 32) +
        (2 ^ 32 * ((2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32 - 1) % 2 ^ 32) +
          (2 ^ 32 + a % 2 ^ 32 - b % 2 ^ 32)) := by
    have hdm := Nat.div_add_mod (2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32 - 1) (2 ^ 32)
    have hmul :
      2 ^ 32 * (2 ^ 32 * ((2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32 - 1) / 2 ^ 32)) =
        2 ^ 64 * ((2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32 - 1) / 2 ^ 32) := by
      rw [← Nat.mul_assoc]
    omega
  have hlt :
    2 ^ 32 * ((2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32 - 1) % 2 ^ 32) +
        (2 ^ 32 + a % 2 ^ 32 - b % 2 ^ 32) <
      2 ^ 64 := by
    have := mod_pow32_lt (2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32 - 1)
    omega
  rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Decrementing a modular 32-bit high-limb difference by 1 matches subtracting the borrow. -/
private theorem sub_borrow_yes_hi {ah bh : Nat} (hah : ah < 2 ^ 32) (hbh : bh < 2 ^ 32) :
    (2 ^ 32 - 1 + (2 ^ 32 + ah - bh) % 2 ^ 32) % 2 ^ 32 = (2 ^ 32 + ah - bh - 1) % 2 ^ 32 := by
  by_cases hge : bh ≤ ah
  · have hmodGe : (2 ^ 32 + ah - bh) % 2 ^ 32 = ah - bh := by
      rw [show 2 ^ 32 + ah - bh = 2 ^ 32 + (ah - bh) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
    rw [hmodGe]
    by_cases heq : ah = bh
    · simp only [heq, Nat.sub_self, Nat.add_zero]
      rw [Nat.mod_eq_of_lt (by omega : 2 ^ 32 - 1 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 2 ^ 32 + bh - bh - 1 < 2 ^ 32)]
      omega
    · rw [show 2 ^ 32 - 1 + (ah - bh) = 2 ^ 32 + (ah - bh - 1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega), show 2 ^ 32 + ah - bh - 1 = 2 ^ 32 + (ah - bh - 1) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · have hlt2 : 2 ^ 32 + ah - bh < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hlt2,
      show 2 ^ 32 - 1 + (2 ^ 32 + ah - bh) = 2 ^ 32 + (2 ^ 32 + ah - bh - 1) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- Low-limb subtraction with borrow matches 64-bit modular subtraction limbs. -/
private theorem sub_borrow_yes {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hbrw : a % 2 ^ 32 < b % 2 ^ 32) :
    (2 ^ 32 - b % 2 ^ 32 + a % 2 ^ 32) % 2 ^ 32 = (a + 2 ^ 64 - b) % 2 ^ 64 % 2 ^ 32 ∧
      (2 ^ 32 - (if a % 2 ^ 32 < b % 2 ^ 32 then 1 else 0) +
            (2 ^ 32 - b / 2 ^ 32 + a / 2 ^ 32) % 2 ^ 32) %
          2 ^ 32 =
        (a + 2 ^ 64 - b) % 2 ^ 64 / 2 ^ 32 := by
  have ha1 := mod_pow32_lt a
  have hb1 := mod_pow32_lt b
  have ha2 := div_pow32_lt ha
  have hb2 := div_pow32_lt hb
  have hhiSub :
    (2 ^ 32 - b / 2 ^ 32 + a / 2 ^ 32) % 2 ^ 32 = (2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32) % 2 ^ 32 := by
    congr 1
    omega
  have hlo : (2 ^ 32 - b % 2 ^ 32 + a % 2 ^ 32) % 2 ^ 32 = 2 ^ 32 + a % 2 ^ 32 - b % 2 ^ 32 := by
    rw [Nat.mod_eq_of_lt (by omega : 2 ^ 32 - b % 2 ^ 32 + a % 2 ^ 32 < 2 ^ 32)]
    omega
  rw [sub_borrow_yes_mod64 ha hb hbrw]
  refine ⟨?_, ?_⟩
  · rw [hlo, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega : 2 ^ 32 + a % 2 ^ 32 - b % 2 ^ 32 < 2 ^ 32)]
  · simp only [hbrw, ↓reduceIte, hhiSub]
    rw [Nat.mul_add_div (by decide),
      Nat.div_eq_of_lt (by omega : 2 ^ 32 + a % 2 ^ 32 - b % 2 ^ 32 < 2 ^ 32), Nat.add_zero]
    exact sub_borrow_yes_hi ha2 hb2

/-- Low-limb subtraction without borrow matches 64-bit modular subtraction limbs. -/
private theorem sub_borrow_no {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hbrw : ¬(a % 2 ^ 32 < b % 2 ^ 32)) :
    let brw := if a % 2 ^ 32 < b % 2 ^ 32 then 1 else 0
    (2 ^ 32 - b % 2 ^ 32 + a % 2 ^ 32) % 2 ^ 32 = (a + 2 ^ 64 - b) % 2 ^ 64 % 2 ^ 32 ∧
      (2 ^ 32 - brw + (2 ^ 32 - b / 2 ^ 32 + a / 2 ^ 32) % 2 ^ 32) % 2 ^ 32 =
        (a + 2 ^ 64 - b) % 2 ^ 64 / 2 ^ 32 := by
  have h64 := two_pow_64
  have h32 := two_pow_32
  have ha0 := Nat.div_add_mod a (2 ^ 32)
  have hb0 := Nat.div_add_mod b (2 ^ 32)
  have ha1 := mod_pow32_lt a
  have hb1 := mod_pow32_lt b
  have ha2 := div_pow32_lt ha
  have hb2 := div_pow32_lt hb
  have hhiSub :
    (2 ^ 32 - b / 2 ^ 32 + a / 2 ^ 32) % 2 ^ 32 = (2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32) % 2 ^ 32 := by
    congr 1
    omega
  have hlo : (2 ^ 32 - b % 2 ^ 32 + a % 2 ^ 32) % 2 ^ 32 = a % 2 ^ 32 - b % 2 ^ 32 := by
    rw [show 2 ^ 32 - b % 2 ^ 32 + a % 2 ^ 32 = 2 ^ 32 + (a % 2 ^ 32 - b % 2 ^ 32) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hmod64 :
    (a + 2 ^ 64 - b) % 2 ^ 64 =
      2 ^ 32 * ((2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32) % 2 ^ 32) + (a % 2 ^ 32 - b % 2 ^ 32) := by
    have h1 :
      a + 2 ^ 64 - b =
        2 ^ 64 * ((2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32) / 2 ^ 32) +
          (2 ^ 32 * ((2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32) % 2 ^ 32) + (a % 2 ^ 32 - b % 2 ^ 32)) := by
      have hdm := Nat.div_add_mod (2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32) (2 ^ 32)
      have hmul :
        2 ^ 32 * (2 ^ 32 * ((2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32) / 2 ^ 32)) =
          2 ^ 64 * ((2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32) / 2 ^ 32) := by
        rw [← Nat.mul_assoc]
      omega
    have hlt :
      2 ^ 32 * ((2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32) % 2 ^ 32) + (a % 2 ^ 32 - b % 2 ^ 32) <
        2 ^ 64 := by
      have := mod_pow32_lt (2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32)
      omega
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [hmod64]
  refine ⟨?_, ?_⟩
  · rw [hlo, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : a % 2 ^ 32 - b % 2 ^ 32 < 2 ^ 32)]
  · simp only [hbrw, ↓reduceIte, hhiSub]
    rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by omega : a % 2 ^ 32 - b % 2 ^ 32 < 2 ^ 32),
      Nat.add_zero, Nat.sub_zero, Nat.add_mod_left, Nat.mod_mod]

/-- Borrow-chain 32-bit subtraction computes the low and high limbs of `(a + 2 ^ 64 - b) % 2 ^ 64`. -/
private theorem sub_borrow_eq (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    let brw := if a % 2 ^ 32 < b % 2 ^ 32 then 1 else 0
    (2 ^ 32 - b % 2 ^ 32 + a % 2 ^ 32) % 2 ^ 32 = (a + 2 ^ 64 - b) % 2 ^ 64 % 2 ^ 32 ∧
      (2 ^ 32 - brw + (2 ^ 32 - b / 2 ^ 32 + a / 2 ^ 32) % 2 ^ 32) % 2 ^ 32 =
        (a + 2 ^ 64 - b) % 2 ^ 64 / 2 ^ 32 := by
  by_cases hbrw : a % 2 ^ 32 < b % 2 ^ 32
  · exact sub_borrow_yes ha hb hbrw
  · exact sub_borrow_no ha hb hbrw

/-- Schoolbook 32-bit multiplication computes the low and high limbs of `(a * b) % 2 ^ 64`. -/
private theorem mul_wide_eq (a b : Nat) :
    (a % 2 ^ 32 * (b % 2 ^ 32)) % 2 ^ 32 = (a * b) % 2 ^ 64 % 2 ^ 32 ∧
      (((a % 2 ^ 32 * (b % 2 ^ 32)) / 2 ^ 32 + (a % 2 ^ 32 * (b / 2 ^ 32)) % 2 ^ 32) % 2 ^ 32 +
            (a / 2 ^ 32 * (b % 2 ^ 32)) % 2 ^ 32) %
          2 ^ 32 =
        (a * b) % 2 ^ 64 / 2 ^ 32 := by
  have h64 := two_pow_64
  have h32 := two_pow_32
  let a0 := a % 2 ^ 32
  let a1 := a / 2 ^ 32
  let b0 := b % 2 ^ 32
  let b1 := b / 2 ^ 32
  have ha0 : a = a0 + 2 ^ 32 * a1 := by
    have := Nat.div_add_mod a (2 ^ 32)
    omega
  have hb0 : b = b0 + 2 ^ 32 * b1 := by
    have := Nat.div_add_mod b (2 ^ 32)
    omega
  have hab : a * b = a0 * b0 + 2 ^ 32 * (a0 * b1 + a1 * b0) + 2 ^ 64 * (a1 * b1) := by
    rw [ha0, hb0]
    have h64Eq : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
    have h1 :
      (a0 + 2 ^ 32 * a1) * (b0 + 2 ^ 32 * b1) =
        a0 * b0 + 2 ^ 32 * (a0 * b1 + a1 * b0) + 2 ^ 32 * 2 ^ 32 * (a1 * b1) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm (2 ^ 32)]
      omega
    rw [h1, h64Eq]
  have hmod64 : (a * b) % 2 ^ 64 = (a0 * b0 + 2 ^ 32 * (a0 * b1 + a1 * b0)) % 2 ^ 64 := by
    rw [hab, Nat.add_comm _ (2 ^ 64 * _), Nat.mul_add_mod]
  have hp0 : a0 * b0 = 2 ^ 32 * (a0 * b0 / 2 ^ 32) + (a0 * b0) % 2 ^ 32 :=
    (Nat.div_add_mod (a0 * b0) (2 ^ 32)).symm
  have hmid :
    (a * b) % 2 ^ 64 =
      2 ^ 32 * ((a0 * b0 / 2 ^ 32 + a0 * b1 + a1 * b0) % 2 ^ 32) + (a0 * b0) % 2 ^ 32 := by
    rw [hmod64]
    have hsum :
      a0 * b0 + 2 ^ 32 * (a0 * b1 + a1 * b0) =
        2 ^ 64 * ((a0 * b0 / 2 ^ 32 + a0 * b1 + a1 * b0) / 2 ^ 32) +
          (2 ^ 32 * ((a0 * b0 / 2 ^ 32 + a0 * b1 + a1 * b0) % 2 ^ 32) + (a0 * b0) % 2 ^ 32) := by
      have hdm := Nat.div_add_mod (a0 * b0 / 2 ^ 32 + a0 * b1 + a1 * b0) (2 ^ 32)
      have hmul :
        2 ^ 32 * (2 ^ 32 * ((a0 * b0 / 2 ^ 32 + a0 * b1 + a1 * b0) / 2 ^ 32)) =
          2 ^ 64 * ((a0 * b0 / 2 ^ 32 + a0 * b1 + a1 * b0) / 2 ^ 32) := by
        rw [← Nat.mul_assoc]
      omega
    have hlt :
      2 ^ 32 * ((a0 * b0 / 2 ^ 32 + a0 * b1 + a1 * b0) % 2 ^ 32) + (a0 * b0) % 2 ^ 32 < 2 ^ 64 := by
      have := mod_pow32_lt (a0 * b0 / 2 ^ 32 + a0 * b1 + a1 * b0)
      have := mod_pow32_lt (a0 * b0)
      omega
    rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [hmid]
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mod_pow32_lt _)]
  · rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt (mod_pow32_lt _), Nat.add_zero]
    dsimp only [a0, a1, b0, b1]
    simp only [Nat.add_mod_mod, Nat.mod_add_mod]

/-- Wrapping-comparison carry flag extracts the quotient of a 32-bit addition by `2 ^ 32`. -/
private theorem add3_carry_eq (u v : Nat) (hu : u < 2 ^ 32) (hv : v < 2 ^ 32) :
    (if (u + v) % 2 ^ 32 < u then 1 else 0) = (u + v) / 2 ^ 32 := by
  have h32 := two_pow_32
  by_cases h : u + v < 2 ^ 32
  · rw [Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, ite_eq_right (by omega)]
  · have hm : (u + v) % 2 ^ 32 = u + v - 2 ^ 32 := by
      rw [show u + v = 2 ^ 32 + (u + v - 2 ^ 32) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : u + v - 2 ^ 32 < 2 ^ 32)]
      omega
    have hd : (u + v) / 2 ^ 32 = 1 := by omega
    rw [hm, hd, ite_eq_left (by omega)]

/-- Intermediate limbs and carry values in the 32-bit decomposition of 64×64 multiplication. This is
data. -/
private structure MulHiLimbs where
  /-- left 64-bit factor -/
  lhs : Nat
  /-- right 64-bit factor -/
  rhs : Nat
  /-- low 32 bits of `lhs` -/
  a0 : Nat
  /-- high 32 bits of `lhs` -/
  a1 : Nat
  /-- low 32 bits of `rhs` -/
  b0 : Nat
  /-- high 32 bits of `rhs` -/
  b1 : Nat
  /-- low limb of `a0 * b0` -/
  p00l : Nat
  /-- high limb of `a0 * b0` -/
  p00h : Nat
  /-- low limb of `a0 * b1` -/
  p01l : Nat
  /-- high limb of `a0 * b1` -/
  p01h : Nat
  /-- low limb of `a1 * b0` -/
  p10l : Nat
  /-- high limb of `a1 * b0` -/
  p10h : Nat
  /-- low limb of `a1 * b1` -/
  p11l : Nat
  /-- high limb of `a1 * b1` -/
  p11h : Nat
  /-- middle 32-bit sum limb -/
  sumMid : Nat
  /-- first middle carry -/
  carryMid1 : Nat
  /-- second middle carry -/
  carryMid2 : Nat
  /-- combined middle carry -/
  carryMid : Nat
  /-- low limb of high 64-bit result -/
  resLo : Nat
  /-- first high carry -/
  carryHi1 : Nat
  /-- second high carry -/
  carryHi2 : Nat
  /-- third high carry -/
  carryHi3 : Nat
  /-- combined high carry -/
  carryHi : Nat

/-- Algebraic identities relating the limbs in `MulHiLimbs`. This is proof-only evidence. -/
private structure MulHiEqs (m : MulHiLimbs) : Prop where
  /-- `lhs = a0 + 2 ^ 32 * a1` -/
  lhsEq : m.lhs = m.a0 + 2 ^ 32 * m.a1
  /-- `rhs = b0 + 2 ^ 32 * b1` -/
  rhsEq : m.rhs = m.b0 + 2 ^ 32 * m.b1
  /-- `a0 * b0` decomposition -/
  p00Eq : m.a0 * m.b0 = 2 ^ 32 * m.p00h + m.p00l
  /-- `a0 * b1` decomposition -/
  p01Eq : m.a0 * m.b1 = 2 ^ 32 * m.p01h + m.p01l
  /-- `a1 * b0` decomposition -/
  p10Eq : m.a1 * m.b0 = 2 ^ 32 * m.p10h + m.p10l
  /-- `a1 * b1` decomposition -/
  p11Eq : m.a1 * m.b1 = 2 ^ 32 * m.p11h + m.p11l
  /-- middle column sum and carries -/
  midEq : m.p00h + m.p01l + m.p10l = 2 ^ 32 * (m.carryMid1 + m.carryMid2) + m.sumMid
  /-- combined middle carry -/
  cmidEq : m.carryMid = m.carryMid1 + m.carryMid2
  /-- high column sum and carries -/
  hiEq :
    m.p01h + m.p10h + m.p11l + m.carryMid =
      2 ^ 32 * (m.carryHi1 + m.carryHi2 + m.carryHi3) + m.resLo
  /-- combined high carry -/
  chiEq : m.carryHi = m.carryHi1 + m.carryHi2 + m.carryHi3

/-- Reassembles the full 128-bit product from the partial limbs in `MulHiLimbs`. -/
private theorem mulHi_prod_eq {m : MulHiLimbs} (eqs : MulHiEqs m) :
    m.lhs * m.rhs =
      (m.p00l + 2 ^ 32 * m.sumMid) + 2 ^ 64 * (m.resLo + 2 ^ 32 * (m.p11h + m.carryHi)) := by
  have h232 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
  calc
    m.lhs * m.rhs = (m.a0 + 2 ^ 32 * m.a1) * (m.b0 + 2 ^ 32 * m.b1) := by rw [eqs.lhsEq, eqs.rhsEq]
    _ = m.a0 * m.b0 + 2 ^ 32 * (m.a0 * m.b1 + m.a1 * m.b0) + 2 ^ 64 * (m.a1 * m.b1) := by
      have h1 : (2 ^ 32 * m.a1) * m.b0 = 2 ^ 32 * (m.a1 * m.b0) := Nat.mul_assoc _ _ _
      have h2 : m.a0 * (2 ^ 32 * m.b1) = 2 ^ 32 * (m.a0 * m.b1) := Nat.mul_left_comm _ _ _
      have h3 : (2 ^ 32 * m.a1) * (2 ^ 32 * m.b1) = 2 ^ 64 * (m.a1 * m.b1) := by
        rw [← h232]
        simp only [Nat.mul_assoc, Nat.mul_left_comm m.a1]
      simp only [Nat.add_mul, Nat.mul_add, h1, h2, h3]
      omega
    _ =
        (2 ^ 32 * m.p00h + m.p00l) +
          2 ^ 32 * ((2 ^ 32 * m.p01h + m.p01l) + (2 ^ 32 * m.p10h + m.p10l)) +
          2 ^ 64 * (2 ^ 32 * m.p11h + m.p11l) :=
      by rw [eqs.p00Eq, eqs.p01Eq, eqs.p10Eq, eqs.p11Eq]
    _ =
        m.p00l + 2 ^ 32 * (m.p00h + m.p01l + m.p10l) + 2 ^ 64 * (m.p01h + m.p10h + m.p11l) +
          2 ^ 64 * (2 ^ 32 * m.p11h) :=
      by
      simp only [Nat.mul_add, ← Nat.mul_assoc, h232]
      omega
    _ =
        (m.p00l + 2 ^ 32 * m.sumMid) + 2 ^ 64 * (m.p01h + m.p10h + m.p11l + m.carryMid) +
          2 ^ 64 * (2 ^ 32 * m.p11h) :=
      by
      rw [eqs.midEq, eqs.cmidEq]
      simp only [Nat.mul_add, ← Nat.mul_assoc, h232]
      omega
    _ = (m.p00l + 2 ^ 32 * m.sumMid) + 2 ^ 64 * (m.resLo + 2 ^ 32 * (m.p11h + m.carryHi)) := by
      rw [eqs.hiEq, eqs.chiEq]
      simp only [Nat.mul_add]
      omega

/-- Evaluates the 32-bit partial products and carry-propagated limbs of `mulHi` for `(a, b)`. -/
private def mulHiLimbsOf (a b : Nat) : MulHiLimbs :=
  let a0 := a % 2 ^ 32
  let a1 := a / 2 ^ 32
  let b0 := b % 2 ^ 32
  let b1 := b / 2 ^ 32
  let p00l := (a0 * b0) % 2 ^ 32
  let p00h := (a0 * b0) / 2 ^ 32
  let p01l := (a0 * b1) % 2 ^ 32
  let p01h := (a0 * b1) / 2 ^ 32
  let p10l := (a1 * b0) % 2 ^ 32
  let p10h := (a1 * b0) / 2 ^ 32
  let p11l := (a1 * b1) % 2 ^ 32
  let p11h := (a1 * b1) / 2 ^ 32
  let s1 := (p00h + p01l) % 2 ^ 32
  let c1 := if s1 < p00h then 1 else 0
  let s2 := (s1 + p10l) % 2 ^ 32
  let c2 := if s2 < s1 then 1 else 0
  let cmid := (c1 + c2) % 2 ^ 32
  let t1 := (p01h + p10h) % 2 ^ 32
  let d1 := if t1 < p01h then 1 else 0
  let t2 := (t1 + p11l) % 2 ^ 32
  let d2 := if t2 < t1 then 1 else 0
  let rlo := (t2 + cmid) % 2 ^ 32
  let d3 := if rlo < t2 then 1 else 0
  let chi := ((d1 + d2) % 2 ^ 32 + d3) % 2 ^ 32
  ⟨a, b, a0, a1, b0, b1, p00l, p00h, p01l, p01h, p10l, p10h, p11l, p11h, s2, c1, c2, cmid, rlo, d1,
    d2, d3, chi⟩

/-- Two chained 32-bit carry comparisons extract `(x + y + z) / 2 ^ 32`. -/
private theorem carry_add2_eq {x y z : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (hz : z < 2 ^ 32) :
    let s1 := (x + y) % 2 ^ 32
    let c1 := if s1 < x then 1 else 0
    let c2 := if (s1 + z) % 2 ^ 32 < s1 then 1 else 0
    x + y + z = 2 ^ 32 * (c1 + c2) + (s1 + z) % 2 ^ 32 ∧ c1 + c2 ≤ 2 := by
  intro s1 c1 c2
  have h32 := two_pow_32
  have hc1 : c1 = (x + y) / 2 ^ 32 := add3_carry_eq x y hx hy
  have hc2 : c2 = (s1 + z) / 2 ^ 32 := add3_carry_eq s1 z (mod_pow32_lt _) hz
  have hdm1 : x + y = 2 ^ 32 * c1 + s1 := by
    rw [hc1]
    exact (Nat.div_add_mod (x + y) (2 ^ 32)).symm
  have hdm2 : s1 + z = 2 ^ 32 * c2 + (s1 + z) % 2 ^ 32 := by
    rw [hc2]
    exact (Nat.div_add_mod (s1 + z) (2 ^ 32)).symm
  have hlt1 : (x + y) / 2 ^ 32 < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hlt2 : (s1 + z) / 2 ^ 32 < 2 :=
    Nat.div_lt_of_lt_mul
      (by
        have : s1 < 2 ^ 32 := mod_pow32_lt _
        omega)
  refine ⟨?_, by omega⟩
  rw [Nat.mul_add]
  omega

/-- Decomposes a natural number into its low 32-bit remainder and high 32-bit quotient. -/
private theorem nat_mod_add_div_pow32 (n : Nat) : n = n % 2 ^ 32 + 2 ^ 32 * (n / 2 ^ 32) := by
  have := Nat.div_add_mod n (2 ^ 32)
  omega

/-- Constructs `MulHiEqs` for the concrete 32-bit partial products of `a` and `b`. -/
private theorem mulHi_limbs_eqs {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    MulHiEqs (mulHiLimbsOf a b) := by
  have h32 := two_pow_32
  let m := mulHiLimbsOf a b
  have ha0Lt : m.a0 < 2 ^ 32 := mod_pow32_lt a
  have hb0Lt : m.b0 < 2 ^ 32 := mod_pow32_lt b
  have ha1Lt : m.a1 < 2 ^ 32 := div_pow32_lt ha
  have hb1Lt : m.b1 < 2 ^ 32 := div_pow32_lt hb
  have hp00hLt : m.p00h < 2 ^ 32 := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha0Lt hb0Lt)
  have hp01hLt : m.p01h < 2 ^ 32 := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha0Lt hb1Lt)
  have hp10hLt : m.p10h < 2 ^ 32 := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha1Lt hb0Lt)
  have hMid :
    m.p00h + m.p01l + m.p10l = 2 ^ 32 * (m.carryMid1 + m.carryMid2) + m.sumMid ∧
      m.carryMid1 + m.carryMid2 ≤ 2 :=
    carry_add2_eq hp00hLt (mod_pow32_lt _) (mod_pow32_lt _)
  have hcmidEq : m.carryMid = m.carryMid1 + m.carryMid2 := by
    change (m.carryMid1 + m.carryMid2) % 2 ^ 32 = m.carryMid1 + m.carryMid2
    exact
      Nat.mod_eq_of_lt
        (by
          have := hMid.2
          omega)
  let t2 := ((m.p01h + m.p10h) % 2 ^ 32 + m.p11l) % 2 ^ 32
  have hHi12 :
    m.p01h + m.p10h + m.p11l = 2 ^ 32 * (m.carryHi1 + m.carryHi2) + t2 ∧
      m.carryHi1 + m.carryHi2 ≤ 2 :=
    carry_add2_eq hp01hLt hp10hLt (mod_pow32_lt _)
  have hd3 : m.carryHi3 = (t2 + m.carryMid) / 2 ^ 32 :=
    add3_carry_eq t2 m.carryMid (mod_pow32_lt _)
      (by
        have := hMid.2
        omega)
  have hdm3 : t2 + m.carryMid = 2 ^ 32 * m.carryHi3 + m.resLo := by
    rw [hd3]
    exact (Nat.div_add_mod (t2 + m.carryMid) (2 ^ 32)).symm
  have hd3Lt : m.carryHi3 < 2 := by
    have : t2 < 2 ^ 32 := mod_pow32_lt _
    have := hMid.2
    rw [hd3]
    exact Nat.div_lt_of_lt_mul (by omega)
  refine
    ⟨nat_mod_add_div_pow32 a, nat_mod_add_div_pow32 b,
      (Nat.div_add_mod (m.a0 * m.b0) (2 ^ 32)).symm, (Nat.div_add_mod (m.a0 * m.b1) (2 ^ 32)).symm,
      (Nat.div_add_mod (m.a1 * m.b0) (2 ^ 32)).symm, (Nat.div_add_mod (m.a1 * m.b1) (2 ^ 32)).symm,
      hMid.1, hcmidEq, ?_, ?_⟩
  · change
      m.p01h + m.p10h + m.p11l + m.carryMid =
        2 ^ 32 * (m.carryHi1 + m.carryHi2 + m.carryHi3) + m.resLo
    have h1 := hHi12.1
    rw [Nat.mul_add, Nat.mul_add]
    omega
  · change
      ((m.carryHi1 + m.carryHi2) % 2 ^ 32 + m.carryHi3) % 2 ^ 32 =
        m.carryHi1 + m.carryHi2 + m.carryHi3
    have h2 := hHi12.2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Carry-propagated 32-bit partial products yield the low and high limbs of `(a * b) / 2 ^ 64`. -/
private theorem mulHi_wide_eq (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    let m := mulHiLimbsOf a b
    m.resLo = (a * b / 2 ^ 64) % 2 ^ 32 ∧
      (m.p11h + m.carryHi) % 2 ^ 32 = (a * b / 2 ^ 64) / 2 ^ 32 := by
  have h64 := two_pow_64
  have h32 := two_pow_32
  intro m
  have hprod := mulHi_prod_eq (mulHi_limbs_eqs ha hb)
  have hlowLt : m.p00l + 2 ^ 32 * m.sumMid < 2 ^ 64 := by
    have : m.p00l < 2 ^ 32 := mod_pow32_lt _
    have : m.sumMid < 2 ^ 32 := mod_pow32_lt _
    omega
  have hdiv64 : a * b / 2 ^ 64 = m.resLo + 2 ^ 32 * (m.p11h + m.carryHi) := by
    rw [show a * b = m.lhs * m.rhs from rfl, hprod, Nat.add_comm (m.p00l + 2 ^ 32 * m.sumMid),
      Nat.mul_add_div (by decide), Nat.div_eq_of_lt hlowLt, Nat.add_zero]
  have hrloLt : m.resLo < 2 ^ 32 := mod_pow32_lt _
  have hhiLt : m.p11h + m.carryHi < 2 ^ 32 := by
    have h128 : a * b < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
    have : m.resLo + 2 ^ 32 * (m.p11h + m.carryHi) < 2 ^ 64 := by
      rw [← hdiv64]
      exact Nat.div_lt_of_lt_mul h128
    omega
  rw [hdiv64]
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm m.resLo, Nat.mul_add_mod, Nat.mod_eq_of_lt hrloLt]
  · rw [Nat.add_comm m.resLo, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hrloLt, Nat.add_zero,
      Nat.mod_eq_of_lt hhiLt]

/-- Successful checked 64-bit addition equals `(a + b) % 2 ^ 64`. -/
private theorem binWide_res_add {ty : Scalar} {a b : Nat} {v : Val} (hty : ty = .u64 ∨ ty = .i64)
    (h : Core.BinOp.apply .w32 .add ty a b = some v) : valNumber v = (a + b) % 2 ^ 64 := by
  rcases hty with rfl | rfl
  · simp only [Core.BinOp.apply, Scalar.signed, Core.BinOp.isSigned, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, Core.BinOp.applyNat, Scalar.hasArith, Scalar.size,
      Bool.true_and, Scalar.result] at h
    split at h <;> simp at h
    subst h
    have hlt : a + b < 2 ^ 64 := of_decide_eq_true (by assumption)
    simp [valNumber, Nat.mod_eq_of_lt hlt]
  · simp only [Core.BinOp.apply, Scalar.signed, Core.BinOp.isSigned, Bool.and_self, ↓reduceIte,
      Core.BinOp.applySigned, Scalar.result] at h
    split at h <;> simp at h
    subst h
    simp only [valNumber]
    have htoA := toInt_i64_eq a
    have htoB := toInt_i64_eq b
    have hfits :
      Scalar.fits .w32 .i64 (Scalar.toInt .w32 .i64 a + Scalar.toInt .w32 .i64 b) = true := by
      simp_all
    rw [Scalar.fits_i64, decide_eq_true_eq] at hfits
    simp only [Scalar.ofInt, Scalar.size, Int.natCast_pow]
    rw [htoA, htoB] at hfits ⊢
    by_cases ha63 : a < 2 ^ 63 <;> by_cases hb63 : b < 2 ^ 63 <;>
      simp only [ha63, hb63, ↓reduceIte] at hfits ⊢ <;>
      omega

/-- Successful checked 64-bit subtraction equals `(a + 2 ^ 64 - b) % 2 ^ 64`. -/
private theorem binWide_res_sub {c : WideBinCtx} (req : WideBinReq c) (hOp : c.op = .sub) :
    valNumber c.resultVal = (c.lhsVal + 2 ^ 64 - c.rhsVal) % 2 ^ 64 := by
  have ha := req.args.ha
  have hb := req.args.hb
  have h := req.applied
  rw [hOp] at h
  rcases req.tyWide with hTy | hTy
  · rw [hTy] at h
    simp only [Core.BinOp.apply, Scalar.signed, Core.BinOp.isSigned, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, Core.BinOp.applyNat, Scalar.hasArith, Bool.true_and,
      Scalar.result] at h
    split at h <;> simp at h
    rw [← h]
    simp only [valNumber]
    have hle : c.rhsVal ≤ c.lhsVal := by simp_all [decide_eq_true_eq]
    rw [show c.lhsVal + 2 ^ 64 - c.rhsVal = 2 ^ 64 + (c.lhsVal - c.rhsVal) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · rw [hTy] at h
    simp only [Core.BinOp.apply, Scalar.signed, Core.BinOp.isSigned, Bool.and_self, ↓reduceIte,
      Core.BinOp.applySigned, Scalar.result] at h
    split at h <;> simp at h
    rw [← h]
    simp only [valNumber]
    have htoA := toInt_i64_eq c.lhsVal
    have htoB := toInt_i64_eq c.rhsVal
    have hfits :
      Scalar.fits .w32 .i64 (Scalar.toInt .w32 .i64 c.lhsVal - Scalar.toInt .w32 .i64 c.rhsVal) =
        true := by
      simp_all
    rw [Scalar.fits_i64, decide_eq_true_eq] at hfits
    simp only [Scalar.ofInt, Scalar.size, Int.natCast_pow]
    rw [htoA, htoB] at hfits ⊢
    by_cases ha63 : c.lhsVal < 2 ^ 63 <;> by_cases hb63 : c.rhsVal < 2 ^ 63 <;>
      simp only [ha63, hb63, ↓reduceIte] at hfits ⊢ <;>
      omega

/-- Extracts the raw payload from a scalar value. -/
private theorem valNumber_scalar (ty : Scalar) (x : Nat) : valNumber (.scalar ty x) = x :=
  rfl

/-- Wrapping 64-bit subtraction equals `(a + 2 ^ 64 - b) % 2 ^ 64`. -/
private theorem binWide_res_subW {ty : Scalar} {a b : Nat} {v : Val} (hty : ty = .u64 ∨ ty = .i64)
    (h : Core.BinOp.apply .w32 .subW ty a b = some v) :
    valNumber v = (a + 2 ^ 64 - b) % 2 ^ 64 := by
  rcases hty with rfl | rfl <;>
    ( simp only [Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed, Core.BinOp.isSigned,
        Scalar.hasWrap, Scalar.size, Scalar.result, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at h
      subst h
      rw [valNumber_scalar])

/-- Successful checked 64-bit multiplication equals `(a * b) % 2 ^ 64`. -/
private theorem binWide_res_mul {ty : Scalar} {a b : Nat} {v : Val} (hty : ty = .u64 ∨ ty = .i64)
    (h : Core.BinOp.apply .w32 .mul ty a b = some v) : valNumber v = (a * b) % 2 ^ 64 := by
  rcases hty with rfl | rfl
  · simp only [Core.BinOp.apply, Scalar.signed, Core.BinOp.isSigned, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, Core.BinOp.applyNat, Scalar.hasArith, Scalar.size,
      Bool.true_and, Scalar.result] at h
    split at h <;> simp at h
    subst h
    have hlt : a * b < 2 ^ 64 := of_decide_eq_true (by assumption)
    simp [valNumber, Nat.mod_eq_of_lt hlt]
  · simp only [Core.BinOp.apply, Scalar.signed, Core.BinOp.isSigned, Bool.and_self, ↓reduceIte,
      Core.BinOp.applySigned, Scalar.result] at h
    split at h <;> simp at h
    subst h
    simp only [valNumber]
    have htoA := toInt_i64_eq a
    have htoB := toInt_i64_eq b
    have hfits :
      Scalar.fits .w32 .i64 (Scalar.toInt .w32 .i64 a * Scalar.toInt .w32 .i64 b) = true := by
      simp_all
    rw [Scalar.fits_i64, decide_eq_true_eq] at hfits
    simp only [Scalar.ofInt, Scalar.size]
    have hcong :
      (Scalar.toInt .w32 .i64 a * Scalar.toInt .w32 .i64 b) % (2 ^ 64 : Int) =
        ((a * b : Nat) : Int) % (2 ^ 64 : Int) := by
      rw [htoA, htoB] at hfits ⊢
      by_cases ha63 : a < 2 ^ 63 <;> by_cases hb63 : b < 2 ^ 63 <;>
        simp only [ha63, hb63, ↓reduceIte] at hfits ⊢
      · rfl
      · rw [Int.mul_sub, Int.sub_emod, Int.mul_emod_left, Int.sub_zero, Int.emod_emod]
        rfl
      · rw [Int.sub_mul, Int.sub_emod, Int.mul_emod_right, Int.sub_zero, Int.emod_emod]
        rfl
      · simp only [Int.sub_mul, Int.mul_sub]
        have h64Sq : ((2 ^ 64 : Int) * (2 ^ 64 : Int)) % (2 ^ 64 : Int) = 0 :=
          Int.mul_emod_right _ _
        omega
    omega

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

/-- Bit-vector high limb of 64-bit addition with carry matches `(a + b) % 2 ^ 64 / 2 ^ 32`. -/
private theorem binWide_add_hi_bv {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Flat.BinOp.add.eval (BitVec.ofNat 32 ((a / 2 ^ 32 + b / 2 ^ 32) % 2 ^ 32))
        (if (a % 2 ^ 32 + b % 2 ^ 32) % 2 ^ 32 < a % 2 ^ 32 then 1#32 else 0#32) =
      BitVec.ofNat 32 ((a + b) % 2 ^ 64 / 2 ^ 32) := by
  have h2 := (add_carry_eq a b ha hb).2
  have hmodHi : (a + b) % 2 ^ 64 / 2 ^ 32 < 2 ^ 32 := div_pow32_lt (Nat.mod_lt _ (by decide))
  simp only [Flat.BinOp.eval]
  apply BitVec.eq_of_toNat_eq
  split
  · rename_i hlt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (mod_pow32_lt _),
      show (1#32).toNat = 1 by decide]
    rw [ite_eq_left hlt] at h2
    rw [Nat.mod_add_mod, h2, Nat.mod_eq_of_lt hmodHi]
  · rename_i hlt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (mod_pow32_lt _),
      show (0#32).toNat = 0 by decide, Nat.add_zero]
    rw [ite_eq_right hlt, Nat.add_zero] at h2
    rw [h2, Nat.mod_eq_of_lt hmodHi]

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

/-- Both checked and wrapping 64-bit addition produce `(lhsVal + rhsVal) % 2 ^ 64`. -/
private theorem binWide_add_val {c : WideBinCtx} (req : WideBinReq c)
    (hop : c.op = .add ∨ c.op = .addW) :
    valNumber c.resultVal = (c.lhsVal + c.rhsVal) % 2 ^ 64 := by
  rcases hop with hOp | hOp
  · exact binWide_res_add req.tyWide (by simpa [hOp] using req.applied)
  · have hApp := req.applied
    rcases req.tyWide with hTy | hTy <;>
      ( simp [hOp, hTy, Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed, Core.BinOp.isSigned,
          Scalar.hasWrap, Scalar.size, Scalar.result] at hApp
        rw [← hApp]
        rfl)

/-- Unpacks the lowered statement and allocator for 64-bit `add` and `addW`. -/
private theorem binWide_add_lower {c : WideBinCtx} (req : WideBinReq c)
    (hop : c.op = .add ∨ c.op = .addW) :
    seqs
          [.bin c.dstLo .add c.lhsLo c.rhsLo, .bin c.alloc.nextSlot .ult (.slot c.dstLo) c.lhsLo,
            .bin c.dstHi .add c.lhsHi c.rhsHi,
            .bin c.dstHi .add (.slot c.dstHi) (.slot c.alloc.nextSlot)] =
        c.code ∧
      { c.alloc with nextSlot := c.alloc.nextSlot + 1 } = c.after := by
  have hL := req.lowered
  rcases hop with hOp | hOp <;>
    · rw [hOp] at hL
      exact Prod.mk.inj (Except.ok.inj hL)

/-- Simulation proof for 64-bit `add` and `addW` lowered by `binWideCode`. -/
public theorem binWide_add_reaches {c : WideBinCtx} (req : WideBinReq c)
    (hop : c.op = .add ∨ c.op = .addW) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have args := req.args
  have hval := binWide_add_val req hop
  have hLow := binWide_add_lower req hop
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
  have halo1 : c.lhsLo.eval s1 = BitVec.ofNat 32 (c.lhsVal % 2 ^ 32) := by
    rw [operand_eval_set_not_mem args.rloNot.alo, args.halo]
  have hahi2 : c.lhsHi.eval s2 = BitVec.ofNat 32 (c.lhsVal / 2 ^ 32) := by
    rw [operand_eval_set_ge args.ahiBelow (Nat.le_refl _), operand_eval_set_not_mem args.rloNot.ahi,
      args.hahi]
  have hbhi2 : c.rhsHi.eval s2 = BitVec.ofNat 32 (c.rhsVal / 2 ^ 32) := by
    rw [operand_eval_set_ge args.bhiBelow (Nat.le_refl _), operand_eval_set_not_mem args.rloNot.bhi,
      args.hbhi]
  have hrloSum :
    s1.slots c.dstLo = BitVec.ofNat 32 ((c.lhsVal % 2 ^ 32 + c.rhsVal % 2 ^ 32) % 2 ^ 32) := by
    simp only [s1, Frame.set_slots, ↓reduceIte, args.halo, args.hblo, Flat.BinOp.eval]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod]
  have hcVal :
    s2.slots carry =
      if (c.lhsVal % 2 ^ 32 + c.rhsVal % 2 ^ 32) % 2 ^ 32 < c.lhsVal % 2 ^ 32 then 1#32
      else 0#32 := by
    simp only [s2, Frame.set_slots, ↓reduceIte, halo1, hrloSum, Flat.BinOp.eval, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (mod_pow32_lt _)]
    split <;> rfl
  have hrLoLt := args.hrlo_lt
  have hrHiLt := args.hrhi_lt
  refine
    binWide_pure_ok
      ⟨hLow.2, hexec, fun d hd => by
        rw [← hLow.1] at hd
        simp [pureWrites, seqs] at hd
        rcases hd with rfl | rfl | rfl <;> omega, ?_, ?_⟩
  · simp only [s4, s3, s2, Frame.set_slots, ↓reduceIte, args.hrNe, show c.dstLo ≠ carry by omega,
      hrloSum, hval, (add_carry_eq c.lhsVal c.rhsVal args.ha args.hb).1]
  · have hs3Rhi :
      s3.slots c.dstHi = BitVec.ofNat 32 ((c.lhsVal / 2 ^ 32 + c.rhsVal / 2 ^ 32) % 2 ^ 32) := by
      simp only [s3, Frame.set_slots, ↓reduceIte, hahi2, hbhi2, Flat.BinOp.eval]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (div_pow32_lt args.ha),
        Nat.mod_eq_of_lt (div_pow32_lt args.hb), Nat.mod_mod]
    simp only [s4, Frame.set_slots, ↓reduceIte, hs3Rhi,
      show s3.slots carry = s2.slots carry by
          simp [s3, Frame.set_slots, show carry ≠ c.dstHi by omega],
      hcVal, hval]
    exact binWide_add_hi_bv args.ha args.hb

/-- Bit-vector high limb of 64-bit subtraction with borrow matches `(a + 2 ^ 64 - b) % 2 ^ 64 / 2 ^ 32`. -/
private theorem binWide_sub_hi_bv {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Flat.BinOp.sub.eval
        (Flat.BinOp.sub.eval (BitVec.ofNat 32 (a / 2 ^ 32)) (BitVec.ofNat 32 (b / 2 ^ 32)))
        (if a % 2 ^ 32 < b % 2 ^ 32 then 1#32 else 0#32) =
      BitVec.ofNat 32 ((a + 2 ^ 64 - b) % 2 ^ 64 / 2 ^ 32) := by
  have h2 := (sub_borrow_eq a b ha hb).2
  have ha2 := div_pow32_lt ha
  have hb2 := div_pow32_lt hb
  have hmodHi : (a + 2 ^ 64 - b) % 2 ^ 64 / 2 ^ 32 < 2 ^ 32 :=
    div_pow32_lt (Nat.mod_lt _ (by decide))
  simp only [Flat.BinOp.eval]
  apply BitVec.eq_of_toNat_eq
  split
  · rename_i hlt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2,
      show (1#32).toNat = 1 by decide]
    rw [ite_eq_left hlt] at h2
    rw [h2, Nat.mod_eq_of_lt hmodHi]
  · rename_i hlt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2,
      show (0#32).toNat = 0 by decide]
    rw [ite_eq_right hlt] at h2
    rw [h2, Nat.mod_eq_of_lt hmodHi]

/-- Simulation proof for 64-bit `sub` and `subW` lowered by `binWideCode`. -/
public theorem binWide_sub_reaches {c : WideBinCtx} (req : WideBinReq c)
    (hop : c.op = .sub ∨ c.op = .subW) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have args := req.args
  have hval : valNumber c.resultVal = (c.lhsVal + 2 ^ 64 - c.rhsVal) % 2 ^ 64 := by
    rcases hop with hOp | hOp
    · exact binWide_res_sub req hOp
    · exact binWide_res_subW req.tyWide (by simpa [hOp] using req.applied)
  have hLow :
    seqs
          [.bin c.alloc.nextSlot .ult c.lhsLo c.rhsLo, .bin c.dstLo .sub c.lhsLo c.rhsLo,
            .bin c.dstHi .sub c.lhsHi c.rhsHi,
            .bin c.dstHi .sub (.slot c.dstHi) (.slot c.alloc.nextSlot)] =
        c.code ∧
      { c.alloc with nextSlot := c.alloc.nextSlot + 1 } = c.after := by
    have hL := req.lowered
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
  have halo1 : c.lhsLo.eval s1 = BitVec.ofNat 32 (c.lhsVal % 2 ^ 32) := by
    rw [operand_eval_set_ge args.aloBelow (Nat.le_refl _), args.halo]
  have hblo1 : c.rhsLo.eval s1 = BitVec.ofNat 32 (c.rhsVal % 2 ^ 32) := by
    rw [operand_eval_set_ge args.bloBelow (Nat.le_refl _), args.hblo]
  have hahi2 : c.lhsHi.eval s2 = BitVec.ofNat 32 (c.lhsVal / 2 ^ 32) := by
    rw [operand_eval_set_not_mem args.rloNot.ahi, operand_eval_set_ge args.ahiBelow (Nat.le_refl _),
      args.hahi]
  have hbhi2 : c.rhsHi.eval s2 = BitVec.ofNat 32 (c.rhsVal / 2 ^ 32) := by
    rw [operand_eval_set_not_mem args.rloNot.bhi, operand_eval_set_ge args.bhiBelow (Nat.le_refl _),
      args.hbhi]
  have hbrwVal : s1.slots brw = if c.lhsVal % 2 ^ 32 < c.rhsVal % 2 ^ 32 then 1#32 else 0#32 := by
    simp only [s1, Frame.set_slots, ↓reduceIte, args.halo, args.hblo, Flat.BinOp.eval,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (mod_pow32_lt _)]
    split <;> rfl
  have hrLoLt := args.hrlo_lt
  have hrHiLt := args.hrhi_lt
  refine
    binWide_pure_ok
      ⟨hLow.2, hexec, fun d hd => by
        rw [← hLow.1] at hd
        simp [pureWrites, seqs] at hd
        rcases hd with rfl | rfl | rfl <;> omega, ?_, ?_⟩
  · simp only [s4, s3, s2, Frame.set_slots, ↓reduceIte, args.hrNe, halo1, hblo1, Flat.BinOp.eval,
      hval]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (mod_pow32_lt _)]
    rw [(sub_borrow_eq c.lhsVal c.rhsVal args.ha args.hb).1]
  · simp only [s4, s3, Frame.set_slots, ↓reduceIte, show brw ≠ c.dstHi by omega, hahi2, hbhi2,
      show s2.slots brw = s1.slots brw by simp [s2, Frame.set_slots, show brw ≠ c.dstLo by omega],
      hbrwVal, hval]
    exact binWide_sub_hi_bv args.ha args.hb

/-- Bit-vector high limb of 64-bit multiplication matches `(a * b) % 2 ^ 64 / 2 ^ 32`. -/
private theorem binWide_mul_hi_bv {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Flat.BinOp.add.eval
        (Flat.BinOp.add.eval
          (Flat.BinOp.mulhu.eval (BitVec.ofNat 32 (a % 2 ^ 32)) (BitVec.ofNat 32 (b % 2 ^ 32)))
          (Flat.BinOp.mul.eval (BitVec.ofNat 32 (a % 2 ^ 32)) (BitVec.ofNat 32 (b / 2 ^ 32))))
        (Flat.BinOp.mul.eval (BitVec.ofNat 32 (a / 2 ^ 32)) (BitVec.ofNat 32 (b % 2 ^ 32))) =
      BitVec.ofNat 32 ((a * b) % 2 ^ 64 / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  have ha1 := mod_pow32_lt a
  have hb1 := mod_pow32_lt b
  have ha2 := div_pow32_lt ha
  have hb2 := div_pow32_lt hb
  simp only [Flat.BinOp.eval, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2,
    Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha1 hb1))]
  rw [← (mul_wide_eq a b).2, Nat.mod_eq_of_lt (mod_pow32_lt _)]

/-- Both checked and wrapping 64-bit multiplication produce `(lhsVal * rhsVal) % 2 ^ 64`. -/
private theorem binWide_mul_val {c : WideBinCtx} (req : WideBinReq c)
    (hop : c.op = .mul ∨ c.op = .mulW) :
    valNumber c.resultVal = (c.lhsVal * c.rhsVal) % 2 ^ 64 := by
  rcases hop with hOp | hOp
  · exact binWide_res_mul req.tyWide (by simpa [hOp] using req.applied)
  · have hApp := req.applied
    rcases req.tyWide with hTy | hTy <;>
      ( simp [hOp, hTy, Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed, Core.BinOp.isSigned,
          Scalar.hasWrap, Scalar.size, Scalar.result] at hApp
        rw [← hApp]
        rfl)

/-- Unpacks the lowered statement and allocator for 64-bit `mul` and `mulW`. -/
private theorem binWide_mul_lower {c : WideBinCtx} (req : WideBinReq c)
    (hop : c.op = .mul ∨ c.op = .mulW) :
    seqs
          [.bin c.dstLo .mul c.lhsLo c.rhsLo, .bin c.alloc.nextSlot .mulhu c.lhsLo c.rhsLo,
            .bin (c.alloc.nextSlot + 1) .mul c.lhsLo c.rhsHi,
            .bin (c.alloc.nextSlot + 2) .mul c.lhsHi c.rhsLo,
            .bin c.dstHi .add (.slot c.alloc.nextSlot) (.slot (c.alloc.nextSlot + 1)),
            .bin c.dstHi .add (.slot c.dstHi) (.slot (c.alloc.nextSlot + 2))] =
        c.code ∧
      { c.alloc with nextSlot := c.alloc.nextSlot + 3 } = c.after := by
  have hL := req.lowered
  rcases hop with hOp | hOp <;>
    · rw [hOp] at hL
      exact Prod.mk.inj (Except.ok.inj hL)

/-- Low 32-bit word of a 64-bit product matches the product of the low 32-bit limbs. -/
private theorem binWide_mul_lo_bv (a b : Nat) :
    Flat.BinOp.mul.eval (BitVec.ofNat 32 (a % 2 ^ 32)) (BitVec.ofNat 32 (b % 2 ^ 32)) =
      BitVec.ofNat 32 ((a * b) % 2 ^ 64 % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Flat.BinOp.eval, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (mod_pow32_lt _)]
  rw [(mul_wide_eq a b).1]

/-- Simulation proof for 64-bit `mul` and `mulW` lowered by `binWideCode`. -/
public theorem binWide_mul_reaches {c : WideBinCtx} (req : WideBinReq c)
    (hop : c.op = .mul ∨ c.op = .mulW) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have args := req.args
  have hval := binWide_mul_val req hop
  have hLow := binWide_mul_lower req hop
  let p0 := c.alloc.nextSlot
  let p1 := c.alloc.nextSlot + 1
  let p2 := c.alloc.nextSlot + 2
  let s1 :=
    c.startState.frame.set c.dstLo
      (Flat.BinOp.mul.eval (c.lhsLo.eval c.startState.frame) (c.rhsLo.eval c.startState.frame))
  let s2 := s1.set p0 (Flat.BinOp.mulhu.eval (c.lhsLo.eval s1) (c.rhsLo.eval s1))
  let s3 := s2.set p1 (Flat.BinOp.mul.eval (c.lhsLo.eval s2) (c.rhsHi.eval s2))
  let s4 := s3.set p2 (Flat.BinOp.mul.eval (c.lhsHi.eval s3) (c.rhsLo.eval s3))
  let s5 := s4.set c.dstHi (Flat.BinOp.add.eval (s4.slots p0) (s4.slots p1))
  let s6 := s5.set c.dstHi (Flat.BinOp.add.eval (s5.slots c.dstHi) (s5.slots p2))
  have hexec : execPure c.startState.frame c.code = some s6 := by
    rw [← hLow.1]
    simp only [execPure, seqs, Option.bind_some]
    rfl
  have halo1 : c.lhsLo.eval s1 = BitVec.ofNat 32 (c.lhsVal % 2 ^ 32) := by
    rw [operand_eval_set_not_mem args.rloNot.alo, args.halo]
  have hblo1 : c.rhsLo.eval s1 = BitVec.ofNat 32 (c.rhsVal % 2 ^ 32) := by
    rw [operand_eval_set_not_mem args.rloNot.blo, args.hblo]
  have halo2 : c.lhsLo.eval s2 = BitVec.ofNat 32 (c.lhsVal % 2 ^ 32) := by
    rw [operand_eval_set_ge args.aloBelow (Nat.le_refl _), halo1]
  have hbhi2 : c.rhsHi.eval s2 = BitVec.ofNat 32 (c.rhsVal / 2 ^ 32) := by
    rw [operand_eval_set_ge args.bhiBelow (Nat.le_refl _), operand_eval_set_not_mem args.rloNot.bhi,
      args.hbhi]
  have hahi3 : c.lhsHi.eval s3 = BitVec.ofNat 32 (c.lhsVal / 2 ^ 32) := by
    rw [operand_eval_set_ge args.ahiBelow (by omega),
      operand_eval_set_ge args.ahiBelow (Nat.le_refl _), operand_eval_set_not_mem args.rloNot.ahi,
      args.hahi]
  have hblo3 : c.rhsLo.eval s3 = BitVec.ofNat 32 (c.rhsVal % 2 ^ 32) := by
    rw [operand_eval_set_ge args.bloBelow (by omega),
      operand_eval_set_ge args.bloBelow (Nat.le_refl _), hblo1]
  have hrLoLt := args.hrlo_lt
  have hrHiLt := args.hrhi_lt
  refine
    binWide_pure_ok
      ⟨hLow.2, hexec, fun d hd => by
        rw [← hLow.1] at hd
        simp [pureWrites, seqs] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega, ?_, ?_⟩
  · simp only [s6, s5, s4, s3, s2, s1, Frame.set_slots, ↓reduceIte, args.hrNe,
      show c.dstLo ≠ p0 by omega, show c.dstLo ≠ p1 by omega, show c.dstLo ≠ p2 by omega, args.halo,
      args.hblo, hval]
    exact binWide_mul_lo_bv c.lhsVal c.rhsVal
  · have hs4P0 : s4.slots p0 = Flat.BinOp.mulhu.eval (c.lhsLo.eval s1) (c.rhsLo.eval s1) := by
      simp [s4, s3, s2, Frame.set_slots, show p0 ≠ p2 by omega, show p0 ≠ p1 by omega]
    have hs4P1 : s4.slots p1 = Flat.BinOp.mul.eval (c.lhsLo.eval s2) (c.rhsHi.eval s2) := by
      simp [s4, s3, Frame.set_slots, show p1 ≠ p2 by omega]
    have hs5P2 : s5.slots p2 = Flat.BinOp.mul.eval (c.lhsHi.eval s3) (c.rhsLo.eval s3) := by
      simp [s5, s4, Frame.set_slots, show p2 ≠ c.dstHi by omega]
    dsimp only [s6]
    rw [Frame.set_slots, ite_eq_left rfl, hs5P2]
    dsimp only [s5]
    rw [Frame.set_slots, ite_eq_left rfl, hs4P0, hs4P1, halo1, hblo1, halo2, hbhi2, hahi3, hblo3,
      hval]
    exact binWide_mul_hi_bv args.ha args.hb

/-- Evaluates one 32-bit `add` instruction inside `mulHi` carry propagation. -/
private theorem mulHi_step_add {f : Flat.Frame 32} {t a b av bv : Nat}
    (ha : f.slots a = BitVec.ofNat 32 av) (hb : f.slots b = BitVec.ofNat 32 bv) (hav : av < 2 ^ 32)
    (hbv : bv < 2 ^ 32) :
    (f.set t (Flat.BinOp.add.eval (f.slots a) (f.slots b))).slots t =
      BitVec.ofNat 32 ((av + bv) % 2 ^ 32) := by
  simp only [Frame.set_slots, ↓reduceIte, ha, hb, Flat.BinOp.eval]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hav, Nat.mod_eq_of_lt hbv,
    Nat.mod_eq_of_lt (mod_pow32_lt _)]

/-- Evaluates one 32-bit `ult` carry-detection instruction inside `mulHi`. -/
private theorem mulHi_step_ult {f : Flat.Frame 32} {t a b av bv : Nat}
    (ha : f.slots a = BitVec.ofNat 32 av) (hb : f.slots b = BitVec.ofNat 32 bv) (hav : av < 2 ^ 32)
    (hbv : bv < 2 ^ 32) :
    (f.set t (Flat.BinOp.ult.eval (f.slots a) (f.slots b))).slots t =
      BitVec.ofNat 32 (if av < bv then 1 else 0) := by
  simp only [Frame.set_slots, ↓reduceIte, ha, hb, Flat.BinOp.eval, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hav, Nat.mod_eq_of_lt hbv]
  split <;> rfl

/-- Stage 1 of `binWide_mulHi_reaches`: all seven 32-bit partial products. -/
private def mulHiCode1 (c : WideBinCtx) : Flat.Stmt :=
  seqs
    [.bin c.alloc.nextSlot .mulhu c.lhsLo c.rhsLo, .bin (c.alloc.nextSlot + 1) .mul c.lhsLo c.rhsHi,
      .bin (c.alloc.nextSlot + 2) .mulhu c.lhsLo c.rhsHi,
      .bin (c.alloc.nextSlot + 3) .mul c.lhsHi c.rhsLo,
      .bin (c.alloc.nextSlot + 4) .mulhu c.lhsHi c.rhsLo,
      .bin (c.alloc.nextSlot + 5) .mul c.lhsHi c.rhsHi,
      .bin (c.alloc.nextSlot + 6) .mulhu c.lhsHi c.rhsHi]

/-- Stage 2 of `binWide_mulHi_reaches`: middle column sums, carries, and first high sum. -/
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
        (.slot (c.alloc.nextSlot + 2))]

/-- Stage 3 of `binWide_mulHi_reaches`: final high limbs written into `(dstLo, dstHi)`. -/
private def mulHiCode3 (c : WideBinCtx) : Flat.Stmt :=
  seqs
    [.bin (c.alloc.nextSlot + 14) .add (.slot (c.alloc.nextSlot + 12))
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
private structure MulHiStage1Out (c : WideBinCtx) (f7 : Flat.Frame 32) : Prop where
  /-- stage 1 pure execution yields `f7` -/
  exec : execPure c.startState.frame (mulHiCode1 c) = some f7
  /-- `p00h` slot value -/
  p00h : f7.slots c.alloc.nextSlot = BitVec.ofNat 32 (mulHiLimbsOf c.lhsVal c.rhsVal).p00h
  /-- `p01l` slot value -/
  p01l : f7.slots (c.alloc.nextSlot + 1) = BitVec.ofNat 32 (mulHiLimbsOf c.lhsVal c.rhsVal).p01l
  /-- `p01h` slot value -/
  p01h : f7.slots (c.alloc.nextSlot + 2) = BitVec.ofNat 32 (mulHiLimbsOf c.lhsVal c.rhsVal).p01h
  /-- `p10l` slot value -/
  p10l : f7.slots (c.alloc.nextSlot + 3) = BitVec.ofNat 32 (mulHiLimbsOf c.lhsVal c.rhsVal).p10l
  /-- `p10h` slot value -/
  p10h : f7.slots (c.alloc.nextSlot + 4) = BitVec.ofNat 32 (mulHiLimbsOf c.lhsVal c.rhsVal).p10h
  /-- `p11l` slot value -/
  p11l : f7.slots (c.alloc.nextSlot + 5) = BitVec.ofNat 32 (mulHiLimbsOf c.lhsVal c.rhsVal).p11l
  /-- `p11h` slot value -/
  p11h : f7.slots (c.alloc.nextSlot + 6) = BitVec.ofNat 32 (mulHiLimbsOf c.lhsVal c.rhsVal).p11h

/-- Operand evaluation witness for a 32-bit limb. Proof-only evidence. -/
private structure LimbEval (f : Flat.Frame 32) (op : Flat.Operand) (v : Nat) : Prop where
  /-- operand evaluates to `BitVec.ofNat 32 v` -/
  evalEq : op.eval f = BitVec.ofNat 32 v
  /-- limb value fits in 32 bits -/
  lt32 : v < 2 ^ 32

/-- Evaluates one low 32-bit partial product instruction inside `mulHi`. -/
private theorem mulHi_step_mul {f : Flat.Frame 32} {t av bv : Nat} {opA opB : Flat.Operand}
    (ha : LimbEval f opA av) (hb : LimbEval f opB bv) :
    (f.set t (Flat.BinOp.mul.eval (opA.eval f) (opB.eval f))).slots t =
      BitVec.ofNat 32 ((av * bv) % 2 ^ 32) := by
  simp only [Frame.set_slots, ↓reduceIte, ha.evalEq, hb.evalEq, Flat.BinOp.eval]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha.lt32, Nat.mod_eq_of_lt hb.lt32]

/-- Evaluates one high 32-bit partial product instruction inside `mulHi`. -/
private theorem mulHi_step_mulhu {f : Flat.Frame 32} {t av bv : Nat} {opA opB : Flat.Operand}
    (ha : LimbEval f opA av) (hb : LimbEval f opB bv) :
    (f.set t (Flat.BinOp.mulhu.eval (opA.eval f) (opB.eval f))).slots t =
      BitVec.ofNat 32 (av * bv / 2 ^ 32) := by
  simp only [Frame.set_slots, ↓reduceIte, ha.evalEq, hb.evalEq, Flat.BinOp.eval]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha.lt32, Nat.mod_eq_of_lt hb.lt32]

/-- Weakens an upper bound on operand slots by adding `k`. -/
private theorem below_add {op : Flat.Operand} {base k : Nat} (h : ∀ m ∈ operandSlots op, m < base) :
    ∀ m ∈ operandSlots op, m < base + k := fun m hm =>
  Nat.lt_of_lt_of_le (h m hm) (Nat.le_add_right _ _)

/-- Writing a slot strictly above all operand slots preserves `LimbEval`. -/
private theorem LimbEval.set_lt {f : Flat.Frame 32} {op : Flat.Operand} {v dst : Nat} {w : Word 32}
    (h : LimbEval f op v) (hLt : ∀ m ∈ operandSlots op, m < dst) : LimbEval (f.set dst w) op v :=
  ⟨by rw [operand_eval_set_ge hLt (Nat.le_refl _), h.evalEq], h.lt32⟩

/-- Computes all seven 32-bit partial products in Stage 1 of `binWide_mulHi_reaches`. -/
private theorem mulHi_stage1 {c : WideBinCtx} (req : WideBinReq c) : ∃ f7, MulHiStage1Out c f7 := by
  have args := req.args
  let n := c.alloc.nextSlot
  let f1 :=
    c.startState.frame.set n
      (Flat.BinOp.mulhu.eval (c.lhsLo.eval c.startState.frame) (c.rhsLo.eval c.startState.frame))
  let f2 := f1.set (n + 1) (Flat.BinOp.mul.eval (c.lhsLo.eval f1) (c.rhsHi.eval f1))
  let f3 := f2.set (n + 2) (Flat.BinOp.mulhu.eval (c.lhsLo.eval f2) (c.rhsHi.eval f2))
  let f4 := f3.set (n + 3) (Flat.BinOp.mul.eval (c.lhsHi.eval f3) (c.rhsLo.eval f3))
  let f5 := f4.set (n + 4) (Flat.BinOp.mulhu.eval (c.lhsHi.eval f4) (c.rhsLo.eval f4))
  let f6 := f5.set (n + 5) (Flat.BinOp.mul.eval (c.lhsHi.eval f5) (c.rhsHi.eval f5))
  let f7 := f6.set (n + 6) (Flat.BinOp.mulhu.eval (c.lhsHi.eval f6) (c.rhsHi.eval f6))
  have halo0 : LimbEval c.startState.frame c.lhsLo (c.lhsVal % 2 ^ 32) :=
    ⟨args.halo, mod_pow32_lt _⟩
  have hahi0 : LimbEval c.startState.frame c.lhsHi (c.lhsVal / 2 ^ 32) :=
    ⟨args.hahi, div_pow32_lt args.ha⟩
  have hblo0 : LimbEval c.startState.frame c.rhsLo (c.rhsVal % 2 ^ 32) :=
    ⟨args.hblo, mod_pow32_lt _⟩
  have hbhi0 : LimbEval c.startState.frame c.rhsHi (c.rhsVal / 2 ^ 32) :=
    ⟨args.hbhi, div_pow32_lt args.hb⟩
  have halo1 : LimbEval f1 _ _ := halo0.set_lt args.aloBelow
  have hbhi1 : LimbEval f1 _ _ := hbhi0.set_lt args.bhiBelow
  have halo2 : LimbEval f2 _ _ := halo1.set_lt (below_add args.aloBelow)
  have hbhi2 : LimbEval f2 _ _ := hbhi1.set_lt (below_add args.bhiBelow)
  have hahi3 : LimbEval f3 _ _ :=
    ((hahi0.set_lt args.ahiBelow).set_lt (below_add args.ahiBelow)).set_lt (below_add args.ahiBelow)
  have hblo3 : LimbEval f3 _ _ :=
    ((hblo0.set_lt args.bloBelow).set_lt (below_add args.bloBelow)).set_lt (below_add args.bloBelow)
  have hahi4 : LimbEval f4 _ _ := hahi3.set_lt (below_add args.ahiBelow)
  have hblo4 : LimbEval f4 _ _ := hblo3.set_lt (below_add args.bloBelow)
  have hahi5 : LimbEval f5 _ _ := hahi4.set_lt (below_add args.ahiBelow)
  have hbhi5 : LimbEval f5 _ _ :=
    ((hbhi2.set_lt (below_add args.bhiBelow)).set_lt (below_add args.bhiBelow)).set_lt
      (below_add args.bhiBelow)
  have hahi6 : LimbEval f6 _ _ := hahi5.set_lt (below_add args.ahiBelow)
  have hbhi6 : LimbEval f6 _ _ := hbhi5.set_lt (below_add args.bhiBelow)
  have hex1 : execPure c.startState.frame (mulHiCode1 c) = some f7 := by
    simp only [mulHiCode1, execPure, seqs, Option.bind_some]
    rfl
  refine ⟨f7, hex1, ?_, ?_, ?_, ?_, ?_, ?_, mulHi_step_mulhu hahi6 hbhi6⟩
  · exact
      (by simp [f7, f6, f5, f4, f3, f2, n, Frame.set_slots] : f7.slots n = f1.slots n).trans
        (mulHi_step_mulhu halo0 hblo0)
  · exact
      (by simp [f7, f6, f5, f4, f3, n, Frame.set_slots] : f7.slots (n + 1) = f2.slots (n + 1)).trans
        (mulHi_step_mul halo1 hbhi1)
  · exact
      (by simp [f7, f6, f5, f4, n, Frame.set_slots] : f7.slots (n + 2) = f3.slots (n + 2)).trans
        (mulHi_step_mulhu halo2 hbhi2)
  · exact
      (by simp [f7, f6, f5, n, Frame.set_slots] : f7.slots (n + 3) = f4.slots (n + 3)).trans
        (mulHi_step_mul hahi3 hblo3)
  · exact
      (by simp [f7, f6, n, Frame.set_slots] : f7.slots (n + 4) = f5.slots (n + 4)).trans
        (mulHi_step_mulhu hahi4 hblo4)
  · exact
      (by simp [f7, n, Frame.set_slots] : f7.slots (n + 5) = f6.slots (n + 5)).trans
        (mulHi_step_mul hahi5 hbhi5)

/-- Postcondition after Stage 2 of `binWide_mulHi_reaches`. This is proof-only evidence. -/
private structure MulHiStage2Out (c : WideBinCtx) (f7 f14 : Flat.Frame 32) : Prop where
  /-- stage 2 pure execution yields `f14` -/
  exec : execPure f7 (mulHiCode2 c) = some f14
  /-- `cmid` slot value -/
  cmid :
    f14.slots (c.alloc.nextSlot + 11) = BitVec.ofNat 32 (mulHiLimbsOf c.lhsVal c.rhsVal).carryMid
  /-- `t1` slot value -/
  t1 :
    f14.slots (c.alloc.nextSlot + 12) =
      BitVec.ofNat 32
        (((mulHiLimbsOf c.lhsVal c.rhsVal).p01h + (mulHiLimbsOf c.lhsVal c.rhsVal).p10h) % 2 ^ 32)
  /-- `d1` slot value -/
  d1 : f14.slots (c.alloc.nextSlot + 13) = BitVec.ofNat 32 (mulHiLimbsOf c.lhsVal c.rhsVal).carryHi1
  /-- `p11l` preserved -/
  p11l : f14.slots (c.alloc.nextSlot + 5) = BitVec.ofNat 32 (mulHiLimbsOf c.lhsVal c.rhsVal).p11l
  /-- `p11h` preserved -/
  p11h : f14.slots (c.alloc.nextSlot + 6) = BitVec.ofNat 32 (mulHiLimbsOf c.lhsVal c.rhsVal).p11h

/-- A 0-or-1 indicator always fits in 32 bits. -/
private theorem ite_one_zero_lt {p : Prop} [Decidable p] : (if p then 1 else 0) < 2 ^ 32 := by
  split <;> decide

/-- Updating a distinct slot preserves another slot's value. -/
private theorem set_slots_pres {f : Flat.Frame 32} {s t : Nat} {v w : Word 32} (hne : t ≠ s)
    (h : f.slots t = w) : (f.set s v).slots t = w := by simp [Frame.set_slots, hne, h]

/-- Accumulates the middle-column partial products and carries in Stage 2 of `mulHi`. -/
private theorem mulHi_stage2 {c : WideBinCtx} {f7 : Flat.Frame 32} (req : WideBinReq c)
    (st1 : MulHiStage1Out c f7) : ∃ f14, MulHiStage2Out c f7 f14 := by
  have args := req.args
  have ha1 := mod_pow32_lt c.lhsVal
  have hb1 := mod_pow32_lt c.rhsVal
  have ha2 := div_pow32_lt args.ha
  have hb2 := div_pow32_lt args.hb
  let n := c.alloc.nextSlot
  let m := mulHiLimbsOf c.lhsVal c.rhsVal
  let f8 := f7.set (n + 7) (Flat.BinOp.add.eval (f7.slots n) (f7.slots (n + 1)))
  let f9 := f8.set (n + 8) (Flat.BinOp.ult.eval (f8.slots (n + 7)) (f8.slots n))
  let f10 := f9.set (n + 9) (Flat.BinOp.add.eval (f9.slots (n + 7)) (f9.slots (n + 3)))
  let f11 := f10.set (n + 10) (Flat.BinOp.ult.eval (f10.slots (n + 9)) (f10.slots (n + 7)))
  let f12 := f11.set (n + 11) (Flat.BinOp.add.eval (f11.slots (n + 8)) (f11.slots (n + 10)))
  let f13 := f12.set (n + 12) (Flat.BinOp.add.eval (f12.slots (n + 2)) (f12.slots (n + 4)))
  let f14 := f13.set (n + 13) (Flat.BinOp.ult.eval (f13.slots (n + 12)) (f13.slots (n + 2)))
  have hp00hLt : m.p00h < 2 ^ 32 := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha1 hb1)
  have hp01hLt : m.p01h < 2 ^ 32 := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha1 hb2)
  have hp10hLt : m.p10h < 2 ^ 32 := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha2 hb1)
  have hf8 : f8.slots (n + 7) = BitVec.ofNat 32 ((m.p00h + m.p01l) % 2 ^ 32) :=
    mulHi_step_add st1.p00h st1.p01l hp00hLt (mod_pow32_lt _)
  have hf9 : f9.slots (n + 8) = BitVec.ofNat 32 m.carryMid1 :=
    mulHi_step_ult hf8 (set_slots_pres (by omega) st1.p00h) (mod_pow32_lt _) hp00hLt
  have hf9S1 : f9.slots (n + 7) = BitVec.ofNat 32 ((m.p00h + m.p01l) % 2 ^ 32) :=
    set_slots_pres (by omega) hf8
  have hf9P10 : f9.slots (n + 3) = BitVec.ofNat 32 m.p10l :=
    set_slots_pres (by omega) (set_slots_pres (by omega) st1.p10l)
  have hf10 : f10.slots (n + 9) = BitVec.ofNat 32 m.sumMid :=
    mulHi_step_add hf9S1 hf9P10 (mod_pow32_lt _) (mod_pow32_lt _)
  have hf11 : f11.slots (n + 10) = BitVec.ofNat 32 m.carryMid2 :=
    mulHi_step_ult hf10 (set_slots_pres (by omega) hf9S1) (mod_pow32_lt _) (mod_pow32_lt _)
  have hf11C1 : f11.slots (n + 8) = BitVec.ofNat 32 m.carryMid1 :=
    set_slots_pres (by omega) (set_slots_pres (by omega) hf9)
  have hf12 : f12.slots (n + 11) = BitVec.ofNat 32 m.carryMid :=
    mulHi_step_add hf11C1 hf11 ite_one_zero_lt ite_one_zero_lt
  have hf12P01h : f12.slots (n + 2) = BitVec.ofNat 32 m.p01h :=
    set_slots_pres (by omega)
      (set_slots_pres (by omega)
        (set_slots_pres (by omega)
          (set_slots_pres (by omega) (set_slots_pres (by omega) st1.p01h))))
  have hf12P10h : f12.slots (n + 4) = BitVec.ofNat 32 m.p10h :=
    set_slots_pres (by omega)
      (set_slots_pres (by omega)
        (set_slots_pres (by omega)
          (set_slots_pres (by omega) (set_slots_pres (by omega) st1.p10h))))
  have hf13 : f13.slots (n + 12) = BitVec.ofNat 32 ((m.p01h + m.p10h) % 2 ^ 32) :=
    mulHi_step_add hf12P01h hf12P10h hp01hLt hp10hLt
  have hf14 : f14.slots (n + 13) = BitVec.ofNat 32 m.carryHi1 :=
    mulHi_step_ult hf13 (set_slots_pres (by omega) hf12P01h) (mod_pow32_lt _) hp01hLt
  have hex2 : execPure f7 (mulHiCode2 c) = some f14 := by
    simp only [mulHiCode2, execPure, seqs, Option.bind_some]
    rfl
  refine
    ⟨f14, hex2, set_slots_pres (by omega) (set_slots_pres (by omega) hf12),
      set_slots_pres (by omega) hf13, hf14,
      (execPure_slots hex2 (by simp [mulHiCode2, pureWrites, seqs])).trans st1.p11l,
      (execPure_slots hex2 (by simp [mulHiCode2, pureWrites, seqs])).trans st1.p11h⟩

/-- Postcondition after Stage 3 of `binWide_mulHi_reaches`. This is proof-only evidence. -/
private structure MulHiStage3Out (c : WideBinCtx) (f14 f21 : Flat.Frame 32) : Prop where
  /-- stage 3 pure execution yields `f21` -/
  exec : execPure f14 (mulHiCode3 c) = some f21
  /-- low destination slot holds `(a * b / 2 ^ 64) % 2 ^ 32` -/
  loVal : f21.slots c.dstLo = BitVec.ofNat 32 ((c.lhsVal * c.rhsVal / 2 ^ 64) % 2 ^ 32)
  /-- high destination slot holds `(a * b / 2 ^ 64) / 2 ^ 32` -/
  hiVal : f21.slots c.dstHi = BitVec.ofNat 32 ((c.lhsVal * c.rhsVal / 2 ^ 64) / 2 ^ 32)

/-- Accumulates the upper 64-bit limbs and final carries in Stage 3 of `mulHi`. -/
private theorem mulHi_stage3 {c : WideBinCtx} {f7 f14 : Flat.Frame 32} (req : WideBinReq c)
    (st2 : MulHiStage2Out c f7 f14) : ∃ f21, MulHiStage3Out c f14 f21 := by
  have args := req.args
  have ha2 := div_pow32_lt args.ha
  have hb2 := div_pow32_lt args.hb
  have hrLoLt := args.hrlo_lt
  let n := c.alloc.nextSlot
  let m := mulHiLimbsOf c.lhsVal c.rhsVal
  let f15 := f14.set (n + 14) (Flat.BinOp.add.eval (f14.slots (n + 12)) (f14.slots (n + 5)))
  let f16 := f15.set (n + 15) (Flat.BinOp.ult.eval (f15.slots (n + 14)) (f15.slots (n + 12)))
  let f17 := f16.set c.dstLo (Flat.BinOp.add.eval (f16.slots (n + 14)) (f16.slots (n + 11)))
  let f18 := f17.set (n + 16) (Flat.BinOp.ult.eval (f17.slots c.dstLo) (f17.slots (n + 14)))
  let f19 := f18.set (n + 17) (Flat.BinOp.add.eval (f18.slots (n + 13)) (f18.slots (n + 15)))
  let f20 := f19.set (n + 17) (Flat.BinOp.add.eval (f19.slots (n + 17)) (f19.slots (n + 16)))
  let f21 := f20.set c.dstHi (Flat.BinOp.add.eval (f20.slots (n + 6)) (f20.slots (n + 17)))
  have hf15 :
    f15.slots (n + 14) = BitVec.ofNat 32 (((m.p01h + m.p10h) % 2 ^ 32 + m.p11l) % 2 ^ 32) :=
    mulHi_step_add st2.t1 st2.p11l (mod_pow32_lt _) (mod_pow32_lt _)
  have hf16 : f16.slots (n + 15) = BitVec.ofNat 32 m.carryHi2 :=
    mulHi_step_ult hf15 (set_slots_pres (by omega) st2.t1) (mod_pow32_lt _) (mod_pow32_lt _)
  have hf16T2 :
    f16.slots (n + 14) = BitVec.ofNat 32 (((m.p01h + m.p10h) % 2 ^ 32 + m.p11l) % 2 ^ 32) :=
    set_slots_pres (by omega) hf15
  have hf16Cmid : f16.slots (n + 11) = BitVec.ofNat 32 m.carryMid :=
    set_slots_pres (by omega) (set_slots_pres (by omega) st2.cmid)
  have hf17 : f17.slots c.dstLo = BitVec.ofNat 32 m.resLo :=
    mulHi_step_add hf16T2 hf16Cmid (mod_pow32_lt _) (mod_pow32_lt _)
  have hf18 : f18.slots (n + 16) = BitVec.ofNat 32 m.carryHi3 :=
    mulHi_step_ult hf17 (set_slots_pres (by omega) hf16T2) (mod_pow32_lt _) (mod_pow32_lt _)
  have hf18D1 : f18.slots (n + 13) = BitVec.ofNat 32 m.carryHi1 :=
    set_slots_pres (by omega)
      (set_slots_pres (by omega) (set_slots_pres (by omega) (set_slots_pres (by omega) st2.d1)))
  have hf18D2 : f18.slots (n + 15) = BitVec.ofNat 32 m.carryHi2 :=
    set_slots_pres (by omega) (set_slots_pres (by omega) hf16)
  have hf19 : f19.slots (n + 17) = BitVec.ofNat 32 ((m.carryHi1 + m.carryHi2) % 2 ^ 32) :=
    mulHi_step_add hf18D1 hf18D2 ite_one_zero_lt ite_one_zero_lt
  have hf20 : f20.slots (n + 17) = BitVec.ofNat 32 m.carryHi :=
    mulHi_step_add hf19 (set_slots_pres (by omega) hf18) (mod_pow32_lt _) ite_one_zero_lt
  have hmulHi := mulHi_wide_eq c.lhsVal c.rhsVal args.ha args.hb
  have hex3 : execPure f14 (mulHiCode3 c) = some f21 := by
    simp only [mulHiCode3, execPure, seqs, Option.bind_some]
    rfl
  refine ⟨f21, hex3, ?_, ?_⟩
  · have hrlo' : f21.slots c.dstLo = BitVec.ofNat 32 m.resLo :=
      set_slots_pres args.hrNe
        (set_slots_pres (by omega) (set_slots_pres (by omega) (set_slots_pres (by omega) hf17)))
    rw [hrlo', hmulHi.1]
  · have hp11h' : f20.slots (n + 6) = BitVec.ofNat 32 m.p11h :=
      set_slots_pres (by omega)
        (set_slots_pres (by omega)
          (set_slots_pres (by omega)
            (set_slots_pres (by omega)
              (set_slots_pres (by omega) (set_slots_pres (by omega) st2.p11h)))))
    have hp11hLt : m.p11h < 2 ^ 32 := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha2 hb2)
    have hchiLt : m.carryHi < 2 ^ 32 := mod_pow32_lt _
    have hdivLt : c.lhsVal * c.rhsVal / 2 ^ 64 / 2 ^ 32 < 2 ^ 32 :=
      div_pow32_lt (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' args.ha args.hb))
    simp only [f21, Frame.set_slots, ↓reduceIte, hp11h', hf20, Flat.BinOp.eval]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp11hLt,
      Nat.mod_eq_of_lt hchiLt, Nat.mod_eq_of_lt hdivLt]
    exact hmulHi.2

/-- Simulation proof for 64-bit unsigned `mulHi` lowered by `binWideCode`. -/
public theorem binWide_mulHi_reaches {c : WideBinCtx} (req : WideBinReq c) (hop : c.op = .mulHi) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have hval : valNumber c.resultVal = c.lhsVal * c.rhsVal / 2 ^ 64 := by
    have hApp := req.applied
    rcases req.tyWide with hTy | hTy
    · simp [hop, hTy, Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed, Core.BinOp.isSigned,
        Scalar.size, Scalar.result] at hApp
      rw [← hApp]
      rfl
    · simp [hop, hTy, Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed, Core.BinOp.isSigned,
        Scalar.result] at hApp
  have hL := req.lowered
  rw [hop] at hL
  obtain ⟨hcode, hafter⟩ := Prod.mk.inj (Except.ok.inj hL)
  obtain ⟨f7, st1⟩ := mulHi_stage1 req
  obtain ⟨f14, st2⟩ := mulHi_stage2 req st1
  obtain ⟨f21, st3⟩ := mulHi_stage3 req st2
  have hreach123 :=
    Reaches.seqs_append (Reaches.of_execPure (ctx := c.flatCtx) (st := c.startState) st1.exec)
      (Reaches.seqs_append
        (Reaches.of_execPure (ctx := c.flatCtx) (st := { c.startState with frame := f7 }) st2.exec)
        (Reaches.of_execPure (ctx := c.flatCtx) (st := { c.startState with frame := f14 })
          st3.exec))
  have hreach : Reaches c.flatCtx c.code c.startState { c.startState with frame := f21 } := by
    rw [← hcode]
    exact hreach123
  have hpres :
    ∀ k < c.alloc.nextSlot,
      k ≠ c.dstLo → k ≠ c.dstHi → f21.slots k = c.startState.frame.slots k := by
    intro k hk h1 h2
    have hk1 : k ∉ pureWrites (mulHiCode1 c) := by
      simp [mulHiCode1, pureWrites, seqs]
      omega
    have hk2 : k ∉ pureWrites (mulHiCode2 c) := by
      simp [mulHiCode2, pureWrites, seqs]
      omega
    have hk3 : k ∉ pureWrites (mulHiCode3 c) := by
      simp [mulHiCode3, pureWrites, seqs, h1, h2]
      omega
    exact
      (execPure_slots st3.exec hk3).trans
        ((execPure_slots st2.exec hk2).trans (execPure_slots st1.exec hk1))
  exact
    ⟨{ c.startState with frame := f21 }, by
      rw [← hafter]
      dsimp only
      omega, by
      rw [← hafter]
      exact Nat.le_refl _, hreach, hpres,
      (execPure_dataAddr st3.exec).trans
        ((execPure_dataAddr st2.exec).trans (execPure_dataAddr st1.exec)),
      rfl, rfl, by
      rw [show c.after.work = c.alloc.work by rw [← hafter], Nat.sub_self, Nat.add_zero], by
      rw [hval]
      exact st3.loVal, by
      rw [hval]
      exact st3.hiVal⟩

/-- Specification of a 2-limb bitwise operation lowered word-by-word. This mixes data and proofs. -/
private structure BitwiseOpSpec (c : WideBinCtx) where
  /-- Flat 32-bit bitwise operator -/
  flatOp : Flat.BinOp
  /-- corresponding natural-number bitwise operation -/
  natOp : Nat → Nat → Nat
  /-- `binWideCode` emits the two-instruction word-by-word sequence -/
  codeEq :
    binWideCode c.op c.scalarTy c.dstLo c.dstHi c.lhsLo c.lhsHi c.rhsLo c.rhsHi c.alloc =
      .ok (seqs [.bin c.dstLo flatOp c.lhsLo c.rhsLo, .bin c.dstHi flatOp c.lhsHi c.rhsHi], c.alloc)
  /-- expected Core result value equals `natOp lhsVal rhsVal` -/
  valEq : valNumber c.resultVal = natOp c.lhsVal c.rhsVal
  /-- `flatOp.eval` matches `natOp` on `BitVec.toNat` -/
  evalEq : ∀ x y : BitVec 32, (flatOp.eval x y).toNat = natOp x.toNat y.toNat
  /-- `natOp` preserves power-of-two bounds -/
  ltPow : ∀ {n x y}, x < 2 ^ n → y < 2 ^ n → natOp x y < 2 ^ n
  /-- low 32 bits agree bit-by-bit -/
  testLo :
    ∀ k < 32,
      (natOp (c.lhsVal % 2 ^ 32) (c.rhsVal % 2 ^ 32)).testBit k =
        (natOp c.lhsVal c.rhsVal).testBit k
  /-- high 32 bits agree bit-by-bit -/
  testHi :
    ∀ k < 32,
      (natOp (c.lhsVal / 2 ^ 32) (c.rhsVal / 2 ^ 32)).testBit k =
        (natOp c.lhsVal c.rhsVal / 2 ^ 32).testBit k

/-- Shared simulation proof for 64-bit bitwise operations lowered word-by-word. -/
private theorem binWide_bitwise_reaches {c : WideBinCtx} (req : WideBinReq c)
    (spec : BitwiseOpSpec c) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have args := req.args
  have hL := req.lowered
  rw [spec.codeEq] at hL
  obtain ⟨hcode, hafter⟩ := Prod.mk.inj (Except.ok.inj hL)
  let s1 :=
    c.startState.frame.set c.dstLo
      (spec.flatOp.eval (c.lhsLo.eval c.startState.frame) (c.rhsLo.eval c.startState.frame))
  let s2 := s1.set c.dstHi (spec.flatOp.eval (c.lhsHi.eval s1) (c.rhsHi.eval s1))
  have hexec : execPure c.startState.frame c.code = some s2 := by
    rw [← hcode]
    simp only [execPure, seqs, Option.bind_some]
    rfl
  have hahi1 : c.lhsHi.eval s1 = BitVec.ofNat 32 (c.lhsVal / 2 ^ 32) := by
    rw [binWide_hop_eval (hop := ⟨c.alloc, c.dstLo, c.dstHi, c.lhsHi, c.startState.frame, s1⟩)
        args.ahiBelow ⟨args.rloNot.ahi, args.rhiNot.ahi⟩
        (fun k _ h1 _ => by simp [s1, Frame.set_slots, h1]),
      args.hahi]
  have hbhi1 : c.rhsHi.eval s1 = BitVec.ofNat 32 (c.rhsVal / 2 ^ 32) := by
    rw [binWide_hop_eval (hop := ⟨c.alloc, c.dstLo, c.dstHi, c.rhsHi, c.startState.frame, s1⟩)
        args.bhiBelow ⟨args.rloNot.bhi, args.rhiNot.bhi⟩
        (fun k _ h1 _ => by simp [s1, Frame.set_slots, h1]),
      args.hbhi]
  refine
    binWide_pure_ok (slotsAdded := 0)
      ⟨by simpa using hafter, hexec, fun d hd => by
        rw [← hcode] at hd
        simp [pureWrites, seqs] at hd
        rcases hd with rfl | rfl <;> omega, ?_, ?_⟩
  · simp only [s2, s1, Frame.set_slots, ↓reduceIte, args.hrNe, args.halo, args.hblo, spec.valEq]
    apply BitVec.eq_of_toNat_eq
    simp only [spec.evalEq, BitVec.toNat_ofNat, Nat.mod_mod]
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 32
    · simp only [Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and, spec.testLo k hk]
    · have h1 := spec.ltPow (mod_pow32_lt c.lhsVal) (mod_pow32_lt c.rhsVal)
      have h2 := mod_pow32_lt (spec.natOp c.lhsVal c.rhsVal)
      have hpow : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1 hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2 hpow)]
  · simp only [s2, Frame.set_slots, ↓reduceIte, hahi1, hbhi1, spec.valEq]
    apply BitVec.eq_of_toNat_eq
    have ha2 := div_pow32_lt args.ha
    have hb2 := div_pow32_lt args.hb
    have hlt1 : spec.natOp c.lhsVal c.rhsVal / 2 ^ 32 < 2 ^ 32 :=
      div_pow32_lt (spec.ltPow args.ha args.hb)
    simp only [spec.evalEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2,
      Nat.mod_eq_of_lt hlt1]
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 32
    · simp only [spec.testHi k hk]
    · have hpow : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (spec.ltPow ha2 hb2) hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt1 hpow)]

/-- Simulation proof for 64-bit `band`, `bor`, and `bxor` lowered by `binWideCode`. -/
public theorem binWide_bits_reaches {c : WideBinCtx} (req : WideBinReq c)
    (hop : c.op = .band ∨ c.op = .bor ∨ c.op = .bxor) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have hApp := req.applied
  rcases hop with hOp | hOp | hOp
  · have hval : valNumber c.resultVal = c.lhsVal &&& c.rhsVal := by
      rcases req.tyWide with hTy | hTy <;>
        ( simp only [hOp, hTy, Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed,
            Core.BinOp.isSigned, Scalar.hasBits, Scalar.result, Bool.false_eq_true, ↓reduceIte,
            Bool.and_false, Option.some.injEq] at hApp
          rw [← hApp]
          rfl)
    exact
      binWide_bitwise_reaches req
        ⟨.band, (· &&& ·), by
          rw [hOp]
          rfl, hval, fun _ _ => BitVec.toNat_and _ _, fun _ h => Nat.and_lt_two_pow _ h, fun k hk =>
          by simp only [Nat.testBit_and, Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and],
          fun _ _ => by simp only [Nat.testBit_div_two_pow, Nat.testBit_and]⟩
  · have hval : valNumber c.resultVal = c.lhsVal ||| c.rhsVal := by
      rcases req.tyWide with hTy | hTy <;>
        ( simp only [hOp, hTy, Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed,
            Core.BinOp.isSigned, Scalar.hasBits, Scalar.result, Bool.false_eq_true, ↓reduceIte,
            Bool.and_false, Option.some.injEq] at hApp
          rw [← hApp]
          rfl)
    exact
      binWide_bitwise_reaches req
        ⟨.bor, (· ||| ·), by
          rw [hOp]
          rfl, hval, fun _ _ => BitVec.toNat_or _ _, fun hx hy => Nat.or_lt_two_pow hx hy,
          fun k hk => by
          simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and],
          fun _ _ => by simp only [Nat.testBit_div_two_pow, Nat.testBit_or]⟩
  · have hval : valNumber c.resultVal = c.lhsVal ^^^ c.rhsVal := by
      rcases req.tyWide with hTy | hTy <;>
        ( simp only [hOp, hTy, Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed,
            Core.BinOp.isSigned, Scalar.hasBits, Scalar.result, Bool.false_eq_true, ↓reduceIte,
            Bool.and_false, Option.some.injEq] at hApp
          rw [← hApp]
          rfl)
    exact
      binWide_bitwise_reaches req
        ⟨.bxor, (· ^^^ ·), by
          rw [hOp]
          rfl, hval, fun _ _ => BitVec.toNat_xor _ _, fun hx hy => Nat.xor_lt_two_pow hx hy,
          fun k hk => by
          simp only [Nat.testBit_xor, Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and],
          fun _ _ => by simp only [Nat.testBit_div_two_pow, Nat.testBit_xor]⟩

end Millipede.Lower.Sim
