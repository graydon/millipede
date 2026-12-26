module

public import Millipede.Compile.LowerSimWide
import Millipede.Core.Sem

/-!
# Simulation of wide 64-bit binary operations on 32-bit targets

Simulation proof for `binWideCode`.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

public theorem two_pow_32 : (2 : Nat) ^ 32 = 4294967296 := by decide
public theorem two_pow_64 : (2 : Nat) ^ 64 = 4294967296 * 4294967296 := by decide

public theorem shiftRight_lt_of_lt {x n : Nat} (hx : x < n) (b : Nat) : x >>> b < n := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx

private theorem add_carry_eq (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    let lo := (a % 2 ^ 32 + b % 2 ^ 32) % 2 ^ 32
    let c := if lo < a % 2 ^ 32 then 1 else 0
    lo = (a + b) % 2 ^ 64 % 2 ^ 32 ∧
    (a / 2 ^ 32 + b / 2 ^ 32 + c) % 2 ^ 32 = (a + b) % 2 ^ 64 / 2 ^ 32 := by
  have h64 := two_pow_64; have h32 := two_pow_32
  have ha0 := Nat.div_add_mod a (2 ^ 32)
  have hb0 := Nat.div_add_mod b (2 ^ 32)
  have ha1 : a % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hb1 : b % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have ha2 : a / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (h64 ▸ ha)
  have hb2 : b / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (h64 ▸ hb)
  have hsum : a % 2 ^ 32 + b % 2 ^ 32 < 2 * 2 ^ 32 := by omega
  by_cases hov : a % 2 ^ 32 + b % 2 ^ 32 < 2 ^ 32
  · have hlo : (a % 2 ^ 32 + b % 2 ^ 32) % 2 ^ 32 = a % 2 ^ 32 + b % 2 ^ 32 := Nat.mod_eq_of_lt hov
    have hnot : ¬(a % 2 ^ 32 + b % 2 ^ 32 < a % 2 ^ 32) := by omega
    simp only [hlo, hnot, ↓reduceIte]
    have hmod64 : (a + b) % 2 ^ 64 =
        2 ^ 32 * ((a / 2 ^ 32 + b / 2 ^ 32) % 2 ^ 32) + (a % 2 ^ 32 + b % 2 ^ 32) := by
      have h1 : a + b = 2 ^ 64 * ((a / 2 ^ 32 + b / 2 ^ 32) / 2 ^ 32) +
          (2 ^ 32 * ((a / 2 ^ 32 + b / 2 ^ 32) % 2 ^ 32) + (a % 2 ^ 32 + b % 2 ^ 32)) := by
        have hdm := Nat.div_add_mod (a / 2 ^ 32 + b / 2 ^ 32) (2 ^ 32)
        have hmul : 2 ^ 32 * (2 ^ 32 * ((a / 2 ^ 32 + b / 2 ^ 32) / 2 ^ 32)) =
            2 ^ 64 * ((a / 2 ^ 32 + b / 2 ^ 32) / 2 ^ 32) := by
          rw [← Nat.mul_assoc]
        omega
      have hlt : 2 ^ 32 * ((a / 2 ^ 32 + b / 2 ^ 32) % 2 ^ 32) + (a % 2 ^ 32 + b % 2 ^ 32) < 2 ^ 64 := by
        have := Nat.mod_lt (a / 2 ^ 32 + b / 2 ^ 32) (by decide : 0 < 2 ^ 32); omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hmod64]
    refine ⟨?_, ?_⟩
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hov]
    · rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hov, Nat.add_zero]
      omega
  · have hlo : (a % 2 ^ 32 + b % 2 ^ 32) % 2 ^ 32 = a % 2 ^ 32 + b % 2 ^ 32 - 2 ^ 32 := by
      rw [show a % 2 ^ 32 + b % 2 ^ 32 = 2 ^ 32 + (a % 2 ^ 32 + b % 2 ^ 32 - 2 ^ 32) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : a % 2 ^ 32 + b % 2 ^ 32 - 2 ^ 32 < 2 ^ 32)]
      omega
    have hlt_a : a % 2 ^ 32 + b % 2 ^ 32 - 2 ^ 32 < a % 2 ^ 32 := by omega
    simp only [hlo, hlt_a, ↓reduceIte]
    have hrem : a % 2 ^ 32 + b % 2 ^ 32 - 2 ^ 32 < 2 ^ 32 := by omega
    have hmod64 : (a + b) % 2 ^ 64 =
        2 ^ 32 * ((a / 2 ^ 32 + b / 2 ^ 32 + 1) % 2 ^ 32) + (a % 2 ^ 32 + b % 2 ^ 32 - 2 ^ 32) := by
      have h1 : a + b = 2 ^ 64 * ((a / 2 ^ 32 + b / 2 ^ 32 + 1) / 2 ^ 32) +
          (2 ^ 32 * ((a / 2 ^ 32 + b / 2 ^ 32 + 1) % 2 ^ 32) + (a % 2 ^ 32 + b % 2 ^ 32 - 2 ^ 32)) := by
        have hdm := Nat.div_add_mod (a / 2 ^ 32 + b / 2 ^ 32 + 1) (2 ^ 32)
        have hmul : 2 ^ 32 * (2 ^ 32 * ((a / 2 ^ 32 + b / 2 ^ 32 + 1) / 2 ^ 32)) =
            2 ^ 64 * ((a / 2 ^ 32 + b / 2 ^ 32 + 1) / 2 ^ 32) := by
          rw [← Nat.mul_assoc]
        omega
      have hlt : 2 ^ 32 * ((a / 2 ^ 32 + b / 2 ^ 32 + 1) % 2 ^ 32) +
          (a % 2 ^ 32 + b % 2 ^ 32 - 2 ^ 32) < 2 ^ 64 := by
        have := Nat.mod_lt (a / 2 ^ 32 + b / 2 ^ 32 + 1) (by decide : 0 < 2 ^ 32); omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hmod64]
    refine ⟨?_, ?_⟩
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
    · rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hrem, Nat.add_zero]
      omega

private theorem sub_borrow_eq (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    let brw := if a % 2 ^ 32 < b % 2 ^ 32 then 1 else 0
    (2 ^ 32 - b % 2 ^ 32 + a % 2 ^ 32) % 2 ^ 32 = (a + 2 ^ 64 - b) % 2 ^ 64 % 2 ^ 32 ∧
    (2 ^ 32 - brw + (2 ^ 32 - b / 2 ^ 32 + a / 2 ^ 32) % 2 ^ 32) % 2 ^ 32 =
      (a + 2 ^ 64 - b) % 2 ^ 64 / 2 ^ 32 := by
  have h64 := two_pow_64; have h32 := two_pow_32
  have ha0 := Nat.div_add_mod a (2 ^ 32)
  have hb0 := Nat.div_add_mod b (2 ^ 32)
  have ha1 : a % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hb1 : b % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have ha2 : a / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (h64 ▸ ha)
  have hb2 : b / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (h64 ▸ hb)
  have hhi_sub : (2 ^ 32 - b / 2 ^ 32 + a / 2 ^ 32) % 2 ^ 32 =
      (2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32) % 2 ^ 32 := by
    congr 1; omega
  by_cases hbrw : a % 2 ^ 32 < b % 2 ^ 32
  · have hlo : (2 ^ 32 - b % 2 ^ 32 + a % 2 ^ 32) % 2 ^ 32 = 2 ^ 32 + a % 2 ^ 32 - b % 2 ^ 32 := by
      rw [Nat.mod_eq_of_lt (by omega : 2 ^ 32 - b % 2 ^ 32 + a % 2 ^ 32 < 2 ^ 32)]; omega
    have hmod64 : (a + 2 ^ 64 - b) % 2 ^ 64 =
        2 ^ 32 * ((2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32 - 1) % 2 ^ 32) + (2 ^ 32 + a % 2 ^ 32 - b % 2 ^ 32) := by
      have h1 : a + 2 ^ 64 - b = 2 ^ 64 * ((2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32 - 1) / 2 ^ 32) +
          (2 ^ 32 * ((2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32 - 1) % 2 ^ 32) + (2 ^ 32 + a % 2 ^ 32 - b % 2 ^ 32)) := by
        have hdm := Nat.div_add_mod (2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32 - 1) (2 ^ 32)
        have hmul : 2 ^ 32 * (2 ^ 32 * ((2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32 - 1) / 2 ^ 32)) =
            2 ^ 64 * ((2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32 - 1) / 2 ^ 32) := by
          rw [← Nat.mul_assoc]
        omega
      have hlt : 2 ^ 32 * ((2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32 - 1) % 2 ^ 32) +
          (2 ^ 32 + a % 2 ^ 32 - b % 2 ^ 32) < 2 ^ 64 := by
        have := Nat.mod_lt (2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32 - 1) (by decide : 0 < 2 ^ 32); omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hmod64]
    refine ⟨?_, ?_⟩
    · rw [hlo, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 ^ 32 + a % 2 ^ 32 - b % 2 ^ 32 < 2 ^ 32)]
    · simp only [hbrw, ↓reduceIte, hhi_sub]
      rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by omega : 2 ^ 32 + a % 2 ^ 32 - b % 2 ^ 32 < 2 ^ 32),
        Nat.add_zero]
      by_cases hge : b / 2 ^ 32 ≤ a / 2 ^ 32
      · have hmod_ge : (2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32) % 2 ^ 32 = a / 2 ^ 32 - b / 2 ^ 32 := by
          rw [show 2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32 = 2 ^ 32 + (a / 2 ^ 32 - b / 2 ^ 32) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod_ge]
        by_cases heq : a / 2 ^ 32 = b / 2 ^ 32
        · simp only [heq, Nat.sub_self, Nat.add_zero]
          rw [Nat.mod_eq_of_lt (by omega : 2 ^ 32 - 1 < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : 2 ^ 32 + b / 2 ^ 32 - b / 2 ^ 32 - 1 < 2 ^ 32)]
          omega
        · have hgt : b / 2 ^ 32 < a / 2 ^ 32 := by omega
          rw [show 2 ^ 32 - 1 + (a / 2 ^ 32 - b / 2 ^ 32) = 2 ^ 32 + (a / 2 ^ 32 - b / 2 ^ 32 - 1) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega),
            show 2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32 - 1 = 2 ^ 32 + (a / 2 ^ 32 - b / 2 ^ 32 - 1) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      · have hlt2 : 2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32 < 2 ^ 32 := by omega
        rw [Nat.mod_eq_of_lt hlt2,
          show 2 ^ 32 - 1 + (2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32) =
            2 ^ 32 + (2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32 - 1) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · have hlo : (2 ^ 32 - b % 2 ^ 32 + a % 2 ^ 32) % 2 ^ 32 = a % 2 ^ 32 - b % 2 ^ 32 := by
      rw [show 2 ^ 32 - b % 2 ^ 32 + a % 2 ^ 32 = 2 ^ 32 + (a % 2 ^ 32 - b % 2 ^ 32) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hmod64 : (a + 2 ^ 64 - b) % 2 ^ 64 =
        2 ^ 32 * ((2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32) % 2 ^ 32) + (a % 2 ^ 32 - b % 2 ^ 32) := by
      have h1 : a + 2 ^ 64 - b = 2 ^ 64 * ((2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32) / 2 ^ 32) +
          (2 ^ 32 * ((2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32) % 2 ^ 32) + (a % 2 ^ 32 - b % 2 ^ 32)) := by
        have hdm := Nat.div_add_mod (2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32) (2 ^ 32)
        have hmul : 2 ^ 32 * (2 ^ 32 * ((2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32) / 2 ^ 32)) =
            2 ^ 64 * ((2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32) / 2 ^ 32) := by
          rw [← Nat.mul_assoc]
        omega
      have hlt : 2 ^ 32 * ((2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32) % 2 ^ 32) +
          (a % 2 ^ 32 - b % 2 ^ 32) < 2 ^ 64 := by
        have := Nat.mod_lt (2 ^ 32 + a / 2 ^ 32 - b / 2 ^ 32) (by decide : 0 < 2 ^ 32); omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hmod64]
    refine ⟨?_, ?_⟩
    · rw [hlo, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : a % 2 ^ 32 - b % 2 ^ 32 < 2 ^ 32)]
    · simp only [hbrw, ↓reduceIte, hhi_sub]
      rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by omega : a % 2 ^ 32 - b % 2 ^ 32 < 2 ^ 32),
        Nat.add_zero, Nat.sub_zero, Nat.add_mod_left, Nat.mod_mod]

private theorem mul_wide_eq (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (a % 2 ^ 32 * (b % 2 ^ 32)) % 2 ^ 32 = (a * b) % 2 ^ 64 % 2 ^ 32 ∧
    (((a % 2 ^ 32 * (b % 2 ^ 32)) / 2 ^ 32 + (a % 2 ^ 32 * (b / 2 ^ 32)) % 2 ^ 32) % 2 ^ 32 +
      (a / 2 ^ 32 * (b % 2 ^ 32)) % 2 ^ 32) % 2 ^ 32 = (a * b) % 2 ^ 64 / 2 ^ 32 := by
  have h64 := two_pow_64; have h32 := two_pow_32
  let a0 := a % 2 ^ 32; let a1 := a / 2 ^ 32
  let b0 := b % 2 ^ 32; let b1 := b / 2 ^ 32
  have ha0 : a = a0 + 2 ^ 32 * a1 := by have := Nat.div_add_mod a (2 ^ 32); omega
  have hb0 : b = b0 + 2 ^ 32 * b1 := by have := Nat.div_add_mod b (2 ^ 32); omega
  have ha0_lt : a0 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hb0_lt : b0 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hab : a * b = a0 * b0 + 2 ^ 32 * (a0 * b1 + a1 * b0) + 2 ^ 64 * (a1 * b1) := by
    rw [ha0, hb0]
    have h64_eq : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
    have h1 : (a0 + 2 ^ 32 * a1) * (b0 + 2 ^ 32 * b1) =
        a0 * b0 + 2 ^ 32 * (a0 * b1 + a1 * b0) + 2 ^ 32 * 2 ^ 32 * (a1 * b1) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm (2 ^ 32)]
      omega
    rw [h1, h64_eq]
  have hmod64 : (a * b) % 2 ^ 64 = (a0 * b0 + 2 ^ 32 * (a0 * b1 + a1 * b0)) % 2 ^ 64 := by
    rw [hab, Nat.add_comm _ (2 ^ 64 * _), Nat.mul_add_mod]
  have hp0 : a0 * b0 = 2 ^ 32 * (a0 * b0 / 2 ^ 32) + (a0 * b0) % 2 ^ 32 :=
    (Nat.div_add_mod (a0 * b0) (2 ^ 32)).symm
  have hmid : (a * b) % 2 ^ 64 =
      2 ^ 32 * ((a0 * b0 / 2 ^ 32 + a0 * b1 + a1 * b0) % 2 ^ 32) + (a0 * b0) % 2 ^ 32 := by
    rw [hmod64]
    have hsum : a0 * b0 + 2 ^ 32 * (a0 * b1 + a1 * b0) =
        2 ^ 64 * ((a0 * b0 / 2 ^ 32 + a0 * b1 + a1 * b0) / 2 ^ 32) +
          (2 ^ 32 * ((a0 * b0 / 2 ^ 32 + a0 * b1 + a1 * b0) % 2 ^ 32) + (a0 * b0) % 2 ^ 32) := by
      have hdm := Nat.div_add_mod (a0 * b0 / 2 ^ 32 + a0 * b1 + a1 * b0) (2 ^ 32)
      have hmul : 2 ^ 32 * (2 ^ 32 * ((a0 * b0 / 2 ^ 32 + a0 * b1 + a1 * b0) / 2 ^ 32)) =
          2 ^ 64 * ((a0 * b0 / 2 ^ 32 + a0 * b1 + a1 * b0) / 2 ^ 32) := by
        rw [← Nat.mul_assoc]
      omega
    have hlt : 2 ^ 32 * ((a0 * b0 / 2 ^ 32 + a0 * b1 + a1 * b0) % 2 ^ 32) + (a0 * b0) % 2 ^ 32 < 2 ^ 64 := by
      have := Nat.mod_lt (a0 * b0 / 2 ^ 32 + a0 * b1 + a1 * b0) (by decide : 0 < 2 ^ 32)
      have := Nat.mod_lt (a0 * b0) (by decide : 0 < 2 ^ 32); omega
    rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [hmid]
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 32))]
  · rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.add_zero]
    dsimp only [a0, a1, b0, b1]
    simp only [Nat.add_mod_mod, Nat.mod_add_mod]

private theorem add3_carry_eq (u v : Nat) (hu : u < 2 ^ 32) (hv : v < 2 ^ 32) :
    (if (u + v) % 2 ^ 32 < u then 1 else 0) = (u + v) / 2 ^ 32 := by
  have h32 := two_pow_32
  by_cases h : u + v < 2 ^ 32
  · rw [Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, if_neg (by omega)]
  · have hm : (u + v) % 2 ^ 32 = u + v - 2 ^ 32 := by
      rw [show u + v = 2 ^ 32 + (u + v - 2 ^ 32) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : u + v - 2 ^ 32 < 2 ^ 32)]
      omega
    have hd : (u + v) / 2 ^ 32 = 1 := by omega
    rw [hm, hd, if_pos (by omega)]

private theorem mulHi_prod_eq
    (a b a0 a1 b0 b1 p00l p00h p01l p01h p10l p10h p11l p11h s2 c1 c2 cmid rlo d1 d2 d3 chi : Nat)
    (ha0 : a = a0 + 2 ^ 32 * a1) (hb0 : b = b0 + 2 ^ 32 * b1)
    (h00 : a0 * b0 = 2 ^ 32 * p00h + p00l) (h01 : a0 * b1 = 2 ^ 32 * p01h + p01l)
    (h10 : a1 * b0 = 2 ^ 32 * p10h + p10l) (h11 : a1 * b1 = 2 ^ 32 * p11h + p11l)
    (hmid : p00h + p01l + p10l = 2 ^ 32 * (c1 + c2) + s2)
    (hcmid : cmid = c1 + c2)
    (hhi : p01h + p10h + p11l + cmid = 2 ^ 32 * (d1 + d2 + d3) + rlo)
    (hchi : chi = d1 + d2 + d3) :
    a * b = (p00l + 2 ^ 32 * s2) + 2 ^ 64 * (rlo + 2 ^ 32 * (p11h + chi)) := by
  have h232 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
  calc a * b
      = (a0 + 2 ^ 32 * a1) * (b0 + 2 ^ 32 * b1) := by rw [ha0, hb0]
    _ = a0 * b0 + 2 ^ 32 * (a0 * b1 + a1 * b0) + 2 ^ 64 * (a1 * b1) := by
        have h1 : (2 ^ 32 * a1) * b0 = 2 ^ 32 * (a1 * b0) := Nat.mul_assoc _ _ _
        have h2 : a0 * (2 ^ 32 * b1) = 2 ^ 32 * (a0 * b1) := Nat.mul_left_comm _ _ _
        have h3 : (2 ^ 32 * a1) * (2 ^ 32 * b1) = 2 ^ 64 * (a1 * b1) := by
          rw [← h232]; simp only [Nat.mul_assoc, Nat.mul_left_comm a1]
        simp only [Nat.add_mul, Nat.mul_add, h1, h2, h3]
        omega
    _ = (2 ^ 32 * p00h + p00l) + 2 ^ 32 * ((2 ^ 32 * p01h + p01l) + (2 ^ 32 * p10h + p10l)) +
          2 ^ 64 * (2 ^ 32 * p11h + p11l) := by
        rw [h00, h01, h10, h11]
    _ = p00l + 2 ^ 32 * (p00h + p01l + p10l) + 2 ^ 64 * (p01h + p10h + p11l) +
          2 ^ 64 * (2 ^ 32 * p11h) := by
        simp only [Nat.mul_add, ← Nat.mul_assoc, h232]; omega
    _ = (p00l + 2 ^ 32 * s2) + 2 ^ 64 * (p01h + p10h + p11l + cmid) +
          2 ^ 64 * (2 ^ 32 * p11h) := by
        rw [hmid, hcmid]; simp only [Nat.mul_add, ← Nat.mul_assoc, h232]; omega
    _ = (p00l + 2 ^ 32 * s2) + 2 ^ 64 * (rlo + 2 ^ 32 * (p11h + chi)) := by
        rw [hhi, hchi]; simp only [Nat.mul_add]; omega

private theorem mulHi_wide_eq (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    let a0 := a % 2 ^ 32; let a1 := a / 2 ^ 32
    let b0 := b % 2 ^ 32; let b1 := b / 2 ^ 32
    let p00h := (a0 * b0) / 2 ^ 32
    let p01l := (a0 * b1) % 2 ^ 32; let p01h := (a0 * b1) / 2 ^ 32
    let p10l := (a1 * b0) % 2 ^ 32; let p10h := (a1 * b0) / 2 ^ 32
    let p11l := (a1 * b1) % 2 ^ 32; let p11h := (a1 * b1) / 2 ^ 32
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
    let rhi := (p11h + chi) % 2 ^ 32
    rlo = (a * b / 2 ^ 64) % 2 ^ 32 ∧ rhi = (a * b / 2 ^ 64) / 2 ^ 32 := by
  have h64 := two_pow_64; have h32 := two_pow_32
  intro a0 a1 b0 b1 p00h p01l p01h p10l p10h p11l p11h s1 c1 s2 c2 cmid t1 d1 t2 d2 rlo d3 chi rhi
  have ha0_lt : a0 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hb0_lt : b0 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have ha1_lt : a1 < 2 ^ 32 := Nat.div_lt_of_lt_mul (h64 ▸ ha)
  have hb1_lt : b1 < 2 ^ 32 := Nat.div_lt_of_lt_mul (h64 ▸ hb)
  have h232 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
  have hp00h_lt : p00h < 2 ^ 32 := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha0_lt hb0_lt)
  have hp01h_lt : p01h < 2 ^ 32 := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha0_lt hb1_lt)
  have hp10h_lt : p10h < 2 ^ 32 := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha1_lt hb0_lt)
  have hp11h_lt : p11h < 2 ^ 32 := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha1_lt hb1_lt)
  have hp01l_lt : p01l < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hp10l_lt : p10l < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hp11l_lt : p11l < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hs1_lt : s1 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have ht1_lt : t1 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have ht2_lt : t2 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hc1 : c1 = (p00h + p01l) / 2 ^ 32 := add3_carry_eq p00h p01l hp00h_lt hp01l_lt
  have hc2 : c2 = (s1 + p10l) / 2 ^ 32 := add3_carry_eq s1 p10l hs1_lt hp10l_lt
  have hd1 : d1 = (p01h + p10h) / 2 ^ 32 := add3_carry_eq p01h p10h hp01h_lt hp10h_lt
  have hd2 : d2 = (t1 + p11l) / 2 ^ 32 := add3_carry_eq t1 p11l ht1_lt hp11l_lt
  have hmid_eq : p00h + p01l + p10l = 2 ^ 32 * (c1 + c2) + s2 := by
    have hdm1 : p00h + p01l = 2 ^ 32 * c1 + s1 := by
      rw [hc1]; exact (Nat.div_add_mod (p00h + p01l) (2 ^ 32)).symm
    have hdm2 : s1 + p10l = 2 ^ 32 * c2 + s2 := by
      rw [hc2]; exact (Nat.div_add_mod (s1 + p10l) (2 ^ 32)).symm
    rw [Nat.mul_add]; omega
  have hcmid_lt : c1 + c2 ≤ 2 := by
    have : (p00h + p01l) / 2 ^ 32 < 2 := Nat.div_lt_of_lt_mul (by omega)
    have : (s1 + p10l) / 2 ^ 32 < 2 := Nat.div_lt_of_lt_mul (by omega)
    rw [hc1, hc2]; omega
  have hcmid_eq : cmid = c1 + c2 := Nat.mod_eq_of_lt (by omega)
  have hd3 : d3 = (t2 + cmid) / 2 ^ 32 := add3_carry_eq t2 cmid ht2_lt (by omega)
  have hhi_eq : p01h + p10h + p11l + cmid = 2 ^ 32 * (d1 + d2 + d3) + rlo := by
    have hdm1 : p01h + p10h = 2 ^ 32 * d1 + t1 := by
      rw [hd1]; exact (Nat.div_add_mod (p01h + p10h) (2 ^ 32)).symm
    have hdm2 : t1 + p11l = 2 ^ 32 * d2 + t2 := by
      rw [hd2]; exact (Nat.div_add_mod (t1 + p11l) (2 ^ 32)).symm
    have hdm3 : t2 + cmid = 2 ^ 32 * d3 + rlo := by
      rw [hd3]; exact (Nat.div_add_mod (t2 + cmid) (2 ^ 32)).symm
    rw [Nat.mul_add, Nat.mul_add]; omega
  have hd_lt : d1 + d2 + d3 ≤ 3 := by
    have : (p01h + p10h) / 2 ^ 32 < 2 := Nat.div_lt_of_lt_mul (by omega)
    have : (t1 + p11l) / 2 ^ 32 < 2 := Nat.div_lt_of_lt_mul (by omega)
    have : (t2 + cmid) / 2 ^ 32 < 2 := Nat.div_lt_of_lt_mul (by omega)
    rw [hd1, hd2, hd3]; omega
  have hchi_eq : chi = d1 + d2 + d3 := by
    change ((d1 + d2) % 2 ^ 32 + d3) % 2 ^ 32 = d1 + d2 + d3
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have ha0 : a = a0 + 2 ^ 32 * a1 := by have := Nat.div_add_mod a (2 ^ 32); omega
  have hb0 : b = b0 + 2 ^ 32 * b1 := by have := Nat.div_add_mod b (2 ^ 32); omega
  have h00 := (Nat.div_add_mod (a0 * b0) (2 ^ 32)).symm
  have h01 := (Nat.div_add_mod (a0 * b1) (2 ^ 32)).symm
  have h10 := (Nat.div_add_mod (a1 * b0) (2 ^ 32)).symm
  have h11 := (Nat.div_add_mod (a1 * b1) (2 ^ 32)).symm
  have hprod : a * b =
      (a0 * b0 % 2 ^ 32 + 2 ^ 32 * s2) + 2 ^ 64 * (rlo + 2 ^ 32 * (p11h + chi)) :=
    mulHi_prod_eq a b a0 a1 b0 b1 (a0 * b0 % 2 ^ 32) p00h p01l p01h p10l p10h p11l p11h s2 c1 c2
      cmid rlo d1 d2 d3 chi ha0 hb0 h00 h01 h10 h11 hmid_eq hcmid_eq hhi_eq hchi_eq
  have hlow_lt : a0 * b0 % 2 ^ 32 + 2 ^ 32 * s2 < 2 ^ 64 := by
    have := Nat.mod_lt (a0 * b0) (by decide : 0 < 2 ^ 32)
    have := Nat.mod_lt (s1 + p10l) (by decide : 0 < 2 ^ 32)
    omega
  have hdiv64 : a * b / 2 ^ 64 = rlo + 2 ^ 32 * (p11h + chi) := by
    rw [hprod, Nat.add_comm (a0 * b0 % 2 ^ 32 + 2 ^ 32 * s2),
      Nat.mul_add_div (by decide), Nat.div_eq_of_lt hlow_lt, Nat.add_zero]
  have hrlo_lt : rlo < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hhi_lt : p11h + chi < 2 ^ 32 := by
    have h128 : a * b < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
    have : rlo + 2 ^ 32 * (p11h + chi) < 2 ^ 64 := by
      rw [← hdiv64]; exact Nat.div_lt_of_lt_mul h128
    omega
  rw [hdiv64]
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm rlo, Nat.mul_add_mod, Nat.mod_eq_of_lt hrlo_lt]
  · change (p11h + chi) % 2 ^ 32 = (rlo + 2 ^ 32 * (p11h + chi)) / 2 ^ 32
    rw [Nat.add_comm rlo, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hrlo_lt, Nat.add_zero,
      Nat.mod_eq_of_lt hhi_lt]

private theorem testBit_eq_of_lt_pow64 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : ∀ k < 64, x.testBit k = y.testBit k) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 64
  · exact h k hk
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem words32_eq_of_testBit {x lo hi : Nat} (hx : x < 2 ^ 64) (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32)
    (h0 : ∀ k < 32, lo.testBit k = x.testBit k)
    (h1 : ∀ k < 32, hi.testBit k = x.testBit (k + 32)) :
    lo = x % 2 ^ 32 ∧ hi = x / 2 ^ 32 := by
  have hx1 : x % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hx2 : x / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by rw [show (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 by decide]; exact hx)
  refine ⟨Nat.eq_of_testBit_eq fun k => ?_, Nat.eq_of_testBit_eq fun k => ?_⟩
  · by_cases hk : k < 32
    · rw [h0 k hk, Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx1 (Nat.pow_le_pow_right (by decide) (by omega)))]
  · by_cases hk : k < 32
    · rw [h1 k hk, Nat.testBit_div_two_pow, Nat.add_comm]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx2 (Nat.pow_le_pow_right (by decide) (by omega)))]

public theorem binWide_hop_eval {st : Flat.State 32} {alloc : Alloc} {rlo rhi : Nat}
    (opnd : Flat.Operand) (s' : Flat.State 32)
    (hbel : ∀ m ∈ operandSlots opnd, m < alloc.nextSlot)
    (hnot : rlo ∉ operandSlots opnd ∧ rhi ∉ operandSlots opnd)
    (hpr : ∀ k < alloc.nextSlot, k ≠ rlo → k ≠ rhi → s'.frame.slots k = st.frame.slots k) :
    opnd.eval s'.frame = opnd.eval st.frame := by
  cases opnd with
  | imm n => rfl
  | slot n =>
    simp only [operandSlots, List.mem_singleton, forall_eq] at hbel hnot
    exact hpr n hbel (fun e => hnot.1 e.symm) (fun e => hnot.2 e.symm)

public theorem toInt_i64_eq (a : Nat) :
    Scalar.toInt .w32 .i64 a = if a < 2 ^ 63 then (a : Int) else (a : Int) - 2 ^ 64 := by
  rw [Scalar.toInt]
  simp only [Scalar.signed, Scalar.size, Bool.true_and]
  by_cases h63 : a < 2 ^ 63
  · rw [if_neg (by simp [decide_eq_true_eq, show (2 : Nat) ^ 64 = 2 * 2 ^ 63 by decide]; omega), if_pos h63]
  · rw [if_pos (by simp [decide_eq_true_eq, show (2 : Nat) ^ 64 = 2 * 2 ^ 63 by decide]; omega), if_neg h63]
    rfl

private theorem binWide_res_add {ty : Scalar} {a b : Nat} {v : Val}
    (hty : ty = .u64 ∨ ty = .i64)
    (h : Core.BinOp.apply .w32 .add ty a b = some v) :
    valNumber v = (a + b) % 2 ^ 64 := by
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
    subst h; simp only [valNumber]
    have htoA := toInt_i64_eq a
    have htoB := toInt_i64_eq b
    have hfits : Scalar.fits .w32 .i64 (Scalar.toInt .w32 .i64 a + Scalar.toInt .w32 .i64 b) = true := by
      simp_all
    rw [Scalar.fits_i64, decide_eq_true_eq] at hfits
    simp only [Scalar.ofInt, Scalar.signed, Scalar.size, ↓reduceIte, Int.natCast_pow]
    rw [htoA, htoB] at hfits ⊢
    by_cases ha63 : a < 2 ^ 63 <;> by_cases hb63 : b < 2 ^ 63 <;>
      simp only [ha63, hb63, ↓reduceIte] at hfits ⊢ <;> omega

private theorem binWide_res_sub {ty : Scalar} {a b : Nat} {v : Val}
    (hty : ty = .u64 ∨ ty = .i64) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : Core.BinOp.apply .w32 .sub ty a b = some v) :
    valNumber v = (a + 2 ^ 64 - b) % 2 ^ 64 := by
  rcases hty with rfl | rfl
  · simp only [Core.BinOp.apply, Scalar.signed, Core.BinOp.isSigned, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, Core.BinOp.applyNat, Scalar.hasArith, Scalar.size,
      Bool.true_and, Scalar.result] at h
    split at h <;> simp at h
    subst h; simp only [valNumber]
    have hle : b ≤ a := by simp_all [decide_eq_true_eq]
    rw [show a + 2 ^ 64 - b = 2 ^ 64 + (a - b) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  · simp only [Core.BinOp.apply, Scalar.signed, Core.BinOp.isSigned, Bool.and_self, ↓reduceIte,
      Core.BinOp.applySigned, Scalar.result] at h
    split at h <;> simp at h
    subst h; simp only [valNumber]
    have htoA := toInt_i64_eq a
    have htoB := toInt_i64_eq b
    have hfits : Scalar.fits .w32 .i64 (Scalar.toInt .w32 .i64 a - Scalar.toInt .w32 .i64 b) = true := by
      simp_all
    rw [Scalar.fits_i64, decide_eq_true_eq] at hfits
    simp only [Scalar.ofInt, Scalar.signed, Scalar.size, ↓reduceIte, Int.natCast_pow]
    rw [htoA, htoB] at hfits ⊢
    by_cases ha63 : a < 2 ^ 63 <;> by_cases hb63 : b < 2 ^ 63 <;>
      simp only [ha63, hb63, ↓reduceIte] at hfits ⊢ <;> omega

private theorem valNumber_scalar (ty : Scalar) (x : Nat) : valNumber (.scalar ty x) = x := rfl

private theorem binWide_res_subW {ty : Scalar} {a b : Nat} {v : Val}
    (hty : ty = .u64 ∨ ty = .i64)
    (h : Core.BinOp.apply .w32 .subW ty a b = some v) :
    valNumber v = (a + 2 ^ 64 - b) % 2 ^ 64 := by
  rcases hty with rfl | rfl <;> (
    simp only [Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed, Core.BinOp.isSigned,
      Scalar.hasWrap, Scalar.size, Scalar.result, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, Option.some.injEq] at h
    subst h
    rw [valNumber_scalar])

private theorem binWide_res_mul {ty : Scalar} {a b : Nat} {v : Val}
    (hty : ty = .u64 ∨ ty = .i64)
    (h : Core.BinOp.apply .w32 .mul ty a b = some v) :
    valNumber v = (a * b) % 2 ^ 64 := by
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
    subst h; simp only [valNumber]
    have htoA := toInt_i64_eq a
    have htoB := toInt_i64_eq b
    have hfits : Scalar.fits .w32 .i64 (Scalar.toInt .w32 .i64 a * Scalar.toInt .w32 .i64 b) = true := by
      simp_all
    rw [Scalar.fits_i64, decide_eq_true_eq] at hfits
    simp only [Scalar.ofInt, Scalar.signed, Scalar.size, ↓reduceIte]
    have hcong : (Scalar.toInt .w32 .i64 a * Scalar.toInt .w32 .i64 b) % (2 ^ 64 : Int) =
        ((a * b : Nat) : Int) % (2 ^ 64 : Int) := by
      rw [htoA, htoB] at hfits ⊢
      by_cases ha63 : a < 2 ^ 63 <;> by_cases hb63 : b < 2 ^ 63 <;>
        simp only [ha63, hb63, ↓reduceIte] at hfits ⊢
      · rfl
      · rw [Int.mul_sub, Int.sub_emod, Int.mul_emod_left, Int.sub_zero, Int.emod_emod]; rfl
      · rw [Int.sub_mul, Int.sub_emod, Int.mul_emod_right, Int.sub_zero, Int.emod_emod]; rfl
      · simp only [Int.sub_mul, Int.mul_sub]
        have h64_sq : ((2 ^ 64 : Int) * (2 ^ 64 : Int)) % (2 ^ 64 : Int) = 0 := Int.mul_emod_right _ _
        omega
    omega

public theorem binWide_add_reaches {ctx : Flat.Ctx 32} {alloc after : Alloc} {code : Flat.Stmt}
    {op : Core.BinOp} {ty : Scalar} {rlo rhi : Nat} {alo ahi blo bhi : Flat.Operand}
    {st : Flat.State 32} {a b : Nat} {v : Val}
    (hop : op = .add ∨ op = .addW)
    (hty : ty = .u64 ∨ ty = .i64)
    (lowered : binWideCode op ty rlo rhi alo ahi blo bhi alloc = .ok (code, after))
    (hrlo_lt : rlo < alloc.nextSlot) (hrhi_lt : rhi < alloc.nextSlot) (hrNe : rlo ≠ rhi)
    (aloBelow : ∀ m ∈ operandSlots alo, m < alloc.nextSlot)
    (ahiBelow : ∀ m ∈ operandSlots ahi, m < alloc.nextSlot)
    (bloBelow : ∀ m ∈ operandSlots blo, m < alloc.nextSlot)
    (bhiBelow : ∀ m ∈ operandSlots bhi, m < alloc.nextSlot)
    (rloNot : rlo ∉ operandSlots alo ∧ rlo ∉ operandSlots ahi ∧ rlo ∉ operandSlots blo ∧ rlo ∉ operandSlots bhi)
    (rhiNot : rhi ∉ operandSlots alo ∧ rhi ∉ operandSlots ahi ∧ rhi ∉ operandSlots blo ∧ rhi ∉ operandSlots bhi)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (halo : alo.eval st.frame = BitVec.ofNat 32 (a % 2 ^ 32))
    (hahi : ahi.eval st.frame = BitVec.ofNat 32 (a / 2 ^ 32))
    (hblo : blo.eval st.frame = BitVec.ofNat 32 (b % 2 ^ 32))
    (hbhi : bhi.eval st.frame = BitVec.ofNat 32 (b / 2 ^ 32))
    (happly : Core.BinOp.apply .w32 op ty a b = some v) :
    ∃ st', alloc.nextSlot ≤ after.nextSlot ∧ alloc.work ≤ after.work ∧
      Reaches ctx code st st' ∧
      (∀ k < alloc.nextSlot, k ≠ rlo → k ≠ rhi → st'.frame.slots k = st.frame.slots k) ∧
      st'.frame.dataAddr = st.frame.dataAddr ∧ st'.mem = st.mem ∧ st'.world = st.world ∧
      st'.cost = st.cost + (after.work - alloc.work) ∧
      st'.frame.slots rlo = BitVec.ofNat 32 (valNumber v % 2 ^ 32) ∧
      st'.frame.slots rhi = BitVec.ofNat 32 (valNumber v / 2 ^ 32) := by
  have h64 := two_pow_64; have h32 := two_pow_32
  have hop_eval := @binWide_hop_eval st
  have hval : valNumber v = (a + b) % 2 ^ 64 := by
    rcases hop with rfl | rfl
    · exact binWide_res_add hty happly
    · rcases hty with rfl | rfl <;>
        (simp [Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed, Core.BinOp.isSigned,
          Scalar.hasWrap, Scalar.size, Scalar.result] at happly; cases happly; rfl)
  have ⟨hcode, hafter⟩ :
      seqs [.bin rlo .add alo blo, .bin alloc.nextSlot .ult (.slot rlo) alo,
        .bin rhi .add ahi bhi, .bin rhi .add (.slot rhi) (.slot alloc.nextSlot)] = code ∧
      { alloc with nextSlot := alloc.nextSlot + 1 } = after := by
    rcases hop with rfl | rfl <;> exact Prod.mk.inj (Except.ok.inj lowered)
  let c := alloc.nextSlot
  have b1 := Reaches.bin (ctx := ctx) st rlo .add alo blo
  let s1 := { st with frame := st.frame.set rlo (Flat.BinOp.add.eval (alo.eval st.frame) (blo.eval st.frame)) }
  have b2 := Reaches.bin (ctx := ctx) s1 c .ult (.slot rlo) alo
  let s2 := { s1 with frame := s1.frame.set c (Flat.BinOp.ult.eval (s1.frame.slots rlo) (alo.eval s1.frame)) }
  have b3 := Reaches.bin (ctx := ctx) s2 rhi .add ahi bhi
  let s3 := { s2 with frame := s2.frame.set rhi (Flat.BinOp.add.eval (ahi.eval s2.frame) (bhi.eval s2.frame)) }
  have b4 := Reaches.bin (ctx := ctx) s3 rhi .add (.slot rhi) (.slot c)
  let s4 := { s3 with frame := s3.frame.set rhi (Flat.BinOp.add.eval (s3.frame.slots rhi) (s3.frame.slots c)) }
  have hreach : Reaches ctx code st s4 := by
    rw [← hcode]
    exact Reaches.seqs_cons b1 (Reaches.seqs_cons b2 (Reaches.seqs_cons b3 (by simpa [seqs] using b4)))
  have halo1 : alo.eval s1.frame = BitVec.ofNat 32 (a % 2 ^ 32) := by
    rw [hop_eval alo s1 aloBelow ⟨rloNot.1, rhiNot.1⟩ (fun k _ h1 _ => by simp [s1, Frame.set_slots, h1]), halo]
  have hahi2 : ahi.eval s2.frame = BitVec.ofNat 32 (a / 2 ^ 32) := by
    rw [hop_eval ahi s2 ahiBelow ⟨rloNot.2.1, rhiNot.2.1⟩ (fun k hk h1 _ => by
      dsimp only [s2]; rw [Frame.set_slots, if_neg (by omega)]; simp [s1, Frame.set_slots, h1]), hahi]
  have hbhi2 : bhi.eval s2.frame = BitVec.ofNat 32 (b / 2 ^ 32) := by
    rw [hop_eval bhi s2 bhiBelow ⟨rloNot.2.2.2, rhiNot.2.2.2⟩ (fun k hk h1 _ => by
      dsimp only [s2]; rw [Frame.set_slots, if_neg (by omega)]; simp [s1, Frame.set_slots, h1]), hbhi]
  have hadd := add_carry_eq a b ha hb
  have hrlo_val : s1.frame.slots rlo = BitVec.ofNat 32 ((a + b) % 2 ^ 64 % 2 ^ 32) := by
    simp only [s1, Frame.set_slots, ↓reduceIte, halo, hblo, Flat.BinOp.eval]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 32))]
    rw [← hadd.1]
  have hc_val : s2.frame.slots c = if ((a % 2 ^ 32 + b % 2 ^ 32) % 2 ^ 32) < a % 2 ^ 32 then 1#32 else 0#32 := by
    dsimp only [s2]
    rw [Frame.set_slots, if_pos rfl, halo1]
    simp only [show s1.frame.slots rlo = BitVec.ofNat 32 ((a % 2 ^ 32 + b % 2 ^ 32) % 2 ^ 32) by
        simp only [s1, Frame.set_slots, ↓reduceIte, halo, hblo, Flat.BinOp.eval]
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod,
          Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 32))],
      Flat.BinOp.eval, BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 32))]
    split <;> rfl
  refine ⟨s4, by rw [← hafter]; dsimp only; omega,
    by rw [← hafter]; exact Nat.le_refl _, hreach,
    fun k hk h1 h2 => by simp [s4, s3, s2, s1, Frame.set_slots, h1, h2, show k ≠ c by omega],
    rfl, rfl, rfl, by rw [← hafter]; simp only [s4, s3, s2, s1, Nat.sub_self, Nat.add_zero], ?_, ?_⟩
  · simp only [s4, s3, s2, Frame.set_slots, ↓reduceIte, hrNe, hrNe.symm, show rlo ≠ c by omega,
      hrlo_val, hval]
  · have hs3_rhi : s3.frame.slots rhi = BitVec.ofNat 32 ((a / 2 ^ 32 + b / 2 ^ 32) % 2 ^ 32) := by
      simp only [s3, Frame.set_slots, ↓reduceIte, hahi2, hbhi2, Flat.BinOp.eval]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (h64 ▸ ha)),
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (h64 ▸ hb)), Nat.mod_mod]
    have hs3_c : s3.frame.slots c = s2.frame.slots c := by
      simp only [s3, Frame.set_slots, if_neg (show c ≠ rhi by omega)]
    dsimp only [s4, Flat.Operand.eval]
    rw [Frame.set_slots, if_pos rfl, hs3_rhi, hs3_c, hc_val, hval]
    simp only [Flat.BinOp.eval]
    apply BitVec.eq_of_toNat_eq
    have h2 := hadd.2
    have hmod_hi : (a + b) % 2 ^ 64 / 2 ^ 32 < 2 ^ 32 :=
      Nat.div_lt_of_lt_mul (h64 ▸ Nat.mod_lt _ (by decide))
    split
    · rename_i hlt
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 32)),
        show (1#32).toNat = 1 by decide]
      rw [if_pos hlt] at h2
      rw [Nat.mod_add_mod, h2, Nat.mod_eq_of_lt hmod_hi]
    · rename_i hlt
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 32)),
        show (0#32).toNat = 0 by decide, Nat.zero_mod, Nat.add_zero]
      rw [if_neg hlt, Nat.add_zero] at h2
      rw [h2, Nat.mod_eq_of_lt hmod_hi]
private theorem binWideCode_sub_eq (ty : Scalar) (rlo rhi : Nat) (alo ahi blo bhi : Flat.Operand) (alloc : Alloc) :
    binWideCode .sub ty rlo rhi alo ahi blo bhi alloc =
      .ok (seqs [.bin alloc.nextSlot .ult alo blo, .bin rlo .sub alo blo, .bin rhi .sub ahi bhi,
          .bin rhi .sub (.slot rhi) (.slot alloc.nextSlot)],
        { alloc with nextSlot := alloc.nextSlot + 1 }) := rfl

private theorem binWideCode_subW_eq (ty : Scalar) (rlo rhi : Nat) (alo ahi blo bhi : Flat.Operand) (alloc : Alloc) :
    binWideCode .subW ty rlo rhi alo ahi blo bhi alloc =
      .ok (seqs [.bin alloc.nextSlot .ult alo blo, .bin rlo .sub alo blo, .bin rhi .sub ahi bhi,
          .bin rhi .sub (.slot rhi) (.slot alloc.nextSlot)],
        { alloc with nextSlot := alloc.nextSlot + 1 }) := rfl

public theorem binWide_sub_reaches {ctx : Flat.Ctx 32} {alloc after : Alloc} {code : Flat.Stmt}
    {op : Core.BinOp} {ty : Scalar} {rlo rhi : Nat} {alo ahi blo bhi : Flat.Operand}
    {st : Flat.State 32} {a b : Nat} {v : Val}
    (hop : op = .sub ∨ op = .subW)
    (hty : ty = .u64 ∨ ty = .i64)
    (lowered : binWideCode op ty rlo rhi alo ahi blo bhi alloc = .ok (code, after))
    (hrlo_lt : rlo < alloc.nextSlot) (hrhi_lt : rhi < alloc.nextSlot) (hrNe : rlo ≠ rhi)
    (aloBelow : ∀ m ∈ operandSlots alo, m < alloc.nextSlot)
    (ahiBelow : ∀ m ∈ operandSlots ahi, m < alloc.nextSlot)
    (bloBelow : ∀ m ∈ operandSlots blo, m < alloc.nextSlot)
    (bhiBelow : ∀ m ∈ operandSlots bhi, m < alloc.nextSlot)
    (rloNot : rlo ∉ operandSlots alo ∧ rlo ∉ operandSlots ahi ∧ rlo ∉ operandSlots blo ∧ rlo ∉ operandSlots bhi)
    (rhiNot : rhi ∉ operandSlots alo ∧ rhi ∉ operandSlots ahi ∧ rhi ∉ operandSlots blo ∧ rhi ∉ operandSlots bhi)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (halo : alo.eval st.frame = BitVec.ofNat 32 (a % 2 ^ 32))
    (hahi : ahi.eval st.frame = BitVec.ofNat 32 (a / 2 ^ 32))
    (hblo : blo.eval st.frame = BitVec.ofNat 32 (b % 2 ^ 32))
    (hbhi : bhi.eval st.frame = BitVec.ofNat 32 (b / 2 ^ 32))
    (happly : Core.BinOp.apply .w32 op ty a b = some v) :
    ∃ st', alloc.nextSlot ≤ after.nextSlot ∧ alloc.work ≤ after.work ∧
      Reaches ctx code st st' ∧
      (∀ k < alloc.nextSlot, k ≠ rlo → k ≠ rhi → st'.frame.slots k = st.frame.slots k) ∧
      st'.frame.dataAddr = st.frame.dataAddr ∧ st'.mem = st.mem ∧ st'.world = st.world ∧
      st'.cost = st.cost + (after.work - alloc.work) ∧
      st'.frame.slots rlo = BitVec.ofNat 32 (valNumber v % 2 ^ 32) ∧
      st'.frame.slots rhi = BitVec.ofNat 32 (valNumber v / 2 ^ 32) := by
  have h64 := two_pow_64; have h32 := two_pow_32
  have hop_eval := @binWide_hop_eval st
  have hval : valNumber v = (a + 2 ^ 64 - b) % 2 ^ 64 := by
    rcases hop with rfl | rfl
    · exact binWide_res_sub hty ha hb happly
    · exact binWide_res_subW hty happly
  have ⟨hcode, hafter⟩ :
      seqs [.bin alloc.nextSlot .ult alo blo, .bin rlo .sub alo blo, .bin rhi .sub ahi bhi,
        .bin rhi .sub (.slot rhi) (.slot alloc.nextSlot)] = code ∧
      { alloc with nextSlot := alloc.nextSlot + 1 } = after := by
    rcases hop with rfl | rfl
    · rw [binWideCode_sub_eq] at lowered; exact Prod.mk.inj (Except.ok.inj lowered)
    · rw [binWideCode_subW_eq] at lowered; exact Prod.mk.inj (Except.ok.inj lowered)
  let brw := alloc.nextSlot
  have b1 := Reaches.bin (ctx := ctx) st brw .ult alo blo
  let s1 := { st with frame := st.frame.set brw (Flat.BinOp.ult.eval (alo.eval st.frame) (blo.eval st.frame)) }
  have b2 := Reaches.bin (ctx := ctx) s1 rlo .sub alo blo
  let s2 := { s1 with frame := s1.frame.set rlo (Flat.BinOp.sub.eval (alo.eval s1.frame) (blo.eval s1.frame)) }
  have b3 := Reaches.bin (ctx := ctx) s2 rhi .sub ahi bhi
  let s3 := { s2 with frame := s2.frame.set rhi (Flat.BinOp.sub.eval (ahi.eval s2.frame) (bhi.eval s2.frame)) }
  have b4 := Reaches.bin (ctx := ctx) s3 rhi .sub (.slot rhi) (.slot brw)
  let s4 := { s3 with frame := s3.frame.set rhi (Flat.BinOp.sub.eval (s3.frame.slots rhi) (s3.frame.slots brw)) }
  have hreach : Reaches ctx code st s4 := by
    rw [← hcode]
    exact Reaches.seqs_cons b1 (Reaches.seqs_cons b2 (Reaches.seqs_cons b3 (by simpa [seqs] using b4)))
  have halo1 : alo.eval s1.frame = BitVec.ofNat 32 (a % 2 ^ 32) := by
    rw [hop_eval alo s1 aloBelow ⟨rloNot.1, rhiNot.1⟩ (fun k hk _ _ => by simp [s1, Frame.set_slots, show k ≠ brw by omega]), halo]
  have hblo1 : blo.eval s1.frame = BitVec.ofNat 32 (b % 2 ^ 32) := by
    rw [hop_eval blo s1 bloBelow ⟨rloNot.2.2.1, rhiNot.2.2.1⟩ (fun k hk _ _ => by simp [s1, Frame.set_slots, show k ≠ brw by omega]), hblo]
  have hahi2 : ahi.eval s2.frame = BitVec.ofNat 32 (a / 2 ^ 32) := by
    rw [hop_eval ahi s2 ahiBelow ⟨rloNot.2.1, rhiNot.2.1⟩ (fun k hk h1 _ => by
      simp [s2, s1, Frame.set_slots, h1, show k ≠ brw by omega]), hahi]
  have hbhi2 : bhi.eval s2.frame = BitVec.ofNat 32 (b / 2 ^ 32) := by
    rw [hop_eval bhi s2 bhiBelow ⟨rloNot.2.2.2, rhiNot.2.2.2⟩ (fun k hk h1 _ => by
      simp [s2, s1, Frame.set_slots, h1, show k ≠ brw by omega]), hbhi]
  have hsub := sub_borrow_eq a b ha hb
  have hbrw_val : s1.frame.slots brw = if a % 2 ^ 32 < b % 2 ^ 32 then 1#32 else 0#32 := by
    simp only [s1, Frame.set_slots, ↓reduceIte, halo, hblo, Flat.BinOp.eval, BitVec.ult,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 32))]
    split <;> rfl
  refine ⟨s4, by rw [← hafter]; dsimp only; omega,
    by rw [← hafter]; exact Nat.le_refl _, hreach,
    fun k hk h1 h2 => by simp [s4, s3, s2, s1, Frame.set_slots, h1, h2, show k ≠ brw by omega],
    rfl, rfl, rfl, by rw [← hafter]; simp [s4, s3, s2, s1], ?_, ?_⟩
  · simp only [s4, s3, s2, Frame.set_slots, ↓reduceIte, hrNe, hrNe.symm, halo1, hblo1,
      Flat.BinOp.eval, hval]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 32))]
    rw [hsub.1]
  · dsimp only [s4, s3]
    simp only [Frame.set_slots, ↓reduceIte, show rhi ≠ brw by omega, show brw ≠ rhi by omega,
      show brw ≠ rlo by omega, Flat.Operand.eval.eq_1]
    have hb2 : s2.frame.slots brw = s1.frame.slots brw := by
      dsimp only [s2]; rw [Frame.set_slots, if_neg (by omega)]
    rw [hahi2, hbhi2, hb2, hbrw_val, hval]
    simp only [Flat.BinOp.eval]
    apply BitVec.eq_of_toNat_eq
    have ha2 : a / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (h64 ▸ ha)
    have hb2' : b / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (h64 ▸ hb)
    have h2 := hsub.2
    split
    · rename_i hlt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2',
        show (1#32).toNat = 1 by decide]
      rw [if_pos hlt] at h2
      rw [h2, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (h64 ▸ Nat.mod_lt _ (by decide)))]
    · rename_i hlt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2',
        show (0#32).toNat = 0 by decide]
      rw [if_neg hlt] at h2
      rw [h2, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (h64 ▸ Nat.mod_lt _ (by decide)))]
public theorem binWide_mul_reaches {ctx : Flat.Ctx 32} {alloc after : Alloc} {code : Flat.Stmt}
    {op : Core.BinOp} {ty : Scalar} {rlo rhi : Nat} {alo ahi blo bhi : Flat.Operand}
    {st : Flat.State 32} {a b : Nat} {v : Val}
    (hop : op = .mul ∨ op = .mulW)
    (hty : ty = .u64 ∨ ty = .i64)
    (lowered : binWideCode op ty rlo rhi alo ahi blo bhi alloc = .ok (code, after))
    (hrlo_lt : rlo < alloc.nextSlot) (hrhi_lt : rhi < alloc.nextSlot) (hrNe : rlo ≠ rhi)
    (aloBelow : ∀ m ∈ operandSlots alo, m < alloc.nextSlot)
    (ahiBelow : ∀ m ∈ operandSlots ahi, m < alloc.nextSlot)
    (bloBelow : ∀ m ∈ operandSlots blo, m < alloc.nextSlot)
    (bhiBelow : ∀ m ∈ operandSlots bhi, m < alloc.nextSlot)
    (rloNot : rlo ∉ operandSlots alo ∧ rlo ∉ operandSlots ahi ∧ rlo ∉ operandSlots blo ∧ rlo ∉ operandSlots bhi)
    (rhiNot : rhi ∉ operandSlots alo ∧ rhi ∉ operandSlots ahi ∧ rhi ∉ operandSlots blo ∧ rhi ∉ operandSlots bhi)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (halo : alo.eval st.frame = BitVec.ofNat 32 (a % 2 ^ 32))
    (hahi : ahi.eval st.frame = BitVec.ofNat 32 (a / 2 ^ 32))
    (hblo : blo.eval st.frame = BitVec.ofNat 32 (b % 2 ^ 32))
    (hbhi : bhi.eval st.frame = BitVec.ofNat 32 (b / 2 ^ 32))
    (happly : Core.BinOp.apply .w32 op ty a b = some v) :
    ∃ st', alloc.nextSlot ≤ after.nextSlot ∧ alloc.work ≤ after.work ∧
      Reaches ctx code st st' ∧
      (∀ k < alloc.nextSlot, k ≠ rlo → k ≠ rhi → st'.frame.slots k = st.frame.slots k) ∧
      st'.frame.dataAddr = st.frame.dataAddr ∧ st'.mem = st.mem ∧ st'.world = st.world ∧
      st'.cost = st.cost + (after.work - alloc.work) ∧
      st'.frame.slots rlo = BitVec.ofNat 32 (valNumber v % 2 ^ 32) ∧
      st'.frame.slots rhi = BitVec.ofNat 32 (valNumber v / 2 ^ 32) := by
  have h64 := two_pow_64; have h32 := two_pow_32
  have hop_eval := @binWide_hop_eval st
  have hval : valNumber v = (a * b) % 2 ^ 64 := by
    rcases hop with rfl | rfl
    · exact binWide_res_mul hty happly
    · rcases hty with rfl | rfl <;>
        (simp [Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed, Core.BinOp.isSigned,
          Scalar.hasWrap, Scalar.size, Scalar.result] at happly; cases happly; rfl)
  have ⟨hcode, hafter⟩ :
      seqs [.bin rlo .mul alo blo, .bin alloc.nextSlot .mulhu alo blo,
        .bin (alloc.nextSlot + 1) .mul alo bhi, .bin (alloc.nextSlot + 2) .mul ahi blo,
        .bin rhi .add (.slot alloc.nextSlot) (.slot (alloc.nextSlot + 1)),
        .bin rhi .add (.slot rhi) (.slot (alloc.nextSlot + 2))] = code ∧
      { alloc with nextSlot := alloc.nextSlot + 3 } = after := by
    rcases hop with rfl | rfl <;> exact Prod.mk.inj (Except.ok.inj lowered)
  let p0 := alloc.nextSlot
  let p1 := alloc.nextSlot + 1
  let p2 := alloc.nextSlot + 2
  have b1 := Reaches.bin (ctx := ctx) st rlo .mul alo blo
  let s1 := { st with frame := st.frame.set rlo (Flat.BinOp.mul.eval (alo.eval st.frame) (blo.eval st.frame)) }
  have b2 := Reaches.bin (ctx := ctx) s1 p0 .mulhu alo blo
  let s2 := { s1 with frame := s1.frame.set p0 (Flat.BinOp.mulhu.eval (alo.eval s1.frame) (blo.eval s1.frame)) }
  have b3 := Reaches.bin (ctx := ctx) s2 p1 .mul alo bhi
  let s3 := { s2 with frame := s2.frame.set p1 (Flat.BinOp.mul.eval (alo.eval s2.frame) (bhi.eval s2.frame)) }
  have b4 := Reaches.bin (ctx := ctx) s3 p2 .mul ahi blo
  let s4 := { s3 with frame := s3.frame.set p2 (Flat.BinOp.mul.eval (ahi.eval s3.frame) (blo.eval s3.frame)) }
  have b5 := Reaches.bin (ctx := ctx) s4 rhi .add (.slot p0) (.slot p1)
  let s5 := { s4 with frame := s4.frame.set rhi (Flat.BinOp.add.eval (s4.frame.slots p0) (s4.frame.slots p1)) }
  have b6 := Reaches.bin (ctx := ctx) s5 rhi .add (.slot rhi) (.slot p2)
  let s6 := { s5 with frame := s5.frame.set rhi (Flat.BinOp.add.eval (s5.frame.slots rhi) (s5.frame.slots p2)) }
  have hreach : Reaches ctx code st s6 := by
    rw [← hcode]
    exact Reaches.seqs_cons b1 (Reaches.seqs_cons b2 (Reaches.seqs_cons b3
      (Reaches.seqs_cons b4 (Reaches.seqs_cons b5 (by simpa [seqs] using b6)))))
  have halo1 : alo.eval s1.frame = BitVec.ofNat 32 (a % 2 ^ 32) := by
    rw [hop_eval alo s1 aloBelow ⟨rloNot.1, rhiNot.1⟩ (fun k _ h1 _ => by simp [s1, Frame.set_slots, h1]), halo]
  have hblo1 : blo.eval s1.frame = BitVec.ofNat 32 (b % 2 ^ 32) := by
    rw [hop_eval blo s1 bloBelow ⟨rloNot.2.2.1, rhiNot.2.2.1⟩ (fun k _ h1 _ => by simp [s1, Frame.set_slots, h1]), hblo]
  have halo2 : alo.eval s2.frame = BitVec.ofNat 32 (a % 2 ^ 32) := by
    rw [hop_eval alo s2 aloBelow ⟨rloNot.1, rhiNot.1⟩ (fun k hk h1 _ => by simp [s2, s1, Frame.set_slots, h1, show k ≠ p0 by omega]), halo]
  have hbhi2 : bhi.eval s2.frame = BitVec.ofNat 32 (b / 2 ^ 32) := by
    rw [hop_eval bhi s2 bhiBelow ⟨rloNot.2.2.2, rhiNot.2.2.2⟩ (fun k hk h1 _ => by simp [s2, s1, Frame.set_slots, h1, show k ≠ p0 by omega]), hbhi]
  have hahi3 : ahi.eval s3.frame = BitVec.ofNat 32 (a / 2 ^ 32) := by
    rw [hop_eval ahi s3 ahiBelow ⟨rloNot.2.1, rhiNot.2.1⟩ (fun k hk h1 _ => by simp [s3, s2, s1, Frame.set_slots, h1, show k ≠ p0 by omega, show k ≠ p1 by omega]), hahi]
  have hblo3 : blo.eval s3.frame = BitVec.ofNat 32 (b % 2 ^ 32) := by
    rw [hop_eval blo s3 bloBelow ⟨rloNot.2.2.1, rhiNot.2.2.1⟩ (fun k hk h1 _ => by simp [s3, s2, s1, Frame.set_slots, h1, show k ≠ p0 by omega, show k ≠ p1 by omega]), hblo]
  have hmul := mul_wide_eq a b ha hb
  refine ⟨s6, by rw [← hafter]; dsimp only; omega,
    by rw [← hafter]; exact Nat.le_refl _, hreach,
    fun k hk h1 h2 => by simp [s6, s5, s4, s3, s2, s1, Frame.set_slots, h1, h2, show k ≠ p0 by omega, show k ≠ p1 by omega, show k ≠ p2 by omega],
    rfl, rfl, rfl, by rw [← hafter]; simp [s6, s5, s4, s3, s2, s1], ?_, ?_⟩
  · simp only [s6, s5, s4, s3, s2, s1, Frame.set_slots, ↓reduceIte, hrNe, hrNe.symm,
      show rlo ≠ p0 by omega, show rlo ≠ p1 by omega, show rlo ≠ p2 by omega,
      halo, hblo, Flat.BinOp.eval, hval]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 32))]
    rw [hmul.1]
  · have hs4_p0 : s4.frame.slots p0 = Flat.BinOp.mulhu.eval (alo.eval s1.frame) (blo.eval s1.frame) := by
      simp [s4, s3, s2, Frame.set_slots, show p0 ≠ p2 by omega, show p0 ≠ p1 by omega]
    have hs4_p1 : s4.frame.slots p1 = Flat.BinOp.mul.eval (alo.eval s2.frame) (bhi.eval s2.frame) := by
      simp [s4, s3, Frame.set_slots, show p1 ≠ p2 by omega]
    have hs5_p2 : s5.frame.slots p2 = Flat.BinOp.mul.eval (ahi.eval s3.frame) (blo.eval s3.frame) := by
      simp [s5, s4, Frame.set_slots, show p2 ≠ rhi by omega]
    simp only [s6, Frame.set_slots, ↓reduceIte, show rhi ≠ p2 by omega, show p2 ≠ rhi by omega,
      Flat.Operand.eval.eq_1, hs5_p2, halo1, hblo1, halo2, hbhi2, hahi3, hblo3,
      Flat.BinOp.eval, hval]
    simp only [s5, Frame.set_slots, ↓reduceIte, Flat.Operand.eval.eq_1, hs4_p0, hs4_p1,
      halo1, hblo1, halo2, hbhi2, hahi3, hblo3, Flat.BinOp.eval]
    apply BitVec.eq_of_toNat_eq
    have ha1 : a % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have hb1 : b % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have ha2 : a / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (h64 ▸ ha)
    have hb2 : b / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (h64 ▸ hb)
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2,
      Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha1 hb1))]
    rw [← hmul.2, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
public theorem binWide_mulHi_reaches {ctx : Flat.Ctx 32} {alloc after : Alloc} {code : Flat.Stmt}
    {ty : Scalar} {rlo rhi : Nat} {alo ahi blo bhi : Flat.Operand}
    {st : Flat.State 32} {a b : Nat} {v : Val}
    (hty : ty = .u64 ∨ ty = .i64)
    (lowered : binWideCode .mulHi ty rlo rhi alo ahi blo bhi alloc = .ok (code, after))
    (hrlo_lt : rlo < alloc.nextSlot) (hrhi_lt : rhi < alloc.nextSlot) (hrNe : rlo ≠ rhi)
    (aloBelow : ∀ m ∈ operandSlots alo, m < alloc.nextSlot)
    (ahiBelow : ∀ m ∈ operandSlots ahi, m < alloc.nextSlot)
    (bloBelow : ∀ m ∈ operandSlots blo, m < alloc.nextSlot)
    (bhiBelow : ∀ m ∈ operandSlots bhi, m < alloc.nextSlot)
    (rloNot : rlo ∉ operandSlots alo ∧ rlo ∉ operandSlots ahi ∧ rlo ∉ operandSlots blo ∧ rlo ∉ operandSlots bhi)
    (rhiNot : rhi ∉ operandSlots alo ∧ rhi ∉ operandSlots ahi ∧ rhi ∉ operandSlots blo ∧ rhi ∉ operandSlots bhi)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (halo : alo.eval st.frame = BitVec.ofNat 32 (a % 2 ^ 32))
    (hahi : ahi.eval st.frame = BitVec.ofNat 32 (a / 2 ^ 32))
    (hblo : blo.eval st.frame = BitVec.ofNat 32 (b % 2 ^ 32))
    (hbhi : bhi.eval st.frame = BitVec.ofNat 32 (b / 2 ^ 32))
    (happly : Core.BinOp.apply .w32 .mulHi ty a b = some v) :
    ∃ st', alloc.nextSlot ≤ after.nextSlot ∧ alloc.work ≤ after.work ∧
      Reaches ctx code st st' ∧
      (∀ k < alloc.nextSlot, k ≠ rlo → k ≠ rhi → st'.frame.slots k = st.frame.slots k) ∧
      st'.frame.dataAddr = st.frame.dataAddr ∧ st'.mem = st.mem ∧ st'.world = st.world ∧
      st'.cost = st.cost + (after.work - alloc.work) ∧
      st'.frame.slots rlo = BitVec.ofNat 32 (valNumber v % 2 ^ 32) ∧
      st'.frame.slots rhi = BitVec.ofNat 32 (valNumber v / 2 ^ 32) := by
  have h64 := two_pow_64; have h32 := two_pow_32
  have hop_eval := @binWide_hop_eval st
  have hval : valNumber v = a * b / 2 ^ 64 := by
    rcases hty with rfl | rfl
    · simp [Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed, Core.BinOp.isSigned,
        Scalar.size, Scalar.result] at happly
      subst happly; rfl
    · simp [Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed, Core.BinOp.isSigned,
        Scalar.size, Scalar.result] at happly
  obtain ⟨hcode, hafter⟩ := Prod.mk.inj (Except.ok.inj lowered)
  let p00h := alloc.nextSlot
  let p01l := alloc.nextSlot + 1
  let p01h := alloc.nextSlot + 2
  let p10l := alloc.nextSlot + 3
  let p10h := alloc.nextSlot + 4
  let p11l := alloc.nextSlot + 5
  let p11h := alloc.nextSlot + 6
  let s1 := alloc.nextSlot + 7
  let c1 := alloc.nextSlot + 8
  let s2 := alloc.nextSlot + 9
  let c2 := alloc.nextSlot + 10
  let cmid := alloc.nextSlot + 11
  let t1 := alloc.nextSlot + 12
  let d1 := alloc.nextSlot + 13
  let t2 := alloc.nextSlot + 14
  let d2 := alloc.nextSlot + 15
  let d3 := alloc.nextSlot + 16
  let chi := alloc.nextSlot + 17
  have hbelow_all : ∀ k m, k < alloc.nextSlot → m ≥ alloc.nextSlot → k ≠ m := fun k m hk hm => by omega
  have b_p00h := Reaches.bin (ctx := ctx) st p00h .mulhu alo blo
  let f1 := { st with frame := st.frame.set p00h (Flat.BinOp.mulhu.eval (alo.eval st.frame) (blo.eval st.frame)) }
  have b_p01l := Reaches.bin (ctx := ctx) f1 p01l .mul alo bhi
  let f2 := { f1 with frame := f1.frame.set p01l (Flat.BinOp.mul.eval (alo.eval f1.frame) (bhi.eval f1.frame)) }
  have b_p01h := Reaches.bin (ctx := ctx) f2 p01h .mulhu alo bhi
  let f3 := { f2 with frame := f2.frame.set p01h (Flat.BinOp.mulhu.eval (alo.eval f2.frame) (bhi.eval f2.frame)) }
  have b_p10l := Reaches.bin (ctx := ctx) f3 p10l .mul ahi blo
  let f4 := { f3 with frame := f3.frame.set p10l (Flat.BinOp.mul.eval (ahi.eval f3.frame) (blo.eval f3.frame)) }
  have b_p10h := Reaches.bin (ctx := ctx) f4 p10h .mulhu ahi blo
  let f5 := { f4 with frame := f4.frame.set p10h (Flat.BinOp.mulhu.eval (ahi.eval f4.frame) (blo.eval f4.frame)) }
  have b_p11l := Reaches.bin (ctx := ctx) f5 p11l .mul ahi bhi
  let f6 := { f5 with frame := f5.frame.set p11l (Flat.BinOp.mul.eval (ahi.eval f5.frame) (bhi.eval f5.frame)) }
  have b_p11h := Reaches.bin (ctx := ctx) f6 p11h .mulhu ahi bhi
  let f7 := { f6 with frame := f6.frame.set p11h (Flat.BinOp.mulhu.eval (ahi.eval f6.frame) (bhi.eval f6.frame)) }
  have b_s1 := Reaches.bin (ctx := ctx) f7 s1 .add (.slot p00h) (.slot p01l)
  let f8 := { f7 with frame := f7.frame.set s1 (Flat.BinOp.add.eval (f7.frame.slots p00h) (f7.frame.slots p01l)) }
  have b_c1 := Reaches.bin (ctx := ctx) f8 c1 .ult (.slot s1) (.slot p00h)
  let f9 := { f8 with frame := f8.frame.set c1 (Flat.BinOp.ult.eval (f8.frame.slots s1) (f8.frame.slots p00h)) }
  have b_s2 := Reaches.bin (ctx := ctx) f9 s2 .add (.slot s1) (.slot p10l)
  let f10 := { f9 with frame := f9.frame.set s2 (Flat.BinOp.add.eval (f9.frame.slots s1) (f9.frame.slots p10l)) }
  have b_c2 := Reaches.bin (ctx := ctx) f10 c2 .ult (.slot s2) (.slot s1)
  let f11 := { f10 with frame := f10.frame.set c2 (Flat.BinOp.ult.eval (f10.frame.slots s2) (f10.frame.slots s1)) }
  have b_cmid := Reaches.bin (ctx := ctx) f11 cmid .add (.slot c1) (.slot c2)
  let f12 := { f11 with frame := f11.frame.set cmid (Flat.BinOp.add.eval (f11.frame.slots c1) (f11.frame.slots c2)) }
  have b_t1 := Reaches.bin (ctx := ctx) f12 t1 .add (.slot p01h) (.slot p10h)
  let f13 := { f12 with frame := f12.frame.set t1 (Flat.BinOp.add.eval (f12.frame.slots p01h) (f12.frame.slots p10h)) }
  have b_d1 := Reaches.bin (ctx := ctx) f13 d1 .ult (.slot t1) (.slot p01h)
  let f14 := { f13 with frame := f13.frame.set d1 (Flat.BinOp.ult.eval (f13.frame.slots t1) (f13.frame.slots p01h)) }
  have b_t2 := Reaches.bin (ctx := ctx) f14 t2 .add (.slot t1) (.slot p11l)
  let f15 := { f14 with frame := f14.frame.set t2 (Flat.BinOp.add.eval (f14.frame.slots t1) (f14.frame.slots p11l)) }
  have b_d2 := Reaches.bin (ctx := ctx) f15 d2 .ult (.slot t2) (.slot t1)
  let f16 := { f15 with frame := f15.frame.set d2 (Flat.BinOp.ult.eval (f15.frame.slots t2) (f15.frame.slots t1)) }
  have b_rlo := Reaches.bin (ctx := ctx) f16 rlo .add (.slot t2) (.slot cmid)
  let f17 := { f16 with frame := f16.frame.set rlo (Flat.BinOp.add.eval (f16.frame.slots t2) (f16.frame.slots cmid)) }
  have b_d3 := Reaches.bin (ctx := ctx) f17 d3 .ult (.slot rlo) (.slot t2)
  let f18 := { f17 with frame := f17.frame.set d3 (Flat.BinOp.ult.eval (f17.frame.slots rlo) (f17.frame.slots t2)) }
  have b_chi1 := Reaches.bin (ctx := ctx) f18 chi .add (.slot d1) (.slot d2)
  let f19 := { f18 with frame := f18.frame.set chi (Flat.BinOp.add.eval (f18.frame.slots d1) (f18.frame.slots d2)) }
  have b_chi2 := Reaches.bin (ctx := ctx) f19 chi .add (.slot chi) (.slot d3)
  let f20 := { f19 with frame := f19.frame.set chi (Flat.BinOp.add.eval (f19.frame.slots chi) (f19.frame.slots d3)) }
  have b_rhi := Reaches.bin (ctx := ctx) f20 rhi .add (.slot p11h) (.slot chi)
  let f21 := { f20 with frame := f20.frame.set rhi (Flat.BinOp.add.eval (f20.frame.slots p11h) (f20.frame.slots chi)) }
  have hreach : Reaches ctx code st f21 := by
    rw [← hcode]
    exact Reaches.seqs_cons b_p00h (Reaches.seqs_cons b_p01l (Reaches.seqs_cons b_p01h
      (Reaches.seqs_cons b_p10l (Reaches.seqs_cons b_p10h (Reaches.seqs_cons b_p11l
        (Reaches.seqs_cons b_p11h (Reaches.seqs_cons b_s1 (Reaches.seqs_cons b_c1
          (Reaches.seqs_cons b_s2 (Reaches.seqs_cons b_c2 (Reaches.seqs_cons b_cmid
            (Reaches.seqs_cons b_t1 (Reaches.seqs_cons b_d1 (Reaches.seqs_cons b_t2
              (Reaches.seqs_cons b_d2 (Reaches.seqs_cons b_rlo (Reaches.seqs_cons b_d3
                (Reaches.seqs_cons b_chi1 (Reaches.seqs_cons b_chi2
                  (by simpa [seqs] using b_rhi))))))))))))))))))))
  have hpres_pre : ∀ k < alloc.nextSlot, f7.frame.slots k = st.frame.slots k := by
    intro k hk
    simp [f7, f6, f5, f4, f3, f2, f1, Frame.set_slots,
      show k ≠ p00h by omega, show k ≠ p01l by omega, show k ≠ p01h by omega,
      show k ≠ p10l by omega, show k ≠ p10h by omega, show k ≠ p11l by omega,
      show k ≠ p11h by omega]

  have ha1 : a % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hb1 : b % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have ha2 : a / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (h64 ▸ ha)
  have hb2 : b / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (h64 ▸ hb)
  have hf1_p00h : f1.frame.slots p00h = BitVec.ofNat 32 ((a % 2 ^ 32 * (b % 2 ^ 32)) / 2 ^ 32) := by
    simp only [f1, Frame.set_slots, ↓reduceIte, halo, hblo, Flat.BinOp.eval]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1]
  have hf2_p01l : f2.frame.slots p01l = BitVec.ofNat 32 ((a % 2 ^ 32 * (b / 2 ^ 32)) % 2 ^ 32) := by
    have ha_f1 : alo.eval f1.frame = alo.eval st.frame := hop_eval alo f1 aloBelow ⟨rloNot.1, rhiNot.1⟩ (fun k _ _ _ => by simp [f1, Frame.set_slots, show k ≠ p00h by omega])
    have hb_f1 : bhi.eval f1.frame = bhi.eval st.frame := hop_eval bhi f1 bhiBelow ⟨rloNot.2.2.2, rhiNot.2.2.2⟩ (fun k _ _ _ => by simp [f1, Frame.set_slots, show k ≠ p00h by omega])
    simp only [f2, Frame.set_slots, ↓reduceIte, ha_f1, hb_f1, halo, hbhi, Flat.BinOp.eval]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb2]
  have hf3_p01h : f3.frame.slots p01h = BitVec.ofNat 32 ((a % 2 ^ 32 * (b / 2 ^ 32)) / 2 ^ 32) := by
    have ha_f2 : alo.eval f2.frame = alo.eval st.frame := hop_eval alo f2 aloBelow ⟨rloNot.1, rhiNot.1⟩ (fun k _ _ _ => by simp [f2, f1, Frame.set_slots, show k ≠ p00h by omega, show k ≠ p01l by omega])
    have hb_f2 : bhi.eval f2.frame = bhi.eval st.frame := hop_eval bhi f2 bhiBelow ⟨rloNot.2.2.2, rhiNot.2.2.2⟩ (fun k _ _ _ => by simp [f2, f1, Frame.set_slots, show k ≠ p00h by omega, show k ≠ p01l by omega])
    simp only [f3, Frame.set_slots, ↓reduceIte, ha_f2, hb_f2, halo, hbhi, Flat.BinOp.eval]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb2]
  have hf4_p10l : f4.frame.slots p10l = BitVec.ofNat 32 ((a / 2 ^ 32 * (b % 2 ^ 32)) % 2 ^ 32) := by
    have ha_f3 : ahi.eval f3.frame = ahi.eval st.frame := hop_eval ahi f3 ahiBelow ⟨rloNot.2.1, rhiNot.2.1⟩ (fun k _ _ _ => by simp [f3, f2, f1, Frame.set_slots, show k ≠ p00h by omega, show k ≠ p01l by omega, show k ≠ p01h by omega])
    have hb_f3 : blo.eval f3.frame = blo.eval st.frame := hop_eval blo f3 bloBelow ⟨rloNot.2.2.1, rhiNot.2.2.1⟩ (fun k _ _ _ => by simp [f3, f2, f1, Frame.set_slots, show k ≠ p00h by omega, show k ≠ p01l by omega, show k ≠ p01h by omega])
    simp only [f4, Frame.set_slots, ↓reduceIte, ha_f3, hb_f3, hahi, hblo, Flat.BinOp.eval]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb1]
  have hf5_p10h : f5.frame.slots p10h = BitVec.ofNat 32 ((a / 2 ^ 32 * (b % 2 ^ 32)) / 2 ^ 32) := by
    have ha_f4 : ahi.eval f4.frame = ahi.eval st.frame := hop_eval ahi f4 ahiBelow ⟨rloNot.2.1, rhiNot.2.1⟩ (fun k _ _ _ => by simp [f4, f3, f2, f1, Frame.set_slots, show k ≠ p00h by omega, show k ≠ p01l by omega, show k ≠ p01h by omega, show k ≠ p10l by omega])
    have hb_f4 : blo.eval f4.frame = blo.eval st.frame := hop_eval blo f4 bloBelow ⟨rloNot.2.2.1, rhiNot.2.2.1⟩ (fun k _ _ _ => by simp [f4, f3, f2, f1, Frame.set_slots, show k ≠ p00h by omega, show k ≠ p01l by omega, show k ≠ p01h by omega, show k ≠ p10l by omega])
    simp only [f5, Frame.set_slots, ↓reduceIte, ha_f4, hb_f4, hahi, hblo, Flat.BinOp.eval]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb1]
  have hf6_p11l : f6.frame.slots p11l = BitVec.ofNat 32 ((a / 2 ^ 32 * (b / 2 ^ 32)) % 2 ^ 32) := by
    have ha_f5 : ahi.eval f5.frame = ahi.eval st.frame := hop_eval ahi f5 ahiBelow ⟨rloNot.2.1, rhiNot.2.1⟩ (fun k _ _ _ => by simp [f5, f4, f3, f2, f1, Frame.set_slots, show k ≠ p00h by omega, show k ≠ p01l by omega, show k ≠ p01h by omega, show k ≠ p10l by omega, show k ≠ p10h by omega])
    have hb_f5 : bhi.eval f5.frame = bhi.eval st.frame := hop_eval bhi f5 bhiBelow ⟨rloNot.2.2.2, rhiNot.2.2.2⟩ (fun k _ _ _ => by simp [f5, f4, f3, f2, f1, Frame.set_slots, show k ≠ p00h by omega, show k ≠ p01l by omega, show k ≠ p01h by omega, show k ≠ p10l by omega, show k ≠ p10h by omega])
    simp only [f6, Frame.set_slots, ↓reduceIte, ha_f5, hb_f5, hahi, hbhi, Flat.BinOp.eval]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2]
  have hf7_p11h : f7.frame.slots p11h = BitVec.ofNat 32 ((a / 2 ^ 32 * (b / 2 ^ 32)) / 2 ^ 32) := by
    have ha_f6 : ahi.eval f6.frame = ahi.eval st.frame := hop_eval ahi f6 ahiBelow ⟨rloNot.2.1, rhiNot.2.1⟩ (fun k _ _ _ => by simp [f6, f5, f4, f3, f2, f1, Frame.set_slots, show k ≠ p00h by omega, show k ≠ p01l by omega, show k ≠ p01h by omega, show k ≠ p10l by omega, show k ≠ p10h by omega, show k ≠ p11l by omega])
    have hb_f6 : bhi.eval f6.frame = bhi.eval st.frame := hop_eval bhi f6 bhiBelow ⟨rloNot.2.2.2, rhiNot.2.2.2⟩ (fun k _ _ _ => by simp [f6, f5, f4, f3, f2, f1, Frame.set_slots, show k ≠ p00h by omega, show k ≠ p01l by omega, show k ≠ p01h by omega, show k ≠ p10l by omega, show k ≠ p10h by omega, show k ≠ p11l by omega])
    simp only [f7, Frame.set_slots, ↓reduceIte, ha_f6, hb_f6, hahi, hbhi, Flat.BinOp.eval]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2]
  have hf7_p00h : f7.frame.slots p00h = BitVec.ofNat 32 ((a % 2 ^ 32 * (b % 2 ^ 32)) / 2 ^ 32) := by
    simp only [f7, f6, f5, f4, f3, f2, Frame.set_slots, show p00h ≠ p11h by omega, show p00h ≠ p11l by omega,
      show p00h ≠ p10h by omega, show p00h ≠ p10l by omega, show p00h ≠ p01h by omega, show p00h ≠ p01l by omega,
      ↓reduceIte, hf1_p00h]
  have hf7_p01l : f7.frame.slots p01l = BitVec.ofNat 32 ((a % 2 ^ 32 * (b / 2 ^ 32)) % 2 ^ 32) := by
    simp only [f7, f6, f5, f4, f3, Frame.set_slots, show p01l ≠ p11h by omega, show p01l ≠ p11l by omega,
      show p01l ≠ p10h by omega, show p01l ≠ p10l by omega, show p01l ≠ p01h by omega, ↓reduceIte, hf2_p01l]
  have hf7_p01h : f7.frame.slots p01h = BitVec.ofNat 32 ((a % 2 ^ 32 * (b / 2 ^ 32)) / 2 ^ 32) := by
    simp only [f7, f6, f5, f4, Frame.set_slots, show p01h ≠ p11h by omega, show p01h ≠ p11l by omega,
      show p01h ≠ p10h by omega, show p01h ≠ p10l by omega, ↓reduceIte, hf3_p01h]
  have hf7_p10l : f7.frame.slots p10l = BitVec.ofNat 32 ((a / 2 ^ 32 * (b % 2 ^ 32)) % 2 ^ 32) := by
    simp only [f7, f6, f5, Frame.set_slots, show p10l ≠ p11h by omega, show p10l ≠ p11l by omega,
      show p10l ≠ p10h by omega, ↓reduceIte, hf4_p10l]
  have hf7_p10h : f7.frame.slots p10h = BitVec.ofNat 32 ((a / 2 ^ 32 * (b % 2 ^ 32)) / 2 ^ 32) := by
    simp only [f7, f6, Frame.set_slots, show p10h ≠ p11h by omega, show p10h ≠ p11l by omega, ↓reduceIte, hf5_p10h]
  have hf7_p11l : f7.frame.slots p11l = BitVec.ofNat 32 ((a / 2 ^ 32 * (b / 2 ^ 32)) % 2 ^ 32) := by
    simp only [f7, Frame.set_slots, show p11l ≠ p11h by omega, ↓reduceIte, hf6_p11l]
  let p00h_v := (a % 2 ^ 32 * (b % 2 ^ 32)) / 2 ^ 32
  let p01l_v := (a % 2 ^ 32 * (b / 2 ^ 32)) % 2 ^ 32
  let p01h_v := (a % 2 ^ 32 * (b / 2 ^ 32)) / 2 ^ 32
  let p10l_v := (a / 2 ^ 32 * (b % 2 ^ 32)) % 2 ^ 32
  let p10h_v := (a / 2 ^ 32 * (b % 2 ^ 32)) / 2 ^ 32
  let p11l_v := (a / 2 ^ 32 * (b / 2 ^ 32)) % 2 ^ 32
  let p11h_v := (a / 2 ^ 32 * (b / 2 ^ 32)) / 2 ^ 32
  let s1_v := (p00h_v + p01l_v) % 2 ^ 32
  let c1_v := if s1_v < p00h_v then 1 else 0
  let s2_v := (s1_v + p10l_v) % 2 ^ 32
  let c2_v := if s2_v < s1_v then 1 else 0
  let cmid_v := (c1_v + c2_v) % 2 ^ 32
  let t1_v := (p01h_v + p10h_v) % 2 ^ 32
  let d1_v := if t1_v < p01h_v then 1 else 0
  let t2_v := (t1_v + p11l_v) % 2 ^ 32
  let d2_v := if t2_v < t1_v then 1 else 0
  let rlo_v := (t2_v + cmid_v) % 2 ^ 32
  let d3_v := if rlo_v < t2_v then 1 else 0
  let chi_v := ((d1_v + d2_v) % 2 ^ 32 + d3_v) % 2 ^ 32
  let rhi_v := (p11h_v + chi_v) % 2 ^ 32
  have hp00h_lt : p00h_v < 2 ^ 32 := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha1 hb1)
  have hp01h_lt : p01h_v < 2 ^ 32 := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha1 hb2)
  have hp10h_lt : p10h_v < 2 ^ 32 := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha2 hb1)
  have hp11h_lt : p11h_v < 2 ^ 32 := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha2 hb2)
  have hp01l_lt : p01l_v < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hp10l_lt : p10l_v < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hp11l_lt : p11l_v < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hs1_lt : s1_v < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hs2_lt : s2_v < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hcmid_lt : cmid_v < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have ht1_lt : t1_v < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have ht2_lt : t2_v < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hrlo_lt' : rlo_v < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hmulHi := mulHi_wide_eq a b ha hb
  have hf8_s1 : f8.frame.slots s1 = BitVec.ofNat 32 s1_v := by
    simp only [f8, Frame.set_slots, ↓reduceIte, hf7_p00h, hf7_p01l, Flat.BinOp.eval]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hp00h_lt, Nat.mod_eq_of_lt hp01l_lt, Nat.mod_eq_of_lt hs1_lt]
  have hf9_c1 : f9.frame.slots c1 = BitVec.ofNat 32 c1_v := by
    simp only [f9, Frame.set_slots, ↓reduceIte, hf8_s1,
      show f8.frame.slots p00h = BitVec.ofNat 32 p00h_v by
        simp [f8, Frame.set_slots, show p00h ≠ s1 by omega]; exact hf7_p00h,
      Flat.BinOp.eval, BitVec.ult, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hs1_lt, Nat.mod_eq_of_lt hp00h_lt]
    dsimp only [c1_v]; split <;> rfl
  have hf10_s2 : f10.frame.slots s2 = BitVec.ofNat 32 s2_v := by
    have hs1' : f9.frame.slots s1 = BitVec.ofNat 32 s1_v := by
      simp [f9, Frame.set_slots, show s1 ≠ c1 by omega]; exact hf8_s1
    have hp10l' : f9.frame.slots p10l = BitVec.ofNat 32 p10l_v := by
      simp [f9, f8, Frame.set_slots, show p10l ≠ c1 by omega, show p10l ≠ s1 by omega]; exact hf7_p10l
    simp only [f10, Frame.set_slots, ↓reduceIte, hs1', hp10l', Flat.BinOp.eval]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hs1_lt, Nat.mod_eq_of_lt hp10l_lt, Nat.mod_eq_of_lt hs2_lt]
  have hf11_c2 : f11.frame.slots c2 = BitVec.ofNat 32 c2_v := by
    have hs1' : f10.frame.slots s1 = BitVec.ofNat 32 s1_v := by
      simp [f10, f9, Frame.set_slots, show s1 ≠ s2 by omega, show s1 ≠ c1 by omega]; exact hf8_s1
    simp only [f11, Frame.set_slots, ↓reduceIte, hf10_s2, hs1', Flat.BinOp.eval, BitVec.ult, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hs2_lt, Nat.mod_eq_of_lt hs1_lt]
    dsimp only [c2_v]; split <;> rfl
  have hf12_cmid : f12.frame.slots cmid = BitVec.ofNat 32 cmid_v := by
    have hc1' : f11.frame.slots c1 = BitVec.ofNat 32 c1_v := by
      simp [f11, f10, Frame.set_slots, show c1 ≠ c2 by omega, show c1 ≠ s2 by omega]; exact hf9_c1
    simp only [f12, Frame.set_slots, ↓reduceIte, hc1', hf11_c2, Flat.BinOp.eval]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by dsimp [c1_v]; split <;> decide : c1_v < 2 ^ 32),
      Nat.mod_eq_of_lt (by dsimp [c2_v]; split <;> decide : c2_v < 2 ^ 32),
      Nat.mod_eq_of_lt hcmid_lt]
  have hf13_t1 : f13.frame.slots t1 = BitVec.ofNat 32 t1_v := by
    have hp01h' : f12.frame.slots p01h = BitVec.ofNat 32 p01h_v := by
      simp [f12, f11, f10, f9, f8, Frame.set_slots, show p01h ≠ cmid by omega,
        show p01h ≠ c2 by omega, show p01h ≠ s2 by omega,
        show p01h ≠ c1 by omega, show p01h ≠ s1 by omega]; exact hf7_p01h
    have hp10h' : f12.frame.slots p10h = BitVec.ofNat 32 p10h_v := by
      simp [f12, f11, f10, f9, f8, Frame.set_slots, show p10h ≠ cmid by omega,
        show p10h ≠ c2 by omega, show p10h ≠ s2 by omega,
        show p10h ≠ c1 by omega, show p10h ≠ s1 by omega]; exact hf7_p10h
    simp only [f13, Frame.set_slots, ↓reduceIte, hp01h', hp10h', Flat.BinOp.eval]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hp01h_lt, Nat.mod_eq_of_lt hp10h_lt, Nat.mod_eq_of_lt ht1_lt]
  have hf14_d1 : f14.frame.slots d1 = BitVec.ofNat 32 d1_v := by
    have hp01h' : f13.frame.slots p01h = BitVec.ofNat 32 p01h_v := by
      simp [f13, f12, f11, f10, f9, f8, Frame.set_slots, show p01h ≠ t1 by omega,
        show p01h ≠ cmid by omega, show p01h ≠ c2 by omega,
        show p01h ≠ s2 by omega, show p01h ≠ c1 by omega,
        show p01h ≠ s1 by omega]; exact hf7_p01h
    simp only [f14, Frame.set_slots, ↓reduceIte, hf13_t1, hp01h', Flat.BinOp.eval, BitVec.ult, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt ht1_lt, Nat.mod_eq_of_lt hp01h_lt]
    dsimp only [d1_v]; split <;> rfl
  have hf15_t2 : f15.frame.slots t2 = BitVec.ofNat 32 t2_v := by
    have ht1' : f14.frame.slots t1 = BitVec.ofNat 32 t1_v := by
      simp [f14, Frame.set_slots, show t1 ≠ d1 by omega]; exact hf13_t1
    have hp11l' : f14.frame.slots p11l = BitVec.ofNat 32 p11l_v := by
      simp [f14, f13, f12, f11, f10, f9, f8, Frame.set_slots, show p11l ≠ d1 by omega,
        show p11l ≠ t1 by omega, show p11l ≠ cmid by omega,
        show p11l ≠ c2 by omega, show p11l ≠ s2 by omega,
        show p11l ≠ c1 by omega, show p11l ≠ s1 by omega]; exact hf7_p11l
    simp only [f15, Frame.set_slots, ↓reduceIte, ht1', hp11l', Flat.BinOp.eval]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt ht1_lt, Nat.mod_eq_of_lt hp11l_lt, Nat.mod_eq_of_lt ht2_lt]
  have hf16_d2 : f16.frame.slots d2 = BitVec.ofNat 32 d2_v := by
    have ht1' : f15.frame.slots t1 = BitVec.ofNat 32 t1_v := by
      simp [f15, f14, Frame.set_slots, show t1 ≠ t2 by omega,
        show t1 ≠ d1 by omega]; exact hf13_t1
    simp only [f16, Frame.set_slots, ↓reduceIte, hf15_t2, ht1', Flat.BinOp.eval, BitVec.ult, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt ht2_lt, Nat.mod_eq_of_lt ht1_lt]
    dsimp only [d2_v]; split <;> rfl
  have hf17_rlo : f17.frame.slots rlo = BitVec.ofNat 32 rlo_v := by
    have ht2' : f16.frame.slots t2 = BitVec.ofNat 32 t2_v := by
      simp [f16, Frame.set_slots, show t2 ≠ d2 by omega]; exact hf15_t2
    have hcmid' : f16.frame.slots cmid = BitVec.ofNat 32 cmid_v := by
      simp [f16, f15, f14, f13, Frame.set_slots, show cmid ≠ d2 by omega,
        show cmid ≠ t2 by omega, show cmid ≠ d1 by omega,
        show cmid ≠ t1 by omega]; exact hf12_cmid
    simp only [f17, Frame.set_slots, ↓reduceIte, ht2', hcmid', Flat.BinOp.eval]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt ht2_lt, Nat.mod_eq_of_lt hcmid_lt, Nat.mod_eq_of_lt hrlo_lt']
  have hf18_d3 : f18.frame.slots d3 = BitVec.ofNat 32 d3_v := by
    have ht2' : f17.frame.slots t2 = BitVec.ofNat 32 t2_v := by
      simp [f17, f16, Frame.set_slots, show t2 ≠ rlo by omega,
        show t2 ≠ d2 by omega]; exact hf15_t2
    simp only [f18, Frame.set_slots, ↓reduceIte, hf17_rlo, ht2', Flat.BinOp.eval, BitVec.ult, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hrlo_lt', Nat.mod_eq_of_lt ht2_lt]
    dsimp only [d3_v]; split <;> rfl
  have hf20_chi : f20.frame.slots chi = BitVec.ofNat 32 chi_v := by
    have hd1' : f18.frame.slots d1 = BitVec.ofNat 32 d1_v := by
      simp [f18, f17, f16, f15, Frame.set_slots, show d1 ≠ d3 by omega,
        show d1 ≠ rlo by omega, show d1 ≠ d2 by omega,
        show d1 ≠ t2 by omega]; exact hf14_d1
    have hd2' : f18.frame.slots d2 = BitVec.ofNat 32 d2_v := by
      simp [f18, f17, Frame.set_slots, show d2 ≠ d3 by omega,
        show d2 ≠ rlo by omega]; exact hf16_d2
    have hf19_chi : f19.frame.slots chi = BitVec.ofNat 32 ((d1_v + d2_v) % 2 ^ 32) := by
      simp only [f19, Frame.set_slots, ↓reduceIte, hd1', hd2', Flat.BinOp.eval]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by dsimp [d1_v]; split <;> decide : d1_v < 2 ^ 32),
        Nat.mod_eq_of_lt (by dsimp [d2_v]; split <;> decide : d2_v < 2 ^ 32),
        Nat.mod_mod]
    have hd3' : f19.frame.slots d3 = BitVec.ofNat 32 d3_v := by
      simp [f19, Frame.set_slots, show d3 ≠ chi by omega]; exact hf18_d3
    simp only [f20, Frame.set_slots, ↓reduceIte, hf19_chi, hd3', Flat.BinOp.eval]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod]
    rw [Nat.mod_eq_of_lt (by dsimp [d3_v]; split <;> decide : d3_v < 2 ^ 32),
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 32))]
  have hpres_f21 : ∀ k < alloc.nextSlot, k ≠ rlo → k ≠ rhi → f21.frame.slots k = st.frame.slots k := by
    intro k hk h1 h2
    simp [f21, f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, Frame.set_slots,
      h1, h2, show k ≠ chi by omega, show k ≠ d3 by omega, show k ≠ d2 by omega,
      show k ≠ t2 by omega, show k ≠ d1 by omega, show k ≠ t1 by omega, show k ≠ cmid by omega,
      show k ≠ c2 by omega, show k ≠ s2 by omega, show k ≠ c1 by omega, show k ≠ s1 by omega,
      hpres_pre k hk]
  refine ⟨f21, by rw [← hafter]; dsimp only; omega,
    by rw [← hafter]; exact Nat.le_refl _, hreach, hpres_f21,
    rfl, rfl, rfl, by rw [show after.work = alloc.work by rw [← hafter], Nat.sub_self, Nat.add_zero], ?_, ?_⟩
  · have hrlo' : f21.frame.slots rlo = BitVec.ofNat 32 rlo_v := by
      simp [f21, f20, f19, f18, Frame.set_slots, hrNe,
        show rlo ≠ chi by omega, show rlo ≠ d3 by omega]; exact hf17_rlo
    rw [hrlo', hval]
    exact congrArg (BitVec.ofNat 32) hmulHi.1
  · have hp11h' : f20.frame.slots p11h = BitVec.ofNat 32 p11h_v := by
      simp [f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, Frame.set_slots,
        show p11h ≠ chi by omega, show p11h ≠ d3 by omega,
        show p11h ≠ rlo by omega, show p11h ≠ d2 by omega,
        show p11h ≠ t2 by omega, show p11h ≠ d1 by omega,
        show p11h ≠ t1 by omega, show p11h ≠ cmid by omega,
        show p11h ≠ c2 by omega, show p11h ≠ s2 by omega,
        show p11h ≠ c1 by omega, show p11h ≠ s1 by omega]; exact hf7_p11h
    simp only [f21, Frame.set_slots, ↓reduceIte, hp11h', hf20_chi, Flat.BinOp.eval, hval]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hp11h_lt, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 32))]
    have hdiv_lt : a * b / 2 ^ 64 / 2 ^ 32 < 2 ^ 32 := by
      rw [h32]
      exact Nat.div_lt_of_lt_mul (h64 ▸ Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha hb))
    rw [Nat.mod_eq_of_lt hdiv_lt]
    exact hmulHi.2
public theorem binWide_bits_reaches {ctx : Flat.Ctx 32} {alloc after : Alloc} {code : Flat.Stmt}
    {op : Core.BinOp} {ty : Scalar} {rlo rhi : Nat} {alo ahi blo bhi : Flat.Operand}
    {st : Flat.State 32} {a b : Nat} {v : Val}
    (hop : op = .band ∨ op = .bor ∨ op = .bxor)
    (hty : ty = .u64 ∨ ty = .i64)
    (lowered : binWideCode op ty rlo rhi alo ahi blo bhi alloc = .ok (code, after))
    (hrlo_lt : rlo < alloc.nextSlot) (hrhi_lt : rhi < alloc.nextSlot) (hrNe : rlo ≠ rhi)
    (aloBelow : ∀ m ∈ operandSlots alo, m < alloc.nextSlot)
    (ahiBelow : ∀ m ∈ operandSlots ahi, m < alloc.nextSlot)
    (bloBelow : ∀ m ∈ operandSlots blo, m < alloc.nextSlot)
    (bhiBelow : ∀ m ∈ operandSlots bhi, m < alloc.nextSlot)
    (rloNot : rlo ∉ operandSlots alo ∧ rlo ∉ operandSlots ahi ∧ rlo ∉ operandSlots blo ∧ rlo ∉ operandSlots bhi)
    (rhiNot : rhi ∉ operandSlots alo ∧ rhi ∉ operandSlots ahi ∧ rhi ∉ operandSlots blo ∧ rhi ∉ operandSlots bhi)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (halo : alo.eval st.frame = BitVec.ofNat 32 (a % 2 ^ 32))
    (hahi : ahi.eval st.frame = BitVec.ofNat 32 (a / 2 ^ 32))
    (hblo : blo.eval st.frame = BitVec.ofNat 32 (b % 2 ^ 32))
    (hbhi : bhi.eval st.frame = BitVec.ofNat 32 (b / 2 ^ 32))
    (happly : Core.BinOp.apply .w32 op ty a b = some v) :
    ∃ st', alloc.nextSlot ≤ after.nextSlot ∧ alloc.work ≤ after.work ∧
      Reaches ctx code st st' ∧
      (∀ k < alloc.nextSlot, k ≠ rlo → k ≠ rhi → st'.frame.slots k = st.frame.slots k) ∧
      st'.frame.dataAddr = st.frame.dataAddr ∧ st'.mem = st.mem ∧ st'.world = st.world ∧
      st'.cost = st.cost + (after.work - alloc.work) ∧
      st'.frame.slots rlo = BitVec.ofNat 32 (valNumber v % 2 ^ 32) ∧
      st'.frame.slots rhi = BitVec.ofNat 32 (valNumber v / 2 ^ 32) := by
  have h64 := two_pow_64; have h32 := two_pow_32
  have hop_eval := @binWide_hop_eval st
  rcases hop with rfl | rfl | rfl
  · have hval : valNumber v = a &&& b := by
      rcases hty with rfl | rfl <;>
        (simp [Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed, Core.BinOp.isSigned,
          Scalar.hasBits, Scalar.size, Scalar.result] at happly; cases happly; rfl)
    obtain ⟨hcode, hafter⟩ := Prod.mk.inj (Except.ok.inj lowered)
    have b1 := Reaches.bin (ctx := ctx) st rlo .band alo blo
    let s1 := { st with frame := st.frame.set rlo (Flat.BinOp.band.eval (alo.eval st.frame) (blo.eval st.frame)) }
    have b2 := Reaches.bin (ctx := ctx) s1 rhi .band ahi bhi
    let s2 := { s1 with frame := s1.frame.set rhi (Flat.BinOp.band.eval (ahi.eval s1.frame) (bhi.eval s1.frame)) }
    have hreach : Reaches ctx code st s2 := by
      rw [← hcode]; exact Reaches.seqs_cons b1 (by simpa [seqs] using b2)
    have hahi1 : ahi.eval s1.frame = BitVec.ofNat 32 (a / 2 ^ 32) := by
      rw [hop_eval ahi s1 ahiBelow ⟨rloNot.2.1, rhiNot.2.1⟩ (fun k _ h1 _ => by simp [s1, Frame.set_slots, h1]), hahi]
    have hbhi1 : bhi.eval s1.frame = BitVec.ofNat 32 (b / 2 ^ 32) := by
      rw [hop_eval bhi s1 bhiBelow ⟨rloNot.2.2.2, rhiNot.2.2.2⟩ (fun k _ h1 _ => by simp [s1, Frame.set_slots, h1]), hbhi]
    refine ⟨s2, by rw [← hafter]; exact Nat.le_refl _,
      by rw [← hafter]; exact Nat.le_refl _, hreach,
      fun k _ h1 h2 => by simp [s2, s1, Frame.set_slots, h1, h2],
      rfl, rfl, rfl, by rw [← hafter]; simp [s2, s1], ?_, ?_⟩
    · simp only [s2, s1, Frame.set_slots, ↓reduceIte, hrNe, hrNe.symm, halo, hblo, hval,
        Flat.BinOp.eval]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_mod]
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 32
      · simp only [Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and, Nat.testBit_and]
      · have h1 : (a % 2 ^ 32 &&& b % 2 ^ 32) < 2 ^ 32 := Nat.and_lt_two_pow _ (Nat.mod_lt _ (by decide))
        have h2 : (a &&& b) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
        have hpow : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1 hpow),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2 hpow)]
    · simp only [s2, Frame.set_slots, ↓reduceIte, hahi1, hbhi1, hval, Flat.BinOp.eval]
      apply BitVec.eq_of_toNat_eq
      have ha2 : a / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (h64 ▸ ha)
      have hb2 : b / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (h64 ▸ hb)
      have hlt1 : (a &&& b) / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (h64 ▸ Nat.and_lt_two_pow _ hb)
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2,
        Nat.mod_eq_of_lt hlt1]
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 32
      · simp only [Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and,
          Nat.testBit_div_two_pow, Nat.testBit_and]
      · have hpow : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.and_lt_two_pow _ hb2) hpow),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt1 hpow)]
  · have hval : valNumber v = a ||| b := by
      rcases hty with rfl | rfl <;>
        (simp [Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed, Core.BinOp.isSigned,
          Scalar.hasBits, Scalar.size, Scalar.result] at happly; cases happly; rfl)
    obtain ⟨hcode, hafter⟩ := Prod.mk.inj (Except.ok.inj lowered)
    have b1 := Reaches.bin (ctx := ctx) st rlo .bor alo blo
    let s1 := { st with frame := st.frame.set rlo (Flat.BinOp.bor.eval (alo.eval st.frame) (blo.eval st.frame)) }
    have b2 := Reaches.bin (ctx := ctx) s1 rhi .bor ahi bhi
    let s2 := { s1 with frame := s1.frame.set rhi (Flat.BinOp.bor.eval (ahi.eval s1.frame) (bhi.eval s1.frame)) }
    have hreach : Reaches ctx code st s2 := by
      rw [← hcode]; exact Reaches.seqs_cons b1 (by simpa [seqs] using b2)
    have hahi1 : ahi.eval s1.frame = BitVec.ofNat 32 (a / 2 ^ 32) := by
      rw [hop_eval ahi s1 ahiBelow ⟨rloNot.2.1, rhiNot.2.1⟩ (fun k _ h1 _ => by simp [s1, Frame.set_slots, h1]), hahi]
    have hbhi1 : bhi.eval s1.frame = BitVec.ofNat 32 (b / 2 ^ 32) := by
      rw [hop_eval bhi s1 bhiBelow ⟨rloNot.2.2.2, rhiNot.2.2.2⟩ (fun k _ h1 _ => by simp [s1, Frame.set_slots, h1]), hbhi]
    refine ⟨s2, by rw [← hafter]; exact Nat.le_refl _,
      by rw [← hafter]; exact Nat.le_refl _, hreach,
      fun k _ h1 h2 => by simp [s2, s1, Frame.set_slots, h1, h2],
      rfl, rfl, rfl, by rw [← hafter]; simp [s2, s1], ?_, ?_⟩
    · simp only [s2, s1, Frame.set_slots, ↓reduceIte, hrNe, hrNe.symm, halo, hblo, hval,
        Flat.BinOp.eval]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_mod]
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 32
      · simp only [Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and, Nat.testBit_or]
      · have h1 : (a % 2 ^ 32 ||| b % 2 ^ 32) < 2 ^ 32 := Nat.or_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        have h2 : (a ||| b) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
        have hpow : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1 hpow),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2 hpow)]
    · simp only [s2, Frame.set_slots, ↓reduceIte, hahi1, hbhi1, hval, Flat.BinOp.eval]
      apply BitVec.eq_of_toNat_eq
      have ha2 : a / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (h64 ▸ ha)
      have hb2 : b / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (h64 ▸ hb)
      have hlt2 : (a ||| b) / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (h64 ▸ Nat.or_lt_two_pow ha hb)
      simp only [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2,
        Nat.mod_eq_of_lt hlt2]
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 32
      · simp only [Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and,
          Nat.testBit_div_two_pow, Nat.testBit_or]
      · have hpow : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.or_lt_two_pow ha2 hb2) hpow),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt2 hpow)]
  · have hval : valNumber v = a ^^^ b := by
      rcases hty with rfl | rfl <;>
        (simp [Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed, Core.BinOp.isSigned,
          Scalar.hasBits, Scalar.size, Scalar.result] at happly; cases happly; rfl)
    obtain ⟨hcode, hafter⟩ := Prod.mk.inj (Except.ok.inj lowered)
    have b1 := Reaches.bin (ctx := ctx) st rlo .bxor alo blo
    let s1 := { st with frame := st.frame.set rlo (Flat.BinOp.bxor.eval (alo.eval st.frame) (blo.eval st.frame)) }
    have b2 := Reaches.bin (ctx := ctx) s1 rhi .bxor ahi bhi
    let s2 := { s1 with frame := s1.frame.set rhi (Flat.BinOp.bxor.eval (ahi.eval s1.frame) (bhi.eval s1.frame)) }
    have hreach : Reaches ctx code st s2 := by
      rw [← hcode]; exact Reaches.seqs_cons b1 (by simpa [seqs] using b2)
    have hahi1 : ahi.eval s1.frame = BitVec.ofNat 32 (a / 2 ^ 32) := by
      rw [hop_eval ahi s1 ahiBelow ⟨rloNot.2.1, rhiNot.2.1⟩ (fun k _ h1 _ => by simp [s1, Frame.set_slots, h1]), hahi]
    have hbhi1 : bhi.eval s1.frame = BitVec.ofNat 32 (b / 2 ^ 32) := by
      rw [hop_eval bhi s1 bhiBelow ⟨rloNot.2.2.2, rhiNot.2.2.2⟩ (fun k _ h1 _ => by simp [s1, Frame.set_slots, h1]), hbhi]
    refine ⟨s2, by rw [← hafter]; exact Nat.le_refl _,
      by rw [← hafter]; exact Nat.le_refl _, hreach,
      fun k _ h1 h2 => by simp [s2, s1, Frame.set_slots, h1, h2],
      rfl, rfl, rfl, by rw [← hafter]; simp [s2, s1], ?_, ?_⟩
    · simp only [s2, s1, Frame.set_slots, ↓reduceIte, hrNe, hrNe.symm, halo, hblo, hval,
        Flat.BinOp.eval]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_mod]
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 32
      · simp only [Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and, Nat.testBit_xor]
      · have h1 : (a % 2 ^ 32 ^^^ b % 2 ^ 32) < 2 ^ 32 := Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        have h2 : (a ^^^ b) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
        have hpow : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1 hpow),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2 hpow)]
    · simp only [s2, Frame.set_slots, ↓reduceIte, hahi1, hbhi1, hval, Flat.BinOp.eval]
      apply BitVec.eq_of_toNat_eq
      have ha2 : a / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (h64 ▸ ha)
      have hb2 : b / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (h64 ▸ hb)
      have hlt3 : (a ^^^ b) / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (h64 ▸ Nat.xor_lt_two_pow ha hb)
      simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2,
        Nat.mod_eq_of_lt hlt3]
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 32
      · simp only [Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and,
          Nat.testBit_div_two_pow, Nat.testBit_xor]
      · have hpow : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.xor_lt_two_pow ha2 hb2) hpow),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt3 hpow)]
public theorem reaches_ite_false {w : Nat} {ctx : Flat.Ctx w} {cond : Flat.Operand}
    {a b : Flat.Stmt} {st st' : Flat.State w} (zero : cond.eval st.frame = 0)
    (h : Reaches ctx b st st') : Reaches ctx (.ite cond a b) st st' :=
  let ⟨fuel, e⟩ := h
  ⟨fuel + 1, by simp only [Flat.exec, zero, ↓reduceIte]; exact e⟩


end Millipede.Lower.Sim
