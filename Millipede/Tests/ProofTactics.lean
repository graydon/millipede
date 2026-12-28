module

public import Millipede.Lib.Proof
public import Millipede.Meta.ProofTactics

/-!
# Tests for `Millipede.Meta.ProofTactics` and `Millipede.Lib.Proof`

Exercises the curated simp sets (`@[mp_slice]`, `@[mp_scalar]`, `@[mp_state]`) and the user
tactics (`mp_vc`, `mp_step`, `mp_bytes`, `mp_arith`, `mp_frame`) on standalone lemmas and small
`mp def` verification conditions.
-/

set_option experimental.vcgen true

namespace Millipede.Tests.ProofTactics

open Millipede Millipede.Lib Millipede.Lib.Proof

/-! ## Curated simp sets and `mp_step` / `mp_arith` / `mp_bytes` / `mp_frame` -/

theorem test_mp_slice (v : Vector UInt8 4) (b : UInt8) (i : Nat) (hi : i < 4) :
    (v.set i b hi)[i] = b := by
  simp only [mp_slice]

theorem test_mp_scalar (x : usize) (h : x ≤ sizeMax) :
    Scalar.toNat x < Scalar.bound usize := by
  mp_arith

theorem test_mp_bytes_u32 (v : UInt32) (tail : List UInt8) :
    Parser.u32BE (Parser.fmtBE 4 v.toNat ++ tail) = some (v, tail) := by
  mp_bytes

theorem test_mp_bytes_u64 (v : UInt64) (tail : List UInt8) :
    Parser.u64BE (Parser.fmtBE 8 v.toNat ++ tail) = some (v, tail) := by
  mp_bytes

theorem test_mp_bytes_roundtrip (v : Nat) (hv : v < 2 ^ 32) :
    decodeBE (encodeBE 4 v) = v := by
  mp_bytes
  exact Nat.mod_eq_of_lt hv

theorem test_mp_frame {a b c a' b' c' : Nat}
    (ha : a' = a + 1) (hb : b' = b) (hc : c' = c) :
    b' = b ∧ c' = c ∧ a' = a + 1 := by
  mp_frame

/-! ## End-to-end `mp def` proofs using `mp_vc`, `mp_step`, `mp_arith`, `mp_frame` -/

public structure PairState where
  x : UInt64
  y : UInt64
  deriving Data

set_option mp.autoProve false in
private mp def bumpX (s : &mut PairState) (d : UInt64)
    requires s.x.toNat + d ≤ sizeMax
    ensures s'.x.toNat = s.x.toNat + d ∧ s'.y = s.y : Unit := do
  s.x := s.x + d

mp prove bumpX by
  mp_vc [bumpX.Pre, bumpX.Post]
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by mp_arith [bumpX.Pre])]
  mp_arith [bumpX.Pre]

set_option mp.autoProve false in
private mp def writeOneAndCheck (dst : &mut [UInt8]) (i : usize) (a : UInt8)
    requires i + 1 ≤ dst.len
    ensures dst'.toList.take (i + 1) = dst.toList.take i ++ [UInt8.ofNat a] : Unit := do
  dst[i] := a

mp prove writeOneAndCheck by
  mp_vc [writeOneAndCheck.Pre, writeOneAndCheck.Post, UInt8.ofNat_toNat]
  · have htake := take_set_succ dst.toVector a (by mp_arith [writeOneAndCheck.Pre])
    simp only [mp_slice] at htake
    exact htake
  all_goals mp_arith [writeOneAndCheck.Pre]

set_option mp.autoProve false in
public structure TriState where
  x : UInt64
  y : UInt64
  z : UInt64
  deriving Data

set_option mp.autoProve false in
private mp def bumpXKeepYZ (s : &mut TriState) (d : UInt64)
    requires s.x.toNat + d ≤ sizeMax
    ensures s'.x.toNat = s.x.toNat + d ∧ s'.y = s.y ∧ s'.z = s.z : Unit := do
  s.x := s.x + d

mp prove bumpXKeepYZ by
  mp_vc [bumpXKeepYZ.Pre, bumpXKeepYZ.Post]
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by mp_arith [bumpXKeepYZ.Pre])]
  mp_frame [bumpXKeepYZ.Pre]

end Millipede.Tests.ProofTactics

mp unit
