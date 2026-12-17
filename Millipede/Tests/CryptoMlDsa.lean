module

public import Millipede.Lib.Crypto.MlDsa

/-!
# Tests for FIPS 204 ML-DSA (`Millipede.Lib.Crypto.MlDsa`)

Verifies the pure mathematical specifications, theorem exports, parameter-set constants, NTT
twiddle generation, `Power2Round`/`Decompose`/`MakeHint`/`UseHint` identities, bit-packing
round-trips, precondition non-vacuity, and constant-time secrecy-label soundness under
`set_option mp.constantTime true`.
-/

namespace Millipede.Tests.CryptoMlDsa

open Millipede
open Millipede.Lib.Crypto.MlDsa

/-! ## Headline Theorem & Contract Exports -/

#check (q_mul_qPrime_mod : (qNat * qPrime.toNat + 1) % 2 ^ 32 = 0)
#check (two_pow_64_barrett :
  2 ^ 64 = barrettMu.toNat * qNat + r2ModQ.toNat ∧ r2ModQ.toNat < qNat)
#check montgomeryReduce_correct
#check barrettReduce_correct
#check power2Round_correct
#check power2Round_ct_eq
#check decompose_correct
#check decompose_ct_261888_eq
#check decompose_ct_95232_eq
#check useHint_makeHint
#check zetasTab_get
#check zetaStd_lt
#check zeta_pair_ok
#check invNttSpec_nttSpec
#check unpackBitsSpec_packBitsSpec

#check (ctCondSubQ.safe : ctCondSubQ.SafeGoal)
#check ctCondSubQ.spec
#check (modAdd.safe : modAdd.SafeGoal)
#check modAdd.spec
#check (modSub.safe : modSub.SafeGoal)
#check modSub.spec
#check (montgomeryReduce.safe : montgomeryReduce.SafeGoal)
#check montgomeryReduce.spec
#check (barrettReduce.safe : barrettReduce.SafeGoal)
#check barrettReduce.spec
#check (montMul.safe : montMul.SafeGoal)
#check montMul.spec
#check (power2Round.safe : power2Round.SafeGoal)
#check power2Round.spec
#check (decompose.safe : decompose.SafeGoal)
#check decompose.spec
#check (highBits.safe : highBits.SafeGoal)
#check highBits.spec
#check (lowBits.safe : lowBits.SafeGoal)
#check lowBits.spec
#check (makeHint.safe : makeHint.SafeGoal)
#check makeHint.spec
#check (useHint.safe : useHint.SafeGoal)
#check useHint.spec
#check (ntt.safe : ntt.SafeGoal)
#check ntt.spec
#check (invNtt.safe : invNtt.SafeGoal)
#check invNtt.spec
#check (polyAdd.safe : polyAdd.SafeGoal)
#check polyAdd.spec
#check (polySub.safe : polySub.SafeGoal)
#check polySub.spec
#check (polyMulPointwise.safe : polyMulPointwise.SafeGoal)
#check polyMulPointwise.spec
#check (polyCheckNorm.safe : polyCheckNorm.SafeGoal)
#check polyCheckNorm.spec
#check (packBits.safe : packBits.SafeGoal)
#check packBits.spec
#check (unpackBits.safe : unpackBits.SafeGoal)
#check unpackBits.spec
#check (keccakPermute.safe : keccakPermute.SafeGoal)
#check keccakPermute.spec
#check (shake128.safe : shake128.SafeGoal)
#check shake128.spec
#check (shake256.safe : shake256.SafeGoal)
#check shake256.spec
#check (rejNTTPoly.safe : rejNTTPoly.SafeGoal)
#check rejNTTPoly.spec
#check (sampleInBall.safe : sampleInBall.SafeGoal)
#check sampleInBall.spec
#check (hintBitPack.safe : hintBitPack.SafeGoal)
#check hintBitPack.spec
#check (hintBitUnpack.safe : hintBitUnpack.SafeGoal)
#check hintBitUnpack.spec
#check (polyAddInPlace.safe : polyAddInPlace.SafeGoal)
#check polyAddInPlace.spec
#check (polySubInPlace.safe : polySubInPlace.SafeGoal)
#check polySubInPlace.spec
#check (polyShiftL.safe : polyShiftL.SafeGoal)
#check polyShiftL.spec
#check (unpackOffsetPoly.safe : unpackOffsetPoly.SafeGoal)
#check unpackOffsetPoly.spec
#check (useHintPoly.safe : useHintPoly.SafeGoal)
#check useHintPoly.spec
#check (mlDsaComputeMu.safe : mlDsaComputeMu.SafeGoal)
#check mlDsaComputeMu.spec
#check (mlDsaVerify.safe : mlDsaVerify.SafeGoal)
#check mlDsaVerify.spec
#check (mlDsaVerify44.safe : mlDsaVerify44.SafeGoal)
#check mlDsaVerify44.spec
#check (mlDsaVerify65.safe : mlDsaVerify65.SafeGoal)
#check mlDsaVerify65.spec
#check (mlDsaVerify87.safe : mlDsaVerify87.SafeGoal)
#check mlDsaVerify87.spec

/-! ## Parameter Sets & Field Constants (FIPS 204 Section 4) -/

example : qNat = 8380417 ∧ qHalf.toNat = 4190208 := by decide
example : qPrime.toNat = 4236238847 ∧ barrettMu.toNat = 2201172575745 := by decide
example : rNat % qNat = rModQ.toNat ∧ (rNat * rNat) % qNat = r2ModQ.toNat := by decide
example : (invRNat * rNat) % qNat = 1 ∧ (inv256Nat * 256) % qNat = 1 := by decide
example : (inv256Nat * rNat) % qNat = inv256Mont.toNat := by decide
example : params44.k = 4 ∧ params44.l = 4 ∧ params44.tau = 39 ∧ params44.gamma2 = 95232 := by
  decide
example : params65.k = 6 ∧ params65.l = 5 ∧ params65.tau = 49 ∧ params65.gamma2 = 261888 := by
  decide
example : params87.k = 8 ∧ params87.l = 7 ∧ params87.tau = 60 ∧ params87.gamma2 = 261888 := by
  decide

/-! ## Montgomery & Barrett Reduction Tests -/

example : condSubQSpec 0 = 0 ∧ condSubQSpec (qNat - 1) = qNat - 1 := by decide
example : condSubQSpec qNat = 0 ∧ condSubQSpec (2 * qNat - 1) = qNat - 1 := by decide

-- Montgomery encoding: `montEnc a = a * R mod q`, so `montReduce (montEnc a * b) = a * b mod q`
-- and `montReduce (montReduce (montEnc a * montEnc b)) = a * b mod q`.
private def montEnc (a : Nat) : Nat := montgomeryReduceSpec (a * r2ModQ.toNat)

example : montgomeryReduceSpec 0 = 0 := by decide
example : montgomeryReduceSpec (rModQ.toNat) = 1 := by decide
example : montEnc 1 = rModQ.toNat := by decide
example : montgomeryReduceSpec (montEnc 123456 * 7654321) =
    (123456 * 7654321) % qNat := by decide
example : montgomeryReduceSpec (montgomeryReduceSpec (montEnc (qNat - 1) * montEnc (qNat - 2))) =
    ((qNat - 1) * (qNat - 2)) % qNat := by decide
example : montgomeryReduceSpec (qNat * 2 ^ 32 - 1) < qNat := by decide

example : barrettReduceSpec 0 = 0 ∧ barrettReduceSpec qNat = 0 := by decide
example : barrettReduceSpec (qNat - 1) = qNat - 1 := by decide
example : barrettReduceSpec (1234567890123456789) = 1234567890123456789 % qNat := by decide
example : barrettReduceSpec (2 ^ 64 - 1) = (2 ^ 64 - 1) % qNat := by decide

/-! ## Power2Round, Decompose, MakeHint, UseHint Tests -/

private abbrev p2rOk (r hi : Nat) (lo : Int) : Prop :=
  (power2RoundSpec r).high = hi ∧ (power2RoundSpec r).low = lo

private abbrev decOk (r g hi : Nat) (lo : Int) : Prop :=
  (decomposeSpec r g).high = hi ∧ (decomposeSpec r g).low = lo ∧
    highBitsSpec r g = hi ∧ lowBitsSpec r g = lo

example : p2rOk 0 0 0 ∧ p2rOk 1 0 1 := by decide +kernel
example : p2rOk 4096 0 4096 ∧ p2rOk 4097 1 (-4095) := by decide +kernel
example : p2rOk 8192 1 0 ∧ p2rOk (qNat - 1) 1023 0 := by decide +kernel

-- Boundary cases and `q - 1` wrap-around for `gamma2 = 95232` (ML-DSA-44)
example : decOk 0 95232 0 0 ∧ decOk 95232 95232 0 95232 := by decide +kernel
example : decOk 95233 95232 1 (-95231) ∧ decOk 190463 95232 1 (-1) := by decide +kernel
example : decOk 8285185 95232 0 (-95232) ∧ decOk (qNat - 1) 95232 0 (-1) := by decide +kernel

-- Boundary cases and `q - 1` wrap-around for `gamma2 = 261888` (ML-DSA-65 / ML-DSA-87)
example : decOk 0 261888 0 0 ∧ decOk 261888 261888 0 261888 := by decide +kernel
example : decOk 261889 261888 1 (-261887) ∧ decOk 523775 261888 1 (-1) := by decide +kernel
example : decOk 8118529 261888 0 (-261888) ∧ decOk (qNat - 1) 261888 0 (-1) := by decide +kernel

-- Hint generation and recovery
example : makeHintSpec 95232 95232 95232 = 1 ∧
    useHintSpec 1 95232 95232 = 1 := by decide
example : makeHintSpec (-95232) 95233 95232 = 1 ∧
    useHintSpec 1 95233 95232 = 0 := by decide
example : makeHintSpec 1000 (qNat - 1) 95232 = 0 ∧
    useHintSpec 0 (qNat - 1) 95232 = 0 := by decide
example : makeHintSpec (-1000) (qNat - 1) 261888 = 0 ∧
    useHintSpec 0 (qNat - 1) 261888 = 0 := by decide
example : makeHintSpec 261888 261888 261888 = 1 ∧
    useHintSpec 1 261888 261888 = 1 := by decide
example : makeHintSpec (-1) 523776 261888 = 0 ∧
    useHintSpec 0 523776 261888 = 1 := by decide

-- Verify `useHint_makeHint` theorem agrees with concrete FIPS 204 wrap case
example : useHintSpec (makeHintSpec (-40000) 0 95232) 0 95232 =
    highBitsSpec ((0 - 40000 : Int).emod qNat).toNat 95232 := by
  exact useHint_makeHint (-40000) 0 95232 (by decide) (Or.inl rfl) (by decide)

/-! ## NTT Twiddles, Layer Round-Trip, & Negacyclic Convolution -/

example : bitRev8 0 = 0 ∧ bitRev8 1 = 128 ∧ bitRev8 2 = 64 ∧ bitRev8 255 = 255 := by decide
example : zetaStd 0 = 1 ∧ zetaStd 1 = 4808194 ∧ zetaStd 2 = 3765607 ∧
    zetaStd 127 = 1744507 ∧ zetaStd 255 = 7648983 := by decide +kernel
example : zetaMont 0 = 4193792 ∧ zetaMont 1 = 25847 ∧ zetaMont 2 = 5771523 ∧
    zetaMont 127 = 3839961 ∧ zetaMont 255 = 1976782 := by decide +kernel

private def polyF (j : Nat) : Nat :=
  if j = 0 then 1
  else if j = 1 then 2
  else if j = 128 then 1753
  else if j = 255 then qNat - 1
  else 0

private def polyG (j : Nat) : Nat :=
  if j = 0 then 3
  else if j = 2 then 5
  else if j = 128 then 42
  else 0

private theorem polyF_lt : ∀ j < 256, polyF j < qNat := by
  intro j _
  unfold polyF qNat
  repeat' split
  all_goals decide

-- Verified theorem instantiation for full 256-point `invNttSpec (nttSpec polyF)` round-trip
example (j : Nat) (hj : j < 256) : invNttSpec (nttSpec polyF) j = polyF j :=
  invNttSpec_nttSpec polyF polyF_lt j hj

-- Single-layer forward/inverse NTT identity (`2 * p` scaling) checked directly in kernel
example : invNttLayerSpec 7 (nttLayerSpec 7 polyF) 0 = (2 * polyF 0) % qNat := by
  decide +kernel
example : invNttLayerSpec 7 (nttLayerSpec 7 polyF) 1 = (2 * polyF 1) % qNat := by
  decide +kernel
example : invNttLayerSpec 7 (nttLayerSpec 7 polyF) 255 = (2 * polyF 255) % qNat := by
  decide +kernel

-- Schoolbook negacyclic multiplication `Z_q[X]/(X^256 + 1)` spot checks
example : negacyclicMulSpec polyF polyG 0 = 8306794 := by decide +kernel
example : negacyclicMulSpec polyF polyG 1 = 11 := by decide +kernel
example : negacyclicMulSpec polyF polyG 2 = 5 := by decide +kernel
example : negacyclicMulSpec polyF polyG 128 = 5301 := by decide +kernel
example : negacyclicMulSpec polyF polyG 255 = 8380414 := by decide +kernel

-- Infinity norm specification checks
example : ¬ polyNormOkSpec polyF 1753 := fun h => by
  have h128 := h 128 (by decide)
  revert h128
  decide
example : polyNormOkSpec polyF 1754 := by
  intro j _
  unfold polyF
  repeat' split
  all_goals decide
example : polyNormOkSpec (fun j => if j = 0 then qNat - 77 else 77) 78 := by
  intro j _
  dsimp only
  split <;> decide
example : ¬ polyNormOkSpec (fun j => if j = 0 then qNat - 78 else 0) 78 := fun h => by
  have h0 := h 0 (by decide)
  revert h0
  decide

/-! ## Bit-Packing & Unpacking Round-Trips (`w ∈ {4, 6, 10, 13, 18, 20}`) -/

private def sampleCoeffs (w j : Nat) : Nat := (j * 2654435761 + 17) % (2 ^ w)

example : unpackBitsSpec 4 (packBitsSpec 4 (sampleCoeffs 4)) 0 = sampleCoeffs 4 0 ∧
    unpackBitsSpec 4 (packBitsSpec 4 (sampleCoeffs 4)) 255 = sampleCoeffs 4 255 := by
  decide +kernel
example : unpackBitsSpec 6 (packBitsSpec 6 (sampleCoeffs 6)) 17 = sampleCoeffs 6 17 ∧
    unpackBitsSpec 6 (packBitsSpec 6 (sampleCoeffs 6)) 255 = sampleCoeffs 6 255 := by
  decide +kernel
example : unpackBitsSpec 10 (packBitsSpec 10 (sampleCoeffs 10)) 3 = sampleCoeffs 10 3 ∧
    unpackBitsSpec 10 (packBitsSpec 10 (sampleCoeffs 10)) 254 = sampleCoeffs 10 254 := by
  decide +kernel
example : unpackBitsSpec 13 (packBitsSpec 13 (sampleCoeffs 13)) 5 = sampleCoeffs 13 5 ∧
    unpackBitsSpec 13 (packBitsSpec 13 (sampleCoeffs 13)) 255 = sampleCoeffs 13 255 := by
  decide +kernel
example : unpackBitsSpec 18 (packBitsSpec 18 (sampleCoeffs 18)) 9 = sampleCoeffs 18 9 ∧
    unpackBitsSpec 18 (packBitsSpec 18 (sampleCoeffs 18)) 255 = sampleCoeffs 18 255 := by
  decide +kernel
example : unpackBitsSpec 20 (packBitsSpec 20 (sampleCoeffs 20)) 11 = sampleCoeffs 20 11 ∧
    unpackBitsSpec 20 (packBitsSpec 20 (sampleCoeffs 20)) 255 = sampleCoeffs 20 255 := by
  decide +kernel

-- Symbolic round-trip theorem instantiation for `w = 18`
example (j : Nat) (hj : j < 256) :
    unpackBitsSpec 18 (packBitsSpec 18 (sampleCoeffs 18)) j = sampleCoeffs 18 j :=
  unpackBitsSpec_packBitsSpec 18 (sampleCoeffs 18) (fun _ _ => Nat.mod_lt _ (by decide)) j hj

/-! ## Non-Vacuity of Preconditions -/

example : ∀ (pk m ctx sig : Slice UInt8),
    m.len = 32 → ctx.len = 0 →
    mlDsaVerify44.Pre pk m ctx sig true ∧
      mlDsaVerify65.Pre pk m ctx sig false ∧
      mlDsaVerify87.Pre pk m ctx sig true := by
  intro pk m ctx sig hm hctx
  simp only [mlDsaVerify44.Pre, mlDsaVerify65.Pre, mlDsaVerify87.Pre]
  omega

/-! ## Constant-Time & Secrecy Soundness Tests -/

set_option mp.constantTime true

-- Composing constant-time operations at `Secrecy.secret` compiles and verifies cleanly.
set_option mp.autoProve false in
public mp def ctPipeline (a b s : Secret UInt64)
    (poly : &mut Arr (Secret UInt64) 256) (bytes : &mut Arr (Secret UInt8) 576)
    requires a < qNat ∧ b < qNat ∧ s < qNat ∧ PolyValid poly
    ensures result < 44 : Secret UInt64 := do
  let m := montMul a b
  let sum := modAdd m s
  let diff := modSub sum a
  let pr := power2Round diff
  let dec := decompose s 95232
  poly[0] := diff
  ntt (&mut poly)
  invNtt (&mut poly)
  unpackBits (&bytes[0...<576]) (&mut poly) 18
  let _ := pr.high
  dec.high

mp prove ctPipeline by
  intro a b s poly bytes
  mp_vcgen
  all_goals try exact trivial
  all_goals (
    simp only [ctPipeline.Pre, ctPipeline.Post, montMul.Pre, montMul.Post,
      modAdd.Pre, modAdd.Post, modSub.Pre, modSub.Post, power2Round.Pre, power2Round.Post,
      decompose.Pre, decompose.Post, ntt.Pre, ntt.Post, invNtt.Pre, invNtt.Post,
      unpackBits.Pre, unpackBits.Post, NttPost, InvNttPost, PolyValid, Slice.len,
      sizeMax, Nat.zero_add, qNat, UInt64.reduceToNat, and_self, ↓reduceIte] at *)
  all_goals try exact h_ntt.2
  all_goals try refine ⟨?_, ?_⟩
  all_goals try exact Or.inl trivial
  all_goals try (
    intro j hj
    by_cases h0 : j = 0
    · subst h0
      simp only [Vector.getElem_set_self]
      omega
    · rw [Vector.getElem_set_ne _ _ (Ne.symm h0)]
      exact h_pre.2.2.2 j hj)
  all_goals try omega
  all_goals try (
    have hlen := congrArg List.length (by assumption : Slice.toList _ = bytes.toList)
    rw [Vector.length_toList] at hlen
    omega)
  mp_case post =>
    have hc := decompose_correct s.toNat 95232 h_pre.2.2.1 (Or.inl rfl)
    unfold qNat at hc
    dsimp only at hc
    rw [h_decompose.1]
    exact hc.1

-- Negative tests: secret leaks and variable-time constructs must be refused.

/--
error: in `Millipede.Tests.CryptoMlDsa.ctLeakReturn`, the value of the body has the label
`Secrecy.secret`, which does not flow to `Secrecy.public`
-/
#guard_msgs (whitespace := lax) in
public mp def ctLeakReturn (a b : Secret UInt64)
    requires a < qNat ∧ b < qNat : UInt64 :=
  montMul a b

/--
error: in `Millipede.Tests.CryptoMlDsa.ctLeakMut`, the value assigned to `out` has the label
`Secrecy.secret`, which does not flow to `Secrecy.public`
-/
#guard_msgs (whitespace := lax) in
public mp def ctLeakMut (r : Secret UInt64) (out : &mut UInt64)
    requires r < qNat : Unit := do
  let d := power2Round r
  out := d.high

/--
error: `Millipede.Tests.CryptoMlDsa.ctBranchSecret` is checked in constant-time mode,
but the condition of an `if` has the label `Secrecy.secret`, so its time would depend on a secret
-/
#guard_msgs (whitespace := lax) in
public mp def ctBranchSecret (a b : Secret UInt64)
    requires a < qNat ∧ b < qNat : Secret UInt64 := do
  let c := modSub a b
  if c == 0 then 1 else 2

/--
error: `Millipede.Tests.CryptoMlDsa.ctIndexSecret` is checked in constant-time mode,
but an array index has the label `Secrecy.secret`, so its time would depend on a secret
-/
#guard_msgs (whitespace := lax) in
public mp def ctIndexSecret (poly : &Arr UInt64 256) (idx : Secret usize)
    requires idx < 256 : Secret UInt64 :=
  poly[idx]

/--
error: `Millipede.Tests.CryptoMlDsa.ctDivSecret` is checked in constant-time mode,
but an operand of `/`, whose time on some target depends on it,
has the label `Secrecy.secret`, so its time would depend on a secret
-/
#guard_msgs (whitespace := lax) in
public mp def ctDivSecret (r : Secret UInt64) : Secret UInt64 :=
  r / 95232

/--
error: `Millipede.Tests.CryptoMlDsa.ctLoopSecret` is checked in constant-time mode,
but the operand of `min`, which is compared and branched on,
has the label `Secrecy.secret`, so its time would depend on a secret
-/
#guard_msgs (whitespace := lax) in
public mp def ctLoopSecret (n : Secret usize) : Secret UInt64 := do
  let mut acc : Secret UInt64 := 0
  for _ in 0...<min n 8 do
    acc := acc +% 1
  acc

/--
error: `Millipede.Tests.CryptoMlDsa.ctBranchPolyNorm` is checked in constant-time mode,
but the condition of an `if` has the label `Secrecy.secret`, so its time would depend on a secret
-/
#guard_msgs (whitespace := lax) in
public mp def ctBranchPolyNorm (a : &Arr (Secret UInt64) 256)
    requires PolyValid a : Secret UInt64 := do
  let ok := polyCheckNorm (&a) 78
  if ok == 1 then 1 else 0

end Millipede.Tests.CryptoMlDsa

mp unit
