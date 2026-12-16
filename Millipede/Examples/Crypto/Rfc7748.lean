module

public import Millipede.Examples.Crypto.Rfc8439

/-!
# X25519 as RFC 7748 specifies it

This module is the specification that `Millipede/Examples/Crypto/X25519.lean` is proved and tested
against, written as plain Lean functions that follow section 5 of RFC 7748. A field element is a
natural number below the prime `2^255 - 19`, and every operation reduces modulo the prime, so the
specification is arithmetic on `Nat` and states each reduction explicitly. A scalar and a
u-coordinate are 32 bytes in little-endian order, read with `leNum` of `Rfc8439.lean`.

`Millipede/Tests/Programs/X25519.lean` checks the specification against the test vectors of
sections 5.2 and 6.1 of the RFC.
-/

@[expose] public section

namespace Millipede.Examples.Rfc7748

open Millipede.Examples.Rfc8439

/-- The prime `2^255 - 19` of Curve25519. -/
def prime : Nat := 2 ^ 255 - 19

/-- The constant `(486662 - 2) / 4` of the ladder. -/
def a24 : Nat := 121665

/-- The sum of two field elements. -/
def fadd (a b : Nat) : Nat := (a + b) % prime

/-- The difference of two field elements below the prime. -/
def fsub (a b : Nat) : Nat := (a + prime - b) % prime

/-- The product of two field elements. -/
def fmul (a b : Nat) : Nat := a * b % prime

/-- `b` to the power of the number whose `n` low bits are those of `e`, modulo the prime, by
squaring and multiplying from the top bit down, with `acc` the power of the bits above them. -/
def powBits (b e : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc =>
    let acc := fmul acc acc
    powBits b e n (if e / 2 ^ n % 2 = 1 then fmul acc b else acc)

/-- The inverse of a field element by Fermat's little theorem, `z^(p-2)`, which is zero for zero
as section 5 asks. -/
def inv (z : Nat) : Nat := powBits (z % prime) (prime - 2) 255 1

/-- The scalar of section 5 for 32 bytes: the three low bits cleared, the top bit cleared, and
the bit 254 set. -/
def clamp (k : List Nat) : Nat := leNum k % 2 ^ 255 / 8 * 8 % 2 ^ 254 + 2 ^ 254

/-- The u-coordinate of section 5 for 32 bytes, the top bit masked, and not reduced. -/
def decodeU (u : List Nat) : Nat := leNum u % 2 ^ 255

/-- The state of the Montgomery ladder of section 5: two projective points, the pending swap
and the u-coordinate of the input. This is data. -/
structure Ladder where
  /-- the x of the first point -/
  x2 : Nat
  /-- the z of the first point -/
  z2 : Nat
  /-- the x of the second point -/
  x3 : Nat
  /-- the z of the second point -/
  z3 : Nat
  /-- whether the points are swapped, as 0 or 1 -/
  swap : Nat

/-- The two points of a state swapped when `s` is 1. -/
def Ladder.cswap (st : Ladder) (s : Nat) : Ladder :=
  if s = 1 then { st with x2 := st.x3, x3 := st.x2, z2 := st.z3, z3 := st.z2 } else st

/-- One step of the ladder of section 5 for the bit `kt` of the scalar and the u-coordinate `x1`:
the points swapped as the bits ask, then a doubling and a differential addition. -/
def step (x1 kt : Nat) (st : Ladder) : Ladder :=
  let st := st.cswap (st.swap ^^^ kt)
  let a := fadd st.x2 st.z2
  let aa := fmul a a
  let b := fsub st.x2 st.z2
  let bb := fmul b b
  let e := fsub aa bb
  let c := fadd st.x3 st.z3
  let d := fsub st.x3 st.z3
  let da := fmul d a
  let cb := fmul c b
  let x3 := fmul (fadd da cb) (fadd da cb)
  let z3 := fmul x1 (fmul (fsub da cb) (fsub da cb))
  let x2 := fmul aa bb
  let z2 := fmul e (fadd aa (fmul a24 e))
  ⟨x2, z2, x3, z3, kt⟩

/-- The steps of the ladder for the bits `n - 1` down to 0 of the scalar `k`. -/
def steps (x1 k : Nat) : Nat → Ladder → Ladder
  | 0, st => st
  | n + 1, st => steps x1 k n (step x1 (k / 2 ^ n % 2) st)

/-- The u-coordinate of `k` times the point with u-coordinate `u`, both numbers, by the ladder of
section 5: 255 steps from the top bit, the last swap, and the quotient `x2 / z2`. -/
def ladder (k u : Nat) : Nat :=
  let x1 := u % prime
  let st := steps x1 k 255 ⟨1, 0, x1, 1, 0⟩
  let st := st.cswap st.swap
  fmul st.x2 (inv st.z2)

/-- The function X25519 of section 5 on a scalar and a u-coordinate of 32 bytes each, which gives
the 32 bytes of the product's u-coordinate. -/
def x25519 (k u : List Nat) : List Nat := leBytes 32 (ladder (clamp k) (decodeU u))

/-- The u-coordinate 9 of the base point, as 32 bytes. -/
def basePoint : List Nat := 9 :: List.replicate 31 0

end Millipede.Examples.Rfc7748
