module

public import Millipede.Meta

/-!
# Constant-time code: comparison and the ChaCha20 block function

This module holds the constant-time pieces of a small cryptography library, checked with
`set_option mp.constantTime true`: masks and selection without branches, a comparison of byte
strings whose time depends on their lengths alone, and the ChaCha20 block function of RFC 8439.
A ChaCha20 word has 32 bits and is held in a `UInt64` below `2^32`, so each addition is masked
and a rotation is two shifts by public amounts. `CtB` checks message tags with these functions
through their declarations, which publish the labels of their parameters and results.

The helpers are generic over a label of secrecy `ℓ`, checked once, so a caller gets a public
answer from public arguments and a secret one from a secret argument.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Ct

open Millipede

variable {ℓ : Secrecy}

-- All ones when `x` is zero, and zero otherwise: `x ||| (0 -% x)` has its top bit set exactly
-- when `x` is not zero.
mp def ctIsZero (x : Labeled ℓ UInt64) : Labeled ℓ UInt64 := ((x ||| (0 -% x)) >>> 63) -% 1

-- `a` where `mask` is all ones, and `b` where it is zero.
mp def ctSelect (mask a b : Labeled ℓ UInt64) : Labeled ℓ UInt64 :=
  (a &&& mask) ||| (b &&& ~~~mask)

-- All ones when the byte strings `a` and `b` are equal, and zero otherwise. Its time depends on
-- their lengths alone, and strings longer than 4096 bytes are unequal.
mp def ctEqBytes (a b : &[Labeled ℓ UInt8]) : Labeled ℓ UInt64 := do
  if a.len != b.len || 4096 < a.len then
    return 0
  let mut acc := 0
  for i in 0...<min a.len 4096 do
    acc := acc ||| (a[i] ^^^ b[i]).toUInt64
  ctIsZero acc

-- The 32-bit word `x` rotated left by `n` bits.
mp def rotl32 (x : Labeled ℓ UInt64) (n : UInt64) requires n < 32 : Labeled ℓ UInt64 :=
  ((x <<< n) ||| (x >>> (32 - n))) &&& 0xffffffff

-- The ChaCha20 quarter round on the words `a`, `b`, `c` and `d` of the state `s`.
mp def quarterRound (s : &mut Arr (Secret UInt64) 16) (a b c d : usize)
    requires a < 16 ∧ b < 16 ∧ c < 16 ∧ d < 16 : Unit := do
  s[a] := (s[a] +% s[b]) &&& 0xffffffff
  s[d] := rotl32 (s[d] ^^^ s[a]) 16
  s[c] := (s[c] +% s[d]) &&& 0xffffffff
  s[b] := rotl32 (s[b] ^^^ s[c]) 12
  s[a] := (s[a] +% s[b]) &&& 0xffffffff
  s[d] := rotl32 (s[d] ^^^ s[a]) 8
  s[c] := (s[c] +% s[d]) &&& 0xffffffff
  s[b] := rotl32 (s[b] ^^^ s[c]) 7

-- The ChaCha20 state of RFC 8439 for a key of eight words, a block counter and a nonce of three
-- words.
mp def chachaState (key : &Arr (Secret UInt64) 8) (counter : UInt64) (nonce : &Arr UInt64 3)
    (s : &mut Arr (Secret UInt64) 16) : Unit := do
  s[0] := 0x61707865
  s[1] := 0x3320646e
  s[2] := 0x79622d32
  s[3] := 0x6b206574
  for i in 0...<8 do
    s[i + 4] := key[i]
  s[12] := counter &&& 0xffffffff
  s[13] := nonce[0]
  s[14] := nonce[1]
  s[15] := nonce[2]

-- Ten double rounds of ChaCha20 on `s`, each four quarter rounds on the columns and four on the
-- diagonals.
mp def doubleRounds (s : &mut Arr (Secret UInt64) 16) : Unit := do
  for _ in 0...<10 do
    quarterRound (&mut s) 0 4 8 12
    quarterRound (&mut s) 1 5 9 13
    quarterRound (&mut s) 2 6 10 14
    quarterRound (&mut s) 3 7 11 15
    quarterRound (&mut s) 0 5 10 15
    quarterRound (&mut s) 1 6 11 12
    quarterRound (&mut s) 2 7 8 13
    quarterRound (&mut s) 3 4 9 14

-- Each word of `s` plus the word of `t` at its index, as a 32-bit word.
mp def addWords (t : &Arr (Secret UInt64) 16) (s : &mut Arr (Secret UInt64) 16) : Unit := do
  for i in 0...<16 do
    s[i] := (s[i] +% t[i]) &&& 0xffffffff

-- The ChaCha20 block function: twenty rounds of `input` into `out`, added to `input`.
mp def chachaBlock (input : &Arr (Secret UInt64) 16) (out : &mut Arr (Secret UInt64) 16) :
    Unit := do
  out := input
  doubleRounds (&mut out)
  addWords (&input) (&mut out)

end Millipede.Examples.Ct

mp unit
