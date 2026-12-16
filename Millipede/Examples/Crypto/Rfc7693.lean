module

public import Millipede.Examples.Crypto.Rfc8439

/-!
# BLAKE2s as RFC 7693 specifies it

This module is the specification that `Millipede/Examples/Crypto/Blake2s.lean` is proved and tested
against, written as plain Lean functions that follow section 3 of RFC 7693 for BLAKE2s, the variant
with 32-bit words. A word is a number below `2^32` and a byte one below 256, so the specification
works in `Nat` and reduces each sum modulo `2^32`, as `Rfc8439.lean` does for ChaCha20, whose
helpers for sums, words and little-endian numbers it shares.

`Millipede/Tests/Programs/Blake2s.lean` checks the specification against the test vectors of
RFC 7693 and of the BLAKE2 reference implementation.
-/

@[expose] public section

namespace Millipede.Examples.Rfc7693

open Millipede.Examples.Rfc8439

/-- The word `x` rotated right by `n` bits, for `n` from 1 to 31: the bits shifted out at the
bottom come back at the top. -/
def rotr (x n : Nat) : Nat := x / 2 ^ n + x * 2 ^ (32 - n) % 2 ^ 32

/-- The initialisation vector of section 2.6, the first 32 bits of the fractional parts of the
square roots of the first eight primes. -/
def iv : List Nat :=
  [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]

/-- The message schedule of section 2.7: the row `r` gives the order in which round `r` reads
the sixteen words of a block. -/
def sigma : List (List Nat) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
   [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
   [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
   [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
   [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
   [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
   [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
   [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
   [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
   [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]]

/-- The entry `k` of the row `r` of the message schedule. -/
def sched (r k : Nat) : Nat := (sigma.getD r []).getD k 0

/-- The mixing function G of section 3.1 on the words at `a`, `b`, `c` and `d` of the working
vector `v`, with the message words `x` and `y`, which writes the four words it gives back in that
order. -/
def mix (v : List Nat) (a b c d x y : Nat) : List Nat :=
  let va := add (add (word v a) (word v b)) x
  let vd := rotr (word v d ^^^ va) 16
  let vc := add (word v c) vd
  let vb := rotr (word v b ^^^ vc) 12
  let va := add (add va vb) y
  let vd := rotr (vd ^^^ va) 8
  let vc := add vc vd
  let vb := rotr (vb ^^^ vc) 7
  (((v.set a va).set b vb).set c vc).set d vd

/-- Round `r` of the compression function: G on the four columns and the four diagonals of the
working vector, each with the two message words that row `r` of the schedule names. -/
def round (m : List Nat) (r : Nat) (v : List Nat) : List Nat :=
  let x (k : Nat) := word m (sched r k)
  let v := mix v 0 4 8 12 (x 0) (x 1)
  let v := mix v 1 5 9 13 (x 2) (x 3)
  let v := mix v 2 6 10 14 (x 4) (x 5)
  let v := mix v 3 7 11 15 (x 6) (x 7)
  let v := mix v 0 5 10 15 (x 8) (x 9)
  let v := mix v 1 6 11 12 (x 10) (x 11)
  let v := mix v 2 7 8 13 (x 12) (x 13)
  mix v 3 4 9 14 (x 14) (x 15)

/-- The first `n` rounds of the compression of the block `m`, from round 0. -/
def rounds (m : List Nat) : Nat → List Nat → List Nat
  | 0, v => v
  | n + 1, v => round m n (rounds m n v)

/-- The working vector at the start of a compression, from the state `h` and the count `t` of
bytes compressed: the state, the initialisation vector, the count added into words 12 and 13, and
word 14 inverted for the last block. -/
def initVec (h : List Nat) (t : Nat) (last : Bool) : List Nat :=
  h ++ [word iv 0, word iv 1, word iv 2, word iv 3, word iv 4 ^^^ (t % 2 ^ 32),
    word iv 5 ^^^ (t / 2 ^ 32 % 2 ^ 32), if last then word iv 6 ^^^ 0xFFFFFFFF else word iv 6,
    word iv 7]

/-- The compression function F of section 3.2 of the state `h` with the sixteen words of a block
`m`: ten rounds, then each word of the state added to both halves of the working vector by
exclusive or. -/
def compress (h m : List Nat) (t : Nat) (last : Bool) : List Nat :=
  let v := rounds m 10 (initVec h t last)
  (List.range 8).map fun i => word h i ^^^ word v i ^^^ word v (i + 8)

/-- The state after the blocks of `d` from the state `h`, for `n` blocks of 64 bytes each, the
last one padded with zeros: `t` counts the bytes compressed before them and `total` all bytes of
the message, which the last block's count gives. -/
def blocks (total : Nat) : Nat → Nat → List Nat → List Nat → List Nat
  | 0, _, _, h => h
  | n + 1, t, d, h =>
    let block := leWords ((d.take 64) ++ List.replicate (64 - (d.take 64).length) 0)
    let last := n == 0
    blocks total n (t + 64) (d.drop 64) (compress h block (if last then total else t + 64) last)

/-- The state of section 2.5 before the first block, for a key of `kk` bytes and an output of `nn`
bytes: the initialisation vector with the parameter block added into its first word. -/
def initState (kk nn : Nat) : List Nat :=
  (word iv 0 ^^^ 0x01010000 ^^^ (kk * 256) ^^^ nn) :: iv.drop 1

/-- BLAKE2s of section 3.3 of the message `d` with the key `key`, of at most 32 bytes, for an
output of `nn` bytes from 1 to 32. A key is padded with zeros to a block of its own and
compressed before the message, and a message with neither key nor bytes is one block of zeros. -/
def blake2s (key d : List Nat) (nn : Nat) : List Nat :=
  let padded := if key.length = 0 then d else key ++ List.replicate (64 - key.length) 0 ++ d
  let n := max 1 ((padded.length + 63) / 64)
  (serialize (blocks padded.length n 0 padded (initState key.length nn))).take nn

/-- The hash of WireGuard, BLAKE2s without a key and with 32 bytes of output. -/
def hash (d : List Nat) : List Nat := blake2s [] d 32

/-- The MAC of WireGuard, BLAKE2s with a key and 16 bytes of output. -/
def mac (key d : List Nat) : List Nat := blake2s key d 16

/-- HMAC of RFC 2104 over BLAKE2s, whose block has 64 bytes, for a key of at most 64 bytes:
the hash of the key padded with `0x5c` and the inner hash, which is the hash of the key padded
with `0x36` and the message. -/
def hmac (key d : List Nat) : List Nat :=
  let k := key ++ List.replicate (64 - key.length) 0
  hash (k.map (· ^^^ 0x5c) ++ hash (k.map (· ^^^ 0x36) ++ d))

/-- The key derivation of WireGuard over HMAC-BLAKE2s, which gives `n` outputs of 32 bytes for
the chaining key `key` and the input `d`: `τ₀ = HMAC(key, d)`, `τ₁ = HMAC(τ₀, 1)` and each later
`τᵢ = HMAC(τ₀, τᵢ₋₁ ‖ i)`. -/
def kdf (key d : List Nat) (n : Nat) : List (List Nat) :=
  let t0 := hmac key d
  let rec go : Nat → Nat → List Nat → List (List Nat)
    | 0, _, _ => []
    | k + 1, i, prev =>
      let t := hmac t0 (prev ++ [i])
      t :: go k (i + 1) t
  go n 1 []

end Millipede.Examples.Rfc7693
