module

/-!
# ChaCha20 and Poly1305 as RFC 8439 specifies them

This module is the specification that the AEAD of `Millipede/Examples/Crypto/CtA.lean`,
`Poly1305.lean` and `Aead.lean` is proved against, written as plain Lean functions that follow
the sections of RFC 8439. A word of ChaCha20 is a number below `2^32` and a byte one below 256,
because the contracts of Millipede read words and bytes as natural numbers, so the specification
works in `Nat` and states each reduction modulo `2^32` or `2^130 - 5` explicitly.
`Millipede/Tests/Programs/Aead.lean` checks it against the test vectors of the RFC.

The ChaCha20 part is the quarter round of section 2.1, the block function of section 2.3 and the
encryption of section 2.4, stated byte by byte. The Poly1305 part is the MAC of section 2.5 and
the key generation of section 2.6, and the AEAD construction of section 2.8 joins them.
-/

@[expose] public section

namespace Millipede.Examples.Rfc8439

/-! ## Numbers and bytes -/

/-- The number whose bytes, least significant first, are `l`. -/
def leNum (l : List Nat) : Nat := l.foldr (fun b acc => b + 256 * acc) 0

/-- The `n` bytes of `v`, least significant first, dropping the bytes above them. -/
def leBytes : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => v % 256 :: leBytes n (v / 256)

/-- The words of a list of bytes, each four bytes in little-endian order. -/
def leWords : List Nat → List Nat
  | b0 :: b1 :: b2 :: b3 :: rest => leNum [b0, b1, b2, b3] :: leWords rest
  | _ => []

/-! ## ChaCha20 -/

/-- The sum of two words modulo `2^32`. -/
def add (a b : Nat) : Nat := (a + b) % 2 ^ 32

/-- The word `x` rotated left by `n` bits, for `n` from 1 to 31: the bits shifted out at the top
come back at the bottom. -/
def rotl (x n : Nat) : Nat := x * 2 ^ n % 2 ^ 32 + x / 2 ^ (32 - n)

/-- The word at index `i` of the state `s`. -/
def word (s : List Nat) (i : Nat) : Nat := s.getD i 0

/-- The four words a quarter round gives. This is data. -/
structure Quad where
  /-- the first word -/
  a : Nat
  /-- the second word -/
  b : Nat
  /-- the third word -/
  c : Nat
  /-- the fourth word -/
  d : Nat

/-- The quarter round of section 2.1 on four words, its eight steps in order. -/
def qr (a b c d : Nat) : Quad :=
  let a := add a b
  let d := rotl (d ^^^ a) 16
  let c := add c d
  let b := rotl (b ^^^ c) 12
  let a := add a b
  let d := rotl (d ^^^ a) 8
  let c := add c d
  let b := rotl (b ^^^ c) 7
  ⟨a, b, c, d⟩

/-- The quarter round of section 2.2 on the words at `a`, `b`, `c` and `d` of the state `s`, which
writes the four words it gives back in that order. -/
def quarter (s : List Nat) (a b c d : Nat) : List Nat :=
  let q := qr (word s a) (word s b) (word s c) (word s d)
  (((s.set a q.a).set b q.b).set c q.c).set d q.d

/-- A double round: four quarter rounds on the columns of the state and four on its diagonals. -/
def doubleRound (s : List Nat) : List Nat :=
  let s := quarter s 0 4 8 12
  let s := quarter s 1 5 9 13
  let s := quarter s 2 6 10 14
  let s := quarter s 3 7 11 15
  let s := quarter s 0 5 10 15
  let s := quarter s 1 6 11 12
  let s := quarter s 2 7 8 13
  quarter s 3 4 9 14

/-- The state of section 2.3 for the eight words of a key, a block counter and the three words of
a nonce: four constants, the key, the counter and the nonce. -/
def stateOf (kw : List Nat) (counter : Nat) (nw : List Nat) : List Nat :=
  [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574] ++ kw ++ [counter % 2 ^ 32] ++ nw

/-- The state for a key of 32 bytes and a nonce of 12 bytes, each read as little-endian words. -/
def initState (key : List Nat) (counter : Nat) (nonce : List Nat) : List Nat :=
  stateOf (leWords key) counter (leWords nonce)

/-- The block function of section 2.3 on a state: twenty rounds, then each word added to the word
of the state it started from. -/
def blockOf (s : List Nat) : List Nat :=
  List.zipWith add (Nat.repeat doubleRound 10 s) s

/-- The block function as sixteen words. -/
def block (key : List Nat) (counter : Nat) (nonce : List Nat) : List Nat :=
  blockOf (initState key counter nonce)

/-- The 64 bytes of a block, each word serialised in little-endian order. -/
def serialize (ws : List Nat) : List Nat := ws.flatMap (leBytes 4)

/-- The key stream of `n` blocks from the block counter `counter`, for a key and a nonce given as
words. -/
def keyStream (kw : List Nat) (counter : Nat) (nw : List Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => serialize (blockOf (stateOf kw counter nw)) ++ keyStream kw (counter + 1) nw n

/-- Each byte of `msg` added to the byte of the key stream at its position, for a key and a nonce
given as words. -/
def encryptWords (kw : List Nat) (counter : Nat) (nw : List Nat) (msg : List Nat) : List Nat :=
  List.zipWith (· ^^^ ·) msg (keyStream kw counter nw ((msg.length + 63) / 64))

/-- The encryption of section 2.4. Decryption is the same function. -/
def encrypt (key : List Nat) (counter : Nat) (nonce : List Nat) (msg : List Nat) : List Nat :=
  encryptWords (leWords key) counter (leWords nonce) msg

/-! ## Poly1305 -/

/-- The prime `2^130 - 5` that Poly1305 computes modulo. -/
def prime : Nat := 2 ^ 130 - 5

/-- The clamp of section 2.5 on the first half of a one-time key, which clears 22 bits of `r`. -/
def clamp (r : Nat) : Nat := r &&& 0x0ffffffc0ffffffc0ffffffc0fffffff

/-- The accumulator after the blocks of `msg` from the accumulator `acc`, for `n` blocks: each
block of up to 16 bytes is read as a number with a one byte above it, added to the accumulator, and
the sum multiplied by `r` modulo the prime. -/
def macBlocks (r : Nat) : Nat → List Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, msg, acc =>
    macBlocks r n (msg.drop 16)
      ((acc + leNum (msg.take 16) + 2 ^ (8 * (msg.take 16).length)) * r % prime)

/-- The Poly1305 MAC of section 2.5 of `msg` under the one-time key `key` of 32 bytes: the
accumulator over every block, plus the second half of the key, as 16 bytes. -/
def mac (key msg : List Nat) : List Nat :=
  let r := clamp (leNum (key.take 16))
  let s := leNum ((key.drop 16).take 16)
  leBytes 16 (macBlocks r ((msg.length + 15) / 16) msg 0 + s)

/-- The one-time key of section 2.6, the first 32 bytes of the block of counter zero. -/
def macKey (key nonce : List Nat) : List Nat :=
  (serialize (block key 0 nonce)).take 32

/-! ## The AEAD construction -/

/-- The zero bytes that pad `l` to a multiple of 16 bytes. -/
def pad16 (l : List Nat) : List Nat := List.replicate ((16 - l.length % 16) % 16) 0

/-- The message the tag of section 2.8 is computed over: the additional data and the ciphertext,
each padded to 16 bytes, and their lengths as numbers of eight bytes. -/
def macData (aad ct : List Nat) : List Nat :=
  aad ++ pad16 aad ++ ct ++ pad16 ct ++ leBytes 8 aad.length ++ leBytes 8 ct.length

/-- The tag of the ciphertext `ct` with the additional data `aad` under `key` and `nonce`. -/
def tag (key nonce aad ct : List Nat) : List Nat :=
  mac (macKey key nonce) (macData aad ct)

/-- The sealed message of section 2.8: the ciphertext, from block counter one, then its tag. -/
def aeadSeal (key nonce aad pt : List Nat) : List Nat :=
  let ct := encrypt key 1 nonce pt
  ct ++ tag key nonce aad ct

/-- The opening of a ciphertext and its tag: the plaintext when the tag is the ciphertext's, and
nothing otherwise. -/
def aeadOpen (key nonce aad ct received : List Nat) : Option (List Nat) :=
  if tag key nonce aad ct = received then some (encrypt key 1 nonce ct) else none

end Millipede.Examples.Rfc8439
