module

public import Millipede.Meta
public import Millipede.Lib.Bytes

/-!
# FIPS 197 AES-256 and NIST SP 800-38A AES-256-CTR in constant-time mode

This module implements FIPS 197 AES-256 key expansion (`aes256Expand`), 14-round block encryption
(`aes256EncryptBlock` and `aes256Encrypt`), and NIST SP 800-38A CTR mode (`aes256CtrXor`) in
constant-time mode (`set_option mp.constantTime true`), generic over a secrecy label `ℓ`.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Lib.Crypto.Aes

open Millipede
open Millipede.Lib
-- The secrecy label shared by all generic AES-256 and CTR routines.
variable {ℓ : Secrecy}

/-! ## FIPS 197 parameters -/

/-- The length in bytes of an AES-256 key. -/
public abbrev keyLen : Nat :=
  32

/-- The length in bytes of an AES block. -/
public abbrev blockLen : Nat :=
  16

/-- The number of rounds of AES-256. -/
public abbrev roundCount : Nat :=
  14

/-- The number of 32-bit words in an AES-256 key. -/
public abbrev keyWords : Nat :=
  8

/-- The number of 32-bit words in an expanded AES-256 key. -/
public abbrev expandedWords : Nat :=
  60

/-- The length in bytes of an expanded AES-256 key. -/
public abbrev expandedKeyLen : Nat :=
  240

/-- The longest message accepted in one CTR call, 65536 bytes. -/
public abbrev maxMsgLen : Nat :=
  65536

/-- The most blocks processed in one CTR call, `65536 / 16`. -/
public abbrev maxCtrBlocks : Nat :=
  4096

/-! ## FIPS 197 and NIST SP 800-38A mathematical specification -/

/-- Multiplication by `x` in `GF(2^8)` with irreducible polynomial `x^8 + x^4 + x^3 + x + 1`. -/
@[expose]
public def xtimeSpec (b : UInt8) : UInt8 :=
  (b <<< 1) ^^^ (if b &&& 0x80 != 0 then 0x1b else 0)

/-- `k` steps of Russian peasant multiplication in `GF(2^8)`. -/
@[expose]
public def gfMulStep (k : Nat) (acc p q : UInt8) : UInt8 :=
  match k with
  | 0 => acc
  | k' + 1 =>
    let acc' := if q &&& 1 != 0 then acc ^^^ p else acc
    gfMulStep k' acc' (xtimeSpec p) (q >>> 1)

/-- Multiplication in `GF(2^8)`. -/
@[expose]
public def gfMulSpec (a b : UInt8) : UInt8 :=
  gfMulStep 8 0 a b

/-- Multiplicative inverse in `GF(2^8)` via `a^254`, with `0 ↦ 0`. -/
@[expose]
public def gfInvSpec (a : UInt8) : UInt8 :=
  let a2 := gfMulSpec a a
  let a3 := gfMulSpec a2 a
  let a6 := gfMulSpec a3 a3
  let a12 := gfMulSpec a6 a6
  let a15 := gfMulSpec a12 a3
  let a30 := gfMulSpec a15 a15
  let a60 := gfMulSpec a30 a30
  let a120 := gfMulSpec a60 a60
  let a240 := gfMulSpec a120 a120
  gfMulSpec (gfMulSpec a240 a12) a2

/-- Rotate a byte left by `k % 8` bits. -/
@[expose]
public def rotl8Spec (b : UInt8) (k : Nat) : UInt8 :=
  let s := k % 8
  if s = 0 then b else (b <<< UInt8.ofNat s) ||| (b >>> UInt8.ofNat (8 - s))

/-- FIPS 197 S-box: `GF(2^8)` inverse followed by the affine transformation over `GF(2)`. -/
@[expose]
public def sboxSpec (a : UInt8) : UInt8 :=
  let b := gfInvSpec a
  b ^^^ rotl8Spec b 1 ^^^ rotl8Spec b 2 ^^^ rotl8Spec b 3 ^^^ rotl8Spec b 4 ^^^ 0x63

/-- AES-256 round constants `Rcon[1..7]` (leading bytes of each 32-bit `Rcon[i/8]`). -/
@[expose]
public def rconList : List UInt8 :=
  [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40]

/-- `rconList` equals repeated `xtimeSpec` starting at `1`. -/
public theorem rconList_eq : rconList = (List.range 7).map (fun i => Nat.repeat xtimeSpec i 1) := by
  decide

/-- Precomputed GF(2^8) inverse table (`a^254` in `GF(2^8)`), verified against `gfInvSpec`. -/
@[expose]
public def gfInvTableList : List UInt8 :=
  [0x00, 0x01, 0x8d, 0xf6, 0xcb, 0x52, 0x7b, 0xd1, 0xe8, 0x4f, 0x29, 0xc0, 0xb0, 0xe1, 0xe5, 0xc7,
    0x74, 0xb4, 0xaa, 0x4b, 0x99, 0x2b, 0x60, 0x5f, 0x58, 0x3f, 0xfd, 0xcc, 0xff, 0x40, 0xee, 0xb2,
    0x3a, 0x6e, 0x5a, 0xf1, 0x55, 0x4d, 0xa8, 0xc9, 0xc1, 0x0a, 0x98, 0x15, 0x30, 0x44, 0xa2, 0xc2,
    0x2c, 0x45, 0x92, 0x6c, 0xf3, 0x39, 0x66, 0x42, 0xf2, 0x35, 0x20, 0x6f, 0x77, 0xbb, 0x59, 0x19,
    0x1d, 0xfe, 0x37, 0x67, 0x2d, 0x31, 0xf5, 0x69, 0xa7, 0x64, 0xab, 0x13, 0x54, 0x25, 0xe9, 0x09,
    0xed, 0x5c, 0x05, 0xca, 0x4c, 0x24, 0x87, 0xbf, 0x18, 0x3e, 0x22, 0xf0, 0x51, 0xec, 0x61, 0x17,
    0x16, 0x5e, 0xaf, 0xd3, 0x49, 0xa6, 0x36, 0x43, 0xf4, 0x47, 0x91, 0xdf, 0x33, 0x93, 0x21, 0x3b,
    0x79, 0xb7, 0x97, 0x85, 0x10, 0xb5, 0xba, 0x3c, 0xb6, 0x70, 0xd0, 0x06, 0xa1, 0xfa, 0x81, 0x82,
    0x83, 0x7e, 0x7f, 0x80, 0x96, 0x73, 0xbe, 0x56, 0x9b, 0x9e, 0x95, 0xd9, 0xf7, 0x02, 0xb9, 0xa4,
    0xde, 0x6a, 0x32, 0x6d, 0xd8, 0x8a, 0x84, 0x72, 0x2a, 0x14, 0x9f, 0x88, 0xf9, 0xdc, 0x89, 0x9a,
    0xfb, 0x7c, 0x2e, 0xc3, 0x8f, 0xb8, 0x65, 0x48, 0x26, 0xc8, 0x12, 0x4a, 0xce, 0xe7, 0xd2, 0x62,
    0x0c, 0xe0, 0x1f, 0xef, 0x11, 0x75, 0x78, 0x71, 0xa5, 0x8e, 0x76, 0x3d, 0xbd, 0xbc, 0x86, 0x57,
    0x0b, 0x28, 0x2f, 0xa3, 0xda, 0xd4, 0xe4, 0x0f, 0xa9, 0x27, 0x53, 0x04, 0x1b, 0xfc, 0xac, 0xe6,
    0x7a, 0x07, 0xae, 0x63, 0xc5, 0xdb, 0xe2, 0xea, 0x94, 0x8b, 0xc4, 0xd5, 0x9d, 0xf8, 0x90, 0x6b,
    0xb1, 0x0d, 0xd6, 0xeb, 0xc6, 0x0e, 0xcf, 0xad, 0x08, 0x4e, 0xd7, 0xe3, 0x5d, 0x50, 0x1e, 0xb3,
    0x5b, 0x23, 0x38, 0x34, 0x68, 0x46, 0x03, 0x8c, 0xdd, 0x9c, 0x7d, 0xa0, 0xcd, 0x1a, 0x41, 0x1c]

/-- Precomputed FIPS 197 S-box table, verified against `sboxSpec`. -/
@[expose]
public def sboxTableList : List UInt8 :=
  [0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
    0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
    0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
    0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
    0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
    0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
    0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
    0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
    0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
    0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
    0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
    0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
    0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
    0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
    0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
    0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16]

def checkGfInvRange (base : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let idx := base + k
    (gfInvSpec (UInt8.ofNat idx) == gfInvTableList.getD idx 0) && checkGfInvRange base k

theorem checkGfInv_0 : checkGfInvRange 0 64 = true := by decide +kernel

theorem checkGfInv_1 : checkGfInvRange 64 64 = true := by decide +kernel

theorem checkGfInv_2 : checkGfInvRange 128 64 = true := by decide +kernel

theorem checkGfInv_3 : checkGfInvRange 192 64 = true := by decide +kernel

theorem checkGfInvRange_eq (base count : Nat) (h : checkGfInvRange base count = true) :
    ∀ k, k < count → gfInvSpec (UInt8.ofNat (base + k)) = gfInvTableList.getD (base + k) 0 := by
  induction count with
  | zero =>
    intro k hk
    omega
  | succ n ih =>
    intro k hk
    simp only [checkGfInvRange, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih h.2 k hlt
    · exact h.1

/-- `gfInvSpec` agrees with `gfInvTableList` on all 256 byte inputs. -/
public theorem gfInvSpec_eq_table (a : UInt8) : gfInvSpec a = gfInvTableList.getD a.toNat 0 := by
  have ha := a.toNat_lt
  by_cases h0 : a.toNat < 64
  · simpa [UInt8.ofNat_toNat] using checkGfInvRange_eq 0 64 checkGfInv_0 a.toNat h0
  by_cases h1 : a.toNat < 128
  · simpa [UInt8.ofNat_toNat, show 64 + (a.toNat - 64) = a.toNat by omega] using
      checkGfInvRange_eq 64 64 checkGfInv_1 (a.toNat - 64) (by omega)
  by_cases h2 : a.toNat < 192
  · simpa [UInt8.ofNat_toNat, show 128 + (a.toNat - 128) = a.toNat by omega] using
      checkGfInvRange_eq 128 64 checkGfInv_2 (a.toNat - 128) (by omega)
  · simpa [UInt8.ofNat_toNat, show 192 + (a.toNat - 192) = a.toNat by omega] using
      checkGfInvRange_eq 192 64 checkGfInv_3 (a.toNat - 192) (by omega)

theorem gfInvTable_all :
    (List.range 256).all
        (fun i =>
          let a := UInt8.ofNat i
          let inv := gfInvTableList.getD i 0
          (if a == 0 then inv == 0 else gfMulSpec a inv == 1)) =
      true := by
  decide +kernel

/-- `gfInvSpec` is the true multiplicative inverse in `GF(2^8)` for every byte. -/
public theorem gfInvSpec_correct (a : UInt8) :
    (a = 0 → gfInvSpec a = 0) ∧ (a ≠ 0 → gfMulSpec a (gfInvSpec a) = 1) := by
  have h := List.all_eq_true.mp gfInvTable_all a.toNat (by simp [a.toNat_lt])
  simp only [UInt8.ofNat_toNat, ← gfInvSpec_eq_table] at h
  by_cases ha : a = 0
  · simp [ha] at h ⊢
    exact h
  · simp [ha] at h ⊢
    exact h

theorem sboxAffine_all :
    (List.range 256).all
        (fun i =>
          let b := gfInvTableList.getD i 0
          (b ^^^ rotl8Spec b 1 ^^^ rotl8Spec b 2 ^^^ rotl8Spec b 3 ^^^ rotl8Spec b 4 ^^^ 0x63) ==
            sboxTableList.getD i 0) =
      true := by
  decide +kernel

/-- `sboxSpec` agrees with `sboxTableList` on all 256 byte inputs. -/
public theorem sboxSpec_eq_table (a : UInt8) : sboxSpec a = sboxTableList.getD a.toNat 0 := by
  have h := List.all_eq_true.mp sboxAffine_all a.toNat (by simp [a.toNat_lt])
  simp only [beq_iff_eq, ← gfInvSpec_eq_table] at h
  exact h

/-- Byte `i` of `bs`, defaulting to `0` past the end. -/
@[expose]
public def byteAt (bs : List UInt8) (i : Nat) : UInt8 :=
  bs.getD i 0

/-- Append expanded word `i` (4 bytes, for `8 ≤ i < 60`) to `rk` per FIPS 197 Section 5.2. -/
@[expose]
public def expandWordSpec (rk : List UInt8) (i : Nat) : List UInt8 :=
  let prev := 4 * (i - 1)
  let back := 4 * (i - 8)
  let t0 := byteAt rk prev
  let t1 := byteAt rk (prev + 1)
  let t2 := byteAt rk (prev + 2)
  let t3 := byteAt rk (prev + 3)
  let (u0, u1, u2, u3) :=
    if i % 8 == 0 then
      (sboxSpec t1 ^^^ rconList.getD (i / 8 - 1) 0, sboxSpec t2, sboxSpec t3, sboxSpec t0)
    else
      if i % 8 == 4 then (sboxSpec t0, sboxSpec t1, sboxSpec t2, sboxSpec t3) else (t0, t1, t2, t3)
  rk ++
    [byteAt rk back ^^^ u0, byteAt rk (back + 1) ^^^ u1, byteAt rk (back + 2) ^^^ u2,
      byteAt rk (back + 3) ^^^ u3]

/-- First `n` expanded words beyond the initial 8 key words (`0 ≤ n ≤ 52`). -/
@[expose]
public def aes256ExpandWordsSpec (key : List UInt8) : Nat → List UInt8
  | 0 => (List.range keyLen).map (byteAt key)
  | n + 1 => expandWordSpec (aes256ExpandWordsSpec key n) (8 + n)

/-- Full 240-byte FIPS 197 AES-256 key schedule from a 32-byte key. -/
@[expose]
public def aes256ExpandSpec (key : List UInt8) : List UInt8 :=
  aes256ExpandWordsSpec key (expandedWords - keyWords)

/-- FIPS 197 `SubBytes` on a 16-byte state. -/
@[expose]
public def subBytesSpec (st : List UInt8) : List UInt8 :=
  (List.range blockLen).map fun i => sboxSpec (byteAt st i)

/-- Source byte index for FIPS 197 `ShiftRows` at byte `i`. -/
@[expose]
public def shiftRowsIdx (i : Nat) : Nat :=
  (i % 4) + 4 * ((i / 4 + i % 4) % 4)

/-- FIPS 197 `ShiftRows` on a 16-byte state. -/
@[expose]
public def shiftRowsSpec (st : List UInt8) : List UInt8 :=
  (List.range blockLen).map fun i => byteAt st (shiftRowsIdx i)

/-- Row `r` of a FIPS 197 `MixColumns` column `(s0, s1, s2, s3)`. -/
@[expose]
public def mixColByte (s0 s1 s2 s3 : UInt8) (r : Nat) : UInt8 :=
  match r with
  | 0 => gfMulSpec 2 s0 ^^^ gfMulSpec 3 s1 ^^^ s2 ^^^ s3
  | 1 => s0 ^^^ gfMulSpec 2 s1 ^^^ gfMulSpec 3 s2 ^^^ s3
  | 2 => s0 ^^^ s1 ^^^ gfMulSpec 2 s2 ^^^ gfMulSpec 3 s3
  | _ => gfMulSpec 3 s0 ^^^ s1 ^^^ s2 ^^^ gfMulSpec 2 s3

/-- FIPS 197 `MixColumns` on a 16-byte state. -/
@[expose]
public def mixColumnsSpec (st : List UInt8) : List UInt8 :=
  (List.range blockLen).map fun i =>
    let c := (i / 4) * 4
    mixColByte (byteAt st c) (byteAt st (c + 1)) (byteAt st (c + 2)) (byteAt st (c + 3)) (i % 4)

/-- FIPS 197 `AddRoundKey` for round `round` using expanded key `rk`. -/
@[expose]
public def addRoundKeySpec (st rk : List UInt8) (round : Nat) : List UInt8 :=
  (List.range blockLen).map fun i => byteAt st i ^^^ byteAt rk (blockLen * round + i)

/-- One main AES round (`1 ≤ round ≤ 13`). -/
@[expose]
public def aesRoundSpec (rk : List UInt8) (round : Nat) (st : List UInt8) : List UInt8 :=
  addRoundKeySpec (mixColumnsSpec (shiftRowsSpec (subBytesSpec st))) rk round

/-- Rounds `0..r` of AES-256 starting from `st`. -/
@[expose]
public def aesRoundsSpec (rk : List UInt8) : Nat → List UInt8 → List UInt8
  | 0, st => addRoundKeySpec st rk 0
  | r + 1, st => aesRoundSpec rk (r + 1) (aesRoundsSpec rk r st)

/-- FIPS 197 AES-256 14-round block encryption using pre-expanded round key `rk`. -/
@[expose]
public def aes256EncryptRkSpec (rk inp : List UInt8) : List UInt8 :=
  let st13 := aesRoundsSpec rk 13 inp
  addRoundKeySpec (shiftRowsSpec (subBytesSpec st13)) rk roundCount

/-- Full FIPS 197 AES-256 block encryption from 32-byte `key` and 16-byte `inp`. -/
@[expose]
public def aes256Spec (key inp : List UInt8) : List UInt8 :=
  aes256EncryptRkSpec (aes256ExpandSpec key) inp

/-- Counter block `iv + blkIdx (mod 2^128)` in big-endian 16-byte order. -/
@[expose]
public def ctrBlockSpec (iv : List UInt8) (blkIdx : Nat) : List UInt8 :=
  encodeBE blockLen (decodeBE iv + blkIdx)

/-- `n` concatenated keystream blocks starting from counter `iv` using expanded key `rk`. -/
@[expose]
public def aes256CtrBlocks (rk iv : List UInt8) : Nat → List UInt8
  | 0 => []
  | n + 1 => aes256CtrBlocks rk iv n ++ aes256EncryptRkSpec rk (ctrBlockSpec iv n)

/-- NIST SP 800-38A AES-256-CTR encryption/decryption of `msg` under `key` and
initial counter `iv`. -/
@[expose]
public def aes256CtrSpec (key iv msg : List UInt8) : List UInt8 :=
  let rk := aes256ExpandSpec key
  let blocks := (msg.length + blockLen - 1) / blockLen
  List.zipWith (· ^^^ ·) msg (aes256CtrBlocks rk iv blocks)

/-! ## Boyar-Peralta bitsliced S-box specification -/

/-- Eight bit-planes for a bitsliced byte from most-significant `b0` to least-significant `b7`.
This is data. -/
public structure Bits8 (α : Type) where
  /-- Most-significant bit 7. -/
  b0 : α
  /-- bit 6 -/
  b1 : α
  /-- bit 5 -/
  b2 : α
  /-- bit 4 -/
  b3 : α
  /-- bit 3 -/
  b4 : α
  /-- bit 2 -/
  b5 : α
  /-- bit 1 -/
  b6 : α
  /-- Least-significant bit 0. -/
  b7 : α
  deriving Data

/-- Apply `f` pointwise to all 8 planes of a `Bits8`. -/
@[expose]
public def Bits8.map {α β : Type} (f : α → β) (x : Bits8 α) : Bits8 β :=
  ⟨f x.b0, f x.b1, f x.b2, f x.b3, f x.b4, f x.b5, f x.b6, f x.b7⟩

/-- Intermediate wires `y1` through `y21` and `x7` from Boyar-Peralta stage 1. This is data. -/
public structure BpY (α : Type) where
  /-- wire y1 -/
  y1 : α
  /-- wire y2 -/
  y2 : α
  /-- wire y3 -/
  y3 : α
  /-- wire y4 -/
  y4 : α
  /-- wire y5 -/
  y5 : α
  /-- wire y6 -/
  y6 : α
  /-- wire y7 -/
  y7 : α
  /-- wire y8 -/
  y8 : α
  /-- wire y9 -/
  y9 : α
  /-- wire y10 -/
  y10 : α
  /-- wire y11 -/
  y11 : α
  /-- wire y12 -/
  y12 : α
  /-- wire y13 -/
  y13 : α
  /-- wire y14 -/
  y14 : α
  /-- wire y15 -/
  y15 : α
  /-- wire y16 -/
  y16 : α
  /-- wire y17 -/
  y17 : α
  /-- wire y18 -/
  y18 : α
  /-- wire y19 -/
  y19 : α
  /-- wire y20 -/
  y20 : α
  /-- wire y21 -/
  y21 : α
  /-- wire x7 -/
  x7 : α
  deriving Data

@[expose]
public def BpY.map {α β : Type} (f : α → β) (y : BpY α) : BpY β :=
  ⟨f y.y1, f y.y2, f y.y3, f y.y4, f y.y5, f y.y6, f y.y7, f y.y8, f y.y9, f y.y10, f y.y11,
    f y.y12, f y.y13, f y.y14, f y.y15, f y.y16, f y.y17, f y.y18, f y.y19, f y.y20, f y.y21,
    f y.x7⟩

/-- Intermediate wires `(t21..t24)` from Boyar-Peralta stage 2. This is data. -/
public structure BpQ (α : Type) where
  /-- wire t21 -/
  t21 : α
  /-- wire t22 -/
  t22 : α
  /-- wire t23 -/
  t23 : α
  /-- wire t24 -/
  t24 : α
  deriving Data

@[expose]
public def BpQ.map {α β : Type} (f : α → β) (q : BpQ α) : BpQ β :=
  ⟨f q.t21, f q.t22, f q.t23, f q.t24⟩

/-- Intermediate wires `(t29, t33, t37, t40..t45)` from Boyar-Peralta stage 3. This is data. -/
public structure BpK (α : Type) where
  /-- wire t29 -/
  t29 : α
  /-- wire t33 -/
  t33 : α
  /-- wire t37 -/
  t37 : α
  /-- wire t40 -/
  t40 : α
  /-- wire t41 -/
  t41 : α
  /-- wire t42 -/
  t42 : α
  /-- wire t43 -/
  t43 : α
  /-- wire t44 -/
  t44 : α
  /-- wire t45 -/
  t45 : α
  deriving Data

@[expose]
public def BpK.map {α β : Type} (f : α → β) (k : BpK α) : BpK β :=
  ⟨f k.t29, f k.t33, f k.t37, f k.t40, f k.t41, f k.t42, f k.t43, f k.t44, f k.t45⟩

/-- Product wires `(z0..z17)` from Boyar-Peralta stage 4. This is data. -/
public structure BpZ (α : Type) where
  /-- wire z0 -/
  z0 : α
  /-- wire z1 -/
  z1 : α
  /-- wire z2 -/
  z2 : α
  /-- wire z3 -/
  z3 : α
  /-- wire z4 -/
  z4 : α
  /-- wire z5 -/
  z5 : α
  /-- wire z6 -/
  z6 : α
  /-- wire z7 -/
  z7 : α
  /-- wire z8 -/
  z8 : α
  /-- wire z9 -/
  z9 : α
  /-- wire z10 -/
  z10 : α
  /-- wire z11 -/
  z11 : α
  /-- wire z12 -/
  z12 : α
  /-- wire z13 -/
  z13 : α
  /-- wire z14 -/
  z14 : α
  /-- wire z15 -/
  z15 : α
  /-- wire z16 -/
  z16 : α
  /-- wire z17 -/
  z17 : α
  deriving Data

@[expose]
public def BpZ.map {α β : Type} (f : α → β) (z : BpZ α) : BpZ β :=
  ⟨f z.z0, f z.z1, f z.z2, f z.z3, f z.z4, f z.z5, f z.z6, f z.z7, f z.z8, f z.z9, f z.z10, f z.z11,
    f z.z12, f z.z13, f z.z14, f z.z15, f z.z16, f z.z17⟩

/-- Boyar-Peralta stage 1 (top linear transform). -/
@[expose]
public def bpTopFn {α : Type} (bxor : α → α → α) (x : Bits8 α) : BpY α :=
  let y14 := bxor x.b3 x.b5
  let y13 := bxor x.b0 x.b6
  let y9 := bxor x.b0 x.b3
  let y8 := bxor x.b0 x.b5
  let t0 := bxor x.b1 x.b2
  let y1 := bxor t0 x.b7
  let y4 := bxor y1 x.b3
  let y12 := bxor y13 y14
  let y2 := bxor y1 x.b0
  let y5 := bxor y1 x.b6
  let y3 := bxor y5 y8
  let t1 := bxor x.b4 y12
  let y15 := bxor t1 x.b5
  let y20 := bxor t1 x.b1
  let y6 := bxor y15 x.b7
  let y10 := bxor y15 t0
  let y11 := bxor y20 y9
  let y7 := bxor x.b7 y11
  let y17 := bxor y10 y11
  let y19 := bxor y10 y8
  let y16 := bxor t0 y11
  let y21 := bxor y13 y16
  let y18 := bxor x.b0 y16
  ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21,
    x.b7⟩

/-- Boyar-Peralta stage 2 (shared products to `GF(2^4)` input). -/
@[expose]
public def bpShareFn {α : Type} (bxor band : α → α → α) (y : BpY α) : BpQ α :=
  let t2 := band y.y12 y.y15
  let t3 := band y.y3 y.y6
  let t4 := bxor t3 t2
  let t5 := band y.y4 y.x7
  let t6 := bxor t5 t2
  let t7 := band y.y13 y.y16
  let t8 := band y.y5 y.y1
  let t9 := bxor t8 t7
  let t10 := band y.y2 y.y7
  let t11 := bxor t10 t7
  let t12 := band y.y9 y.y11
  let t13 := band y.y14 y.y17
  let t14 := bxor t13 t12
  let t15 := band y.y8 y.y10
  let t16 := bxor t15 t12
  let t17 := bxor t4 t14
  let t18 := bxor t6 t16
  let t19 := bxor t9 t14
  let t20 := bxor t11 t16
  let t21 := bxor t17 y.y20
  let t22 := bxor t18 y.y19
  let t23 := bxor t19 y.y21
  let t24 := bxor t20 y.y18
  ⟨t21, t22, t23, t24⟩

/-- Boyar-Peralta stage 3 (`GF(2^4)` inversion core). -/
@[expose]
public def bpInvFn {α : Type} (bxor band : α → α → α) (q : BpQ α) : BpK α :=
  let t25 := bxor q.t21 q.t22
  let t26 := band q.t21 q.t23
  let t27 := bxor q.t24 t26
  let t28 := band t25 t27
  let t29 := bxor t28 q.t22
  let t30 := bxor q.t23 q.t24
  let t31 := bxor q.t22 t26
  let t32 := band t31 t30
  let t33 := bxor t32 q.t24
  let t34 := bxor q.t23 t33
  let t35 := bxor t27 t33
  let t36 := band q.t24 t35
  let t37 := bxor t36 t34
  let t38 := bxor t27 t36
  let t39 := band t29 t38
  let t40 := bxor t25 t39
  let t41 := bxor t40 t37
  let t42 := bxor t29 t33
  let t43 := bxor t29 t40
  let t44 := bxor t33 t37
  let t45 := bxor t42 t41
  ⟨t29, t33, t37, t40, t41, t42, t43, t44, t45⟩

/-- Boyar-Peralta stage 4 (final non-linear AND layer). -/
@[expose]
public def bpMulFn {α : Type} (band : α → α → α) (y : BpY α) (k : BpK α) : BpZ α :=
  ⟨band k.t44 y.y15, band k.t37 y.y6, band k.t33 y.x7, band k.t43 y.y16, band k.t40 y.y1,
    band k.t29 y.y7, band k.t42 y.y11, band k.t45 y.y17, band k.t41 y.y10, band k.t44 y.y12,
    band k.t37 y.y3, band k.t33 y.y4, band k.t43 y.y13, band k.t40 y.y5, band k.t29 y.y2,
    band k.t42 y.y9, band k.t45 y.y14, band k.t41 y.y8⟩

/-- Boyar-Peralta stage 5 (bottom linear transform and affine constant). -/
@[expose]
public def bpBotFn {α : Type} (bxor : α → α → α) (bnot : α → α) (z : BpZ α) : Bits8 α :=
  let t46 := bxor z.z15 z.z16
  let t47 := bxor z.z10 z.z11
  let t48 := bxor z.z5 z.z13
  let t49 := bxor z.z9 z.z10
  let t50 := bxor z.z2 z.z12
  let t51 := bxor z.z2 z.z5
  let t52 := bxor z.z7 z.z8
  let t53 := bxor z.z0 z.z3
  let t54 := bxor z.z6 z.z7
  let t55 := bxor z.z16 z.z17
  let t56 := bxor z.z12 t48
  let t57 := bxor t50 t53
  let t58 := bxor z.z4 t46
  let t59 := bxor z.z3 t54
  let t60 := bxor t46 t57
  let t61 := bxor z.z14 t57
  let t62 := bxor t52 t58
  let t63 := bxor t49 t58
  let t64 := bxor z.z4 t59
  let t65 := bxor t61 t62
  let t66 := bxor z.z1 t63
  let s0 := bxor t59 t63
  let s6 := bnot (bxor t56 t62)
  let s7 := bnot (bxor t48 t60)
  let t67 := bxor t64 t65
  let s3 := bxor t53 t66
  let s4 := bxor t51 t66
  let s5 := bxor t47 t65
  let s1 := bnot (bxor t64 s3)
  let s2 := bnot (bxor t55 t67)
  ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩

/-- Full Boyar-Peralta S-box circuit over any bit/word algebra `(bxor, band, bnot)`. -/
@[expose]
public def bpSboxFn {α : Type} (bxor band : α → α → α) (bnot : α → α) (x : Bits8 α) : Bits8 α :=
  let y := bpTopFn bxor x
  let q := bpShareFn bxor band y
  let k := bpInvFn bxor band q
  let z := bpMulFn band y k
  bpBotFn bxor bnot z

/-- Split a byte into 8 booleans (`b0` = MSB, `b7` = LSB). -/
@[expose]
public def byteToBits8 (b : UInt8) : Bits8 Bool :=
  let n := b.toNat
  ⟨n.testBit 7, n.testBit 6, n.testBit 5, n.testBit 4, n.testBit 3, n.testBit 2, n.testBit 1,
    n.testBit 0⟩

/-- Reassemble 8 booleans (`b0` = MSB, `b7` = LSB) into a byte. -/
@[expose]
public def bits8ToByte (x : Bits8 Bool) : UInt8 :=
  (if x.b0 then 128 else 0) + (if x.b1 then 64 else 0) + (if x.b2 then 32 else 0) +
    (if x.b3 then 16 else 0) +
    (if x.b4 then 8 else 0) +
    (if x.b5 then 4 else 0) +
    (if x.b6 then 2 else 0) +
    (if x.b7 then 1 else 0)

/-- Boyar-Peralta S-box evaluated on a single `UInt8`. -/
@[expose]
public def bpSboxByte (b : UInt8) : UInt8 :=
  bits8ToByte (bpSboxFn xor and not (byteToBits8 b))

/-- Helper predicate: Boyar-Peralta agrees with `sboxTableList` for `count` bytes from `base`. -/
def checkBpRange (base : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let idx := base + k
    (bpSboxByte (UInt8.ofNat idx) == sboxTableList.getD idx 0) && checkBpRange base k

theorem checkBp_0 : checkBpRange 0 64 = true := by decide +kernel

theorem checkBp_1 : checkBpRange 64 64 = true := by decide +kernel

theorem checkBp_2 : checkBpRange 128 64 = true := by decide +kernel

theorem checkBp_3 : checkBpRange 192 64 = true := by decide +kernel

theorem checkBpRange_eq (base count : Nat) (h : checkBpRange base count = true) :
    ∀ k, k < count → bpSboxByte (UInt8.ofNat (base + k)) = sboxTableList.getD (base + k) 0 := by
  induction count with
  | zero =>
    intro k hk
    omega
  | succ n ih =>
    intro k hk
    simp only [checkBpRange, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih h.2 k hlt
    · exact h.1

/-- The Boyar-Peralta boolean circuit agrees with the FIPS 197 S-box on every byte. -/
public theorem bpSboxByte_eq_sboxSpec (b : UInt8) : bpSboxByte b = sboxSpec b := by
  rw [sboxSpec_eq_table]
  have hb := b.toNat_lt
  by_cases h0 : b.toNat < 64
  · simpa [UInt8.ofNat_toNat] using checkBpRange_eq 0 64 checkBp_0 b.toNat h0
  by_cases h1 : b.toNat < 128
  · simpa [UInt8.ofNat_toNat, show 64 + (b.toNat - 64) = b.toNat by omega] using
      checkBpRange_eq 64 64 checkBp_1 (b.toNat - 64) (by omega)
  by_cases h2 : b.toNat < 192
  · simpa [UInt8.ofNat_toNat, show 128 + (b.toNat - 128) = b.toNat by omega] using
      checkBpRange_eq 128 64 checkBp_2 (b.toNat - 128) (by omega)
  · simpa [UInt8.ofNat_toNat, show 192 + (b.toNat - 192) = b.toNat by omega] using
      checkBpRange_eq 192 64 checkBp_3 (b.toNat - 192) (by omega)

/-- Bit `j` of a 64-bit word. -/
@[expose]
public def bitAt (j : Nat) (w : UInt64) : Bool :=
  w.toNat.testBit j

theorem bitAt_xor (j : Nat) (a b : UInt64) : bitAt j (a ^^^ b) = xor (bitAt j a) (bitAt j b) := by
  simp [bitAt, UInt64.toNat_xor, Nat.testBit_xor]

theorem bitAt_and (j : Nat) (a b : UInt64) : bitAt j (a &&& b) = (bitAt j a && bitAt j b) := by
  simp [bitAt, UInt64.toNat_and, Nat.testBit_and]

theorem bitAt_not (j : Nat) (hj : j < 64) (a : UInt64) : bitAt j (~~~a) = !(bitAt j a) := by
  simp only [bitAt, ← UInt64.toNat_toBitVec, BitVec.testBit_toNat, UInt64.toBitVec_not,
    BitVec.getLsbD_not, hj, decide_true, Bool.true_and]

theorem bpTopFn_bit (j : Nat) (x : Bits8 UInt64) :
    (bpTopFn (· ^^^ ·) x).map (bitAt j) = bpTopFn xor (x.map (bitAt j)) := by
  simp [bpTopFn, BpY.map, Bits8.map, bitAt_xor]

theorem bpShareFn_bit (j : Nat) (y : BpY UInt64) :
    (bpShareFn (· ^^^ ·) (· &&& ·) y).map (bitAt j) = bpShareFn xor and (y.map (bitAt j)) := by
  simp [bpShareFn, BpQ.map, BpY.map, bitAt_xor, bitAt_and]

theorem bpInvFn_bit (j : Nat) (q : BpQ UInt64) :
    (bpInvFn (· ^^^ ·) (· &&& ·) q).map (bitAt j) = bpInvFn xor and (q.map (bitAt j)) := by
  simp [bpInvFn, BpK.map, BpQ.map, bitAt_xor, bitAt_and]

theorem bpMulFn_bit (j : Nat) (y : BpY UInt64) (k : BpK UInt64) :
    (bpMulFn (· &&& ·) y k).map (bitAt j) = bpMulFn and (y.map (bitAt j)) (k.map (bitAt j)) := by
  simp [bpMulFn, BpZ.map, BpY.map, BpK.map, bitAt_and]

theorem bpBotFn_bit (j : Nat) (hj : j < 64) (z : BpZ UInt64) :
    (bpBotFn (· ^^^ ·) (~~~·) z).map (bitAt j) = bpBotFn xor not (z.map (bitAt j)) := by
  simp [bpBotFn, Bits8.map, BpZ.map, bitAt_xor, bitAt_not j hj]

theorem bpSboxFn_bit (j : Nat) (hj : j < 64) (x : Bits8 UInt64) :
    (bpSboxFn (· ^^^ ·) (· &&& ·) (~~~·) x).map (bitAt j) =
      bpSboxFn xor and not (x.map (bitAt j)) := by
  simp only [bpSboxFn, bpBotFn_bit j hj, bpMulFn_bit, bpInvFn_bit, bpShareFn_bit, bpTopFn_bit]

/-! ## Bitsliced S-box helpers in constant-time mode -/

theorem bitAt_or_pack {w b s : UInt64} {j k : Nat} (hj : j < 64) (hs : s.toNat < 64) :
    bitAt k (w ||| (((b >>> s) &&& 1) <<< UInt64.ofNat j)) =
      (bitAt k w || (decide (k = j) && b.toNat.testBit s.toNat)) := by
  simp only [bitAt, UInt64.toNat_or, Nat.testBit_or]
  congr 1
  have hjn : (UInt64.ofNat j).toNat % 64 = j := by
    simp only [UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt hj]
  have hsn : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt hs
  simp only [UInt64.toNat_shiftLeft, UInt64.toNat_and, UInt64.toNat_shiftRight, hjn, hsn,
    UInt64.reduceToNat]
  have hsh : ((b.toNat >>> s.toNat) &&& 1) < 2 := by
    rw [Nat.and_one_is_mod]
    exact Nat.mod_lt _ (by decide)
  have hpow : 2 ^ j < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hj
  have hlt : (((b.toNat >>> s.toNat) &&& 1) <<< j) < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    have h01 : ((b.toNat >>> s.toNat) &&& 1) = 0 ∨ ((b.toNat >>> s.toNat) &&& 1) = 1 := by omega
    rcases h01 with h0 | h1
    · rw [h0, Nat.zero_mul]
      decide
    · rw [h1, Nat.one_mul]
      exact hpow
  rw [Nat.mod_eq_of_lt hlt, Nat.testBit_shiftLeft]
  by_cases hkj : k = j
  · subst hkj
    simp only [Nat.le_refl, decide_true, Nat.sub_self, Bool.true_and]
    rw [Nat.testBit_zero, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow,
      Nat.testBit_eq_decide_div_mod_eq, Nat.mod_mod]
  · simp only [hkj, decide_false, Bool.false_and]
    by_cases hle : j ≤ k
    · have hzero : ((b.toNat >>> s.toNat &&& 1).testBit (k - j)) = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hsh (@Nat.pow_le_pow_right 2 (by decide) 1 (k - j) (by omega)))
      simpa [hle] using hzero
    · simp [hle]

theorem unpack_val_lt (s : Bits8 UInt64) (sh : UInt64) :
    (((((s.b0 >>> sh &&& 1) <<< 7 ||| (s.b1 >>> sh &&& 1) <<< 6) ||| (s.b2 >>> sh &&& 1) <<< 5) |||
            (s.b3 >>> sh &&& 1) <<< 4) |||
          ((s.b4 >>> sh &&& 1) <<< 3 ||| (s.b5 >>> sh &&& 1) <<< 2 ||| (s.b6 >>> sh &&& 1) <<< 1 |||
            (s.b7 >>> sh &&& 1))).toNat <
      256 := by
  have hbit : ∀ w : UInt64, (w >>> sh &&& 1).toNat < 2 := fun w => by
    rw [UInt64.toNat_and, show (1 : UInt64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have h0 := hbit s.b0
  have h1 := hbit s.b1
  have h2 := hbit s.b2
  have h3 := hbit s.b3
  have h4 := hbit s.b4
  have h5 := hbit s.b5
  have h6 := hbit s.b6
  have h7 := hbit s.b7
  have hle : ∀ a b : Nat, a < 2 ^ 8 → b < 2 ^ 8 → (a ||| b) < 2 ^ 8 := fun a b ha hb =>
    Nat.or_lt_two_pow ha hb
  change _ < 2 ^ 8
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.reduceToNat, Nat.reduceMod,
    Nat.shiftLeft_eq]
  apply hle
  · apply hle
    · apply hle
      · apply hle <;>
          rw [Nat.mod_eq_of_lt
              (by
                simp only [Nat.reducePow]
                omega)] <;>
          omega
      · rw [Nat.mod_eq_of_lt
            (by
              simp only [Nat.reducePow]
              omega)]
        omega
    · rw [Nat.mod_eq_of_lt
          (by
            simp only [Nat.reducePow]
            omega)]
      omega
  · apply hle
    · apply hle
      · apply hle <;>
          rw [Nat.mod_eq_of_lt
              (by
                simp only [Nat.reducePow]
                omega)] <;>
          omega
      · rw [Nat.mod_eq_of_lt
            (by
              simp only [Nat.reducePow]
              omega)]
        omega
    · exact Nat.lt_trans h7 (by decide)

theorem unpack_bits_bool (c0 c1 c2 c3 c4 c5 c6 c7 : Bool) :
    (((((if c0 then (1 : UInt64) else 0) <<< 7 ||| (if c1 then (1 : UInt64) else 0) <<< 6) |||
              (if c2 then (1 : UInt64) else 0) <<< 5) |||
            (if c3 then (1 : UInt64) else 0) <<< 4) |||
          (((if c4 then (1 : UInt64) else 0) <<< 3 ||| (if c5 then (1 : UInt64) else 0) <<< 2) |||
            (if c6 then (1 : UInt64) else 0) <<< 1 |||
            (if c7 then (1 : UInt64) else 0))).toUInt8 =
      bits8ToByte ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;> cases c6 <;>
    cases c7 <;>
    rfl

theorem unpack_eq_bits8ToByte (s : Bits8 UInt64) (j : Nat) (hj : j < 64) :
    (((((s.b0 >>> UInt64.ofNat j &&& 1) <<< 7 ||| (s.b1 >>> UInt64.ofNat j &&& 1) <<< 6) |||
              (s.b2 >>> UInt64.ofNat j &&& 1) <<< 5) |||
            (s.b3 >>> UInt64.ofNat j &&& 1) <<< 4) |||
          (((s.b4 >>> UInt64.ofNat j &&& 1) <<< 3 ||| (s.b5 >>> UInt64.ofNat j &&& 1) <<< 2) |||
            (s.b6 >>> UInt64.ofNat j &&& 1) <<< 1 |||
            (s.b7 >>> UInt64.ofNat j &&& 1))).toUInt8 =
      bits8ToByte (s.map (bitAt j)) := by
  have hjn : (UInt64.ofNat j).toNat % 64 = j := by
    simp only [UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt hj]
  have hbit :
    ∀ (w : UInt64), (w >>> UInt64.ofNat j &&& 1) = if bitAt j w then (1 : UInt64) else 0 := fun w =>
    by
    apply UInt64.toNat_inj.mp
    simp only [bitAt, UInt64.toNat_and, UInt64.toNat_shiftRight, hjn, UInt64.reduceToNat,
      Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
    cases h : (w.toNat / 2 ^ j) % 2 == 1 <;> simp_all
  rw [hbit s.b0, hbit s.b1, hbit s.b2, hbit s.b3, hbit s.b4, hbit s.b5, hbit s.b6, hbit s.b7]
  exact
    unpack_bits_bool (bitAt j s.b0) (bitAt j s.b1) (bitAt j s.b2) (bitAt j s.b3) (bitAt j s.b4)
      (bitAt j s.b5) (bitAt j s.b6) (bitAt j s.b7)

set_option mp.autoProve false in
-- Boyar-Peralta stage 1 on 64-bit planes.
mp def bpTop (x : &Labeled ℓ (Bits8 UInt64)) (y : &mut Labeled ℓ (BpY UInt64)) ensures
  y' = bpTopFn (· ^^^ ·) x : Unit := do
  let y14 := x.b3 ^^^ x.b5
  let y13 := x.b0 ^^^ x.b6
  let y9 := x.b0 ^^^ x.b3
  let y8 := x.b0 ^^^ x.b5
  let t0 := x.b1 ^^^ x.b2
  let y1 := t0 ^^^ x.b7
  let y4 := y1 ^^^ x.b3
  let y12 := y13 ^^^ y14
  let y2 := y1 ^^^ x.b0
  let y5 := y1 ^^^ x.b6
  let y3 := y5 ^^^ y8
  let t1 := x.b4 ^^^ y12
  let y15 := t1 ^^^ x.b5
  let y20 := t1 ^^^ x.b1
  let y6 := y15 ^^^ x.b7
  let y10 := y15 ^^^ t0
  let y11 := y20 ^^^ y9
  let y7 := x.b7 ^^^ y11
  let y17 := y10 ^^^ y11
  let y19 := y10 ^^^ y8
  let y16 := t0 ^^^ y11
  let y21 := y13 ^^^ y16
  let y18 := x.b0 ^^^ y16
  y :=
    ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21,
      x.b7⟩

mp prove bpTop by
  mp_vcgen
  mp_case post => simp only [bpTop.Post, bpTopFn]

set_option mp.autoProve false in
-- Boyar-Peralta stage 2 on 64-bit planes.
mp def bpShare (y : &Labeled ℓ (BpY UInt64)) (q : &mut Labeled ℓ (BpQ UInt64)) ensures
  q' = bpShareFn (· ^^^ ·) (· &&& ·) y : Unit := do
  let t2 := y.y12 &&& y.y15
  let t3 := y.y3 &&& y.y6
  let t4 := t3 ^^^ t2
  let t5 := y.y4 &&& y.x7
  let t6 := t5 ^^^ t2
  let t7 := y.y13 &&& y.y16
  let t8 := y.y5 &&& y.y1
  let t9 := t8 ^^^ t7
  let t10 := y.y2 &&& y.y7
  let t11 := t10 ^^^ t7
  let t12 := y.y9 &&& y.y11
  let t13 := y.y14 &&& y.y17
  let t14 := t13 ^^^ t12
  let t15 := y.y8 &&& y.y10
  let t16 := t15 ^^^ t12
  let t17 := t4 ^^^ t14
  let t18 := t6 ^^^ t16
  let t19 := t9 ^^^ t14
  let t20 := t11 ^^^ t16
  let t21 := t17 ^^^ y.y20
  let t22 := t18 ^^^ y.y19
  let t23 := t19 ^^^ y.y21
  let t24 := t20 ^^^ y.y18
  q := ⟨t21, t22, t23, t24⟩

mp prove bpShare by
  mp_vcgen
  mp_case post => simp only [bpShare.Post, bpShareFn]

set_option mp.autoProve false in
-- Boyar-Peralta stage 3 on 64-bit planes.
mp def bpInv (q : &Labeled ℓ (BpQ UInt64)) (k : &mut Labeled ℓ (BpK UInt64)) ensures
  k' = bpInvFn (· ^^^ ·) (· &&& ·) q : Unit := do
  let t25 := q.t21 ^^^ q.t22
  let t26 := q.t21 &&& q.t23
  let t27 := q.t24 ^^^ t26
  let t28 := t25 &&& t27
  let t29 := t28 ^^^ q.t22
  let t30 := q.t23 ^^^ q.t24
  let t31 := q.t22 ^^^ t26
  let t32 := t31 &&& t30
  let t33 := t32 ^^^ q.t24
  let t34 := q.t23 ^^^ t33
  let t35 := t27 ^^^ t33
  let t36 := q.t24 &&& t35
  let t37 := t36 ^^^ t34
  let t38 := t27 ^^^ t36
  let t39 := t29 &&& t38
  let t40 := t25 ^^^ t39
  let t41 := t40 ^^^ t37
  let t42 := t29 ^^^ t33
  let t43 := t29 ^^^ t40
  let t44 := t33 ^^^ t37
  let t45 := t42 ^^^ t41
  k := ⟨t29, t33, t37, t40, t41, t42, t43, t44, t45⟩

mp prove bpInv by
  mp_vcgen
  mp_case post => simp only [bpInv.Post, bpInvFn]

set_option mp.autoProve false in
-- Boyar-Peralta stage 4 on 64-bit planes.
mp def bpMul (y : &Labeled ℓ (BpY UInt64)) (k : &Labeled ℓ (BpK UInt64))
  (z : &mut Labeled ℓ (BpZ UInt64)) ensures z' = bpMulFn (· &&& ·) y k : Unit := do
  z :=
    ⟨k.t44 &&& y.y15, k.t37 &&& y.y6, k.t33 &&& y.x7, k.t43 &&& y.y16, k.t40 &&& y.y1,
      k.t29 &&& y.y7, k.t42 &&& y.y11, k.t45 &&& y.y17, k.t41 &&& y.y10, k.t44 &&& y.y12,
      k.t37 &&& y.y3, k.t33 &&& y.y4, k.t43 &&& y.y13, k.t40 &&& y.y5, k.t29 &&& y.y2,
      k.t42 &&& y.y9, k.t45 &&& y.y14, k.t41 &&& y.y8⟩

mp prove bpMul by
  mp_vcgen
  mp_case post => simp only [bpMul.Post, bpMulFn]

set_option mp.autoProve false in
-- Boyar-Peralta stage 5 on 64-bit planes.
mp def bpBot (z : &Labeled ℓ (BpZ UInt64)) (s : &mut Labeled ℓ (Bits8 UInt64)) ensures
  s' = bpBotFn (· ^^^ ·) (~~~·) z : Unit := do
  let t46 := z.z15 ^^^ z.z16
  let t47 := z.z10 ^^^ z.z11
  let t48 := z.z5 ^^^ z.z13
  let t49 := z.z9 ^^^ z.z10
  let t50 := z.z2 ^^^ z.z12
  let t51 := z.z2 ^^^ z.z5
  let t52 := z.z7 ^^^ z.z8
  let t53 := z.z0 ^^^ z.z3
  let t54 := z.z6 ^^^ z.z7
  let t55 := z.z16 ^^^ z.z17
  let t56 := z.z12 ^^^ t48
  let t57 := t50 ^^^ t53
  let t58 := z.z4 ^^^ t46
  let t59 := z.z3 ^^^ t54
  let t60 := t46 ^^^ t57
  let t61 := z.z14 ^^^ t57
  let t62 := t52 ^^^ t58
  let t63 := t49 ^^^ t58
  let t64 := z.z4 ^^^ t59
  let t65 := t61 ^^^ t62
  let t66 := z.z1 ^^^ t63
  let s0 := t59 ^^^ t63
  let s6 := ~~~(t56 ^^^ t62)
  let s7 := ~~~(t48 ^^^ t60)
  let t67 := t64 ^^^ t65
  let s3 := t53 ^^^ t66
  let s4 := t51 ^^^ t66
  let s5 := t47 ^^^ t65
  let s1 := ~~~(t64 ^^^ s3)
  let s2 := ~~~(t55 ^^^ t67)
  s := ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩

mp prove bpBot by
  mp_vcgen
  mp_case post => simp only [bpBot.Post, bpBotFn]

set_option mp.autoProve false in
-- Full Boyar-Peralta bitsliced S-box on 8 64-bit planes (up to 64 bytes in parallel).
mp def bpSboxPlanes (x : &Labeled ℓ (Bits8 UInt64)) (s : &mut Labeled ℓ (Bits8 UInt64)) ensures
  s' = bpSboxFn (· ^^^ ·) (· &&& ·) (~~~·) x : Unit := do
  let mut wy : Labeled ℓ (BpY UInt64) :=
    ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  let mut wq : Labeled ℓ (BpQ UInt64) := ⟨0, 0, 0, 0⟩
  let mut wk : Labeled ℓ (BpK UInt64) := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  let mut wz : Labeled ℓ (BpZ UInt64) := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  bpTop (&x) (&mut wy)
  bpShare (&wy) (&mut wq)
  bpInv (&wq) (&mut wk)
  bpMul (&wy) (&wk) (&mut wz)
  bpBot (&wz) (&mut s)

mp prove bpSboxPlanes by
  mp_vcgen
  all_goals try simp only [bpTop.Pre, bpShare.Pre, bpInv.Pre, bpMul.Pre, bpBot.Pre]
  mp_case
    post =>
    simp only [bpSboxPlanes.Post, bpTop.Post, bpShare.Post, bpInv.Post, bpMul.Post, bpBot.Post] at *
    subst_vars
    rfl

theorem testBit_u8_toUInt64 (b : UInt8) (s : Nat) :
    b.toUInt64.toNat.testBit s = b.toNat.testBit s := by simp [UInt8.toNat_toUInt64]

set_option mp.autoProve false in
-- Pack up to 64 bytes from `buf` into 8 64-bit bit-planes `x`.
mp def packPlanes (buf : &[Labeled ℓ UInt8]) (x : &mut Labeled ℓ (Bits8 UInt64)) requires
  buf.len ≤ 64 ensures ∀ j, j < buf.len → x'.map (bitAt j) = byteToBits8 (buf.toList.getD j 0) :
  Unit := do
  x := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  for j in 0...<min buf.len 64
      invariant pref _ =>
      ∀ k,
        k < 64 →
          x'.map (bitAt k) =
            if k < min pref.length buf.len then byteToBits8 (buf.toList.getD k 0)
            else ⟨false, false, false, false, false, false, false, false⟩ do
    let b := buf[j].toUInt64
    let sh := j.toUInt64
    let x0 := x.b0 ||| (((b >>> 7) &&& 1) <<< sh)
    let x1 := x.b1 ||| (((b >>> 6) &&& 1) <<< sh)
    let x2 := x.b2 ||| (((b >>> 5) &&& 1) <<< sh)
    let x3 := x.b3 ||| (((b >>> 4) &&& 1) <<< sh)
    let x4 := x.b4 ||| (((b >>> 3) &&& 1) <<< sh)
    let x5 := x.b5 ||| (((b >>> 2) &&& 1) <<< sh)
    let x6 := x.b6 ||| (((b >>> 1) &&& 1) <<< sh)
    let x7 := x.b7 ||| (((b >>> 0) &&& 1) <<< sh)
    x := ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩

/-- Pack one byte `b` into bit position `j` of all eight 64-bit planes `x`. -/
private def packPlaneByte (x : Bits8 UInt64) (b : UInt64) (j : Nat) : Bits8 UInt64 :=
  let sh := UInt64.ofNat j
  ⟨x.b0 ||| (((b >>> 7) &&& 1) <<< sh), x.b1 ||| (((b >>> 6) &&& 1) <<< sh),
    x.b2 ||| (((b >>> 5) &&& 1) <<< sh), x.b3 ||| (((b >>> 4) &&& 1) <<< sh),
    x.b4 ||| (((b >>> 3) &&& 1) <<< sh), x.b5 ||| (((b >>> 2) &&& 1) <<< sh),
    x.b6 ||| (((b >>> 1) &&& 1) <<< sh), x.b7 ||| (((b >>> 0) &&& 1) <<< sh)⟩

/-- Packing byte `j` of `buf` into all 8 64-bit planes advances `packPlanes`'s bit-plane
invariant from `j` to `j + 1`. -/
private theorem packPlanes_step {buf : Slice UInt8} {x : Bits8 UInt64} {j k : Nat} (hj64 : j < 64)
    (hlt : j < buf.toList.length)
    (hprev :
      x.map (bitAt k) =
        if k < j then byteToBits8 (buf.toList.getD k 0)
        else ⟨false, false, false, false, false, false, false, false⟩) :
    (packPlaneByte x (buf.toVector[j]'(by simpa [Slice.len] using hlt)).toUInt64 j).map (bitAt k) =
      if k < j + 1 then byteToBits8 (buf.toList.getD k 0)
      else ⟨false, false, false, false, false, false, false, false⟩ := by
  have hupd :
    (packPlaneByte x (buf.toVector[j]'(by simpa [Slice.len] using hlt)).toUInt64 j).map (bitAt k) =
      Bits8.mk (bitAt k x.b0 || (decide (k = j) && (buf[j]'hlt).toNat.testBit 7))
        (bitAt k x.b1 || (decide (k = j) && (buf[j]'hlt).toNat.testBit 6))
        (bitAt k x.b2 || (decide (k = j) && (buf[j]'hlt).toNat.testBit 5))
        (bitAt k x.b3 || (decide (k = j) && (buf[j]'hlt).toNat.testBit 4))
        (bitAt k x.b4 || (decide (k = j) && (buf[j]'hlt).toNat.testBit 3))
        (bitAt k x.b5 || (decide (k = j) && (buf[j]'hlt).toNat.testBit 2))
        (bitAt k x.b6 || (decide (k = j) && (buf[j]'hlt).toNat.testBit 1))
        (bitAt k x.b7 || (decide (k = j) && (buf[j]'hlt).toNat.testBit 0)) := by
    simp only [packPlaneByte, Bits8.map]
    rw [bitAt_or_pack (s := 7) hj64 (by decide), bitAt_or_pack (s := 6) hj64 (by decide),
      bitAt_or_pack (s := 5) hj64 (by decide), bitAt_or_pack (s := 4) hj64 (by decide),
      bitAt_or_pack (s := 3) hj64 (by decide), bitAt_or_pack (s := 2) hj64 (by decide),
      bitAt_or_pack (s := 1) hj64 (by decide), bitAt_or_pack (s := 0) hj64 (by decide)]
    simp only [testBit_u8_toUInt64, UInt64.reduceToNat]
    rfl
  rw [hupd]
  by_cases hkj : k = j
  · subst hkj
    simp only [Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self, decide_true, Bool.true_and] at hprev ⊢
    simp only [Bits8.map] at hprev
    have hb : buf.toList.getD k 0 = buf[k]'hlt := by
      simp [Slice.getElem_eq, List.getD_eq_getElem?_getD, hlt]
    rw [hb, show bitAt k x.b0 = false by simpa using congrArg Bits8.b0 hprev,
      show bitAt k x.b1 = false by simpa using congrArg Bits8.b1 hprev,
      show bitAt k x.b2 = false by simpa using congrArg Bits8.b2 hprev,
      show bitAt k x.b3 = false by simpa using congrArg Bits8.b3 hprev,
      show bitAt k x.b4 = false by simpa using congrArg Bits8.b4 hprev,
      show bitAt k x.b5 = false by simpa using congrArg Bits8.b5 hprev,
      show bitAt k x.b6 = false by simpa using congrArg Bits8.b6 hprev,
      show bitAt k x.b7 = false by simpa using congrArg Bits8.b7 hprev]
    rfl
  · simp only [decide_eq_false hkj, Bool.false_and, Bool.or_false, show k < j + 1 ↔ k < j by omega]
    simpa [Bits8.map] using hprev

mp prove packPlanes by
  mp_vcgen
  mp_case obligation =>
    have := Slice.bounded buf
    try have := Range.split_usize ‹_ = pref ++ _ :: suff›
    try
      simp only [packPlanes.Pre, Slice.len, Scalar.toNat_u64, UInt64.toNat_ofNat',
        UInt64.reduceToNat, Nat.reducePow, decide_eq_true_eq, sizeMax] at *
    try
      exfalso
      omega
  mp_case loop_entry.j => simp [Bits8.map, bitAt]
  mp_case loop_step.j.then =>
    have hlen := congrArg List.length hsplit
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_cons] at hlen
    try simp only [decide_eq_true_eq] at h_then
    intro k hk
    rw [show min _ buf.len = min pref.length buf.len
        by
        try simp only [Slice.len]
        try rw [hlen]
        omega]
    exact hinv k hk
  mp_case loop_step.j.else =>
    have hpre := ‹packPlanes.Pre buf x›
    simp only [packPlanes.Pre, Slice.len] at hpre
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    try simp only [decide_eq_true_eq] at h_else
    have hlt : pref.length < buf.toList.length := by
      try simp only [Slice.len] at h_else
      omega
    intro k hk
    simp only [List.length_append, List.length_singleton, Nat.zero_add, Slice.len] at *
    rw [show min (pref.length + 1) buf.toList.length = pref.length + 1 by omega]
    have hprev := hinv k hk
    rw [show min pref.length buf.toList.length = pref.length by omega] at hprev
    exact packPlanes_step (by omega) hlt hprev
  mp_case
    loop_exit.j =>
    try simp only [packPlanes.Post, packPlanes.Pre, length_range_usize, Slice.len] at *
    intro j hj
    have h := hinv j (by omega)
    try rw [Nat.min_eq_right h_pre, ite_eq_left hj] at h
    exact h

theorem set_written_drop {α : Type} (written orig : List α) (b : α)
    (h : written.length < orig.length) :
    (written ++ orig.drop written.length).set written.length b =
      (written ++ [b]) ++ orig.drop (written.length + 1) := by
  rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.drop_eq_getElem_cons h,
    List.set_cons_zero, List.append_assoc, List.cons_append, List.nil_append]

/-- Unpack bit position `j` across all eight 64-bit planes `s` into one `UInt64` byte value. -/
private def unpackPlaneWord (s : Bits8 UInt64) (j : Nat) : UInt64 :=
  let sh := UInt64.ofNat j
  (((((s.b0 >>> sh) &&& 1) <<< 7 ||| ((s.b1 >>> sh) &&& 1) <<< 6) |||
        ((s.b2 >>> sh) &&& 1) <<< 5) |||
      ((s.b3 >>> sh) &&& 1) <<< 4) |||
    ((((s.b4 >>> sh) &&& 1) <<< 3 ||| ((s.b5 >>> sh) &&& 1) <<< 2) |||
      ((s.b6 >>> sh) &&& 1) <<< 1 |||
      ((s.b7 >>> sh) &&& 1))

/-- Unpacking one bit-plane slice `j` into `buf'` advances `unpackPlanes`'s prefix invariant. -/
private theorem unpackPlanes_step {s : Bits8 UInt64} {buf : Slice UInt8}
    {buf' : Vector UInt8 buf.len} (j : Fin 64) (hlt : j.1 < buf.toList.length)
    (hinv :
      buf'.toList =
        (List.range j.1).map (fun k => bits8ToByte (s.map (bitAt k))) ++ buf.toList.drop j.1) :
    (buf'.set j.1 (unpackPlaneWord s j.1).toUInt8 (by simpa [Slice.len] using hlt)).toList =
      (List.range (j.1 + 1)).map (fun k => bits8ToByte (s.map (bitAt k))) ++
        buf.toList.drop (j.1 + 1) := by
  rw [Vector.toList_set, hinv, unpackPlaneWord, unpack_eq_bits8ToByte s j.1 j.2, List.range_succ,
    List.map_append, List.map_singleton]
  have hwlen : ((List.range j.1).map fun k => bits8ToByte (s.map (bitAt k))).length = j.1 := by
    simp only [List.length_map, List.length_range]
  have hwlt :
    ((List.range j.1).map fun k => bits8ToByte (s.map (bitAt k))).length < buf.toList.length := by
    rw [hwlen]
    exact hlt
  have hset :=
    set_written_drop ((List.range j.1).map fun k => bits8ToByte (s.map (bitAt k))) buf.toList
      (bits8ToByte (s.map (bitAt j.1))) hwlt
  rw [hwlen] at hset
  exact hset

set_option mp.autoProve false in
-- Unpack up to 64 S-box output bytes from 8 64-bit planes `s` into `buf`.
mp def unpackPlanes (s : &Labeled ℓ (Bits8 UInt64)) (buf : &mut [Labeled ℓ UInt8]) requires
  buf.len ≤ 64 ensures
  buf'.toList = (List.range buf.len).map fun j => bits8ToByte (s.map (bitAt j)) : Unit := do
  for j in 0...<min buf.len 64
      invariant pref _ =>
      buf'.toList =
        (List.range (min pref.length buf.len)).map (fun k => bits8ToByte (s.map (bitAt k))) ++
          buf.toList.drop (min pref.length buf.len) do
    let sh := j.toUInt64
    let v :=
      (((((s.b0 >>> sh) &&& 1) <<< 7 ||| ((s.b1 >>> sh) &&& 1) <<< 6) |||
            ((s.b2 >>> sh) &&& 1) <<< 5) |||
          ((s.b3 >>> sh) &&& 1) <<< 4) |||
        ((((s.b4 >>> sh) &&& 1) <<< 3 ||| ((s.b5 >>> sh) &&& 1) <<< 2) |||
          ((s.b6 >>> sh) &&& 1) <<< 1 |||
          ((s.b7 >>> sh) &&& 1))
    buf[j] := v.toUInt8

mp prove unpackPlanes by
  mp_vcgen
  all_goals try exact (by decide : Scalar.toNat _ < 64)
  mp_case obligation =>
    have := Slice.bounded buf
    have hpre' : unpackPlanes.Pre s buf := by assumption
    simp only [unpackPlanes.Pre, Slice.len] at hpre'
    try obtain ⟨hcur, hspl⟩ := Range.split_usize hsplit
    try subst hcur
    try simp only [decide_eq_true_eq] at h_else
    have h64 : pref.length < 64 := by omega
    have hsm : pref.length ≤ sizeMax := by
      rw [sizeMax]
      omega
    have hsh : Scalar.toNat (UInt64.ofNat pref.length) < 64 := by
      simp only [Scalar.toNat_u64, UInt64.toNat_ofNat']
      rw [Nat.mod_eq_of_lt (by omega : pref.length < 2 ^ 64)]
      exact h64
    try contradiction
    try
      exfalso
      omega
    try
      exfalso
      have hlt := unpack_val_lt s (UInt64.ofNat pref.length)
      omega
  mp_case
    loop_entry.j =>
    try
      simp only [List.length_nil, Nat.zero_min, List.range_zero, List.map_nil, List.drop_zero,
        List.nil_append]
    try rfl
  mp_case loop_step.j.then =>
    have hlen := congrArg List.length hsplit
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_cons] at hlen
    try simp only [decide_eq_true_eq] at h_then
    rw [show min _ buf.len = min pref.length buf.len
        by
        try simp only [Slice.len]
        try rw [hlen]
        omega]
    exact hinv
  mp_case loop_step.j.else =>
    obtain ⟨rfl, hspl⟩ := Range.split_usize hsplit
    try simp only [decide_eq_true_eq] at h_else
    simp only [List.length_append, List.length_singleton, Nat.zero_add] at *
    rw [show min (pref.length + 1) buf.toList.length = pref.length + 1 by omega]
    rw [show min pref.length buf.toList.length = pref.length by omega] at hinv
    exact unpackPlanes_step ⟨pref.length, by omega⟩ (by omega) hinv
  mp_case
    loop_exit.j =>
    try simp only [unpackPlanes.Post, unpackPlanes.Pre, length_range_usize, Slice.len] at *
    try rw [Nat.min_eq_right h_pre, List.drop_length, List.append_nil] at hinv
    exact hinv

set_option mp.autoProve false in
-- Apply the FIPS 197 S-box in constant time to every byte of `buf` (up to 64 bytes).
mp def sboxSlice (buf : &mut [Labeled ℓ UInt8]) requires buf.len ≤ 64 ensures
  buf'.toList = buf.toList.map sboxSpec : Unit := do
  let mut x : Labeled ℓ (Bits8 UInt64) := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  let mut s : Labeled ℓ (Bits8 UInt64) := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  packPlanes (&buf[0...<buf.len]) (&mut x)
  bpSboxPlanes (&x) (&mut s)
  unpackPlanes (&s) buf

mp prove sboxSlice by
  mp_vcgen
  all_goals
    try
      have := Slice.bounded buf
      simp_all [sboxSlice.Pre, packPlanes.Pre, bpSboxPlanes.Pre, unpackPlanes.Pre, Slice.len,
        sizeMax]
      try omega
  mp_case
    post =>
    simp only [sboxSlice.Post, packPlanes.Post, bpSboxPlanes.Post, unpackPlanes.Post,
      Slice.len] at *
    simp_all only []
    apply List.ext_getElem (by simp only [List.length_map, List.length_range])
    intro j hj _
    simp only [List.length_map, List.length_range] at hj
    simp only [List.getElem_map, List.getElem_range]
    rw [bpSboxFn_bit j (by omega), h_packPlanes j hj]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact bpSboxByte_eq_sboxSpec (buf.toList[j]'hj)

/-! ## Constant-time AES-256 key expansion -/

theorem rconList_shift (r : Nat) (hr : r < 7) :
    ((1 : UInt64) <<< UInt64.ofNat r).toUInt8 = rconList.getD r 0 := by
  have h :
    (List.range 7).all (fun k => ((1 : UInt64) <<< UInt64.ofNat k).toUInt8 == rconList.getD k 0) =
      true := by
    decide
  simpa using List.all_eq_true.mp h r (by simp [hr])

theorem shift_one_lt_256 (r : Nat) (hr : r < 7) :
    ((1 : UInt64) <<< UInt64.ofNat r).toNat < 256 := by
  have h :
    (List.range 7).all (fun k => decide (((1 : UInt64) <<< UInt64.ofNat k).toNat < 256)) =
      true := by
    decide
  simpa using List.all_eq_true.mp h r (by simp [hr])

theorem byteAt_take (bs : List UInt8) (n i : Nat) (hi : i < n) (hn : n ≤ bs.length) :
    byteAt (bs.take n) i = bs[i]'(by omega) := by
  simp [byteAt, List.getD_eq_getElem?_getD, hi, show i < bs.length by omega]

theorem byteAt_vec_take {n : Nat} (v : Vector UInt8 n) (m i : Nat) {hi : i < m} {hm : m ≤ n} :
    byteAt (v.toList.take m) i =
      v.toList[i]'(by
          simp only [Vector.length_toList]
          omega) :=
  byteAt_take v.toList m i hi (by simpa using hm)

theorem vec_getElem {α : Type} {n : Nat} (v : Vector α n) (i : Nat) (h : i < n) :
    v[i]'h = v.toList[i]'(by simp [h]) :=
  (Vector.getElem_toList (by simp [h])).symm

theorem list_vec4_zero (h : ({ toList := [(0 : UInt8), 0, 0, 0] } : Array UInt8).size = 4) :
    (Vector.mk { toList := [(0 : UInt8), 0, 0, 0] } h).toList = [0, 0, 0, 0] :=
  rfl

theorem vector_take_set_succ {α : Type} {n : Nat} (v : Vector α n) (p : Nat) (x : α) (hp : p < n) :
    (v.set p x).toList.take (p + 1) = v.toList.take p ++ [x] := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left (by omega : p + 1 ≤ n), Nat.min_eq_left (by omega : p ≤ n)]
  · intro k hk _
    simp only [List.length_take, Vector.length_toList, Nat.min_eq_left (by omega : p + 1 ≤ n)] at hk
    simp only [List.getElem_take, Vector.getElem_toList, Vector.getElem_set]
    by_cases hkp : k = p
    · subst hkp
      simp [List.getElem_append_right, List.length_take, Nat.min_eq_left (by omega : k ≤ n)]
    · have hlt : k < p := by omega
      simp [List.getElem_append_left, List.length_take, Nat.min_eq_left (by omega : p ≤ n), hlt,
        show ¬(p = k) by omega]

theorem vector_set4_take {α : Type} {n : Nat} (v : Vector α n) (p : Nat) {b0 b1 b2 b3 : α}
    (hp : p + 4 ≤ n) :
    ((((v.set p b0).set (p + 1) b1).set (p + 2) b2).set (p + 3) b3).toList.take (p + 4) =
      v.toList.take p ++ [b0, b1, b2, b3] := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hp, Nat.min_eq_left (by omega : p ≤ n)]
  · intro k hk _
    simp only [List.length_take, Vector.length_toList, Nat.min_eq_left hp] at hk
    simp only [List.getElem_take, Vector.getElem_toList, Vector.getElem_set]
    by_cases h0 : k = p
    · subst h0
      simp [List.getElem_append_right, List.length_take, Nat.min_eq_left (by omega : k ≤ n)]
    · by_cases h1 : k = p + 1
      · subst h1
        simp [List.getElem_append_right, List.length_take, Nat.min_eq_left (by omega : p ≤ n)]
      · by_cases h2 : k = p + 2
        · subst h2
          simp [List.getElem_append_right, List.length_take, Nat.min_eq_left (by omega : p ≤ n)]
        · by_cases h3 : k = p + 3
          · subst h3
            simp [List.getElem_append_right, List.length_take, Nat.min_eq_left (by omega : p ≤ n)]
          · have hlt : k < p := by omega
            simp [List.getElem_append_left, List.length_take, Nat.min_eq_left (by omega : p ≤ n),
              hlt, show ¬(p + 3 = k) by omega, show ¬(p + 2 = k) by omega,
              show ¬(p + 1 = k) by omega, show ¬(p = k) by omega]

set_option mp.autoProve false in
-- Apply the FIPS 197 S-box in constant time to a 4-byte word.
mp def subWord (w : &mut Arr (Labeled ℓ UInt8) 4) ensures w'.toList = w.toList.map sboxSpec :
  Unit := do
  sboxSlice (&mut w[0...<4])

mp prove subWord by
  mp_vcgen
  all_goals try simp_all [subWord.Pre, sboxSlice.Pre, Slice.len, sizeMax]
  all_goals try omega
  mp_case post =>
    simp only [subWord.Post, sboxSlice.Post] at *
    simp_all only []

set_option mp.autoProve false in
-- Compute expanded key word `i` (`8 ≤ i < 60`) in `rk` at byte offset `4 * i`.
mp def expandWord (rk : &mut Arr (Labeled ℓ UInt8) expandedKeyLen) (i : usize) requires
  keyWords ≤ i ∧ i < expandedWords ensures
  rk'.toList.take (4 * (i + 1)) = expandWordSpec (rk.toList.take (4 * i)) i : Unit := do
  let prev := 4 * (i - 1)
  let back := 4 * (i - 8)
  let mut w : Arr (Labeled ℓ UInt8) 4 := .replicate _ 0
  if i % 8 == 0 then
    w[0] := rk[prev + 1]
    w[1] := rk[prev + 2]
    w[2] := rk[prev + 3]
    w[3] := rk[prev]
    subWord (&mut w)
    let rcon := ((1 : UInt64) <<< (i / 8 - 1).toUInt64).toUInt8
    w[0] := w[0] ^^^ rcon
  else
    w[0] := rk[prev]
    w[1] := rk[prev + 1]
    w[2] := rk[prev + 2]
    w[3] := rk[prev + 3]
    if i % 8 == 4 then
      subWord (&mut w)
  let b0 := rk[back] ^^^ w[0]
  let b1 := rk[back + 1] ^^^ w[1]
  let b2 := rk[back + 2] ^^^ w[2]
  let b3 := rk[back + 3] ^^^ w[3]
  let dst := 4 * i
  rk[dst] := b0
  rk[dst + 1] := b1
  rk[dst + 2] := b2
  rk[dst + 3] := b3

mp prove expandWord by
  mp_vcgen
  mp_case
    obligation =>
    try
      simp only [expandWord.Pre, Scalar.toNat_usize, Scalar.toNat_u64, UInt64.toNat_ofNat',
        Nat.reducePow, Scalar.bound_usize, sizeMax] at *
    exfalso
    try have := shift_one_lt_256 (i / 8 - 1) (by omega)
    omega
  mp_case pre => simp [subWord.Pre]
  mp_case
    post.then =>
    simp only [expandWord.Post, expandWord.Pre, expandWordSpec, subWord.Post] at *
    have hmod : (i % 8 == 0) = true := by simp_all
    simp only [hmod, ↓reduceIte]
    have hrc := rconList_shift (i / 8 - 1) (by omega)
    rw [show 4 * (i + 1) = 4 * i + 4 by omega, vector_set4_take _ (4 * i) (by omega)]
    simp only [Vector.getElem_set, show ¬(0 = 3) by omega, show ¬(0 = 2) by omega,
      show ¬(0 = 1) by omega, ↓reduceIte]
    simp only [vec_getElem]
    simp only [h_subWord, hrc, Vector.toList_set, list_vec4_zero, List.set_cons_zero,
      List.set_cons_succ, List.map_cons, List.map_nil, List.getElem_cons_zero,
      List.getElem_cons_succ]
    simp (disch := omega) only [vec_getElem, byteAt_vec_take]
  mp_case
    post.else.then =>
    simp only [expandWord.Post, expandWord.Pre, expandWordSpec, subWord.Post] at *
    have hmod0 : (i % 8 == 0) = false := by simp_all
    have hmod4 : (i % 8 == 4) = true := by simp_all
    simp only [hmod0, Bool.false_eq_true, ↓reduceIte, hmod4]
    rw [show 4 * (i + 1) = 4 * i + 4 by omega, vector_set4_take _ (4 * i) (by omega)]
    simp only [vec_getElem]
    simp only [h_subWord, Vector.toList_set, list_vec4_zero, List.set_cons_zero, List.set_cons_succ,
      List.map_cons, List.map_nil, List.getElem_cons_zero, List.getElem_cons_succ]
    simp (disch := omega) only [vec_getElem, byteAt_vec_take]
  mp_case post.else.else =>
    simp only [expandWord.Post, expandWord.Pre, expandWordSpec] at *
    have hmod0 : (i % 8 == 0) = false := by simp_all
    have hmod4 : (i % 8 == 4) = false := by simp_all
    simp only [hmod0, Bool.false_eq_true, ↓reduceIte, hmod4]
    rw [show 4 * (i + 1) = 4 * i + 4 by omega, vector_set4_take _ (4 * i) (by omega)]
    simp only [Vector.getElem_set, show ¬(3 = 0) by omega, show ¬(2 = 0) by omega,
      show ¬(1 = 0) by omega, show ¬(3 = 1) by omega, show ¬(2 = 1) by omega,
      show ¬(3 = 2) by omega, ↓reduceIte]
    simp (disch := omega) only [vec_getElem, byteAt_vec_take]

set_option mp.autoProve false in
-- FIPS 197 AES-256 key expansion in constant time.
public mp def aes256Expand (key : &Arr (Labeled ℓ UInt8) keyLen)
  (rk : &mut Arr (Labeled ℓ UInt8) expandedKeyLen) ensures
  rk'.toList = aes256ExpandSpec key.toList : Unit := do
  for j in 0...<keyLen
      invariant pref _ =>
      rk'.toList.take (min pref.length keyLen) =
        (List.range (min pref.length keyLen)).map (byteAt key.toList) do
    rk[j] := key[j]
  for step in 0...<(expandedWords - keyWords)
      invariant pref _ =>
      rk'.toList.take (4 * (keyWords + min pref.length (expandedWords - keyWords))) =
        aes256ExpandWordsSpec key.toList (min pref.length (expandedWords - keyWords)) do
    expandWord (&mut rk) (keyWords + step)

mp prove aes256Expand by
  mp_vcgen
  mp_case obligation =>
    all_goals
      have := Scalar.bound_usize
      have hsm : sizeMax = 2 ^ 32 - 1 := rfl
      try obtain ⟨rfl, hspl⟩ := Range.split_usize hsplit
      try simp_all [aes256Expand.Pre, Scalar.toNat_usize]
      exfalso
      omega
  mp_case pre =>
    obtain ⟨rfl, hspl⟩ := Range.split_usize hsplit
    simp only [aes256Expand.Pre, expandWord.Pre] at *
    omega
  mp_case loop_entry.j => simp
  mp_case loop_step.j =>
    obtain ⟨rfl, hspl⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton] at *
    rw [show min (pref.length + 1) 32 = pref.length + 1 by omega,
      show min pref.length 32 = pref.length by omega] at *
    rw [vector_take_set_succ _ pref.length _ (by omega), hinv, List.range_succ, List.map_append,
      List.map_singleton]
    simp [byteAt, List.getD_eq_getElem?_getD, show pref.length < 32 by omega]
  mp_case
    loop_entry.step =>
    simp only [aes256ExpandWordsSpec, List.length_nil, Nat.zero_min, Nat.add_zero,
      length_range_usize, Nat.min_self] at *
    exact hinv
  mp_case loop_step.step =>
    obtain ⟨rfl, hspl⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton] at *
    rw [show min (pref.length + 1) (60 - 8) = pref.length + 1 by omega,
      show min pref.length (60 - 8) = pref.length by omega] at *
    rw [show 8 + (pref.length + 1) = 8 + pref.length + 1 by omega, h_expandWord, hinv,
      aes256ExpandWordsSpec]
  mp_case
    loop_exit.step =>
    simp only [aes256Expand.Post, aes256ExpandSpec, length_range_usize, Nat.min_self,
      Nat.reduceSub] at *
    rw [List.take_of_length_le (by simp : (rk'.toList).length ≤ 240)] at hinv
    exact hinv

/-! ## Constant-time AES-256 block encryption -/

theorem byteAt_vec {n : Nat} (v : Vector UInt8 n) (j : Nat) {hj : j < n} :
    byteAt v.toList j = v[j]'hj := by
  rw [byteAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj]), Option.getD_some,
    Vector.getElem_toList]

theorem byteAt_vec_set {n i j : Nat} (v : Vector UInt8 n) (x : UInt8) (hi : i < n) (hj : j < n) :
    byteAt (v.set i x).toList j = if j = i then x else byteAt v.toList j := by
  rw [byteAt_vec (v.set i x) j (hj := hj), Vector.getElem_set]
  by_cases hji : j = i
  · subst hji
    simp
  · simp [hji, Ne.symm hji, byteAt_vec v j (hj := hj)]

theorem subBytesSpec_eq_map (st : List UInt8) (hst : st.length = blockLen) :
    subBytesSpec st = st.map sboxSpec := by
  apply List.ext_getElem (by simp [subBytesSpec, hst])
  intro i hi _
  simp only [subBytesSpec, List.length_map, List.length_range] at hi
  simp [subBytesSpec, byteAt, List.getD_eq_getElem?_getD, hst, hi]

theorem range_16 : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by
  decide

theorem shiftRowsSpec_vec (v : Vector UInt8 blockLen) :
    shiftRowsSpec v.toList =
      [v[0], v[5], v[10], v[15], v[4], v[9], v[14], v[3], v[8], v[13], v[2], v[7], v[12], v[1],
        v[6], v[11]] := by
  rw [shiftRowsSpec, range_16]
  simp only [List.map_cons, List.map_nil, show shiftRowsIdx 0 = 0 by decide,
    show shiftRowsIdx 1 = 5 by decide, show shiftRowsIdx 2 = 10 by decide,
    show shiftRowsIdx 3 = 15 by decide, show shiftRowsIdx 4 = 4 by decide,
    show shiftRowsIdx 5 = 9 by decide, show shiftRowsIdx 6 = 14 by decide,
    show shiftRowsIdx 7 = 3 by decide, show shiftRowsIdx 8 = 8 by decide,
    show shiftRowsIdx 9 = 13 by decide, show shiftRowsIdx 10 = 2 by decide,
    show shiftRowsIdx 11 = 7 by decide, show shiftRowsIdx 12 = 12 by decide,
    show shiftRowsIdx 13 = 1 by decide, show shiftRowsIdx 14 = 6 by decide,
    show shiftRowsIdx 15 = 11 by decide]
  simp (disch := decide) only [byteAt_vec]

theorem shiftRows_sets (v : Vector UInt8 blockLen) :
    ((((((((((((v.set 1 v[5]).set 5 v[9]).set 9 v[13]).set 13 v[1]).set 2 v[10]).set 6 v[14]).set 10
                              v[2]).set
                          14 v[6]).set
                      3 v[15]).set
                  7 v[3]).set
              11 v[7]).set
          15 v[11]).toList =
      [v[0], v[5], v[10], v[15], v[4], v[9], v[14], v[3], v[8], v[13], v[2], v[7], v[12], v[1],
        v[6], v[11]] := by
  apply List.ext_getElem (by simp)
  intro k hk _
  simp only [Vector.length_toList] at hk
  have hk16 : k < 16 := hk
  rw [Vector.getElem_toList]
  rcases
      (show
        k = 0 ∨
          k = 1 ∨
          k = 2 ∨
          k = 3 ∨
          k = 4 ∨
          k = 5 ∨
          k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15
        by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;>
    simp

theorem xtime_ct_lt (b : UInt8) :
    let w := b.toUInt64
    let hi := (w >>> 7) &&& 1
    let red := (hi <<< 4) ||| (hi <<< 3) ||| (hi <<< 1) ||| hi
    (((w <<< 1) &&& (0xff : UInt64)) ^^^ red).toNat < 256 := by
  have h :
    (List.range 256).all
        (fun k =>
          let w := (UInt8.ofNat k).toUInt64
          let hi := (w >>> 7) &&& 1
          let red := (hi <<< 4) ||| (hi <<< 3) ||| (hi <<< 1) ||| hi
          decide ((((w <<< 1) &&& (0xff : UInt64)) ^^^ red).toNat < 256)) =
      true := by
    decide +kernel
  simpa [UInt8.ofNat_toNat] using List.all_eq_true.mp h b.toNat (by simp [b.toNat_lt])

theorem xtime_ct_eq (b : UInt8) :
    let w := b.toUInt64
    let hi := (w >>> 7) &&& 1
    let red := (hi <<< 4) ||| (hi <<< 3) ||| (hi <<< 1) ||| hi
    (((w <<< 1) &&& (0xff : UInt64)) ^^^ red).toUInt8 = xtimeSpec b := by
  have h :
    (List.range 256).all
        (fun k =>
          let b' := UInt8.ofNat k
          let w := b'.toUInt64
          let hi := (w >>> 7) &&& 1
          let red := (hi <<< 4) ||| (hi <<< 3) ||| (hi <<< 1) ||| hi
          ((((w <<< 1) &&& (0xff : UInt64)) ^^^ red).toUInt8 == xtimeSpec b')) =
      true := by
    decide +kernel
  simpa [UInt8.ofNat_toNat] using List.all_eq_true.mp h b.toNat (by simp [b.toNat_lt])

theorem xtime_ct_toNat (b : UInt8) :
    let w := b.toUInt64
    let hi := (w >>> 7) &&& 1
    let red := (hi <<< 4) ||| (hi <<< 3) ||| (hi <<< 1) ||| hi
    ((((w <<< 1) &&& (0xff : UInt64)) ^^^ red).toUInt8).toNat = (xtimeSpec b).toNat :=
  congrArg UInt8.toNat (xtime_ct_eq b)

theorem gfMul2_eq (a : UInt8) : gfMulSpec 2 a = xtimeSpec a := by
  have h :
    (List.range 256).all
        (fun k =>
          let a' := UInt8.ofNat k
          (gfMulSpec 2 a' == xtimeSpec a')) =
      true := by
    decide +kernel
  simpa [UInt8.ofNat_toNat] using List.all_eq_true.mp h a.toNat (by simp [a.toNat_lt])

theorem gfMul3_eq (a : UInt8) : gfMulSpec 3 a = xtimeSpec a ^^^ a := by
  have h :
    (List.range 256).all
        (fun k =>
          let a' := UInt8.ofNat k
          (gfMulSpec 3 a' == (xtimeSpec a' ^^^ a'))) =
      true := by
    decide +kernel
  simpa [UInt8.ofNat_toNat] using List.all_eq_true.mp h a.toNat (by simp [a.toNat_lt])

theorem addRoundKeySpec_congr (st1 st2 rk : List UInt8) (round : Nat)
    (h : ∀ k < blockLen, byteAt st1 k = byteAt st2 k) :
    addRoundKeySpec st1 rk round = addRoundKeySpec st2 rk round := by
  simp only [addRoundKeySpec]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  rw [h i hi]

set_option mp.autoProve false in
-- XOR the 16-byte round key at `round` into `st`.
mp def addRoundKey (st : &mut Arr (Labeled ℓ UInt8) blockLen)
  (rk : &Arr (Labeled ℓ UInt8) expandedKeyLen) (round : usize) requires round ≤ roundCount ensures
  st'.toList = addRoundKeySpec st.toList rk.toList round : Unit := do
  let base := blockLen * round
  for i in 0...<blockLen
      invariant pref _ =>
      ∀ j < blockLen,
        byteAt st'.toList j =
          if j < min pref.length blockLen then
            byteAt st.toList j ^^^ byteAt rk.toList (blockLen * round + j)
          else byteAt st.toList j do
    st[i] := st[i] ^^^ rk[base + i]

mp prove addRoundKey by
  mp_vcgen
  mp_case obligation =>
    all_goals
      have _hsb : Scalar.bound Nat = 2 ^ 32 := by
        change Scalar.bound usize = 2 ^ 32
        rw [Scalar.bound_usize, sizeMax]
      have _hbl : blockLen = 16 := rfl
      have _hrc : roundCount = 14 := rfl
      have _hek : expandedKeyLen = 240 := rfl
      try obtain ⟨rfl, hspl⟩ := Range.split_usize hsplit
      try simp only [addRoundKey.Pre] at h_pre
      try simp only [Scalar.toNat_usize] at *
      exfalso
      omega
  mp_case loop_entry.i => simp
  mp_case loop_step.i =>
    obtain ⟨rfl, hspl⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton] at *
    have _hbl : blockLen = 16 := rfl
    rw [show min (pref.length + 1) blockLen = pref.length + 1 by omega,
      show min pref.length blockLen = pref.length by omega] at *
    intro j hj
    have hpre16 : pref.length < blockLen := by omega
    rw [byteAt_vec_set _ _ hpre16 hj]
    by_cases hjp : j = pref.length
    · subst hjp
      simp only [↓reduceIte, show pref.length < pref.length + 1 by omega]
      have hcur := hinv pref.length hj
      simp only [show ¬(pref.length < pref.length) by omega, ↓reduceIte] at hcur
      have hpre' : addRoundKey.Pre st rk round := by assumption
      simp only [addRoundKey.Pre] at hpre'
      have _hrc : roundCount = 14 := rfl
      have _hek : expandedKeyLen = 240 := rfl
      have hj_rk : 16 * round + pref.length < expandedKeyLen := by omega
      rw [byteAt_vec _ pref.length (hj := hj)] at hcur
      rw [hcur, byteAt_vec rk (16 * round + pref.length) (hj := hj_rk)]
    · simp only [hjp, ↓reduceIte, show j < pref.length + 1 ↔ j < pref.length by omega]
      exact hinv j hj
  mp_case loop_exit.i =>
    simp only [addRoundKey.Post, length_range_usize, Nat.min_self] at *
    apply List.ext_getElem (by simp [addRoundKeySpec])
    intro j hj _
    simp only [Vector.length_toList] at hj
    have h := hinv j hj
    simp only [hj, ↓reduceIte] at h
    simp only [addRoundKeySpec, List.getElem_map, List.getElem_range]
    rw [Vector.getElem_toList, ← byteAt_vec _ j (hj := hj)]
    exact h

set_option mp.autoProve false in
-- Apply the FIPS 197 S-box in constant time to the 16-byte state.
mp def subBytes (st : &mut Arr (Labeled ℓ UInt8) blockLen) ensures
  st'.toList = subBytesSpec st.toList : Unit := do
  sboxSlice (&mut st[0...<blockLen])

mp prove subBytes by
  mp_vcgen
  all_goals try have hsm : sizeMax = 2 ^ 32 - 1 := rfl
  all_goals try simp_all [subBytes.Pre, sboxSlice.Pre, Slice.len]
  all_goals try omega
  mp_case post =>
    simp only [subBytes.Post, sboxSlice.Post] at *
    rw [subBytesSpec_eq_map _ (by simp)]
    simp_all only []

set_option mp.autoProve false in
-- Apply FIPS 197 `ShiftRows` with fixed public indices.
mp def shiftRows (st : &mut Arr (Labeled ℓ UInt8) blockLen) ensures
  st'.toList = shiftRowsSpec st.toList : Unit := do
  let t1 := st[5]
  let t5 := st[9]
  let t9 := st[13]
  let t13 := st[1]
  let t2 := st[10]
  let t6 := st[14]
  let t10 := st[2]
  let t14 := st[6]
  let t3 := st[15]
  let t7 := st[3]
  let t11 := st[7]
  let t15 := st[11]
  st[1] := t1
  st[5] := t5
  st[9] := t9
  st[13] := t13
  st[2] := t2
  st[6] := t6
  st[10] := t10
  st[14] := t14
  st[3] := t3
  st[7] := t7
  st[11] := t11
  st[15] := t15

mp prove shiftRows by
  mp_vcgen
  mp_case obligation =>
    all_goals
      exfalso
      omega
  mp_case post =>
    simp only [shiftRows.Post] at *
    rw [shiftRowsSpec_vec, ← shiftRows_sets]

set_option mp.autoProve false in
-- Constant-time multiplication by `x` (`0x02`) in `GF(2^8)`.
mp def inline xtimeByte (b : Labeled ℓ UInt8) ensures result = (xtimeSpec (UInt8.ofNat b)).toNat :
  Labeled ℓ UInt8 := do
  let w := b.toUInt64
  let hi := (w >>> 7) &&& 1
  let red := (hi <<< 4) ||| (hi <<< 3) ||| (hi <<< 1) ||| hi
  (((w <<< 1) &&& (0xff : UInt64)) ^^^ red).toUInt8

mp prove xtimeByte by
  mp_vcgen
  mp_case obligation =>
    have h7 : Scalar.toNat (7 : UInt64) < 64 := by decide
    have h4 : Scalar.toNat (4 : UInt64) < 64 := by decide
    have h3 : Scalar.toNat (3 : UInt64) < 64 := by decide
    have h1 : Scalar.toNat (1 : UInt64) < 64 := by decide
    try omega
    try
      exfalso
      have := xtime_ct_lt b
      simp only [Scalar.toNat_u64] at *
      omega
  mp_case post =>
    simp only [xtimeByte.Post, UInt8.ofNat_toNat]
    exact xtime_ct_toNat b

/-- Apply one AES `MixColumns` column update at column `col` of state vector `st`. -/
private def mixColState (st : Vector UInt8 blockLen) (col : Nat) (hcol : col < 4) :
    Vector UInt8 blockLen :=
  let c := col * 4
  let s0 :=
    st[c]'(by
        simp [blockLen]; omega)
  let s1 :=
    st[c + 1]'(by
        simp [blockLen]; omega)
  let s2 :=
    st[c + 2]'(by
        simp [blockLen]; omega)
  let s3 :=
    st[c + 3]'(by
        simp [blockLen]; omega)
  let x0 := xtimeSpec s0
  let x1 := xtimeSpec s1
  let x2 := xtimeSpec s2
  let x3 := xtimeSpec s3
  (((st.set c (x0 ^^^ (x1 ^^^ s1) ^^^ s2 ^^^ s3)
                (by
                  simp [blockLen]; omega)).set
            (c + 1) (s0 ^^^ x1 ^^^ (x2 ^^^ s2) ^^^ s3)
            (by
              simp [blockLen]; omega)).set
        (c + 2) (s0 ^^^ s1 ^^^ x2 ^^^ (x3 ^^^ s3))
        (by
          simp [blockLen]; omega)).set
    (c + 3) ((x0 ^^^ s0) ^^^ s1 ^^^ s2 ^^^ x3)
    (by
      simp [blockLen]; omega)

/-- Expected byte `j` of a state vector after mixing columns `0 ..< col`. -/
private def mixColsPrefixByte (st : List UInt8) (col j : Nat) : UInt8 :=
  if j / 4 < col then
    let c := (j / 4) * 4
    mixColByte (byteAt st c) (byteAt st (c + 1)) (byteAt st (c + 2)) (byteAt st (c + 3)) (j % 4)
  else byteAt st j

/-- Updating column `col` of `st'` with `xtimeSpec` values advances `mixColumns`'s column
invariant from `col` to `col + 1`. -/
private theorem mixColumns_col_step {st st' : Vector UInt8 blockLen} {col : Nat} (hcol : col < 4)
    (hinv : ∀ j < blockLen, byteAt st'.toList j = mixColsPrefixByte st.toList col j) :
    ∀ j < blockLen,
      byteAt (mixColState st' col hcol).toList j = mixColsPrefixByte st.toList (col + 1) j := by
  intro j hj
  let c := col * 4
  have hbl : blockLen = 16 := rfl
  have hj0 : c < blockLen := by omega
  have hj1 : c + 1 < blockLen := by omega
  have hj2 : c + 2 < blockLen := by omega
  have hj3 : c + 3 < blockLen := by omega
  have h0 := hinv c hj0
  have h1 := hinv (c + 1) hj1
  have h2 := hinv (c + 2) hj2
  have h3 := hinv (c + 3) hj3
  simp only [mixColsPrefixByte, c, show ¬((col * 4) / 4 < col) by omega,
    show ¬((col * 4 + 1) / 4 < col) by omega, show ¬((col * 4 + 2) / 4 < col) by omega,
    show ¬((col * 4 + 3) / 4 < col) by omega, ↓reduceIte] at h0 h1 h2 h3
  rw [byteAt_vec _ c (hj := hj0)] at h0
  rw [byteAt_vec _ (c + 1) (hj := hj1)] at h1
  rw [byteAt_vec _ (c + 2) (hj := hj2)] at h2
  rw [byteAt_vec _ (c + 3) (hj := hj3)] at h3
  simp only [mixColState, mixColsPrefixByte]
  rw [byteAt_vec_set _ _ hj3 hj]
  rw [byteAt_vec_set _ _ hj2 hj]
  rw [byteAt_vec_set _ _ hj1 hj]
  rw [byteAt_vec_set _ _ hj0 hj]
  by_cases hj3' : j = c + 3
  · subst hj3'
    simp only [↓reduceIte, c, show (col * 4 + 3) / 4 = col by omega, show col < col + 1 by omega,
      show (col * 4 + 3) % 4 = 3 by omega, mixColByte, gfMul2_eq, gfMul3_eq]
    rw [h0, h1, h2, h3]
  · simp only [hj3', ↓reduceIte]
    by_cases hj2' : j = c + 2
    · subst hj2'
      simp only [↓reduceIte, c, show (col * 4 + 2) / 4 = col by omega, show col < col + 1 by omega,
        show (col * 4 + 2) % 4 = 2 by omega, mixColByte, gfMul2_eq, gfMul3_eq]
      rw [h0, h1, h2, h3]
    · simp only [hj2', ↓reduceIte]
      by_cases hj1' : j = c + 1
      · subst hj1'
        simp only [↓reduceIte, c, show (col * 4 + 1) / 4 = col by omega,
          show col < col + 1 by omega, show (col * 4 + 1) % 4 = 1 by omega, mixColByte, gfMul2_eq,
          gfMul3_eq]
        rw [h0, h1, h2, h3]
      · simp only [hj1', ↓reduceIte]
        by_cases hj0' : j = c
        · subst hj0'
          simp only [↓reduceIte, c, show (col * 4) / 4 = col by omega, show col < col + 1 by omega,
            show (col * 4) % 4 = 0 by omega, mixColByte, gfMul2_eq, gfMul3_eq]
          rw [h0, h1, h2, h3]
        · simp only [hj0', ↓reduceIte, show j / 4 < col + 1 ↔ j / 4 < col by omega]
          exact hinv j hj

set_option mp.autoProve false in
-- Constant-time FIPS 197 `MixColumns` over the 4 columns of `st`.
mp def mixColumns (st : &mut Arr (Labeled ℓ UInt8) blockLen) ensures
  st'.toList = mixColumnsSpec st.toList : Unit := do
  for col in 0...<4
      invariant pref _ =>
      ∀ j < blockLen,
        byteAt st'.toList j =
          if j / 4 < min pref.length 4 then
            let c := (j / 4) * 4
            mixColByte (byteAt st.toList c) (byteAt st.toList (c + 1)) (byteAt st.toList (c + 2))
              (byteAt st.toList (c + 3)) (j % 4)
          else byteAt st.toList j do
    let c := col * 4
    let s0 := st[c]
    let s1 := st[c + 1]
    let s2 := st[c + 2]
    let s3 := st[c + 3]
    let x0 := xtimeByte s0
    let x1 := xtimeByte s1
    let x2 := xtimeByte s2
    let x3 := xtimeByte s3
    st[c] := x0 ^^^ (x1 ^^^ s1) ^^^ s2 ^^^ s3
    st[c + 1] := s0 ^^^ x1 ^^^ (x2 ^^^ s2) ^^^ s3
    st[c + 2] := s0 ^^^ s1 ^^^ x2 ^^^ (x3 ^^^ s3)
    st[c + 3] := (x0 ^^^ s0) ^^^ s1 ^^^ s2 ^^^ x3

mp prove mixColumns by
  mp_vcgen
  mp_case
    obligation =>
    have _hsb : Scalar.bound Nat = 2 ^ 32 := by
      change Scalar.bound usize = 2 ^ 32
      rw [Scalar.bound_usize, sizeMax]
    have _hbl : blockLen = 16 := rfl
    try obtain ⟨hcur, hspl⟩ := Range.split_usize hsplit
    try subst hcur
    try simp_all [Scalar.toNat_usize]
    try
      exfalso
      omega
  mp_case pre => simp [xtimeByte.Pre]
  mp_case loop_entry.col => simp
  mp_case loop_step.col =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton] at *
    rw [show min (pref.length + 1) 4 = pref.length + 1 by omega,
      show min pref.length 4 = pref.length by omega] at *
    simp_all only [xtimeByte.Post, UInt8.ofNat_toNat, UInt8.toNat_inj]
    exact mixColumns_col_step (by omega) hinv
  mp_case loop_exit.col =>
    simp only [mixColumns.Post, length_range_usize, Nat.min_self] at *
    apply List.ext_getElem (by simp [mixColumnsSpec])
    intro j hj _
    simp only [Vector.length_toList] at hj
    have h := hinv j hj
    have _hbl : blockLen = 16 := rfl
    have hdiv : j / 4 < 4 := by omega
    simp only [hdiv, ↓reduceIte] at h
    simp only [mixColumnsSpec, List.getElem_map, List.getElem_range]
    rw [Vector.getElem_toList, ← byteAt_vec _ j (hj := hj)]
    exact h

set_option mp.autoProve false in
-- One main FIPS 197 AES round (`1 ≤ round ≤ 13`).
mp def aesRound (st : &mut Arr (Labeled ℓ UInt8) blockLen)
  (rk : &Arr (Labeled ℓ UInt8) expandedKeyLen) (round : usize) requires round ≤ roundCount ensures
  st'.toList = aesRoundSpec rk.toList round st.toList : Unit := do
  subBytes (&mut st)
  shiftRows (&mut st)
  mixColumns (&mut st)
  addRoundKey (&mut st) (&rk) round

mp prove aesRound by
  mp_vcgen
  mp_case pre =>
    simp_all [aesRound.Pre, subBytes.Pre, shiftRows.Pre, mixColumns.Pre, addRoundKey.Pre]
  mp_case
    post =>
    simp only [aesRound.Post, subBytes.Post, shiftRows.Post, mixColumns.Post, addRoundKey.Post,
      aesRoundSpec] at *
    rw [h_addRoundKey, h_mixColumns, h_shiftRows, h_subBytes]

/-- Copying byte `j` of a 16-byte source vector into a 16-byte destination vector advances the
prefix-copy invariant from `j` to `j + 1`. -/
private theorem copyBlock16_step {inp dst dst' : Vector UInt8 blockLen} {j : Nat}
    (hj : j < blockLen)
    (hinv :
      ∀ k < blockLen,
        byteAt dst'.toList k = if k < j then byteAt inp.toList k else byteAt dst.toList k) :
    ∀ k < blockLen,
      byteAt (dst'.set j (inp[j]'hj) hj).toList k =
        if k < j + 1 then byteAt inp.toList k else byteAt dst.toList k := by
  intro k hk
  rw [byteAt_vec_set _ _ hj hk]
  by_cases hkj : k = j
  · subst hkj
    simp only [↓reduceIte, show k < k + 1 by omega]
    exact (byteAt_vec inp k (hj := hk)).symm
  · simp only [hkj, ↓reduceIte, show k < j + 1 ↔ k < j by omega]
    exact hinv k hk

set_option mp.autoProve false in
-- FIPS 197 AES-256 14-round block encryption using expanded round key `rk`.
public mp def aes256EncryptBlock (rk : &Arr (Labeled ℓ UInt8) expandedKeyLen)
  (inp : &Arr (Labeled ℓ UInt8) blockLen) (out : &mut Arr (Labeled ℓ UInt8) blockLen) ensures
  out'.toList = aes256EncryptRkSpec rk.toList inp.toList : Unit := do
  for j in 0...<blockLen
      invariant pref _ =>
      ∀ k < blockLen,
        byteAt out'.toList k =
          if k < min pref.length blockLen then byteAt inp.toList k else byteAt out.toList k do
    out[j] := inp[j]
  addRoundKey (&mut out) (&rk) 0
  for r in 0...<(roundCount - 1)
      invariant pref _ =>
      out'.toList = aesRoundsSpec rk.toList (min pref.length (roundCount - 1)) inp.toList do
    aesRound (&mut out) (&rk) (1 + r)
  subBytes (&mut out)
  shiftRows (&mut out)
  addRoundKey (&mut out) (&rk) roundCount

mp prove aes256EncryptBlock by
  mp_vcgen
  mp_case obligation
    pre =>
    have _hsb : Scalar.bound Nat = 2 ^ 32 := by
      change Scalar.bound usize = 2 ^ 32
      rw [Scalar.bound_usize, sizeMax]
    have _hbl : blockLen = 16 := rfl
    have _hrc : roundCount = 14 := rfl
    try have := Range.split_usize ‹_ = pref ++ _ :: suff›
    try simp_all [Scalar.toNat_usize, addRoundKey.Pre, aesRound.Pre, subBytes.Pre, shiftRows.Pre]
    try omega
  mp_case loop_entry.j => simp
  mp_case loop_step.j =>
    obtain ⟨rfl, hspl⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton] at *
    have _hbl : blockLen = 16 := rfl
    rw [show min (pref.length + 1) blockLen = pref.length + 1 by omega,
      show min pref.length blockLen = pref.length by omega] at *
    exact copyBlock16_step (by omega) hinv
  mp_case
    loop_entry.r =>
    simp only [List.length_nil, Nat.zero_min, aesRoundsSpec, length_range_usize, addRoundKey.Post,
      Nat.min_self] at *
    rw [h_addRoundKey]
    exact addRoundKeySpec_congr _ inp.toList rk.toList 0 (fun k hk => by simpa [hk] using hinv k hk)
  mp_case loop_step.r =>
    obtain ⟨rfl, hspl⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton, aesRound.Post] at *
    have _hrc : roundCount = 14 := rfl
    rw [show min (pref.length + 1) (roundCount - 1) = pref.length + 1 by omega,
      show min pref.length (roundCount - 1) = pref.length by omega] at *
    rw [show 1 + pref.length = pref.length + 1 by omega] at h_aesRound
    rw [h_aesRound, hinv, aesRoundsSpec]
  mp_case
    loop_exit.r =>
    simp only [aes256EncryptBlock.Post, aes256EncryptRkSpec, length_range_usize, Nat.min_self,
      Nat.reduceSub] at *
    simp_all only [subBytes.Post, shiftRows.Post, addRoundKey.Post]

set_option maxRecDepth 100000 in
set_option mp.autoProve false in
-- FIPS 197 AES-256 single-block encryption in constant time.
public mp def aes256Encrypt (key : &Arr (Labeled ℓ UInt8) keyLen)
  (inp : &Arr (Labeled ℓ UInt8) blockLen) (out : &mut Arr (Labeled ℓ UInt8) blockLen) ensures
  out'.toList = aes256Spec key.toList inp.toList : Unit := do
  let mut rk : Arr (Labeled ℓ UInt8) expandedKeyLen := .replicate _ 0
  aes256Expand (&key) (&mut rk)
  aes256EncryptBlock (&rk) (&inp) (&mut out)

mp prove aes256Encrypt by
  mp_vcgen
  mp_case pre => simp [aes256Expand.Pre, aes256EncryptBlock.Pre]
  mp_case
    post =>
    simp only [aes256Encrypt.Post, aes256Expand.Post, aes256EncryptBlock.Post, aes256Spec] at *
    rw [h_aes256EncryptBlock, h_aes256Expand]

/-! ## Constant-time AES-256-CTR mode -/

theorem length_aes256EncryptRkSpec (rk inp : List UInt8) :
    (aes256EncryptRkSpec rk inp).length = blockLen := by simp [aes256EncryptRkSpec, addRoundKeySpec]

theorem length_aes256CtrBlocks (rk iv : List UInt8) (n : Nat) :
    (aes256CtrBlocks rk iv n).length = n * blockLen := by
  induction n with
  | zero => simp [aes256CtrBlocks]
  | succ n ih => simp [aes256CtrBlocks, ih, length_aes256EncryptRkSpec, Nat.succ_mul]

theorem decodeBE_foldl (acc : Nat) (bs : List UInt8) :
    bs.foldl (fun a b => a * 256 + b.toNat) acc = acc * 256 ^ bs.length + decodeBE bs := by
  induction bs generalizing acc with
  | nil => simp [decodeBE]
  | cons b bs ih =>
    simp only [decodeBE, List.foldl_cons, List.length_cons] at *
    rw [ih (acc * 256 + b.toNat), ih (0 * 256 + b.toNat)]
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.mul_assoc, Nat.pow_succ,
      Nat.mul_comm 256 (256 ^ bs.length)]
    omega

theorem decodeBE_cons (b : UInt8) (bs : List UInt8) :
    decodeBE (b :: bs) = b.toNat * 256 ^ bs.length + decodeBE bs := by
  change bs.foldl (fun a x => a * 256 + x.toNat) (0 * 256 + b.toNat) = _
  rw [Nat.zero_mul, Nat.zero_add, decodeBE_foldl]

theorem encodeBE_mod (w v : Nat) : encodeBE w (v % 256 ^ w) = encodeBE w v := by
  induction w generalizing v with
  | zero => rfl
  | succ w ih =>
    rw [encodeBE]
    rw [encodeBE]
    rw [Nat.pow_succ]
    rw [Nat.mod_mul_left_div_self]
    rw [ih]
    congr 2
    apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_ofNat', Nat.reducePow]
    rw [Nat.mul_comm (256 ^ w) 256]
    rw [Nat.mod_mul]
    omega

theorem encodeBE_decodeBE (w : Nat) (l : List UInt8) (hl : l.length = w) :
    encodeBE w (decodeBE l) = l := by
  induction w generalizing l with
  | zero =>
    have hnil : l = [] := List.length_eq_zero_iff.mp hl
    subst hnil
    rfl
  | succ w ih =>
    rcases List.eq_nil_or_concat l with rfl | ⟨xs, b, rfl⟩
    · simp at hl
    · simp only [List.concat_eq_append, List.length_append, List.length_singleton,
        Nat.add_right_cancel_iff] at hl ⊢
      rw [encodeBE]
      rw [decodeBE_append]
      rw [Nat.mul_comm (decodeBE xs) 256]
      rw [Nat.mul_add_div (by decide)]
      rw [Nat.div_eq_of_lt b.toNat_lt]
      rw [Nat.add_zero]
      rw [ih xs hl]
      congr 2
      apply UInt8.toNat_inj.mp
      simp only [UInt8.toNat_ofNat', Nat.reducePow]
      rw [Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt b.toNat_lt

theorem ctrBlockSpec_eq_of_decodeBE (x iv : List UInt8) (hx : x.length = blockLen) (b : Nat)
    (hval : decodeBE x = (decodeBE iv + b) % 2 ^ 128) : x = ctrBlockSpec iv b := by
  simp only [ctrBlockSpec, blockLen]
  rw [show (2 ^ 128 : Nat) = 256 ^ 16 by decide] at hval
  rw [← encodeBE_mod 16 (decodeBE iv + b), ← hval]
  exact (encodeBE_decodeBE 16 x hx).symm

theorem ctrBlockSpec_zero_self (iv : Vector UInt8 16) : ctrBlockSpec iv.toList 0 = iv.toList := by
  refine (ctrBlockSpec_eq_of_decodeBE iv.toList iv.toList (by simp) 0 ?_).symm
  have hlt : decodeBE iv.toList < 2 ^ 128 := by
    simpa [show (256 : Nat) ^ 16 = 2 ^ 128 by decide] using decodeBE_lt iv.toList
  simp [Nat.mod_eq_of_lt hlt]

theorem ctrBlockSpec_succ (iv : List UInt8) (n : Nat) :
    ctrBlockSpec (ctrBlockSpec iv n) 1 = ctrBlockSpec iv (n + 1) := by
  simp only [ctrBlockSpec, blockLen, decodeBE_encodeBE]
  rw [← encodeBE_mod 16 (_ + 1), Nat.mod_add_mod, encodeBE_mod]
  rfl

theorem pow_carry_mul (x k : Nat) :
    (x % 256) * 256 ^ k + (x / 256) * 256 ^ (k + 1) = x * 256 ^ k := by
  rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm (x / 256) (256 ^ k) 256, ← Nat.add_mul,
    Nat.mul_comm (x / 256) 256, Nat.mod_add_div]

theorem add_carry_and_255 (b c : Nat) (hb : b < 256) (hc : c ≤ 1) :
    (UInt64.ofNat (b + c) &&& (0xff : UInt64)).toNat = (b + c) % 256 := by
  have h :
    (List.range 256).all
        (fun i =>
          (List.range 2).all fun j =>
            ((UInt64.ofNat (i + j) &&& (0xff : UInt64)).toNat == (i + j) % 256)) =
      true := by
    decide +kernel
  have h1 := List.all_eq_true.mp h b (by simp [hb])
  have h2 :=
    List.all_eq_true.mp h1 c
      (by
        simp
        omega)
  simpa using h2

theorem add_carry_shr_8 (b c : Nat) (hb : b < 256) (hc : c ≤ 1) :
    ((UInt64.ofNat (b + c) >>> 8) &&& (1 : UInt64)).toNat = (b + c) / 256 := by
  have h :
    (List.range 256).all
        (fun i =>
          (List.range 2).all fun j =>
            (((UInt64.ofNat (i + j) >>> 8) &&& (1 : UInt64)).toNat == (i + j) / 256)) =
      true := by
    decide +kernel
  have h1 := List.all_eq_true.mp h b (by simp [hb])
  have h2 :=
    List.all_eq_true.mp h1 c
      (by
        simp
        omega)
  simpa using h2

theorem drop_sub_succ_set (v : Vector UInt8 16) (k : Nat) (hk : k < 16) (x : UInt8) :
    (v.set (15 - k) x).toList.drop (16 - (k + 1)) = x :: v.toList.drop (16 - k) := by
  rw [show 16 - (k + 1) = 15 - k by omega,
    List.drop_eq_getElem_cons
      (by
        simp
        omega)]
  congr 1
  · simp [Vector.getElem_toList]
  · apply
      List.ext_getElem
        (by
          simp
          omega)
    intro i hi _
    simp only [List.length_drop, Vector.length_toList] at hi
    simp only [List.getElem_drop, Vector.getElem_toList, show 15 - k + 1 + i = 16 - k + i by omega,
      Vector.getElem_set, show ¬(15 - k = 16 - k + i) by omega, ↓reduceIte]

theorem drop_sub_succ_vec (v : Vector UInt8 16) (k : Nat) (hk : k < 16) :
    v.toList.drop (16 - (k + 1)) = v[15 - k] :: v.toList.drop (16 - k) := by
  rw [show 16 - (k + 1) = 15 - k by omega,
    List.drop_eq_getElem_cons
      (by
        simp
        omega)]
  simp [Vector.getElem_toList, show 15 - k + 1 = 16 - k by omega]

theorem slice_toVector_getElem (s : Slice UInt8) (i : Nat) (hi : i < s.toList.length) :
    (s.toVector[i]'(by simpa [Slice.len] using hi)) = s.toList[i]'hi :=
  rfl

theorem set_take_mid_drop {α : Type} (l mid : List α) (a : Nat) (b : α)
    (h : a + mid.length < l.length) :
    (l.take a ++ mid ++ l.drop (a + mid.length)).set (a + mid.length) b =
      l.take a ++ (mid ++ [b]) ++ l.drop (a + (mid.length + 1)) := by
  have ha : (l.take a).length = a := by
    simp
    omega
  have hlen : (l.take a ++ mid).length = a + mid.length := by simp [ha]
  rw [List.set_append_right _ _ (by omega), hlen, Nat.sub_self, List.drop_eq_getElem_cons h,
    List.set_cons_zero]
  simp [Nat.add_assoc, List.append_assoc]

theorem zipWith_take_succ {f : UInt8 → UInt8 → UInt8} (a b : List UInt8) (k : Nat)
    (ha : k < a.length) (hb : k < b.length) :
    List.zipWith f (a.take (k + 1)) (b.take (k + 1)) =
      List.zipWith f (a.take k) (b.take k) ++ [f (a[k]'ha) (b[k]'hb)] := by
  rw [List.take_succ_eq_append_getElem ha, List.take_succ_eq_append_getElem hb,
    List.zipWith_append
      (by simp [Nat.min_eq_left (Nat.le_of_lt ha), Nat.min_eq_left (Nat.le_of_lt hb)])]
  rfl

theorem zipWith_ctr_append {f : UInt8 → UInt8 → UInt8} (src ks1 ks2 : List UInt8) {n m : Nat}
    (hks1 : ks1.length = n) (hn : n ≤ src.length) (hm : m ≤ ks2.length) :
    List.zipWith f (src.take n) ks1 ++ List.zipWith f ((src.drop n).take m) (ks2.take m) =
      List.zipWith f (src.take (n + m)) (ks1 ++ ks2) := by
  have hlen1 : (src.take n).length = ks1.length := by simp [List.length_take_of_le hn, hks1]
  rw [List.take_add, List.zipWith_append hlen1]
  congr 1
  apply List.ext_getElem
  · simp [List.length_zipWith, List.length_take, hm]
    omega
  · intro i hi1 hi2
    simp only [List.length_zipWith, List.length_take] at hi1 hi2
    simp [List.getElem_zipWith]

theorem take_zipWith_drop {α : Type} (p d : List α) (n : Nat) (hp : p.length = n) :
    (p ++ d.drop n).take n = p := by
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem drop_zipWith_drop {α : Type} (p d : List α) (n m : Nat) (hp : p.length = n) :
    (p ++ d.drop n).drop (n + m) = d.drop (n + m) := by
  rw [List.drop_append, hp, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop,
    show n + (n + m - n) = n + m by omega]

theorem congr_zipWith_drop_take {f : UInt8 → UInt8 → UInt8} {p l1 l2 ks : List UInt8} {n m : Nat}
    (h : l1 = l2) :
    p ++ List.zipWith f ((l1.drop n).take m) ks = p ++ List.zipWith f ((l2.drop n).take m) ks := by
  subst h
  rfl

/-- Updated counter vector after adding `carry` to byte `15 - k`. -/
private def incCtrNext (ctr' : Vector UInt8 16) (carry : UInt64) (k : Nat) (hk : k < 16) :
    Vector UInt8 16 :=
  let s := (ctr'[15 - k]'(by omega)).toUInt64 + carry
  ctr'.set (15 - k) (s &&& 255).toUInt8 (by omega)

/-- Outgoing carry bit after adding `carry` to byte `15 - k`. -/
private def incCtrCarry (ctr' : Vector UInt8 16) (carry : UInt64) (k : Nat) (hk : k < 16) :
    UInt64 :=
  (((ctr'[15 - k]'(by omega)).toUInt64 + carry) >>> 8) &&& 1

/-- Loop invariant for `incCtr128` after `k` ripple-carry byte steps. This is proof-only
evidence. -/
private structure IncCtrInv (ctr ctr' : Vector UInt8 16) (carry : UInt64) (k : Nat) : Prop where
  /-- Carry into the remaining high bytes is zero or one. -/
  carryLe : carry.toNat ≤ 1
  /-- The upper `16 - k` bytes are unchanged from `ctr`. -/
  hiEq : ∀ j < 16 - k, byteAt ctr'.toList j = byteAt ctr.toList j
  /-- The processed lower `k` bytes plus shifted carry equal the original lower bytes plus one. -/
  valEq :
    decodeBE (ctr'.toList.drop (16 - k)) + carry.toNat * 256 ^ k =
      decodeBE (ctr.toList.drop (16 - k)) + 1

/-- One ripple-carry byte step of `incCtr128` updates byte `15 - k` and advances the big-endian
sum invariant from `k` to `k + 1`. -/
private theorem incCtr128_step {ctr ctr' : Vector UInt8 16} {carry : UInt64} (k : Fin 16)
    (hinv : IncCtrInv ctr ctr' carry k.1) :
    IncCtrInv ctr (incCtrNext ctr' carry k.1 k.2) (incCtrCarry ctr' carry k.1 k.2) (k.1 + 1) := by
  have hc1 := hinv.carryLe
  have hun := hinv.hiEq
  have hval := hinv.valEq
  let s := (ctr'[15 - k.1]'(by omega)).toUInt64 + carry
  have hidx : 15 - k.1 < 16 := by omega
  have hbc : ctr'[15 - k.1].toNat < 256 := UInt8.toNat_lt _
  have hsum_lt : ctr'[15 - k.1].toNat + carry.toNat < 2 ^ 64 := by omega
  have hs_nat : s = UInt64.ofNat (ctr'[15 - k.1].toNat + carry.toNat) :=
    UInt64.toNat_inj.mp (by simp [s, UInt64.toNat_add, Nat.mod_eq_of_lt hsum_lt])
  have hand : (s &&& 255).toNat = (ctr'[15 - k.1].toNat + carry.toNat) % 256 := by
    rw [hs_nat]
    exact add_carry_and_255 _ _ hbc hc1
  have hshr :
    (incCtrCarry ctr' carry k.1 k.2).toNat = (ctr'[15 - k.1].toNat + carry.toNat) / 256 := by
    simp only [incCtrCarry]
    change ((s >>> 8) &&& 1).toNat = _
    rw [hs_nat]
    exact add_carry_shr_8 _ _ hbc hc1
  have hcarry_le : (incCtrCarry ctr' carry k.1 k.2).toNat ≤ 1 := by
    rw [hshr]
    omega
  refine ⟨hcarry_le, ?_, ?_⟩
  · intro j hj
    simp only [incCtrNext]
    rw [byteAt_vec_set _ _ hidx (by omega)]
    simp only [show ¬(j = 15 - k.1) by omega, ↓reduceIte]
    exact hun j (by omega)
  · simp only [incCtrNext]
    rw [drop_sub_succ_set _ _ k.2, drop_sub_succ_vec ctr k.1 k.2, decodeBE_cons, decodeBE_cons]
    have hand' :
      (ctr'[15 - k.1].toUInt64 + carry &&& 255).toNat =
        (ctr'[15 - k.1].toNat + carry.toNat) % 256 :=
      hand
    simp only [List.length_drop, Vector.length_toList, show 16 - (16 - k.1) = k.1 by omega,
      UInt64.toNat_toUInt8, hand', hshr, Nat.reducePow, Nat.mod_mod]
    have hcur_eq : ctr'[15 - k.1] = ctr[15 - k.1] := by
      have h := hun (15 - k.1) (by omega)
      rwa [byteAt_vec ctr' (15 - k.1) (hj := hidx), byteAt_vec ctr (15 - k.1) (hj := hidx)] at h
    rw [hcur_eq, Nat.add_right_comm _ (decodeBE (List.drop (16 - k.1) ctr'.toList)) _,
      pow_carry_mul, Nat.add_mul]
    omega

set_option mp.autoProve false in
-- Constant-time 128-bit big-endian counter increment modulo 2^128.
mp def incCtr128 (ctr : &mut Arr (Labeled ℓ UInt8) blockLen) ensures
  ctr'.toList = ctrBlockSpec ctr.toList 1 : Unit := do
  let mut carry : Labeled ℓ UInt64 := 1
  for k in 0...<blockLen
      invariant pref _ =>
      carry'.toNat ≤ 1 ∧
        (∀ j < blockLen - min pref.length blockLen, byteAt ctr'.toList j = byteAt ctr.toList j) ∧
        decodeBE (ctr'.toList.drop (blockLen - min pref.length blockLen)) +
            carry'.toNat * 256 ^ min pref.length blockLen =
          decodeBE (ctr.toList.drop (blockLen - min pref.length blockLen)) + 1 do
    let idx := 15 - k
    let s := ctr[idx].toUInt64 +% carry
    ctr[idx] := (s &&& (0xff : UInt64)).toUInt8
    carry := (s >>> 8) &&& 1

mp prove incCtr128 by
  mp_vcgen
  mp_case obligation =>
    have _h8 : Scalar.toNat (8 : UInt64) < 64 := by decide
    have _hbl : blockLen = 16 := rfl
    try obtain ⟨hcur, hspl⟩ := Range.split_usize hsplit
    try subst hcur
    try simp_all [Scalar.toNat_usize, Scalar.toNat_u64]
    try
      exfalso
      have :=
        @Nat.and_le_right ((ctr'[15 - pref.length].toNat + carry'.toNat) % 18446744073709551616) 255
      omega
  mp_case loop_entry.k => simp [decodeBE]
  mp_case loop_step.k =>
    obtain ⟨rfl, hspl⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton] at *
    have _hbl : blockLen = 16 := rfl
    rw [show min (pref.length + 1) blockLen = pref.length + 1 by omega,
      show min pref.length blockLen = pref.length by omega] at *
    obtain ⟨hc1, hun, hval⟩ := hinv
    have hstep := incCtr128_step ⟨pref.length, by omega⟩ ⟨hc1, hun, hval⟩
    exact ⟨hstep.carryLe, hstep.hiEq, hstep.valEq⟩
  mp_case loop_exit.k =>
    simp only [incCtr128.Post, length_range_usize, Nat.min_self] at *
    obtain ⟨_hc1, _hun, hval⟩ := hinv
    simp only [show blockLen - 16 = 0 by decide, List.drop_zero,
      show 256 ^ 16 = 2 ^ 128 by decide] at hval
    have hlt : decodeBE ctr'.toList < 2 ^ 128 := by
      simpa [show (256 : Nat) ^ 16 = 2 ^ 128 by decide] using decodeBE_lt ctr'.toList
    have hbe : decodeBE ctr'.toList = (decodeBE ctr.toList + 1) % 2 ^ 128 := by
      have hm := congrArg (· % 2 ^ 128) hval
      simpa [Nat.mod_eq_of_lt hlt] using hm
    exact ctrBlockSpec_eq_of_decodeBE _ _ (by simp) 1 hbe

/-- Shared operands for one byte step of `xorBlockSlice`. This is mixed data and proof evidence. -/
private structure XorSliceCtx where
  /-- Keystream block. -/
  ks : Vector UInt8 blockLen
  /-- Source slice. -/
  src : Slice UInt8
  /-- Destination slice. -/
  dst : Slice UInt8
  /-- Starting byte offset in `src` and `dst`. -/
  off : Nat
  /-- Source and destination slices have the same length. -/
  heq : src.toList.length = dst.toList.length

/-- Writing one XORed byte at `c.off + i` advances `xorBlockSlice`'s `List.zipWith` invariant. -/
private theorem xorBlockSlice_step (c : XorSliceCtx) {dst' : Vector UInt8 c.dst.len} (i : Fin 16)
    (hoff : c.off + i.1 < c.src.toList.length)
    (hinv :
      dst'.toList =
        c.dst.toList.take c.off ++
          List.zipWith (· ^^^ ·) ((c.src.toList.drop c.off).take i.1) (c.ks.toList.take i.1) ++
          c.dst.toList.drop (c.off + i.1)) :
    (dst'.set (c.off + i.1)
          ((c.src.toVector[c.off + i.1]'(by simpa [Slice.len] using hoff)) ^^^ (c.ks[i.1]'i.2))
          (by
            simp only [Slice.len]; have := c.heq; omega)).toList =
      c.dst.toList.take c.off ++
        List.zipWith (· ^^^ ·) ((c.src.toList.drop c.off).take (i.1 + 1))
          (c.ks.toList.take (i.1 + 1)) ++
        c.dst.toList.drop (c.off + (i.1 + 1)) := by
  have heq := c.heq
  rw [Vector.toList_set, hinv]
  have hmid :
    (List.zipWith (· ^^^ ·) ((c.src.toList.drop c.off).take i.1) (c.ks.toList.take i.1)).length =
      i.1 := by
    simp only [List.length_zipWith, List.length_take, List.length_drop, Vector.length_toList,
      blockLen]
    omega
  have hlen :
    c.off +
        (List.zipWith (· ^^^ ·) ((c.src.toList.drop c.off).take i.1)
            (c.ks.toList.take i.1)).length <
      c.dst.toList.length := by
    rw [hmid]
    omega
  have hset :=
    set_take_mid_drop c.dst.toList
      (List.zipWith (· ^^^ ·) ((c.src.toList.drop c.off).take i.1) (c.ks.toList.take i.1)) c.off
      ((c.src.toVector[c.off + i.1]'(by simpa [Slice.len] using hoff)) ^^^ (c.ks[i.1]'i.2)) hlen
  rw [hmid] at hset
  have ha : i.1 < (c.src.toList.drop c.off).length := by
    simp
    omega
  have hb : i.1 < c.ks.toList.length := by simp [blockLen]
  rw [hset, zipWith_take_succ (c.src.toList.drop c.off) c.ks.toList i.1 ha hb]
  congr 2
  · congr 1
    rw [slice_toVector_getElem _ _ hoff, Vector.getElem_toList]
    simp [List.getElem_drop]

set_option mp.autoProve false in
-- XOR up to 16 bytes from `src[off..]` with keystream block `ks` into `dst[off..]`.
mp def xorBlockSlice (ks : &Arr (Labeled ℓ UInt8) blockLen) (src : &[Labeled ℓ UInt8])
  (dst : &mut [Labeled ℓ UInt8]) (off count : usize) requires
  count ≤ blockLen ∧ off + count ≤ src.len ∧ src.len = dst.len ensures
  dst'.toList =
    dst.toList.take off ++
      List.zipWith (· ^^^ ·) ((src.toList.drop off).take count) (ks.toList.take count) ++
      dst.toList.drop (off + count) :
  Unit := do
  for i in 0...<min count blockLen
      invariant pref _ =>
      dst'.toList =
        dst.toList.take off ++
          List.zipWith (· ^^^ ·) ((src.toList.drop off).take (min pref.length count))
            (ks.toList.take (min pref.length count)) ++
          dst.toList.drop (off + min pref.length count) do
    dst[off + i] := src[off + i] ^^^ ks[i]

mp prove xorBlockSlice by
  mp_vcgen
  mp_case obligation =>
    have := Slice.bounded src
    have := Slice.bounded dst
    have _hsb : Scalar.bound Nat = 2 ^ 32 := by
      change Scalar.bound usize = 2 ^ 32
      rw [Scalar.bound_usize, sizeMax]
    have _hbl : blockLen = 16 := rfl
    try obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    try simp_all [xorBlockSlice.Pre, Slice.len, Scalar.toNat_usize]
    try omega
  mp_case
    loop_entry.i =>
    simp only [List.length_nil, Nat.zero_min, List.take_zero, List.zipWith_nil_left, Nat.add_zero,
      List.append_nil, List.take_append_drop]
    rfl
  mp_case loop_step.i.then =>
    have hlen := congrArg List.length hsplit
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_cons, length_range_usize] at hlen ⊢
    simp only [decide_eq_true_eq] at h_then
    have hpre : xorBlockSlice.Pre ks src dst off count := by assumption
    simp only [xorBlockSlice.Pre] at hpre
    have _hbl : blockLen = 16 := rfl
    rw [show min 16 count = min pref.length count by omega]
    exact hinv
  mp_case loop_step.i.else =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [decide_eq_true_eq, List.length_append, List.length_singleton, Nat.zero_add] at *
    have hpre : xorBlockSlice.Pre ks src dst off count := by assumption
    simp only [xorBlockSlice.Pre, Slice.len] at hpre
    obtain ⟨_, _, hrest⟩ := hpre
    have _hbl : blockLen = 16 := rfl
    rw [show min (pref.length + 1) count = pref.length + 1 by omega,
      show min pref.length count = pref.length by omega] at *
    exact xorBlockSlice_step ⟨ks, src, dst, off, hrest.1⟩ ⟨pref.length, by omega⟩ (by omega) hinv
  mp_case loop_exit.i =>
    simp only [xorBlockSlice.Post, length_range_usize] at *
    have hpre : xorBlockSlice.Pre ks src dst off count := by assumption
    simp only [xorBlockSlice.Pre] at hpre
    have _hbl : blockLen = 16 := rfl
    rw [Nat.min_eq_right (by omega : count ≤ 16)] at hinv
    exact hinv

/-- State and contracts at block `b` of `aes256CtrXor`. This is mixed data and proof evidence. -/
private structure CtrXorState where
  /-- 32-byte AES key. -/
  key : List UInt8
  /-- 16-byte initial counter block. -/
  iv : List UInt8
  /-- Original plaintext/ciphertext list. -/
  src : List UInt8
  /-- Reborrowed source list passed to `xorBlockSlice`. -/
  src' : List UInt8
  /-- Original destination buffer bytes. -/
  dst : List UInt8
  /-- Current destination buffer bytes before block `b`. -/
  mid : List UInt8
  /-- Keystream block encrypted for counter `b`. -/
  ks : List UInt8
  /-- Block index. -/
  b : Nat
  /-- Reborrowed source matches `src`. -/
  hsrc : src' = src
  /-- Prefix invariant before block `b`. -/
  hmid :
    mid =
      List.zipWith (· ^^^ ·) (src.take (b * 16)) (aes256CtrBlocks (aes256ExpandSpec key) iv b) ++
        dst.drop (b * 16)
  /-- Keystream block matches AES-256 encryption of counter `b`. -/
  hks : ks = aes256EncryptRkSpec (aes256ExpandSpec key) (ctrBlockSpec iv b)

/-- Shared chunk-append algebra for `aes256CtrXor`: XORing `m ≤ 16` bytes at block `b` extends
the prefix `zipWith` over `aes256CtrBlocks ... b` to `aes256CtrBlocks ... (b + 1)`. -/
private theorem ctrXor_chunk_step (s : CtrXorState) {m : Nat} (hm : m ≤ 16)
    (hn : s.b * 16 + m ≤ s.src.length) :
    s.mid.take (s.b * 16) ++
        List.zipWith (· ^^^ ·) ((s.src'.drop (s.b * 16)).take m) (s.ks.take m) ++
        s.mid.drop (s.b * 16 + m) =
      List.zipWith (· ^^^ ·) (s.src.take (s.b * 16 + m))
          (aes256CtrBlocks (aes256ExpandSpec s.key) s.iv (s.b + 1)) ++
        s.dst.drop (s.b * 16 + m) := by
  rw [s.hsrc]
  have hplen :
    (List.zipWith (· ^^^ ·) (s.src.take (s.b * 16))
          (aes256CtrBlocks (aes256ExpandSpec s.key) s.iv s.b)).length =
      s.b * 16 := by
    simp [List.length_zipWith, List.length_take, length_aes256CtrBlocks]
    omega
  rw [s.hmid, take_zipWith_drop _ s.dst (s.b * 16) hplen,
    drop_zipWith_drop _ s.dst (s.b * 16) m hplen, s.hks, aes256CtrBlocks]
  congr 1
  exact
    zipWith_ctr_append (f := (· ^^^ ·)) s.src (aes256CtrBlocks (aes256ExpandSpec s.key) s.iv s.b)
      (aes256EncryptRkSpec (aes256ExpandSpec s.key) (ctrBlockSpec s.iv s.b))
      (length_aes256CtrBlocks _ _ _) (by omega)
      (by
        rw [length_aes256EncryptRkSpec]
        exact hm)

/-- Tail-finish algebra for `aes256CtrXor`: when `m = src.length - b * 16` with `0 < m < 16`,
applying `ctrXor_chunk_step` yields the full `aes256CtrSpec` output. -/
private theorem ctrXor_tail_finish (s : CtrXorState) (hb : s.b = s.src.length / 16)
    (hrem : 0 < s.src.length - s.b * 16) (hdst_len : s.src.length = s.dst.length) :
    s.mid.take (s.b * 16) ++
        List.zipWith (· ^^^ ·) ((s.src'.drop (s.b * 16)).take (s.src.length - s.b * 16))
          (s.ks.take (s.src.length - s.b * 16)) ++
        s.mid.drop (s.b * 16 + (s.src.length - s.b * 16)) =
      aes256CtrSpec s.key s.iv s.src := by
  have hdiv := Nat.div_mul_le_self s.src.length 16
  have hadd := Nat.div_add_mod s.src.length 16
  have hmod := Nat.mod_lt s.src.length (by decide : 0 < 16)
  have hc := ctrXor_chunk_step s (m := s.src.length - s.b * 16) (by omega) (by omega)
  rw [show s.b * 16 + (s.src.length - s.b * 16) = s.src.length by omega,
    List.take_of_length_le (Nat.le_refl _),
    List.drop_of_length_le (show s.dst.length ≤ s.src.length by omega), List.append_nil] at hc
  rw [aes256CtrSpec, show (s.src.length + 16 - 1) / 16 = s.b + 1 by omega,
    show s.b * 16 + (s.src.length - s.b * 16) = s.src.length by omega]
  exact hc

/-- Exact-multiple finish for `aes256CtrXor` when `rem = 0`. -/
private theorem ctrXor_exact_finish {key iv src dst out : List UInt8}
    (hlen : src.length ≤ maxMsgLen) (heq : src.length = dst.length)
    (hrem : ¬(0 < src.length - src.length / 16 * 16))
    (hout :
      out =
        List.zipWith (· ^^^ ·) (src.take (min 4096 (src.length / 16) * 16))
            (aes256CtrBlocks (aes256ExpandSpec key) iv (min 4096 (src.length / 16))) ++
          dst.drop (min 4096 (src.length / 16) * 16)) :
    out = aes256CtrSpec key iv src := by
  have _ := Nat.div_mul_le_self src.length 16
  have hcap : min 4096 (src.length / 16) = src.length / 16 := by
    simp only [maxMsgLen] at hlen
    omega
  rw [hcap] at hout
  rw [aes256CtrSpec, hout, show (src.length + 16 - 1) / 16 = src.length / 16 by omega,
    show src.length / 16 * 16 = src.length by omega, List.take_of_length_le (Nat.le_refl _),
    List.drop_of_length_le (by omega), List.append_nil]

/-- Copy-loop exit for `aes256CtrXor`: after copying all 16 bytes of `iv`, `ctr'` equals
`ctrBlockSpec iv.toList 0`. -/
private theorem copyBlock16_ctr_zero {iv ctr' : Vector UInt8 blockLen}
    (hinv :
      ∀ k < blockLen,
        byteAt ctr'.toList k =
          if k < 16 then byteAt iv.toList k
          else byteAt (Vector.replicate 16 (0 : UInt8)).toList k) :
    ctr'.toList = ctrBlockSpec iv.toList 0 := by
  refine Eq.trans ?_ (ctrBlockSpec_zero_self iv).symm
  apply List.ext_getElem (by simp)
  intro k hk _
  simp only [Vector.length_toList] at hk
  have h := hinv k hk
  simp only [hk, ↓reduceIte] at h
  rw [Vector.getElem_toList, ← byteAt_vec _ k (hj := hk), h, byteAt_vec iv k (hj := hk),
    Vector.getElem_toList]

set_option maxRecDepth 100000 in
set_option mp.autoProve false in
-- NIST SP 800-38A AES-256-CTR encryption and decryption in constant time.
public mp def aes256CtrXor (key : &Arr (Labeled ℓ UInt8) keyLen)
  (iv : &Arr (Labeled ℓ UInt8) blockLen) (src : &[Labeled ℓ UInt8])
  (dst : &mut [Labeled ℓ UInt8]) requires src.len ≤ maxMsgLen ∧ src.len = dst.len ensures
  dst'.toList = aes256CtrSpec key.toList iv.toList src.toList : Unit := do
  let mut rk : Arr (Labeled ℓ UInt8) expandedKeyLen := .replicate _ 0
  aes256Expand (&key) (&mut rk)
  let mut ctr : Arr (Labeled ℓ UInt8) blockLen := .replicate _ 0
  for j in 0...<blockLen
      invariant pref _ =>
      ∀ k < blockLen,
        byteAt ctr'.toList k =
          if k < min pref.length blockLen then byteAt iv.toList k else byteAt ctr.toList k do
    ctr[j] := iv[j]
  let mut ks : Arr (Labeled ℓ UInt8) blockLen := .replicate _ 0
  let blocks := src.len / blockLen
  let rem := src.len - blocks * blockLen
  for b in 0...<min blocks maxCtrBlocks
      invariant pref _ =>
      ctr'.toList = ctrBlockSpec iv.toList (min pref.length blocks) ∧
        dst'.toList =
          List.zipWith (· ^^^ ·) (src.toList.take (min pref.length blocks * blockLen))
              (aes256CtrBlocks (aes256ExpandSpec key.toList) iv.toList (min pref.length blocks)) ++
            dst.toList.drop (min pref.length blocks * blockLen) do
    aes256EncryptBlock (&rk) (&ctr) (&mut ks)
    xorBlockSlice (&ks) src (&mut dst) (b * blockLen) blockLen
    incCtr128 (&mut ctr)
  if 0 < rem then
    aes256EncryptBlock (&rk) (&ctr) (&mut ks)
    xorBlockSlice (&ks) src (&mut dst) (blocks * blockLen) rem

/-- Witness for the `Scalar.bound Nat = 2 ^ 32` rewrite used in `aes256CtrXor`. -/
private theorem scalar_bound_nat : Scalar.bound Nat = 2 ^ 32 := by
  change Scalar.bound usize = 2 ^ 32
  rw [Scalar.bound_usize, sizeMax]

/-- Slice-length and division-by-16 arithmetic facts for `aes256CtrXor` obligations. This is
proof-only evidence. -/
private structure CtrXorArith (src dst : Slice UInt8) : Prop where
  /-- Source slice fits within `sizeMax`. -/
  srcLe : src.toList.length ≤ sizeMax
  /-- Destination slice fits within `sizeMax`. -/
  dstLe : dst.toList.length ≤ sizeMax
  /-- Native `Nat` scalar bound is `2^32`. -/
  boundNat : Scalar.bound Nat = 2 ^ 32
  /-- Rounded-down block byte count does not exceed source length. -/
  divMulLe : src.toList.length / 16 * 16 ≤ src.toList.length
  /-- Block count and remainder reconstruct source length. -/
  divAddMod : 16 * (src.toList.length / 16) + src.toList.length % 16 = src.toList.length
  /-- Tail remainder is strictly below one block. -/
  modLt : src.toList.length % 16 < 16

/-- Reborrow length equality for `aes256CtrXor` slice updates. -/
private theorem ctrXor_reborrow_len {n : Nat} {x : Slice UInt8} {dst' : Vector UInt8 n}
    (hx : x.toList = dst'.toList) : x.len = n := by rw [Slice.len, hx, Vector.length_toList]

/-- Arithmetic and slice-bound facts shared across `aes256CtrXor` obligations. -/
private theorem ctrXor_arith_facts (src dst : Slice UInt8) : CtrXorArith src dst :=
  ⟨Slice.bounded src, Slice.bounded dst, scalar_bound_nat, Nat.div_mul_le_self _ 16,
    Nat.div_add_mod _ 16, Nat.mod_lt _ (by decide)⟩

/-- Advance `aes256CtrXor`'s 16-byte IV copy loop invariant directly in `min` form. -/
private theorem copyBlock16_min_step {iv ctr : Vector UInt8 blockLen} {j : Nat} (hj : j < 16)
    (hinv :
      ∀ k < blockLen,
        byteAt ctr.toList k =
          if k < min j blockLen then byteAt iv.toList k
          else byteAt (Vector.replicate 16 (0 : UInt8)).toList k) :
    ∀ k < blockLen,
      byteAt (ctr.set j iv[j] hj).toList k =
        if k < min (j + 1) blockLen then byteAt iv.toList k
        else byteAt (Vector.replicate 16 (0 : UInt8)).toList k := by
  have h1 :
    ∀ k < blockLen,
      byteAt ctr.toList k =
        if k < j then byteAt iv.toList k
        else byteAt (Vector.replicate 16 (0 : UInt8)).toList k := by
    simpa [blockLen, Nat.min_eq_left (by omega : j ≤ 16)] using hinv
  simpa [blockLen, Nat.min_eq_left (by omega : j + 1 ≤ 16)] using copyBlock16_step hj h1

/-- Combine the counter-increment and block-XOR postconditions for one full block of `aes256CtrXor`. -/
private theorem ctrXor_block_pair (s : CtrXorState) {ctrNext dstNext : List UInt8}
    (hb : s.b < s.src.length / 16) (hctr : ctrNext = ctrBlockSpec (ctrBlockSpec s.iv s.b) 1)
    (hdst :
      dstNext =
        s.mid.take (s.b * 16) ++
          List.zipWith (· ^^^ ·) ((s.src'.drop (s.b * 16)).take 16) (s.ks.take 16) ++
          s.mid.drop (s.b * 16 + 16)) :
    ctrNext = ctrBlockSpec s.iv (min (s.b + 1) (s.src.length / 16)) ∧
      dstNext =
        List.zipWith (· ^^^ ·) (s.src.take (min (s.b + 1) (s.src.length / 16) * 16))
            (aes256CtrBlocks (aes256ExpandSpec s.key) s.iv (min (s.b + 1) (s.src.length / 16))) ++
          s.dst.drop (min (s.b + 1) (s.src.length / 16) * 16) := by
  have hdiv := Nat.div_mul_le_self s.src.length 16
  rw [Nat.min_eq_left (by omega)]
  refine ⟨by rw [hctr, ctrBlockSpec_succ], ?_⟩
  rw [hdst, Nat.succ_mul]
  exact ctrXor_chunk_step s (by decide) (by omega)

/-- Finish the partial-tail branch of `aes256CtrXor` given the `xorBlockSlice` output equality. -/
private theorem ctrXor_tail_post {s : CtrXorState} {out : List UInt8} (hb : s.b = s.src.length / 16)
    (hrem : 0 < s.src.length - s.b * 16) (heq : s.src.length = s.dst.length)
    (hout :
      out =
        s.mid.take (s.b * 16) ++
          List.zipWith (· ^^^ ·) ((s.src'.drop (s.b * 16)).take (s.src.length - s.b * 16))
            (s.ks.take (s.src.length - s.b * 16)) ++
          s.mid.drop (s.b * 16 + (s.src.length - s.b * 16))) :
    out = aes256CtrSpec s.key s.iv s.src :=
  hout.trans (ctrXor_tail_finish s hb hrem heq)

mp prove aes256CtrXor by
  mp_vcgen
  all_goals try exact ⟨by omega, by simpa [Slice.len] using Slice.bounded _⟩
  all_goals
    try
      simp only [Nat.sub_zero, Nat.add_zero, eq_self, and_self, ↓reduceIte, Slice.toList_ofVector,
        Vector.length_toList] at *
      exact ⟨by omega, ctrXor_reborrow_len (by assumption)⟩
  mp_case obligation pre =>
    cases ctrXor_arith_facts src dst
    try have := Range.split_usize ‹_ = pref ++ _ :: suff›
    try
      simp_all [aes256CtrXor.Pre, Scalar.toNat_usize, aes256Expand.Pre, aes256EncryptBlock.Pre,
        incCtr128.Pre, xorBlockSlice.Pre, Slice.len, blockLen, maxMsgLen, maxCtrBlocks,
        decide_eq_true_eq, Nat.add_zero, Nat.sub_zero, length_aes256CtrBlocks, length_range_usize]
    try omega
  mp_case loop_entry.j => simp
  mp_case loop_step.j =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simpa [List.length_append, List.length_singleton] using copyBlock16_min_step (by omega) hinv
  mp_case loop_entry.b =>
    simpa [length_range_usize, aes256CtrBlocks, Slice.toVector] using copyBlock16_ctr_zero hinv
  mp_case loop_step.b.then =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [length_range_usize, decide_eq_true_eq, aes256CtrXor.Pre, Slice.len] at *
    rwa [show min 4096 (src.toList.length / 16) = min pref.length (src.toList.length / 16) by omega]
  mp_case loop_step.b.else =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [decide_eq_true_eq, List.length_append, List.length_singleton, aes256CtrXor.Pre,
      Slice.len, aes256Expand.Post, aes256EncryptBlock.Post, xorBlockSlice.Post, incCtr128.Post,
      Nat.sub_zero, Nat.add_zero, Slice.toList_toVector, Slice.toList_ofVector, eq_self, and_self,
      ↓reduceIte] at *
    rw [Nat.min_eq_left (by omega)] at hinv
    have hb : pref.length < src.toList.length / 16 := by omega
    exact
      ctrXor_block_pair
        ⟨key.toList, iv.toList, src.toList, _, dst.toList, _, _, pref.length, by assumption,
          Eq.trans (by assumption) hinv.2,
          h_aes256EncryptBlock.trans (by rw [h_aes256Expand, hinv.1])⟩
        hb (h_incCtr128.trans (congrArg (ctrBlockSpec · 1) hinv.1))
        (Eq.trans (by assumption) h_xorBlockSlice)
  mp_case
    loop_exit.b.else =>
    simp only [aes256CtrXor.Post, aes256CtrXor.Pre, Slice.len, length_range_usize,
      decide_eq_true_eq] at *
    exact ctrXor_exact_finish h_pre.1 h_pre.2 h_else hinv.2
  mp_case
    loop_exit.b.then =>
    simp only [aes256CtrXor.Post, aes256CtrXor.Pre, Slice.len, length_range_usize,
      decide_eq_true_eq, aes256Expand.Post, aes256EncryptBlock.Post, xorBlockSlice.Post,
      Nat.sub_zero, Nat.add_zero, Slice.toList_toVector, Slice.toList_ofVector, eq_self, and_self,
      ↓reduceIte] at *
    rw [show min 4096 (src.toList.length / 16) = src.toList.length / 16 by omega] at hinv
    have hrem : 0 < src.toList.length - src.toList.length / 16 * 16 := by omega
    exact
      ctrXor_tail_post (s :=
        ⟨key.toList, iv.toList, src.toList, _, dst.toList, _, _, src.toList.length / 16, by
          assumption, Eq.trans (by assumption) hinv.2,
          h_aes256EncryptBlock.trans (by rw [h_aes256Expand, hinv.1])⟩)
        rfl hrem h_pre.2 (Eq.trans (by assumption) h_xorBlockSlice)

end Millipede.Lib.Crypto.Aes

mp unit
