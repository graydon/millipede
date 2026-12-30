module

public import Millipede.Lib.Bytes
public import Millipede.Meta

/-!
# Constant-time FIPS 180-4 SHA-512

This module implements constant-time FIPS 180-4 SHA-512 with both a streaming interface
(`feedByte`, `feedSlice`, `feedZeros`, `feedBe64`, `hash3`) and the single-shot entry point
`sha512`, generic over a secrecy label `ℓ : Secrecy`.

## Theorem map

- Pure FIPS 180-4 specifications define the reference digest over `List Nat` and `List UInt8`.
- Streaming invariant lemmas (`sha512BufInv_step`, `sha512BufInv_foldl`, `sha512BufInv_pad`)
  connect byte-at-a-time absorption to block-level `sha512Blocks`.
- Verified constant-time `mp def`s (`compress`, `compressBlock`, `putDigest`, `feedByte`,
  `feedSlice`, `feedZeros`, `feedBe64`, `hash3`, `sha512`) are proved equal to `sha512Spec`.
-/

namespace Millipede.Lib.Crypto.Sha512

open Millipede Millipede.Lib
set_option mp.constantTime true

/-- Maximum supported message length in bytes for single-shot `sha512`, equal to 1 MiB. -/
@[expose]
public def maxLen : Nat :=
  1048576

/-- Maximum combined length in bytes for three-part `hash3`, equal to 1 GiB. -/
@[expose]
public def maxLen3 : Nat :=
  2 ^ 30

/-- SHA-512 block size in bytes, equal to 128 bytes or 1024 bits. -/
@[expose]
public def blockLen : Nat :=
  128

/-- SHA-512 digest size in bytes, equal to 64 bytes or 512 bits. -/
@[expose]
public def hashLen : Nat :=
  64

/-- Number of compression rounds per block. -/
@[expose]
public def roundCount : Nat :=
  80

/-- FIPS 180-4 SHA-512 initial hash value `H^(0)`. -/
@[expose]
public def iv512 : List Nat :=
  [0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
    0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]

/-- FIPS 180-4 SHA-512 round constants `K_0 .. K_79`. -/
@[expose]
public def k512 : List Nat :=
  [0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
    0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
    0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
    0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
    0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
    0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
    0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
    0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
    0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
    0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
    0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
    0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
    0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
    0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
    0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
    0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
    0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
    0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
    0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]

/-- Compiled round constant array `K_0 .. K_79`. -/
mp table kTab : Arr UInt64 roundCount := Arr.ofFn fun i => (k512.getD i 0).toUInt64

/-! ## Pure FIPS 180-4 Specification -/

/-- Wrapping 64-bit natural addition. -/
@[expose]
public def add64 (a b : Nat) : Nat :=
  (a + b) % 2 ^ 64

/-- Right rotation of a 64-bit natural word by `k` bits. -/
@[expose]
public def rotr64 (x k : Nat) : Nat :=
  (x % 2 ^ 64) / 2 ^ k + ((x % 2 ^ 64) % 2 ^ k) * 2 ^ (64 - k)

/-- Bitwise complement on 64-bit naturals. -/
@[expose]
public def not64 (x : Nat) : Nat :=
  2 ^ 64 - 1 - x % 2 ^ 64

/-- SHA-512 choice function `Ch(x, y, z)`. -/
@[expose]
public def ch64 (x y z : Nat) : Nat :=
  (x &&& y) ^^^ (not64 x &&& z)

/-- SHA-512 majority function `Maj(x, y, z)`. -/
@[expose]
public def maj64 (x y z : Nat) : Nat :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- SHA-512 upper-case `Σ_0(x)`. -/
@[expose]
public def bigSigma0 (x : Nat) : Nat :=
  rotr64 x 28 ^^^ rotr64 x 34 ^^^ rotr64 x 39

/-- SHA-512 upper-case `Σ_1(x)`. -/
@[expose]
public def bigSigma1 (x : Nat) : Nat :=
  rotr64 x 14 ^^^ rotr64 x 18 ^^^ rotr64 x 41

/-- SHA-512 lower-case `σ_0(x)`. -/
@[expose]
public def smallSigma0 (x : Nat) : Nat :=
  rotr64 x 1 ^^^ rotr64 x 8 ^^^ (x % 2 ^ 64) / 2 ^ 7

/-- SHA-512 lower-case `σ_1(x)`. -/
@[expose]
public def smallSigma1 (x : Nat) : Nat :=
  rotr64 x 19 ^^^ rotr64 x 61 ^^^ (x % 2 ^ 64) / 2 ^ 6

/-- Decode a big-endian byte list into a natural number. -/
@[expose]
public def beNum : List Nat → Nat
  | [] => 0
  | b :: rest => b * 256 ^ rest.length + beNum rest

/-- Encode a natural number into `k` big-endian bytes. -/
@[expose]
public def beBytes : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, v => (v / 256 ^ k % 256) :: beBytes k v

/-- Decode `k` big-endian 64-bit words from `bs`. -/
@[expose]
public def beWords8N : Nat → List Nat → List Nat
  | 0, _ => []
  | k + 1, bs => beNum (bs.take 8) :: beWords8N k (bs.drop 8)

/-- Decode big-endian 64-bit words from a byte list. -/
@[expose]
public def beWords8 (bs : List Nat) : List Nat :=
  beWords8N (bs.length / 8) bs

/-- Serialize a list of 64-bit words into big-endian bytes. -/
@[expose]
public def serializeBE8 (ws : List Nat) : List Nat :=
  (ws.map (beBytes 8)).flatten

/-- Read word `i` of a schedule list, defaulting to `0`. -/
@[expose]
public def word64 (w : List Nat) (i : Nat) : Nat :=
  w.getD i 0

/-- Natural-number view of a fixed-size `UInt64` vector. -/
@[expose]
public def nats64 {n : Nat} (v : Vector UInt64 n) : List Nat :=
  v.toList.map UInt64.toNat

/-- One message-schedule expansion step at index `t`. -/
@[expose]
public def scheduleStep (w : List Nat) (t : Nat) : List Nat :=
  let v :=
    add64 (add64 (add64 (word64 w (t - 16)) (smallSigma0 (word64 w (t - 15)))) (word64 w (t - 7)))
      (smallSigma1 (word64 w (t - 2)))
  w.set t v

/-- Run `n` schedule expansion steps starting at index `t`. -/
@[expose]
public def scheduleGo (t : Nat) : Nat → List Nat → List Nat
  | 0, w => w
  | n + 1, w => scheduleGo (t + 1) n (scheduleStep w t)

/-- Expand 16 message words into the 80-word SHA-512 schedule. -/
@[expose]
public def sha512Schedule (w16 : List Nat) : List Nat :=
  scheduleGo 16 64 (w16 ++ List.replicate 64 0)

/-- Execute one SHA-512 compression round on an 8-word state list. -/
@[expose]
public def sha512Round (st : List Nat) (wt kt : Nat) : List Nat :=
  let a := st.getD 0 0
  let b := st.getD 1 0
  let c := st.getD 2 0
  let d := st.getD 3 0
  let e := st.getD 4 0
  let f := st.getD 5 0
  let g := st.getD 6 0
  let h := st.getD 7 0
  let t1 := add64 (add64 (add64 (add64 h (bigSigma1 e)) (ch64 e f g)) kt) wt
  let t2 := add64 (bigSigma0 a) (maj64 a b c)
  [add64 t1 t2, a, b, c, add64 d t1, e, f, g]

/-- Execute `n` SHA-512 compression rounds using schedule `w`. -/
@[expose]
public def sha512Rounds (w : List Nat) : Nat → List Nat → List Nat
  | 0, st => st
  | n + 1, st => sha512Round (sha512Rounds w n st) (word64 w n) (k512.getD n 0)

/-- Compress one 16-word message block into hash state `h`. -/
@[expose]
public def sha512Compress (h : List Nat) (m16 : List Nat) : List Nat :=
  List.zipWith add64 h (sha512Rounds (sha512Schedule m16) 80 h)

/-- Number of zero padding bytes needed for a message of length `n`. -/
@[expose]
public def sha512PadZeros (n : Nat) : Nat :=
  (128 - (n + 17) % 128) % 128

/-- FIPS 180-4 SHA-512 padding of `msg`. -/
@[expose]
public def sha512Pad (msg : List Nat) : List Nat :=
  msg ++ [0x80] ++ List.replicate (sha512PadZeros msg.length) 0 ++ beBytes 16 (8 * msg.length)

/-- Compress `n` consecutive 128-byte blocks of `bs` into state `h`. -/
@[expose]
public def sha512Blocks : Nat → List Nat → List Nat → List Nat
  | 0, _, h => h
  | n + 1, bs, h => sha512Blocks n (bs.drop 128) (sha512Compress h (beWords8 (bs.take 128)))

/-- Reference FIPS 180-4 SHA-512 hash over byte-valued `Nat` lists. -/
@[expose]
public def sha512Spec (msg : List Nat) : List Nat :=
  let padded := sha512Pad msg
  serializeBE8 (sha512Blocks (padded.length / 128) padded iv512)

/-- Reference FIPS 180-4 SHA-512 hash over `UInt8` byte lists. -/
@[expose]
public def sha512BytesSpec (msg : List UInt8) : List UInt8 :=
  (sha512Spec (msg.map UInt8.toNat)).map UInt8.ofNat

/-- Pure streaming SHA-512 state holding the 8 chaining words, pending 128-byte block buffer, and
fill position. This is data. -/
public structure StreamState where
  /-- Eight 64-bit chaining words as natural numbers. -/
  state : List Nat
  /-- Pending 128-byte input block as byte-valued naturals. -/
  block : List Nat
  /-- Number of buffered bytes currently in `block`, strictly below 128. -/
  pos : Nat

/-- Pure streaming byte-step of SHA-512 over `StreamState`. -/
@[expose]
public def sha512Step (st : StreamState) (b : Nat) : StreamState :=
  let blk' := st.block.set st.pos b
  if st.pos + 1 == 128 then ⟨sha512Compress st.state (beWords8 blk'), blk', 0⟩
  else ⟨st.state, blk', st.pos + 1⟩

/-- Proof-only evidence that streaming SHA-512 state `st` matches absorbed prefix `acc`. -/
public structure sha512BufInv (acc : List Nat) (st : StreamState) : Prop where
  /-- Current buffer write position is strictly below one block. -/
  posLt : st.pos < 128
  /-- Pending block buffer has length 128. -/
  blockLen : st.block.length = 128
  /-- Buffer position matches `acc.length % 128`. -/
  posMod : st.pos = acc.length % 128
  /-- Running hash state equals `sha512Blocks` over all full blocks of `acc`. -/
  stateEq : st.state = sha512Blocks (acc.length / 128) acc iv512
  /-- Filled prefix of `st.block` equals the trailing bytes of `acc`. -/
  tailEq : st.block.take st.pos = acc.drop (acc.length - st.pos)

/-- Byte list view of a byte slice. -/
@[expose]
public def bytes8 (s : Slice UInt8) : List Nat :=
  s.toList.map UInt8.toNat

/-- Byte list view of a fixed-size byte array. -/
@[expose]
public def bytes8Arr {n : Nat} (a : Vector UInt8 n) : List Nat :=
  a.toList.map UInt8.toNat

/-! ## Pure Arithmetic, Schedule, and Streaming Lemmas -/

/-- Wrapping `UInt64` addition matches `add64`. -/
public theorem toNat_add64 (x y : UInt64) : (x +% y).toNat = add64 x.toNat y.toNat := by
  simp [add64, UInt64.toNat_add]

/-- Right shift of a `UInt64` by `< 64` bits matches division by `2^s`. -/
public theorem toNat_shr64 (x s : UInt64) (hs : s.toNat < 64) :
    (x >>> s).toNat = (x.toNat % 2 ^ 64) / 2 ^ s.toNat := by
  rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt x.toNat_lt]

/-- Bitwise shift-and-or rotation on naturals equals `rotr64`. -/
public theorem rotr64_eq (x n : Nat) (hx : x < 2 ^ 64) (hn0 : 0 < n) (hn : n < 64) :
    (x >>> n) ||| (x <<< (64 - n) % 2 ^ 64) = rotr64 x n := by
  have hdiv : x >>> n < 2 ^ (64 - n) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← Nat.pow_add,
      Nat.sub_add_cancel (by omega)]
    exact hx
  have hpow : 2 ^ 64 = 2 ^ n * 2 ^ (64 - n) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
  have hmod : x * 2 ^ (64 - n) % 2 ^ 64 = (x % 2 ^ n) * 2 ^ (64 - n) := by
    rw [hpow, Nat.mul_mod_mul_right]
  rw [Nat.shiftLeft_eq, Nat.or_comm, hmod, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hdiv,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.add_comm, rotr64, Nat.mod_eq_of_lt hx]

/-- `UInt64` right rotation matches `rotr64`. -/
public theorem toNat_rotr64 (x n : UInt64) (hn0 : 0 < n.toNat) (hn : n.toNat < 64) :
    ((x >>> n) ||| (x <<< (64 - n))).toNat = rotr64 x.toNat n.toNat := by
  have hle : n ≤ (64 : UInt64) := by
    rw [UInt64.le_iff_toNat_le]
    simp
    omega
  have hsub : (64 - n).toNat = 64 - n.toNat := UInt64.toNat_sub_of_le _ _ hle
  rw [UInt64.toNat_or, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft, hsub,
    show n.toNat % 64 = n.toNat from Nat.mod_eq_of_lt hn,
    show (64 - n.toNat) % 64 = 64 - n.toNat from Nat.mod_eq_of_lt (by omega)]
  exact rotr64_eq x.toNat n.toNat x.toNat_lt hn0 hn

private theorem list_getElem_eq_getD (l : List Nat) (q : Nat) (hq : q < l.length) :
    l[q] = l.getD q 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]

/-- `scheduleGo` steps one more index at the end of its run. -/
public theorem scheduleGo_succ (t n : Nat) (w : List Nat) :
    scheduleGo t (n + 1) w = scheduleStep (scheduleGo t n w) (t + n) := by
  induction n generalizing t w with
  | zero => simp [scheduleGo]
  | succ n ih =>
    rw [scheduleGo, ih (t + 1) (scheduleStep w t)]
    simp [scheduleGo, Nat.add_assoc, Nat.add_comm 1 n]

private theorem getD_list_set (l : List Nat) (i v q : Nat) :
    (l.set i v).getD q 0 = if q = i ∧ i < l.length then v else l.getD q 0 := by
  by_cases hq : q = i
  · subst hq
    by_cases hlen : q < l.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hlen]
      simp [hlen]
    · have hge : (l.set q v).length ≤ q := by
        simp
        omega
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge,
        List.getElem?_eq_none (by omega)]
      simp [hlen]
  · simp [hq, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hq)]

/-- Proof-only evidence that two 80-word schedule buffers agree on indices below `t`. -/
private structure SchedPrefixEq (u v : List Nat) (t : Nat) : Prop where
  /-- Prefix length covers at least the initial 16 block words. -/
  ge16 : 16 ≤ t
  /-- Left schedule buffer has length 80. -/
  lenU : u.length = 80
  /-- Right schedule buffer has length 80. -/
  lenV : v.length = 80
  /-- Both buffers agree at every index below `t`. -/
  agree : ∀ j, j < t → word64 u j = word64 v j

private theorem scheduleStep_congr {u v : List Nat} {t : Nat} (ht80 : t < 80)
    (heq : SchedPrefixEq u v t) : SchedPrefixEq (scheduleStep u t) (scheduleStep v t) (t + 1) := by
  have ht := heq.ge16
  refine
    ⟨by omega, by simpa [scheduleStep] using heq.lenU, by simpa [scheduleStep] using heq.lenV, ?_⟩
  intro j hj
  simp only [scheduleStep, word64, getD_list_set, heq.lenU, heq.lenV, ht80, and_true]
  by_cases hjt : j = t
  · subst hjt
    simp only [↓reduceIte]
    have h16 := heq.agree _ (by omega : j - 16 < j)
    have h15 := heq.agree _ (by omega : j - 15 < j)
    have h7 := heq.agree _ (by omega : j - 7 < j)
    have h2 := heq.agree _ (by omega : j - 2 < j)
    simp only [word64] at h16 h15 h7 h2
    rw [h16, h15, h7, h2]
  · simp only [hjt, ↓reduceIte]
    exact heq.agree j (by omega)

private theorem scheduleGo_congr (n t : Nat) (htn : t + n = 80) {u v : List Nat}
    (heq : SchedPrefixEq u v t) : scheduleGo t n u = scheduleGo t n v := by
  induction n generalizing t u v with
  | zero =>
    apply List.ext_getElem (by simp [scheduleGo, heq.lenU, heq.lenV])
    intro j hj _
    have hlen : j < u.length := by simpa [scheduleGo] using hj
    have hlenv : j < v.length := by
      have hu := heq.lenU
      have hv := heq.lenV
      omega
    have h :=
      heq.agree j
        (by
          have hu := heq.lenU
          omega)
    simp only [word64, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen,
      List.getElem?_eq_getElem hlenv, Option.getD_some] at h
    simp only [scheduleGo]
    exact h
  | succ n ih => exact ih (t + 1) (by omega) (scheduleStep_congr (by omega) heq)

/-- Running `scheduleGo 16 64` on any 80-word buffer equals `sha512Schedule` of its 16-word prefix. -/
public theorem scheduleGo_eq_sha512Schedule (w : List Nat) (hw : w.length = 80) :
    scheduleGo 16 64 w = sha512Schedule (w.take 16) := by
  dsimp only [sha512Schedule]
  refine scheduleGo_congr 64 16 (by decide) ⟨by decide, hw, by simp [hw], ?_⟩
  intro j hj
  have hjlt : j < (w.take 16).length := by
    simp [hw]
    omega
  rw [word64, word64, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hjlt, List.getElem?_take_of_lt hj]

/-- Updating a `UInt64` vector updates its `nats64` list at the same index. -/
@[simp]
public theorem nats64_set {n : Nat} (v : Vector UInt64 n) (i : Nat) (x : UInt64) (h : i < n) :
    nats64 (v.set i x h) = (nats64 v).set i x.toNat := by
  simp [nats64, Vector.toList_set, List.map_set]

/-- Reading index `i` of a `UInt64` vector matches `word64 (nats64 v) i`. -/
public theorem toNat64_getElem {n : Nat} (v : Vector UInt64 n) (i : Nat) (h : i < n) :
    v[i].toNat = word64 (nats64 v) i := by simp [nats64, word64, List.getD_eq_getElem?_getD, h]

/-- Unfolding `nats64` on an 8-word vector into an explicit 8-element list. -/
public theorem nats64_eight (h : Vector UInt64 8) :
    nats64 h =
      [h[0].toNat, h[1].toNat, h[2].toNat, h[3].toNat, h[4].toNat, h[5].toNat, h[6].toNat,
        h[7].toNat] := by
  apply List.ext_getElem (by simp [nats64])
  intro j h1 _
  simp only [nats64, List.length_map, Vector.length_toList] at h1
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j
  all_goals
    first
    | omega
    | simp [nats64]

/-- Pointwise wrapping addition of `UInt64` vectors corresponds to `List.zipWith add64`. -/
public theorem nats64_eq_zipWith {n : Nat} {b s t : Vector UInt64 n}
    (h : ∀ j (hj : j < n), b[j] = s[j] + t[j]) :
    nats64 b = List.zipWith add64 (nats64 s) (nats64 t) := by
  apply List.ext_getElem (by simp [nats64])
  intro j h1 _
  simp only [nats64, List.length_map, Vector.length_toList] at h1
  simp [nats64, h j h1, add64]

/-- Entry `i` of compiled round constant table `kTab` matches `k512.getD i 0`. -/
public theorem kTab_toNat (i : Nat) (hi : i < roundCount) : kTab[i].toNat = k512.getD i 0 := by
  have hk : k512.getD i 0 < 2 ^ 64 := by
    revert i hi
    decide
  rw [kTab.get i hi]
  exact UInt64.toNat_ofNat_of_lt' hk

/-- Big-endian shift-and-or decoding of 8 bytes into a `UInt64` matches `beNum`. -/
public theorem toNat_be64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((((((((b0.toUInt64 <<< 8 ||| b1.toUInt64) <<< 8 ||| b2.toUInt64) <<< 8 ||| b3.toUInt64) <<<
                        8 |||
                      b4.toUInt64) <<<
                    8 |||
                  b5.toUInt64) <<<
                8 |||
              b6.toUInt64) <<<
            8) |||
          b7.toUInt64).toNat =
      beNum [b0.toNat, b1.toNat, b2.toNat, b3.toNat, b4.toNat, b5.toNat, b6.toNat, b7.toNat] := by
  have step :
    ∀ {acc : UInt64} {n k : Nat} (b : UInt8),
      acc.toNat = n ∧ n < 2 ^ k →
        k ≤ 56 →
        (acc <<< 8 ||| b.toUInt64).toNat = n * 256 + b.toNat ∧ n * 256 + b.toNat < 2 ^ (k + 8) :=
    fun {acc n k} b ⟨heq, hlt⟩ hk => by
    have hpow : 2 ^ k ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hk
    have hs : (acc <<< 8).toNat = acc.toNat <<< 8 := by
      rw [UInt64.toNat_shiftLeft, show (8 : UInt64).toNat % 64 = 8 from rfl, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    have hval : (acc <<< 8 ||| b.toUInt64).toNat = n * 256 + b.toNat := by
      rw [UInt64.toNat_or, hs, UInt8.toNat_toUInt64, ← Nat.shiftLeft_add_eq_or_of_lt b.toNat_lt,
        Nat.shiftLeft_eq, heq]
    have hlt2 : n * 256 + b.toNat < 2 ^ (k + 8) := by
      have hb := b.toNat_lt
      rw [Nat.pow_add]
      omega
    exact ⟨hval, hlt2⟩
  have h0 : b0.toUInt64.toNat = b0.toNat ∧ b0.toNat < 2 ^ 8 :=
    ⟨UInt8.toNat_toUInt64 b0, b0.toNat_lt⟩
  have h7 :=
    (step b7
        (step b6
          (step b5
            (step b4 (step b3 (step b2 (step b1 h0 (by decide)) (by decide)) (by decide))
              (by decide))
            (by decide))
          (by decide))
        (by decide)).1
  rw [h7]
  simp [beNum]
  omega

/-- Length of `beBytes k v` is `k`. -/
@[simp]
public theorem length_beBytes (k v : Nat) : (beBytes k v).length = k := by
  induction k <;> simp [beBytes, *]

/-- Length of `serializeBE8 ws` is `8 * ws.length`. -/
@[simp]
public theorem length_serializeBE8 (ws : List Nat) : (serializeBE8 ws).length = 8 * ws.length := by
  induction ws with
  | nil => simp [serializeBE8]
  | cons _ _
    ih =>
    rw [serializeBE8, List.map_cons, List.flatten_cons, List.length_append, length_beBytes, ←
      serializeBE8, ih]
    simp [Nat.mul_succ]
    omega

/-- Byte `i` of `beBytes k v`. -/
public theorem getD_beBytes (k v i : Nat) :
    (beBytes k v).getD i 0 = if i < k then v / 256 ^ (k - 1 - i) % 256 else 0 := by
  induction k generalizing i with
  | zero => simp [beBytes]
  | succ k ih =>
    cases i with
    | zero => simp [beBytes]
    | succ i =>
      rw [beBytes, List.getD_cons_succ, ih]
      simp [show k - (i + 1) = k - 1 - i by omega]

/-- Byte `q` of `serializeBE8 ws`. -/
public theorem getD_serializeBE8 (ws : List Nat) (q : Nat) :
    (serializeBE8 ws).getD q 0 =
      if q < 8 * ws.length then ws.getD (q / 8) 0 / 256 ^ (7 - q % 8) % 256 else 0 := by
  induction ws generalizing q with
  | nil => simp [serializeBE8]
  | cons x xs
    ih =>
    rw [serializeBE8, List.map_cons, List.flatten_cons, List.getD_eq_getElem?_getD]
    by_cases hq : q < 8
    · rw [List.getElem?_append_left (by simp [length_beBytes, hq]), ← List.getD_eq_getElem?_getD,
        getD_beBytes, ite_eq_left hq]
      have hdiv : q / 8 = 0 := Nat.div_eq_of_lt hq
      have hmod : q % 8 = q := Nat.mod_eq_of_lt hq
      have hqlt : q < 8 * (x :: xs).length := by
        simp
        omega
      rw [ite_eq_left hqlt]
      simp [hdiv, hmod]
    · have hge8 : (beBytes 8 x).length ≤ q := by
        simp [length_beBytes]
        omega
      rw [List.getElem?_append_right hge8, length_beBytes, ← serializeBE8, ←
        List.getD_eq_getElem?_getD, ih]
      have hdm1 := Nat.div_add_mod q 8
      have hdm2 := Nat.div_add_mod (q - 8) 8
      have hm1 := Nat.mod_lt q (by decide : 0 < 8)
      have hm2 := Nat.mod_lt (q - 8) (by decide : 0 < 8)
      by_cases hlen : q - 8 < 8 * xs.length
      · have hqlt : q < 8 * (x :: xs).length := by
          simp
          omega
        rw [ite_eq_left hlen, ite_eq_left hqlt, show q / 8 = (q - 8) / 8 + 1 by omega,
          show q % 8 = (q - 8) % 8 by omega]
        simp
      · have hqnlt : ¬q < 8 * (x :: xs).length := by
          simp
          omega
        rw [ite_eq_right hlen, ite_eq_right hqnlt]

/-- Length of `beWords8N k bs` is `k`. -/
public theorem length_beWords8N (k : Nat) (bs : List Nat) : (beWords8N k bs).length = k := by
  induction k generalizing bs <;> simp [beWords8N, *]

/-- Word `j` of `beWords8N k bs`. -/
public theorem getD_beWords8N (k : Nat) (bs : List Nat) (j : Nat) (hj : j < k) :
    (beWords8N k bs).getD j 0 = beNum ((bs.drop (8 * j)).take 8) := by
  induction k generalizing bs j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => simp [beWords8N]
    | succ j =>
      rw [beWords8N, List.getD_cons_succ, ih _ _ (by omega), List.drop_drop,
        show 8 + 8 * j = 8 * (j + 1) by omega]

private theorem take_8_eq (l : List Nat) (off : Nat) (h : off + 8 ≤ l.length) :
    (l.drop off).take 8 =
      [l.getD off 0, l.getD (off + 1) 0, l.getD (off + 2) 0, l.getD (off + 3) 0, l.getD (off + 4) 0,
        l.getD (off + 5) 0, l.getD (off + 6) 0, l.getD (off + 7) 0] := by
  have step :
    ∀ (n : Nat) (xs : List Nat),
      n ≤ xs.length → xs.take n = List.ofFn (fun i : Fin n => xs.getD i.1 0) :=
    fun n => by
    induction n with
    | zero =>
      intro _ _
      simp
    | succ n ih =>
      intro xs hx
      cases xs with
      | nil => simp at hx
      | cons x
        xs =>
        have hxs : n ≤ xs.length := by
          simp at hx
          omega
        simp [List.take_succ_cons, List.ofFn_succ, ih xs hxs]
  have h8 : 8 ≤ (l.drop off).length := by
    simp
    omega
  have hm := step 8 (l.drop off) h8
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, List.getD_eq_getElem?_getD,
    List.getElem?_drop] at hm
  exact hm

/-- Word `j` of `beWords8 bs` on a 128-byte block equals `beNum` of its 8 bytes. -/
public theorem getD_beWords8 (bs : List Nat) (hbs : bs.length = 128) (j : Nat) (hj : j < 16) :
    (beWords8 bs).getD j 0 =
      beNum
        [bs.getD (8 * j) 0, bs.getD (8 * j + 1) 0, bs.getD (8 * j + 2) 0, bs.getD (8 * j + 3) 0,
          bs.getD (8 * j + 4) 0, bs.getD (8 * j + 5) 0, bs.getD (8 * j + 6) 0,
          bs.getD (8 * j + 7) 0] := by
  rw [beWords8, hbs, show 128 / 8 = 16 from rfl, getD_beWords8N 16 bs j hj,
    take_8_eq bs (8 * j) (by omega)]

/-- Processing `k + 1` blocks processes `k` blocks then compresses block `k`. -/
public theorem sha512Blocks_succ (k : Nat) (d h : List Nat) (h128 : 128 * (k + 1) ≤ d.length) :
    sha512Blocks (k + 1) d h =
      sha512Compress (sha512Blocks k d h) (beWords8 ((d.drop (128 * k)).take 128)) := by
  induction k generalizing d h with
  | zero => simp [sha512Blocks]
  | succ k
    ih =>
    have hdrop : 128 * (k + 1) ≤ (d.drop 128).length := by
      simp
      omega
    rw [show
        sha512Blocks (k + 1 + 1) d h =
          sha512Blocks (k + 1) (d.drop 128) (sha512Compress h (beWords8 (d.take 128)))
        from rfl,
      ih (d.drop 128) _ hdrop, List.drop_drop, show 128 + 128 * k = 128 * (k + 1) by omega, ←
      sha512Blocks]

private theorem sha512Blocks_append (xs ys h : List Nat) {k : Nat} (hk : 128 * k ≤ xs.length) :
    sha512Blocks k (xs ++ ys) h = sha512Blocks k xs h := by
  induction k generalizing xs h with
  | zero => rfl
  | succ k ih =>
    have h128 : 128 ≤ xs.length := by omega
    have hdrop : 128 * k ≤ (xs.drop 128).length := by
      simp
      omega
    simp only [sha512Blocks, List.take_append_of_le_length h128, List.drop_append_of_le_length h128]
    exact ih (xs.drop 128) _ hdrop

/-- Length of `bytes8 s` equals `s.toList.length`. -/
@[simp]
public theorem length_bytes8 (s : Slice UInt8) : (bytes8 s).length = s.toList.length := by
  simp [bytes8]

/-- Length of `bytes8Arr a` equals `n`. -/
@[simp]
public theorem length_bytes8Arr {n : Nat} (a : Vector UInt8 n) : (bytes8Arr a).length = n := by
  simp [bytes8Arr]

/-- Updating a byte vector updates its `bytes8Arr` list at the same index. -/
@[simp]
public theorem bytes8Arr_set {n : Nat} (a : Vector UInt8 n) (i : Nat) (x : UInt8) (h : i < n) :
    bytes8Arr (a.set i x h) = (bytes8Arr a).set i x.toNat := by
  simp [bytes8Arr, Vector.toList_set, List.map_set]

/-- Reading index `i` of a byte slice matches `(bytes8 s).getD i 0`. -/
public theorem getD_bytes8 (s : Slice UInt8) (i : Nat) (h : i < s.toList.length) :
    (s.toVector[i]'(by simpa [Slice.len] using h)).toNat = (bytes8 s).getD i 0 := by
  simp only [bytes8, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h,
    Option.map_some, Option.getD_some,
    ← Vector.getElem_toList (by simpa [Slice.len, Slice.toList_toVector] using h),
    Slice.toList_toVector]

/-- Reading index `i` of a byte array matches `(bytes8Arr a).getD i 0`. -/
public theorem getD_bytes8Arr {n : Nat} (a : Vector UInt8 n) (i : Nat) (h : i < n) :
    a[i].toNat = (bytes8Arr a).getD i 0 := by simp [bytes8Arr, List.getD_eq_getElem?_getD, h]

/-- Converting a `bytes8Arr` equality to an elementwise `UInt8` list equality. -/
public theorem toList_eq_of_bytes8Arr_eq {n : Nat} {a : Vector UInt8 n} {l : List Nat}
    (h : bytes8Arr a = l) : a.toList = l.map UInt8.ofNat := by
  rw [← h]
  simp [bytes8Arr, Function.comp_def, UInt8.ofNat_toNat]

/-- Bitwise AND with `255` equals modulo `256`. -/
public theorem and_255_eq_mod (n : Nat) : n &&& 255 = n % 256 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod n 8

/-- `2^(8*k)` equals `256^k`. -/
public theorem pow_eight_eq (k : Nat) : 2 ^ (8 * k) = 256 ^ k := by rw [Nat.pow_mul]

/-- Extracting byte at shift `s` from a `UInt64` matches division by `2^s` modulo `256`. -/
public theorem toNat_u64Byte (w s : UInt64) (hs : s.toNat < 64) :
    ((w >>> s &&& 255).toUInt8).toNat = w.toNat / 2 ^ s.toNat % 256 := by
  rw [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hs,
    Nat.shiftRight_eq_div_pow, show (255 : UInt64).toNat = 255 from rfl, and_255_eq_mod,
    Nat.mod_mod]

private theorem replicate_append {α : Type _} (a b : Nat) (x : α) :
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp
  | succ a ih => simp [List.replicate_succ, ih, Nat.succ_add]

private theorem beBytes_16_eq (v : Nat) (hv : v < 2 ^ 64) :
    beBytes 16 v = List.replicate 8 0 ++ beBytes 8 v := by
  have hdiv : ∀ k m, v < 256 ^ m → beBytes (k + m) v = List.replicate k 0 ++ beBytes m v :=
    fun k m hlt => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_add, beBytes, List.replicate_succ, List.cons_append, ih,
        Nat.div_eq_of_lt
          (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))),
        Nat.zero_mod]
  simpa using hdiv 8 8 (by simpa [pow_eight_eq] using hv)

private theorem sha512PadZeros_eq (n : Nat) : (240 - (n + 1) % 128) % 128 = sha512PadZeros n := by
  dsimp only [sha512PadZeros]
  have hm := Nat.div_add_mod (n + 1) 128
  have hlt := Nat.mod_lt (n + 1) (by decide : 0 < 128)
  by_cases hc : (n + 1) % 128 < 112
  · have h17 : (n + 17) % 128 = (n + 1) % 128 + 16 := by
      rw [show n + 17 = 128 * ((n + 1) / 128) + ((n + 1) % 128 + 16) by omega, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega)]
    rw [h17, show 240 - (n + 1) % 128 = 128 + (112 - (n + 1) % 128) by omega, Nat.add_mod_left]
    congr 1
    omega
  · have h17 : (n + 17) % 128 = (n + 1) % 128 - 112 := by
      rw [show n + 17 = 128 * ((n + 1) / 128 + 1) + ((n + 1) % 128 - 112) by omega, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega)]
    rw [h17]
    congr 1
    omega

private theorem sha512BufInv_take (acc : List Nat) (st : StreamState) (b : Nat)
    (h : sha512BufInv acc st) :
    (st.block.set st.pos b).take (st.pos + 1) = (acc ++ [b]).drop (acc.length - st.pos) := by
  have hpos := h.posLt
  have hlen := h.blockLen
  have hple : st.pos ≤ acc.length := by
    rw [h.posMod]
    exact Nat.mod_le _ _
  have htake_len :
    ((st.block.set st.pos b).take (st.pos + 1)).length =
      ((acc ++ [b]).drop (acc.length - st.pos)).length := by
    simp [hlen]
    omega
  refine List.ext_getElem htake_len fun i hi _ => ?_
  have hip1 : i < st.pos + 1 := by
    simp [hlen] at hi
    omega
  rw [List.getElem_take]
  simp only [List.getElem_set]
  by_cases hip : i = st.pos
  · have hidx : acc.length - st.pos + st.pos = acc.length := Nat.sub_add_cancel hple
    simp only [hip, ↓reduceIte, List.getElem_drop, hidx, List.getElem_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem_cons_zero]
  · rw [ite_eq_right (fun heq => hip heq.symm), List.getElem_drop,
      List.getElem_append_left (by omega)]
    have hi_blk : (st.block.take st.pos)[i]? = (acc.drop (acc.length - st.pos))[i]? :=
      congrArg (·[i]?) h.tailEq
    have hi_take : i < (st.block.take st.pos).length := by
      simp [hlen]
      omega
    have hi_drop : i < (acc.drop (acc.length - st.pos)).length := by
      simp
      omega
    have hb1 : (st.block.take st.pos)[i]? = some st.block[i] := by
      rw [List.getElem?_eq_getElem hi_take, List.getElem_take]
    have hb2 : (acc.drop (acc.length - st.pos))[i]? = some acc[acc.length - st.pos + i] := by
      rw [List.getElem?_eq_getElem hi_drop, List.getElem_drop]
    rw [hb1, hb2, Option.some.injEq] at hi_blk
    exact hi_blk

private theorem sha512BufInv_step (acc : List Nat) (st : StreamState) (b : Nat)
    (h : sha512BufInv acc st) : sha512BufInv (acc ++ [b]) (sha512Step st b) := by
  have htake := sha512BufInv_take acc st b h
  have hpos := h.posLt
  have hlen := h.blockLen
  have hmod := h.posMod
  have hhv := h.stateEq
  dsimp only [sha512Step]
  by_cases h128 : st.pos + 1 = 128
  · rw [ite_eq_left (by simp [h128])]
    have hmod' : (0 : Nat) = (acc ++ [b]).length % 128 := by
      simp
      omega
    refine ⟨show (0 : Nat) < 128 by decide, by simp [hlen], hmod', ?_, by simp⟩
    have hdiv : (acc ++ [b]).length / 128 = acc.length / 128 + 1 := by
      simp
      omega
    have hfull :
      ((acc ++ [b]).drop (128 * (acc.length / 128))).take 128 = st.block.set st.pos b := by
      have hq : acc.length - st.pos = 128 * (acc.length / 128) := by omega
      have hlen' : (st.block.set st.pos b).length = 128 := by simp [hlen]
      have htake128 : (st.block.set st.pos b).take 128 = st.block.set st.pos b :=
        List.take_of_length_le (by omega)
      rw [← hq, ← htake, h128, htake128, htake128]
    have h128le : 128 * (acc.length / 128 + 1) ≤ (acc ++ [b]).length := by
      simp
      omega
    rw [hdiv, sha512Blocks_succ _ _ _ h128le, sha512Blocks_append acc [b] iv512 (by omega), ← hhv,
      hfull]
  · have hne : ¬(st.pos + 1 == 128) = true := by
      simp only [beq_iff_eq]
      omega
    rw [ite_eq_right hne]
    have hmod' : st.pos + 1 = (acc ++ [b]).length % 128 := by
      simp
      omega
    refine ⟨show st.pos + 1 < 128 by omega, by simp [hlen], hmod', ?_, ?_⟩
    · have hdiv : (acc ++ [b]).length / 128 = acc.length / 128 := by
        simp
        omega
      rw [hdiv, sha512Blocks_append acc [b] iv512 (by omega), ← hhv]
    · have hsublen : (acc ++ [b]).length - (st.pos + 1) = acc.length - st.pos := by simp
      rw [hsublen]
      exact htake

/-- Absorbing a byte list preserves `sha512BufInv`. -/
public theorem sha512BufInv_foldl (xs acc : List Nat) (st : StreamState) (h : sha512BufInv acc st) :
    sha512BufInv (acc ++ xs) (xs.foldl sha512Step st) := by
  induction xs generalizing acc st with
  | nil => simpa using h
  | cons x xs ih =>
    simpa [List.append_assoc] using ih (acc ++ [x]) (sha512Step st x) (sha512BufInv_step acc st x h)

/-- Folding `sha512Step` over `sha512Pad msg` from `iv512` yields `sha512Blocks` of `sha512Pad msg`. -/
public theorem sha512BufInv_pad (msg blk0 : List Nat) (hblk0 : blk0.length = 128) :
    ((sha512Pad msg).foldl sha512Step ⟨iv512, blk0, 0⟩).state =
      sha512Blocks ((sha512Pad msg).length / 128) (sha512Pad msg) iv512 := by
  have h0 : sha512BufInv [] ⟨iv512, blk0, 0⟩ :=
    ⟨show (0 : Nat) < 128 by decide, hblk0, rfl, rfl, by simp⟩
  have h := sha512BufInv_foldl (sha512Pad msg) [] ⟨iv512, blk0, 0⟩ h0
  rw [List.nil_append] at h
  exact h.stateEq

private theorem bytes8Arr_set_getD {n : Nat} (a : Vector UInt8 n) (k q : Nat) (x : UInt8)
    (hk : k < n) :
    (bytes8Arr (a.set k x hk)).getD q 0 = if q = k then x.toNat else (bytes8Arr a).getD q 0 := by
  rw [bytes8Arr_set, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  by_cases hqc : q = k
  · subst hqc
    rw [List.getElem?_set_self (by simp [hk])]
    simp
  · simp [hqc, List.getElem?_set_ne (Ne.symm hqc)]

private theorem u64_mul8 (n : Nat) (hn : n < 8) : (8 * UInt64.ofNat n).toNat = 8 * n := by
  rw [UInt64.toNat_mul, UInt64.toNat_ofNat]
  simp
  omega

private theorem u64_sh56 (n : Nat) (hn : n < 8) :
    (56 - 8 * UInt64.ofNat n).toNat = 8 * (7 - n) := by
  have hle : 8 * UInt64.ofNat n ≤ (56 : UInt64) := by
    rw [UInt64.le_iff_toNat_le, u64_mul8 n hn]
    simp
    omega
  rw [UInt64.toNat_sub_of_le 56 _ hle, u64_mul8 n hn]
  simp
  omega

private theorem u64_and_255_lt (x : UInt64) : (x &&& 255).toNat < 256 := by
  rw [UInt64.toNat_and]
  exact Lib.and_255_lt _

private theorem min_range_of_le {n : Nat} {pref suff : List Nat} {i len : Nat}
    (hsplit : ({ lo := 0, hi := n } : Range usize).toList = pref ++ i :: suff) (hlen : len ≤ i) :
    min ({ lo := 0, hi := n } : Range usize).toList.length len = min pref.length len := by
  have := Range.split_usize hsplit
  rw [length_range_usize]
  omega

/-! ## Constant-Time Compression & Serialization -/

section

-- Secrecy label shared by the compiled constant-time SHA-512 operations.
variable {ℓ : Secrecy}

set_option mp.autoProve false in
-- Rotate 64-bit word `x` right by `r` bits (`1 ≤ r < 64`).
mp def inline mpRotr64 (x : Labeled ℓ UInt64) (r : UInt64) requires 0 < r ∧ r < 64 ensures
  result = rotr64 x r : Labeled ℓ UInt64 := (x >>> r) ||| (x <<< (64 - r))

mp prove mpRotr64 by
  mp_vcgen
  · have hpre := ‹mpRotr64.Pre x r›
    simp only [mpRotr64.Pre] at hpre
    simp only [mpRotr64.Post]
    exact toNat_rotr64 x r hpre.1 hpre.2
  all_goals
    simp only [mpRotr64.Pre, Scalar.toNat_u64, show (64 : UInt64).toNat = 64 from rfl] at *
    have hsub : (64 - r).toNat = 64 - r.toNat :=
      UInt64.toNat_sub_of_le 64 r
        (by
          rw [UInt64.le_iff_toNat_le]
          simp [show (64 : UInt64).toNat = 64 from rfl]
          omega)
    simp only [hsub] at *
    omega

set_option mp.autoProve false in
-- Expand the 16-word block prefix into all 80 message schedule words in place.
mp def expandSchedule (w : &mut Arr (Labeled ℓ UInt64) roundCount) ensures
  ∀ m,
    m.length = 16 →
      (∀ j, j < 16 → word64 (nats64 w) j = m.getD j 0) → nats64 w' = sha512Schedule m :
  Unit := do
  for t in 0...<64
      invariant pref _ => nats64 w' = scheduleGo 16 pref.length (nats64 w) do
    let s0 := mpRotr64 w[t + 1] 1 ^^^ mpRotr64 w[t + 1] 8 ^^^ (w[t + 1] >>> 7)
    let s1 := mpRotr64 w[t + 14] 19 ^^^ mpRotr64 w[t + 14] 61 ^^^ (w[t + 14] >>> 6)
    w[t + 16] := w[t] +% s0 +% w[t + 9] +% s1

mp prove expandSchedule by
  mp_vcgen
  mp_case loop_entry => rfl
  mp_case loop_step =>
    obtain ⟨ht, -⟩ := Range.split_eq hsplit
    simp only [Scalar.toNat_usize, Nat.zero_add] at ht
    simp only [mpRotr64.Post, List.length_append, List.length_singleton] at *
    subst ht
    rw [nats64_set, scheduleGo_succ, Nat.add_comm 16 pref.length]
    simp only [scheduleStep, word64, smallSigma0, smallSigma1]
    simp only [toNat_add64, UInt64.toNat_xor, fun x => toNat_shr64 x 7 (by decide),
      fun x => toNat_shr64 x 6 (by decide), toNat64_getElem, word64,
      show pref.length + 16 - 16 = pref.length by omega,
      show pref.length + 16 - 15 = pref.length + 1 by omega,
      show pref.length + 16 - 7 = pref.length + 9 by omega,
      show pref.length + 16 - 2 = pref.length + 14 by omega, show (1 : UInt64).toNat = 1 from rfl,
      show (8 : UInt64).toNat = 8 from rfl, show (19 : UInt64).toNat = 19 from rfl,
      show (61 : UInt64).toNat = 61 from rfl, *]
    rfl
  mp_case loop_exit =>
    simp only [expandSchedule.Post, length_range_usize] at *
    intro m hm hagree
    rw [hinv, scheduleGo_eq_sha512Schedule (nats64 w) (by simp [nats64]),
      show (nats64 w).take 16 = m
        by
        apply List.ext_getElem (by simp [nats64, hm])
        intro j h1 _
        simp only [List.length_take, nats64, List.length_map, Vector.length_toList] at h1
        rw [List.getElem_take,
          list_getElem_eq_getD _ j
            (by
              simp [nats64]
              omega),
          ← word64, hagree j (by omega), ← list_getElem_eq_getD _ j (by omega)]]
  all_goals
    first
    | exact ⟨by decide, by decide⟩
    | ( try have hlen := congrArg List.length ‹_ = _ ++ _ :: _›
        try obtain ⟨rfl, _⟩ := Range.split_eq ‹_ = _ ++ _ :: _›
        try dsimp only at *
        try
          simp only [Scalar.toNat_usize, Scalar.toNat_u64, Scalar.bound_usize, sizeMax,
            length_range_usize, List.length_append, List.length_cons,
            show (6 : UInt64).toNat = 6 from rfl, show (7 : UInt64).toNat = 7 from rfl] at *
        omega)

set_option mp.autoProve false in
-- Execute one SHA-512 compression round on the 8-word state `st`.
mp def inline compressRound (st : &mut Arr (Labeled ℓ UInt64) 8) (wt kt : Labeled ℓ UInt64) ensures
  nats64 st' = sha512Round (nats64 st) wt kt : Unit := do
  let a := st[0]
  let b := st[1]
  let c := st[2]
  let d := st[3]
  let e := st[4]
  let f := st[5]
  let g := st[6]
  let h := st[7]
  let s1 := mpRotr64 e 14 ^^^ mpRotr64 e 18 ^^^ mpRotr64 e 41
  let s0 := mpRotr64 a 28 ^^^ mpRotr64 a 34 ^^^ mpRotr64 a 39
  let t1 := h +% s1 +% ((e &&& f) ^^^ (~~~e &&& g)) +% kt +% wt
  let t2 := s0 +% ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
  st[0] := t1 +% t2
  st[1] := a
  st[2] := b
  st[3] := c
  st[4] := d +% t1
  st[5] := e
  st[6] := f
  st[7] := g

mp prove compressRound by
  mp_vcgen
  mp_case post =>
    simp only [compressRound.Post, mpRotr64.Post, nats64_set] at *
    rw [nats64_eight]
    simp [sha512Round, bigSigma1, bigSigma0, ch64, maj64, not64, -UInt64.toNat_add, toNat_add64,
      UInt64.toNat_xor, UInt64.toNat_and, UInt64.toNat_not, *]
  all_goals simp_all [mpRotr64.Pre]

set_option mp.autoProve false in
-- Compress the expanded 80-word schedule `w` into the 8-word hash state `h`.
public mp def compress (h : &mut Arr (Labeled ℓ UInt64) 8) (w : &Arr (Labeled ℓ UInt64) roundCount)
  (k : &Arr UInt64 roundCount) requires k = kTab ensures
  nats64 h' = List.zipWith add64 (nats64 h) (sha512Rounds (nats64 w) roundCount (nats64 h)) :
  Unit := do
  let mut st : Arr (Labeled ℓ UInt64) 8 := h
  for t in 0...<roundCount
      invariant pref _ => nats64 st' = sha512Rounds (nats64 w) pref.length (nats64 h) do
    compressRound (&mut st) w[t] k[t]
  for i in 0...<8
      invariant pref _ =>
      ∀ j (hj : j < 8), h'[j] = if j < pref.length then h[j] +% st[j] else h[j] do
    h[i] := h[i] +% st[i]

mp prove compress by
  mp_vcgen
  mp_case loop_entry.t => rfl
  mp_case loop_step.t =>
    obtain ⟨ht, _⟩ := Range.split_usize hsplit
    simp only [compressRound.Post, compress.Pre] at *
    first
    | ( exfalso
        omega)
    | ( rw [‹nats64 _ = sha512Round _ _ _›, hinv, List.length_append, List.length_singleton,
          sha512Rounds, toNat64_getElem, ‹k = kTab›]
        erw [kTab_toNat _
            (by
              dsimp [roundCount]
              omega)]
        rw [ht])
  mp_case loop_entry.i => simp
  mp_case loop_step.i =>
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    first
    | ( exfalso
        omega)
    | ( intro j hj
        have := hinv j hj
        have := hinv _ ‹_ < 8›
        simp only [Vector.getElem_set, List.length_append, List.length_singleton]
        grind)
  mp_case loop_exit =>
    simp only [compress.Post, roundCount, length_range_usize] at *
    rw [nats64_eq_zipWith fun j hj => by simpa [hj] using hinv j hj,
      ‹nats64 st' = sha512Rounds (nats64 w) 80 (nats64 h)›]
  mp_case pre => exact True.intro

set_option mp.autoProve false in
-- Decode 16 big-endian 64-bit words from a 128-byte block, expand the schedule, and compress into `h`.
public mp def compressBlock (h : &mut Arr (Labeled ℓ UInt64) 8)
  (blk : &Arr (Labeled ℓ UInt8) blockLen) (k : &Arr UInt64 roundCount) requires k = kTab ensures
  nats64 h' = sha512Compress (nats64 h) (beWords8 (bytes8Arr blk)) : Unit := do
  let mut w : Arr (Labeled ℓ UInt64) roundCount := Vector.replicate 80 0
  for j in 0...<16
      invariant pref _ =>
      ∀ q,
        q < pref.length →
          word64 (nats64 w') q =
            beNum
              [(bytes8Arr blk).getD (8 * q) 0, (bytes8Arr blk).getD (8 * q + 1) 0,
                (bytes8Arr blk).getD (8 * q + 2) 0, (bytes8Arr blk).getD (8 * q + 3) 0,
                (bytes8Arr blk).getD (8 * q + 4) 0, (bytes8Arr blk).getD (8 * q + 5) 0,
                (bytes8Arr blk).getD (8 * q + 6) 0, (bytes8Arr blk).getD (8 * q + 7) 0] do
    let b0 := blk[8 * j]
    let b1 := blk[8 * j + 1]
    let b2 := blk[8 * j + 2]
    let b3 := blk[8 * j + 3]
    let b4 := blk[8 * j + 4]
    let b5 := blk[8 * j + 5]
    let b6 := blk[8 * j + 6]
    let b7 := blk[8 * j + 7]
    w[j] :=
      (((((((b0.toUInt64 <<< 8 ||| b1.toUInt64) <<< 8 ||| b2.toUInt64) <<< 8 ||| b3.toUInt64) <<<
                      8 |||
                    b4.toUInt64) <<<
                  8 |||
                b5.toUInt64) <<<
              8 |||
            b6.toUInt64) <<<
          8) |||
        b7.toUInt64
  expandSchedule (&mut w)
  compress (&mut h) (&w) (&k)

mp prove compressBlock by
  mp_vcgen
  mp_case loop_entry =>
    simp only [List.length_nil] at *
    omega
  mp_case loop_step =>
    intro q hq
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton] at hq
    by_cases hqc : q = pref.length
    · subst hqc
      rw [word64, nats64_set, List.getD_eq_getElem?_getD,
        List.getElem?_set_self
          (by
            simp [nats64]
            omega),
        Option.getD_some, toNat_be64]
      simp [getD_bytes8Arr]
    · have h1 := hinv q (by omega)
      simp only [word64, List.getD_eq_getElem?_getD, nats64_set,
        List.getElem?_set_ne (Ne.symm hqc)] at *
      exact h1
  mp_case
    loop_exit =>
    simp only [compressBlock.Post, compress.Post, expandSchedule.Post, length_range_usize] at *
    rw [h_compress,
      h_expandSchedule _ (by simp [beWords8, length_beWords8N]) fun j hj =>
        (hinv j hj).trans (getD_beWords8 (bytes8Arr blk) (by simp) j hj).symm]
    rfl
  mp_case pre =>
    first
    | exact h_pre
    | trivial
  first
  | done
  |
    all_goals
      ( try obtain ⟨rfl, _⟩ := Range.split_usize hsplit
        try obtain ⟨rfl, _⟩ := Range.split_eq hsplit
        try
          simp only [compressBlock.Pre, Scalar.toNat_usize, Scalar.toNat_u64, Scalar.bound_usize,
            sizeMax, show (8 : UInt64).toNat = 8 from rfl] at *
        omega)

set_option mp.autoProve false in
-- Serialize the 8 hash words `h` into 64 big-endian bytes in `out`.
public mp def putDigest (h : &Arr (Labeled ℓ UInt64) 8)
  (out : &mut Arr (Labeled ℓ UInt8) hashLen) ensures bytes8Arr out' = serializeBE8 (nats64 h) :
  Unit := do
  for i in 0...<8
      invariant prefI _ =>
      ∀ q,
        q < 8 * prefI.length →
          (bytes8Arr out').getD q 0 = (nats64 h).getD (q / 8) 0 / 256 ^ (7 - q % 8) % 256 do
    let w := h[i]
    for j in 0...<8
        invariant prefJ _ =>
        ∀ q,
          q < 8 * i + prefJ.length →
            (bytes8Arr out').getD q 0 = (nats64 h).getD (q / 8) 0 / 256 ^ (7 - q % 8) % 256 do
      out[8 * i + j] := ((w >>> (56 - 8 * j.toUInt64)) &&& 255).toUInt8

private theorem putDigest_byte_eq (h : Vector UInt64 8) {i j : Nat} (hi : i < 8) (hj : j < 8) :
    ((h[i] >>> (56 - 8 * UInt64.ofNat j)) &&& 255).toUInt8.toNat =
      (nats64 h).getD ((8 * i + j) / 8) 0 / 256 ^ (7 - (8 * i + j) % 8) % 256 := by
  have hsub := u64_sh56 j hj
  have hdiv : (8 * i + j) / 8 = i := by
    rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (8 * i + j) % 8 = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have hshLt : (56 - 8 * UInt64.ofNat j).toNat < 64 := by
    rw [hsub]
    omega
  rw [toNat_u64Byte _ _ hshLt, hsub, pow_eight_eq, hdiv, hmod, toNat64_getElem, word64]

mp prove putDigest by
  mp_vcgen
  mp_case obligation =>
    try obtain ⟨rfl, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    try
      simp only [Scalar.toNat_usize, Scalar.toNat_u64, Scalar.bound_usize, Scalar.bound_u64,
        sizeMax, show (8 : UInt64).toNat = 8 from rfl, show (56 : UInt64).toNat = 56 from rfl] at *
    first
    | done
    | omega
    | ( exfalso
        exact ‹¬_ < 256› (u64_and_255_lt _))
    | ( exfalso
        have hof : (UInt64.ofNat prefJ.length).toNat = prefJ.length :=
          UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (by omega) (by decide : 8 < 2 ^ 64))
        have h8p := u64_mul8 prefJ.length (by omega)
        have hsh := u64_sh56 prefJ.length (by omega)
        try simp only [hof, h8p, hsh] at *
        omega)
  mp_case loop_entry.i => simp at *
  mp_case loop_entry.j =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [List.length_nil, Nat.add_zero] at *
    exact hinv _ (by omega)
  mp_case loop_step.j =>
    intro q hq
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton, Scalar.toNat_usize] at *
    rw [bytes8Arr_set_getD]
    by_cases hqc : q = 8 * i + prefJ.length
    · subst hqc
      simp only [↓reduceIte]
      exact putDigest_byte_eq h (by omega) (by omega)
    · rw [ite_eq_right hqc]
      exact hinv q (by omega)
  mp_case loop_exit.j =>
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    simp only [length_range_usize, List.length_append, List.length_singleton] at *
    intro q hq
    exact hinv q (by omega)
  mp_case loop_exit.i =>
    simp only [putDigest.Post, length_range_usize] at *
    apply List.ext_getElem (by simp [nats64])
    intro q h1 _
    simp only [length_bytes8Arr] at h1
    have hlt64 : q < 8 * (nats64 h).length := by
      simp [nats64]
      omega
    have hltSer : q < (serializeBE8 (nats64 h)).length := by
      simp [nats64]
      omega
    rw [list_getElem_eq_getD _ q (by simp [h1]), hinv q h1, list_getElem_eq_getD _ q hltSer,
      getD_serializeBE8, ite_eq_left hlt64]

/-! ## Constant-Time Streaming SHA-512 -/

set_option mp.autoProve false in
-- Absorb one byte `b` into the streaming SHA-512 state `(h, blk, pos)`.
public mp def feedByte (h : &mut Arr (Labeled ℓ UInt64) 8)
  (blk : &mut Arr (Labeled ℓ UInt8) blockLen) (pos : &mut usize) (k : &Arr UInt64 roundCount)
  (b : Labeled ℓ UInt8) requires pos < 128 ∧ k = kTab ensures
  pos' < 128 ∧
    StreamState.mk (nats64 h') (bytes8Arr blk') pos' = sha512Step ⟨nats64 h, bytes8Arr blk, pos⟩ b :
  Unit := do
  blk[pos] := b
  pos := pos + 1
  if pos == 128 then
    compressBlock (&mut h) (&blk) (&k)
    pos := 0

mp prove feedByte by
  mp_vcgen [compressBlock.spec]
  all_goals
    try
      dsimp only [feedByte.Pre, feedByte.Post, compressBlock.Pre, compressBlock.Post, blockLen] at *
  mp_case pre.Millipede.Lib.Crypto.Sha512.compressBlock.then => exact h_pre.2
  mp_case post.then =>
    dsimp only [sha512Step]
    simp only [beq_iff_eq] at h_then
    rw [ite_eq_left (by simp [h_then]), bytes8Arr_set]
    refine ⟨by decide, ?_⟩
    rw [h_compressBlock, bytes8Arr_set]
  mp_case post.else =>
    dsimp only [sha512Step]
    simp only [beq_iff_eq] at h_else
    rw [ite_eq_right
        (by
          simp only [beq_iff_eq]
          omega),
      bytes8Arr_set]
    refine ⟨by omega, ?_⟩
    rfl
  mp_case obligation =>
    exfalso
    have _ : (128 : Nat) < sizeMax := by decide
    first
    | omega
    | ( simp only [Scalar.toNat, Scalar.bound, id_eq, sizeMax] at *
        omega)

set_option mp.autoProve false in
-- Absorb a slice of bytes `s` into the streaming SHA-512 state `(h, blk, pos)`.
public mp def feedSlice (h : &mut Arr (Labeled ℓ UInt64) 8)
  (blk : &mut Arr (Labeled ℓ UInt8) blockLen) (pos : &mut usize) (k : &Arr UInt64 roundCount)
  (s : &[Labeled ℓ UInt8]) requires pos < 128 ∧ k = kTab ensures
  pos' < 128 ∧
    StreamState.mk (nats64 h') (bytes8Arr blk') pos' =
      (bytes8 s).foldl sha512Step ⟨nats64 h, bytes8Arr blk, pos⟩ :
  Unit := do
  for b in s
      invariant pref _ =>
      pos' < 128 ∧
        StreamState.mk (nats64 h') (bytes8Arr blk') pos' =
          ((bytes8 s).take pref.length).foldl sha512Step ⟨nats64 h, bytes8Arr blk, pos⟩ do
    feedByte (&mut h) (&mut blk) (&mut pos) (&k) b

mp prove feedSlice by
  mp_vcgen [feedByte.spec]
  all_goals
    try dsimp only [feedSlice.Pre, feedSlice.Post, feedByte.Pre, feedByte.Post, blockLen] at *
  mp_case loop_limit.b =>
    have := s.bounded
    have _ : sizeMax = 4294967295 := rfl
    simp only [Scalar.toNat, id_eq] at *
    omega
  mp_case loop_entry => exact ⟨h_pre.1, rfl⟩
  mp_case pre => exact ⟨hinv.1, h_pre.2⟩
  mp_case obligation.loop_step.b =>
    exfalso
    have := Range.split_usize hsplit
    omega
  mp_case loop_step =>
    have hsp := Range.split_usize hsplit
    refine ⟨h_feedByte.1, ?_⟩
    have hlen : pref.length < (bytes8 s).length := by
      rw [length_bytes8]
      omega
    rw [List.length_append, List.length_singleton, List.take_succ_eq_append_getElem hlen,
      List.foldl_append, List.foldl_cons, List.foldl_nil, ← hinv.2, h_feedByte.2]
    have hget : s.toVector[0 + b].toNat = (bytes8 s)[pref.length]'hlen := by
      simp only [bytes8, List.getElem_map, Nat.zero_add, hsp.1]
      rfl
    rw [hget]
  mp_case
    loop_exit =>
    rw [length_range_usize s.toList.length, ← length_bytes8 s,
      List.take_of_length_le (Nat.le_refl _)] at hinv
    exact hinv

set_option mp.autoProve false in
-- Absorb `n` zero padding bytes (`n ≤ 136`) into the streaming SHA-512 state `(h, blk, pos)`.
public mp def feedZeros (h : &mut Arr (Labeled ℓ UInt64) 8)
  (blk : &mut Arr (Labeled ℓ UInt8) blockLen) (pos : &mut usize) (k : &Arr UInt64 roundCount)
  (n : usize) requires pos < 128 ∧ k = kTab ∧ n ≤ 136 ensures
  pos' < 128 ∧
    StreamState.mk (nats64 h') (bytes8Arr blk') pos' =
      (List.replicate n 0).foldl sha512Step ⟨nats64 h, bytes8Arr blk, pos⟩ :
  Unit := do
  for _ in 0...<min n 136
      invariant pref _ =>
      pos' < 128 ∧
        StreamState.mk (nats64 h') (bytes8Arr blk') pos' =
          (List.replicate (min pref.length n) 0).foldl sha512Step ⟨nats64 h, bytes8Arr blk, pos⟩ do
    feedByte (&mut h) (&mut blk) (&mut pos) (&k) 0

mp prove feedZeros by
  mp_vcgen [feedByte.spec]
  all_goals
    try dsimp only [feedZeros.Pre, feedZeros.Post, feedByte.Pre, feedByte.Post, blockLen] at *
  mp_case loop_entry => exact ⟨h_pre.1, rfl⟩
  mp_case pre => exact ⟨hinv.1, h_pre.2.1⟩
  mp_case loop_step.then =>
    have hle : n ≤ cur := decide_eq_true_eq.mp h_then
    rw [min_range_of_le hsplit hle]
    exact hinv
  mp_case loop_step.else =>
    have hsp := Range.split_usize hsplit
    simp only [decide_eq_true_eq] at h_else
    refine ⟨h_feedByte.1, ?_⟩
    have hmin1 : min pref.length n = pref.length := Nat.min_eq_left (by omega)
    have hmin2 : min (pref.length + 1) n = pref.length + 1 := Nat.min_eq_left (by omega)
    rw [List.length_append, List.length_singleton, hmin2, List.replicate_succ', List.foldl_append,
      List.foldl_cons, List.foldl_nil, ← hmin1, ← hinv.2, h_feedByte.2]
    rfl
  mp_case loop_exit =>
    obtain ⟨_, _, hn⟩ := h_pre
    rw [length_range_usize 136, Nat.min_eq_right hn.1] at hinv
    exact hinv

set_option mp.autoProve false in
-- Absorb one big-endian 64-bit word `w` into the streaming SHA-512 state `(h, blk, pos)`.
public mp def feedBe64 (h : &mut Arr (Labeled ℓ UInt64) 8)
  (blk : &mut Arr (Labeled ℓ UInt8) blockLen) (pos : &mut usize) (k : &Arr UInt64 roundCount)
  (w : Labeled ℓ UInt64) requires pos < 128 ∧ k = kTab ensures
  pos' < 128 ∧
    StreamState.mk (nats64 h') (bytes8Arr blk') pos' =
      (beBytes 8 w).foldl sha512Step ⟨nats64 h, bytes8Arr blk, pos⟩ :
  Unit := do
  for j in 0...<8
      invariant pref _ =>
      pos' < 128 ∧
        StreamState.mk (nats64 h') (bytes8Arr blk') pos' =
          ((beBytes 8 w.toNat).take pref.length).foldl sha512Step ⟨nats64 h, bytes8Arr blk, pos⟩ do
    let sh : UInt64 := 56 -% 8 *% j.toUInt64
    feedByte (&mut h) (&mut blk) (&mut pos) (&k) ((w >>> sh) &&& 255).toUInt8

mp prove feedBe64 by
  mp_vcgen [feedByte.spec]
  all_goals try dsimp only [feedBe64.Pre, feedBe64.Post, feedByte.Pre, feedByte.Post, blockLen] at *
  mp_case loop_entry => exact ⟨h_pre.1, rfl⟩
  mp_case obligation.loop_step =>
    exfalso
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    have h8 := u64_mul8 pref.length (by omega)
    have hsh := u64_sh56 pref.length (by omega)
    have h256 := u64_and_255_lt (w >>> (56 - 8 * UInt64.ofNat pref.length))
    simp only [Scalar.toNat_usize, Scalar.toNat_u64, Scalar.bound_usize, Scalar.bound_u64,
      sizeMax] at *
    first
    | exact absurd h256 (by assumption)
    | omega
  mp_case pre => exact ⟨hinv.1, h_pre.2⟩
  mp_case loop_step =>
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    refine ⟨h_feedByte.1, ?_⟩
    have hlen : pref.length < (beBytes 8 w.toNat).length := by
      rw [length_beBytes]
      omega
    have hsh := u64_sh56 pref.length (by omega)
    have hbyte :
      ((w >>> (56 - 8 * UInt64.ofNat pref.length) &&& 255).toUInt8).toNat =
        (beBytes 8 w.toNat)[pref.length]'hlen := by
      rw [list_getElem_eq_getD _ pref.length hlen, getD_beBytes, ite_eq_left (by omega),
        toNat_u64Byte _ _
          (by
            rw [hsh]
            omega),
        hsh, pow_eight_eq]
    rw [List.length_append, List.length_singleton, List.take_succ_eq_append_getElem hlen,
      List.foldl_append, List.foldl_cons, List.foldl_nil, ← hinv.2, h_feedByte.2, hbyte]
  mp_case loop_exit =>
    simp only [length_range_usize] at hinv
    have htake : (beBytes 8 w.toNat).take 8 = beBytes 8 w.toNat :=
      List.take_of_length_le (by simp [length_beBytes])
    rw [htake] at hinv
    exact hinv

/-- Padded byte sequence fed by `hash3` for three message segments. -/
private def hash3PadBytes (p0 p1 msg : List Nat) : List Nat :=
  let total := p0.length + p1.length + msg.length
  p0 ++
    (p1 ++
      (msg ++
        ([0x80] ++
          (List.replicate ((240 - (total + 1) % 128) % 128 + 8) 0 ++
            beBytes 8 (UInt64.ofNat total * 8).toNat))))

private theorem hash3_pad_eq (p0 p1 msg : List Nat)
    (htot : p0.length + p1.length + msg.length ≤ maxLen3) :
    hash3PadBytes p0 p1 msg = sha512Pad (p0 ++ p1 ++ msg) := by
  dsimp only [hash3PadBytes, sha512Pad]
  have hlen : (p0 ++ p1 ++ msg).length = p0.length + p1.length + msg.length := by
    simp [Nat.add_assoc]
  have hmul :
    (UInt64.ofNat (p0.length + p1.length + msg.length) * 8).toNat =
      8 * (p0.length + p1.length + msg.length) := by
    have hlt : p0.length + p1.length + msg.length < 2 ^ 64 := by
      dsimp only [maxLen3] at htot
      omega
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [UInt64.toNat_mul, UInt64.toNat_ofNat_of_lt' hlt, h8,
      Nat.mod_eq_of_lt
        (by
          dsimp only [maxLen3] at htot
          omega),
      Nat.mul_comm]
  have hbit : 8 * (p0.length + p1.length + msg.length) < 2 ^ 64 := by
    dsimp only [maxLen3] at htot
    omega
  rw [hlen, hmul, sha512PadZeros_eq, ← replicate_append,
    beBytes_16_eq (8 * (p0.length + p1.length + msg.length)) hbit]
  simp only [List.append_assoc]

set_option mp.autoProve false in
-- Compute the FIPS 180-4 SHA-512 digest of three concatenated slices `p0 ++ p1 ++ msg` into `out`.
public mp def hash3 (out : &mut Arr (Labeled ℓ UInt8) hashLen)
  (p0 p1 msg : &[Labeled ℓ UInt8]) requires p0.len + p1.len + msg.len ≤ maxLen3 ensures
  bytes8Arr out' = sha512Spec (bytes8 p0 ++ bytes8 p1 ++ bytes8 msg) : Unit := do
  let k := kTab.make ()
  let mut h : Arr (Labeled ℓ UInt64) 8 :=
    #v[0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
      0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]
  let mut blk : Arr (Labeled ℓ UInt8) blockLen := Vector.replicate 128 0
  let mut pos : usize := 0
  feedSlice (&mut h) (&mut blk) (&mut pos) (&k) p0
  feedSlice (&mut h) (&mut blk) (&mut pos) (&k) p1
  feedSlice (&mut h) (&mut blk) (&mut pos) (&k) msg
  feedByte (&mut h) (&mut blk) (&mut pos) (&k) 0x80
  let total := p0.len + p1.len + msg.len
  let zeros := (240 - (total + 1) % 128) % 128
  feedZeros (&mut h) (&mut blk) (&mut pos) (&k) (zeros + 8)
  let bitLen : Labeled ℓ UInt64 := total.toUInt64 *% 8
  feedBe64 (&mut h) (&mut blk) (&mut pos) (&k) bitLen
  putDigest (&h) (&mut out)

mp prove
  hash3 by
  mp_vcgen [feedSlice.spec, feedByte.spec, feedZeros.spec, feedBe64.spec, putDigest.spec]
  all_goals
    try
      dsimp only [hash3.Pre, hash3.Post, kTab.make.Pre, kTab.make.Post, feedSlice.Pre,
        feedSlice.Post, feedByte.Pre, feedByte.Post, feedZeros.Pre, feedZeros.Post, feedBe64.Pre,
        feedBe64.Post, putDigest.Pre, putDigest.Post, blockLen, maxLen3] at *
  mp_case pre.Millipede.Lib.Crypto.Sha512.feedSlice =>
    first
    | exact ⟨by decide, h_make⟩
    | exact ⟨h_feedSlice.1, h_make⟩
    | exact ⟨h_feedSlice_2.1, h_make⟩
  mp_case pre.Millipede.Lib.Crypto.Sha512.feedByte => exact ⟨h_feedSlice_3.1, h_make⟩
  mp_case pre.Millipede.Lib.Crypto.Sha512.feedZeros => exact ⟨h_feedByte.1, h_make, by omega⟩
  mp_case pre.Millipede.Lib.Crypto.Sha512.feedBe64 => exact ⟨h_feedZeros.1, h_make⟩
  mp_case post =>
    first
    | ( refine ⟨by omega, ?_⟩
        first
        | exact p0.bounded
        | exact p1.bounded
        | exact msg.bounded)
    | ( have htot : (bytes8 p0).length + (bytes8 p1).length + (bytes8 msg).length ≤ maxLen3 := by
          simpa only [length_bytes8, Slice.len, maxLen3] using h_pre
        have hfold := congrArg StreamState.state h_feedBe64.2
        rw [h_feedZeros.2, h_feedByte.2, h_feedSlice_3.2, h_feedSlice_2.2, h_feedSlice.2] at hfold
        have hstep : ∀ st b, sha512Step st b = [b].foldl sha512Step st := fun _ _ => rfl
        simp only [hstep, ← List.foldl_append, List.append_assoc, Slice.len, bytes8] at hfold
        simp only [and_self, ↓reduceIte, Slice.toList_toVector] at *
        simp_all only [show (128 : UInt8).toNat = 0x80 from rfl]
        have hpad := hash3_pad_eq (bytes8 p0) (bytes8 p1) (bytes8 msg) htot
        simp only [hash3PadBytes, bytes8, List.length_map] at hpad
        have hiv :
          nats64
              #v[0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
                0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179] =
            iv512 :=
          rfl
        rw [hpad, hiv, sha512BufInv_pad _ _ (by simp [length_bytes8Arr])]
        rfl)
  mp_case obligation =>
    exfalso
    have _ : (2 ^ 30 : Nat) < sizeMax := by decide
    have _ : (240 : Nat) ≤ sizeMax := by decide
    first
    | omega
    | ( dsimp only [Slice.len] at *
        omega)
    | ( simp only [Slice.len, Scalar.toNat, Scalar.bound, id_eq, sizeMax] at *
        omega)

set_option mp.autoProve false in
-- Compute the FIPS 180-4 SHA-512 digest of `msg` into `out`.
public mp def sha512 (msg : &[Labeled ℓ UInt8]) (out : &mut Arr (Labeled ℓ UInt8) hashLen) requires
  msg.len ≤ maxLen ensures bytes8Arr out' = sha512Spec (bytes8 msg) : Unit := do
  let z : Arr (Labeled ℓ UInt8) 1 := #v[0]
  hash3 (&mut out) (&z[0...<0]) (&z[0...<0]) msg

mp prove sha512 by
  mp_vcgen [hash3.spec]
  all_goals
    try dsimp only [sha512.Pre, sha512.Post, hash3.Pre, hash3.Post, maxLen, maxLen3, Slice.len] at *
  mp_case
    pre =>
    simp only [and_self, ↓reduceIte, show (0 = 1) = False from by decide, and_false,
      Slice.toList_toVector, List.length_take, List.length_drop, Nat.sub_zero, List.take_zero,
      List.length_nil, Nat.zero_add] at *
    simp_all only [List.length_nil, Nat.zero_add]
    omega
  mp_case post =>
    first
    | exact ⟨by decide, by simp [sizeMax]⟩
    | exact ⟨by omega, msg.bounded⟩
    |
      (simp_all only [and_self, show (0 = 1) = False from by decide, and_false, ↓reduceIte,
          Nat.sub_zero, List.take_zero, bytes8, List.map_nil, List.nil_append,
          Slice.toList_toVector])
  mp_case obligation =>
    exfalso
    have _ : (1 : Nat) ≤ sizeMax := by decide
    simp only [sizeMax] at *
    omega

end

end Millipede.Lib.Crypto.Sha512

mp unit
