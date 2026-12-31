module

public import Millipede.Meta
public import Millipede.Lib.Bytes

/-!
# SHA-256 and HMAC-SHA256

This module implements FIPS 180-4 SHA-256 and RFC 2104 HMAC-SHA256 in constant-time mode. Words
are 32-bit unsigned integers `UInt32`, and round constants sit in an elaborated table `kTab`.
All operations avoid secret-dependent branches and array indices, and the public entry points
`sha256` and `hmacSha256` are generic over a `Secrecy` label so one implementation serves both
public and secret inputs.

The reference specifications `sha256Spec` and `hmacSha256Spec` work over byte lists of natural
numbers. Each `mp def` is proved against the specification: `compress` computes `sha256Compress`,
`sha256Into` pads and hashes two concatenated slices into `sha256Spec`, `sha256` hashes one slice,
and `hmacSha256` computes `hmacSha256Spec` for keys of any length up to `maxLen`.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Lib.Crypto.Sha256

open Millipede

/-- The longest slice that `sha256` and `hmacSha256` accept, one megabyte. -/
public abbrev maxLen : Nat :=
  1048576

/-- The bytes of one SHA-256 input block. -/
public abbrev blockLen : Nat :=
  64

/-- The bytes of a SHA-256 digest. -/
public abbrev hashLen : Nat :=
  32

/-- The rounds of the SHA-256 compression function and words of its schedule. -/
public abbrev roundCount : Nat :=
  64

/-- The longest `head` slice passed to `sha256Into`, one padded HMAC key block. -/
public abbrev headCap : Nat :=
  64

/-- The initial hash state as natural numbers. -/
@[expose]
public def iv256 : List Nat :=
  [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- The 64 round constants `K_0 .. K_63` of FIPS 180-4 section 4.2.2. -/
@[expose]
public def k256 : List Nat :=
  [0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The round constants table built at elaboration. -/
mp table kTab : Arr UInt64 roundCount := Arr.ofFn fun i => (k256.getD i 0).toUInt64

/-- Every entry of `kTab` matches `k256`. -/
public theorem kTab_toNat (i : Nat) (hi : i < 64) : kTab[i].toNat = k256.getD i 0 := by
  rw [kTab.get i hi]
  have hk : k256.getD i 0 < 2 ^ 64 := by
    revert i hi
    decide
  simpa using Nat.mod_eq_of_lt hk

/-- Every constant in `kTab` fits in 32 bits. -/
public theorem kTab_lt (i : Nat) (hi : i < 64) : kTab[i].toNat < 2 ^ 32 := by
  rw [kTab_toNat i hi]
  revert i hi
  decide

/-! ## Reference specification -/

/-- Addition of two 32-bit words modulo `2^32`. -/
@[expose]
public def add32 (a b : Nat) : Nat :=
  (a + b) % 2 ^ 32

/-- Right rotation of a 32-bit word `x` by `n` bits, for `0 < n < 32`. -/
@[expose]
public def rotr32 (x n : Nat) : Nat :=
  x / 2 ^ n + x * 2 ^ (32 - n) % 2 ^ 32

/-- Bitwise complement of a 32-bit word. -/
@[expose]
public def not32 (x : Nat) : Nat :=
  2 ^ 32 - 1 - x

/-- The choice function `Ch` of FIPS 180-4 section 4.1.2. -/
@[expose]
public def ch32 (x y z : Nat) : Nat :=
  (x &&& y) ^^^ (not32 x &&& z)

/-- The majority function `Maj` of FIPS 180-4 section 4.1.2. -/
@[expose]
public def maj32 (x y z : Nat) : Nat :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- The upper-case `Sigma_0` function of FIPS 180-4 section 4.1.2. -/
@[expose]
public def bigSigma0 (x : Nat) : Nat :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

/-- The upper-case `Sigma_1` function of FIPS 180-4 section 4.1.2. -/
@[expose]
public def bigSigma1 (x : Nat) : Nat :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

/-- The lower-case `sigma_0` function of FIPS 180-4 section 4.1.2. -/
@[expose]
public def smallSigma0 (x : Nat) : Nat :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x / 2 ^ 3)

/-- The lower-case `sigma_1` function of FIPS 180-4 section 4.1.2. -/
@[expose]
public def smallSigma1 (x : Nat) : Nat :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x / 2 ^ 10)

/-- The number whose big-endian bytes are `l`. -/
@[expose]
public def beNum (l : List Nat) : Nat :=
  l.foldl (fun acc b => acc * 256 + b) 0

/-- The `n` big-endian bytes of `v`, dropping higher bytes. -/
@[expose]
public def beBytes : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => beBytes n (v / 256) ++ [v % 256]

/-- Sixteen-bit-aligned groups of four big-endian bytes read as 32-bit words. -/
@[expose]
public def beWords4 : List Nat → List Nat
  | b0 :: b1 :: b2 :: b3 :: rest => beNum [b0, b1, b2, b3] :: beWords4 rest
  | _ => []

/-- Big-endian byte serialization of a list of 32-bit words. -/
@[expose]
public def serializeBE4 (ws : List Nat) : List Nat :=
  ws.flatMap (beBytes 4)

/-- Word `i` of a list of 32-bit words, or zero past its end. -/
@[expose]
public def word32 (s : List Nat) (i : Nat) : Nat :=
  s.getD i 0

/-- The 32-bit natural numbers of a vector of `UInt32` values. -/
@[expose]
public def nats32 {n : Nat} (v : Vector UInt32 n) : List Nat :=
  v.toList.map UInt32.toNat

/-- One step of the message schedule expansion at index `t`. -/
@[expose]
public def scheduleStep (w : List Nat) (t : Nat) : List Nat :=
  let v :=
    add32 (add32 (smallSigma1 (w.getD (t - 2) 0)) (w.getD (t - 7) 0))
      (add32 (smallSigma0 (w.getD (t - 15) 0)) (w.getD (t - 16) 0))
  w.set t v

/-- Iterated message schedule expansion for `n` steps from index `t`. -/
@[expose]
public def scheduleGo : Nat → Nat → List Nat → List Nat
  | _, 0, w => w
  | t, n + 1, w => scheduleGo (t + 1) n (scheduleStep w t)

/-- The 64-word message schedule expanded from the 16 words of a block. -/
@[expose]
public def sha256Schedule (m : List Nat) : List Nat :=
  scheduleGo 16 48 (m ++ List.replicate 48 0)

/-- One round `t` of SHA-256 compression using schedule word `wt` and constant `kt`. -/
@[expose]
public def sha256Round (st : List Nat) (wt kt : Nat) : List Nat :=
  let a := word32 st 0
  let b := word32 st 1
  let c := word32 st 2
  let d := word32 st 3
  let e := word32 st 4
  let f := word32 st 5
  let g := word32 st 6
  let h := word32 st 7
  let t1 := add32 (add32 (add32 (add32 h (bigSigma1 e)) (ch32 e f g)) kt) wt
  let t2 := add32 (bigSigma0 a) (maj32 a b c)
  [add32 t1 t2, a, b, c, add32 d t1, e, f, g]

/-- The first `n` rounds of compression with schedule `w`, from round 0. -/
@[expose]
public def sha256Rounds (w : List Nat) : Nat → List Nat → List Nat
  | 0, st => st
  | n + 1, st => sha256Round (sha256Rounds w n st) (word32 w n) (k256.getD n 0)

/-- The SHA-256 compression function on 8-word state `h` and 16-word block `m`. -/
@[expose]
public def sha256Compress (h m : List Nat) : List Nat :=
  List.zipWith add32 h (sha256Rounds (sha256Schedule m) 64 h)

/-- The number of zero bytes added between `0x80` and the 8-byte bit length. -/
@[expose]
public def sha256PadZeros (n : Nat) : Nat :=
  (64 - (n + 9) % 64) % 64

/-- The FIPS 180-4 section 5.1.1 padding of a byte list `msg`. -/
@[expose]
public def sha256Pad (msg : List Nat) : List Nat :=
  msg ++ [0x80] ++ List.replicate (sha256PadZeros msg.length) 0 ++ beBytes 8 (8 * msg.length)

/-- Compression of `n` consecutive 64-byte blocks of `d` starting from state `h`. -/
@[expose]
public def sha256Blocks : Nat → List Nat → List Nat → List Nat
  | 0, _, h => h
  | n + 1, d, h => sha256Blocks n (d.drop 64) (sha256Compress h (beWords4 (d.take 64)))

/-- The SHA-256 digest of a list of bytes `msg` under FIPS 180-4. -/
@[expose]
public def sha256Spec (msg : List Nat) : List Nat :=
  let padded := sha256Pad msg
  serializeBE4 (sha256Blocks (padded.length / 64) padded iv256)

/-- The 64-byte block-sized key derived by RFC 2104 for HMAC-SHA256. -/
@[expose]
public def hmacKeySpec (key : List Nat) : List Nat :=
  let k0 := if 64 < key.length then sha256Spec key else key
  k0 ++ List.replicate (64 - k0.length) 0

/-- The HMAC-SHA256 tag of `msg` under `key` per RFC 2104 and RFC 4231. -/
@[expose]
public def hmacSha256Spec (key msg : List Nat) : List Nat :=
  let kp := hmacKeySpec key
  sha256Spec (kp.map (· ^^^ 0x5c) ++ sha256Spec (kp.map (· ^^^ 0x36) ++ msg))

/-! ## Word and byte lemmas -/

/-- The natural-number sum of two `UInt32` values is `add32`. -/
public theorem toNat_add32 (a b : UInt32) : (a + b).toNat = add32 a.toNat b.toNat :=
  UInt32.toNat_add a b

/-- Right rotation of a 32-bit natural number equals its shift-and-or form. -/
public theorem rotr32_eq (x n : Nat) (hx : x < 2 ^ 32) (hn0 : 0 < n) (hn : n < 32) :
    (x >>> n ||| x <<< (32 - n) % 2 ^ 32) = rotr32 x n := by
  have hpow : 2 ^ 32 = 2 ^ n * 2 ^ (32 - n) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hdiv : x / 2 ^ n < 2 ^ (32 - n) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hpow]
    exact hx
  have hmod : x * 2 ^ (32 - n) % 2 ^ 32 = (x % 2 ^ n) * 2 ^ (32 - n) := by
    rw [hpow, Nat.mul_mod_mul_right]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.or_comm, hmod, ← Nat.shiftLeft_eq, ←
    Nat.shiftLeft_add_eq_or_of_lt hdiv, Nat.shiftLeft_eq, ← hmod, Nat.add_comm, rotr32]

/-- Right rotation of a `UInt32` matches `rotr32` on natural numbers. -/
public theorem toNat_rotr32 (x n : UInt32) (hn0 : 0 < n.toNat) (hn : n.toNat < 32) :
    ((x >>> n) ||| (x <<< (32 - n))).toNat = rotr32 x.toNat n.toNat := by
  have hsub : (32 - n).toNat = 32 - n.toNat :=
    UInt32.toNat_sub_of_le _ _
      (by
        rw [UInt32.le_iff_toNat_le]
        simp
        omega)
  rw [UInt32.toNat_or, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft, hsub,
    show n.toNat % 32 = n.toNat from Nat.mod_eq_of_lt hn,
    show (32 - n.toNat) % 32 = 32 - n.toNat from Nat.mod_eq_of_lt (by omega)]
  exact rotr32_eq x.toNat n.toNat x.toNat_lt hn0 hn

/-- One additional step of `scheduleGo` applies `scheduleStep` at index `t + n`. -/
public theorem scheduleGo_succ (t n : Nat) (w : List Nat) :
    scheduleGo t (n + 1) w = scheduleStep (scheduleGo t n w) (t + n) := by
  induction n generalizing t w with
  | zero => simp [scheduleGo]
  | succ n ih =>
    rw [scheduleGo, ih (t + 1) (scheduleStep w t), scheduleGo, Nat.add_assoc, Nat.add_comm 1 n]

/-- Reading `getD` after `List.set` returns the new value at `i` and the old value elsewhere. -/
private theorem getD_list_set (l : List Nat) (i v j : Nat) (hi : i < l.length) :
    (l.set i v).getD j 0 = if j = i then v else l.getD j 0 := by
  by_cases h : j = i
  · subst h
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]
  · simp [List.getD_eq_getElem?_getD, h, List.getElem?_set_ne (Ne.symm h)]

/-- Length and prefix agreement between two 64-word SHA-256 schedules up to index `t`. This is
proof-only evidence. -/
private structure ScheduleMatch (w1 w2 : List Nat) (t : Nat) : Prop where
  /-- First schedule has 64 words. -/
  len1 : w1.length = 64
  /-- Second schedule has 64 words. -/
  len2 : w2.length = 64
  /-- Expansion index is at least 16. -/
  ge16 : 16 ≤ t
  /-- Schedules agree below `t`. -/
  agree : ∀ j, j < t → w1.getD j 0 = w2.getD j 0

/-- One step of schedule expansion preserves agreement between two 64-word schedules. -/
private theorem scheduleStep_congr {w1 w2 : List Nat} {t : Nat} (ht64 : t < 64)
    (hm : ScheduleMatch w1 w2 t) :
    ScheduleMatch (scheduleStep w1 t) (scheduleStep w2 t) (t + 1) := by
  have hl1 := hm.len1
  have hl2 := hm.len2
  have ht := hm.ge16
  refine ⟨by simp [scheduleStep, hl1], by simp [scheduleStep, hl2], by omega, ?_⟩
  intro j hj
  simp only [scheduleStep]
  rw [getD_list_set w1 t _ j (by omega), getD_list_set w2 t _ j (by omega)]
  by_cases hjt : j = t
  · subst hjt
    simp only [ite_true, hm.agree (j - 2) (by omega), hm.agree (j - 7) (by omega),
      hm.agree (j - 15) (by omega), hm.agree (j - 16) (by omega)]
  · rw [ite_eq_right hjt, ite_eq_right hjt]
    exact hm.agree j (by omega)

/-- Iterated schedule expansion preserves agreement between two 64-word schedules. -/
private theorem scheduleGo_congr (t n : Nat) {w1 w2 : List Nat} (htn : t + n ≤ 64)
    (hm : ScheduleMatch w1 w2 t) :
    ∀ j, j < t + n → (scheduleGo t n w1).getD j 0 = (scheduleGo t n w2).getD j 0 := by
  induction n generalizing t w1 w2 with
  | zero => exact hm.agree
  | succ n ih =>
    intro j hj
    exact ih (t + 1) (by omega) (scheduleStep_congr (by omega) hm) j (by omega)

/-- Schedule expansion preserves the schedule length. -/
public theorem length_scheduleGo (t n : Nat) (w : List Nat) :
    (scheduleGo t n w).length = w.length := by
  induction n generalizing t w <;> simp_all [scheduleGo, scheduleStep]

/-- Expanding any 64-word buffer whose first 16 words match `m` yields `sha256Schedule m`. -/
public theorem scheduleGo_eq_sha256Schedule (w m : List Nat) (hw : w.length = 64)
    (hm : m.length = 16) (h16 : ∀ j, j < 16 → w.getD j 0 = m.getD j 0) :
    scheduleGo 16 48 w = sha256Schedule m := by
  have hlen : (scheduleGo 16 48 w).length = (sha256Schedule m).length := by
    rw [sha256Schedule, length_scheduleGo, length_scheduleGo, hw, List.length_append,
      List.length_replicate, hm]
  apply List.ext_getElem hlen
  intro j hj1 hj2
  have hj64 : j < 64 := by simpa [length_scheduleGo, hw] using hj1
  have hmatch : ScheduleMatch w (m ++ List.replicate 48 0) 16 :=
    ⟨hw, by simp [hm], by decide, fun k hk => by
      rw [h16 k hk, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]⟩
  have hc := scheduleGo_congr 16 48 (by decide) hmatch j hj64
  dsimp only [sha256Schedule] at hj2 ⊢
  rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1,
    List.getElem?_eq_getElem hj2] at hc

/-- Writing a `UInt32` into a vector updates `nats32` at the same index. -/
@[simp]
public theorem nats32_set {n : Nat} (v : Vector UInt32 n) (i : Nat) (x : UInt32) (h : i < n) :
    nats32 (v.set i x h) = (nats32 v).set i x.toNat := by
  simp [nats32, Vector.toList_set, List.map_set]

/-- Reading a `UInt32` from a vector matches `word32` on `nats32`. -/
public theorem toNat32_getElem {n : Nat} (v : Vector UInt32 n) (i : Nat) (h : i < n) :
    v[i].toNat = word32 (nats32 v) i := by simp [nats32, word32, List.getD_eq_getElem?_getD, h]

/-- Unfold `nats32` on an 8-word vector into an explicit 8-element list. -/
public theorem nats32_eight (h : Vector UInt32 8) :
    nats32 h =
      [h[0].toNat, h[1].toNat, h[2].toNat, h[3].toNat, h[4].toNat, h[5].toNat, h[6].toNat,
        h[7].toNat] := by
  apply List.ext_getElem (by simp [nats32])
  intro j h1 _
  simp only [nats32, List.length_map, Vector.length_toList] at h1
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [nats32]
  | _ + 8 => omega

/-- Pointwise addition of two `UInt32` vectors corresponds to `List.zipWith add32`. -/
public theorem nats32_eq_zipWith {n : Nat} {b s t : Vector UInt32 n}
    (h : ∀ j (hj : j < n), b[j] = s[j] + t[j]) :
    nats32 b = List.zipWith add32 (nats32 s) (nats32 t) := by
  apply List.ext_getElem (by simp [nats32])
  intro j h1 _
  simp only [nats32, List.length_map, Vector.length_toList] at h1
  simp [nats32, h j h1, add32]

/-- Packing four bytes big-endian into a `UInt32` computes `beNum`. -/
public theorem toNat_be32 (b0 b1 b2 b3 : UInt8) :
    ((((b0.toUInt32 <<< 8 ||| b1.toUInt32) <<< 8 ||| b2.toUInt32) <<< 8) ||| b3.toUInt32).toNat =
      beNum [b0.toNat, b1.toNat, b2.toNat, b3.toNat] := by
  have step :
    ∀ (acc : UInt32) (b : UInt8),
      acc.toNat < 2 ^ 24 → (acc <<< 8 ||| b.toUInt32).toNat = acc.toNat * 256 + b.toNat :=
    fun acc b hacc => by
    have hs : (acc <<< 8).toNat = acc.toNat <<< 8 := by
      rw [UInt32.toNat_shiftLeft, show (8 : UInt32).toNat % 32 = 8 from rfl, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    rw [UInt32.toNat_or, hs, UInt8.toNat_toUInt32, ← Nat.shiftLeft_add_eq_or_of_lt b.toNat_lt,
      Nat.shiftLeft_eq]
  have h0 := b0.toNat_lt
  have h1b := b1.toNat_lt
  have h2b := b2.toNat_lt
  have h1 :=
    step b0.toUInt32 b1
      (by
        simp only [UInt8.toNat_toUInt32]
        exact Nat.lt_trans h0 (by decide))
  have h2 :=
    step _ b2
      (by
        rw [h1]
        simp only [UInt8.toNat_toUInt32]
        omega)
  rw [step _ b3
      (by
        rw [h2, h1]
        simp only [UInt8.toNat_toUInt32]
        omega),
    h2, h1]
  simp [beNum]

/-- Length of `beBytes n v` is `n`. -/
@[simp]
public theorem length_beBytes (n v : Nat) : (beBytes n v).length = n := by
  induction n generalizing v <;> simp_all [beBytes]

/-- Byte `j` of `beBytes n v` is the `(n - 1 - j)`-th base-256 digit of `v`. -/
public theorem getD_beBytes (n v j : Nat) :
    (beBytes n v).getD j 0 = if j < n then v / 256 ^ (n - 1 - j) % 256 else 0 := by
  induction n generalizing v j with
  | zero => simp [beBytes]
  | succ n ih =>
    rw [beBytes]
    by_cases hj : j < n
    · have hpow : 256 * 256 ^ (n - 1 - j) = 256 ^ (n - j) := by
        rw [← Nat.pow_succ']
        congr 1
        omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hj]), ←
        List.getD_eq_getElem?_getD, ih, ite_eq_left hj, ite_eq_left (by omega),
        Nat.div_div_eq_div_mul, hpow, show n + 1 - 1 - j = n - j by omega]
    · by_cases hjn : j = n
      · subst hjn
        simp [List.getD_eq_getElem?_getD]
      · obtain ⟨k, hk⟩ : ∃ k, j - n = k + 1 := ⟨j - n - 1, by omega⟩
        have hle : (beBytes n (v / 256)).length ≤ j := by
          simp
          omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hle, length_beBytes, hk]
        simp [show ¬(j < n + 1) by omega]

/-- Length of `serializeBE4 ws` is `4 * ws.length`. -/
@[simp]
public theorem length_serializeBE4 (ws : List Nat) : (serializeBE4 ws).length = 4 * ws.length := by
  induction ws <;> simp_all [serializeBE4] <;> omega

/-- Byte `j` of `serializeBE4 ws` is byte `j % 4` of big-endian word `j / 4`. -/
public theorem getD_serializeBE4 (ws : List Nat) (j : Nat) :
    (serializeBE4 ws).getD j 0 = ws.getD (j / 4) 0 / 256 ^ (3 - j % 4) % 256 := by
  induction ws generalizing j with
  | nil => simp [serializeBE4]
  | cons w ws
    ih =>
    rw [show serializeBE4 (w :: ws) = beBytes 4 w ++ serializeBE4 ws from rfl]
    by_cases hj : j < 4
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hj]), ←
        List.getD_eq_getElem?_getD, getD_beBytes, ite_eq_left hj]
      simp [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 4 := ⟨j - 4, by omega⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), length_beBytes,
        Nat.add_sub_cancel, ← List.getD_eq_getElem?_getD, ih, Nat.add_div_right _ (by decide),
        Nat.add_mod_right]
      rfl

/-- Word `k` of `beWords4` on a 64-byte block decodes bytes `4 * k .. 4 * k + 3`. -/
public theorem getD_beWords4 (d : List Nat) (hd : d.length = 64) (k : Nat) (hk : k < 16) :
    (beWords4 d).getD k 0 =
      beNum
        [d.getD (4 * k) 0, d.getD (4 * k + 1) 0, d.getD (4 * k + 2) 0, d.getD (4 * k + 3) 0] := by
  have gen :
    ∀ (n : Nat) (l : List Nat) (k : Nat),
      4 * n ≤ l.length →
        k < n →
        (beWords4 l).getD k 0 =
          beNum
            [l.getD (4 * k) 0, l.getD (4 * k + 1) 0, l.getD (4 * k + 2) 0, l.getD (4 * k + 3) 0] :=
    fun n => by
    induction n with
    | zero =>
      intro _ _ _ hk
      omega
    | succ n ih =>
      intro l k hl hk
      match l with
      | b0 :: b1 :: b2 :: b3 :: rest =>
        cases k with
        | zero => simp [beWords4]
        | succ k =>
          simp only [beWords4, List.getD_cons_succ]
          have hrest : 4 * n ≤ rest.length := by
            simp at hl
            omega
          rw [ih rest k hrest (by omega)]
          simp [Nat.mul_add]
      | [] | [_] | [_, _] | [_, _, _] =>
        simp only [List.length] at hl
        omega
  exact gen 16 d k (by omega) hk

/-- Compressing `j + 1` blocks appends one compression of block `j`. -/
public theorem sha256Blocks_succ (j : Nat) (d h : List Nat) :
    sha256Blocks (j + 1) d h =
      sha256Compress (sha256Blocks j d h) (beWords4 ((d.drop (64 * j)).take 64)) := by
  induction j generalizing d h with
  | zero => simp [sha256Blocks]
  | succ j ih =>
    rw [sha256Blocks, ih (d.drop 64) _, sha256Blocks, List.drop_drop,
      show 64 + 64 * j = 64 * (j + 1) by omega]

/-- Compressing `k + m` blocks over `a ++ b` splits at `a.length = 64 * k`. -/
public theorem sha256Blocks_append (k m : Nat) (a b h : List Nat) (ha : a.length = 64 * k) :
    sha256Blocks (k + m) (a ++ b) h = sha256Blocks m b (sha256Blocks k a h) := by
  induction k generalizing a h with
  | zero =>
    obtain rfl : a = [] := List.length_eq_zero_iff.mp (by omega)
    simp [sha256Blocks]
  | succ k
    ih =>
    have hdrop : (a.drop 64).length = 64 * k := by
      simp [ha]
      omega
    rw [Nat.add_right_comm, sha256Blocks, sha256Blocks, List.take_append_of_le_length (by omega),
      List.drop_append_of_le_length (by omega)]
    exact ih (a.drop 64) _ hdrop

/-- Compressing `j` blocks depends only on the first `64 * b` bytes when `j ≤ b`. -/
public theorem sha256Blocks_take (j b : Nat) (d h : List Nat) (hjb : j ≤ b) :
    sha256Blocks j (d.take (64 * b)) h = sha256Blocks j d h := by
  induction j generalizing d b h with
  | zero => simp [sha256Blocks]
  | succ j ih =>
    have hb : 1 ≤ b := by omega
    have hdrop : (d.take (64 * b)).drop 64 = (d.drop 64).take (64 * (b - 1)) := by
      rw [List.drop_take]
      congr 1
      omega
    rw [sha256Blocks, sha256Blocks, List.take_take, Nat.min_eq_left (by omega), hdrop]
    exact ih (b - 1) (d.drop 64) _ (by omega)

/-- Exact zero-padding byte count when the message length modulo 64 is below 56 or at least 56. -/
public theorem sha256PadZeros_cases (n : Nat) :
    (n % 64 < 56 → sha256PadZeros n = 55 - n % 64) ∧
      (56 ≤ n % 64 → sha256PadZeros n = 119 - n % 64) := by
  have hdm := Nat.div_add_mod n 64
  have hlt := Nat.mod_lt n (by decide : 0 < 64)
  simp only [sha256PadZeros]
  constructor
  · intro h
    by_cases h55 : n % 64 = 55
    · rw [show n + 9 = 64 * (n / 64 + 1) by omega, Nat.mul_mod_right]
      omega
    · rw [show n + 9 = 64 * (n / 64) + (n % 64 + 9) by omega, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega)]
      omega
  · intro h
    rw [show n + 9 = 64 * (n / 64 + 1) + (n % 64 - 55) by omega, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- Total number of 64-byte blocks in `sha256Pad msg`. -/
public theorem sha256Pad_blocks (msg : List Nat) :
    (sha256Pad msg).length / 64 = msg.length / 64 + if msg.length % 64 < 56 then 1 else 2 := by
  have hlen : (sha256Pad msg).length = msg.length + 1 + sha256PadZeros msg.length + 8 := by
    simp [sha256Pad]
    omega
  have hdm := Nat.div_add_mod msg.length 64
  have ⟨hlt, hge⟩ := sha256PadZeros_cases msg.length
  by_cases hc : msg.length % 64 < 56
  · rw [hlen, hlt hc, ite_eq_left hc,
      show msg.length + 1 + (55 - msg.length % 64) + 8 = 64 * (msg.length / 64 + 1) by omega,
      Nat.mul_div_right _ (by decide)]
  · rw [hlen, hge (by omega), ite_eq_right hc,
      show msg.length + 1 + (119 - msg.length % 64) + 8 = 64 * (msg.length / 64 + 2) by omega,
      Nat.mul_div_right _ (by decide)]

/-- Split `sha256Blocks` over `sha256Pad msg` into full message blocks plus the final 1 or 2
padding blocks. -/
public theorem sha256Blocks_pad_split (msg : List Nat) :
    sha256Blocks ((sha256Pad msg).length / 64) (sha256Pad msg) iv256 =
      sha256Blocks (if msg.length % 64 < 56 then 1 else 2)
        (msg.drop (64 * (msg.length / 64)) ++ [0x80] ++
          List.replicate (sha256PadZeros msg.length) 0 ++
          beBytes 8 (8 * msg.length))
        (sha256Blocks (msg.length / 64) msg iv256) := by
  let tail :=
    msg.drop (64 * (msg.length / 64)) ++ [0x80] ++ List.replicate (sha256PadZeros msg.length) 0 ++
      beBytes 8 (8 * msg.length)
  have hsplit : sha256Pad msg = msg.take (64 * (msg.length / 64)) ++ tail := by
    simp only [sha256Pad, tail, ← List.append_assoc, List.take_append_drop]
  have htakeLen : (msg.take (64 * (msg.length / 64))).length = 64 * (msg.length / 64) := by
    simp [List.length_take]
    omega
  rw [sha256Pad_blocks, hsplit,
    sha256Blocks_append (msg.length / 64) (if msg.length % 64 < 56 then 1 else 2)
      (msg.take (64 * (msg.length / 64))) tail iv256 htakeLen,
    sha256Blocks_take (msg.length / 64) (msg.length / 64) msg iv256 (Nat.le_refl _)]

/-! ## Constant-time 32-bit primitives -/

variable {ℓ : Secrecy}

set_option mp.autoProve false in
-- Right rotation of a 32-bit word `x` by `n` bits.
mp def inline mpRotr32 (x : Labeled ℓ UInt32) (n : UInt32) requires 0 < n ∧ n < 32 ensures
  result = rotr32 x n : Labeled ℓ UInt32 := (x >>> n) ||| (x <<< (32 - n))

mp prove mpRotr32 by
  mp_vcgen
  mp_case post =>
    simp only [mpRotr32.Pre, mpRotr32.Post, Scalar.toNat_u32] at *
    exact toNat_rotr32 x n (by omega) (by omega)
  all_goals
    simp only [mpRotr32.Pre, Scalar.toNat_u32] at *
    try
      have hle : n ≤ 32 := by
        rw [UInt32.le_iff_toNat_le]
        simp
        omega
      rw [UInt32.toNat_sub_of_le 32 n hle] at *
    simp at *
    exfalso
    omega

/-! ## Message schedule and compression -/

set_option mp.autoProve false in
-- Expand words 16 through 63 of the message schedule `w` in place.
mp def expandSchedule (w : &mut Arr (Labeled ℓ UInt32) roundCount) ensures
  ∀ m,
    m.length = 16 →
      (∀ j, j < 16 → word32 (nats32 w) j = m.getD j 0) → nats32 w' = sha256Schedule m :
  Unit := do
  for t in 16...<roundCount
      invariant pref _ => nats32 w' = scheduleGo 16 pref.length (nats32 w) do
    let w2 := w[t - 2]
    let w15 := w[t - 15]
    let s1 := mpRotr32 w2 17 ^^^ mpRotr32 w2 19 ^^^ (w2 >>> 10)
    let s0 := mpRotr32 w15 7 ^^^ mpRotr32 w15 18 ^^^ (w15 >>> 3)
    w[t] := s1 +% w[t - 7] +% (s0 +% w[t - 16])

mp prove expandSchedule by
  mp_vcgen
  mp_case loop_entry => rfl
  mp_case loop_step =>
    obtain ⟨ht, -⟩ := Range.split_eq hsplit
    simp only [Scalar.toNat_usize] at ht
    rw [List.length_append, List.length_singleton, scheduleGo_succ, ← hinv, scheduleStep,
      nats32_set]
    simp only [mpRotr32.Post] at *
    simp only [toNat_add32, UInt32.toNat_xor, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
      show (17 : UInt32).toNat = 17 from rfl, show (19 : UInt32).toNat = 19 from rfl,
      show (10 : UInt32).toNat % 32 = 10 from rfl, show (7 : UInt32).toNat = 7 from rfl,
      show (18 : UInt32).toNat = 18 from rfl, show (3 : UInt32).toNat % 32 = 3 from rfl, *]
    simp only [toNat32_getElem, word32, smallSigma1, smallSigma0, hinv]
  mp_case
    loop_exit =>
    simp only [expandSchedule.Post, Range.toList, List.length_map, List.length_range',
      Scalar.toNat_usize, Nat.reduceSub] at *
    intro m hm h16
    rw [hinv,
      scheduleGo_eq_sha256Schedule (nats32 w) m (by simp [nats32]) hm fun j hj => by
        simpa [word32] using h16 j hj]
  all_goals try have := Range.split_eq ‹_ = pref ++ _ :: suff›
  all_goals try simp only [Scalar.toNat_usize] at *
  all_goals try simp_all [mpRotr32.Pre, Scalar.toNat_u32]
  all_goals omega

set_option mp.autoProve false in
-- Upper-case `Sigma_0` of FIPS 180-4 section 4.1.2.
mp def inline mpBigSigma0 (x : Labeled ℓ UInt32) ensures result = bigSigma0 x : Labeled ℓ UInt32 :=
  mpRotr32 x 2 ^^^ mpRotr32 x 13 ^^^ mpRotr32 x 22

mp prove mpBigSigma0 by
  mp_vcgen
  mp_case post =>
    simp only [mpBigSigma0.Post, mpRotr32.Post] at *
    simp only [bigSigma0, UInt32.toNat_xor, show (2 : UInt32).toNat = 2 from rfl,
      show (13 : UInt32).toNat = 13 from rfl, show (22 : UInt32).toNat = 22 from rfl, *]
  all_goals simp_all [mpRotr32.Pre]

set_option mp.autoProve false in
-- Upper-case `Sigma_1` of FIPS 180-4 section 4.1.2.
mp def inline mpBigSigma1 (x : Labeled ℓ UInt32) ensures result = bigSigma1 x : Labeled ℓ UInt32 :=
  mpRotr32 x 6 ^^^ mpRotr32 x 11 ^^^ mpRotr32 x 25

mp prove mpBigSigma1 by
  mp_vcgen
  mp_case post =>
    simp only [mpBigSigma1.Post, mpRotr32.Post] at *
    simp only [bigSigma1, UInt32.toNat_xor, show (6 : UInt32).toNat = 6 from rfl,
      show (11 : UInt32).toNat = 11 from rfl, show (25 : UInt32).toNat = 25 from rfl, *]
  all_goals simp_all [mpRotr32.Pre]

/-- Updating the eight words of `h` by adding the final round words yields `List.zipWith add32`. -/
private theorem nats32_add_eight (h : Vector UInt32 8) (a b c d e f g hh : UInt32) :
    nats32
        ((((((((h.set 0 (h[0] + a)).set 1 (h[1] + b)).set 2 (h[2] + c)).set 3 (h[3] + d)).set 4
                      (h[4] + e)).set
                  5 (h[5] + f)).set
              6 (h[6] + g)).set
          7 (h[7] + hh)) =
      List.zipWith add32 (nats32 h)
        [a.toNat, b.toNat, c.toNat, d.toNat, e.toNat, f.toNat, g.toNat, hh.toNat] := by
  simp only [nats32_set]
  rw [nats32_eight h]
  simp only [List.set_cons_zero, List.set_cons_succ, List.zipWith_cons_cons, List.zipWith_nil_left,
    toNat_add32]

set_option mp.autoProve false in
-- Compress the expanded 64-word schedule `w` into the 8-word hash state `h`.
public mp def compress (h : &mut Arr (Labeled ℓ UInt32) 8) (w : &Arr (Labeled ℓ UInt32) roundCount)
  (k : &Arr UInt64 roundCount) requires k = kTab ensures
  nats32 h' = List.zipWith add32 (nats32 h) (sha256Rounds (nats32 w) 64 (nats32 h)) : Unit := do
  let mut a := h[0]
  let mut b := h[1]
  let mut c := h[2]
  let mut d := h[3]
  let mut e := h[4]
  let mut f := h[5]
  let mut g := h[6]
  let mut hh := h[7]
  for t in 0...<roundCount
      invariant pref _ =>
      [a'.toNat, b'.toNat, c'.toNat, d'.toNat, e'.toNat, f'.toNat, g'.toNat, hh'.toNat] =
        sha256Rounds (nats32 w) pref.length (nats32 h) do
    let s1 := mpBigSigma1 e
    let s0 := mpBigSigma0 a
    let t1 := hh +% s1 +% ((e &&& f) ^^^ (~~~e &&& g)) +% k[t].toUInt32 +% w[t]
    let t2 := s0 +% ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    hh := g
    g := f
    f := e
    e := d +% t1
    d := c
    c := b
    b := a
    a := t1 +% t2
  h[0] := h[0] +% a
  h[1] := h[1] +% b
  h[2] := h[2] +% c
  h[3] := h[3] +% d
  h[4] := h[4] +% e
  h[5] := h[5] +% f
  h[6] := h[6] +% g
  h[7] := h[7] +% hh

mp prove compress by
  mp_vcgen
  mp_case loop_entry => rw [List.length_nil, sha256Rounds, nats32_eight]
  mp_case loop_step =>
    obtain ⟨ht, _⟩ := Range.split_usize hsplit
    simp only [compress.Pre, mpBigSigma0.Post, mpBigSigma1.Post] at *
    rw [List.length_append, List.length_singleton, sha256Rounds, ← hinv, sha256Round]
    simp only [word32, List.getD_cons_zero, List.getD_cons_succ, toNat32_getElem,
      UInt64.toNat_toUInt32, ‹k = kTab›, ht, ch32, maj32, not32, -UInt32.toNat_add, toNat_add32,
      UInt32.toNat_xor, UInt32.toNat_and, UInt32.toNat_not, h_mpBigSigma0, h_mpBigSigma1]
    rw [Nat.mod_eq_of_lt (kTab_lt _ (by omega)), kTab_toNat _ (by omega)]
  mp_case
    loop_exit =>
    simp only [compress.Post, length_range_usize, Vector.getElem_set, Nat.reduceEqDiff,
      ↓reduceIte] at *
    rw [nats32_add_eight, hinv]
  mp_case pre => simp_all [compress.Pre, mpBigSigma0.Pre, mpBigSigma1.Pre]
  all_goals try omega
  all_goals
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    simp only [compress.Pre] at *
    subst_vars
    have := kTab_lt pref.length (by omega)
    omega

/-! ## Byte stream, padding, SHA-256, and HMAC-SHA256 -/

/-- Natural-number byte list of a byte slice. -/
@[expose]
public def bytes8 (s : Slice UInt8) : List Nat :=
  s.toList.map UInt8.toNat

/-- Natural-number byte list of a fixed-size byte vector. -/
@[expose]
public def bytes8Arr {n : Nat} (a : Vector UInt8 n) : List Nat :=
  a.toList.map UInt8.toNat

@[simp]
public theorem length_bytes8 (s : Slice UInt8) : (bytes8 s).length = s.toList.length := by
  simp [bytes8]

@[simp]
public theorem length_bytes8Arr {n : Nat} (a : Vector UInt8 n) : (bytes8Arr a).length = n := by
  simp [bytes8Arr]

@[simp]
public theorem bytes8Arr_set {n : Nat} (a : Vector UInt8 n) (i : Nat) (x : UInt8) (h : i < n) :
    bytes8Arr (a.set i x h) = (bytes8Arr a).set i x.toNat := by
  simp [bytes8Arr, Vector.toList_set, List.map_set]

/-- Reading a byte from a slice matches `getD` on `bytes8`. -/
public theorem getD_bytes8 (s : Slice UInt8) (i : Nat) (h : i < s.toList.length) :
    (s.toVector[i]'(by simpa [Slice.len] using h)).toNat = (bytes8 s).getD i 0 := by
  simp only [bytes8, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h,
    Option.map_some, Option.getD_some,
    ← Vector.getElem_toList (by simpa [Slice.len, Slice.toList_toVector] using h),
    Slice.toList_toVector]

/-- Reading a byte from a vector matches `getD` on `bytes8Arr`. -/
public theorem getD_bytes8Arr {n : Nat} (a : Vector UInt8 n) (i : Nat) (h : i < n) :
    a[i].toNat = (bytes8Arr a).getD i 0 := by simp [bytes8Arr, List.getD_eq_getElem?_getD, h]

/-- Bitwise mask with 255 equals remainder modulo 256. -/
public theorem and_255_eq_mod (n : Nat) : n &&& 255 = n % 256 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod n 8

/-- Powers of `2^8` equal powers of `256`. -/
public theorem pow_eight_eq (k : Nat) : 2 ^ (8 * k) = 256 ^ k := by rw [Nat.pow_mul]

/-- Extracting byte `s` from a `UInt32` divides by `2^s` modulo 256. -/
public theorem toNat_u32Byte (w s : UInt32) (hs : s.toNat < 32) :
    ((w >>> s &&& 255).toUInt8).toNat = w.toNat / 2 ^ s.toNat % 256 := by
  rw [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight, Nat.mod_eq_of_lt hs,
    Nat.shiftRight_eq_div_pow, show (255 : UInt32).toNat = 255 from rfl, and_255_eq_mod,
    Nat.mod_mod]

/-- Extracting the low byte of a `UInt32` takes its remainder modulo 256. -/
private theorem toNat_u32Byte0 (w : UInt32) :
    ((w &&& 255).toUInt8).toNat = w.toNat / 2 ^ 0 % 256 := by
  simpa using toNat_u32Byte w 0 (by decide)

/-- Extracting byte `s` from a `UInt64` divides by `2^s` modulo 256. -/
public theorem toNat_u64Byte (w s : UInt64) (hs : s.toNat < 64) :
    ((w >>> s &&& 255).toUInt8).toNat = w.toNat / 2 ^ s.toNat % 256 := by
  rw [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hs,
    Nat.shiftRight_eq_div_pow, show (255 : UInt64).toNat = 255 from rfl, and_255_eq_mod,
    Nat.mod_mod]

/-- Every `sha256Spec` digest has length 32. -/
public theorem length_sha256Spec (msg : List Nat) : (sha256Spec msg).length = 32 := by
  have lenR : ∀ w n h, (h : List Nat).length = 8 → (sha256Rounds w n h).length = 8 :=
    fun w n _ hl => by cases n <;> simp [sha256Rounds, sha256Round, hl]
  have lenB : ∀ n d h, h.length = 8 → (sha256Blocks n d h).length = 8 := fun n => by
    induction n with
    | zero => exact fun _ _ hl => hl
    | succ n ih =>
      intro d h hl
      exact
        ih (d.drop 64) (sha256Compress h (beWords4 (d.take 64)))
          (by simp [sha256Compress, hl, lenR _ _ _ hl])
  rw [sha256Spec, length_serializeBE4, lenB _ _ _ (by simp [iv256])]

/-- Reading `getD` on `bytes8Arr` after `Vector.set` returns the written byte at `i`. -/
@[simp]
private theorem bytes8Arr_set_getD {n : Nat} (a : Vector UInt8 n) (i q : Nat) (x : UInt8)
    (hi : i < n) :
    (bytes8Arr (a.set i x hi)).getD q 0 = if q = i then x.toNat else (bytes8Arr a).getD q 0 := by
  by_cases h : q = i
  · simp [bytes8Arr_set, List.getD_eq_getElem?_getD, h, hi]
  · simp [bytes8Arr_set, List.getD_eq_getElem?_getD, h, List.getElem?_set_ne (Ne.symm h)]

/-- Step evidence for extending a byte-array prefix invariant at index `i`. This is proof-only
evidence. -/
private structure PrefixStep {n : Nat} (P : Nat → Nat) (a : Vector UInt8 n) (i : Nat) (x : UInt8) :
    Prop where
  /-- Index `i` is in bounds. -/
  inBounds : i < n
  /-- Prefix invariant holds below `i`. -/
  prev : ∀ j, j < i → (bytes8Arr a).getD j 0 = P j
  /-- New byte equals `P i`. -/
  curr : x.toNat = P i

/-- Writing byte `x` at index `i` extends a prefix invariant `P` from `i` to `i + 1`. -/
private theorem bytes8Arr_set_step {n i q : Nat} {a : Vector UInt8 n} {x : UInt8} {P : Nat → Nat}
    (hs : PrefixStep P a i x) (hq : q < i + 1) :
    (bytes8Arr (a.set i x hs.inBounds)).getD q 0 = P q := by
  by_cases h : q = i
  · subst h
    rw [bytes8Arr_set_getD, ite_eq_left rfl, hs.curr]
  · rw [bytes8Arr_set_getD, ite_eq_right h]
    exact hs.prev q (by omega)

/-- Indexing a list in bounds equals `getD` with default 0. -/
private theorem list_getElem_eq_getD (l : List Nat) (q : Nat) (hq : q < l.length) :
    l[q] = l.getD q 0 := by simp [List.getD_eq_getElem?_getD, hq]

/-- `getD` on a dropped list shifts the index by `off`. -/
private theorem getD_drop (l : List Nat) (off q : Nat) :
    (l.drop off).getD q 0 = l.getD (off + q) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- Dropping all full 64-byte blocks leaves `l.length % 64` bytes. -/
private theorem length_drop_blocks64 (l : List Nat) :
    (l.drop (64 * (l.length / 64))).length = l.length % 64 := by
  simp only [List.length_drop]
  have := Nat.div_add_mod l.length 64
  omega

/-- A 64-byte block matching `msg` from `off` equals `(msg.drop off).take 64`. -/
private theorem block_eq_take_drop {blk : Vector UInt8 64} {msg : List Nat} {off : Nat}
    (hoff : off + 64 ≤ msg.length)
    (h : ∀ q, q < 64 → (bytes8Arr blk).getD q 0 = msg.getD (off + q) 0) :
    bytes8Arr blk = (msg.drop off).take 64 := by
  apply List.ext_getElem
  · simp
    omega
  intro q h1 _
  have hlt : off + q < msg.length := by
    simp at h1
    omega
  rw [list_getElem_eq_getD _ q h1, h q (by simpa using h1), List.getElem_take, List.getElem_drop, ←
    list_getElem_eq_getD msg (off + q) hlt]

/-- Splitting `List.replicate (a + b) x` into two replicated halves. -/
private theorem replicate_append (a b x : Nat) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_add, List.replicate, List.replicate, ih, List.cons_append]

/-- Invariant describing the final SHA-256 tail block filled with remaining message bytes,
`0x80`, and trailing zeros. -/
private def TailPadInv (blk : Vector UInt8 64) (msg : List Nat) : Prop :=
  ∀ q,
    q < 64 →
      (bytes8Arr blk).getD q 0 =
        if q < msg.length % 64 then msg.getD (msg.length / 64 * 64 + q) 0
        else if q = msg.length % 64 then 0x80 else 0

/-- A block satisfying `TailPadInv` equals the message remainder, `0x80`, and zeros to 64 bytes. -/
private theorem tail_pad_eq (blk : Vector UInt8 64) (msg : List Nat) (h : TailPadInv blk msg) :
    bytes8Arr blk =
      msg.drop (64 * (msg.length / 64)) ++ [0x80] ++
        List.replicate (63 - (msg.drop (64 * (msg.length / 64))).length) 0 := by
  have hrlen := length_drop_blocks64 msg
  have hlt64 := Nat.mod_lt msg.length (by decide : 0 < 64)
  apply List.ext_getElem
  · simp [hrlen]
    omega
  intro q h1 _
  simp only [length_bytes8Arr] at h1
  rw [list_getElem_eq_getD _ q (by simp [h1]), h q h1]
  by_cases hq1 : q < msg.length % 64
  · have ha1 : q < (msg.drop (64 * (msg.length / 64)) ++ [0x80]).length := by
      simp [hrlen]
      omega
    have ha2 : q < (msg.drop (64 * (msg.length / 64))).length := by
      rw [hrlen]
      exact hq1
    rw [ite_eq_left hq1, Nat.mul_comm (msg.length / 64) 64, ← getD_drop,
      List.getElem_append_left ha1, List.getElem_append_left ha2, ← list_getElem_eq_getD _ q ha2]
  · by_cases hq2 : q = msg.length % 64
    · subst hq2
      rw [ite_eq_right hq1, ite_eq_left rfl, List.getElem_append_left (by simp [hrlen]),
        List.getElem_append_right (by simp [hrlen])]
      simp
    · have ha3 : (msg.drop (64 * (msg.length / 64)) ++ [0x80]).length ≤ q := by
        simp [hrlen]
        omega
      rw [ite_eq_right hq1, ite_eq_right hq2, List.getElem_append_right ha3, List.getElem_replicate]

/-- Shared preconditions for finalizing `sha256Into` on its 1-block or 2-block padded tail. This is
proof-only evidence. -/
private structure TailBase (msg : List Nat) (blk : Vector UInt8 64) (tot64 : UInt64) : Prop where
  /-- Full block count fits in the loop bound. -/
  cap : msg.length / 64 ≤ 16385
  /-- First padding block satisfies `TailPadInv`. -/
  pad : TailPadInv blk msg
  /-- 64-bit length counter equals `msg.length`. -/
  tot : tot64.toNat = msg.length

/-- Single-block SHA-256 finalization when `msg.length % 64 < 56`. -/
private theorem sha256Into_tail1 {msg : List Nat} {blk : Vector UInt8 64} {tot64 : UInt64}
    (hlt56 : msg.length % 64 < 56) (hb : TailBase msg blk tot64) :
    serializeBE4
        (sha256Compress (sha256Blocks (min 16385 (msg.length / 64)) msg iv256)
          (beWords4 ((bytes8Arr blk).take 56 ++ beBytes 8 (8 * tot64.toNat)))) =
      sha256Spec msg := by
  have hrlen := length_drop_blocks64 msg
  have htake :
    (bytes8Arr blk).take 56 =
      msg.drop (64 * (msg.length / 64)) ++ [0x80] ++
        List.replicate (55 - (msg.drop (64 * (msg.length / 64))).length) 0 := by
    rw [tail_pad_eq blk msg hb.pad]
    apply List.ext_getElem
    · simp
      omega
    intro q h1 _
    simp only [List.getElem_take]
    by_cases hlt : q < (msg.drop (64 * (msg.length / 64))).length + 1
    · have hl : q < (msg.drop (64 * (msg.length / 64)) ++ [0x80]).length := by
        simp
        omega
      simp only [List.getElem_append_left hl]
    · have hr : (msg.drop (64 * (msg.length / 64)) ++ [0x80]).length ≤ q := by
        simp
        omega
      simp only [List.getElem_append_right hr, List.getElem_replicate]
  have hle64 :
    (msg.drop (64 * (msg.length / 64)) ++ [0x80] ++
          List.replicate (55 - (msg.drop (64 * (msg.length / 64))).length) 0 ++
          beBytes 8 (8 * msg.length)).length ≤
      64 := by
    simp [length_beBytes, hrlen]
    omega
  rw [sha256Spec, sha256Blocks_pad_split, htake, hb.tot, Nat.min_eq_right hb.cap,
    (sha256PadZeros_cases msg.length).1 hlt56, ite_eq_left hlt56, ← hrlen, sha256Blocks,
    sha256Blocks, List.take_of_length_le hle64]

/-- Two-block SHA-256 finalization when `56 ≤ msg.length % 64`. -/
private theorem sha256Into_tail2 {msg : List Nat} {blk0 blk : Vector UInt8 64} {tot64 : UInt64}
    (hge56 : 56 ≤ msg.length % 64) (hb : TailBase msg blk0 tot64)
    (hzero : ∀ q, q < 56 → (bytes8Arr blk).getD q 0 = 0) :
    serializeBE4
        (sha256Compress
          (sha256Compress (sha256Blocks (min 16385 (msg.length / 64)) msg iv256)
            (beWords4 (bytes8Arr blk0)))
          (beWords4 ((bytes8Arr blk).take 56 ++ beBytes 8 (8 * tot64.toNat)))) =
      sha256Spec msg := by
  have hrlen := length_drop_blocks64 msg
  have htake : (bytes8Arr blk).take 56 = List.replicate 56 0 := by
    apply List.ext_getElem (by simp)
    intro q h1 _
    simp only [List.length_take, length_bytes8Arr] at h1
    have hq64 : q < (bytes8Arr blk).length := by
      simp
      omega
    rw [List.getElem_take, list_getElem_eq_getD _ q hq64, hzero q (by omega),
      List.getElem_replicate]
  have hrep :
    List.replicate (119 - (msg.drop (64 * (msg.length / 64))).length) 0 =
      List.replicate (63 - (msg.drop (64 * (msg.length / 64))).length) 0 ++
        List.replicate 56 0 := by
    rw [← replicate_append]
    congr 1
    have := Nat.mod_lt msg.length (by decide : 0 < 64)
    omega
  have hlen1 :
    (msg.drop (64 * (msg.length / 64)) ++ [0x80] ++
          List.replicate (63 - (msg.drop (64 * (msg.length / 64))).length) 0).length =
      64 := by
    simp [hrlen]
    omega
  rw [sha256Spec, sha256Blocks_pad_split, tail_pad_eq blk0 msg hb.pad, htake, hb.tot,
    Nat.min_eq_right hb.cap, (sha256PadZeros_cases msg.length).2 hge56,
    ite_eq_right (by omega : ¬msg.length % 64 < 56), ← hrlen]
  simp only [sha256Blocks, hrep]
  have htake64 :
    ((msg.drop (64 * (msg.length / 64)) ++ [0x80] ++
              List.replicate (63 - (msg.drop (64 * (msg.length / 64))).length) 0) ++
            (List.replicate 56 0 ++ beBytes 8 (8 * msg.length))).take
        64 =
      msg.drop (64 * (msg.length / 64)) ++ [0x80] ++
        List.replicate (63 - (msg.drop (64 * (msg.length / 64))).length) 0 := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hdrop64 :
    ((msg.drop (64 * (msg.length / 64)) ++ [0x80] ++
              List.replicate (63 - (msg.drop (64 * (msg.length / 64))).length) 0) ++
            (List.replicate 56 0 ++ beBytes 8 (8 * msg.length))).drop
        64 =
      List.replicate 56 0 ++ beBytes 8 (8 * msg.length) := by
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append]
  rw [show
      msg.drop (64 * (msg.length / 64)) ++ [0x80] ++
          (List.replicate (63 - (msg.drop (64 * (msg.length / 64))).length) 0 ++
            List.replicate 56 0) ++
          beBytes 8 (8 * msg.length) =
        (msg.drop (64 * (msg.length / 64)) ++ [0x80] ++
            List.replicate (63 - (msg.drop (64 * (msg.length / 64))).length) 0) ++
          (List.replicate 56 0 ++ beBytes 8 (8 * msg.length))
      by simp only [List.append_assoc],
    htake64, hdrop64, List.take_of_length_le (by simp [length_beBytes])]

/-- The HMAC key block always has length 64. -/
private theorem length_hmacKeySpec (k : List Nat) : (hmacKeySpec k).length = 64 := by
  have := length_sha256Spec k
  simp only [hmacKeySpec, List.length_append, List.length_replicate]
  by_cases h : 64 < k.length <;> simp [h] <;> omega

/-- Byte `q` of `hmacKeySpec k` matches either the hashed key or the raw key, zero-padded. -/
private theorem getD_hmacKeySpec (k : List Nat) (q : Nat) (hq : q < 64) :
    (hmacKeySpec k).getD q 0 =
      if 64 < k.length then (if q < 32 then (sha256Spec k).getD q 0 else 0)
      else (if q < k.length then k.getD q 0 else 0) := by
  have hs := length_sha256Spec k
  simp only [hmacKeySpec, List.getD_eq_getElem?_getD]
  by_cases hk : 64 < k.length
  · simp only [ite_eq_left hk]
    by_cases hq2 : q < 32
    · rw [ite_eq_left hq2, List.getElem?_append_left (by omega)]
    · rw [ite_eq_right hq2, List.getElem?_append_right (by omega), List.getElem?_replicate]
      simp [show q - (sha256Spec k).length < 64 - (sha256Spec k).length by omega]
  · simp only [ite_eq_right hk]
    by_cases hq2 : q < k.length
    · rw [ite_eq_left hq2, List.getElem?_append_left hq2]
    · rw [ite_eq_right hq2, List.getElem?_append_right (by omega), List.getElem?_replicate]
      simp [show q - k.length < 64 - k.length by omega]

/-- A 64-byte array whose bytes equal `src.getD q 0 ^^^ c` equals `src.map (· ^^^ c)`. -/
private theorem bytes8Arr_eq_xor {dst : Vector UInt8 64} {src : List Nat} {c : Nat}
    (hs : src.length = 64) (h : ∀ q, q < 64 → (bytes8Arr dst).getD q 0 = src.getD q 0 ^^^ c) :
    bytes8Arr dst = src.map (· ^^^ c) := by
  apply List.ext_getElem (by simp [hs])
  intro q h1 _
  have hqs : q < src.length := by
    simp at h1
    omega
  rw [list_getElem_eq_getD _ q h1, h q (by simpa using h1), List.getElem_map,
    list_getElem_eq_getD src q hqs]

/-- Full-range slice of a vector has `bytes8` equal to `bytes8Arr`. -/
private theorem bytes8_slice_arr (s : Slice UInt8) {n : Nat} (v : Vector UInt8 n)
    (h :
      if True ∧ True then s.toList = v.toList
      else s.toList = List.take (n - 0) (List.drop 0 v.toList)) :
    bytes8 s = bytes8Arr v := by simp_all [bytes8, bytes8Arr]

/-- Full-range slice of a slice preserves `bytes8`. -/
private theorem bytes8_slice_eq (a b : Slice UInt8)
    (h :
      if True ∧ True then a.toList = Vector.toList b.toVector
      else a.toList = List.take b.toList.length (List.drop 0 (Vector.toList b.toVector))) :
    bytes8 a = bytes8 b := by simp_all [bytes8, Slice.toList_toVector]

/-- `beWords4` on a `4 * n`-byte list produces `n` words. -/
private theorem length_beWords4 (n : Nat) (l : List Nat) (hl : l.length = 4 * n) :
    (beWords4 l).length = n := by
  induction n generalizing l with
  | zero => cases l <;> simp_all [beWords4]
  | succ n ih =>
    match l with
    |
    _ :: _ :: _ :: _ :: r =>
      have hr : r.length = 4 * n := by
        simp at hl
        omega
      exact congrArg (· + 1) (ih r hr)
    | [] | [_] | [_, _] | [_, _, _] =>
      simp at hl
      try omega

/-- Writing a big-endian 32-bit word into `w` at index `j` extends the 16-word loading invariant. -/
private theorem word32_load_step {w : Vector UInt32 64} {val : UInt32} {P : Nat → Nat} (j : Fin 64)
    (hinv : ∀ q, q < j.1 → word32 (nats32 w) q = P q) (hval : val.toNat = P j.1) :
    ∀ q, q < j.1 + 1 → word32 (nats32 (w.set j.1 val j.2)) q = P q := by
  intro q hq
  by_cases hqc : q = j.1
  · subst hqc
    have hlt : j.1 < (nats32 w).length := by simp [nats32]
    rw [word32, nats32_set, List.getD_eq_getElem?_getD, List.getElem?_set_self hlt,
      Option.getD_some, hval]
  · have h1 := hinv q (by omega)
    simpa only [word32, List.getD_eq_getElem?_getD, nats32_set,
      List.getElem?_set_ne (Ne.symm hqc)] using h1

set_option mp.autoProve false in
-- Decode 16 big-endian words from a 64-byte block, expand the schedule, and compress into `h`.
mp def compressBlock (h : &mut Arr (Labeled ℓ UInt32) 8) (blk : &Arr (Labeled ℓ UInt8) blockLen)
  (k : &Arr UInt64 roundCount) requires k = kTab ensures
  nats32 h' = sha256Compress (nats32 h) (beWords4 (bytes8Arr blk)) : Unit := do
  let mut w : Arr (Labeled ℓ UInt32) roundCount := Vector.replicate 64 0
  for j in 0...<16
      invariant pref _ =>
      ∀ q,
        q < pref.length →
          word32 (nats32 w') q =
            beNum
              [(bytes8Arr blk).getD (4 * q) 0, (bytes8Arr blk).getD (4 * q + 1) 0,
                (bytes8Arr blk).getD (4 * q + 2) 0, (bytes8Arr blk).getD (4 * q + 3) 0] do
    let b0 := blk[4 * j]
    let b1 := blk[4 * j + 1]
    let b2 := blk[4 * j + 2]
    let b3 := blk[4 * j + 3]
    w[j] := (((b0.toUInt32 <<< 8 ||| b1.toUInt32) <<< 8 ||| b2.toUInt32) <<< 8) ||| b3.toUInt32
  expandSchedule (&mut w)
  compress (&mut h) (&w) (&k)

mp prove compressBlock by
  mp_vcgen
  mp_case loop_entry =>
    simp only [List.length_nil] at *
    omega
  mp_case loop_step =>
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton]
    refine word32_load_step ⟨pref.length, by omega⟩ hinv ?_
    rw [toNat_be32]
    simp [getD_bytes8Arr]
  mp_case
    loop_exit =>
    simp only [compressBlock.Post, compress.Post, expandSchedule.Post, length_range_usize] at *
    rw [h_compress,
      h_expandSchedule _ (length_beWords4 16 (bytes8Arr blk) (by simp)) fun j hj =>
        (hinv j hj).trans (getD_beWords4 (bytes8Arr blk) (by simp) j hj).symm]
    rfl
  mp_case pre => simp_all [compressBlock.Pre, expandSchedule.Pre, compress.Pre]
  all_goals try obtain ⟨rfl, _⟩ := Range.split_usize hsplit
  all_goals try obtain ⟨rfl, _⟩ := Range.split_eq hsplit
  all_goals
    simp only [compressBlock.Pre, Scalar.toNat_usize, Scalar.toNat_u32, Scalar.bound_usize, sizeMax,
      show (8 : UInt32).toNat = 8 from rfl] at *
    omega

/-- Multiplying a byte index below 8 by 8 does not overflow `UInt64`. -/
private theorem u64_mul8 (n : Nat) (hn : n < 8) : (8 * UInt64.ofNat n).toNat = 8 * n := by
  rw [UInt64.toNat_mul, UInt64.toNat_ofNat]
  simp
  omega

/-- Shift amount `56 - 8 * n` for big-endian byte `n < 8`. -/
private theorem u64_sh56 (n : Nat) (hn : n < 8) :
    (56 - 8 * UInt64.ofNat n).toNat = 8 * (7 - n) := by
  rw [UInt64.toNat_sub_of_le 56 _
      (by
        rw [UInt64.le_iff_toNat_le, u64_mul8 n hn]
        simp
        omega),
    u64_mul8 n hn]
  simp
  omega

set_option mp.autoProve false in
-- Decode 16 big-endian words directly from `src` at `off`, expand the schedule, and compress into `h`.
mp def compressSliceBlock (h : &mut Arr (Labeled ℓ UInt32) 8) (src : &[Labeled ℓ UInt8])
  (off : usize) (k : &Arr UInt64 roundCount) requires k = kTab ∧ off + blockLen ≤ src.len ensures
  nats32 h' = sha256Compress (nats32 h) (beWords4 (((bytes8 src).drop off).take 64)) : Unit := do
  let mut w : Arr (Labeled ℓ UInt32) roundCount := Vector.replicate 64 0
  for j in 0...<16
      invariant pref _ =>
      ∀ q,
        q < pref.length →
          word32 (nats32 w') q =
            beNum
              [(bytes8 src).getD (off + 4 * q) 0, (bytes8 src).getD (off + 4 * q + 1) 0,
                (bytes8 src).getD (off + 4 * q + 2) 0, (bytes8 src).getD (off + 4 * q + 3) 0] do
    let p := off + 4 * j
    let b0 := src[p]
    let b1 := src[p + 1]
    let b2 := src[p + 2]
    let b3 := src[p + 3]
    w[j] := (((b0.toUInt32 <<< 8 ||| b1.toUInt32) <<< 8 ||| b2.toUInt32) <<< 8) ||| b3.toUInt32
  expandSchedule (&mut w)
  compress (&mut h) (&w) (&k)

mp prove compressSliceBlock by
  mp_vcgen
  mp_case loop_entry =>
    simp only [List.length_nil] at *
    omega
  mp_case loop_step =>
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    simp only [compressSliceBlock.Pre, Slice.len, Scalar.toNat_usize, List.length_append,
      List.length_singleton] at *
    refine word32_load_step ⟨pref.length, by omega⟩ hinv ?_
    rw [toNat_be32, ← getD_bytes8 src _ (by omega), ← getD_bytes8 src _ (by omega), ←
      getD_bytes8 src _ (by omega), ← getD_bytes8 src _ (by omega)]
    simp only [Nat.zero_add, Nat.add_assoc]
  mp_case
    loop_exit =>
    simp only [compressSliceBlock.Post, compressSliceBlock.Pre, compress.Post, expandSchedule.Post,
      length_range_usize, Slice.len] at *
    have hlen : (((bytes8 src).drop off).take 64).length = 64 := by
      simp
      omega
    rw [h_compress,
      h_expandSchedule _ (length_beWords4 16 _ hlen) fun j hj => by
        rw [hinv j hj, getD_beWords4 _ hlen j hj]
        have hg :
          ∀ r,
            r < 4 →
              (((bytes8 src).drop off).take 64).getD (4 * j + r) 0 =
                (bytes8 src).getD (off + (4 * j + r)) 0 :=
          fun r hr => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega),
            List.getElem?_drop, ← List.getD_eq_getElem?_getD]
        have h0 :
          (((bytes8 src).drop off).take 64).getD (4 * j) 0 = (bytes8 src).getD (off + 4 * j) 0 := by
          simpa using hg 0 (by decide)
        simp only [h0, hg 1 (by decide), hg 2 (by decide), hg 3 (by decide), Nat.add_assoc]]
    rfl
  mp_case pre => simp_all [compressSliceBlock.Pre, expandSchedule.Pre, compress.Pre]
  all_goals try have := src.bounded
  all_goals try obtain ⟨rfl, _⟩ := Range.split_usize hsplit
  all_goals try obtain ⟨rfl, _⟩ := Range.split_eq hsplit
  all_goals
    simp only [compressSliceBlock.Pre, Slice.len, Scalar.toNat_usize, Scalar.toNat_u32,
      Scalar.bound_usize, sizeMax, show (8 : UInt32).toNat = 8 from rfl] at *
    omega

set_option mp.autoProve false in
-- Write an 8-byte big-endian bit length `8 * total` into the last 8 bytes of `blk`.
mp def writeBe64 (blk : &mut Arr (Labeled ℓ UInt8) blockLen) (total : UInt64) requires
  total ≤ maxLen + headCap ensures
  bytes8Arr blk' = (bytes8Arr blk).take 56 ++ beBytes 8 (8 * total) : Unit := do
  let bits : UInt64 := total * 8
  for j in 0...<8
      invariant pref _ =>
      ∀ q,
        q < 64 →
          (bytes8Arr blk').getD q 0 =
            if 56 ≤ q ∧ q < 56 + pref.length then (8 * total.toNat) / 256 ^ (63 - q) % 256
            else (bytes8Arr blk).getD q 0 do
    blk[56 + j] := ((bits >>> (56 - 8 * j.toUInt64)) &&& 255).toUInt8

/-- Masking a `UInt64` by 255 yields a value below 256. -/
private theorem u64_and_255_lt (x : UInt64) : (x &&& 255).toNat < 256 := by
  rw [UInt64.toNat_and]
  exact Lib.and_255_lt _

/-- Masking a `UInt32` by 255 yields a value below 256. -/
private theorem u32_and_255_lt (x : UInt32) : (x &&& 255).toNat < 256 := by
  rw [UInt32.toNat_and]
  exact Lib.and_255_lt _

/-- Convert `writeBe64`'s bytewise loop invariant into list equality with `beBytes 8`. -/
private theorem writeBe64_exit {blk blk' : Vector UInt8 64} {total : UInt64}
    (hinv :
      ∀ q,
        q < 64 →
          (bytes8Arr blk').getD q 0 =
            if 56 ≤ q ∧ q < 56 + 8 then (8 * total.toNat) / 256 ^ (63 - q) % 256
            else (bytes8Arr blk).getD q 0) :
    bytes8Arr blk' = (bytes8Arr blk).take 56 ++ beBytes 8 (8 * total.toNat) := by
  apply List.ext_getElem (by simp [length_beBytes])
  intro q h1 _
  simp only [length_bytes8Arr] at h1
  rw [list_getElem_eq_getD _ q (by simp [h1]), hinv q (by omega)]
  by_cases h56 : q < 56
  · have hl : q < (List.take 56 (bytes8Arr blk)).length := by
      simp
      omega
    have hq64 : q < (bytes8Arr blk).length := by
      simp
      omega
    rw [ite_eq_right (by omega), List.getElem_append_left hl, List.getElem_take,
      list_getElem_eq_getD _ q hq64]
  · have hr : (List.take 56 (bytes8Arr blk)).length ≤ q := by
      simp
      omega
    rw [ite_eq_left (by omega), List.getElem_append_right hr]
    simp only [show (List.take 56 (bytes8Arr blk)).length = 56 by simp]
    have hb := getD_beBytes 8 (8 * total.toNat) (q - 56)
    have h8 : q - 56 < (beBytes 8 (8 * total.toNat)).length := by
      simp [length_beBytes]
      omega
    rw [ite_eq_left (by omega), ← list_getElem_eq_getD _ (q - 56) h8] at hb
    rw [hb, show 8 - 1 - (q - 56) = 63 - q by omega]

mp prove writeBe64 by
  mp_vcgen
  mp_case loop_entry => simp
  mp_case loop_step =>
    intro q hq
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [writeBe64.Pre, Scalar.toNat_usize, Scalar.toNat_u64, List.length_append,
      List.length_singleton] at *
    have hsub := u64_sh56 pref.length (by omega)
    by_cases hqc : q = 56 + pref.length
    · subst hqc
      have hmul : (total * 8).toNat = 8 * total.toNat := by
        rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega),
          Nat.mul_comm]
      have hsh_lt : (56 - 8 * UInt64.ofNat pref.length).toNat < 64 := by
        rw [hsub]
        omega
      rw [bytes8Arr_set_getD, ite_eq_left rfl, toNat_u64Byte _ _ hsh_lt, hsub, hmul, pow_eight_eq,
        ite_eq_left (by omega), show 7 - pref.length = 63 - (56 + pref.length) by omega]
    · rw [bytes8Arr_set_getD, ite_eq_right hqc, hinv q hq]
      split
      · rw [ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega)]
  mp_case loop_exit =>
    simp only [writeBe64.Post, length_range_usize] at *
    exact writeBe64_exit hinv
  all_goals try obtain ⟨rfl, _⟩ := Range.split_usize ‹_ = pref ++ _ :: suff›
  all_goals
    try
      simp only [writeBe64.Pre, Scalar.toNat_usize, Scalar.toNat_u64, Scalar.bound_usize,
        Scalar.bound_u64, sizeMax, show (8 : UInt64).toNat = 8 from rfl,
        show (56 : UInt64).toNat = 56 from rfl] at *
  all_goals try omega
  all_goals try exact absurd (u64_and_255_lt _) ‹¬_ < 256›
  all_goals
    exfalso
    have hof : (UInt64.ofNat pref.length).toNat = pref.length :=
      UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (by omega) (by decide : 8 < 2 ^ 64))
    have h8p := u64_mul8 pref.length (by omega)
    have hsh := u64_sh56 pref.length (by omega)
    try simp only [hof, h8p, hsh] at *
    omega

set_option mp.autoProve false in
-- Serialize the 8 hash words `h` into big-endian bytes in `out`.
mp def putDigest (h : &Arr (Labeled ℓ UInt32) 8) (out : &mut Arr (Labeled ℓ UInt8) hashLen) ensures
  bytes8Arr out' = serializeBE4 (nats32 h) : Unit := do
  for i in 0...<8
      invariant pref _ =>
      ∀ q,
        q < 4 * pref.length →
          (bytes8Arr out').getD q 0 = (nats32 h).getD (q / 4) 0 / 256 ^ (3 - q % 4) % 256 do
    let w := h[i]
    out[4 * i] := ((w >>> 24) &&& 255).toUInt8
    out[4 * i + 1] := ((w >>> 16) &&& 255).toUInt8
    out[4 * i + 2] := ((w >>> 8) &&& 255).toUInt8
    out[4 * i + 3] := (w &&& 255).toUInt8

/-- Write the four big-endian bytes of `w` into `out` at word slot `k`. -/
private def putDigestWord (out : Vector UInt8 32) (w : UInt32) (k : Nat) (hk : k < 8) :
    Vector UInt8 32 :=
  (((out.set (4 * k) ((w >>> 24 &&& 255).toUInt8) (by omega)).set (4 * k + 1)
            ((w >>> 16 &&& 255).toUInt8) (by omega)).set
        (4 * k + 2) ((w >>> 8 &&& 255).toUInt8) (by omega)).set
    (4 * k + 3) ((w &&& 255).toUInt8) (by omega)

/-- Writing the four big-endian bytes of `h[k]` advances `putDigest`'s byte invariant. -/
private theorem putDigest_word_step {h : Vector UInt32 8} {out : Vector UInt8 32} {k : Nat}
    (hk : k < 8)
    (hinv :
      ∀ q,
        q < 4 * k →
          (bytes8Arr out).getD q 0 = (nats32 h).getD (q / 4) 0 / 256 ^ (3 - q % 4) % 256) :
    ∀ q,
      q < 4 * (k + 1) →
        (bytes8Arr (putDigestWord out h[k] k hk)).getD q 0 =
          (nats32 h).getD (q / 4) 0 / 256 ^ (3 - q % 4) % 256 := by
  intro q hq
  by_cases hlt : q < 4 * k
  · simp only [putDigestWord, bytes8Arr_set_getD, ite_eq_right (by omega : q ≠ 4 * k + 3),
      ite_eq_right (by omega : q ≠ 4 * k + 2), ite_eq_right (by omega : q ≠ 4 * k + 1),
      ite_eq_right (by omega : q ≠ 4 * k)]
    exact hinv q hlt
  · rcases (by omega : q = 4 * k ∨ q = 4 * k + 1 ∨ q = 4 * k + 2 ∨ q = 4 * k + 3) with rfl | rfl |
      rfl | rfl
    · simp only [putDigestWord, bytes8Arr_set_getD, ite_eq_right (by omega : 4 * k ≠ 4 * k + 3),
        ite_eq_right (by omega : 4 * k ≠ 4 * k + 2), ite_eq_right (by omega : 4 * k ≠ 4 * k + 1),
        ite_true]
      rw [toNat_u32Byte h[k] 24 (by decide), toNat32_getElem, word32,
        Nat.mul_div_right _ (by decide : 0 < 4), Nat.mul_mod_right,
        show (24 : UInt32).toNat = 8 * 3 from rfl, pow_eight_eq]
    · simp only [putDigestWord, bytes8Arr_set_getD, ite_eq_right (by omega : 4 * k + 1 ≠ 4 * k + 3),
        ite_eq_right (by omega : 4 * k + 1 ≠ 4 * k + 2), ite_true]
      rw [toNat_u32Byte h[k] 16 (by decide), toNat32_getElem, word32,
        show (4 * k + 1) / 4 = k by omega, show (4 * k + 1) % 4 = 1 by omega,
        show (16 : UInt32).toNat = 8 * 2 from rfl, pow_eight_eq]
    · simp only [putDigestWord, bytes8Arr_set_getD, ite_eq_right (by omega : 4 * k + 2 ≠ 4 * k + 3),
        ite_true]
      rw [toNat_u32Byte h[k] 8 (by decide), toNat32_getElem, word32,
        show (4 * k + 2) / 4 = k by omega, show (4 * k + 2) % 4 = 2 by omega,
        show (8 : UInt32).toNat = 8 * 1 from rfl, pow_eight_eq]
    · simp only [putDigestWord, bytes8Arr_set_getD, ite_true]
      rw [toNat_u32Byte0 h[k], toNat32_getElem, word32, show (4 * k + 3) / 4 = k by omega,
        show (4 * k + 3) % 4 = 3 by omega]

mp prove putDigest by
  mp_vcgen
  mp_case loop_entry => simp at *
  mp_case loop_step =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton]
    exact putDigest_word_step (by omega) hinv
  mp_case loop_exit =>
    simp only [putDigest.Post, length_range_usize] at *
    apply List.ext_getElem (by simp [nats32])
    intro q h1 h2
    have h32 : q < 4 * 8 := by
      simp at h1
      omega
    rw [list_getElem_eq_getD _ q h1, hinv q h32, ← getD_serializeBE4, ← list_getElem_eq_getD _ q h2]
  all_goals try obtain ⟨rfl, _⟩ := Range.split_usize ‹_ = pref ++ _ :: suff›
  all_goals
    try
      simp only [Scalar.toNat_usize, Scalar.toNat_u32, Scalar.bound_usize, sizeMax,
        show (24 : UInt32).toNat = 24 from rfl, show (16 : UInt32).toNat = 16 from rfl,
        show (8 : UInt32).toNat = 8 from rfl] at *
  all_goals try omega
  all_goals exact absurd (u32_and_255_lt _) ‹¬_ < 256›

set_option mp.autoProve false in
-- Pad and hash `head` followed by `tail`, writing the 32-byte digest into `out`.
public mp def sha256Into (head tail : &[Labeled ℓ UInt8])
  (out : &mut Arr (Labeled ℓ UInt8) hashLen) requires head.len ≤ headCap ∧ tail.len ≤ maxLen ensures
  bytes8Arr out' = sha256Spec (bytes8 head ++ bytes8 tail) : Unit := do
  let mut h : Arr (Labeled ℓ UInt32) 8 :=
    #v[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
      0x5be0cd19]
  let k := kTab.make ()
  let mut blk : Arr (Labeled ℓ UInt8) blockLen := Vector.replicate 64 0
  let total := head.len + tail.len
  let fullBlocks := total / blockLen
  let rem := total % blockLen
  let base := fullBlocks * blockLen
  for b in 0...<min fullBlocks 16385
      invariant pref _ =>
      nats32 h' = sha256Blocks (min pref.length fullBlocks) (bytes8 head ++ bytes8 tail) iv256 do
    let blkOff := b * blockLen
    if head.len == 0 then
      compressSliceBlock (&mut h) tail blkOff (&k)
    else
      for i0 in 0...<blockLen
          invariant prefI _ =>
          ∀ q,
            q < prefI.length →
              (bytes8Arr blk').getD q 0 = (bytes8 head ++ bytes8 tail).getD (blkOff + q) 0 do
        let pos := blkOff + i0
        blk[i0] := if pos < head.len then head[pos] else tail[pos - head.len]
      compressBlock (&mut h) (&blk) (&k)
  for i1 in 0...<blockLen
      invariant pref _ =>
      ∀ q,
        q < pref.length →
          (bytes8Arr blk').getD q 0 =
            if q < rem then (bytes8 head ++ bytes8 tail).getD (base + q) 0
            else if q = rem then 0x80 else 0 do
    let pos := base + i1
    blk[i1] :=
      if i1 < rem then (if pos < head.len then head[pos] else tail[pos - head.len])
      else if i1 == rem then 0x80 else 0
  if blockLen ≤ rem + 8 then
    compressBlock (&mut h) (&blk) (&k)
    for i2 in 0...<56
        invariant pref _ => ∀ q, q < pref.length → (bytes8Arr blk').getD q 0 = 0 do
      blk[i2] := 0
  writeBe64 (&mut blk) total.toUInt64
  compressBlock (&mut h) (&blk) (&k)
  putDigest (&h) (&mut out)

/-- Reading a byte below `a.len` from `bytes8 a ++ bytes8 b` reads `a`. -/
private theorem getD_append_bytes8_left (a b : Slice UInt8) (p : Nat) (hp : p < a.toList.length) :
    (bytes8 a ++ bytes8 b).getD p 0 = (a.toVector[p]'(by simpa [Slice.len] using hp)).toNat := by
  have ha : p < (bytes8 a).length := by
    simp
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left ha, ← List.getD_eq_getElem?_getD, ←
    getD_bytes8 a p hp]

/-- Reading a byte at or past `a.len` from `bytes8 a ++ bytes8 b` reads `b`. -/
private theorem getD_append_bytes8_right (a b : Slice UInt8) (p : Nat) (ha : a.toList.length ≤ p)
    (hb : p - a.toList.length < b.toList.length) :
    (bytes8 a ++ bytes8 b).getD p 0 =
      (b.toVector[p - a.toList.length]'(by simpa [Slice.len] using hb)).toNat := by
  have hge : (bytes8 a).length ≤ p := by
    simp
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, length_bytes8, ←
    List.getD_eq_getElem?_getD, ← getD_bytes8 b _ hb]

/-- Advance `sha256Into`'s block compression state after filling a 64-byte block. -/
private theorem sha256Into_block_exit {msg : List Nat} {blk : Vector UInt8 64} {b : Nat}
    (hb : b < msg.length / 64)
    (hinv : ∀ q, q < 64 → (bytes8Arr blk).getD q 0 = msg.getD (b * 64 + q) 0) :
    sha256Compress (sha256Blocks (min b (msg.length / 64)) msg iv256) (beWords4 (bytes8Arr blk)) =
      sha256Blocks (min (b + 1) (msg.length / 64)) msg iv256 := by
  have hdiv := Nat.div_add_mod msg.length 64
  have hoff : b * 64 + 64 ≤ msg.length := by omega
  rw [show min b (msg.length / 64) = b by omega,
    show min (b + 1) (msg.length / 64) = b + 1 by omega, block_eq_take_drop hoff hinv,
    Nat.mul_comm b 64, ← sha256Blocks_succ]

/-- Advance `sha256Into`'s block compression state on the empty-head fast path. -/
private theorem sha256Into_slice_step {head tail x : Slice UInt8} {b : Nat}
    (h0 : head.toList.length = 0) (hx : x.toList = tail.toList)
    (hb : b < (head.toList.length + tail.toList.length) / 64) :
    sha256Compress
        (sha256Blocks (min b ((head.toList.length + tail.toList.length) / 64))
          (bytes8 head ++ bytes8 tail) iv256)
        (beWords4 (((bytes8 x).drop (b * 64)).take 64)) =
      sha256Blocks (min (b + 1) ((head.toList.length + tail.toList.length) / 64))
        (bytes8 head ++ bytes8 tail) iv256 := by
  have hnil : bytes8 head = [] := by simp [bytes8, List.eq_nil_of_length_eq_zero h0]
  have hbx : bytes8 x = bytes8 tail := by simp [bytes8, hx]
  rw [hbx, hnil, List.nil_append,
    show min b ((head.toList.length + tail.toList.length) / 64) = b by omega,
    show min (b + 1) ((head.toList.length + tail.toList.length) / 64) = b + 1 by omega,
    Nat.mul_comm b 64, ← sha256Blocks_succ]

/-- Precondition bound for `writeBe64` inside `sha256Into`. -/
private theorem sha256Into_writeBe64_pre {a b : Nat} (ha : a ≤ headCap) (hb : b ≤ maxLen) :
    (UInt64.ofNat (a + b)).toNat ≤ maxLen + headCap := by
  simp only [headCap, maxLen] at ha hb ⊢
  have hsz : UInt64.size = 2 ^ 64 := rfl
  rw [UInt64.toNat_ofNat_of_lt' (by omega)]
  omega

/-- Single-block or two-block tail exit dispatch for `sha256Into`. -/
private theorem sha256Into_tail1_of {head tail : Slice UInt8} {blk : Vector UInt8 64}
    (hpre : head.toList.length ≤ headCap ∧ tail.toList.length ≤ maxLen)
    (hlt56 : (head.toList.length + tail.toList.length) % 64 < 56)
    (hinv :
      ∀ q,
        q < 64 →
          (bytes8Arr blk).getD q 0 =
            if q < (head.toList.length + tail.toList.length) % 64 then
              (bytes8 head ++ bytes8 tail).getD
                ((head.toList.length + tail.toList.length) / 64 * 64 + q) 0
            else if q = (head.toList.length + tail.toList.length) % 64 then 0x80 else 0) :
    serializeBE4
        (sha256Compress
          (sha256Blocks (min 16385 ((head.toList.length + tail.toList.length) / 64))
            (bytes8 head ++ bytes8 tail) iv256)
          (beWords4
            ((bytes8Arr blk).take 56 ++
              beBytes 8 (8 * (UInt64.ofNat (head.toList.length + tail.toList.length)).toNat)))) =
      sha256Spec (bytes8 head ++ bytes8 tail) := by
  simp only [headCap, maxLen] at hpre
  have hsz : UInt64.size = 2 ^ 64 := rfl
  have htot : (bytes8 head ++ bytes8 tail).length = head.toList.length + tail.toList.length := by
    simp
  rw [← htot]
  exact
    sha256Into_tail1 (by omega)
      ⟨by omega, by simpa [TailPadInv, htot] using hinv, UInt64.toNat_ofNat_of_lt' (by omega)⟩

/-- Two-block tail exit dispatch for `sha256Into`. -/
private theorem sha256Into_tail2_of {head tail : Slice UInt8} {blk0 blk : Vector UInt8 64}
    (hpre : head.toList.length ≤ headCap ∧ tail.toList.length ≤ maxLen)
    (hge56 : 56 ≤ (head.toList.length + tail.toList.length) % 64)
    (hpad :
      ∀ q,
        q < 64 →
          (bytes8Arr blk0).getD q 0 =
            if q < (head.toList.length + tail.toList.length) % 64 then
              (bytes8 head ++ bytes8 tail).getD
                ((head.toList.length + tail.toList.length) / 64 * 64 + q) 0
            else if q = (head.toList.length + tail.toList.length) % 64 then 0x80 else 0)
    (hzero : ∀ q, q < 56 → (bytes8Arr blk).getD q 0 = 0) :
    serializeBE4
        (sha256Compress
          (sha256Compress
            (sha256Blocks (min 16385 ((head.toList.length + tail.toList.length) / 64))
              (bytes8 head ++ bytes8 tail) iv256)
            (beWords4 (bytes8Arr blk0)))
          (beWords4
            ((bytes8Arr blk).take 56 ++
              beBytes 8 (8 * (UInt64.ofNat (head.toList.length + tail.toList.length)).toNat)))) =
      sha256Spec (bytes8 head ++ bytes8 tail) := by
  simp only [headCap, maxLen] at hpre
  have hsz : UInt64.size = 2 ^ 64 := rfl
  have htot : (bytes8 head ++ bytes8 tail).length = head.toList.length + tail.toList.length := by
    simp
  rw [← htot]
  exact
    sha256Into_tail2 (by omega)
      ⟨by omega, by simpa [TailPadInv, htot] using hpad, UInt64.toNat_ofNat_of_lt' (by omega)⟩ hzero

/-- Advance `sha256Into`'s block compression state after filling a 64-byte block. -/
private theorem sha256Into_block_post {head tail : Slice UInt8} {blk : Vector UInt8 64} {b : Nat}
    (hb : b < (head.toList.length + tail.toList.length) / 64)
    (hinv :
      ∀ q, q < 64 → (bytes8Arr blk).getD q 0 = (bytes8 head ++ bytes8 tail).getD (b * 64 + q) 0) :
    sha256Compress
        (sha256Blocks (min b ((head.toList.length + tail.toList.length) / 64))
          (bytes8 head ++ bytes8 tail) iv256)
        (beWords4 (bytes8Arr blk)) =
      sha256Blocks (min (b + 1) ((head.toList.length + tail.toList.length) / 64))
        (bytes8 head ++ bytes8 tail) iv256 := by
  have htot : (bytes8 head ++ bytes8 tail).length = head.toList.length + tail.toList.length := by
    simp
  rw [← htot]
  exact sha256Into_block_exit (by omega) hinv

mp prove sha256Into by
  mp_vcgen
  all_goals try exact ⟨by omega, by simpa [Slice.len] using tail.bounded⟩
  all_goals try exact sha256Into_writeBe64_pre h_pre.1 h_pre.2
  mp_case obligation
    pre =>
    have := Nat.div_add_mod (head.toList.length + tail.toList.length) 64
    try have := Range.split_usize ‹_ = pref ++ _ :: suff›
    try have := Range.split_usize ‹_ = prefI ++ _ :: suff›
    try have := congrArg List.length ‹x.toList = tail.toList›
    try
      simp_all [sha256Into.Pre, compressBlock.Pre, compressSliceBlock.Pre, putDigest.Pre,
        kTab.make.Pre, kTab.make.Post, Scalar.toNat_usize, Scalar.bound_usize, sizeMax, Slice.len,
        Slice.toList_toVector, decide_eq_true_eq, beq_iff_eq]
    try omega
  mp_case loop_entry => simp [nats32, sha256Blocks, iv256] at *
  mp_case loop_step.b.then =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [sha256Into.Pre, Slice.len, decide_eq_true_eq, length_range_usize] at *
    rw [Nat.min_eq_right (by omega)] at hinv
    rwa [Nat.min_eq_right (by omega)]
  mp_case loop_step.b.else.then =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [sha256Into.Pre, compressSliceBlock.Post, Slice.len, beq_iff_eq, decide_eq_true_eq,
      List.length_append, List.length_singleton, and_self, ↓reduceIte, Slice.toList_toVector] at *
    rw [h_compressSliceBlock, hinv]
    exact sha256Into_slice_step ‹_› ‹_› (by omega)
  mp_case loop_step.i0.else.else loop_step.i1
    loop_step.i2 =>
    intro q hq
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton, Scalar.toNat_usize, decide_eq_true_eq,
      beq_iff_eq] at *
    refine bytes8Arr_set_step ⟨‹_›, hinv, ?_⟩ hq
    try rw [ite_eq_left (by omega : pref.length < (head.toList.length + tail.toList.length) % 64)]
    try rw [ite_eq_right (by omega : ¬pref.length < (head.toList.length + tail.toList.length) % 64)]
    try rw [getD_append_bytes8_left _ _ _ (by omega)]
    try rw [getD_append_bytes8_right _ _ _ (by omega) (by omega)]
    try rw [ite_eq_left (by omega : pref.length = (head.toList.length + tail.toList.length) % 64)]
    try rw [ite_eq_right (by omega : ¬pref.length = (head.toList.length + tail.toList.length) % 64)]
    try simp
  mp_case loop_exit.i0.else.else =>
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    simp only [sha256Into.Pre, compressBlock.Post, length_range_usize, List.length_append,
      List.length_singleton, decide_eq_true_eq] at *
    rw [h_compressBlock, ‹nats32 h' = _›]
    exact sha256Into_block_post (by omega) hinv
  mp_case
    loop_exit.i2.then =>
    simp only [sha256Into.Pre, sha256Into.Post, putDigest.Post, compressBlock.Post, writeBe64.Post,
      length_range_usize, Slice.len, decide_eq_true_eq] at *
    rw [h_putDigest, h_compressBlock_2, h_compressBlock, h_writeBe64, ‹nats32 h' = _›]
    exact sha256Into_tail2_of h_pre (by omega) ‹∀ q, q < 64 → _› hinv
  mp_case
    loop_exit.i1.else =>
    simp only [sha256Into.Pre, sha256Into.Post, putDigest.Post, compressBlock.Post, writeBe64.Post,
      length_range_usize, Slice.len, decide_eq_true_eq] at *
    rw [h_putDigest, h_compressBlock, h_writeBe64, ‹nats32 h' = _›]
    exact sha256Into_tail1_of h_pre (by omega) hinv

set_option mp.autoProve false in
-- Compute the SHA-256 digest of `msg` into `out`.
public mp def sha256 (msg : &[Labeled ℓ UInt8]) (out : &mut Arr (Labeled ℓ UInt8) hashLen) requires
  msg.len ≤ maxLen ensures bytes8Arr out' = sha256Spec (bytes8 msg) : Unit := do
  let dummy : Arr (Labeled ℓ UInt8) 1 := Vector.replicate 1 0
  sha256Into (&dummy[0...<0]) msg (&mut out)

mp prove sha256 by
  mp_vcgen
  mp_case post => simp_all [sha256.Post, sha256Into.Post, bytes8]
  all_goals
    simp_all [sha256.Pre, sha256Into.Pre, Slice.len, sizeMax]
    try omega

set_option mp.autoProve false in
-- Derive the 64-byte HMAC key block `kb` from `key`.
mp def hmacKey (key : &[Labeled ℓ UInt8]) (kb : &mut Arr (Labeled ℓ UInt8) blockLen) requires
  key.len ≤ maxLen ensures bytes8Arr kb' = hmacKeySpec (bytes8 key) : Unit := do
  if blockLen < key.len then
    let mut kh : Arr (Labeled ℓ UInt8) hashLen := Vector.replicate 32 0
    sha256 key (&mut kh)
    for i0 in 0...<blockLen
        invariant pref _ =>
        ∀ q, q < pref.length → (bytes8Arr kb').getD q 0 = (hmacKeySpec (bytes8 key)).getD q 0 do
      kb[i0] := if i0 < hashLen then kh[i0] else 0
  else
    for i1 in 0...<blockLen
        invariant pref _ =>
        ∀ q, q < pref.length → (bytes8Arr kb').getD q 0 = (hmacKeySpec (bytes8 key)).getD q 0 do
      kb[i1] := if i1 < key.len then key[i1] else 0

mp prove hmacKey by
  mp_vcgen
  all_goals try exact ⟨by omega, by simpa [Slice.len] using key.bounded⟩
  mp_case obligation pre =>
    try have := Range.split_usize ‹_ = pref ++ _ :: suff›
    simp_all [hmacKey.Pre, sha256.Pre, sizeMax, Slice.len, decide_eq_true_eq]
    try omega
  mp_case loop_entry.i0 loop_entry.i1 => simp at *
  mp_case loop_step.i0.then =>
    intro q hq
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton, Slice.len, hmacKey.Pre, sha256.Post,
      decide_eq_true_eq] at *
    refine bytes8Arr_set_step ⟨‹_›, hinv, ?_⟩ hq
    rw [getD_hmacKeySpec _ pref.length (by omega),
      show (bytes8 key).length = key.toList.length by simp, ite_eq_left (by omega)]
    try
      rw [ite_eq_left (by omega : pref.length < 32), getD_bytes8Arr _ _ (by omega), h_sha256,
        show bytes8 x = bytes8 key by simp_all [bytes8]]
    try rw [ite_eq_right (by omega : ¬pref.length < 32)]
    try simp
  mp_case loop_step.i1.else =>
    intro q hq
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton, Slice.len, hmacKey.Pre,
      decide_eq_true_eq] at *
    refine bytes8Arr_set_step ⟨‹_›, hinv, ?_⟩ hq
    rw [getD_hmacKeySpec _ pref.length (by omega),
      show (bytes8 key).length = key.toList.length by simp, ite_eq_right (by omega)]
    try rw [ite_eq_left (by omega : pref.length < key.toList.length), getD_bytes8 _ _ (by omega)]
    try rw [ite_eq_right (by omega : ¬pref.length < key.toList.length)]
    simp
  mp_case loop_exit =>
    simp only [hmacKey.Post, length_range_usize] at *
    apply List.ext_getElem (by simp [length_hmacKeySpec])
    intro q h1 _
    have hqk : q < (hmacKeySpec (bytes8 key)).length := by
      rw [length_hmacKeySpec]
      simpa using h1
    rw [list_getElem_eq_getD _ q h1, hinv q (by simpa using h1), list_getElem_eq_getD _ q hqk]

set_option mp.autoProve false in
-- Compute RFC 2104 HMAC-SHA256 of `msg` under `key` into `out`.
public mp def hmacSha256 (key msg : &[Labeled ℓ UInt8])
  (out : &mut Arr (Labeled ℓ UInt8) hashLen) requires key.len ≤ maxLen ∧ msg.len ≤ maxLen ensures
  bytes8Arr out' = hmacSha256Spec (bytes8 key) (bytes8 msg) : Unit := do
  let mut kb : Arr (Labeled ℓ UInt8) blockLen := Vector.replicate 64 0
  hmacKey key (&mut kb)
  let mut ipad : Arr (Labeled ℓ UInt8) blockLen := Vector.replicate 64 0
  let mut opad : Arr (Labeled ℓ UInt8) blockLen := Vector.replicate 64 0
  for i in 0...<blockLen
      invariant pref _ =>
      ∀ q,
        q < pref.length →
          (bytes8Arr ipad').getD q 0 = (bytes8Arr kb).getD q 0 ^^^ 0x36 ∧
            (bytes8Arr opad').getD q 0 = (bytes8Arr kb).getD q 0 ^^^ 0x5c do
    ipad[i] := kb[i] ^^^ 0x36
    opad[i] := kb[i] ^^^ 0x5c
  let mut inner : Arr (Labeled ℓ UInt8) hashLen := Vector.replicate 32 0
  sha256Into (&ipad) msg (&mut inner)
  sha256Into (&opad) (&inner) (&mut out)

mp prove hmacSha256 by
  mp_vcgen
  all_goals try exact ⟨by omega, by simpa [Slice.len] using key.bounded⟩
  all_goals try exact ⟨by omega, by simpa [Slice.len] using msg.bounded⟩
  all_goals try exact ⟨by omega, by decide⟩
  mp_case loop_entry =>
    simp only [List.length_nil] at *
    omega
  mp_case loop_step =>
    intro q hq
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    try simp only [List.length_append, List.length_singleton] at hq
    by_cases hqc : q = pref.length
    · subst hqc
      constructor <;> simp only [bytes8Arr_set_getD, ite_true, UInt8.toNat_xor, getD_bytes8Arr] <;>
        simp
    · simp only [bytes8Arr_set_getD, ite_eq_right hqc]
      exact hinv q (by omega)
  mp_case
    loop_exit =>
    simp only [hmacSha256.Post, sha256Into.Post, hmacKey.Post, length_range_usize,
      hmacSha256Spec] at *
    rw [h_sha256Into_2, bytes8_slice_arr _ opad' (by assumption),
      bytes8_slice_arr _ _ (by assumption), h_sha256Into, bytes8_slice_arr _ ipad' (by assumption),
      bytes8_slice_eq _ msg (by assumption)]
    rw [bytes8Arr_eq_xor (length_hmacKeySpec _) fun q hq => by
        rw [(hinv q hq).2, h_hmacKey, bytes8_slice_eq _ key (by assumption)],
      bytes8Arr_eq_xor (length_hmacKeySpec _) fun q hq => by
        rw [(hinv q hq).1, h_hmacKey, bytes8_slice_eq _ key (by assumption)]]
  mp_case
    pre =>
    simp_all [hmacSha256.Pre, hmacKey.Pre, sha256Into.Pre, Slice.len, Slice.toList_toVector]
    try omega
  all_goals
    try obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    try simp only [hmacSha256.Pre, Slice.len] at *
    try unfold sizeMax at *
    omega

end Millipede.Lib.Crypto.Sha256

mp unit
