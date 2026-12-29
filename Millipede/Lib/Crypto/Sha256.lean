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
public abbrev maxLen : Nat := 1048576

/-- The bytes of one SHA-256 input block. -/
public abbrev blockLen : Nat := 64

/-- The bytes of a SHA-256 digest. -/
public abbrev hashLen : Nat := 32

/-- The rounds of the SHA-256 compression function and words of its schedule. -/
public abbrev roundCount : Nat := 64

/-- The longest `head` slice passed to `sha256Into`, one padded HMAC key block. -/
public abbrev headCap : Nat := 64

/-- The initial hash state as natural numbers. -/
@[expose] public def iv256 : List Nat :=
  [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- The 64 round constants `K_0 .. K_63` of FIPS 180-4 section 4.2.2. -/
@[expose] public def k256 : List Nat :=
  [0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
   0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
   0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
   0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The round constants table built at elaboration. -/
mp table kTab : Arr UInt64 roundCount := Arr.ofFn fun i => (k256.getD i 0).toUInt64

/-- Every entry of `kTab` matches `k256`. -/
public theorem kTab_toNat (i : Nat) (hi : i < 64) : kTab[i].toNat = k256.getD i 0 := by
  rw [kTab.get i hi]
  have hk : k256.getD i 0 < 2 ^ 64 := by revert i hi; decide
  simpa using Nat.mod_eq_of_lt hk

/-- Every constant in `kTab` fits in 32 bits. -/
public theorem kTab_lt (i : Nat) (hi : i < 64) : kTab[i].toNat < 2 ^ 32 := by
  rw [kTab_toNat i hi]; revert i hi; decide

/-! ## Reference specification -/

/-- Addition of two 32-bit words modulo `2^32`. -/
@[expose] public def add32 (a b : Nat) : Nat := (a + b) % 2 ^ 32

/-- Right rotation of a 32-bit word `x` by `n` bits, for `0 < n < 32`. -/
@[expose] public def rotr32 (x n : Nat) : Nat := x / 2 ^ n + x * 2 ^ (32 - n) % 2 ^ 32

/-- Bitwise complement of a 32-bit word. -/
@[expose] public def not32 (x : Nat) : Nat := 2 ^ 32 - 1 - x

/-- The choice function `Ch` of FIPS 180-4 section 4.1.2. -/
@[expose] public def ch32 (x y z : Nat) : Nat := (x &&& y) ^^^ (not32 x &&& z)

/-- The majority function `Maj` of FIPS 180-4 section 4.1.2. -/
@[expose] public def maj32 (x y z : Nat) : Nat := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- The upper-case `Sigma_0` function of FIPS 180-4 section 4.1.2. -/
@[expose] public def bigSigma0 (x : Nat) : Nat := rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

/-- The upper-case `Sigma_1` function of FIPS 180-4 section 4.1.2. -/
@[expose] public def bigSigma1 (x : Nat) : Nat := rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

/-- The lower-case `sigma_0` function of FIPS 180-4 section 4.1.2. -/
@[expose] public def smallSigma0 (x : Nat) : Nat := rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x / 2 ^ 3)

/-- The lower-case `sigma_1` function of FIPS 180-4 section 4.1.2. -/
@[expose] public def smallSigma1 (x : Nat) : Nat := rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x / 2 ^ 10)

/-- The number whose big-endian bytes are `l`. -/
@[expose] public def beNum (l : List Nat) : Nat := l.foldl (fun acc b => acc * 256 + b) 0

/-- The `n` big-endian bytes of `v`, dropping higher bytes. -/
@[expose] public def beBytes : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => beBytes n (v / 256) ++ [v % 256]

/-- Sixteen-bit-aligned groups of four big-endian bytes read as 32-bit words. -/
@[expose] public def beWords4 : List Nat → List Nat
  | b0 :: b1 :: b2 :: b3 :: rest => beNum [b0, b1, b2, b3] :: beWords4 rest
  | _ => []

/-- Big-endian byte serialization of a list of 32-bit words. -/
@[expose] public def serializeBE4 (ws : List Nat) : List Nat := ws.flatMap (beBytes 4)

/-- Word `i` of a list of 32-bit words, or zero past its end. -/
@[expose] public def word32 (s : List Nat) (i : Nat) : Nat := s.getD i 0

/-- The 32-bit natural numbers of a vector of `UInt32` values. -/
@[expose] public def nats32 {n : Nat} (v : Vector UInt32 n) : List Nat :=
  v.toList.map UInt32.toNat

/-- One step of the message schedule expansion at index `t`. -/
@[expose] public def scheduleStep (w : List Nat) (t : Nat) : List Nat :=
  let v := add32 (add32 (smallSigma1 (w.getD (t - 2) 0)) (w.getD (t - 7) 0))
    (add32 (smallSigma0 (w.getD (t - 15) 0)) (w.getD (t - 16) 0))
  w.set t v

/-- Iterated message schedule expansion for `n` steps from index `t`. -/
@[expose] public def scheduleGo : Nat → Nat → List Nat → List Nat
  | _, 0, w => w
  | t, n + 1, w => scheduleGo (t + 1) n (scheduleStep w t)

/-- The 64-word message schedule expanded from the 16 words of a block. -/
@[expose] public def sha256Schedule (m : List Nat) : List Nat :=
  scheduleGo 16 48 (m ++ List.replicate 48 0)

/-- One round `t` of SHA-256 compression using schedule word `wt` and constant `kt`. -/
@[expose] public def sha256Round (st : List Nat) (wt kt : Nat) : List Nat :=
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
@[expose] public def sha256Rounds (w : List Nat) : Nat → List Nat → List Nat
  | 0, st => st
  | n + 1, st => sha256Round (sha256Rounds w n st) (word32 w n) (k256.getD n 0)

/-- The SHA-256 compression function on 8-word state `h` and 16-word block `m`. -/
@[expose] public def sha256Compress (h m : List Nat) : List Nat :=
  List.zipWith add32 h (sha256Rounds (sha256Schedule m) 64 h)

/-- The number of zero bytes added between `0x80` and the 8-byte bit length. -/
@[expose] public def sha256PadZeros (n : Nat) : Nat := (64 - (n + 9) % 64) % 64

/-- The FIPS 180-4 section 5.1.1 padding of a byte list `msg`. -/
@[expose] public def sha256Pad (msg : List Nat) : List Nat :=
  msg ++ [0x80] ++ List.replicate (sha256PadZeros msg.length) 0 ++ beBytes 8 (8 * msg.length)

/-- Compression of `n` consecutive 64-byte blocks of `d` starting from state `h`. -/
@[expose] public def sha256Blocks : Nat → List Nat → List Nat → List Nat
  | 0, _, h => h
  | n + 1, d, h => sha256Blocks n (d.drop 64) (sha256Compress h (beWords4 (d.take 64)))

/-- The SHA-256 digest of a list of bytes `msg` under FIPS 180-4. -/
@[expose] public def sha256Spec (msg : List Nat) : List Nat :=
  let padded := sha256Pad msg
  serializeBE4 (sha256Blocks (padded.length / 64) padded iv256)

/-- The 64-byte block-sized key derived by RFC 2104 for HMAC-SHA256. -/
@[expose] public def hmacKeySpec (key : List Nat) : List Nat :=
  let k0 := if 64 < key.length then sha256Spec key else key
  k0 ++ List.replicate (64 - k0.length) 0

/-- The HMAC-SHA256 tag of `msg` under `key` per RFC 2104 and RFC 4231. -/
@[expose] public def hmacSha256Spec (key msg : List Nat) : List Nat :=
  let kp := hmacKeySpec key
  sha256Spec (kp.map (· ^^^ 0x5c) ++ sha256Spec (kp.map (· ^^^ 0x36) ++ msg))

/-! ## Word and byte lemmas -/

/-- The natural-number sum of two `UInt32` values is `add32`. -/
public theorem toNat_add32 (a b : UInt32) : (a + b).toNat = add32 a.toNat b.toNat := UInt32.toNat_add a b

public theorem rotr32_eq (x n : Nat) (hx : x < 2 ^ 32) (hn0 : 0 < n) (hn : n < 32) :
    (x >>> n ||| x <<< (32 - n) % 2 ^ 32) = rotr32 x n := by
  have hpow : 2 ^ 32 = 2 ^ n * 2 ^ (32 - n) := by rw [← Nat.pow_add]; congr 1; omega
  have hdiv : x / 2 ^ n < 2 ^ (32 - n) := by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hpow]; exact hx
  have hmod : x * 2 ^ (32 - n) % 2 ^ 32 = (x % 2 ^ n) * 2 ^ (32 - n) := by rw [hpow, Nat.mul_mod_mul_right]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.or_comm, hmod, ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt hdiv, Nat.shiftLeft_eq, ← hmod, Nat.add_comm, rotr32]

public theorem toNat_rotr32 (x n : UInt32) (hn0 : 0 < n.toNat) (hn : n.toNat < 32) :
    ((x >>> n) ||| (x <<< (32 - n))).toNat = rotr32 x.toNat n.toNat := by
  have hsub : (32 - n).toNat = 32 - n.toNat := UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)
  rw [UInt32.toNat_or, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft, hsub,
    show n.toNat % 32 = n.toNat from Nat.mod_eq_of_lt hn, show (32 - n.toNat) % 32 = 32 - n.toNat from Nat.mod_eq_of_lt (by omega)]
  exact rotr32_eq x.toNat n.toNat x.toNat_lt hn0 hn

public theorem scheduleGo_succ (t n : Nat) (w : List Nat) :
    scheduleGo t (n + 1) w = scheduleStep (scheduleGo t n w) (t + n) := by
  induction n generalizing t w with | zero => simp [scheduleGo] | succ n ih =>
    rw [scheduleGo, ih (t + 1) (scheduleStep w t), scheduleGo, Nat.add_assoc, Nat.add_comm 1 n]

private theorem getD_list_set (l : List Nat) (i v j : Nat) (hi : i < l.length) :
    (l.set i v).getD j 0 = if j = i then v else l.getD j 0 := by
  by_cases h : j = i
  · subst h; simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]
  · simp [List.getD_eq_getElem?_getD, h, List.getElem?_set_ne (Ne.symm h)]

private theorem scheduleStep_congr (t : Nat) (w1 w2 : List Nat) (hl1 : w1.length = 64) (hl2 : w2.length = 64)
    (ht : 16 ≤ t) (ht64 : t < 64) (heq : ∀ j, j < t → w1.getD j 0 = w2.getD j 0) :
    ∀ j, j < t + 1 → (scheduleStep w1 t).getD j 0 = (scheduleStep w2 t).getD j 0 := by
  intro j hj; simp only [scheduleStep]
  rw [getD_list_set w1 t _ j (by omega), getD_list_set w2 t _ j (by omega)]
  by_cases hjt : j = t
  · subst hjt; simp only [ite_true, heq (j - 2) (by omega), heq (j - 7) (by omega), heq (j - 15) (by omega), heq (j - 16) (by omega)]
  · rw [ite_eq_right hjt, ite_eq_right hjt]; exact heq j (by omega)

public theorem scheduleGo_congr (t n : Nat) (w1 w2 : List Nat)
    (hl1 : w1.length = 64) (hl2 : w2.length = 64) (ht : 16 ≤ t) (htn : t + n ≤ 64)
    (heq : ∀ j, j < t → w1.getD j 0 = w2.getD j 0) :
    ∀ j, j < t + n → (scheduleGo t n w1).getD j 0 = (scheduleGo t n w2).getD j 0 := by
  induction n generalizing t w1 w2 with | zero => exact heq | succ n ih =>
    intro j hj; exact ih (t + 1) (scheduleStep w1 t) (scheduleStep w2 t) (by simp [scheduleStep, hl1])
      (by simp [scheduleStep, hl2]) (by omega) (by omega) (scheduleStep_congr t w1 w2 hl1 hl2 ht (by omega) heq) j (by omega)

public theorem length_scheduleGo (t n : Nat) (w : List Nat) : (scheduleGo t n w).length = w.length := by
  induction n generalizing t w <;> simp_all [scheduleGo, scheduleStep]

public theorem scheduleGo_eq_sha256Schedule (w m : List Nat) (hw : w.length = 64)
    (hm : m.length = 16) (h16 : ∀ j, j < 16 → w.getD j 0 = m.getD j 0) : scheduleGo 16 48 w = sha256Schedule m := by
  have hlen : (scheduleGo 16 48 w).length = (sha256Schedule m).length := by
    rw [sha256Schedule, length_scheduleGo, length_scheduleGo, hw, List.length_append, List.length_replicate, hm]
  apply List.ext_getElem hlen; intro j hj1 hj2
  have hj64 : j < 64 := by simpa [length_scheduleGo, hw] using hj1
  have hc := scheduleGo_congr 16 48 w (m ++ List.replicate 48 0) hw (by simp [hm]) (by omega) (by omega)
    (fun k hk => by rw [h16 k hk, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]) j hj64
  dsimp only [sha256Schedule] at hj2 ⊢
  rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] at hc

@[simp] public theorem nats32_set {n : Nat} (v : Vector UInt32 n) (i : Nat) (x : UInt32) (h : i < n) :
    nats32 (v.set i x h) = (nats32 v).set i x.toNat := by simp [nats32, Vector.toList_set, List.map_set]

public theorem toNat32_getElem {n : Nat} (v : Vector UInt32 n) (i : Nat) (h : i < n) :
    v[i].toNat = word32 (nats32 v) i := by simp [nats32, word32, List.getD_eq_getElem?_getD, h]

public theorem nats32_eight (h : Vector UInt32 8) :
    nats32 h = [h[0].toNat, h[1].toNat, h[2].toNat, h[3].toNat, h[4].toNat, h[5].toNat, h[6].toNat, h[7].toNat] := by
  apply List.ext_getElem (by simp [nats32]); intro j h1 _; simp only [nats32, List.length_map, Vector.length_toList] at h1
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> first | (simp [nats32]; done) | omega

public theorem nats32_eq_zipWith {n : Nat} {b s t : Vector UInt32 n} (h : ∀ j (hj : j < n), b[j] = s[j] + t[j]) :
    nats32 b = List.zipWith add32 (nats32 s) (nats32 t) := by
  apply List.ext_getElem (by simp [nats32]); intro j h1 _; simp only [nats32, List.length_map, Vector.length_toList] at h1; simp [nats32, h j h1, add32]

public theorem toNat_be32 (b0 b1 b2 b3 : UInt8) :
    ((((b0.toUInt32 <<< 8 ||| b1.toUInt32) <<< 8 ||| b2.toUInt32) <<< 8) ||| b3.toUInt32).toNat = beNum [b0.toNat, b1.toNat, b2.toNat, b3.toNat] := by
  have step : ∀ (acc : UInt32) (b : UInt8), acc.toNat < 2 ^ 24 → (acc <<< 8 ||| b.toUInt32).toNat = acc.toNat * 256 + b.toNat := fun acc b hacc => by
    have hs : (acc <<< 8).toNat = acc.toNat <<< 8 := by rw [UInt32.toNat_shiftLeft, show (8 : UInt32).toNat % 32 = 8 from rfl, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
    rw [UInt32.toNat_or, hs, UInt8.toNat_toUInt32, ← Nat.shiftLeft_add_eq_or_of_lt b.toNat_lt, Nat.shiftLeft_eq]
  have h1 := step b0.toUInt32 b1 (by simp only [UInt8.toNat_toUInt32]; exact Nat.lt_trans b0.toNat_lt (by decide))
  have h2 := step _ b2 (by rw [h1]; have := b0.toNat_lt; have := b1.toNat_lt; simp [UInt8.toNat_toUInt32]; omega)
  rw [step _ b3 (by rw [h2, h1]; have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; simp [UInt8.toNat_toUInt32]; omega), h2, h1]; simp [beNum]

@[simp] public theorem length_beBytes (n v : Nat) : (beBytes n v).length = n := by induction n generalizing v <;> simp_all [beBytes]

public theorem getD_beBytes (n v j : Nat) : (beBytes n v).getD j 0 = if j < n then v / 256 ^ (n - 1 - j) % 256 else 0 := by
  induction n generalizing v j with | zero => simp [beBytes] | succ n ih =>
    rw [beBytes]; by_cases hj : j < n
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hj]), ← List.getD_eq_getElem?_getD, ih, ite_eq_left hj, ite_eq_left (by omega),
        Nat.div_div_eq_div_mul, show 256 * 256 ^ (n - 1 - j) = 256 ^ (n - j) from by rw [← Nat.pow_succ']; congr 1; omega, show n + 1 - 1 - j = n - j by omega]
    · by_cases hjn : j = n
      · subst hjn; simp [List.getD_eq_getElem?_getD]
      · obtain ⟨k, hk⟩ : ∃ k, j - n = k + 1 := ⟨j - n - 1, by omega⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega), length_beBytes, hk]; simp [show ¬(j < n + 1) by omega]

@[simp] public theorem length_serializeBE4 (ws : List Nat) : (serializeBE4 ws).length = 4 * ws.length := by induction ws <;> simp_all [serializeBE4] <;> omega

public theorem getD_serializeBE4 (ws : List Nat) (j : Nat) : (serializeBE4 ws).getD j 0 = ws.getD (j / 4) 0 / 256 ^ (3 - j % 4) % 256 := by
  induction ws generalizing j with | nil => simp [serializeBE4] | cons w ws ih =>
    rw [show serializeBE4 (w :: ws) = beBytes 4 w ++ serializeBE4 ws from rfl]; by_cases hj : j < 4
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hj]), ← List.getD_eq_getElem?_getD, getD_beBytes, ite_eq_left hj]; simp [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 4 := ⟨j - 4, by omega⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), length_beBytes, Nat.add_sub_cancel, ← List.getD_eq_getElem?_getD, ih, Nat.add_div_right _ (by decide), Nat.add_mod_right]; rfl

public theorem getD_beWords4 (d : List Nat) (hd : d.length = 64) (k : Nat) (hk : k < 16) :
    (beWords4 d).getD k 0 = beNum [d.getD (4 * k) 0, d.getD (4 * k + 1) 0, d.getD (4 * k + 2) 0, d.getD (4 * k + 3) 0] := by
  have gen : ∀ (n : Nat) (l : List Nat) (k : Nat), 4 * n ≤ l.length → k < n →
      (beWords4 l).getD k 0 = beNum [l.getD (4 * k) 0, l.getD (4 * k + 1) 0, l.getD (4 * k + 2) 0, l.getD (4 * k + 3) 0] := fun n => by
    induction n with | zero => intro _ _ _ hk; omega | succ n ih =>
      intro l k hl hk; rcases l with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> try (simp only [List.length] at hl; omega)
      cases k
      · simp [beWords4]
      · simp only [beWords4, List.getD_cons_succ]; rw [ih _ _ (by simp at hl; omega) (by omega)]; simp [Nat.mul_add]
  exact gen 16 d k (by omega) hk

public theorem sha256Blocks_succ (j : Nat) (d h : List Nat) :
    sha256Blocks (j + 1) d h = sha256Compress (sha256Blocks j d h) (beWords4 ((d.drop (64 * j)).take 64)) := by
  induction j generalizing d h with | zero => simp [sha256Blocks] | succ j ih =>
    rw [sha256Blocks, ih (d.drop 64) _, sha256Blocks, List.drop_drop, show 64 + 64 * j = 64 * (j + 1) by omega]

public theorem sha256Blocks_append (k m : Nat) (a b h : List Nat) (ha : a.length = 64 * k) :
    sha256Blocks (k + m) (a ++ b) h = sha256Blocks m b (sha256Blocks k a h) := by
  induction k generalizing a h with | zero => obtain rfl : a = [] := List.length_eq_zero_iff.mp (by omega); simp [sha256Blocks] | succ k ih =>
    rw [Nat.add_right_comm, sha256Blocks, sha256Blocks, List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
    exact ih (a.drop 64) _ (by simp [ha]; omega)

public theorem sha256Blocks_take (j b : Nat) (d h : List Nat) (hjb : j ≤ b) :
    sha256Blocks j (d.take (64 * b)) h = sha256Blocks j d h := by
  induction j generalizing d b h with | zero => simp [sha256Blocks] | succ j ih =>
    have hb : 1 ≤ b := by omega
    rw [sha256Blocks, sha256Blocks, List.take_take, Nat.min_eq_left (by omega), show (d.take (64 * b)).drop 64 = (d.drop 64).take (64 * (b - 1)) by rw [List.drop_take]; congr 1; omega]
    exact ih (b - 1) (d.drop 64) _ (by omega)

public theorem sha256PadZeros_cases (n : Nat) :
    (n % 64 < 56 → sha256PadZeros n = 55 - n % 64) ∧ (56 ≤ n % 64 → sha256PadZeros n = 119 - n % 64) := by
  have := Nat.div_add_mod n 64; have := Nat.mod_lt n (by decide : 0 < 64); simp only [sha256PadZeros]; constructor <;> intro h
  · by_cases h55 : n % 64 = 55
    · rw [show n + 9 = 64 * (n / 64 + 1) by omega, Nat.mul_mod_right]; omega
    · rw [show n + 9 = 64 * (n / 64) + (n % 64 + 9) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show n + 9 = 64 * (n / 64 + 1) + (n % 64 - 55) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega

public theorem sha256Pad_blocks (msg : List Nat) :
    (sha256Pad msg).length / 64 = msg.length / 64 + if msg.length % 64 < 56 then 1 else 2 := by
  have hlen : (sha256Pad msg).length = msg.length + 1 + sha256PadZeros msg.length + 8 := by simp [sha256Pad]; omega
  have := Nat.div_add_mod msg.length 64; have ⟨hlt, hge⟩ := sha256PadZeros_cases msg.length
  by_cases hc : msg.length % 64 < 56
  · rw [hlen, hlt hc, ite_eq_left hc, show msg.length + 1 + (55 - msg.length % 64) + 8 = 64 * (msg.length / 64 + 1) by omega, Nat.mul_div_right _ (by decide)]
  · rw [hlen, hge (by omega), ite_eq_right hc, show msg.length + 1 + (119 - msg.length % 64) + 8 = 64 * (msg.length / 64 + 2) by omega, Nat.mul_div_right _ (by decide)]

public theorem sha256Blocks_pad_split (msg : List Nat) :
    sha256Blocks ((sha256Pad msg).length / 64) (sha256Pad msg) iv256 =
      sha256Blocks (if msg.length % 64 < 56 then 1 else 2)
        (msg.drop (64 * (msg.length / 64)) ++ [0x80] ++ List.replicate (sha256PadZeros msg.length) 0 ++ beBytes 8 (8 * msg.length))
        (sha256Blocks (msg.length / 64) msg iv256) := by
  have hsplit : sha256Pad msg = msg.take (64 * (msg.length / 64)) ++
      (msg.drop (64 * (msg.length / 64)) ++ [0x80] ++ List.replicate (sha256PadZeros msg.length) 0 ++ beBytes 8 (8 * msg.length)) := by
    simp only [sha256Pad, ← List.append_assoc, List.take_append_drop]
  rw [sha256Pad_blocks, hsplit, sha256Blocks_append (msg.length / 64) _ _ _ _ (by simp [List.length_take]; omega), sha256Blocks_take _ _ _ _ (Nat.le_refl _)]

/-! ## Constant-time 32-bit primitives -/

variable {ℓ : Secrecy}

set_option mp.autoProve false in
-- Right rotation of a 32-bit word `x` by `n` bits.
mp def inline mpRotr32 (x : Labeled ℓ UInt32) (n : UInt32) requires 0 < n ∧ n < 32
    ensures result = rotr32 x n : Labeled ℓ UInt32 := (x >>> n) ||| (x <<< (32 - n))

mp prove mpRotr32 by
  mp_vcgen
  mp_case post => simp only [mpRotr32.Pre, mpRotr32.Post, Scalar.toNat_u32] at *; exact toNat_rotr32 x n (by omega) (by omega)
  all_goals simp only [mpRotr32.Pre, Scalar.toNat_u32] at *; (try rw [UInt32.toNat_sub_of_le 32 n (by rw [UInt32.le_iff_toNat_le]; simp; omega)] at *); simp at *; exfalso; omega

/-! ## Message schedule and compression -/

set_option mp.autoProve false in
-- Expand words 16 through 63 of the message schedule `w` in place.
mp def expandSchedule (w : &mut Arr (Labeled ℓ UInt32) roundCount)
    ensures ∀ m, m.length = 16 → (∀ j, j < 16 → word32 (nats32 w) j = m.getD j 0) →
      nats32 w' = sha256Schedule m : Unit := do
  for t in 16...<roundCount invariant pref _ => nats32 w' = scheduleGo 16 pref.length (nats32 w) do
    let w2 := w[t - 2]; let w15 := w[t - 15]
    let s1 := mpRotr32 w2 17 ^^^ mpRotr32 w2 19 ^^^ (w2 >>> 10)
    let s0 := mpRotr32 w15 7 ^^^ mpRotr32 w15 18 ^^^ (w15 >>> 3)
    w[t] := s1 +% w[t - 7] +% (s0 +% w[t - 16])

mp prove expandSchedule by
  mp_vcgen
  mp_case loop_entry => rfl
  mp_case loop_step =>
    obtain ⟨ht, -⟩ := Range.split_eq hsplit; simp only [Scalar.toNat_usize] at ht
    rw [List.length_append, List.length_singleton, scheduleGo_succ, ← hinv, scheduleStep, nats32_set]
    simp only [mpRotr32.Post] at *
    simp only [toNat_add32, UInt32.toNat_xor, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
      show (17 : UInt32).toNat = 17 from rfl, show (19 : UInt32).toNat = 19 from rfl, show (10 : UInt32).toNat % 32 = 10 from rfl,
      show (7 : UInt32).toNat = 7 from rfl, show (18 : UInt32).toNat = 18 from rfl, show (3 : UInt32).toNat % 32 = 3 from rfl, *]
    simp only [toNat32_getElem, word32, smallSigma1, smallSigma0, hinv]
  mp_case loop_exit =>
    simp only [expandSchedule.Post, Range.toList, List.length_map, List.length_range', Scalar.toNat_usize, Nat.reduceSub] at *
    intro m hm h16; rw [hinv, scheduleGo_eq_sha256Schedule (nats32 w) m (by simp [nats32]) hm fun j hj => by simpa [word32] using h16 j hj]
  all_goals (try have := Range.split_eq ‹_ = _ ++ _ :: _›; try simp only [Scalar.toNat_usize] at *)
  all_goals simp_all [mpRotr32.Pre, Scalar.toNat_u32]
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
    nats32 ((((((((h.set 0 (h[0] + a)).set 1 (h[1] + b)).set 2 (h[2] + c)).set 3 (h[3] + d)).set
      4 (h[4] + e)).set 5 (h[5] + f)).set 6 (h[6] + g)).set 7 (h[7] + hh)) =
      List.zipWith add32 (nats32 h)
        [a.toNat, b.toNat, c.toNat, d.toNat, e.toNat, f.toNat, g.toNat, hh.toNat] := by
  simp only [nats32_set]
  rw [nats32_eight h]
  simp only [List.set_cons_zero, List.set_cons_succ, List.zipWith_cons_cons, List.zipWith_nil_left,
    toNat_add32]

set_option mp.autoProve false in
-- Compress the expanded 64-word schedule `w` into the 8-word hash state `h`.
public mp def compress (h : &mut Arr (Labeled ℓ UInt32) 8)
    (w : &Arr (Labeled ℓ UInt32) roundCount) (k : &Arr UInt64 roundCount) requires k = kTab
    ensures nats32 h' = List.zipWith add32 (nats32 h) (sha256Rounds (nats32 w) 64 (nats32 h)) : Unit := do
  let mut a := h[0]
  let mut b := h[1]
  let mut c := h[2]
  let mut d := h[3]
  let mut e := h[4]
  let mut f := h[5]
  let mut g := h[6]
  let mut hh := h[7]
  for t in 0...<roundCount invariant pref _ =>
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
  mp_case loop_entry =>
    rw [List.length_nil, sha256Rounds, nats32_eight]
  mp_case loop_step =>
    obtain ⟨ht, _⟩ := Range.split_usize hsplit
    simp only [compress.Pre, mpBigSigma0.Post, mpBigSigma1.Post] at *
    first
      | (exfalso; omega)
      | (exfalso; subst_vars; have := kTab_lt _ (by omega); omega)
      | (rw [List.length_append, List.length_singleton, sha256Rounds, ← hinv, sha256Round]
         simp only [word32, List.getD_cons_zero, List.getD_cons_succ, toNat32_getElem,
           UInt64.toNat_toUInt32, ‹k = kTab›, ht, ch32, maj32, not32, -UInt32.toNat_add,
           toNat_add32, UInt32.toNat_xor, UInt32.toNat_and, UInt32.toNat_not,
           h_mpBigSigma0, h_mpBigSigma1]
         rw [Nat.mod_eq_of_lt (kTab_lt _ (by omega)), kTab_toNat _ (by omega)])
  mp_case loop_exit =>
    simp only [compress.Post, length_range_usize, Vector.getElem_set, Nat.reduceEqDiff,
      ↓reduceIte] at *
    rw [nats32_add_eight, hinv]
  all_goals first
    | (simp_all [compress.Pre, mpBigSigma0.Pre, mpBigSigma1.Pre]; done)
    | (obtain ⟨rfl, _⟩ := Range.split_usize hsplit; simp only [compress.Pre] at *; subst_vars;
       have := kTab_lt pref.length (by omega); omega)

/-! ## Byte stream, padding, SHA-256, and HMAC-SHA256 -/

/-- Natural-number byte list of a byte slice. -/
@[expose] public def bytes8 (s : Slice UInt8) : List Nat := s.toList.map UInt8.toNat

/-- Natural-number byte list of a fixed-size byte vector. -/
@[expose] public def bytes8Arr {n : Nat} (a : Vector UInt8 n) : List Nat := a.toList.map UInt8.toNat

@[simp] public theorem length_bytes8 (s : Slice UInt8) : (bytes8 s).length = s.toList.length := by simp [bytes8]

@[simp] public theorem length_bytes8Arr {n : Nat} (a : Vector UInt8 n) : (bytes8Arr a).length = n := by simp [bytes8Arr]

@[simp] public theorem bytes8Arr_set {n : Nat} (a : Vector UInt8 n) (i : Nat) (x : UInt8) (h : i < n) :
    bytes8Arr (a.set i x h) = (bytes8Arr a).set i x.toNat := by simp [bytes8Arr, Vector.toList_set, List.map_set]

public theorem getD_bytes8 (s : Slice UInt8) (i : Nat) (h : i < s.toList.length) :
    (s.toVector[i]'(by simpa [Slice.len] using h)).toNat = (bytes8 s).getD i 0 := by
  simp only [bytes8, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h,
    Option.map_some, Option.getD_some, ← Vector.getElem_toList (by simpa [Slice.len, Slice.toList_toVector] using h), Slice.toList_toVector]
public theorem getD_bytes8Arr {n : Nat} (a : Vector UInt8 n) (i : Nat) (h : i < n) : a[i].toNat = (bytes8Arr a).getD i 0 := by simp [bytes8Arr, List.getD_eq_getElem?_getD, h]
public theorem and_255_eq_mod (n : Nat) : n &&& 255 = n % 256 := by simpa using Nat.and_two_pow_sub_one_eq_mod n 8
public theorem pow_eight_eq (k : Nat) : 2 ^ (8 * k) = 256 ^ k := by rw [Nat.pow_mul]
public theorem toNat_u32Byte (w s : UInt32) (hs : s.toNat < 32) : ((w >>> s &&& 255).toUInt8).toNat = w.toNat / 2 ^ s.toNat % 256 := by
  rw [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight, Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow, show (255 : UInt32).toNat = 255 from rfl, and_255_eq_mod, Nat.mod_mod]
private theorem toNat_u32Byte0 (w : UInt32) : ((w &&& 255).toUInt8).toNat = w.toNat / 2 ^ 0 % 256 := by simpa using toNat_u32Byte w 0 (by decide)
public theorem toNat_u64Byte (w s : UInt64) (hs : s.toNat < 64) : ((w >>> s &&& 255).toUInt8).toNat = w.toNat / 2 ^ s.toNat % 256 := by
  rw [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow, show (255 : UInt64).toNat = 255 from rfl, and_255_eq_mod, Nat.mod_mod]
public theorem length_sha256Spec (msg : List Nat) : (sha256Spec msg).length = 32 := by
  have lenR : ∀ w n h, (h : List Nat).length = 8 → (sha256Rounds w n h).length = 8 := fun w n _ hl => by cases n <;> simp [sha256Rounds, sha256Round, hl]
  have lenB : ∀ n d h, h.length = 8 → (sha256Blocks n d h).length = 8 := fun n => by
    induction n with | zero => exact fun _ _ hl => hl | succ n ih => exact fun d h hl => ih _ _ (by simp [sha256Compress, hl, lenR _ _ _ hl])
  rw [sha256Spec, length_serializeBE4, lenB _ _ _ (by simp [iv256])]
@[simp] private theorem bytes8Arr_set_getD {n : Nat} (a : Vector UInt8 n) (i : Nat) (x : UInt8) (q : Nat) (hi : i < n) :
    (bytes8Arr (a.set i x hi)).getD q 0 = if q = i then x.toNat else (bytes8Arr a).getD q 0 := by
  by_cases h : q = i
  · simp [bytes8Arr_set, List.getD_eq_getElem?_getD, h, hi]
  · simp [bytes8Arr_set, List.getD_eq_getElem?_getD, h, List.getElem?_set_ne (Ne.symm h)]
private theorem bytes8Arr_set_step {n i q : Nat} (a : Vector UInt8 n) (x : UInt8) (hi : i < n)
    (P : Nat → Nat) (hq : q < i + 1) (hinv : ∀ j, j < i → (bytes8Arr a).getD j 0 = P j) (hnew : x.toNat = P i) :
    (bytes8Arr (a.set i x hi)).getD q 0 = P q := by
  by_cases h : q = i
  · subst h; rw [bytes8Arr_set_getD, ite_eq_left rfl, hnew]
  · rw [bytes8Arr_set_getD, ite_eq_right h]; exact hinv q (by omega)
private theorem list_getElem_eq_getD (l : List Nat) (q : Nat) (hq : q < l.length) : l[q] = l.getD q 0 := by simp [List.getD_eq_getElem?_getD, hq]
private theorem getD_drop (l : List Nat) (off q : Nat) : (l.drop off).getD q 0 = l.getD (off + q) 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
private theorem length_drop_blocks64 (l : List Nat) : (l.drop (64 * (l.length / 64))).length = l.length % 64 := by simp only [List.length_drop]; have := Nat.div_add_mod l.length 64; omega
private theorem block_eq_take_drop (blk : Vector UInt8 64) (msg : List Nat) (off : Nat) (hoff : off + 64 ≤ msg.length)
    (h : ∀ q, q < 64 → (bytes8Arr blk).getD q 0 = msg.getD (off + q) 0) : bytes8Arr blk = (msg.drop off).take 64 := by
  apply List.ext_getElem (by simp; omega); intro q h1 _
  rw [list_getElem_eq_getD _ q h1, h q (by simpa using h1), List.getElem_take, List.getElem_drop, ← list_getElem_eq_getD msg (off + q) (by simp at h1; omega)]
private theorem replicate_append (a b x : Nat) : List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with | zero => simp | succ a ih => rw [Nat.succ_add, List.replicate, List.replicate, ih, List.cons_append]

private theorem tail_pad_eq (blk : Vector UInt8 64) (msg : List Nat) (h : ∀ q, q < 64 → (bytes8Arr blk).getD q 0 =
      if q < msg.length % 64 then msg.getD (msg.length / 64 * 64 + q) 0 else if q = msg.length % 64 then 0x80 else 0) :
    bytes8Arr blk = msg.drop (64 * (msg.length / 64)) ++ [0x80] ++ List.replicate (63 - (msg.drop (64 * (msg.length / 64))).length) 0 := by
  have hrlen := length_drop_blocks64 msg; have hlt64 := Nat.mod_lt msg.length (by decide : 0 < 64)
  apply List.ext_getElem (by simp [hrlen]; omega); intro q h1 _; simp only [length_bytes8Arr] at h1
  rw [list_getElem_eq_getD _ q (by simp [h1]), h q h1]
  by_cases hq1 : q < msg.length % 64
  · rw [ite_eq_left hq1, Nat.mul_comm (msg.length / 64) 64, ← getD_drop, List.getElem_append_left (by simp [hrlen]; omega),
      List.getElem_append_left (by simp [hrlen]; omega), ← list_getElem_eq_getD _ q (by rw [hrlen]; exact hq1)]
  · by_cases hq2 : q = msg.length % 64
    · subst hq2; rw [ite_eq_right hq1, ite_eq_left rfl, List.getElem_append_left (by simp [hrlen]), List.getElem_append_right (by simp [hrlen])]; simp
    · rw [ite_eq_right hq1, ite_eq_right hq2, List.getElem_append_right (by simp [hrlen]; omega), List.getElem_replicate]

private theorem sha256Into_tail1 (msg : List Nat) (blk : Vector UInt8 64) (hcap : msg.length / 64 ≤ 16385)
    (hlt56 : msg.length % 64 < 56) (hblk : ∀ q, q < 64 → (bytes8Arr blk).getD q 0 =
      if q < msg.length % 64 then msg.getD (msg.length / 64 * 64 + q) 0 else if q = msg.length % 64 then 0x80 else 0)
    (tot64 : UInt64) (htot : tot64.toNat = msg.length) :
    serializeBE4 (sha256Compress (sha256Blocks (min 16385 (msg.length / 64)) msg iv256)
      (beWords4 ((bytes8Arr blk).take 56 ++ beBytes 8 (8 * tot64.toNat)))) = sha256Spec msg := by
  have hrlen := length_drop_blocks64 msg
  have htake : (bytes8Arr blk).take 56 = msg.drop (64 * (msg.length / 64)) ++ [0x80] ++ List.replicate (55 - (msg.drop (64 * (msg.length / 64))).length) 0 := by
    rw [tail_pad_eq blk msg hblk]; apply List.ext_getElem (by simp; omega); intro q h1 _; simp only [List.getElem_take]
    by_cases hlt : q < (msg.drop (64 * (msg.length / 64))).length + 1
    · simp only [List.getElem_append_left (show q < (msg.drop (64 * (msg.length / 64)) ++ [0x80]).length by simp; omega)]
    · simp only [List.getElem_append_right (show (msg.drop (64 * (msg.length / 64)) ++ [0x80]).length ≤ q by simp; omega), List.getElem_replicate]
  rw [sha256Spec, sha256Blocks_pad_split, htake, htot, Nat.min_eq_right hcap, (sha256PadZeros_cases msg.length).1 hlt56,
    ite_eq_left hlt56, ← hrlen, sha256Blocks, sha256Blocks, List.take_of_length_le (by simp [length_beBytes, hrlen]; omega)]

private theorem sha256Into_tail2 (msg : List Nat) (blk0 blk : Vector UInt8 64) (hcap : msg.length / 64 ≤ 16385)
    (hge56 : 56 ≤ msg.length % 64) (hinv0 : ∀ q, q < 64 → (bytes8Arr blk0).getD q 0 =
      if q < msg.length % 64 then msg.getD (msg.length / 64 * 64 + q) 0 else if q = msg.length % 64 then 0x80 else 0)
    (hinv : ∀ q, q < 56 → (bytes8Arr blk).getD q 0 = 0) (tot64 : UInt64) (htot : tot64.toNat = msg.length) :
    serializeBE4 (sha256Compress (sha256Compress (sha256Blocks (min 16385 (msg.length / 64)) msg iv256)
      (beWords4 (bytes8Arr blk0))) (beWords4 ((bytes8Arr blk).take 56 ++ beBytes 8 (8 * tot64.toNat)))) = sha256Spec msg := by
  have hrlen := length_drop_blocks64 msg
  have htake : (bytes8Arr blk).take 56 = List.replicate 56 0 := by
    apply List.ext_getElem (by simp); intro q h1 _; simp only [List.length_take, length_bytes8Arr] at h1
    rw [List.getElem_take, list_getElem_eq_getD _ q (by simp; omega), hinv q (by omega), List.getElem_replicate]
  have hrep : List.replicate (119 - (msg.drop (64 * (msg.length / 64))).length) 0 =
      List.replicate (63 - (msg.drop (64 * (msg.length / 64))).length) 0 ++ List.replicate 56 0 := by
    rw [← replicate_append]; congr 1; have := Nat.mod_lt msg.length (by decide : 0 < 64); omega
  have hlen1 : (msg.drop (64 * (msg.length / 64)) ++ [0x80] ++ List.replicate (63 - (msg.drop (64 * (msg.length / 64))).length) 0).length = 64 := by simp [hrlen]; omega
  rw [sha256Spec, sha256Blocks_pad_split, tail_pad_eq blk0 msg hinv0, htake, htot, Nat.min_eq_right hcap,
    (sha256PadZeros_cases msg.length).2 hge56, ite_eq_right (by omega : ¬ msg.length % 64 < 56), ← hrlen]; simp only [sha256Blocks, hrep]
  have htake64 : ((msg.drop (64 * (msg.length / 64)) ++ [0x80] ++ List.replicate (63 - (msg.drop (64 * (msg.length / 64))).length) 0) ++
      (List.replicate 56 0 ++ beBytes 8 (8 * msg.length))).take 64 =
      msg.drop (64 * (msg.length / 64)) ++ [0x80] ++ List.replicate (63 - (msg.drop (64 * (msg.length / 64))).length) 0 := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hdrop64 : ((msg.drop (64 * (msg.length / 64)) ++ [0x80] ++ List.replicate (63 - (msg.drop (64 * (msg.length / 64))).length) 0) ++
      (List.replicate 56 0 ++ beBytes 8 (8 * msg.length))).drop 64 = List.replicate 56 0 ++ beBytes 8 (8 * msg.length) := by
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
  rw [show msg.drop (64 * (msg.length / 64)) ++ [0x80] ++ (List.replicate (63 - (msg.drop (64 * (msg.length / 64))).length) 0 ++ List.replicate 56 0) ++ beBytes 8 (8 * msg.length) =
      (msg.drop (64 * (msg.length / 64)) ++ [0x80] ++ List.replicate (63 - (msg.drop (64 * (msg.length / 64))).length) 0) ++ (List.replicate 56 0 ++ beBytes 8 (8 * msg.length)) by simp only [List.append_assoc],
    htake64, hdrop64, List.take_of_length_le (by simp [length_beBytes])]

private theorem length_hmacKeySpec (k : List Nat) : (hmacKeySpec k).length = 64 := by
  have := length_sha256Spec k; simp only [hmacKeySpec, List.length_append, List.length_replicate]; by_cases h : 64 < k.length <;> simp [h] <;> omega

private theorem getD_hmacKeySpec (k : List Nat) (q : Nat) (hq : q < 64) : (hmacKeySpec k).getD q 0 =
    if 64 < k.length then (if q < 32 then (sha256Spec k).getD q 0 else 0) else (if q < k.length then k.getD q 0 else 0) := by
  have hs := length_sha256Spec k; simp only [hmacKeySpec, List.getD_eq_getElem?_getD]; by_cases hk : 64 < k.length
  · simp only [ite_eq_left hk]; by_cases hq2 : q < 32
    · rw [ite_eq_left hq2, List.getElem?_append_left (by omega)]
    · rw [ite_eq_right hq2, List.getElem?_append_right (by omega), List.getElem?_replicate]; simp [show q - (sha256Spec k).length < 64 - (sha256Spec k).length by omega]
  · simp only [ite_eq_right hk]; by_cases hq2 : q < k.length
    · rw [ite_eq_left hq2, List.getElem?_append_left hq2]
    · rw [ite_eq_right hq2, List.getElem?_append_right (by omega), List.getElem?_replicate]; simp [show q - k.length < 64 - k.length by omega]

private theorem bytes8Arr_eq_xor (dst : Vector UInt8 64) (src : List Nat) (c : Nat) (hs : src.length = 64)
    (h : ∀ q, q < 64 → (bytes8Arr dst).getD q 0 = src.getD q 0 ^^^ c) : bytes8Arr dst = src.map (· ^^^ c) := by
  apply List.ext_getElem (by simp [hs]); intro q h1 _; rw [list_getElem_eq_getD _ q h1, h q (by simpa using h1), List.getElem_map, list_getElem_eq_getD src q (by simp at h1; omega)]

private theorem bytes8_slice_arr (s : Slice UInt8) {n : Nat} (v : Vector UInt8 n) (h : if True ∧ True then s.toList = v.toList else s.toList = List.take (n - 0) (List.drop 0 v.toList)) : bytes8 s = bytes8Arr v := by simp_all [bytes8, bytes8Arr]
private theorem bytes8_slice_eq (a b : Slice UInt8) (h : if True ∧ True then a.toList = Vector.toList b.toVector else a.toList = List.take b.toList.length (List.drop 0 (Vector.toList b.toVector))) : bytes8 a = bytes8 b := by simp_all [bytes8, Slice.toList_toVector]

private theorem length_beWords4 (n : Nat) (l : List Nat) (hl : l.length = 4 * n) : (beWords4 l).length = n := by
  induction n generalizing l with | zero => cases l <;> simp_all [beWords4] | succ _ ih =>
    rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, r⟩⟩⟩⟩; rotate_right; exact congrArg (· + 1) (ih r (by simp at hl; omega)); all_goals (simp at hl; try omega)

set_option mp.autoProve false in
-- Decode 16 big-endian words from a 64-byte block, expand the schedule, and compress into `h`.
mp def compressBlock (h : &mut Arr (Labeled ℓ UInt32) 8)
    (blk : &Arr (Labeled ℓ UInt8) blockLen) (k : &Arr UInt64 roundCount) requires k = kTab
    ensures nats32 h' = sha256Compress (nats32 h) (beWords4 (bytes8Arr blk)) : Unit := do
  let mut w : Arr (Labeled ℓ UInt32) roundCount := Vector.replicate 64 0
  for j in 0...<16 invariant pref _ => ∀ q, q < pref.length → word32 (nats32 w') q =
      beNum [(bytes8Arr blk).getD (4 * q) 0, (bytes8Arr blk).getD (4 * q + 1) 0,
        (bytes8Arr blk).getD (4 * q + 2) 0, (bytes8Arr blk).getD (4 * q + 3) 0] do
    let b0 := blk[4 * j]; let b1 := blk[4 * j + 1]; let b2 := blk[4 * j + 2]; let b3 := blk[4 * j + 3]
    w[j] := (((b0.toUInt32 <<< 8 ||| b1.toUInt32) <<< 8 ||| b2.toUInt32) <<< 8) ||| b3.toUInt32
  expandSchedule (&mut w); compress (&mut h) (&w) (&k)

mp prove compressBlock by
  mp_vcgen
  mp_case loop_entry => simp only [List.length_nil] at *; omega
  mp_case loop_step =>
    intro q hq; obtain ⟨rfl, _⟩ := Range.split_usize hsplit; simp only [List.length_append, List.length_singleton] at hq
    by_cases hqc : q = pref.length
    · subst hqc; rw [word32, nats32_set, List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp [nats32]; omega), Option.getD_some, toNat_be32]; simp [getD_bytes8Arr]
    · have h1 := hinv q (by omega); simp only [word32, List.getD_eq_getElem?_getD, nats32_set, List.getElem?_set_ne (Ne.symm hqc)] at *; exact h1
  mp_case loop_exit =>
    simp only [compressBlock.Post, compress.Post, expandSchedule.Post, length_range_usize] at *
    rw [h_compress, h_expandSchedule _ (length_beWords4 16 (bytes8Arr blk) (by simp)) fun j hj => (hinv j hj).trans (getD_beWords4 (bytes8Arr blk) (by simp) j hj).symm]; rfl
  mp_case pre => first | exact h_pre | trivial
  first | done | all_goals ((try obtain ⟨rfl, _⟩ := Range.split_usize hsplit); (try obtain ⟨rfl, _⟩ := Range.split_eq hsplit); (try simp only [compressBlock.Pre, Scalar.toNat_usize, Scalar.toNat_u32, Scalar.bound_usize, sizeMax, show (8 : UInt32).toNat = 8 from rfl] at *); omega)

private theorem u64_mul8 (n : Nat) (hn : n < 8) : (8 * UInt64.ofNat n).toNat = 8 * n := by rw [UInt64.toNat_mul, UInt64.toNat_ofNat]; simp; omega
private theorem u64_sh56 (n : Nat) (hn : n < 8) : (56 - 8 * UInt64.ofNat n).toNat = 8 * (7 - n) := by
  rw [UInt64.toNat_sub_of_le 56 _ (by rw [UInt64.le_iff_toNat_le, u64_mul8 n hn]; simp; omega), u64_mul8 n hn]; simp; omega

set_option mp.autoProve false in
-- Decode 16 big-endian words directly from `src` at `off`, expand the schedule, and compress into `h`.
mp def compressSliceBlock (h : &mut Arr (Labeled ℓ UInt32) 8)
    (src : &[Labeled ℓ UInt8]) (off : usize) (k : &Arr UInt64 roundCount)
    requires k = kTab ∧ off + blockLen ≤ src.len
    ensures nats32 h' = sha256Compress (nats32 h) (beWords4 (((bytes8 src).drop off).take 64)) : Unit := do
  let mut w : Arr (Labeled ℓ UInt32) roundCount := Vector.replicate 64 0
  for j in 0...<16 invariant pref _ => ∀ q, q < pref.length → word32 (nats32 w') q =
      beNum [(bytes8 src).getD (off + 4 * q) 0, (bytes8 src).getD (off + 4 * q + 1) 0,
        (bytes8 src).getD (off + 4 * q + 2) 0, (bytes8 src).getD (off + 4 * q + 3) 0] do
    let p := off + 4 * j
    let b0 := src[p]; let b1 := src[p + 1]; let b2 := src[p + 2]; let b3 := src[p + 3]
    w[j] := (((b0.toUInt32 <<< 8 ||| b1.toUInt32) <<< 8 ||| b2.toUInt32) <<< 8) ||| b3.toUInt32
  expandSchedule (&mut w); compress (&mut h) (&w) (&k)

mp prove compressSliceBlock by
  mp_vcgen
  mp_case loop_entry => simp only [List.length_nil] at *; omega
  mp_case loop_step =>
    intro q hq; obtain ⟨rfl, _⟩ := Range.split_usize hsplit; simp only [List.length_append, List.length_singleton] at hq
    by_cases hqc : q = pref.length
    · subst hqc
      simp only [compressSliceBlock.Pre, Slice.len, Scalar.toNat_usize] at *
      rw [word32, nats32_set, List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp [nats32]; omega),
        Option.getD_some, toNat_be32, ← getD_bytes8 src _ (by omega), ← getD_bytes8 src _ (by omega),
        ← getD_bytes8 src _ (by omega), ← getD_bytes8 src _ (by omega)]
      simp only [Nat.zero_add, Nat.add_assoc]
    · have h1 := hinv q (by omega); simp only [word32, List.getD_eq_getElem?_getD, nats32_set, List.getElem?_set_ne (Ne.symm hqc)] at *; exact h1
  mp_case loop_exit =>
    simp only [compressSliceBlock.Post, compressSliceBlock.Pre, compress.Post, expandSchedule.Post,
      length_range_usize, Slice.len] at *
    have hlen : (((bytes8 src).drop off).take 64).length = 64 := by simp; omega
    rw [h_compress, h_expandSchedule _ (length_beWords4 16 _ hlen) fun j hj => by
      rw [hinv j hj, getD_beWords4 _ hlen j hj]
      have hg : ∀ r, r < 4 → (((bytes8 src).drop off).take 64).getD (4 * j + r) 0 =
          (bytes8 src).getD (off + (4 * j + r)) 0 := fun r hr => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega),
          List.getElem?_drop, ← List.getD_eq_getElem?_getD]
      have h0 : (((bytes8 src).drop off).take 64).getD (4 * j) 0 = (bytes8 src).getD (off + 4 * j) 0 := by
        simpa using hg 0 (by decide)
      simp only [h0, hg 1 (by decide), hg 2 (by decide), hg 3 (by decide), Nat.add_assoc]]; rfl
  mp_case pre => first | exact h_pre.1 | trivial
  first | done | all_goals (
    (try have := src.bounded)
    (try obtain ⟨rfl, _⟩ := Range.split_usize hsplit)
    (try obtain ⟨rfl, _⟩ := Range.split_eq hsplit)
    (try simp only [compressSliceBlock.Pre, Slice.len, Scalar.toNat_usize, Scalar.toNat_u32,
      Scalar.bound_usize, sizeMax, show (8 : UInt32).toNat = 8 from rfl] at *)
    omega)

set_option mp.autoProve false in
-- Write an 8-byte big-endian bit length `8 * total` into the last 8 bytes of `blk`.
mp def writeBe64 (blk : &mut Arr (Labeled ℓ UInt8) blockLen) (total : UInt64) requires total ≤ maxLen + headCap
    ensures bytes8Arr blk' = (bytes8Arr blk).take 56 ++ beBytes 8 (8 * total) : Unit := do
  let bits : UInt64 := total * 8
  for j in 0...<8 invariant pref _ => ∀ q, q < 64 → (bytes8Arr blk').getD q 0 =
      if 56 ≤ q ∧ q < 56 + pref.length then (8 * total.toNat) / 256 ^ (63 - q) % 256 else (bytes8Arr blk).getD q 0 do
    blk[56 + j] := ((bits >>> (56 - 8 * j.toUInt64)) &&& 255).toUInt8

private theorem u64_and_255_lt (x : UInt64) : (x &&& 255).toNat < 256 := by rw [UInt64.toNat_and]; exact Lib.and_255_lt _
private theorem u32_and_255_lt (x : UInt32) : (x &&& 255).toNat < 256 := by rw [UInt32.toNat_and]; exact Lib.and_255_lt _

mp prove writeBe64 by
  mp_vcgen
  mp_case loop_entry => simp
  mp_case loop_step =>
    intro q hq; obtain ⟨rfl, -⟩ := Range.split_usize hsplit; simp only [writeBe64.Pre, Scalar.toNat_usize, Scalar.toNat_u64, List.length_append, List.length_singleton] at *
    have hsub := u64_sh56 pref.length (by omega); by_cases hqc : q = 56 + pref.length
    · subst hqc; have hmul : (total * 8).toNat = 8 * total.toNat := by rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
      rw [bytes8Arr_set_getD, ite_eq_left rfl, toNat_u64Byte _ _ (by rw [hsub]; omega), hsub, hmul, pow_eight_eq, ite_eq_left (by omega), show 7 - pref.length = 63 - (56 + pref.length) by omega]
    · rw [bytes8Arr_set_getD, ite_eq_right hqc, hinv q hq]; split <;> split <;> first | rfl | omega
  mp_case loop_exit =>
    simp only [writeBe64.Post, length_range_usize] at *; apply List.ext_getElem (by simp [length_beBytes]); intro q h1 _; simp only [length_bytes8Arr] at h1
    rw [list_getElem_eq_getD _ q (by simp [h1]), hinv q (by omega)]; by_cases h56 : q < 56
    · rw [ite_eq_right (by omega), List.getElem_append_left (by simp; omega), List.getElem_take, list_getElem_eq_getD _ q (by simp; omega)]
    · rw [ite_eq_left (by omega), List.getElem_append_right (by simp; omega)]; simp only [show (List.take 56 (bytes8Arr blk)).length = 56 by simp]
      have hb := getD_beBytes 8 (8 * total.toNat) (q - 56); rw [ite_eq_left (by omega), ← list_getElem_eq_getD _ (q - 56) (by simp [length_beBytes]; omega)] at hb; rw [hb, show 8 - 1 - (q - 56) = 63 - q by omega]
  all_goals
    (try obtain ⟨rfl, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›)
    (try simp only [writeBe64.Pre, Scalar.toNat_usize, Scalar.toNat_u64, Scalar.bound_usize, Scalar.bound_u64, sizeMax, show (8 : UInt64).toNat = 8 from rfl, show (56 : UInt64).toNat = 56 from rfl] at *)
    first | omega | (exfalso; exact ‹¬ _ < 256› (u64_and_255_lt _)) | {
      exfalso; have hof : (UInt64.ofNat pref.length).toNat = pref.length := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (by omega) (by decide : 8 < 2 ^ 64))
      have h8p := u64_mul8 pref.length (by omega); have hsh := u64_sh56 pref.length (by omega); (try simp only [hof, h8p, hsh] at *); omega }

set_option mp.autoProve false in
-- Serialize the 8 hash words `h` into big-endian bytes in `out`.
mp def putDigest (h : &Arr (Labeled ℓ UInt32) 8) (out : &mut Arr (Labeled ℓ UInt8) hashLen)
    ensures bytes8Arr out' = serializeBE4 (nats32 h) : Unit := do
  for i in 0...<8 invariant pref _ => ∀ q, q < 4 * pref.length →
      (bytes8Arr out').getD q 0 = (nats32 h).getD (q / 4) 0 / 256 ^ (3 - q % 4) % 256 do
    let w := h[i]; out[4 * i] := ((w >>> 24) &&& 255).toUInt8; out[4 * i + 1] := ((w >>> 16) &&& 255).toUInt8
    out[4 * i + 2] := ((w >>> 8) &&& 255).toUInt8; out[4 * i + 3] := (w &&& 255).toUInt8

mp prove putDigest by
  mp_vcgen
  mp_case loop_entry => simp at *
  mp_case loop_step =>
    intro q hq; obtain ⟨rfl, -⟩ := Range.split_usize hsplit; simp only [List.length_append, List.length_singleton] at hq
    by_cases hlt : q < 4 * pref.length
    · simp only [bytes8Arr_set_getD, ite_eq_right (by omega : q ≠ 4 * pref.length + 3), ite_eq_right (by omega : q ≠ 4 * pref.length + 2),
        ite_eq_right (by omega : q ≠ 4 * pref.length + 1), ite_eq_right (by omega : q ≠ 4 * pref.length)]; exact hinv q (by omega)
    · rcases (by omega : q = 4 * pref.length ∨ q = 4 * pref.length + 1 ∨ q = 4 * pref.length + 2 ∨ q = 4 * pref.length + 3) with rfl | rfl | rfl | rfl
      · simp only [bytes8Arr_set_getD, ite_eq_right (by omega : 4 * pref.length ≠ 4 * pref.length + 3), ite_eq_right (by omega : 4 * pref.length ≠ 4 * pref.length + 2), ite_eq_right (by omega : 4 * pref.length ≠ 4 * pref.length + 1), ite_true]
        rw [toNat_u32Byte _ 24 (by decide), toNat32_getElem, word32, Nat.mul_div_right _ (by decide : 0 < 4), Nat.mul_mod_right, show (24 : UInt32).toNat = 8 * 3 from rfl, pow_eight_eq]
      · simp only [bytes8Arr_set_getD, ite_eq_right (by omega : 4 * pref.length + 1 ≠ 4 * pref.length + 3), ite_eq_right (by omega : 4 * pref.length + 1 ≠ 4 * pref.length + 2), ite_true]
        rw [toNat_u32Byte _ 16 (by decide), toNat32_getElem, word32, show (4 * pref.length + 1) / 4 = pref.length by omega, show (4 * pref.length + 1) % 4 = 1 by omega, show (16 : UInt32).toNat = 8 * 2 from rfl, pow_eight_eq]
      · simp only [bytes8Arr_set_getD, ite_eq_right (by omega : 4 * pref.length + 2 ≠ 4 * pref.length + 3), ite_true]
        rw [toNat_u32Byte _ 8 (by decide), toNat32_getElem, word32, show (4 * pref.length + 2) / 4 = pref.length by omega, show (4 * pref.length + 2) % 4 = 2 by omega, show (8 : UInt32).toNat = 8 * 1 from rfl, pow_eight_eq]
      · simp only [bytes8Arr_set_getD, ite_true]; rw [toNat_u32Byte0, toNat32_getElem, word32, show (4 * pref.length + 3) / 4 = pref.length by omega, show (4 * pref.length + 3) % 4 = 3 by omega]
  mp_case loop_exit =>
    simp only [putDigest.Post, length_range_usize] at *; apply List.ext_getElem (by simp [nats32]); intro q h1 h2
    rw [list_getElem_eq_getD _ q h1, hinv q (by simp at h1; omega), ← getD_serializeBE4, ← list_getElem_eq_getD _ q h2]
  first | done | all_goals ((try obtain ⟨rfl, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›); (try simp only [Scalar.toNat_usize, Scalar.toNat_u32, Scalar.bound_usize, sizeMax, show (24 : UInt32).toNat = 24 from rfl, show (16 : UInt32).toNat = 16 from rfl, show (8 : UInt32).toNat = 8 from rfl] at *); first | omega | (exfalso; exact ‹¬ _ < 256› (u32_and_255_lt _)))

set_option mp.autoProve false in
-- Pad and hash `head` followed by `tail`, writing the 32-byte digest into `out`.
public mp def sha256Into (head tail : &[Labeled ℓ UInt8]) (out : &mut Arr (Labeled ℓ UInt8) hashLen)
    requires head.len ≤ headCap ∧ tail.len ≤ maxLen ensures bytes8Arr out' = sha256Spec (bytes8 head ++ bytes8 tail) : Unit := do
  let mut h : Arr (Labeled ℓ UInt32) 8 := #v[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
  let k := kTab.make ()
  let mut blk : Arr (Labeled ℓ UInt8) blockLen := Vector.replicate 64 0
  let total := head.len + tail.len; let fullBlocks := total / blockLen; let rem := total % blockLen; let base := fullBlocks * blockLen
  for b in 0...<min fullBlocks 16385 invariant pref _ => nats32 h' = sha256Blocks (min pref.length fullBlocks) (bytes8 head ++ bytes8 tail) iv256 do
    let blkOff := b * blockLen
    if head.len == 0 then
      compressSliceBlock (&mut h) tail blkOff (&k)
    else
      for i0 in 0...<blockLen invariant prefI _ => ∀ q, q < prefI.length → (bytes8Arr blk').getD q 0 = (bytes8 head ++ bytes8 tail).getD (blkOff + q) 0 do
        let pos := blkOff + i0; blk[i0] := if pos < head.len then head[pos] else tail[pos - head.len]
      compressBlock (&mut h) (&blk) (&k)
  for i1 in 0...<blockLen invariant pref _ => ∀ q, q < pref.length → (bytes8Arr blk').getD q 0 =
      if q < rem then (bytes8 head ++ bytes8 tail).getD (base + q) 0 else if q = rem then 0x80 else 0 do
    let pos := base + i1; blk[i1] := if i1 < rem then (if pos < head.len then head[pos] else tail[pos - head.len]) else if i1 == rem then 0x80 else 0
  if blockLen ≤ rem + 8 then
    compressBlock (&mut h) (&blk) (&k)
    for i2 in 0...<56 invariant pref _ => ∀ q, q < pref.length → (bytes8Arr blk').getD q 0 = 0 do blk[i2] := 0
  writeBe64 (&mut blk) total.toUInt64; compressBlock (&mut h) (&blk) (&k); putDigest (&h) (&mut out)

private theorem getD_append_bytes8_left (a b : Slice UInt8) (p : Nat) (hp : p < a.toList.length) :
    (bytes8 a ++ bytes8 b).getD p 0 = (a.toVector[p]'(by simpa [Slice.len] using hp)).toNat := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega), ← List.getD_eq_getElem?_getD, ← getD_bytes8 a p hp]

private theorem getD_append_bytes8_right (a b : Slice UInt8) (p : Nat) (ha : a.toList.length ≤ p) (hb : p - a.toList.length < b.toList.length) :
    (bytes8 a ++ bytes8 b).getD p 0 = (b.toVector[p - a.toList.length]'(by simpa [Slice.len] using hb)).toNat := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega), length_bytes8, ← List.getD_eq_getElem?_getD, ← getD_bytes8 b _ hb]

mp prove sha256Into by
  mp_vcgen
  mp_case loop_entry.b => simp [nats32, sha256Blocks, iv256]
  mp_case loop_entry.i0 loop_entry.i1 loop_entry.i2 => simp at *
  mp_case loop_step.b.then =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit; simp only [sha256Into.Pre, Slice.len, Scalar.toNat_usize, decide_eq_true_eq, length_range_usize] at *
    rw [hinv, show min pref.length ((head.toList.length + tail.toList.length) / 64) = min 16385 ((head.toList.length + tail.toList.length) / 64) by omega]
  mp_case loop_step.b.else.then =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    first
      | (simp only [sha256Into.Pre, Slice.len, Scalar.toNat_usize, beq_iff_eq, decide_eq_true_eq,
           sizeMax] at *; omega)
      | (simp only [sha256Into.Pre, compressSliceBlock.Post, Slice.len, Scalar.toNat_usize,
           beq_iff_eq, decide_eq_true_eq, List.length_append, List.length_singleton, and_self,
           ↓reduceIte, Slice.toList_toVector] at *
         have hnil : bytes8 head = [] := by simp [bytes8, List.eq_nil_of_length_eq_zero ‹head.toList.length = 0›]
         have hx : bytes8 x = bytes8 tail := by simp [bytes8, ‹x.toList = tail.toList›]
         rw [h_compressSliceBlock, hx, hinv, hnil, List.nil_append,
           show min pref.length ((head.toList.length + tail.toList.length) / 64) = pref.length by omega,
           show min (pref.length + 1) ((head.toList.length + tail.toList.length) / 64) = pref.length + 1 by omega,
           Nat.mul_comm pref.length 64, ← sha256Blocks_succ])
  mp_case loop_step.i0 =>
    intro q hq; obtain ⟨rfl, _⟩ := Range.split_usize hsplit; simp only [List.length_append, List.length_singleton, Scalar.toNat_usize, decide_eq_true_eq] at *
    refine bytes8Arr_set_step blk' _ ‹_› _ hq hinv ?_
    first | (rw [getD_append_bytes8_left _ _ _ (by omega)]; first | done | simp) | (rw [getD_append_bytes8_right _ _ _ (by omega) (by omega)]; first | done | simp)
  mp_case loop_exit.i0.else =>
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit; simp only [sha256Into.Pre, compressBlock.Post, length_range_usize, List.length_append, List.length_singleton, Scalar.toNat_usize, decide_eq_true_eq] at *
    have hblk := block_eq_take_drop blk' (bytes8 head ++ bytes8 tail) (pref.length * 64) (by simp; have := Nat.div_add_mod (head.toList.length + tail.toList.length) 64; omega) hinv
    have hpre : nats32 h' = sha256Blocks (min pref.length ((head.toList.length + tail.toList.length) / 64)) (bytes8 head ++ bytes8 tail) iv256 := ‹_›
    rw [h_compressBlock, hpre, show min pref.length ((head.toList.length + tail.toList.length) / 64) = pref.length by omega,
      show min (pref.length + 1) ((head.toList.length + tail.toList.length) / 64) = pref.length + 1 by omega, hblk, Nat.mul_comm pref.length 64, ← sha256Blocks_succ]
  mp_case loop_step.i1 =>
    first
      | (obtain ⟨rfl, _⟩ := Range.split_usize hsplit; simp only [sha256Into.Pre, Scalar.toNat_usize, Scalar.bound_usize, sizeMax, Slice.len] at *; omega)
      | (intro q hq; obtain ⟨rfl, _⟩ := Range.split_usize hsplit; simp only [List.length_append, List.length_singleton, Scalar.toNat_usize, decide_eq_true_eq] at *
         refine bytes8Arr_set_step blk' _ ‹_› _ hq hinv ?_; first
         | (rw [ite_eq_left (by omega : pref.length < (head.toList.length + tail.toList.length) % 64)]
            first | (rw [getD_append_bytes8_left _ _ _ (by omega)]; first | done | simp) | (rw [getD_append_bytes8_right _ _ _ (by omega) (by omega)]; first | done | simp))
         | (rw [ite_eq_right (by omega : ¬pref.length < (head.toList.length + tail.toList.length) % 64)]
            first | (rw [ite_eq_left (by simp only [beq_iff_eq] at *; omega)]; simp) | (rw [ite_eq_right (by simp only [beq_iff_eq] at *; omega)]; simp)))
  mp_case loop_step.i2 =>
    first
      | (obtain ⟨rfl, _⟩ := Range.split_usize hsplit; simp only [sha256Into.Pre, Scalar.toNat_usize, Scalar.bound_usize, sizeMax, Slice.len] at *; omega)
      | (intro q hq; obtain ⟨rfl, _⟩ := Range.split_usize hsplit; simp only [List.length_append, List.length_singleton] at hq; exact bytes8Arr_set_step blk' 0 ‹_› _ hq hinv rfl)
  mp_case loop_exit.i2.then =>
    first
      | (simp only [sha256Into.Pre, Scalar.toNat_usize, Scalar.bound_usize, sizeMax, Slice.len] at *; first | done | omega)
      | (simp only [sha256Into.Pre, sha256Into.Post, putDigest.Post, compressBlock.Post, writeBe64.Post, length_range_usize, Slice.len, Scalar.toNat_usize, decide_eq_true_eq] at *
         have htot : (bytes8 head ++ bytes8 tail).length = head.toList.length + tail.toList.length := by simp
         rw [h_putDigest, h_compressBlock_2, h_compressBlock, h_writeBe64, show nats32 h' = sha256Blocks (min 16385 ((bytes8 head ++ bytes8 tail).length / 64)) (bytes8 head ++ bytes8 tail) iv256 by simpa [htot] using ‹nats32 h' = _›]
         exact sha256Into_tail2 _ _ blk' (by omega) (by omega) (by simpa [htot] using ‹∀ q, q < 64 → _›) hinv _ (UInt64.toNat_ofNat_of_lt' (by change _ < 2 ^ 64; omega) |>.trans htot.symm))
  mp_case loop_exit.i1.else =>
    first
      | (simp only [sha256Into.Pre, Scalar.toNat_usize, Scalar.bound_usize, sizeMax, Slice.len] at *; first | done | omega)
      | (simp only [sha256Into.Pre, sha256Into.Post, putDigest.Post, compressBlock.Post, writeBe64.Post, length_range_usize, Slice.len, Scalar.toNat_usize, decide_eq_true_eq] at *
         have htot : (bytes8 head ++ bytes8 tail).length = head.toList.length + tail.toList.length := by simp
         rw [h_putDigest, h_compressBlock, h_writeBe64, show nats32 h' = sha256Blocks (min 16385 ((bytes8 head ++ bytes8 tail).length / 64)) (bytes8 head ++ bytes8 tail) iv256 by simpa [htot] using ‹nats32 h' = _›]
         exact sha256Into_tail1 _ blk' (by omega) (by omega) (by simpa [htot] using hinv) _ (UInt64.toNat_ofNat_of_lt' (by change _ < 2 ^ 64; omega) |>.trans htot.symm))
  mp_case pre.Millipede.Lib.Crypto.Sha256.writeBe64 => simp only [sha256Into.Pre, writeBe64.Pre, Slice.len] at *; rw [UInt64.toNat_ofNat_of_lt' (by change _ < 2 ^ 64; omega)]; omega
  mp_case pre.Millipede.Lib.Crypto.Sha256.compressSliceBlock =>
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    simp only [sha256Into.Pre, compressSliceBlock.Pre, Slice.len, Scalar.toNat_usize, beq_iff_eq,
      decide_eq_true_eq, and_self, ↓reduceIte, Slice.toList_toVector] at *
    have hlen := congrArg List.length ‹x.toList = tail.toList›
    exact ⟨h_make, by omega⟩
  mp_case pre => first | exact h_make | trivial
  first | done | all_goals ((try obtain ⟨rfl, _⟩ := Range.split_usize hsplit); (try obtain ⟨rfl, _⟩ := Range.split_eq hsplit); (try simp only [sha256Into.Pre, Scalar.toNat_usize, Scalar.bound_usize, sizeMax, Slice.len, decide_eq_true_eq] at *); omega)

set_option mp.autoProve false in
-- Compute the SHA-256 digest of `msg` into `out`.
public mp def sha256 (msg : &[Labeled ℓ UInt8]) (out : &mut Arr (Labeled ℓ UInt8) hashLen)
    requires msg.len ≤ maxLen ensures bytes8Arr out' = sha256Spec (bytes8 msg) : Unit := do
  let dummy : Arr (Labeled ℓ UInt8) 1 := Vector.replicate 1 0; sha256Into (&dummy[0...<0]) msg (&mut out)

mp prove sha256 by
  mp_vcgen
  mp_case post => first | (simp only [sha256.Pre, Slice.len] at *; omega) | simp_all [sha256.Post, sha256Into.Post, bytes8]
  all_goals simp_all [sha256.Pre, sha256Into.Pre, Slice.len, sizeMax]; try omega

set_option mp.autoProve false in
-- Derive the 64-byte HMAC key block `kb` from `key`.
mp def hmacKey (key : &[Labeled ℓ UInt8]) (kb : &mut Arr (Labeled ℓ UInt8) blockLen)
    requires key.len ≤ maxLen ensures bytes8Arr kb' = hmacKeySpec (bytes8 key) : Unit := do
  if blockLen < key.len then
    let mut kh : Arr (Labeled ℓ UInt8) hashLen := Vector.replicate 32 0; sha256 key (&mut kh)
    for i0 in 0...<blockLen invariant pref _ => ∀ q, q < pref.length → (bytes8Arr kb').getD q 0 = (hmacKeySpec (bytes8 key)).getD q 0 do
      kb[i0] := if i0 < hashLen then kh[i0] else 0
  else
    for i1 in 0...<blockLen invariant pref _ => ∀ q, q < pref.length → (bytes8Arr kb').getD q 0 = (hmacKeySpec (bytes8 key)).getD q 0 do
      kb[i1] := if i1 < key.len then key[i1] else 0

mp prove hmacKey by
  mp_vcgen
  mp_case loop_entry.i0 loop_entry.i1 => simp at *
  mp_case loop_step.i0 =>
    first
      | (obtain ⟨rfl, _⟩ := Range.split_usize hsplit; simp only [hmacKey.Pre, Slice.len] at *; omega)
      | (intro q hq; obtain ⟨rfl, _⟩ := Range.split_usize hsplit; simp only [List.length_append, List.length_singleton, Slice.len, hmacKey.Pre, sha256.Post, decide_eq_true_eq] at *
         refine bytes8Arr_set_step kb' _ ‹_› _ hq hinv ?_; rw [getD_hmacKeySpec _ pref.length (by omega), show (bytes8 key).length = key.toList.length by simp, ite_eq_left (by omega)]
         first | (rw [ite_eq_left (by omega : pref.length < 32), getD_bytes8Arr _ _ (by omega), h_sha256, show bytes8 x = bytes8 key by simp_all [bytes8]])
               | (rw [ite_eq_right (by omega : ¬pref.length < 32)]; simp))
  mp_case loop_step.i1 =>
    first
      | (obtain ⟨rfl, _⟩ := Range.split_usize hsplit; simp only [hmacKey.Pre, Slice.len] at *; omega)
      | (intro q hq; obtain ⟨rfl, _⟩ := Range.split_usize hsplit; simp only [List.length_append, List.length_singleton, Slice.len, hmacKey.Pre, decide_eq_true_eq] at *
         refine bytes8Arr_set_step kb' _ ‹_› _ hq hinv ?_; rw [getD_hmacKeySpec _ pref.length (by omega), show (bytes8 key).length = key.toList.length by simp, ite_eq_right (by omega)]
         first | (rw [ite_eq_left (by omega : pref.length < key.toList.length), getD_bytes8 _ _ (by omega)]; first | done | simp)
               | (rw [ite_eq_right (by omega : ¬pref.length < key.toList.length)]; simp))
  mp_case loop_exit =>
    simp only [hmacKey.Post, length_range_usize] at *; apply List.ext_getElem (by simp [length_hmacKeySpec])
    intro q h1 _; rw [list_getElem_eq_getD _ q h1, hinv q (by simpa using h1), list_getElem_eq_getD _ q (by rw [length_hmacKeySpec]; simpa using h1)]
  mp_case pre => simp_all [hmacKey.Pre, sha256.Pre, Slice.len]; try omega
  first | done | all_goals ((try obtain ⟨rfl, _⟩ := Range.split_usize hsplit); (try simp only [hmacKey.Pre, sizeMax, Slice.len, decide_eq_true_eq] at *); omega)
set_option mp.autoProve false in
-- Compute RFC 2104 HMAC-SHA256 of `msg` under `key` into `out`.
public mp def hmacSha256 (key msg : &[Labeled ℓ UInt8]) (out : &mut Arr (Labeled ℓ UInt8) hashLen)
    requires key.len ≤ maxLen ∧ msg.len ≤ maxLen ensures bytes8Arr out' = hmacSha256Spec (bytes8 key) (bytes8 msg) : Unit := do
  let mut kb : Arr (Labeled ℓ UInt8) blockLen := Vector.replicate 64 0; hmacKey key (&mut kb)
  let mut ipad : Arr (Labeled ℓ UInt8) blockLen := Vector.replicate 64 0; let mut opad : Arr (Labeled ℓ UInt8) blockLen := Vector.replicate 64 0
  for i in 0...<blockLen invariant pref _ => ∀ q, q < pref.length →
      (bytes8Arr ipad').getD q 0 = (bytes8Arr kb).getD q 0 ^^^ 0x36 ∧ (bytes8Arr opad').getD q 0 = (bytes8Arr kb).getD q 0 ^^^ 0x5c do
    ipad[i] := kb[i] ^^^ 0x36; opad[i] := kb[i] ^^^ 0x5c
  let mut inner : Arr (Labeled ℓ UInt8) hashLen := Vector.replicate 32 0
  sha256Into (&ipad) msg (&mut inner); sha256Into (&opad) (&inner) (&mut out)
mp prove hmacSha256 by
  mp_vcgen
  mp_case loop_entry => simp only [List.length_nil] at *; omega
  mp_case loop_step =>
    first
      | (obtain ⟨rfl, _⟩ := Range.split_usize hsplit; simp only [hmacSha256.Pre, Slice.len] at *; omega)
      | (intro q hq; obtain ⟨rfl, _⟩ := Range.split_usize hsplit; (try simp only [List.length_append, List.length_singleton] at hq)
         by_cases hqc : q = pref.length
         · subst hqc; constructor <;> simp only [bytes8Arr_set_getD, ite_true, UInt8.toNat_xor, getD_bytes8Arr] <;> simp
         · simp only [bytes8Arr_set_getD, ite_eq_right hqc]; exact hinv q (by omega))
  mp_case loop_exit =>
    first
      | ((try obtain ⟨rfl, _⟩ := Range.split_usize hsplit); (try simp only [hmacSha256.Pre, Slice.len] at *); (try unfold sizeMax at *); omega)
      | (simp only [hmacSha256.Post, sha256Into.Post, hmacKey.Post, length_range_usize, hmacSha256Spec] at *
         rw [h_sha256Into_2, bytes8_slice_arr _ _ (by assumption), bytes8_slice_arr _ _ (by assumption),
           h_sha256Into, bytes8_slice_arr _ _ (by assumption), bytes8_slice_eq _ msg (by assumption)]
         rw [bytes8Arr_eq_xor ipad' _ 0x36 (length_hmacKeySpec _) fun q hq => by rw [(hinv q hq).1, h_hmacKey, bytes8_slice_eq _ key (by assumption)],
             bytes8Arr_eq_xor opad' _ 0x5c (length_hmacKeySpec _) fun q hq => by rw [(hinv q hq).2, h_hmacKey, bytes8_slice_eq _ key (by assumption)]])
  mp_case pre => simp_all [hmacSha256.Pre, hmacKey.Pre, sha256Into.Pre, Slice.len, Slice.toList_toVector]; try omega
  first | done | all_goals ((try obtain ⟨rfl, _⟩ := Range.split_usize hsplit); (try simp only [hmacSha256.Pre, Slice.len] at *); (try unfold sizeMax at *); omega)

end Millipede.Lib.Crypto.Sha256

mp unit
