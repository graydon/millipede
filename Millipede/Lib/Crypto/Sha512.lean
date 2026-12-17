module

public import Millipede.Meta
public import Millipede.Lib.Bytes

namespace Millipede.Lib.Crypto.Sha512

open Millipede Millipede.Lib

set_option mp.constantTime true

variable {ℓ : Secrecy}

/-- Maximum supported message length in bytes (1 MiB). -/
@[expose] public def maxLen : Nat := 1048576
/-- SHA-512 block size in bytes (128 bytes = 1024 bits). -/
@[expose] public def blockLen : Nat := 128
/-- SHA-512 digest size in bytes (64 bytes = 512 bits). -/
@[expose] public def hashLen : Nat := 64
/-- Number of compression rounds per block. -/
@[expose] public def roundCount : Nat := 80

/-- FIPS 180-4 SHA-512 initial hash value `H^(0)`. -/
@[expose] public def iv512 : List Nat :=
  [0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]

/-- FIPS 180-4 SHA-512 round constants `K_0 .. K_79`. -/
@[expose] public def k512 : List Nat :=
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

-- Pure FIPS 180-4 SHA-512 specification on natural-number words and bytes.
@[expose] public def add64 (a b : Nat) : Nat := (a + b) % 2 ^ 64
@[expose] public def rotr64 (x k : Nat) : Nat := (x % 2 ^ 64) / 2 ^ k + ((x % 2 ^ 64) % 2 ^ k) * 2 ^ (64 - k)
@[expose] public def not64 (x : Nat) : Nat := 2 ^ 64 - 1 - x % 2 ^ 64
@[expose] public def ch64 (x y z : Nat) : Nat := (x &&& y) ^^^ (not64 x &&& z)
@[expose] public def maj64 (x y z : Nat) : Nat := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
@[expose] public def bigSigma0 (x : Nat) : Nat := rotr64 x 28 ^^^ rotr64 x 34 ^^^ rotr64 x 39
@[expose] public def bigSigma1 (x : Nat) : Nat := rotr64 x 14 ^^^ rotr64 x 18 ^^^ rotr64 x 41
@[expose] public def smallSigma0 (x : Nat) : Nat := rotr64 x 1 ^^^ rotr64 x 8 ^^^ (x % 2 ^ 64) / 2 ^ 7
@[expose] public def smallSigma1 (x : Nat) : Nat := rotr64 x 19 ^^^ rotr64 x 61 ^^^ (x % 2 ^ 64) / 2 ^ 6

@[expose] public def beNum : List Nat → Nat
  | [] => 0
  | b :: rest => b * 256 ^ rest.length + beNum rest

@[expose] public def beBytes : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, v => (v / 256 ^ k % 256) :: beBytes k v

@[expose] public def beWords8N : Nat → List Nat → List Nat
  | 0, _ => []
  | k + 1, bs => beNum (bs.take 8) :: beWords8N k (bs.drop 8)

@[expose] public def beWords8 (bs : List Nat) : List Nat := beWords8N (bs.length / 8) bs

@[expose] public def serializeBE8 (ws : List Nat) : List Nat := (ws.map (beBytes 8)).flatten
@[expose] public def word64 (w : List Nat) (i : Nat) : Nat := w.getD i 0
@[expose] public def nats64 {n : Nat} (v : Vector UInt64 n) : List Nat := v.toList.map UInt64.toNat

@[expose] public def scheduleStep (w : List Nat) (t : Nat) : List Nat :=
  let v := add64 (add64 (add64 (word64 w (t - 16)) (smallSigma0 (word64 w (t - 15)))) (word64 w (t - 7))) (smallSigma1 (word64 w (t - 2)))
  w.set t v

@[expose] public def scheduleGo (t : Nat) : Nat → List Nat → List Nat
  | 0, w => w
  | n + 1, w => scheduleGo (t + 1) n (scheduleStep w t)

@[expose] public def sha512Schedule (w16 : List Nat) : List Nat :=
  scheduleGo 16 64 (w16 ++ List.replicate 64 0)

@[expose] public def sha512Round (st : List Nat) (wt kt : Nat) : List Nat :=
  let a := st.getD 0 0; let b := st.getD 1 0; let c := st.getD 2 0; let d := st.getD 3 0
  let e := st.getD 4 0; let f := st.getD 5 0; let g := st.getD 6 0; let h := st.getD 7 0
  let t1 := add64 (add64 (add64 (add64 h (bigSigma1 e)) (ch64 e f g)) kt) wt
  let t2 := add64 (bigSigma0 a) (maj64 a b c)
  [add64 t1 t2, a, b, c, add64 d t1, e, f, g]

@[expose] public def sha512Rounds (w : List Nat) : Nat → List Nat → List Nat
  | 0, st => st
  | n + 1, st => sha512Round (sha512Rounds w n st) (word64 w n) (k512.getD n 0)

@[expose] public def sha512Compress (h : List Nat) (m16 : List Nat) : List Nat :=
  List.zipWith add64 h (sha512Rounds (sha512Schedule m16) 80 h)

@[expose] public def sha512PadZeros (n : Nat) : Nat := (128 - (n + 17) % 128) % 128
@[expose] public def sha512Pad (msg : List Nat) : List Nat :=
  msg ++ [0x80] ++ List.replicate (sha512PadZeros msg.length) 0 ++ beBytes 16 (8 * msg.length)

@[expose] public def sha512Blocks : Nat → List Nat → List Nat → List Nat
  | 0, _, h => h
  | n + 1, bs, h => sha512Blocks n (bs.drop 128) (sha512Compress h (beWords8 (bs.take 128)))

/-- Reference FIPS 180-4 SHA-512 hash over byte-valued `Nat` lists. -/
@[expose] public def sha512Spec (msg : List Nat) : List Nat :=
  let padded := sha512Pad msg
  serializeBE8 (sha512Blocks (padded.length / 128) padded iv512)

public theorem toNat_add64 (x y : UInt64) : (x +% y).toNat = add64 x.toNat y.toNat := by simp [add64, UInt64.toNat_add]
public theorem toNat_shr64 (x s : UInt64) (hs : s.toNat < 64) : (x >>> s).toNat = (x.toNat % 2 ^ 64) / 2 ^ s.toNat := by
  rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt x.toNat_lt]

public theorem rotr64_eq (x n : Nat) (hx : x < 2 ^ 64) (hn0 : 0 < n) (hn : n < 64) :
    (x >>> n) ||| (x <<< (64 - n) % 2 ^ 64) = rotr64 x n := by
  have hdiv : x >>> n < 2 ^ (64 - n) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← Nat.pow_add, Nat.sub_add_cancel (by omega)]; exact hx
  have hpow : 2 ^ 64 = 2 ^ n * 2 ^ (64 - n) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
  have hmod : x * 2 ^ (64 - n) % 2 ^ 64 = (x % 2 ^ n) * 2 ^ (64 - n) := by rw [hpow, Nat.mul_mod_mul_right]
  rw [Nat.shiftLeft_eq, Nat.or_comm, hmod, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hdiv,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.add_comm, rotr64, Nat.mod_eq_of_lt hx]

public theorem toNat_rotr64 (x n : UInt64) (hn0 : 0 < n.toNat) (hn : n.toNat < 64) :
    ((x >>> n) ||| (x <<< (64 - n))).toNat = rotr64 x.toNat n.toNat := by
  have hsub : (64 - n).toNat = 64 - n.toNat := UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)
  rw [UInt64.toNat_or, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft, hsub,
    show n.toNat % 64 = n.toNat from Nat.mod_eq_of_lt hn, show (64 - n.toNat) % 64 = 64 - n.toNat from Nat.mod_eq_of_lt (by omega)]
  exact rotr64_eq x.toNat n.toNat x.toNat_lt hn0 hn

private theorem list_getElem_eq_getD (l : List Nat) (q : Nat) (hq : q < l.length) : l[q] = l.getD q 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]

public theorem scheduleGo_succ (t n : Nat) (w : List Nat) :
    scheduleGo t (n + 1) w = scheduleStep (scheduleGo t n w) (t + n) := by
  induction n generalizing t w with | zero => simp [scheduleGo] | succ n ih =>
    rw [scheduleGo, ih (t + 1) (scheduleStep w t)]; simp [scheduleGo, Nat.add_assoc, Nat.add_comm 1 n]

private theorem getD_list_set (l : List Nat) (i v q : Nat) :
    (l.set i v).getD q 0 = if q = i ∧ i < l.length then v else l.getD q 0 := by
  by_cases hq : q = i
  · subst hq; by_cases hlen : q < l.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hlen]; simp [hlen]
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]; simp [hlen]
  · simp [hq, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hq)]

private theorem scheduleStep_congr (u v : List Nat) (t : Nat) (ht : 16 ≤ t) (ht80 : t < 80)
    (hu : u.length = 80) (hv : v.length = 80) (hagree : ∀ j, j < t → word64 u j = word64 v j) :
    ∀ j, j < t + 1 → word64 (scheduleStep u t) j = word64 (scheduleStep v t) j := by
  intro j hj; simp only [scheduleStep, word64, getD_list_set, hu, hv, ht80, and_true]
  by_cases hjt : j = t
  · subst hjt; simp only [↓reduceIte]
    have h16 := hagree _ (by omega : j - 16 < j); have h15 := hagree _ (by omega : j - 15 < j)
    have h7 := hagree _ (by omega : j - 7 < j); have h2 := hagree _ (by omega : j - 2 < j)
    simp only [word64] at h16 h15 h7 h2; rw [h16, h15, h7, h2]
  · simp [hjt]; exact hagree j (by omega)

public theorem scheduleGo_congr (n t : Nat) (ht : 16 ≤ t) (htn : t + n = 80) (u v : List Nat)
    (hu : u.length = 80) (hv : v.length = 80) (hagree : ∀ j, j < t → word64 u j = word64 v j) :
    scheduleGo t n u = scheduleGo t n v := by
  induction n generalizing t u v with
  | zero =>
    apply List.ext_getElem (by simp [scheduleGo, hu, hv]); intro j hj _
    have hlen : j < u.length := by simpa [scheduleGo] using hj
    have hlenv : j < v.length := by omega
    have := hagree j (by omega); simp only [word64, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem hlenv, Option.getD_some] at this
    simp only [scheduleGo]; exact this
  | succ n ih =>
    exact ih (t + 1) (by omega) (by omega) (scheduleStep u t) (scheduleStep v t) (by simpa [scheduleStep]) (by simpa [scheduleStep])
      (scheduleStep_congr u v t ht (by omega) hu hv hagree)

public theorem scheduleGo_eq_sha512Schedule (w : List Nat) (hw : w.length = 80) :
    scheduleGo 16 64 w = sha512Schedule (w.take 16) := by
  dsimp only [sha512Schedule]; apply scheduleGo_congr 64 16 (by decide) (by decide) w _ hw (by simp [hw])
  intro j hj; rw [word64, word64, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [hw]; omega), List.getElem?_take_of_lt hj]

@[simp] public theorem nats64_set {n : Nat} (v : Vector UInt64 n) (i : Nat) (x : UInt64) (h : i < n) :
    nats64 (v.set i x h) = (nats64 v).set i x.toNat := by simp [nats64, Vector.toList_set, List.map_set]

public theorem toNat64_getElem {n : Nat} (v : Vector UInt64 n) (i : Nat) (h : i < n) :
    v[i].toNat = word64 (nats64 v) i := by simp [nats64, word64, List.getD_eq_getElem?_getD, h]

public theorem nats64_eight (h : Vector UInt64 8) :
    nats64 h = [h[0].toNat, h[1].toNat, h[2].toNat, h[3].toNat, h[4].toNat, h[5].toNat, h[6].toNat, h[7].toNat] := by
  apply List.ext_getElem (by simp [nats64]); intro j h1 _; simp only [nats64, List.length_map, Vector.length_toList] at h1
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> first | (simp [nats64]; done) | omega

public theorem nats64_eq_zipWith {n : Nat} {b s t : Vector UInt64 n} (h : ∀ j (hj : j < n), b[j] = s[j] + t[j]) :
    nats64 b = List.zipWith add64 (nats64 s) (nats64 t) := by
  apply List.ext_getElem (by simp [nats64]); intro j h1 _; simp only [nats64, List.length_map, Vector.length_toList] at h1; simp [nats64, h j h1, add64]

public theorem kTab_toNat (i : Nat) (hi : i < roundCount) : kTab[i].toNat = k512.getD i 0 := by
  have hk : k512.getD i 0 < 2 ^ 64 := by revert i hi; decide
  rw [kTab.get i hi]; exact UInt64.toNat_ofNat_of_lt' hk

public theorem toNat_be64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((((((((b0.toUInt64 <<< 8 ||| b1.toUInt64) <<< 8 ||| b2.toUInt64) <<< 8 ||| b3.toUInt64) <<< 8 ||| b4.toUInt64) <<< 8 ||| b5.toUInt64) <<< 8 ||| b6.toUInt64) <<< 8) ||| b7.toUInt64).toNat =
      beNum [b0.toNat, b1.toNat, b2.toNat, b3.toNat, b4.toNat, b5.toNat, b6.toNat, b7.toNat] := by
  have step : ∀ (acc : UInt64) (b : UInt8), acc.toNat < 2 ^ 56 → (acc <<< 8 ||| b.toUInt64).toNat = acc.toNat * 256 + b.toNat := fun acc b hacc => by
    have hs : (acc <<< 8).toNat = acc.toNat <<< 8 := by rw [UInt64.toNat_shiftLeft, show (8 : UInt64).toNat % 64 = 8 from rfl, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
    rw [UInt64.toNat_or, hs, UInt8.toNat_toUInt64, ← Nat.shiftLeft_add_eq_or_of_lt b.toNat_lt, Nat.shiftLeft_eq]
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
  have hb4 := b4.toNat_lt; have hb5 := b5.toNat_lt; have hb6 := b6.toNat_lt; have hb7 := b7.toNat_lt
  have h1 : (b0.toUInt64 <<< 8 ||| b1.toUInt64).toNat = b0.toNat * 256 + b1.toNat := by simpa [UInt8.toNat_toUInt64] using step b0.toUInt64 b1 (by simp [UInt8.toNat_toUInt64]; omega)
  have h2 := step _ b2 (by rw [h1]; omega)
  have h3 := step _ b3 (by rw [h2, h1]; omega)
  have h4 := step _ b4 (by rw [h3, h2, h1]; omega)
  have h5 := step _ b5 (by rw [h4, h3, h2, h1]; omega)
  have h6 := step _ b6 (by rw [h5, h4, h3, h2, h1]; omega)
  rw [step _ b7 (by rw [h6, h5, h4, h3, h2, h1]; omega), h6, h5, h4, h3, h2, h1]; simp [beNum]; omega

@[simp] public theorem length_beBytes (k v : Nat) : (beBytes k v).length = k := by induction k <;> simp [beBytes, *]
@[simp] public theorem length_serializeBE8 (ws : List Nat) : (serializeBE8 ws).length = 8 * ws.length := by
  induction ws with | nil => simp [serializeBE8] | cons _ _ ih =>
    rw [serializeBE8, List.map_cons, List.flatten_cons, List.length_append, length_beBytes, ← serializeBE8, ih]; simp [Nat.mul_succ]; omega
public theorem getD_beBytes (k v i : Nat) : (beBytes k v).getD i 0 = if i < k then v / 256 ^ (k - 1 - i) % 256 else 0 := by
  induction k generalizing i with | zero => simp [beBytes] | succ k ih =>
    cases i with | zero => simp [beBytes] | succ i => rw [beBytes, List.getD_cons_succ, ih]; simp [show k - (i + 1) = k - 1 - i by omega]

public theorem getD_serializeBE8 (ws : List Nat) (q : Nat) :
    (serializeBE8 ws).getD q 0 = if q < 8 * ws.length then ws.getD (q / 8) 0 / 256 ^ (7 - q % 8) % 256 else 0 := by
  induction ws generalizing q with | nil => simp [serializeBE8] | cons x xs ih =>
    rw [serializeBE8, List.map_cons, List.flatten_cons, List.getD_eq_getElem?_getD]; by_cases hq : q < 8
    · rw [List.getElem?_append_left (by simp [length_beBytes, hq]), ← List.getD_eq_getElem?_getD, getD_beBytes, ite_eq_left hq]
      have : q / 8 = 0 := Nat.div_eq_of_lt hq; have : q % 8 = q := Nat.mod_eq_of_lt hq
      rw [ite_eq_left (by simp; omega)]; simp [*]
    · rw [List.getElem?_append_right (by simp [length_beBytes]; omega), length_beBytes, ← serializeBE8, ← List.getD_eq_getElem?_getD, ih]
      have hdm1 := Nat.div_add_mod q 8; have hdm2 := Nat.div_add_mod (q - 8) 8
      have hm1 := Nat.mod_lt q (by decide : 0 < 8); have hm2 := Nat.mod_lt (q - 8) (by decide : 0 < 8)
      by_cases hlen : q - 8 < 8 * xs.length
      · rw [ite_eq_left hlen, ite_eq_left (by simp; omega), show q / 8 = (q - 8) / 8 + 1 by omega, show q % 8 = (q - 8) % 8 by omega]; simp
      · rw [ite_eq_right hlen, ite_eq_right (by simp; omega)]

public theorem length_beWords8N (k : Nat) (bs : List Nat) : (beWords8N k bs).length = k := by
  induction k generalizing bs <;> simp [beWords8N, *]

public theorem getD_beWords8N (k : Nat) (bs : List Nat) (j : Nat) (hj : j < k) :
    (beWords8N k bs).getD j 0 = beNum ((bs.drop (8 * j)).take 8) := by
  induction k generalizing bs j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => simp [beWords8N]
    | succ j => rw [beWords8N, List.getD_cons_succ, ih _ _ (by omega), List.drop_drop, show 8 + 8 * j = 8 * (j + 1) by omega]

private theorem take_8_eq (l : List Nat) (off : Nat) (h : off + 8 ≤ l.length) :
    (l.drop off).take 8 =
      [l.getD off 0, l.getD (off + 1) 0, l.getD (off + 2) 0, l.getD (off + 3) 0,
       l.getD (off + 4) 0, l.getD (off + 5) 0, l.getD (off + 6) 0, l.getD (off + 7) 0] := by
  have step : ∀ (n : Nat) (xs : List Nat), n ≤ xs.length →
      xs.take n = List.ofFn (fun i : Fin n => xs.getD i.1 0) := fun n => by
    induction n with
    | zero => intro _ _; simp
    | succ n ih => intro xs hx; cases xs with | nil => simp at hx | cons x xs => simp [List.take_succ_cons, List.ofFn_succ, ih xs (by simp at hx; omega)]
  have hm := step 8 (l.drop off) (by simp; omega)
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, List.getD_eq_getElem?_getD, List.getElem?_drop] at hm
  exact hm

public theorem getD_beWords8 (bs : List Nat) (hbs : bs.length = 128) (j : Nat) (hj : j < 16) :
    (beWords8 bs).getD j 0 = beNum [bs.getD (8 * j) 0, bs.getD (8 * j + 1) 0, bs.getD (8 * j + 2) 0, bs.getD (8 * j + 3) 0,
      bs.getD (8 * j + 4) 0, bs.getD (8 * j + 5) 0, bs.getD (8 * j + 6) 0, bs.getD (8 * j + 7) 0] := by
  rw [beWords8, hbs, show 128 / 8 = 16 from rfl, getD_beWords8N 16 bs j hj, take_8_eq bs (8 * j) (by omega)]

public theorem sha512Blocks_succ (k : Nat) (d h : List Nat) (h128 : 128 * (k + 1) ≤ d.length) :
    sha512Blocks (k + 1) d h = sha512Compress (sha512Blocks k d h) (beWords8 ((d.drop (128 * k)).take 128)) := by
  induction k generalizing d h with
  | zero => simp [sha512Blocks]
  | succ k ih =>
    rw [show sha512Blocks (k + 1 + 1) d h = sha512Blocks (k + 1) (d.drop 128) (sha512Compress h (beWords8 (d.take 128))) from rfl,
      ih (d.drop 128) _ (by simp; omega), List.drop_drop, show 128 + 128 * k = 128 * (k + 1) by omega, ← sha512Blocks]

public theorem sha512PadZeros_cases (n : Nat) :
    (n % 128 < 112 → sha512PadZeros n = 111 - n % 128) ∧ (112 ≤ n % 128 → sha512PadZeros n = 239 - n % 128) := by
  have := Nat.div_add_mod n 128; have := Nat.mod_lt n (by decide : 0 < 128); simp only [sha512PadZeros]; constructor <;> intro h
  · by_cases h111 : n % 128 = 111
    · rw [show n + 17 = 128 * (n / 128 + 1) by omega, Nat.mul_mod_right]; omega
    · rw [show n + 17 = 128 * (n / 128) + (n % 128 + 17) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show n + 17 = 128 * (n / 128 + 1) + (n % 128 - 111) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega

public theorem sha512Pad_blocks (msg : List Nat) :
    (sha512Pad msg).length / 128 = msg.length / 128 + if msg.length % 128 < 112 then 1 else 2 := by
  have hlen : (sha512Pad msg).length = msg.length + 1 + sha512PadZeros msg.length + 16 := by simp [sha512Pad]; omega
  have := Nat.div_add_mod msg.length 128; have ⟨hlt, hge⟩ := sha512PadZeros_cases msg.length
  by_cases hc : msg.length % 128 < 112
  · rw [hlen, hlt hc, ite_eq_left hc, show msg.length + 1 + (111 - msg.length % 128) + 16 = 128 * (msg.length / 128 + 1) by omega, Nat.mul_div_right _ (by decide)]
  · rw [hlen, hge (by omega), ite_eq_right hc, show msg.length + 1 + (239 - msg.length % 128) + 16 = 128 * (msg.length / 128 + 2) by omega, Nat.mul_div_right _ (by decide)]

public theorem sha512Blocks_pad_split (msg : List Nat) :
    sha512Blocks ((sha512Pad msg).length / 128) (sha512Pad msg) iv512 =
      sha512Blocks (if msg.length % 128 < 112 then 1 else 2)
        (msg.drop (128 * (msg.length / 128)) ++ [0x80] ++ List.replicate (sha512PadZeros msg.length) 0 ++ beBytes 16 (8 * msg.length))
        (sha512Blocks (msg.length / 128) msg iv512) := by
  have hs := Nat.div_add_mod msg.length 128; have h128 : 128 * (msg.length / 128) ≤ msg.length := by omega
  have hdrop : (sha512Pad msg).drop (128 * (msg.length / 128)) =
      msg.drop (128 * (msg.length / 128)) ++ [0x80] ++ List.replicate (sha512PadZeros msg.length) 0 ++ beBytes 16 (8 * msg.length) := by
    simp [sha512Pad, List.append_assoc, List.drop_append_of_le_length h128]
  have hblocks : ∀ a b (m tail h : List Nat), a ≤ m.length / 128 →
      sha512Blocks (a + b) (m ++ tail) h = sha512Blocks b ((m ++ tail).drop (128 * a)) (sha512Blocks a m h) := fun a b => by
    induction a with
    | zero => intro m tail h _; simp [sha512Blocks]
    | succ a ih =>
      intro m tail h ha; have hm := Nat.div_add_mod m.length 128; have h1 : 128 ≤ m.length := by omega
      have hdiv := Nat.div_eq_sub_div (by decide : 0 < 128) h1; have hm' := Nat.div_add_mod (m.length - 128) 128
      rw [Nat.succ_add, sha512Blocks, List.take_append_of_le_length h1, List.drop_append_of_le_length h1,
        ih (m.drop 128) tail _ (by simp only [List.length_drop]; omega),
        List.drop_append_of_le_length (by simp only [List.length_drop]; omega),
        List.drop_append_of_le_length (by omega), List.drop_drop,
        show 128 + 128 * a = 128 * (a + 1) by omega, ← sha512Blocks]
  have hadd := hblocks (msg.length / 128) (if msg.length % 128 < 112 then 1 else 2) msg
    ([0x80] ++ List.replicate (sha512PadZeros msg.length) 0 ++ beBytes 16 (8 * msg.length)) iv512 (Nat.le_refl _)
  rw [sha512Pad_blocks, show sha512Pad msg = msg ++ ([0x80] ++ List.replicate (sha512PadZeros msg.length) 0 ++ beBytes 16 (8 * msg.length)) by simp [sha512Pad, List.append_assoc],
    hadd, ← hdrop]; simp [sha512Pad, List.append_assoc]

set_option mp.autoProve false in
-- Rotate 64-bit word `x` right by `r` bits (`1 ≤ r < 64`).
mp def inline mpRotr64 (x : Labeled ℓ UInt64) (r : UInt64) requires 0 < r ∧ r < 64 ensures result = rotr64 x r : Labeled ℓ UInt64 :=
  (x >>> r) ||| (x <<< (64 - r))

mp prove mpRotr64 by
  mp_vcgen
  · have hpre := ‹mpRotr64.Pre x r›; simp only [mpRotr64.Pre] at hpre
    simp only [mpRotr64.Post]; exact toNat_rotr64 x r hpre.1 hpre.2
  all_goals
    simp only [mpRotr64.Pre, Scalar.toNat_u64, show (64 : UInt64).toNat = 64 from rfl] at *
    have hsub : (64 - r).toNat = 64 - r.toNat := UInt64.toNat_sub_of_le 64 r (by rw [UInt64.le_iff_toNat_le]; simp [show (64 : UInt64).toNat = 64 from rfl]; omega)
    simp only [hsub] at *; omega

set_option mp.autoProve false in
-- Expand the 16-word block prefix into all 80 message schedule words in place.
mp def expandSchedule (w : &mut Arr (Labeled ℓ UInt64) roundCount)
    ensures ∀ m, m.length = 16 → (∀ j, j < 16 → word64 (nats64 w) j = m.getD j 0) →
      nats64 w' = sha512Schedule m : Unit := do
  for t in 0...<64 invariant pref _ => nats64 w' = scheduleGo 16 pref.length (nats64 w) do
    let s0 := mpRotr64 w[t + 1] 1 ^^^ mpRotr64 w[t + 1] 8 ^^^ (w[t + 1] >>> 7)
    let s1 := mpRotr64 w[t + 14] 19 ^^^ mpRotr64 w[t + 14] 61 ^^^ (w[t + 14] >>> 6)
    w[t + 16] := w[t] +% s0 +% w[t + 9] +% s1

mp prove expandSchedule by
  mp_vcgen
  mp_case loop_entry => rfl
  mp_case loop_step =>
    obtain ⟨ht, -⟩ := Range.split_eq hsplit; simp only [Scalar.toNat_usize, Nat.zero_add] at ht
    simp only [mpRotr64.Post, List.length_append, List.length_singleton] at *; subst ht
    rw [nats64_set, scheduleGo_succ, Nat.add_comm 16 pref.length]; simp only [scheduleStep, word64, smallSigma0, smallSigma1]
    simp only [toNat_add64, UInt64.toNat_xor,
      fun x => toNat_shr64 x 7 (by decide), fun x => toNat_shr64 x 6 (by decide),
      toNat64_getElem, word64,
      show pref.length + 16 - 16 = pref.length by omega,
      show pref.length + 16 - 15 = pref.length + 1 by omega,
      show pref.length + 16 - 7 = pref.length + 9 by omega,
      show pref.length + 16 - 2 = pref.length + 14 by omega,
      show (1 : UInt64).toNat = 1 from rfl, show (8 : UInt64).toNat = 8 from rfl,
      show (19 : UInt64).toNat = 19 from rfl, show (61 : UInt64).toNat = 61 from rfl, *]; rfl
  mp_case loop_exit =>
    simp only [expandSchedule.Post, length_range_usize] at *; intro m hm hagree
    rw [hinv, scheduleGo_eq_sha512Schedule (nats64 w) (by simp [nats64]), show (nats64 w).take 16 = m by
      apply List.ext_getElem (by simp [nats64, hm]); intro j h1 _; simp only [List.length_take, nats64, List.length_map, Vector.length_toList] at h1
      rw [List.getElem_take, list_getElem_eq_getD _ j (by simp [nats64]; omega), ← word64, hagree j (by omega), ← list_getElem_eq_getD _ j (by omega)]]
  all_goals (first | (simp [mpRotr64.Pre]; done) | (
    (try have hlen := congrArg List.length ‹_ = _ ++ _ :: _›)
    (try obtain ⟨rfl, _⟩ := Range.split_eq ‹_ = _ ++ _ :: _›)
    (try dsimp only at *)
    (try simp only [Scalar.toNat_usize, Scalar.toNat_u64, Scalar.bound_usize, sizeMax, length_range_usize, List.length_append, List.length_cons,
      show (6 : UInt64).toNat = 6 from rfl, show (7 : UInt64).toNat = 7 from rfl] at *)
    omega))

set_option mp.autoProve false in
-- Execute one SHA-512 compression round on the 8-word state `st`.
mp def inline compressRound (st : &mut Arr (Labeled ℓ UInt64) 8) (wt kt : Labeled ℓ UInt64)
    ensures nats64 st' = sha512Round (nats64 st) wt kt : Unit := do
  let a := st[0]; let b := st[1]; let c := st[2]; let d := st[3]
  let e := st[4]; let f := st[5]; let g := st[6]; let h := st[7]
  let s1 := mpRotr64 e 14 ^^^ mpRotr64 e 18 ^^^ mpRotr64 e 41
  let s0 := mpRotr64 a 28 ^^^ mpRotr64 a 34 ^^^ mpRotr64 a 39
  let t1 := h +% s1 +% ((e &&& f) ^^^ (~~~e &&& g)) +% kt +% wt
  let t2 := s0 +% ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
  st[0] := t1 +% t2; st[1] := a; st[2] := b; st[3] := c; st[4] := d +% t1; st[5] := e; st[6] := f; st[7] := g

mp prove compressRound by
  mp_vcgen
  mp_case post =>
    simp only [compressRound.Post, mpRotr64.Post, nats64_set] at *; rw [nats64_eight]
    simp [sha512Round, bigSigma1, bigSigma0, ch64, maj64, not64, -UInt64.toNat_add, toNat_add64, UInt64.toNat_xor, UInt64.toNat_and, UInt64.toNat_not, *]
  all_goals simp_all [mpRotr64.Pre]

set_option mp.autoProve false in
-- Compress the expanded 80-word schedule `w` into the 8-word hash state `h`.
public mp def compress (h : &mut Arr (Labeled ℓ UInt64) 8)
    (w : &Arr (Labeled ℓ UInt64) roundCount) (k : &Arr UInt64 roundCount) requires k = kTab
    ensures nats64 h' = List.zipWith add64 (nats64 h) (sha512Rounds (nats64 w) roundCount (nats64 h)) : Unit := do
  let mut st : Arr (Labeled ℓ UInt64) 8 := h
  for t in 0...<roundCount invariant pref _ => nats64 st' = sha512Rounds (nats64 w) pref.length (nats64 h) do
    compressRound (&mut st) w[t] k[t]
  for i in 0...<8 invariant pref _ => ∀ j (hj : j < 8), h'[j] = if j < pref.length then h[j] +% st[j] else h[j] do
    h[i] := h[i] +% st[i]

mp prove compress by
  mp_vcgen
  mp_case loop_entry.t => rfl
  mp_case loop_step.t =>
    obtain ⟨ht, _⟩ := Range.split_usize hsplit; simp only [compressRound.Post, compress.Pre] at *
    first | (exfalso; omega) |
      (rw [‹nats64 _ = sha512Round _ _ _›, hinv, List.length_append, List.length_singleton,
        sha512Rounds, toNat64_getElem, ‹k = kTab›]; erw [kTab_toNat _ (by dsimp [roundCount]; omega)]; rw [ht])
  mp_case loop_entry.i => simp
  mp_case loop_step.i =>
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    first | (exfalso; omega) | (intro j hj; have := hinv j hj; have := hinv _ ‹_ < 8›; simp only [Vector.getElem_set, List.length_append, List.length_singleton]; grind)
  mp_case loop_exit =>
    simp only [compress.Post, roundCount, length_range_usize] at *
    rw [nats64_eq_zipWith fun j hj => by simpa [hj] using hinv j hj, ‹nats64 st' = sha512Rounds (nats64 w) 80 (nats64 h)›]
  mp_case pre => exact True.intro

private theorem replicate_append {α : Type _} (a b : Nat) (x : α) : List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with | zero => simp | succ a ih => simp [List.replicate_succ, ih, Nat.succ_add]

/-- Byte list view of a byte slice. -/
@[expose] public def bytes8 (s : Slice UInt8) : List Nat := s.toList.map UInt8.toNat
/-- Byte list view of a fixed-size byte array. -/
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
public theorem toNat_u64Byte (w s : UInt64) (hs : s.toNat < 64) : ((w >>> s &&& 255).toUInt8).toNat = w.toNat / 2 ^ s.toNat % 256 := by
  rw [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow, show (255 : UInt64).toNat = 255 from rfl, and_255_eq_mod, Nat.mod_mod]

private theorem beBytes_16_eq (v : Nat) (hv : v < 2 ^ 64) : beBytes 16 v = List.replicate 8 0 ++ beBytes 8 v := by
  have hdiv : ∀ k m, v < 256 ^ m → beBytes (k + m) v = List.replicate k 0 ++ beBytes m v := fun k m hlt => by
    induction k with | zero => simp | succ k ih =>
      rw [Nat.succ_add, beBytes, List.replicate_succ, List.cons_append, ih,
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))), Nat.zero_mod]
  simpa using hdiv 8 8 (by simpa [pow_eight_eq] using hv)

private theorem bytes8Arr_set_getD {n : Nat} (a : Vector UInt8 n) (k q : Nat) (x : UInt8) (hk : k < n) :
    (bytes8Arr (a.set k x hk)).getD q 0 = if q = k then x.toNat else (bytes8Arr a).getD q 0 := by
  rw [bytes8Arr_set, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  by_cases hqc : q = k
  · subst hqc; rw [List.getElem?_set_self (by simp [hk])]; simp
  · simp [hqc, List.getElem?_set_ne (Ne.symm hqc)]

private theorem bytes8Arr_set_step {n k q : Nat} (a : Vector UInt8 n) (v : UInt8) (hk : k < n) {f : Nat → Nat}
    (hq : q < k + 1) (hinv : ∀ j, j < k → (bytes8Arr a).getD j 0 = f j) (hval : v.toNat = f k) :
    (bytes8Arr (a.set k v hk)).getD q 0 = f q := by
  rw [bytes8Arr_set_getD]; by_cases hqc : q = k
  · subst hqc; simp [hval]
  · rw [ite_eq_right hqc, hinv q (by omega)]

private theorem block_eq_take_drop (blk : Vector UInt8 128) (msg : List Nat) (off : Nat) (h128 : off + 128 ≤ msg.length)
    (hinv : ∀ q, q < 128 → (bytes8Arr blk).getD q 0 = msg.getD (off + q) 0) :
    bytes8Arr blk = (msg.drop off).take 128 := by
  apply List.ext_getElem (by simp; omega); intro q h1 _; simp only [length_bytes8Arr] at h1
  rw [list_getElem_eq_getD _ q (by simp [h1]), hinv q h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : off + q < msg.length),
    Option.getD_some, List.getElem_take, List.getElem_drop]

private theorem build_pad_block (msg : List Nat) (k rem : Nat) (hk : k = msg.length / 128) (hr : rem = msg.length % 128) (blk : Vector UInt8 128)
    (hblk : ∀ q, q < 128 → (bytes8Arr blk).getD q 0 = if q < rem then msg.getD (128 * k + q) 0 else if q = rem then 0x80 else 0) :
    bytes8Arr blk = msg.drop (128 * k) ++ [0x80] ++ List.replicate (127 - rem) 0 := by
  have hm := Nat.div_add_mod msg.length 128; have hrlt : rem < 128 := hr ▸ Nat.mod_lt _ (by decide)
  have htake : (msg.drop (128 * k)).length = rem := by simp [hk]; omega
  apply List.ext_getElem (by simp [htake]; omega); intro q h1 _; simp only [length_bytes8Arr] at h1
  rw [list_getElem_eq_getD _ q (by simp [h1]), hblk q h1]
  by_cases hqr : q < rem
  · rw [ite_eq_left hqr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 128 * k + q < msg.length),
      Option.getD_some, List.getElem_append_left (by simp [htake]; omega), List.getElem_append_left (by omega), List.getElem_drop]
  · by_cases hqe : q = rem
    · subst hqe; simp only [ite_eq_right hqr, ↓reduceIte]
      rw [List.getElem_append_left (by simp [htake]), List.getElem_append_right (by simp [htake])]; simp [htake]
    · rw [ite_eq_right hqr, ite_eq_right hqe, List.getElem_append_right (by simp [htake]; omega), List.getElem_replicate]

private theorem sha512_tail1 (msg : List Nat) (blk : Vector UInt8 128) (hsmall : msg.length % 128 < 112) (hbound : msg.length ≤ maxLen)
    (hblk : ∀ q, q < 128 → (bytes8Arr blk).getD q 0 = if q < msg.length % 128 then msg.getD (msg.length / 128 * 128 + q) 0 else if q = msg.length % 128 then 0x80 else 0)
    (n16 : Nat) (hn16 : n16 = 8 * msg.length) :
    sha512Compress (sha512Blocks (min 8193 (msg.length / 128)) msg iv512) (beWords8 ((bytes8Arr blk).take 112 ++ beBytes 16 n16)) =
      sha512Blocks ((sha512Pad msg).length / 128) (sha512Pad msg) iv512 := by
  have hq : msg.length / 128 ≤ 8192 := by simp [maxLen] at hbound; omega
  have hmin : min 8193 (msg.length / 128) = msg.length / 128 := by omega
  have hpad : sha512PadZeros msg.length = 111 - msg.length % 128 := (sha512PadZeros_cases msg.length).1 hsmall
  have hblk' : ∀ q, q < 128 → (bytes8Arr blk).getD q 0 = if q < msg.length % 128 then msg.getD (128 * (msg.length / 128) + q) 0 else if q = msg.length % 128 then 0x80 else 0 := by
    intro q hq0; simpa [Nat.mul_comm] using hblk q hq0
  have hd := build_pad_block msg (msg.length / 128) (msg.length % 128) rfl rfl blk hblk'
  have hm := Nat.div_add_mod msg.length 128; have hdrop112 : (msg.drop (128 * (msg.length / 128))).length = msg.length % 128 := by simp; omega
  have hrep : (msg.drop (128 * (msg.length / 128)) ++ [0x80] ++ List.replicate (127 - msg.length % 128) 0).take 112 =
      msg.drop (128 * (msg.length / 128)) ++ [0x80] ++ List.replicate (111 - msg.length % 128) 0 := by
    rw [show 127 - msg.length % 128 = (111 - msg.length % 128) + 16 by omega, ← replicate_append,
      show msg.drop (128 * (msg.length / 128)) ++ [0x80] ++ (List.replicate (111 - msg.length % 128) 0 ++ List.replicate 16 0) =
        (msg.drop (128 * (msg.length / 128)) ++ [0x80] ++ List.replicate (111 - msg.length % 128) 0) ++ List.replicate 16 0 by simp only [List.append_assoc]]
    exact List.take_left' (by simp [hdrop112]; omega)
  have htake128 : (msg.drop (128 * (msg.length / 128)) ++ [0x80] ++ List.replicate (111 - msg.length % 128) 0 ++ beBytes 16 (8 * msg.length)).take 128 =
      msg.drop (128 * (msg.length / 128)) ++ [0x80] ++ List.replicate (111 - msg.length % 128) 0 ++ beBytes 16 (8 * msg.length) :=
    List.take_of_length_le (by simp [hdrop112]; omega)
  rw [sha512Blocks_pad_split, ite_eq_left hsmall, sha512Blocks, sha512Blocks, hmin, hpad, htake128, hn16, hd, hrep]

private theorem sha512_tail2 (msg : List Nat) (blk1 blk2 : Vector UInt8 128) (hlarge : 112 ≤ msg.length % 128) (hbound : msg.length ≤ maxLen)
    (hblk1 : ∀ q, q < 128 → (bytes8Arr blk1).getD q 0 = if q < msg.length % 128 then msg.getD (msg.length / 128 * 128 + q) 0 else if q = msg.length % 128 then 0x80 else 0)
    (hblk2 : ∀ q, q < 112 → (bytes8Arr blk2).getD q 0 = 0) (n16 : Nat) (hn16 : n16 = 8 * msg.length) :
    sha512Compress (sha512Compress (sha512Blocks (min 8193 (msg.length / 128)) msg iv512) (beWords8 (bytes8Arr blk1)))
        (beWords8 ((bytes8Arr blk2).take 112 ++ beBytes 16 n16)) =
      sha512Blocks ((sha512Pad msg).length / 128) (sha512Pad msg) iv512 := by
  have hq : msg.length / 128 ≤ 8192 := by simp [maxLen] at hbound; omega
  have hmin : min 8193 (msg.length / 128) = msg.length / 128 := by omega
  have hrlt : msg.length % 128 < 128 := Nat.mod_lt _ (by decide)
  have hpad : sha512PadZeros msg.length = 239 - msg.length % 128 := (sha512PadZeros_cases msg.length).2 hlarge
  have hblk1' : ∀ q, q < 128 → (bytes8Arr blk1).getD q 0 = if q < msg.length % 128 then msg.getD (128 * (msg.length / 128) + q) 0 else if q = msg.length % 128 then 0x80 else 0 := by
    intro q hq0; simpa [Nat.mul_comm] using hblk1 q hq0
  have hd1 := build_pad_block msg (msg.length / 128) (msg.length % 128) rfl rfl blk1 hblk1'
  have hd2 : (bytes8Arr blk2).take 112 = List.replicate 112 0 := List.ext_getElem (by simp) fun q h1 _ => by
    simp only [List.length_take, length_bytes8Arr, Nat.min_eq_left (by omega : 112 ≤ 128)] at h1
    rw [List.getElem_take, list_getElem_eq_getD _ q (by simp; omega), hblk2 q h1, List.getElem_replicate]
  have hm := Nat.div_add_mod msg.length 128; have hdrop112 : (msg.drop (128 * (msg.length / 128))).length = msg.length % 128 := by simp; omega
  have hcomb : msg.drop (128 * (msg.length / 128)) ++ [0x80] ++ List.replicate (239 - msg.length % 128) 0 ++ beBytes 16 (8 * msg.length) =
      (msg.drop (128 * (msg.length / 128)) ++ [0x80] ++ List.replicate (127 - msg.length % 128) 0) ++ (List.replicate 112 0 ++ beBytes 16 (8 * msg.length)) := by
    rw [show 239 - msg.length % 128 = (127 - msg.length % 128) + 112 by omega, ← replicate_append]; simp only [List.append_assoc]
  have hlen1 : (msg.drop (128 * (msg.length / 128)) ++ [0x80] ++ List.replicate (127 - msg.length % 128) 0).length = 128 := by simp [hdrop112]; omega
  have htake128 : ((msg.drop (128 * (msg.length / 128)) ++ [0x80] ++ List.replicate (127 - msg.length % 128) 0) ++ (List.replicate 112 0 ++ beBytes 16 (8 * msg.length))).take 128 =
      msg.drop (128 * (msg.length / 128)) ++ [0x80] ++ List.replicate (127 - msg.length % 128) 0 := List.take_left' hlen1
  have hdrop128 : ((msg.drop (128 * (msg.length / 128)) ++ [0x80] ++ List.replicate (127 - msg.length % 128) 0) ++ (List.replicate 112 0 ++ beBytes 16 (8 * msg.length))).drop 128 =
      List.replicate 112 0 ++ beBytes 16 (8 * msg.length) := List.drop_left' hlen1
  have htake128' : (List.replicate 112 0 ++ beBytes 16 (8 * msg.length)).take 128 = List.replicate 112 0 ++ beBytes 16 (8 * msg.length) :=
    List.take_of_length_le (by simp [length_beBytes])
  rw [sha512Blocks_pad_split, ite_eq_right (by omega), sha512Blocks, sha512Blocks, sha512Blocks, hmin, hpad, hcomb, htake128, hdrop128,
    htake128', hn16, hd1, hd2]

set_option mp.autoProve false in
-- Decode 16 big-endian 64-bit words from a 128-byte block, expand the schedule, and compress into `h`.
mp def compressBlock (h : &mut Arr (Labeled ℓ UInt64) 8)
    (blk : &Arr (Labeled ℓ UInt8) blockLen) (k : &Arr UInt64 roundCount) requires k = kTab
    ensures nats64 h' = sha512Compress (nats64 h) (beWords8 (bytes8Arr blk)) : Unit := do
  let mut w : Arr (Labeled ℓ UInt64) roundCount := Vector.replicate 80 0
  for j in 0...<16 invariant pref _ => ∀ q, q < pref.length → word64 (nats64 w') q =
      beNum [(bytes8Arr blk).getD (8 * q) 0, (bytes8Arr blk).getD (8 * q + 1) 0, (bytes8Arr blk).getD (8 * q + 2) 0, (bytes8Arr blk).getD (8 * q + 3) 0,
        (bytes8Arr blk).getD (8 * q + 4) 0, (bytes8Arr blk).getD (8 * q + 5) 0, (bytes8Arr blk).getD (8 * q + 6) 0, (bytes8Arr blk).getD (8 * q + 7) 0] do
    let b0 := blk[8 * j]; let b1 := blk[8 * j + 1]; let b2 := blk[8 * j + 2]; let b3 := blk[8 * j + 3]
    let b4 := blk[8 * j + 4]; let b5 := blk[8 * j + 5]; let b6 := blk[8 * j + 6]; let b7 := blk[8 * j + 7]
    w[j] := (((((((b0.toUInt64 <<< 8 ||| b1.toUInt64) <<< 8 ||| b2.toUInt64) <<< 8 ||| b3.toUInt64) <<< 8 ||| b4.toUInt64) <<< 8 ||| b5.toUInt64) <<< 8 ||| b6.toUInt64) <<< 8) ||| b7.toUInt64
  expandSchedule (&mut w); compress (&mut h) (&w) (&k)

mp prove compressBlock by
  mp_vcgen
  mp_case loop_entry => simp only [List.length_nil] at *; omega
  mp_case loop_step =>
    intro q hq; obtain ⟨rfl, _⟩ := Range.split_usize hsplit; simp only [List.length_append, List.length_singleton] at hq
    by_cases hqc : q = pref.length
    · subst hqc; rw [word64, nats64_set, List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp [nats64]; omega), Option.getD_some, toNat_be64]; simp [getD_bytes8Arr]
    · have h1 := hinv q (by omega); simp only [word64, List.getD_eq_getElem?_getD, nats64_set, List.getElem?_set_ne (Ne.symm hqc)] at *; exact h1
  mp_case loop_exit =>
    simp only [compressBlock.Post, compress.Post, expandSchedule.Post, length_range_usize] at *
    rw [h_compress, h_expandSchedule _ (by simp [beWords8, length_beWords8N]) fun j hj => (hinv j hj).trans (getD_beWords8 (bytes8Arr blk) (by simp) j hj).symm]; rfl
  mp_case pre => first | exact h_pre | trivial
  first | done | all_goals ((try obtain ⟨rfl, _⟩ := Range.split_usize hsplit); (try obtain ⟨rfl, _⟩ := Range.split_eq hsplit); (try simp only [compressBlock.Pre, Scalar.toNat_usize, Scalar.toNat_u64, Scalar.bound_usize, sizeMax, show (8 : UInt64).toNat = 8 from rfl] at *); omega)

private theorem u64_mul8 (n : Nat) (hn : n < 8) : (8 * UInt64.ofNat n).toNat = 8 * n := by rw [UInt64.toNat_mul, UInt64.toNat_ofNat]; simp; omega
private theorem u64_sh56 (n : Nat) (hn : n < 8) : (56 - 8 * UInt64.ofNat n).toNat = 8 * (7 - n) := by
  rw [UInt64.toNat_sub_of_le 56 _ (by rw [UInt64.le_iff_toNat_le, u64_mul8 n hn]; simp; omega), u64_mul8 n hn]; simp; omega
private theorem u64_and_255_lt (x : UInt64) : (x &&& 255).toNat < 256 := by rw [UInt64.toNat_and]; exact Lib.and_255_lt _

set_option mp.autoProve false in
-- Write the 16-byte big-endian bit length `8 * total` into the last 16 bytes of `blk`.
mp def writeBe128 (blk : &mut Arr (Labeled ℓ UInt8) blockLen) (total : UInt64) requires total ≤ maxLen
    ensures bytes8Arr blk' = (bytes8Arr blk).take 112 ++ beBytes 16 (8 * total) : Unit := do
  let bits : UInt64 := total * 8
  for j in 0...<8 invariant pref _ => ∀ q, q < 128 → (bytes8Arr blk').getD q 0 =
      if 112 ≤ q ∧ q < 112 + pref.length then 0
      else if 120 ≤ q ∧ q < 120 + pref.length then (8 * total.toNat) / 256 ^ (127 - q) % 256
      else (bytes8Arr blk).getD q 0 do
    blk[112 + j] := 0
    blk[120 + j] := ((bits >>> (56 - 8 * j.toUInt64)) &&& 255).toUInt8

mp prove writeBe128 by
  mp_vcgen
  mp_case loop_entry => simp only [List.length_nil, Nat.add_zero] at *; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  mp_case loop_step =>
    intro q hq; obtain ⟨rfl, -⟩ := Range.split_usize hsplit; simp only [writeBe128.Pre, Scalar.toNat_usize, Scalar.toNat_u64, List.length_append, List.length_singleton] at *
    have hsub := u64_sh56 pref.length (by omega)
    by_cases hqc2 : q = 120 + pref.length
    · subst hqc2; have hmul : (total * 8).toNat = 8 * total.toNat := by rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by simp [maxLen] at *; omega), Nat.mul_comm]
      rw [bytes8Arr_set_getD, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left (by omega), toNat_u64Byte _ _ (by rw [hsub]; omega), hsub, hmul, pow_eight_eq, show 7 - pref.length = 127 - (120 + pref.length) by omega]
    · by_cases hqc1 : q = 112 + pref.length
      · subst hqc1; rw [bytes8Arr_set_getD, ite_eq_right (by omega), bytes8Arr_set_getD, ite_eq_left rfl, ite_eq_left (by omega)]; rfl
      · rw [bytes8Arr_set_getD, ite_eq_right hqc2, bytes8Arr_set_getD, ite_eq_right hqc1, hinv q hq]; repeat (first | rfl | omega | split)
  mp_case loop_exit =>
    simp only [writeBe128.Post, writeBe128.Pre, length_range_usize] at *
    have hmul : 8 * total.toNat < 2 ^ 64 := by simp [maxLen] at *; omega
    rw [beBytes_16_eq (8 * total.toNat) hmul]; apply List.ext_getElem (by simp [length_beBytes]); intro q h1 _; simp only [length_bytes8Arr] at h1
    rw [list_getElem_eq_getD _ q (by simp [h1]), hinv q h1]
    by_cases h112 : q < 112
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), List.getElem_append_left (by simp; omega), List.getElem_take, list_getElem_eq_getD _ q (by simp; omega)]
    · rw [List.getElem_append_right (by simp; omega)]; simp only [show (List.take 112 (bytes8Arr blk)).length = 112 by simp]
      by_cases h120 : q < 120
      · rw [ite_eq_left (by omega), List.getElem_append_left (by simp; omega), List.getElem_replicate]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), List.getElem_append_right (by simp; omega)]
        have hidx : q - 112 - 8 = q - 120 := by omega
        simp only [List.length_replicate, hidx]
        have hb := getD_beBytes 8 (8 * total.toNat) (q - 120); rw [ite_eq_left (by omega), ← list_getElem_eq_getD _ (q - 120) (by simp [length_beBytes]; omega)] at hb
        rw [hb, show 8 - 1 - (q - 120) = 127 - q by omega]
  all_goals
    (try obtain ⟨rfl, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›)
    (try simp only [writeBe128.Pre, maxLen, Scalar.toNat_usize, Scalar.toNat_u64, Scalar.bound_usize, Scalar.bound_u64, sizeMax, show (8 : UInt64).toNat = 8 from rfl, show (56 : UInt64).toNat = 56 from rfl] at *)
    first | done | omega | (exfalso; exact ‹¬ _ < 256› (u64_and_255_lt _)) | {
      exfalso; have hof : (UInt64.ofNat pref.length).toNat = pref.length := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (by omega) (by decide : 8 < 2 ^ 64))
      have h8p := u64_mul8 pref.length (by omega); have hsh := u64_sh56 pref.length (by omega); (try simp only [hof, h8p, hsh] at *); omega }

set_option mp.autoProve false in
-- Serialize the 8 hash words `h` into 64 big-endian bytes in `out`.
mp def putDigest (h : &Arr (Labeled ℓ UInt64) 8) (out : &mut Arr (Labeled ℓ UInt8) hashLen)
    ensures bytes8Arr out' = serializeBE8 (nats64 h) : Unit := do
  for i in 0...<8 invariant prefI _ => ∀ q, q < 8 * prefI.length → (bytes8Arr out').getD q 0 = (nats64 h).getD (q / 8) 0 / 256 ^ (7 - q % 8) % 256 do
    let w := h[i]
    for j in 0...<8 invariant prefJ _ => ∀ q, q < 8 * i + prefJ.length → (bytes8Arr out').getD q 0 = (nats64 h).getD (q / 8) 0 / 256 ^ (7 - q % 8) % 256 do
      out[8 * i + j] := ((w >>> (56 - 8 * j.toUInt64)) &&& 255).toUInt8

mp prove putDigest by
  mp_vcgen
  mp_case obligation =>
    (try obtain ⟨rfl, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›)
    (try simp only [Scalar.toNat_usize, Scalar.toNat_u64, Scalar.bound_usize, Scalar.bound_u64, sizeMax, show (8 : UInt64).toNat = 8 from rfl, show (56 : UInt64).toNat = 56 from rfl] at *)
    first | done | omega | (exfalso; exact ‹¬ _ < 256› (u64_and_255_lt _)) | {
      exfalso; have hof : (UInt64.ofNat prefJ.length).toNat = prefJ.length := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (by omega) (by decide : 8 < 2 ^ 64))
      have h8p := u64_mul8 prefJ.length (by omega); have hsh := u64_sh56 prefJ.length (by omega); (try simp only [hof, h8p, hsh] at *); omega }
  mp_case loop_entry.i => simp at *
  mp_case loop_entry.j =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit; simp only [List.length_nil, Nat.add_zero] at *; exact hinv _ (by omega)
  mp_case loop_step.j =>
    intro q hq; obtain ⟨rfl, _⟩ := Range.split_usize hsplit; simp only [List.length_append, List.length_singleton, Scalar.toNat_usize] at *
    have hsub := u64_sh56 prefJ.length (by omega)
    refine bytes8Arr_set_step out' _ ‹_› hq hinv ?_
    have hdiv : (8 * i + prefJ.length) / 8 = i := by rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hmod : (8 * i + prefJ.length) % 8 = prefJ.length := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [show (8 * i).add prefJ.length = 8 * i + prefJ.length from rfl,
      toNat_u64Byte _ _ (by rw [hsub]; omega), hsub, pow_eight_eq, hdiv, hmod, toNat64_getElem, word64]
  mp_case loop_exit.j =>
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit; simp only [length_range_usize, List.length_append, List.length_singleton] at *
    intro q hq; exact hinv q (by omega)
  mp_case loop_exit.i =>
    simp only [putDigest.Post, length_range_usize] at *; apply List.ext_getElem (by simp [nats64]); intro q h1 _; simp only [length_bytes8Arr] at h1
    rw [list_getElem_eq_getD _ q (by simp [h1]), hinv q h1, list_getElem_eq_getD _ q (by simp [nats64]; omega), getD_serializeBE8, ite_eq_left (by simp [nats64]; omega)]

set_option mp.autoProve false in
-- Compute the FIPS 180-4 SHA-512 digest of `msg` into `out`.
public mp def sha512 (msg : &[Labeled ℓ UInt8]) (out : &mut Arr (Labeled ℓ UInt8) hashLen)
    requires msg.len ≤ maxLen ensures bytes8Arr out' = sha512Spec (bytes8 msg) : Unit := do
  let mut h : Arr (Labeled ℓ UInt64) 8 := #v[0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1, 0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]
  let k := kTab.make ()
  let mut blk : Arr (Labeled ℓ UInt8) blockLen := Vector.replicate 128 0
  let total := msg.len; let fullBlocks := total / blockLen; let rem := total % blockLen; let base := fullBlocks * blockLen
  for b in 0...<min fullBlocks 8193 invariant pref _ => nats64 h' = sha512Blocks (min pref.length fullBlocks) (bytes8 msg) iv512 do
    let blkOff := b * blockLen
    for i0 in 0...<blockLen invariant prefI _ => ∀ q, q < prefI.length → (bytes8Arr blk').getD q 0 = (bytes8 msg).getD (blkOff + q) 0 do
      blk[i0] := msg[blkOff + i0]
    compressBlock (&mut h) (&blk) (&k)
  for i1 in 0...<blockLen invariant pref _ => ∀ q, q < pref.length → (bytes8Arr blk').getD q 0 =
      if q < rem then (bytes8 msg).getD (base + q) 0 else if q = rem then 0x80 else 0 do
    blk[i1] := if i1 < rem then msg[base + i1] else if i1 == rem then 0x80 else 0
  if blockLen ≤ rem + 16 then
    compressBlock (&mut h) (&blk) (&k)
    for i2 in 0...<112 invariant pref _ => ∀ q, q < pref.length → (bytes8Arr blk').getD q 0 = 0 do blk[i2] := 0
  writeBe128 (&mut blk) total.toUInt64; compressBlock (&mut h) (&blk) (&k); putDigest (&h) (&mut out)

mp prove sha512 by
  mp_vcgen
  mp_case loop_entry.b => simp [nats64, sha512Blocks, iv512]
  mp_case loop_entry.i0 loop_entry.i1 loop_entry.i2 => simp at *
  mp_case loop_step.b.then =>
    first
      | (obtain ⟨rfl, -⟩ := Range.split_usize hsplit; simp only [sha512.Pre, maxLen, Slice.len, Scalar.toNat_usize, Scalar.bound_usize, sizeMax, decide_eq_true_eq, length_range_usize] at *; omega)
      | (obtain ⟨rfl, -⟩ := Range.split_usize hsplit; have hle := of_decide_eq_true h_then
         simp only [sha512.Pre, maxLen, Slice.len, Scalar.toNat_usize, length_range_usize] at *
         rw [hinv, show min pref.length (msg.toList.length / 128) = min 8193 (msg.toList.length / 128) by omega])
  mp_case loop_step.i0 =>
    first
      | ((try obtain ⟨rfl, _⟩ := Range.split_usize hsplit); (try simp only [sha512.Pre, maxLen, Scalar.toNat_usize, Scalar.bound_usize, sizeMax, Slice.len, decide_eq_true_eq] at *); omega)
      | (intro q hq; obtain ⟨rfl, _⟩ := Range.split_usize hsplit; simp only [List.length_append, List.length_singleton, Scalar.toNat_usize] at *
         refine bytes8Arr_set_step blk' _ ‹_› hq hinv ?_; rw [getD_bytes8 _ _ (by omega), Nat.zero_add])
  mp_case loop_exit.i0.else =>
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    simp only [sha512.Pre, maxLen, Slice.len, Scalar.bound_usize, sizeMax, decide_eq_true_eq, compressBlock.Post, length_range_usize, List.length_append, List.length_singleton, Scalar.toNat_usize] at *
    have h128 : 128 * (pref.length + 1) ≤ (bytes8 msg).length := by simp; have := Nat.div_add_mod msg.toList.length 128; omega
    have hblk := block_eq_take_drop blk' (bytes8 msg) (pref.length * 128) (by omega) hinv
    have hpre : nats64 h' = sha512Blocks (min pref.length (msg.toList.length / 128)) (bytes8 msg) iv512 := ‹_›
    rw [h_compressBlock, hpre, show min pref.length (msg.toList.length / 128) = pref.length by omega,
      show min (pref.length + 1) (msg.toList.length / 128) = pref.length + 1 by omega, hblk, Nat.mul_comm pref.length 128, ← sha512Blocks_succ _ _ _ h128]
  mp_case loop_step.i1 =>
    first
      | (obtain ⟨rfl, _⟩ := Range.split_usize hsplit; simp only [sha512.Pre, maxLen, Scalar.toNat_usize, Scalar.bound_usize, sizeMax, Slice.len] at *; omega)
      | (intro q hq; obtain ⟨rfl, _⟩ := Range.split_usize hsplit; simp only [List.length_append, List.length_singleton, Scalar.toNat_usize, decide_eq_true_eq] at *
         refine bytes8Arr_set_step blk' _ ‹_› hq hinv ?_; first
         | (rw [ite_eq_left (by omega : pref.length < msg.toList.length % 128), getD_bytes8 _ _ (by omega), Nat.zero_add])
         | (rw [ite_eq_right (by omega : ¬pref.length < msg.toList.length % 128)]
            first | (rw [ite_eq_left (by simp only [beq_iff_eq] at *; omega)]; simp) | (rw [ite_eq_right (by simp only [beq_iff_eq] at *; omega)]; simp)))
  mp_case loop_step.i2 =>
    first
      | (obtain ⟨rfl, _⟩ := Range.split_usize hsplit; simp only [sha512.Pre, maxLen, Scalar.toNat_usize, Scalar.bound_usize, sizeMax, Slice.len] at *; omega)
      | (intro q hq; obtain ⟨rfl, _⟩ := Range.split_usize hsplit; simp only [List.length_append, List.length_singleton] at hq; exact bytes8Arr_set_step blk' 0 ‹_› hq hinv rfl)
  mp_case loop_exit.i2.then =>
    first
      | (simp only [sha512.Pre, maxLen, Scalar.toNat_usize, Scalar.bound_usize, sizeMax, Slice.len] at *; first | done | omega)
      | (simp only [sha512.Pre, maxLen, sha512.Post, putDigest.Post, compressBlock.Post, writeBe128.Post, length_range_usize, Slice.len, Scalar.toNat_usize, decide_eq_true_eq, sha512Spec] at *
         rw [h_putDigest, h_compressBlock_2, h_compressBlock, h_writeBe128, show nats64 h' = sha512Blocks (min 8193 ((bytes8 msg).length / 128)) (bytes8 msg) iv512 by simpa using ‹nats64 h' = _›]
         exact congrArg serializeBE8 (sha512_tail2 _ _ blk' (by simp; omega) (by simp [maxLen]; omega) (by simpa using ‹∀ q, q < 128 → _›) hinv _
           (congrArg (8 * ·) ((UInt64.toNat_ofNat_of_lt' (by change _ < 2 ^ 64; omega)).trans (length_bytes8 msg).symm))))
  mp_case loop_exit.i1.else =>
    first
      | (simp only [sha512.Pre, maxLen, Scalar.toNat_usize, Scalar.bound_usize, sizeMax, Slice.len] at *; first | done | omega)
      | (simp only [sha512.Pre, maxLen, sha512.Post, putDigest.Post, compressBlock.Post, writeBe128.Post, length_range_usize, Slice.len, Scalar.toNat_usize, decide_eq_true_eq, sha512Spec] at *
         rw [h_putDigest, h_compressBlock, h_writeBe128, show nats64 h' = sha512Blocks (min 8193 ((bytes8 msg).length / 128)) (bytes8 msg) iv512 by simpa using ‹nats64 h' = _›]
         exact congrArg serializeBE8 (sha512_tail1 _ blk' (by simp; omega) (by simp [maxLen]; omega) (by simpa using hinv) _
           (congrArg (8 * ·) ((UInt64.toNat_ofNat_of_lt' (by change _ < 2 ^ 64; omega)).trans (length_bytes8 msg).symm))))
  mp_case pre.Millipede.Lib.Crypto.Sha512.writeBe128 => simp only [sha512.Pre, writeBe128.Pre, maxLen, Slice.len] at *; rw [UInt64.toNat_ofNat_of_lt' (by change _ < 2 ^ 64; omega)]; omega
  mp_case pre => first | exact h_make | trivial
  first | done | all_goals (
    (try obtain ⟨rfl, _⟩ := Range.split_usize hsplit); (try obtain ⟨rfl, _⟩ := Range.split_eq hsplit)
    (try simp only [sha512.Pre, maxLen] at *); (try simp only [Slice.len] at *)
    (try simp only [Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *)
    (try simp only [decide_eq_true_eq, length_range_usize] at *); omega)

end Millipede.Lib.Crypto.Sha512

mp unit
