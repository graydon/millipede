module

public import Millipede.Meta
public import Millipede.Lib.Crypto.Rfc8439
public import Millipede.Lib.Bytes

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

The contract of `chachaBlock` states that it computes `blockOf` of `Lib/Crypto/Rfc8439.lean`, the
block function of the RFC over lists of numbers, for an input whose words are below `2^32`.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Lib.Crypto.Ct

open Millipede
variable {ℓ : Secrecy}

/-- The word of `ctIsZero`: `x ||| (0 - x)` is at least `2^63` when `x` is not zero, since one
of `x` and `0 - x` is. -/
public theorem toNat_isZero (x : UInt64) :
    (((x ||| (0 - x)) >>> 63) - 1).toNat = if x.toNat = 0 then 2 ^ 64 - 1 else 0 := by
  by_cases hx : x.toNat = 0
  · have : x = 0 := UInt64.toNat_inj.mp hx
    subst this
    decide
  · simp only [hx, ↓reduceIte]
    have hlt := x.toNat_lt
    have hneg : (0 - x).toNat = 2 ^ 64 - x.toNat := by
      rw [UInt64.toNat_sub]
      simp
      omega
    have hor : (x ||| (0 - x)).toNat / 2 ^ 63 = 1 := by
      rw [UInt64.toNat_or, hneg]
      have h1 := Nat.left_le_or (n := x.toNat) (m := 2 ^ 64 - x.toNat)
      have h2 := Nat.right_le_or (n := x.toNat) (m := 2 ^ 64 - x.toNat)
      have h3 : x.toNat ||| (2 ^ 64 - x.toNat) < 2 ^ 64 := Nat.or_lt_two_pow hlt (by omega)
      omega
    have : (x ||| (0 - x)) >>> 63 = 1 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      exact hor
    rw [this]
    decide

/-- The word of `ctSelect` under a mask of all ones is the first. -/
public theorem toNat_select_ones (m a b : UInt64) (hm : m.toNat = 2 ^ 64 - 1) :
    ((a &&& m) ||| (b &&& ~~~m)).toNat = a.toNat := by
  rw [UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_and, UInt64.toNat_not, hm,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt a.toNat_lt]
  simp

/-- The word of `ctSelect` under a mask of zero is the second. -/
public theorem toNat_select_zero (m a b : UInt64) (hm : m.toNat = 0) :
    ((a &&& m) ||| (b &&& ~~~m)).toNat = b.toNat := by
  rw [UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_and, UInt64.toNat_not, hm]
  simp only [Nat.and_zero, Nat.zero_or, Nat.sub_zero]
  rw [show UInt64.size - 1 = 2 ^ 64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt b.toNat_lt]

-- All ones when `x` is zero, and zero otherwise: `x ||| (0 -% x)` has its top bit set exactly
-- when `x` is not zero.
set_option mp.autoProve false in
public mp def ctIsZero (x : Labeled ℓ UInt64) ensures result = if x = 0 then 2 ^ 64 - 1 else 0 :
  Labeled ℓ UInt64 := ((x ||| (0 -% x)) >>> 63) -% 1

mp prove ctIsZero by
  intro x
  vcgen [ctIsZero]
  case vc1 =>
    simp only [ctIsZero.Post]
    exact toNat_isZero x
  all_goals
    exfalso
    simp_all

-- `a` where `mask` is all ones, and `b` where it is zero.
set_option mp.autoProve false in
public mp def ctSelect (mask a b : Labeled ℓ UInt64) ensures
  (mask = 2 ^ 64 - 1 → result = a) ∧ (mask = 0 → result = b) : Labeled ℓ UInt64 :=
  (a &&& mask) ||| (b &&& ~~~mask)

mp prove ctSelect by
  intro mask a b
  vcgen [ctSelect]
  simp only [ctSelect.Post]
  exact ⟨toNat_select_ones mask a b, toNat_select_zero mask a b⟩

-- All ones when the byte strings `a` and `b` are equal, and zero otherwise. Its time depends on
-- their lengths alone, and strings longer than 4096 bytes are unequal.
public mp def ctEqBytes (a b : &[Labeled ℓ UInt8]) : Labeled ℓ UInt64 := do
  if a.len != b.len || 4096 < a.len then
    return 0
  let mut acc := 0
  for i in 0...<min a.len 4096 do
    acc := acc ||| (a[i] ^^^ b[i]).toUInt64
  ctIsZero acc

/-! ## The words of a ChaCha20 state as numbers -/

open Rfc8439

/-- The numbers of the words of an array, as a contract reads them. -/
@[expose]
public def nats {n : Nat} (v : Vector UInt64 n) : List Nat :=
  v.toList.map UInt64.toNat

/-- Every element of `l` is below `2^32`, a word of ChaCha20. -/
@[expose]
public def Words (l : List Nat) : Prop :=
  ∀ x ∈ l, x < 2 ^ 32

/-- Writing a word into an array writes its number into the numbers. -/
@[simp]
public theorem nats_set {n : Nat} (v : Vector UInt64 n) (i : Nat) (x : UInt64) (h : i < n) :
    nats (v.set i x h) = (nats v).set i x.toNat := by simp [nats, Vector.toList_set, List.map_set]

/-- The number of a word read from an array is the word of the numbers at its index. -/
@[simp]
public theorem toNat_getElem {n : Nat} (v : Vector UInt64 n) (i : Nat) (h : i < n) :
    v[i].toNat = word (nats v) i := by simp [nats, word, List.getD_eq_getElem?_getD, h]

/-- The masked sum of two words is their sum modulo `2^32`. -/
@[simp]
public theorem toNat_add_mask (x y : UInt64) :
    (x + y &&& 4294967295).toNat = add x.toNat y.toNat := by
  rw [UInt64.toNat_and, UInt64.toNat_add, show UInt64.toNat 4294967295 = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, add, Nat.mod_mod_of_dvd _ (by decide)]

/-- A word of a list of words is below `2^32`, and so is the default past its end. -/
public theorem word_lt {l : List Nat} (h : Words l) (i : Nat) : word l i < 2 ^ 32 := by
  simp only [word, List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => simp
  | some x => exact h x (List.mem_of_getElem? hi)

/-- Writing a word into a list of words keeps it one. -/
public theorem Words.set {l : List Nat} (h : Words l) {x : Nat} (hx : x < 2 ^ 32) (i : Nat) :
    Words (l.set i x) := by
  intro y hy
  rcases List.mem_or_eq_of_mem_set hy with hy | rfl
  · exact h y hy
  · exact hx

/-- A sum modulo `2^32` is a word. -/
public theorem add_lt (a b : Nat) : add a b < 2 ^ 32 :=
  Nat.mod_lt _ (by decide)

/-- The exclusive or of two words is a word. -/
public theorem xor_lt {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : a ^^^ b < 2 ^ 32 :=
  Nat.xor_lt_two_pow ha hb

/-- The rotation that `rotl32` computes with shifts is the rotation of the specification, for a
word and a count below 32: the bits shifted out at the top are the quotient by `2^(32-n)`, which
the or adds below the bits that stay, since they do not overlap. -/
public theorem rotl_eq (x n : Nat) (hx : x < 2 ^ 32) (hn : n < 32) :
    (x <<< n % 18446744073709551616 ||| x >>> (32 - n)) &&& 4294967295 = rotl x n := by
  have hpow : 2 ^ 32 = 2 ^ (32 - n) * 2 ^ n := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hA : x * 2 ^ n < 2 ^ 64 :=
    calc
      x * 2 ^ n < 2 ^ 32 * 2 ^ n := Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)
      _ ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 2 ^ 64 := by rw [← Nat.pow_add]
  have hB : x / 2 ^ (32 - n) < 2 ^ n := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hpow]
    exact hx
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by simpa using hA),
    show (4294967295 : Nat) = 2 ^ 32 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.or_mod_two_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hB (Nat.pow_le_pow_right (by decide) (by omega))), rotl,
    hpow, Nat.mul_mod_mul_right, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hB,
    Nat.shiftLeft_eq]

/-! ## The block function -/

set_option mp.autoProve false in
-- The 32-bit word `x` rotated left by `n` bits.
public mp def rotl32 (x : Labeled ℓ UInt64) (n : UInt64) requires n < 32 ensures
  result < 2 ^ 32 ∧ (x < 2 ^ 32 → result = rotl x n) : Labeled ℓ UInt64 :=
  ((x <<< n) ||| (x >>> (32 - n))) &&& 0xffffffff

mp prove rotl32 by
  mp_vcgen
  mp_case post =>
    simp only [rotl32.Pre, rotl32.Post, Scalar.toNat_u64] at *
    have hsub : (32 - n).toNat = 32 - n.toNat :=
      UInt64.toNat_sub_of_le _ _
        (by
          rw [UInt64.le_iff_toNat_le]
          simp
          omega)
    simp only [hsub, UInt64.toNat_and, UInt64.toNat_or, UInt64.toNat_shiftLeft,
      UInt64.toNat_shiftRight, UInt64.reduceToNat, Nat.reducePow,
      Nat.mod_eq_of_lt (show n.toNat < 64 by omega),
      Nat.mod_eq_of_lt (show 32 - n.toNat < 64 by omega)]
    exact ⟨Nat.lt_of_le_of_lt Nat.and_le_right (by decide), fun hx => rotl_eq _ _ hx (by omega)⟩
  all_goals
    simp only [rotl32.Pre, Scalar.toNat_u64] at *
    have hsub : (32 - n).toNat = 32 - n.toNat :=
      UInt64.toNat_sub_of_le _ _
        (by
          rw [UInt64.le_iff_toNat_le]
          simp
          omega)
    simp only [hsub, UInt64.reduceToNat] at *
    exfalso
    omega

/-- Four words of ChaCha20, the result of a quarter round. This is data. -/
public structure Quarter where
  /-- the first word -/
  a : UInt64
  /-- the second word -/
  b : UInt64
  /-- the third word -/
  c : UInt64
  /-- the fourth word -/
  d : UInt64
  deriving Data

/-- The numbers of the four words of a quarter round, as the specification's `Quad`. -/
@[expose]
public def Quarter.quad (q : Quarter) : Quad :=
  ⟨q.a.toNat, q.b.toNat, q.c.toNat, q.d.toNat⟩

/-- The four words of a quarter round are words. -/
@[expose]
public def Quarter.Words (q : Quarter) : Prop :=
  q.a.toNat < 2 ^ 32 ∧ q.b.toNat < 2 ^ 32 ∧ q.c.toNat < 2 ^ 32 ∧ q.d.toNat < 2 ^ 32

/-- A rotation is a word. -/
public theorem rotl_lt {x n : Nat} (hx : x < 2 ^ 32) (hn : n < 32) : rotl x n < 2 ^ 32 := by
  rw [← rotl_eq x n hx hn]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- Two shifts of a word by `n` and `32 - n`, or-ed and masked, are its rotation by `n`. -/
public theorem toNat_rotl {t n m : UInt64} (ht : t.toNat < 2 ^ 32) (hn : n.toNat < 32)
    (hm : m.toNat = 32 - n.toNat) :
    ((t <<< n ||| t >>> m) &&& 4294967295).toNat = rotl t.toNat n.toNat := by
  rw [← rotl_eq _ _ ht hn, UInt64.toNat_and, UInt64.toNat_or, UInt64.toNat_shiftLeft,
    UInt64.toNat_shiftRight, hm, Nat.mod_eq_of_lt (show n.toNat < 64 by omega),
    Nat.mod_eq_of_lt (show 32 - n.toNat < 64 by omega)]
  rfl

set_option mp.autoProve false in
-- The ChaCha20 quarter round on the words `a`, `b`, `c` and `d`. Each rotation is two shifts by
-- constants, and the function is inline, so a caller keeps the four words in registers.
mp def inline quarterRound (a b c d : Secret UInt64) ensures
  a < 2 ^ 32 → b < 2 ^ 32 → c < 2 ^ 32 → d < 2 ^ 32 → result.Words ∧ result.quad = qr a b c d :
  Secret Quarter :=
  let a1 := (a +% b) &&& 0xffffffff
  let t1 := d ^^^ a1
  let d1 := ((t1 <<< 16) ||| (t1 >>> 16)) &&& 0xffffffff
  let c1 := (c +% d1) &&& 0xffffffff
  let t2 := b ^^^ c1
  let b1 := ((t2 <<< 12) ||| (t2 >>> 20)) &&& 0xffffffff
  let a2 := (a1 +% b1) &&& 0xffffffff
  let t3 := d1 ^^^ a2
  let d2 := ((t3 <<< 8) ||| (t3 >>> 24)) &&& 0xffffffff
  let c2 := (c1 +% d2) &&& 0xffffffff
  let t4 := b1 ^^^ c2
  let b2 := ((t4 <<< 7) ||| (t4 >>> 25)) &&& 0xffffffff
  ⟨a2, b2, c2, d2⟩

mp prove quarterRound by
  intro a b c d
  vcgen [quarterRound]
  case vc1 =>
    -- each masked sum is `add` and each rotation `rotl`, whose premise that the word rotated is
    -- below `2^32` simp discharges from the bounds of the sums and of the words xor-ed
    simp only [quarterRound.Post, Quarter.Words, Quarter.quad, qr]
    intro _ hb _ hd
    simp (maxDischargeDepth := 8) only [toNat_add_mask, UInt64.toNat_xor, toNat_rotl, xor_lt,
      add_lt, rotl_lt, hb, hd, UInt64.reduceToNat, Nat.reduceSub, Nat.reduceLT, and_self]
  all_goals
    exfalso
    simp_all [Scalar.toNat]

set_option mp.autoProve false in
-- The ChaCha20 state of RFC 8439 for a key of eight words, a block counter and a nonce of three
-- words.
public mp def chachaState (key : &Arr (Secret UInt64) 8) (counter : UInt64) (nonce : &Arr UInt64 3)
  (s : &mut Arr (Secret UInt64) 16) ensures nats s' = stateOf (nats key) counter (nats nonce) :
  Unit := do
  s[0] := 0x61707865
  s[1] := 0x3320646e
  s[2] := 0x79622d32
  s[3] := 0x6b206574
  s[4] := key[0]
  s[5] := key[1]
  s[6] := key[2]
  s[7] := key[3]
  s[8] := key[4]
  s[9] := key[5]
  s[10] := key[6]
  s[11] := key[7]
  s[12] := counter &&& 0xffffffff
  s[13] := nonce[0]
  s[14] := nonce[1]
  s[15] := nonce[2]

/-- The elements of an array of sixteen. -/
public theorem toList_sixteen {α : Type} (v : Vector α 16) :
    v.toList =
      [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9], v[10], v[11], v[12], v[13],
        v[14], v[15]] := by
  obtain ⟨⟨l⟩, h⟩ := v
  match l, h with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

/-- The elements of an array of three. -/
public theorem toList_three {α : Type} (v : Vector α 3) : v.toList = [v[0], v[1], v[2]] := by
  obtain ⟨⟨l⟩, h⟩ := v
  match l, h with
  | [_, _, _], _ => rfl

mp prove chachaState by
  intro key counter nonce s
  vcgen [chachaState]
  -- every word of the state is written, so it is the list of the sixteen words written
  all_goals
    try
      simp only [chachaState.Post, stateOf, nats, Vector.toList_set, toList_sixteen s,
        Millipede.Lib.toList_eight key, toList_three nonce, List.set_cons_succ, List.set_cons_zero,
        List.map_cons, List.map_nil, List.cons_append, List.nil_append, UInt64.toNat_and,
        UInt64.reduceToNat, Nat.and_two_pow_sub_one_eq_mod (n := 32)]
  all_goals simp_all

/-- One more application of `f` is `f` applied once more. -/
public theorem repeat_succ {α : Type} (f : α → α) (n : Nat) (a : α) :
    Nat.repeat f (n + 1) a = f (Nat.repeat f n a) :=
  rfl

/-- The numbers of an array of sixteen words, one by one. -/
public theorem nats_sixteen (s : Vector UInt64 16) :
    nats s =
      [s[0].toNat, s[1].toNat, s[2].toNat, s[3].toNat, s[4].toNat, s[5].toNat, s[6].toNat,
        s[7].toNat, s[8].toNat, s[9].toNat, s[10].toNat, s[11].toNat, s[12].toNat, s[13].toNat,
        s[14].toNat, s[15].toNat] := by
  rw [nats, toList_sixteen s]
  rfl

/-- The sixteen words of a ChaCha20 state held in fields, so that each is read and written at a
fixed offset. This is data. -/
public structure State where
  /-- word 0 -/
  x0 : UInt64
  /-- word 1 -/
  x1 : UInt64
  /-- word 2 -/
  x2 : UInt64
  /-- word 3 -/
  x3 : UInt64
  /-- word 4 -/
  x4 : UInt64
  /-- word 5 -/
  x5 : UInt64
  /-- word 6 -/
  x6 : UInt64
  /-- word 7 -/
  x7 : UInt64
  /-- word 8 -/
  x8 : UInt64
  /-- word 9 -/
  x9 : UInt64
  /-- word 10 -/
  x10 : UInt64
  /-- word 11 -/
  x11 : UInt64
  /-- word 12 -/
  x12 : UInt64
  /-- word 13 -/
  x13 : UInt64
  /-- word 14 -/
  x14 : UInt64
  /-- word 15 -/
  x15 : UInt64
  deriving Data

/-- The numbers of the words of a state, in order. -/
@[expose]
public def State.words (s : State) : List Nat :=
  [s.x0.toNat, s.x1.toNat, s.x2.toNat, s.x3.toNat, s.x4.toNat, s.x5.toNat, s.x6.toNat, s.x7.toNat,
    s.x8.toNat, s.x9.toNat, s.x10.toNat, s.x11.toNat, s.x12.toNat, s.x13.toNat, s.x14.toNat,
    s.x15.toNat]

set_option mp.autoProve false in
-- A double round of ChaCha20 on the state `s`: four quarter rounds on the columns, then four on
-- the diagonals, each reading the words that the column rounds gave.
public mp def doubleRoundStep (s : &mut Secret State) ensures
  Words s.words → Words s'.words ∧ s'.words = doubleRound s.words : Unit := do
  let c0 := quarterRound s.x0 s.x4 s.x8 s.x12
  let c1 := quarterRound s.x1 s.x5 s.x9 s.x13
  let c2 := quarterRound s.x2 s.x6 s.x10 s.x14
  let c3 := quarterRound s.x3 s.x7 s.x11 s.x15
  let d0 := quarterRound c0.a c1.b c2.c c3.d
  let d1 := quarterRound c1.a c2.b c3.c c0.d
  let d2 := quarterRound c2.a c3.b c0.c c1.d
  let d3 := quarterRound c3.a c0.b c1.c c2.d
  s.x0 := d0.a
  s.x1 := d1.a
  s.x2 := d2.a
  s.x3 := d3.a
  s.x4 := d3.b
  s.x5 := d0.b
  s.x6 := d1.b
  s.x7 := d2.b
  s.x8 := d2.c
  s.x9 := d3.c
  s.x10 := d0.c
  s.x11 := d1.c
  s.x12 := d1.d
  s.x13 := d2.d
  s.x14 := d3.d
  s.x15 := d0.d

/-- Extract word `a`'s 32-bit bound from `Quarter.Words`. -/
public theorem Quarter.Words.a_lt {q : Quarter} (h : q.Words) : q.a.toNat < 2 ^ 32 :=
  h.1

/-- Extract word `b`'s 32-bit bound from `Quarter.Words`. -/
public theorem Quarter.Words.b_lt {q : Quarter} (h : q.Words) : q.b.toNat < 2 ^ 32 :=
  h.2.1

/-- Extract word `c`'s 32-bit bound from `Quarter.Words`. -/
public theorem Quarter.Words.c_lt {q : Quarter} (h : q.Words) : q.c.toNat < 2 ^ 32 := by
  obtain ⟨_, _, hcd⟩ := h
  exact hcd.1

/-- Extract word `d`'s 32-bit bound from `Quarter.Words`. -/
public theorem Quarter.Words.d_lt {q : Quarter} (h : q.Words) : q.d.toNat < 2 ^ 32 := by
  obtain ⟨_, _, hcd⟩ := h
  exact hcd.2

mp prove doubleRoundStep by
  mp_vcgen
  mp_case post =>
    simp only [doubleRoundStep.Post, State.words]
    intro hW
    simp only [quarterRound.Post] at *
    have hlt : ∀ i, word s.words i < 2 ^ 32 := word_lt hW
    obtain ⟨w0, e0⟩ := h_quarterRound (hlt 0) (hlt 4) (hlt 8) (hlt 12)
    obtain ⟨w1, e1⟩ := h_quarterRound_2 (hlt 1) (hlt 5) (hlt 9) (hlt 13)
    obtain ⟨w2, e2⟩ := h_quarterRound_3 (hlt 2) (hlt 6) (hlt 10) (hlt 14)
    obtain ⟨w3, e3⟩ := h_quarterRound_4 (hlt 3) (hlt 7) (hlt 11) (hlt 15)
    obtain ⟨w4, e4⟩ := h_quarterRound_5 w0.a_lt w1.b_lt w2.c_lt w3.d_lt
    obtain ⟨w5, e5⟩ := h_quarterRound_6 w1.a_lt w2.b_lt w3.c_lt w0.d_lt
    obtain ⟨w6, e6⟩ := h_quarterRound_7 w2.a_lt w3.b_lt w0.c_lt w1.d_lt
    obtain ⟨w7, e7⟩ := h_quarterRound_8 w3.a_lt w0.b_lt w1.c_lt w2.d_lt
    refine ⟨?_, ?_⟩
    · simp only [Words, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact
        ⟨w4.a_lt, w5.a_lt, w6.a_lt, w7.a_lt, w7.b_lt, w4.b_lt, w5.b_lt, w6.b_lt, w6.c_lt, w7.c_lt,
          w4.c_lt, w5.c_lt, w5.d_lt, w6.d_lt, w7.d_lt, w4.d_lt⟩
    · simp only [doubleRound, quarter, word, List.getD_cons_succ, List.getD_cons_zero,
        List.set_cons_succ, List.set_cons_zero, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7,
        Quarter.quad]
  all_goals simp_all [quarterRound.Pre]

set_option mp.autoProve false in
-- Ten double rounds of ChaCha20 on `s`, held in a `State` meanwhile.
public mp def doubleRounds (s : &mut Arr (Secret UInt64) 16) ensures
  Words (nats s) → Words (nats s') ∧ nats s' = Nat.repeat doubleRound 10 (nats s) : Unit := do
  let mut st : State :=
    ⟨s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7], s[8], s[9], s[10], s[11], s[12], s[13], s[14],
      s[15]⟩
  for _ in 0...<10
      invariant pref _ =>
      Words (nats s) → Words st'.words ∧ st'.words = Nat.repeat doubleRound pref.length (nats s) do
    doubleRoundStep (&mut st)
  s[0] := st.x0
  s[1] := st.x1
  s[2] := st.x2
  s[3] := st.x3
  s[4] := st.x4
  s[5] := st.x5
  s[6] := st.x6
  s[7] := st.x7
  s[8] := st.x8
  s[9] := st.x9
  s[10] := st.x10
  s[11] := st.x11
  s[12] := st.x12
  s[13] := st.x13
  s[14] := st.x14
  s[15] := st.x15

mp prove doubleRounds by
  mp_vcgen
  -- the state starts as the words of `s`, each pass is a double round, and every word is written
  -- back
  mp_case loop_entry =>
    simp only [State.words, ← nats_sixteen]
    exact ⟨‹_›, rfl⟩
  mp_case loop_step =>
    intro hw
    obtain ⟨hW, hR⟩ := hinv hw
    obtain ⟨hW', hR'⟩ := h_doubleRoundStep hW
    rw [List.length_append, List.length_singleton, repeat_succ, ← hR]
    exact ⟨hW', hR'⟩
  mp_case
    loop_exit =>
    simp only [doubleRounds.Post, nats_set, length_range_usize, State.words] at *
    rw [nats_sixteen s] at *
    simp only [List.set_cons_succ, List.set_cons_zero]
    exact hinv
  all_goals simp_all [doubleRoundStep.Pre]

/-- An array whose every word is the masked sum of the words of `s` and `t` at its index holds the
sums modulo `2^32` of their numbers. -/
public theorem nats_eq_zipWith {n : Nat} {b s t : Vector UInt64 n}
    (h : ∀ j (hj : j < n), b[j] = s[j] + t[j] &&& 4294967295) :
    nats b = List.zipWith add (nats s) (nats t) := by
  apply List.ext_getElem (by simp [nats])
  intro j h1 h2
  simp only [nats, List.length_map, Vector.length_toList] at h1
  simp only [nats, List.getElem_map, List.getElem_zipWith, Vector.getElem_toList, h j h1,
    toNat_add_mask]

set_option mp.autoProve false in
-- Each word of `s` plus the word of `t` at its index, as a 32-bit word.
mp def addWords (t : &Arr (Secret UInt64) 16) (s : &mut Arr (Secret UInt64) 16) ensures
  nats s' = List.zipWith add (nats s) (nats t) : Unit := do
  for i in 0...<16
      invariant pref _ =>
      ∀ j (h : j < 16), s'[j] = if j < pref.length then (s[j] + t[j]) &&& 4294967295 else s[j] do
    s[i] := (s[i] +% t[i]) &&& 0xffffffff

mp prove addWords by
  mp_vcgen
  mp_case loop_entry => simp
  mp_case loop_step =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    intro j hj
    rw [Vector.getElem_set]
    simp only [List.length_append, List.length_singleton]
    have hprev := hinv j hj
    have hcur := hinv pref.length (by omega)
    grind
  mp_case loop_exit =>
    simp only [addWords.Post, length_range_usize] at *
    exact nats_eq_zipWith fun j hj => by simpa [hj] using hinv j hj
  all_goals
    try have := Range.split_usize ‹_ = pref ++ _ :: suff›
    omega

set_option mp.autoProve false in
-- The ChaCha20 block function: twenty rounds of `input` into `out`, added to `input`.
public mp def chachaBlock (input : &Arr (Secret UInt64) 16)
  (out : &mut Arr (Secret UInt64) 16) ensures
  Words (nats input) → nats out' = blockOf (nats input) : Unit := do
  out := input
  doubleRounds (&mut out)
  addWords (&input) (&mut out)

mp prove chachaBlock by
  intro input out
  vcgen [chachaBlock]
  -- the rounds and the sums, each read by its contract, are the two halves of `blockOf`
  all_goals
    simp_all [chachaBlock.Post, doubleRounds.Pre, doubleRounds.Post, addWords.Pre, addWords.Post,
      blockOf]

end Millipede.Lib.Crypto.Ct

mp unit
