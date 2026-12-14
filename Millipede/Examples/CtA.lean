module

public import Millipede.Meta
public import Millipede.Examples.Rfc8439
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

The contract of `chachaBlock` states that it computes `blockOf` of `Examples/Rfc8439.lean`, the
block function of the RFC over lists of numbers, for an input whose words are below `2^32`.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Ct

open Millipede

variable {ℓ : Secrecy}

/-- The word of `ctIsZero`: `x ||| (0 - x)` is at least `2^63` when `x` is not zero, since one
of `x` and `0 - x` is. -/
public theorem toNat_isZero (x : UInt64) :
    (((x ||| (0 - x)) >>> 63) - 1).toNat = if x.toNat = 0 then 2 ^ 64 - 1 else 0 := by
  by_cases hx : x.toNat = 0
  · have : x = 0 := UInt64.toNat_inj.mp hx
    subst this; decide
  · simp only [hx, ↓reduceIte]
    have hlt := x.toNat_lt
    have hneg : (0 - x).toNat = 2 ^ 64 - x.toNat := by
      rw [UInt64.toNat_sub]; simp; omega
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
    rw [this]; decide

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
mp def ctIsZero (x : Labeled ℓ UInt64) ensures result = if x = 0 then 2 ^ 64 - 1 else 0 :
    Labeled ℓ UInt64 := ((x ||| (0 -% x)) >>> 63) -% 1

mp prove ctIsZero by
  intro x
  vcgen [ctIsZero]
  case vc1 => simp only [ctIsZero.Post]; exact toNat_isZero x
  all_goals exfalso; simp_all

-- `a` where `mask` is all ones, and `b` where it is zero.
set_option mp.autoProve false in
mp def ctSelect (mask a b : Labeled ℓ UInt64)
    ensures (mask = 2 ^ 64 - 1 → result = a) ∧ (mask = 0 → result = b) : Labeled ℓ UInt64 :=
  (a &&& mask) ||| (b &&& ~~~mask)

mp prove ctSelect by
  intro mask a b
  vcgen [ctSelect]
  simp only [ctSelect.Post]
  exact ⟨toNat_select_ones mask a b, toNat_select_zero mask a b⟩

-- All ones when the byte strings `a` and `b` are equal, and zero otherwise. Its time depends on
-- their lengths alone, and strings longer than 4096 bytes are unequal.
mp def ctEqBytes (a b : &[Labeled ℓ UInt8]) : Labeled ℓ UInt64 := do
  if a.len != b.len || 4096 < a.len then
    return 0
  let mut acc := 0
  for i in 0...<min a.len 4096 do
    acc := acc ||| (a[i] ^^^ b[i]).toUInt64
  ctIsZero acc

/-! ## The words of a ChaCha20 state as numbers -/

open Rfc8439

/-- The numbers of the words of an array, as a contract reads them. -/
@[expose] public def nats {n : Nat} (v : Vector UInt64 n) : List Nat := v.toList.map UInt64.toNat

/-- Every element of `l` is below `2^32`, a word of ChaCha20. -/
@[expose] public def Words (l : List Nat) : Prop := ∀ x ∈ l, x < 2 ^ 32

/-- Writing a word into an array writes its number into the numbers. -/
@[simp] public theorem nats_set {n : Nat} (v : Vector UInt64 n) (i : Nat) (x : UInt64)
    (h : i < n) : nats (v.set i x h) = (nats v).set i x.toNat := by
  simp [nats, Vector.toList_set, List.map_set]

/-- The number of a word read from an array is the word of the numbers at its index. -/
@[simp] public theorem toNat_getElem {n : Nat} (v : Vector UInt64 n) (i : Nat) (h : i < n) :
    v[i].toNat = word (nats v) i := by
  simp [nats, word, List.getD_eq_getElem?_getD, h]

/-- The masked sum of two words is their sum modulo `2^32`. -/
@[simp] public theorem toNat_add_mask (x y : UInt64) :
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
public theorem add_lt (a b : Nat) : add a b < 2 ^ 32 := Nat.mod_lt _ (by decide)

/-- The exclusive or of two words is a word. -/
public theorem xor_lt {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : a ^^^ b < 2 ^ 32 :=
  Nat.xor_lt_two_pow ha hb

/-- The rotation that `rotl32` computes with shifts is the rotation of the specification, for a
word and a count below 32: the bits shifted out at the top are the quotient by `2^(32-n)`, which
the or adds below the bits that stay, since they do not overlap. -/
public theorem rotl_eq (x n : Nat) (hx : x < 2 ^ 32) (hn : n < 32) :
    (x <<< n % 18446744073709551616 ||| x >>> (32 - n)) &&& 4294967295 = rotl x n := by
  have hpow : 2 ^ 32 = 2 ^ (32 - n) * 2 ^ n := by rw [← Nat.pow_add]; congr 1; omega
  have hA : x * 2 ^ n < 2 ^ 64 :=
    calc x * 2 ^ n < 2 ^ 32 * 2 ^ n := Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)
      _ ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 2 ^ 64 := by rw [← Nat.pow_add]
  have hB : x / 2 ^ (32 - n) < 2 ^ n := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hpow]; exact hx
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by simpa using hA),
    show (4294967295 : Nat) = 2 ^ 32 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.or_mod_two_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hB (Nat.pow_le_pow_right (by decide) (by omega))), rotl,
    hpow, Nat.mul_mod_mul_right, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hB,
    Nat.shiftLeft_eq]

/-! ## The block function -/

set_option mp.autoProve false in
-- The 32-bit word `x` rotated left by `n` bits.
mp def rotl32 (x : Labeled ℓ UInt64) (n : UInt64) requires n < 32
    ensures result < 2 ^ 32 ∧ (x < 2 ^ 32 → result = rotl x n) : Labeled ℓ UInt64 :=
  ((x <<< n) ||| (x >>> (32 - n))) &&& 0xffffffff

mp prove rotl32 by
  intro x n
  vcgen [rotl32]
  -- the shift counts are `n` and `32 - n`, and the masked or is the rotation by `rotl_eq`
  all_goals simp only [rotl32.Pre, rotl32.Post, Scalar.toNat] at *
  all_goals have hsub : (32 - n).toNat = 32 - n.toNat :=
    UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)
  all_goals simp only [hsub, UInt64.toNat_and, UInt64.toNat_or, UInt64.toNat_shiftLeft,
    UInt64.toNat_shiftRight, UInt64.reduceToNat, Nat.reducePow,
    Nat.mod_eq_of_lt (show n.toNat < 64 by omega),
    Nat.mod_eq_of_lt (show 32 - n.toNat < 64 by omega)] at *
  all_goals first
    | (exfalso; omega)
    | exact ⟨Nat.lt_of_le_of_lt Nat.and_le_right (by decide), fun hx => rotl_eq _ _ hx (by omega)⟩

set_option mp.autoProve false in
-- The ChaCha20 quarter round on the words `a`, `b`, `c` and `d` of the state `s`, which reads the
-- four words, computes, and writes them back in that order.
mp def quarterRound (s : &mut Arr (Secret UInt64) 16) (a b c d : usize)
    requires a < 16 ∧ b < 16 ∧ c < 16 ∧ d < 16
    ensures Words (nats s) → Words (nats s') ∧ nats s' = quarter (nats s) a b c d : Unit := do
  let mut va := s[a]
  let mut vb := s[b]
  let mut vc := s[c]
  let mut vd := s[d]
  va := (va +% vb) &&& 0xffffffff
  vd := rotl32 (vd ^^^ va) 16
  vc := (vc +% vd) &&& 0xffffffff
  vb := rotl32 (vb ^^^ vc) 12
  va := (va +% vb) &&& 0xffffffff
  vd := rotl32 (vd ^^^ va) 8
  vc := (vc +% vd) &&& 0xffffffff
  vb := rotl32 (vb ^^^ vc) 7
  s[a] := va
  s[b] := vb
  s[c] := vc
  s[d] := vd

mp prove quarterRound by
  intro s a b c d
  vcgen [quarterRound]
  -- each word read as a number of the list, each masked sum as `add`, and each rotation through
  -- the contract of `rotl32`, whose premise holds because every word stays below `2^32`
  all_goals try simp only [quarterRound.Pre, quarterRound.Post, rotl32.Pre, rotl32.Post,
    toNat_add_mask, UInt64.toNat_xor, toNat_getElem, nats_set] at *
  all_goals try decide
  all_goals first
    | (simp_all; done)
    | (intro hw; have := word_lt hw; grind [quarter, qr, add_lt, xor_lt, Words.set])

set_option mp.autoProve false in
-- The ChaCha20 state of RFC 8439 for a key of eight words, a block counter and a nonce of three
-- words.
mp def chachaState (key : &Arr (Secret UInt64) 8) (counter : UInt64) (nonce : &Arr UInt64 3)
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
    v.toList = [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9], v[10], v[11], v[12],
      v[13], v[14], v[15]] := by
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
  all_goals try simp only [chachaState.Post, stateOf, nats, Vector.toList_set, toList_sixteen s,
    Millipede.Lib.toList_eight key, toList_three nonce, List.set_cons_succ, List.set_cons_zero,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, UInt64.toNat_and,
    UInt64.reduceToNat, Nat.and_two_pow_sub_one_eq_mod (n := 32)]
  all_goals simp_all

/-- One more application of `f` is `f` applied once more. -/
public theorem repeat_succ {α : Type} (f : α → α) (n : Nat) (a : α) :
    Nat.repeat f (n + 1) a = f (Nat.repeat f n a) := rfl

set_option mp.autoProve false in
-- Ten double rounds of ChaCha20 on `s`, each four quarter rounds on the columns and four on the
-- diagonals.
mp def doubleRounds (s : &mut Arr (Secret UInt64) 16)
    ensures Words (nats s) → Words (nats s') ∧ nats s' = Nat.repeat doubleRound 10 (nats s) :
    Unit := do
  for _ in 0...<10 do
    quarterRound (&mut s) 0 4 8 12
    quarterRound (&mut s) 1 5 9 13
    quarterRound (&mut s) 2 6 10 14
    quarterRound (&mut s) 3 7 11 15
    quarterRound (&mut s) 0 5 10 15
    quarterRound (&mut s) 1 6 11 12
    quarterRound (&mut s) 2 7 8 13
    quarterRound (&mut s) 3 4 9 14

mp prove doubleRounds by
  intro s
  vcgen [doubleRounds] invariants
    · fun pref _ (st : Option Empty × Arr UInt64 16) =>
        Words (nats s) → Words (nats st.2) ∧ nats st.2 = Nat.repeat doubleRound pref.length (nats s)
  -- each pass of the loop is one double round, the eight quarter rounds read by their contracts
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals simp_all [doubleRounds.Post, quarterRound.Pre, quarterRound.Post, Range.toList]
  all_goals first
    | rfl
    | (intro hw; grind [repeat_succ, doubleRound])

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
mp def addWords (t : &Arr (Secret UInt64) 16) (s : &mut Arr (Secret UInt64) 16)
    ensures nats s' = List.zipWith add (nats s) (nats t) : Unit := do
  for i in 0...<16 do
    s[i] := (s[i] +% t[i]) &&& 0xffffffff

mp prove addWords by
  intro t s
  vcgen [addWords] invariants
    · fun pref _ (st : Option Empty × Arr UInt64 16) => ∀ j (h : j < 16),
        st.2[j] = if j < pref.length then (s[j] + t[j]) &&& 4294967295 else s[j]
  -- the words before the counter are summed and the others are as they were
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals simp_all [addWords.Post, Range.toList]
  all_goals first
    | omega
    | (intro j hj; rw [Vector.getElem_set]; grind)
    | exact nats_eq_zipWith (by assumption)

set_option mp.autoProve false in
-- The ChaCha20 block function: twenty rounds of `input` into `out`, added to `input`.
mp def chachaBlock (input : &Arr (Secret UInt64) 16) (out : &mut Arr (Secret UInt64) 16)
    ensures Words (nats input) → nats out' = blockOf (nats input) : Unit := do
  out := input
  doubleRounds (&mut out)
  addWords (&input) (&mut out)

mp prove chachaBlock by
  intro input out
  vcgen [chachaBlock]
  -- the rounds and the sums, each read by its contract, are the two halves of `blockOf`
  all_goals simp_all [chachaBlock.Post, doubleRounds.Pre, doubleRounds.Post, addWords.Pre,
    addWords.Post, blockOf]

end Millipede.Examples.Ct

mp unit
