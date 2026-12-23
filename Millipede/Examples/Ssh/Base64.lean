module

public import Millipede.Lib.Parser
public import Millipede.Lib.Codec

/-!
# RFC 4648 Base64 specification and executable codec

Defines pure RFC 4648 standard Base64 encoding and strict decoding over byte lists (`encode`,
`decode`, `decodeP`), proves the round-trip theorem `decode_encode`, length and alphabet safety
theorems, and implements verified `Reader`/`Writer` codecs (`encodeBase64`, `decodeBase64`) whose
contracts reference the pure specification directly over `r.bytes` and `w.bytes`.

The decoder rejects lengths not divisible by 4, bytes outside the standard Base64 alphabet, padding
before the final 4-byte quantum, and non-zero unused pad bits.
-/

set_option experimental.vcgen true
set_option mp.autoProve false

namespace Millipede.Examples.Ssh.Base64

open Millipede Millipede.Lib Millipede.Lib.Parser Millipede.Lib.Codec

/-! ## Pure RFC 4648 Base64 specification -/

/-- RFC 4648 padding character `'='`. -/
public abbrev padByte : UInt8 :=
  '='

/-- Map a 6-bit value `v` to its RFC 4648 Base64 ASCII character, returning `'='` outside `0..63`.
-/
@[expose]
public def b64Char (v : Nat) : UInt8 :=
  if v < 26 then UInt8.ofNat (65 + v)
  else
    if v < 52 then UInt8.ofNat (97 + (v - 26))
    else
      if v < 62 then UInt8.ofNat (48 + (v - 52))
      else if v = 62 then '+' else if v = 63 then '/' else padByte

/-- Map an RFC 4648 Base64 alphabet byte to its 6-bit value in `0..63`, rejecting `'='` and all
other bytes. -/
@[expose]
public def b64Val (c : UInt8) : Option Nat :=
  if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then some (c.toNat - 65)
  else
    if 97 ≤ c.toNat ∧ c.toNat ≤ 122 then some (c.toNat - 97 + 26)
    else
      if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48 + 52)
      else if c = '+' then some 62 else if c = '/' then some 63 else none

/-- Predicate recognizing RFC 4648 Base64 alphabet bytes and `'='`. -/
@[expose]
public def isB64Char (c : UInt8) : Bool :=
  (b64Val c).isSome || c == padByte

/-- Decode a single Base64 byte with `b64Val`, confirming `b64Val (b64Char v) = some v` for
`v < 64`. -/
public theorem b64Val_b64Char (v : Nat) (hv : v < 64) : b64Val (b64Char v) = some v := by
  have : ∀ n : Fin 64, b64Val (b64Char n.val) = some n.val := by decide
  exact this ⟨v, hv⟩

/-- Any value returned by `b64Val` is strictly below `64`. -/
public theorem b64Val_lt {c : UInt8} {v : Nat} (h : b64Val c = some v) : v < 64 := by
  unfold b64Val at h
  split at h
  · cases h
    omega
  split at h
  · cases h
    omega
  split at h
  · cases h
    omega
  split at h
  · cases h
    decide
  split at h
  · cases h
    decide
  cases h

/-- Every byte produced by `b64Char` on `0..63` differs from `'='`. -/
public theorem b64Char_ne_pad (v : Nat) (hv : v < 64) : b64Char v ≠ padByte := by
  have : ∀ n : Fin 64, b64Char n.val ≠ padByte := by decide
  exact this ⟨v, hv⟩

/-- Every byte produced by `b64Char` on `0..63` is neither whitespace, CR/LF, nor `'"'`. -/
public theorem b64Char_safe (v : Nat) (hv : v < 64) :
    let c := b64Char v
    c ≠ ' ' ∧ c ≠ '\t' ∧ c ≠ '\r' ∧ c ≠ '\n' ∧ c ≠ '"' := by
  have :
    ∀ n : Fin 64,
      let c := b64Char n.val
      c ≠ ' ' ∧ c ≠ '\t' ∧ c ≠ '\r' ∧ c ≠ '\n' ∧ c ≠ '"' := by
    decide
  exact this ⟨v, hv⟩

/-- Encode a 3-byte triple as 4 Base64 ASCII bytes. -/
@[expose]
public def encodeTriple (a b c : UInt8) : List UInt8 :=
  [b64Char (a.toNat / 4), b64Char ((a.toNat % 4) * 16 + b.toNat / 16),
    b64Char ((b.toNat % 16) * 4 + c.toNat / 64), b64Char (c.toNat % 64)]

/-- Decode a 4-byte non-padded Base64 quantum into 3 raw bytes. -/
@[expose]
public def decodeQuad (c0 c1 c2 c3 : UInt8) : Option (List UInt8) := do
  let v0 ← b64Val c0
  let v1 ← b64Val c1
  let v2 ← b64Val c2
  let v3 ← b64Val c3
  some
      [UInt8.ofNat (v0 * 4 + v1 / 16), UInt8.ofNat ((v1 % 16) * 16 + v2 / 4),
        UInt8.ofNat ((v2 % 4) * 64 + v3)]

/-- Decode the final 4-byte Base64 quantum, accepting `==`, `=`, or no padding with zero unused
pad bits. -/
@[expose]
public def decodeFinalQuad (c0 c1 c2 c3 : UInt8) : Option (List UInt8) :=
  if c2 = padByte ∧ c3 = padByte then do
    let v0 ← b64Val c0
    let v1 ← b64Val c1
    if v1 % 16 = 0 then
      some [UInt8.ofNat (v0 * 4 + v1 / 16)]
    else
      none
  else
    if c3 = padByte then do
      let v0 ← b64Val c0
      let v1 ← b64Val c1
      let v2 ← b64Val c2
      if v2 % 4 = 0 then
        some [UInt8.ofNat (v0 * 4 + v1 / 16), UInt8.ofNat ((v1 % 16) * 16 + v2 / 4)]
      else
        none
    else decodeQuad c0 c1 c2 c3

/-- RFC 4648 standard Base64 format with `'='` padding. -/
@[expose]
public def encode : Format (List UInt8)
  | [] => []
  | [a] => [b64Char (a.toNat / 4), b64Char ((a.toNat % 4) * 16), padByte, padByte]
  | [a, b] =>
    [b64Char (a.toNat / 4), b64Char ((a.toNat % 4) * 16 + b.toNat / 16),
      b64Char ((b.toNat % 16) * 4), padByte]
  | a :: b :: c :: rest => encodeTriple a b c ++ encode rest

/-- Strict RFC 4648 standard Base64 decoder requiring multiple-of-4 length, valid alphabet bytes,
padding only in the final quantum, and zero unused pad bits. -/
@[expose]
public def decode : List UInt8 → Option (List UInt8)
  | [] => some []
  | [c0, c1, c2, c3] => decodeFinalQuad c0 c1 c2 c3
  | c0 :: c1 :: c2 :: c3 :: rest => do
    let head ← decodeQuad c0 c1 c2 c3
    let tail ← decode rest
    some (head ++ tail)
  | _ => none

/-- `Parser` wrapper around `decode` that consumes the entire input slice. -/
@[expose]
public def decodeP : Parser (List UInt8) := fun bs =>
  match decode bs with
  | some out => some (out, [])
  | none => none

/-! ## Pure specification theorems -/

/-- `decodeQuad` inverts `encodeTriple` on every byte triple. -/
public theorem decodeQuad_encodeTriple (a b c : UInt8) :
    decodeQuad (b64Char (a.toNat / 4)) (b64Char ((a.toNat % 4) * 16 + b.toNat / 16))
        (b64Char ((b.toNat % 16) * 4 + c.toNat / 64)) (b64Char (c.toNat % 64)) =
      some [a, b, c] := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hv0 := b64Val_b64Char (a.toNat / 4) (by omega)
  have hv1 := b64Val_b64Char ((a.toNat % 4) * 16 + b.toNat / 16) (by omega)
  have hv2 := b64Val_b64Char ((b.toNat % 16) * 4 + c.toNat / 64) (by omega)
  have hv3 := b64Val_b64Char (c.toNat % 64) (by omega)
  have hba : UInt8.ofNat (a.toNat / 4 * 4 + ((a.toNat % 4) * 16 + b.toNat / 16) / 16) = a := by
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat']
    omega
  have hbb :
    UInt8.ofNat
        (((a.toNat % 4) * 16 + b.toNat / 16) % 16 * 16 + ((b.toNat % 16) * 4 + c.toNat / 64) / 4) =
      b := by
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat']
    omega
  have hbc : UInt8.ofNat (((b.toNat % 16) * 4 + c.toNat / 64) % 4 * 64 + c.toNat % 64) = c := by
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat']
    omega
  simp only [decodeQuad, hv0, hv1, hv2, hv3, Option.bind_eq_bind, Option.bind_some, hba, hbb, hbc]

/-- Decoding a non-empty stream whose first quantum has no padding prepends `decodeQuad`. -/
theorem decode_cons4_unpadded (c0 c1 c2 c3 : UInt8) (rest : List UInt8) (hc2 : c2 ≠ padByte)
    (hc3 : c3 ≠ padByte) :
    decode (c0 :: c1 :: c2 :: c3 :: rest) =
      (do
        let head ← decodeQuad c0 c1 c2 c3
        let tail ← decode rest
        some (head ++ tail)) := by
  cases rest with
  | nil =>
    simp only [decode, decodeFinalQuad, hc2, hc3, and_self, ↓reduceIte, Option.bind_eq_bind,
      Option.bind_some, List.append_nil]
    cases decodeQuad c0 c1 c2 c3 <;> simp
  | cons _ _ => rfl

/-- `decode` inverts `encode` on every byte list.
Proceeds by structural induction matching the 0, 1, 2, and 3+ byte cases of `encode`. -/
public theorem decode_encode (bs : List UInt8) : decode (encode bs) = some bs := by
  match bs with
  | [] => rfl
  | [a] =>
    have ha := a.toNat_lt
    have hv0 := b64Val_b64Char (a.toNat / 4) (by omega)
    have hv1 := b64Val_b64Char ((a.toNat % 4) * 16) (by omega)
    have hba : UInt8.ofNat (a.toNat / 4 * 4 + (a.toNat % 4) * 16 / 16) = a := by
      apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_ofNat']
      omega
    simp only [encode, decode, decodeFinalQuad, ↓reduceIte, and_self, hv0, hv1,
      Option.bind_eq_bind, Option.bind_some, Nat.mul_mod_left, hba]
  | [a, b] =>
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    have hv0 := b64Val_b64Char (a.toNat / 4) (by omega)
    have hv1 := b64Val_b64Char ((a.toNat % 4) * 16 + b.toNat / 16) (by omega)
    have hv2 := b64Val_b64Char ((b.toNat % 16) * 4) (by omega)
    have hne : b64Char ((b.toNat % 16) * 4) ≠ padByte := b64Char_ne_pad _ (by omega)
    have hba : UInt8.ofNat (a.toNat / 4 * 4 + ((a.toNat % 4) * 16 + b.toNat / 16) / 16) = a := by
      apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_ofNat']
      omega
    have hbb :
      UInt8.ofNat (((a.toNat % 4) * 16 + b.toNat / 16) % 16 * 16 + (b.toNat % 16) * 4 / 4) = b := by
      apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_ofNat']
      omega
    simp only [encode, decode, decodeFinalQuad, hne, false_and, ↓reduceIte, hv0, hv1, hv2,
      Option.bind_eq_bind, Option.bind_some, Nat.mul_mod_left, hba, hbb]
  | a :: b :: c :: rest =>
    have hb := b.toNat_lt
    have hc := c.toNat_lt
    simp only [encode, encodeTriple, List.cons_append, List.nil_append]
    rw [decode_cons4_unpadded _ _ _ _ _ (b64Char_ne_pad _ (by omega)) (b64Char_ne_pad _ (by omega))]
    rw [decodeQuad_encodeTriple, decode_encode rest]
    rfl

/-- `decodeP` inverts `encode` on every byte list, leaving no trailing bytes. -/
public theorem decodeP_encode (bs : List UInt8) : decodeP (encode bs) = some (bs, []) := by
  simp [decodeP, decode_encode]

/-- Encoded Base64 output length for `bs`. -/
public theorem length_encode (bs : List UInt8) :
    (encode bs).length = ((bs.length + 2) / 3) * 4 := by
  match bs with
  | [] => rfl
  | [_] => simp [encode]
  | [_, _] => simp [encode]
  |
  _ ::
      _ ::
      _ ::
      rest =>
    simp only [encode, encodeTriple, List.length_append, List.length_cons, List.length_nil,
      length_encode rest]
    omega

private theorem padByte_safe :
    padByte ≠ ' ' ∧ padByte ≠ '\t' ∧ padByte ≠ '\r' ∧
      padByte ≠ '\n' ∧ padByte ≠ '"' := by decide

/-- Every byte produced by `encode` is non-whitespace, non-CR/LF, and not `'"'`. -/
public theorem encode_safe (bs : List UInt8) :
    ∀ c ∈ encode bs, c ≠ ' ' ∧ c ≠ '\t' ∧ c ≠ '\r' ∧ c ≠ '\n' ∧ c ≠ '"' := by
  match bs with
  | [] => simp [encode]
  | [a] =>
    have ha := a.toNat_lt
    intro c hc
    simp only [encode, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact b64Char_safe (a.toNat / 4) (by omega)
    · exact b64Char_safe ((a.toNat % 4) * 16) (by omega)
    · exact padByte_safe
    · exact padByte_safe
  | [a, b] =>
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    intro c hc
    simp only [encode, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact b64Char_safe (a.toNat / 4) (by omega)
    · exact b64Char_safe ((a.toNat % 4) * 16 + b.toNat / 16) (by omega)
    · exact b64Char_safe ((b.toNat % 16) * 4) (by omega)
    · exact padByte_safe
  | a :: b :: c :: rest =>
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    have hc := c.toNat_lt
    intro x hx
    simp only [encode, encodeTriple, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with (rfl | rfl | rfl | rfl) | hmem
    · exact b64Char_safe (a.toNat / 4) (by omega)
    · exact b64Char_safe ((a.toNat % 4) * 16 + b.toNat / 16) (by omega)
    · exact b64Char_safe ((b.toNat % 16) * 4 + c.toNat / 64) (by omega)
    · exact b64Char_safe (c.toNat % 64) (by omega)
    · exact encode_safe rest x hmem

/-- `decodeQuad` succeeds only with a 3-byte output. -/
public theorem length_decodeQuad {c0 c1 c2 c3 : UInt8} {out : List UInt8}
    (h : decodeQuad c0 c1 c2 c3 = some out) : out.length = 3 := by
  simp only [decodeQuad, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h
  cases h
  rfl

/-- `decodeFinalQuad` outputs between 1 and 3 bytes. -/
public theorem length_decodeFinalQuad {c0 c1 c2 c3 : UInt8} {out : List UInt8}
    (h : decodeFinalQuad c0 c1 c2 c3 = some out) : 1 ≤ out.length ∧ out.length ≤ 3 := by
  unfold decodeFinalQuad at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    split at h <;> cases h
    simp
  · split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, _, _, h⟩ := h
      split at h <;> cases h
      simp
    · have hl := length_decodeQuad h
      omega

/-- Successful `decode` requires input length divisible by 4 and output at most `(len / 4) * 3`. -/
public theorem decode_bounds {cs bs : List UInt8} (h : decode cs = some bs) :
    cs.length % 4 = 0 ∧ bs.length ≤ (cs.length / 4) * 3 := by
  match cs with
  | [] =>
    cases h
    simp
  | [c0, c1, c2, c3] =>
    have hl := length_decodeFinalQuad h
    exact
      ⟨by simp, by
        simp; omega⟩
  |
  c0 ::
      c1 ::
      c2 ::
      c3 :: d ::
      rest =>
    simp only [decode, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨hd, hhd, tl, htl, hbs⟩ := h
    cases hbs
    have h1 := length_decodeQuad hhd
    have h2 := decode_bounds htl
    simp only [List.length_cons, List.length_append] at h2 ⊢
    omega
  | [_] | [_, _] | [_, _, _] => simp [decode] at h

/-- `encode` distributes over `++` when the prefix length is a multiple of 3. -/
public theorem encode_append_of_mod3 (xs ys : List UInt8) (h : xs.length % 3 = 0) :
    encode (xs ++ ys) = encode xs ++ encode ys := by
  match xs with
  | [] => simp [encode]
  | [_] => simp at h
  | [_, _] => simp at h
  |
  a :: b :: c :: rest =>
    have h' : rest.length % 3 = 0 := by
      simp at h
      omega
    simp only [List.cons_append, encode, List.append_assoc, encode_append_of_mod3 rest ys h']

theorem encode_triple_eq (a b c : UInt8) : encode [a, b, c] = encodeTriple a b c := by simp [encode]

private theorem decode_drop_4k_none (k : Nat) (xs out : List UInt8)
    (hnone : decode (xs.drop (4 * k)) = none) (hsome : decode xs = some out) : False := by
  induction k generalizing xs out with
  | zero =>
    simp at hnone
    rw [hnone] at hsome
    cases hsome
  | succ k ih =>
    match xs with
    | [] =>
      simp at hnone
      cases hnone
    | [_] | [_, _] | [_, _, _] => simp [decode] at hsome
    |
    [_, _, _,
        _] =>
      rw [show 4 * (k + 1) = 4 + 4 * k by omega, List.drop_eq_nil_of_le (by simp)] at hnone
      simp [decode] at hnone
    |
    c0 ::
        c1 ::
        c2 ::
        c3 ::
        d :: tl =>
      simp only [decode, Option.bind_eq_bind, Option.bind_eq_some_iff] at hsome
      obtain ⟨_, _, o', ho', _⟩ := hsome
      rw [show 4 * (k + 1) = 4 + 4 * k by omega,
        show (c0 :: c1 :: c2 :: c3 :: d :: tl).drop (4 + 4 * k) = (d :: tl).drop (4 * k) by
          simp [show 4 + 4 * k = 4 * k + 4 by omega, List.drop_succ_cons]] at hnone
      exact ih (d :: tl) o' hnone ho'

/-! ## Private proof helpers for executable codecs -/

private theorem window_vec_bounds {α : Type} {s x : Slice α} (w : Window 0 s.toList.length)
    (v : Vector α s.toList.length) (h : x.toList = v.toList) :
    0 ≤ w.lo ∧ w.lo ≤ w.hi ∧
      w.hi ≤ x.toList.length ∧ x.toList.length ≤ 4294967295 := by
  have hw := w.inside
  simp only [sizeMax_eq] at hw
  have hl : x.toList.length = s.toList.length := by rw [h, Vector.length_toList]
  exact ⟨hw.1, hw.2.1, by omega, by omega⟩

private theorem window_sub_vec_bounds {α : Type} {s x : Slice α} (r : Window 0 s.toList.length)
    (w : Window r.lo r.hi) (v : Vector α s.toList.length) (h : x.toList = v.toList) :
    0 ≤ w.lo ∧ w.lo ≤ w.hi ∧
      w.hi ≤ x.toList.length ∧ x.toList.length ≤ 4294967295 := by
  have hr := r.inside
  have hw := w.inside
  simp only [sizeMax_eq] at hr
  have hl : x.toList.length = s.toList.length := by rw [h, Vector.length_toList]
  exact ⟨by omega, hw.2.1, by omega, by omega⟩

private theorem range_usize_length (n : Nat) :
    ({ lo := 0, hi := n } : Range usize).toList.length = n := by simp [Range.toList]

private theorem reader_elem_eq (d : Slice UInt8) (w : Window 0 d.len) (i : Nat)
    (hi : i < w.hi - w.lo) :
    d.toVector[w.lo + i]'(by
          have := w.inside
          simp only [Slice.len] at *
          omega) =
      (Window.rest d w)[i]'(by
          rw [Window.rest_length_of_slice]
          exact hi) := by
  have := w.inside
  simp [Window.rest, Slice.toVector, List.getElem_take, List.getElem_drop]

private theorem list_take_succ3 {α : Type} (l : List α) (k : Nat) (h : k + 3 ≤ l.length) :
    l.take (k + 3) = l.take k ++ [l[k]'(by omega), l[k + 1]'(by omega), l[k + 2]'(by omega)] := by
  have h1 : l.take (k + 1) = l.take k ++ [l[k]'(by omega)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
  have h2 : l.take (k + 2) = l.take (k + 1) ++ [l[k + 1]'(by omega)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
  have h3 : l.take (k + 3) = l.take (k + 2) ++ [l[k + 2]'(by omega)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
  rw [h3, h2, h1, List.append_assoc, List.append_assoc]
  rfl

private theorem list_take_len_mod3 (l : List UInt8) (m : Nat) (hm : 3 * m ≤ l.length) :
    (l.take (3 * m)).length % 3 = 0 := by
  rw [List.length_take, Nat.min_eq_left hm]
  omega

private theorem b64_pack_nat (a b c : Nat) (ha : a < 256) (hb : b < 256) (hc : c < 256) :
    let w := ((a * 2 ^ 16) % 2 ^ 64 ||| (b * 2 ^ 8) % 2 ^ 64) ||| c
    w / 2 ^ 18 % 64 = a / 4 ∧
      w / 2 ^ 12 % 64 = (a % 4) * 16 + b / 16 ∧
      w / 2 ^ 6 % 64 = (b % 16) * 4 + c / 64 ∧ w % 64 = c % 64 := by
  have hm1 : (a * 2 ^ 16) % 2 ^ 64 = a * 2 ^ 16 := Nat.mod_eq_of_lt (by omega)
  have hm2 : (b * 2 ^ 8) % 2 ^ 64 = b * 2 ^ 8 := Nat.mod_eq_of_lt (by omega)
  have h12 : a * 2 ^ 16 ||| b * 2 ^ 8 = a * 65536 + b * 256 := by
    have hmul : b * 2 ^ 8 < 2 ^ 16 := by omega
    have h := (Nat.shiftLeft_add_eq_or_of_lt (a := a) hmul).symm
    rw [Nat.shiftLeft_eq] at h
    exact h
  have hw : ((a * 2 ^ 16) % 2 ^ 64 ||| (b * 2 ^ 8) % 2 ^ 64) ||| c = a * 65536 + b * 256 + c := by
    rw [hm1, hm2, h12]
    have h := (Nat.shiftLeft_add_eq_or_of_lt (a := a * 256 + b) (show c < 2 ^ 8 by omega)).symm
    have h2 : (a * 256 + b) <<< 8 = a * 65536 + b * 256 := by
      rw [Nat.shiftLeft_eq]
      change (a * 256 + b) * 256 = a * 65536 + b * 256
      omega
    rw [h2] at h
    exact h
  dsimp only
  rw [hw]
  have hdiv18 : (a * 65536 + b * 256 + c) / 2 ^ 18 = a / 4 := by
    change (a * 65536 + b * 256 + c) / 262144 = a / 4
    have ha4 : a = 4 * (a / 4) + a % 4 := (Nat.div_add_mod a 4).symm
    have htot : a * 65536 + b * 256 + c = (a % 4 * 65536 + b * 256 + c) + 262144 * (a / 4) := by
      calc
        a * 65536 + b * 256 + c
        _ = (4 * (a / 4) + a % 4) * 65536 + b * 256 + c := by rw [← ha4]
        _ = (a % 4 * 65536 + b * 256 + c) + 262144 * (a / 4) := by
          rw [Nat.add_mul]
          omega
    have hrem : a % 4 * 65536 + b * 256 + c < 262144 := by omega
    rw [htot, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hrem, Nat.zero_add]
  have hdiv12 : (a * 65536 + b * 256 + c) / 2 ^ 12 = a * 16 + b / 16 := by
    change (a * 65536 + b * 256 + c) / 4096 = a * 16 + b / 16
    have hb16 : b = 16 * (b / 16) + b % 16 := (Nat.div_add_mod b 16).symm
    have htot : a * 65536 + b * 256 + c = (b % 16 * 256 + c) + 4096 * (a * 16 + b / 16) := by
      calc
        a * 65536 + b * 256 + c
        _ = a * 65536 + (16 * (b / 16) + b % 16) * 256 + c := by rw [← hb16]
        _ = (b % 16 * 256 + c) + 4096 * (a * 16 + b / 16) := by
          rw [Nat.add_mul]
          omega
    have hrem : b % 16 * 256 + c < 4096 := by omega
    rw [htot, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hrem, Nat.zero_add]
  have hdiv6 : (a * 65536 + b * 256 + c) / 2 ^ 6 = a * 1024 + b * 4 + c / 64 := by
    change (a * 65536 + b * 256 + c) / 64 = a * 1024 + b * 4 + c / 64
    have hc64 : c = 64 * (c / 64) + c % 64 := (Nat.div_add_mod c 64).symm
    have htot : a * 65536 + b * 256 + c = c % 64 + 64 * (a * 1024 + b * 4 + c / 64) := by
      calc
        a * 65536 + b * 256 + c
        _ = a * 65536 + b * 256 + (64 * (c / 64) + c % 64) := by rw [← hc64]
        _ = c % 64 + 64 * (a * 1024 + b * 4 + c / 64) := by omega
    have hrem : c % 64 < 64 := Nat.mod_lt _ (by decide)
    rw [htot, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hrem, Nat.zero_add]
  rw [hdiv18, hdiv12, hdiv6]
  refine ⟨Nat.mod_eq_of_lt (by omega), ?_, ?_, ?_⟩
  · have htot : a * 16 + b / 16 = (a % 4 * 16 + b / 16) + 64 * (a / 4) := by
      have ha4 : a = 4 * (a / 4) + a % 4 := (Nat.div_add_mod a 4).symm
      calc
        a * 16 + b / 16
        _ = (4 * (a / 4) + a % 4) * 16 + b / 16 := by rw [← ha4]
        _ = (a % 4 * 16 + b / 16) + 64 * (a / 4) := by
          rw [Nat.add_mul]
          omega
    rw [htot, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · have htot : a * 1024 + b * 4 + c / 64 = (b % 16 * 4 + c / 64) + 64 * (a * 16 + b / 16) := by
      have hb16 : b = 16 * (b / 16) + b % 16 := (Nat.div_add_mod b 16).symm
      calc
        a * 1024 + b * 4 + c / 64
        _ = a * 1024 + (16 * (b / 16) + b % 16) * 4 + c / 64 := by rw [← hb16]
        _ = (b % 16 * 4 + c / 64) + 64 * (a * 16 + b / 16) := by
          rw [Nat.add_mul]
          omega
    rw [htot, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · have htot : a * 65536 + b * 256 + c = c + 64 * (a * 1024 + b * 4) := by omega
    rw [htot, Nat.add_mul_mod_self_left]

private theorem b64_u64_div_mod (a b c : UInt8) :
    let w : UInt64 := (a.toUInt64 <<< 16) ||| (b.toUInt64 <<< 8) ||| c.toUInt64
    (w >>> 18 &&& 63).toNat = a.toNat / 4 ∧
      (w >>> 12 &&& 63).toNat = (a.toNat % 4) * 16 + b.toNat / 16 ∧
      (w >>> 6 &&& 63).toNat = (b.toNat % 16) * 4 + c.toNat / 64 ∧
      (w &&& 63).toNat = c.toNat % 64 := by
  intro w
  have hp := b64_pack_nat a.toNat b.toNat c.toNat a.toNat_lt b.toNat_lt c.toNat_lt
  have hw : w.toNat = ((a.toNat * 2 ^ 16) % 2 ^ 64 ||| (b.toNat * 2 ^ 8) % 2 ^ 64) ||| c.toNat := by
    simp only [w, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, UInt64.reduceToNat,
      Nat.reduceMod, Nat.shiftLeft_eq]
  have hand : ∀ n : Nat, n &&& 63 = n % 64 := fun n => by
    simpa using Nat.and_two_pow_sub_one_eq_mod n 6
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.reduceToNat, Nat.reduceMod, hand,
      Nat.shiftRight_eq_div_pow, hw]
  · exact hp.1
  · exact hp.2.1
  · exact hp.2.2.1
  · exact hp.2.2.2

private theorem b64_byte0 (v0 v1 : UInt64) (h0 : v0 < 64) (h1 : v1 < 64) :
    ((v0 <<< 2) ||| (v1 >>> 4)).toUInt8 = UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16) := by
  have hl0 : v0.toNat < 64 := UInt64.lt_iff_toNat_lt.mp h0
  have hl1 : v1.toNat < 64 := UInt64.lt_iff_toNat_lt.mp h1
  apply UInt8.toNat_inj.mp
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
    UInt8.toNat_ofNat', UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have hm : (v0.toNat * 2 ^ 2) % 2 ^ 64 = v0.toNat <<< 2 := by
    rw [Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]

private theorem b64_byte1 (v1 v2 : UInt64) (h1 : v1 < 64) (h2 : v2 < 64) :
    (((v1 &&& 15) <<< 4) ||| (v2 >>> 2)).toUInt8 =
      UInt8.ofNat ((v1.toNat % 16) * 16 + v2.toNat / 4) := by
  have hl1 : v1.toNat < 64 := UInt64.lt_iff_toNat_lt.mp h1
  have hl2 : v2.toNat < 64 := UInt64.lt_iff_toNat_lt.mp h2
  have hand : ∀ n : Nat, n &&& 15 = n % 16 := fun n => by
    simpa using Nat.and_two_pow_sub_one_eq_mod n 4
  apply UInt8.toNat_inj.mp
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
    UInt64.toNat_and, UInt8.toNat_ofNat', UInt64.reduceToNat, Nat.reduceMod, hand, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have hm : (v1.toNat % 16 * 2 ^ 4) % 2 ^ 64 = (v1.toNat % 16) <<< 4 := by
    rw [Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]

private theorem b64_byte2 (v2 v3 : UInt64) (h2 : v2 < 64) (h3 : v3 < 64) :
    (((v2 &&& 3) <<< 6) ||| v3).toUInt8 = UInt8.ofNat ((v2.toNat % 4) * 64 + v3.toNat) := by
  have hl2 : v2.toNat < 64 := UInt64.lt_iff_toNat_lt.mp h2
  have hl3 : v3.toNat < 64 := UInt64.lt_iff_toNat_lt.mp h3
  have hand : ∀ n : Nat, n &&& 3 = n % 4 := fun n => by
    simpa using Nat.and_two_pow_sub_one_eq_mod n 2
  apply UInt8.toNat_inj.mp
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_and,
    UInt8.toNat_ofNat', UInt64.reduceToNat, Nat.reduceMod, hand, Nat.shiftLeft_eq]
  have hm : (v2.toNat % 4 * 2 ^ 6) % 2 ^ 64 = (v2.toNat % 4) <<< 6 := by
    rw [Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]

/-! ## Executable Base64 encoder and decoder -/

-- Convert a 6-bit value `v < 64` to its RFC 4648 Base64 ASCII character.
public mp def b64CharExec (v : UInt64) requires v < 64 ensures result = (b64Char v).toNat : UInt8 :=
  do
  if v < 26 then
    return (65 +% v).toUInt8
  if v < 52 then
    return (97 +% (v -% 26)).toUInt8
  if v < 62 then
    return (48 +% (v -% 52)).toUInt8
  if v == 62 then
    return '+'
  return '/'

private theorem b64Char_exec_eq (v : UInt64) (hv : v < 64) :
    (v.toNat < 26 → ((65 + v).toUInt8).toNat = (b64Char v.toNat).toNat) ∧
      (26 ≤ v.toNat → v.toNat < 52 →
        ((97 + (v - 26)).toUInt8).toNat = (b64Char v.toNat).toNat) ∧
      (52 ≤ v.toNat → v.toNat < 62 →
        ((48 + (v - 52)).toUInt8).toNat = (b64Char v.toNat).toNat) ∧
      (v.toNat = 62 → ('+' : UInt8).toNat = (b64Char v.toNat).toNat) ∧
      (v.toNat = 63 → ('/' : UInt8).toNat = (b64Char v.toNat).toNat) := by
  have hlt : v.toNat < 64 := UInt64.lt_iff_toNat_lt.mp hv
  have hall :
    ∀ n : Fin 64,
      (n.val < 26 → ((65 + UInt64.ofNat n.val).toUInt8).toNat = (b64Char n.val).toNat) ∧
        (26 ≤ n.val → n.val < 52 →
          ((97 + (UInt64.ofNat n.val - 26)).toUInt8).toNat = (b64Char n.val).toNat) ∧
        (52 ≤ n.val → n.val < 62 →
          ((48 + (UInt64.ofNat n.val - 52)).toUInt8).toNat = (b64Char n.val).toNat) ∧
        (n.val = 62 → ('+' : UInt8).toNat = (b64Char n.val).toNat) ∧
        (n.val = 63 → ('/' : UInt8).toNat = (b64Char n.val).toNat) := by
    decide
  simpa [UInt64.ofNat_toNat] using hall ⟨v.toNat, hlt⟩

mp prove b64CharExec by
  mp_vcgen
  all_goals
    simp only [b64CharExec.Pre, b64CharExec.Post, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat,
      decide_eq_true_eq, beq_iff_eq] at *
  case obligation.then =>
    exact
      absurd
        (show (65 + v).toNat < 256 by
          rw [UInt64.toNat_add]
          have : UInt64.toNat 65 = 65 := by decide
          rw [this]
          omega)
        (by assumption)
  case obligation.else.then =>
    exact
      absurd
        (show (97 + (v - 26)).toNat < 256
          by
          rw [UInt64.toNat_add, UInt64.toNat_sub]
          have h1 : UInt64.toNat 97 = 97 := by decide
          have h2 : UInt64.toNat 26 = 26 := by decide
          rw [h1, h2]
          omega)
        (by assumption)
  case obligation.else.else.then =>
    exact
      absurd
        (show (48 + (v - 52)).toNat < 256
          by
          rw [UInt64.toNat_add, UInt64.toNat_sub]
          have h1 : UInt64.toNat 48 = 48 := by decide
          have h2 : UInt64.toNat 52 = 52 := by decide
          rw [h1, h2]
          omega)
        (by assumption)
  case post.then => exact (b64Char_exec_eq v (UInt64.lt_iff_toNat_lt.mpr ‹_›)).1 (by omega)
  case post.else.then =>
    exact (b64Char_exec_eq v (UInt64.lt_iff_toNat_lt.mpr ‹_›)).2.1 (by omega) (by omega)
  case post.else.else.then =>
    exact (b64Char_exec_eq v (UInt64.lt_iff_toNat_lt.mpr ‹_›)).2.2.1 (by omega) (by omega)
  case
    post.else.else.else.then =>
    have h62 : v.toNat = 62 := by simpa using congrArg UInt64.toNat h_then
    exact (b64Char_exec_eq v (UInt64.lt_iff_toNat_lt.mpr ‹_›)).2.2.2.1 h62
  case
    post.else.else.else.else =>
    have hne62 : v.toNat ≠ 62 := fun h => h_else_4 (UInt64.toNat_inj.mp (by simpa using h))
    exact (b64Char_exec_eq v (UInt64.lt_iff_toNat_lt.mpr ‹_›)).2.2.2.2 (by omega)

-- Decode an RFC 4648 Base64 alphabet byte to its 6-bit value, returning `err ()` on `'='` or any
-- other byte.
public mp def b64ValExec (c : UInt8) ensures
  (∀ v, result = ok v → b64Val (UInt8.ofNat c) = some v.toNat ∧ v < 64) ∧
    (result = err () → b64Val (UInt8.ofNat c) = none) :
  Result Unit UInt64 := do
  if 'A' ≤ c && c ≤ 'Z' then
    return ok (c -% 'A').toUInt64
  if 'a' ≤ c && c ≤ 'z' then
    return ok ((c -% 'a').toUInt64 +% 26)
  if '0' ≤ c && c ≤ '9' then
    return ok ((c -% '0').toUInt64 +% 52)
  if c == '+' then
    return ok 62
  if c == '/' then
    return ok 63
  return err ()

private theorem b64Val_exec_eq (c : UInt8) :
    (65 ≤ c.toNat ∧ c.toNat ≤ 90 →
        b64Val c = some (c - 65).toUInt64.toNat ∧ (c - 65).toUInt64.toNat < 64) ∧
      (97 ≤ c.toNat ∧ c.toNat ≤ 122 →
        b64Val c = some ((c - 97).toUInt64 + 26).toNat ∧ ((c - 97).toUInt64 + 26).toNat < 64) ∧
      (48 ≤ c.toNat ∧ c.toNat ≤ 57 →
        b64Val c = some ((c - 48).toUInt64 + 52).toNat ∧ ((c - 48).toUInt64 + 52).toNat < 64) ∧
      (c = '+' → b64Val c = some 62) ∧
      (c = '/' → b64Val c = some 63) ∧
      (¬(65 ≤ c.toNat ∧ c.toNat ≤ 90) →
        ¬(97 ≤ c.toNat ∧ c.toNat ≤ 122) →
        ¬(48 ≤ c.toNat ∧ c.toNat ≤ 57) → c ≠ '+' → c ≠ '/' → b64Val c = none) := by
  have hc := c.toNat_lt
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_, fun h1 h2 h3 h4 h5 => ?_⟩
  · have hsub : (c - 65).toUInt64.toNat = c.toNat - 65 := by
      rw [UInt8.toNat_toUInt64,
        UInt8.toNat_sub_of_le c 65
          (UInt8.le_iff_toNat_le.mpr
            (by
              simp only [UInt8.reduceToNat]; exact h.1))]
      simp
    refine
      ⟨?_, by
        rw [hsub]; omega⟩
    rw [hsub]
    simp [b64Val, h]
  · have hsub : ((c - 97).toUInt64 + 26).toNat = c.toNat - 97 + 26 := by
      rw [UInt64.toNat_add, UInt8.toNat_toUInt64,
        UInt8.toNat_sub_of_le c 97
          (UInt8.le_iff_toNat_le.mpr
            (by
              simp only [UInt8.reduceToNat]; exact h.1))]
      simp
      omega
    refine
      ⟨?_, by
        rw [hsub]; omega⟩
    rw [hsub]
    simp [b64Val, show ¬(65 ≤ c.toNat ∧ c.toNat ≤ 90) by omega, h]
  · have hsub : ((c - 48).toUInt64 + 52).toNat = c.toNat - 48 + 52 := by
      rw [UInt64.toNat_add, UInt8.toNat_toUInt64,
        UInt8.toNat_sub_of_le c 48
          (UInt8.le_iff_toNat_le.mpr
            (by
              simp only [UInt8.reduceToNat]; exact h.1))]
      simp
      omega
    refine
      ⟨?_, by
        rw [hsub]; omega⟩
    rw [hsub]
    simp [b64Val, show ¬(65 ≤ c.toNat ∧ c.toNat ≤ 90) by omega,
      show ¬(97 ≤ c.toNat ∧ c.toNat ≤ 122) by omega, h]
  · subst h
    decide
  · subst h
    decide
  · simp [b64Val, h1, h2, h3, show c ≠ 43 from h4, show c ≠ 47 from h5]

private theorem u64_and_63_lt (x : UInt64) : (x &&& 63) < 64 := by
  apply UInt64.lt_iff_toNat_lt.mpr
  rw [UInt64.toNat_and, show UInt64.toNat 63 = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

mp prove b64ValExec by
  mp_vcgen
  all_goals
    simp only [b64ValExec.Pre, b64ValExec.Post, UInt8.ofNat_toNat, decide_eq_true_eq, beq_iff_eq,
      UInt8.le_iff_toNat_le, UInt8.reduceToNat, Bool.false_eq_true, UInt64.reduceToNat,
      Result.ok.injEq, reduceCtorEq, false_implies, implies_true, forall_const, forall_eq',
      and_true, true_and] at *
  all_goals try contradiction
  all_goals
    have hs := b64Val_exec_eq c
    simp only [show UInt8.ofNat '+'.toNat = 43 by decide,
      show UInt8.ofNat '/'.toNat = 47 by decide] at hs
    first
    | exact hs.1 ⟨by omega, by omega⟩
    | exact hs.2.1 ⟨by omega, by omega⟩
    | exact hs.2.2.1 ⟨by omega, by omega⟩
    |
      (have h := hs.2.2.2.1 (by assumption);
       first
       | exact h
       | exact ⟨h, by decide⟩)
    |
      (have h := hs.2.2.2.2.1 (by assumption);
       first
       | exact h
       | exact ⟨h, by decide⟩)
    | exact hs.2.2.2.2.2 (by omega) (by omega) (by omega) (by assumption) (by assumption)
    | (rw [hs.2.2.2.1 (by assumption)]; decide)
    | (rw [hs.2.2.2.2.1 (by assumption)]; decide)

private mp def writeTriple (w : &mut Writer UInt8) (a b c : UInt8) requires
  w.pos + 4 ≤ w.end ensures
  w'.bytes = w.bytes ++ encodeTriple (UInt8.ofNat a) (UInt8.ofNat b) (UInt8.ofNat c) ∧
    w'.pos = w.pos + 4 ∧ w'.end = w.end :
  Unit := do
  let word : UInt64 := (a.toUInt64 <<< 16) ||| (b.toUInt64 <<< 8) ||| c.toUInt64
  let c0 := b64CharExec ((word >>> 18) &&& 63)
  let c1 := b64CharExec ((word >>> 12) &&& 63)
  let c2 := b64CharExec ((word >>> 6) &&& 63)
  let c3 := b64CharExec (word &&& 63)
  w.put c0
  w.put c1
  w.put c2
  w.put c3

mp prove writeTriple by
  mp_vcgen
  all_goals try have := w.inside
  all_goals
    simp only [writeTriple.Pre, writeTriple.Post, b64CharExec.Pre, b64CharExec.Post, Window.pos,
      Window.end, Window.start_lo, Window.start_hi, Scalar.toNat, Scalar.bound, id_eq, Nat.zero_add,
      sizeMax_eq, UInt64.reduceToNat] at *
  all_goals
    try
      first
      | exact UInt64.lt_iff_toNat_lt.mp (u64_and_63_lt _)
      | (simp only [UInt64.lt_iff_toNat_lt]; decide)
      | omega
  case post =>
    obtain ⟨h0, h1, h2, h3⟩ := b64_u64_div_mod a b c
    have hc0 : _ = b64Char (a.toNat / 4) :=
      UInt8.toNat_inj.mp (by simpa [h0, UInt8.ofNat_toNat] using h_b64CharExec)
    have hc1 : _ = b64Char ((a.toNat % 4) * 16 + b.toNat / 16) :=
      UInt8.toNat_inj.mp (by simpa [h1, UInt8.ofNat_toNat] using h_b64CharExec_2)
    have hc2 : _ = b64Char ((b.toNat % 16) * 4 + c.toNat / 64) :=
      UInt8.toNat_inj.mp (by simpa [h2, UInt8.ofNat_toNat] using h_b64CharExec_3)
    have hc3 : _ = b64Char (c.toNat % 64) :=
      UInt8.toNat_inj.mp (by simpa [h3, UInt8.ofNat_toNat] using h_b64CharExec_4)
    constructor
    · rw [hc0, hc1, hc2, hc3]
      simp only [encodeTriple, UInt8.ofNat_toNat]
      grind only [written_set, Slice.toList_toVector, List.append_assoc, List.cons_append,
        List.nil_append]
    · omega

private theorem list_eq_one {α : Type} {xs : List α} {a : α} (hlen : xs.length = 1)
    (h0 : xs[0]'(by omega) = a) : xs = [a] := by
  cases xs with
  | nil => simp at hlen
  | cons x t =>
    cases t with
    | nil => simpa using h0
    | cons _ _ => simp at hlen

private theorem list_eq_two {α : Type} {xs : List α} {a b : α} (hlen : xs.length = 2)
    (h0 : xs[0]'(by omega) = a) (h1 : xs[1]'(by omega) = b) : xs = [a, b] := by
  cases xs with
  | nil => simp at hlen
  | cons x t =>
    cases t with
    | nil => simp at hlen
    | cons y u =>
      cases u with
      | nil =>
        simp only [List.getElem_cons_zero] at h0
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
        rw [h0, h1]
      | cons _ _ => simp at hlen

private theorem list_ge_four {α : Type} {xs : List α} (hlen : 4 ≤ xs.length) :
    ∃ c0 c1 c2 c3 tail, xs = c0 :: c1 :: c2 :: c3 :: tail := by
  cases xs with
  | nil => simp at hlen
  | cons c0 t1 =>
    cases t1 with
    | nil => simp at hlen
    | cons c1 t2 =>
      cases t2 with
      | nil => simp at hlen
      | cons c2 t3 =>
        cases t3 with
        | nil => simp at hlen
        | cons c3 tail => exact ⟨c0, c1, c2, c3, tail, rfl⟩

private theorem list_eq_four {α : Type} {xs : List α} {a b c d : α} (hlen : xs.length = 4)
    (h0 : xs[0]'(by omega) = a) (h1 : xs[1]'(by omega) = b) (h2 : xs[2]'(by omega) = c)
    (h3 : xs[3]'(by omega) = d) : xs = [a, b, c, d] := by
  obtain ⟨c0, c1, c2, c3, tail, hxs⟩ := list_ge_four (by omega : 4 ≤ xs.length)
  subst hxs
  cases tail with
  | nil =>
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
    simp [h0, h1, h2, h3]
  | cons _ _ => simp at hlen

private mp def writeTail (w : &mut Writer UInt8) (rd : &mut Reader UInt8) requires
  rd.len ≤ 2 ∧ (rd.len = 0 ∨ w.pos + 4 ≤ w.end) ensures
  w'.bytes = w.bytes ++ encode rd.bytes ∧
    w'.pos = w.pos + ((rd.len + 2) / 3) * 4 ∧ w'.end = w.end ∧ rd'.bytes = [] :
  Unit := do
  if rd.len == 0 then
    return ()
  if rd.len == 1 then
    let a := rd[0]
    rd.advance 1
    let c0 := b64CharExec (a.toUInt64 >>> 2)
    let c1 := b64CharExec ((a.toUInt64 &&& 3) <<< 4)
    w.put c0
    w.put c1
    w.put padByte
    w.put padByte
    return ()
  let a := rd[0]
  let b := rd[1]
  rd.advance 2
  let c0 := b64CharExec (a.toUInt64 >>> 2)
  let c1 := b64CharExec (((a.toUInt64 &&& 3) <<< 4) ||| (b.toUInt64 >>> 4))
  let c2 := b64CharExec ((b.toUInt64 &&& 15) <<< 2)
  w.put c0
  w.put c1
  w.put c2
  w.put padByte

private theorem u8_shr2_lt (a : UInt8) : (a.toUInt64 >>> 2).toNat < 64 := by
  have := a.toNat_lt
  simp only [UInt64.toNat_shiftRight, UInt8.toNat_toUInt64, UInt64.reduceToNat, Nat.reduceMod,
    Nat.shiftRight_eq_div_pow]
  omega

private theorem u8_tail1_lt (a : UInt8) : ((a.toUInt64 &&& 3) <<< 4).toNat < 64 := by
  have h3 : a.toNat &&& 3 = a.toNat % 4 := Nat.and_two_pow_sub_one_eq_mod _ 2
  simp only [UInt64.toNat_shiftLeft, UInt64.toNat_and, UInt8.toNat_toUInt64, UInt64.reduceToNat,
    Nat.reduceMod, Nat.shiftLeft_eq, h3]
  omega

private theorem u8_tail2_mid_lt (a b : UInt8) :
    (((a.toUInt64 &&& 3) <<< 4) ||| (b.toUInt64 >>> 4)).toNat < 64 := by
  have := a.toNat_lt
  have := b.toNat_lt
  have h3 : a.toNat &&& 3 = a.toNat % 4 := Nat.and_two_pow_sub_one_eq_mod _ 2
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, UInt64.toNat_and,
    UInt8.toNat_toUInt64, UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, h3]
  exact Nat.or_lt_two_pow (n := 6) (by omega) (by omega)

private theorem u8_tail2_low_lt (b : UInt8) : ((b.toUInt64 &&& 15) <<< 2).toNat < 64 := by
  have h15 : b.toNat &&& 15 = b.toNat % 16 := Nat.and_two_pow_sub_one_eq_mod _ 4
  simp only [UInt64.toNat_shiftLeft, UInt64.toNat_and, UInt8.toNat_toUInt64, UInt64.reduceToNat,
    Nat.reduceMod, Nat.shiftLeft_eq, h15]
  omega

mp prove writeTail by
  mp_vcgen
  all_goals try have := w.inside
  all_goals try have := rd.inside
  all_goals
    simp only [writeTail.Pre, writeTail.Post, b64CharExec.Pre, b64CharExec.Post, Window.pos,
      Window.end, Window.len, Window.start_lo, Window.start_hi, Slice.len, Scalar.toNat,
      Scalar.bound, id_eq, Nat.zero_add, Nat.add_zero, sizeMax_eq, UInt64.reduceToNat,
      beq_iff_eq] at *
  all_goals
    try
      first
      | exact trivial
      | exact Nat.le_refl _
      | omega
  case pre.Millipede.Examples.Ssh.Base64.b64CharExec.else.then => exact u8_shr2_lt _
  case pre.Millipede.Examples.Ssh.Base64.b64CharExec.else.then => exact u8_tail1_lt _
  case pre.Millipede.Examples.Ssh.Base64.b64CharExec.else.else => exact u8_shr2_lt _
  case pre.Millipede.Examples.Ssh.Base64.b64CharExec.else.else => exact u8_tail2_mid_lt _ _
  case pre.Millipede.Examples.Ssh.Base64.b64CharExec.else.else => exact u8_tail2_low_lt _
  case
    post.then =>
    have hempty : Window.rest rd_data rd = [] := Window.rest_empty rd_data rd (by omega)
    rw [hempty, h_then]
    simp [encode]
    exact Or.inl h_then
  case post.else.then =>
    have h0 : rd.lo < rd_data.toList.length := by omega
    have hlen1 : (Window.rest rd_data rd).length = 1 := by
      rw [Window.rest_length_of_slice]
      omega
    have hrest : Window.rest rd_data rd = [rd_data.toVector[rd.lo]'h0] :=
      list_eq_one hlen1
        (by
          have he := (reader_elem_eq rd_data rd 0 (by omega)).symm
          exact he)
    have _ha := (rd_data.toVector[rd.lo]'h0).toNat_lt
    have hand : ∀ n : Nat, n &&& 3 = n % 4 := fun n => Nat.and_two_pow_sub_one_eq_mod n 2
    have hmod1 :
      (rd_data.toVector[rd.lo]'h0).toNat % 4 * 16 % 18446744073709551616 =
        (rd_data.toVector[rd.lo]'h0).toNat % 4 * 16 :=
      Nat.mod_eq_of_lt (by omega)
    have hc0 : _ = b64Char ((rd_data.toVector[rd.lo]'h0).toNat / 4) :=
      UInt8.toNat_inj.mp
        (by
          simpa [UInt8.ofNat_toNat, UInt64.toNat_shiftRight, UInt8.toNat_toUInt64,
            UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow] using h_b64CharExec)
    have hc1 : _ = b64Char (((rd_data.toVector[rd.lo]'h0).toNat % 4) * 16) :=
      UInt8.toNat_inj.mp
        (by
          simpa [UInt8.ofNat_toNat, UInt64.toNat_shiftLeft, UInt64.toNat_and, UInt8.toNat_toUInt64,
            UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq, hand, hmod1] using h_b64CharExec_2)
    have hfin : ∀ (u : Window rd.lo rd.hi), u.lo = u.hi →
        Window.rest rd_data u = [] := fun u hu =>
      Window.rest_empty rd_data u hu
    rw [hrest, hc0, hc1]
    simp only [encode, padByte]
    repeat'
      first
      | apply And.intro
      | rfl
      | trivial
      | omega
      | exact hfin _ (by omega)
      |
        grind only [written_set, Slice.toList_toVector, List.append_assoc, List.cons_append,
          List.nil_append]
  case post.else.else =>
    have h0 : rd.lo < rd_data.toList.length := by omega
    have h1 : rd.lo + 1 < rd_data.toList.length := by omega
    have hlen2 : (Window.rest rd_data rd).length = 2 := by
      rw [Window.rest_length_of_slice]
      omega
    have hrest :
      Window.rest rd_data rd = [rd_data.toVector[rd.lo]'h0, rd_data.toVector[rd.lo + 1]'h1] :=
      list_eq_two hlen2 (reader_elem_eq rd_data rd 0 (by omega)).symm
        (reader_elem_eq rd_data rd 1 (by omega)).symm
    have _ha := (rd_data.toVector[rd.lo]'h0).toNat_lt
    have hb := (rd_data.toVector[rd.lo + 1]'h1).toNat_lt
    have hand3 : ∀ n : Nat, n &&& 3 = n % 4 := fun n => Nat.and_two_pow_sub_one_eq_mod n 2
    have hand15 : ∀ n : Nat, n &&& 15 = n % 16 := fun n => Nat.and_two_pow_sub_one_eq_mod n 4
    have hmid :
      (((rd_data.toVector[rd.lo]'h0).toNat % 4 * 2 ^ 4) % 2 ^ 64 |||
          (rd_data.toVector[rd.lo + 1]'h1).toNat / 2 ^ 4) =
        (rd_data.toVector[rd.lo]'h0).toNat % 4 * 16 +
          (rd_data.toVector[rd.lo + 1]'h1).toNat / 16 := by
      have hm1 : (rd_data.toVector[rd.lo]'h0).toNat % 4 * 2 ^ 4 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hm1,
        show
          ((rd_data.toVector[rd.lo]'h0).toNat % 4) * 2 ^ 4 =
            ((rd_data.toVector[rd.lo]'h0).toNat % 4) <<< 4
          by rw [Nat.shiftLeft_eq],
        show
          (rd_data.toVector[rd.lo + 1]'h1).toNat / 2 ^ 4 =
            (rd_data.toVector[rd.lo + 1]'h1).toNat / 16
          by rfl,
        ← Nat.shiftLeft_add_eq_or_of_lt (show _ / 16 < 2 ^ 4 by omega), Nat.shiftLeft_eq]
    have hmod2 :
      (rd_data.toVector[rd.lo + 1]'h1).toNat % 16 * 4 % 18446744073709551616 =
        (rd_data.toVector[rd.lo + 1]'h1).toNat % 16 * 4 :=
      Nat.mod_eq_of_lt (by omega)
    have hc0 : _ = b64Char ((rd_data.toVector[rd.lo]'h0).toNat / 4) :=
      UInt8.toNat_inj.mp
        (by
          simpa [UInt8.ofNat_toNat, UInt64.toNat_shiftRight, UInt8.toNat_toUInt64,
            UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow] using h_b64CharExec)
    have hc1 :
      _ =
        b64Char
          ((rd_data.toVector[rd.lo]'h0).toNat % 4 * 16 +
            (rd_data.toVector[rd.lo + 1]'h1).toNat / 16) :=
      UInt8.toNat_inj.mp
        (by
          simpa [UInt8.ofNat_toNat, UInt64.toNat_or, UInt64.toNat_shiftRight,
            UInt64.toNat_shiftLeft, UInt64.toNat_and, UInt8.toNat_toUInt64, UInt64.reduceToNat,
            Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, hand3, hmid] using
            h_b64CharExec_2)
    have hc2 : _ = b64Char ((rd_data.toVector[rd.lo + 1]'h1).toNat % 16 * 4) :=
      UInt8.toNat_inj.mp
        (by
          simpa [UInt8.ofNat_toNat, UInt64.toNat_shiftLeft, UInt64.toNat_and, UInt8.toNat_toUInt64,
            UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq, hand15, hmod2] using
            h_b64CharExec_3)
    have hfin : ∀ (u : Window rd.lo rd.hi), u.lo = u.hi →
        Window.rest rd_data u = [] := fun u hu =>
      Window.rest_empty rd_data u hu
    rw [hrest, hc0, hc1, hc2]
    simp only [encode, padByte]
    repeat'
      first
      | apply And.intro
      | rfl
      | trivial
      | omega
      | exact hfin _ (by omega)
      |
        grind only [written_set, Slice.toList_toVector, List.append_assoc, List.cons_append,
          List.nil_append]

-- Encode every byte in `r` to RFC 4648 Base64 in `w`, emptying `r`.
public mp def encodeBase64 (r : &mut Reader UInt8) (w : &mut Writer UInt8) requires
  w.pos + ((r.len + 2) / 3) * 4 ≤ w.end ensures
  w'.bytes = w.bytes ++ encode r.bytes ∧
    w'.pos = w.pos + ((r.len + 2) / 3) * 4 ∧ w'.end = w.end ∧ r'.bytes = [] :
  Unit := do
  let triples := r.len / 3
  for _ in 0...<min triples sizeMax
      invariant pref _ =>
      r'.end = r.end ∧
        r'.lo = r.lo + 3 * min pref.length (r.len / 3) ∧
        w'.end = w.end ∧
        w'.pos = w.pos + 4 * min pref.length (r.len / 3) ∧
        w'.bytes = w.bytes ++ encode (r.bytes.take (3 * min pref.length (r.len / 3))) do
    let a := r[0]
    let b := r[1]
    let c := r[2]
    r.advance 3
    writeTriple (&mut w) a b c
  writeTail (&mut w) (&mut r)

mp prove encodeBase64 by
  mp_vcgen
  all_goals try have := r.inside
  all_goals try have := w.inside
  all_goals
    try
      have hwbnd : ∀ (u : Window 0 w_data.toList.length), u.hi ≤ 4294967295 := fun u => by
        have := u.inside
        simp only [sizeMax_eq] at this
        omega
  all_goals try have hsp := Range.split_usize hsplit
  all_goals
    simp only [encodeBase64.Pre, encodeBase64.Post, writeTriple.Pre, writeTriple.Post,
      writeTail.Pre, writeTail.Post, Window.pos, Window.end, Window.len, Window.start_lo,
      Window.start_hi, Slice.len, Slice.toList_toVector, Slice.toList_ofVector,
      Vector.length_toList, Scalar.toNat, id_eq, range_usize_length, List.length_append,
      List.length_singleton, List.length_nil, Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self,
      ↓reduceIte, sizeMax_eq] at *
  all_goals
    try
      first
      | exact trivial
      | exact Nat.le_refl _
      | exact hwbnd _
      | exact window_vec_bounds _ _ (by assumption)
      | exact window_sub_vec_bounds _ _ _ (by assumption)
      |
        (exact
            ⟨Nat.le_refl _,
              (congrArg List.length ‹_ = w_data'.toList›).trans (Vector.length_toList)⟩)
      | (exact (congrArg List.length ‹_ = w_data'.toList›).trans (Vector.length_toList))
      | ( have hx : x.toList.length = r_data.toList.length :=
            congrArg List.length ‹x.toList = r_data.toList›
          omega)
      | ( obtain ⟨_, _, _, _, _⟩ := hinv
          have hcur_eq : cur = pref.length := hsp.1
          have hlt : pref.length < (r.hi - r.lo) / 3 := by
            have hf : decide ((r.hi - r.lo) / 3 ≤ cur) = false := by
              cases h : decide ((r.hi - r.lo) / 3 ≤ cur) <;> simp_all <;> try omega
            have := of_decide_eq_false hf
            omega
          rw [Nat.min_eq_left (by omega)] at *
          rw [show Scalar.bound Nat = 4294967296 from by decide] at *
          omega)
      | ( obtain ⟨_, _, _, _, _⟩ := hinv
          have := Nat.min_le_right pref.length ((r.hi - r.lo) / 3)
          omega)
      | omega
  all_goals
    try
      exfalso
      obtain ⟨_, _, _, _, _⟩ := hinv
      have hcur_eq : cur = pref.length := hsp.1
      have hlt : pref.length < (r.hi - r.lo) / 3 := by
        have hf : decide ((r.hi - r.lo) / 3 ≤ cur) = false := by
          cases h : decide ((r.hi - r.lo) / 3 ≤ cur) <;> simp_all <;> try omega
        have := of_decide_eq_false hf
        omega
      rw [Nat.min_eq_left (by omega)] at *
      omega
  case loop_entry => simp [encode]
  case loop_step.else =>
    obtain ⟨hre, hrl, hwe, hwp, hwb⟩ := hinv
    have hr := r.inside
    have hcur_eq : cur = pref.length := hsp.1
    have hcur : pref.length < (r.hi - r.lo) / 3 := by
      have hf : decide ((r.hi - r.lo) / 3 ≤ cur) = false := by
        cases h : decide ((r.hi - r.lo) / 3 ≤ cur) <;> simp_all <;> omega
      have := of_decide_eq_false hf
      omega
    have hm0 : min pref.length ((r.hi - r.lo) / 3) = pref.length := Nat.min_eq_left (by omega)
    have hm1 : min (pref.length + 1) ((r.hi - r.lo) / 3) = pref.length + 1 :=
      Nat.min_eq_left (by omega)
    rw [hm0] at hrl hwp hwb
    have hrem : 3 * pref.length + 3 ≤ (Window.rest r_data r).length := by
      rw [Window.rest_length_of_slice]
      omega
    have h0 := reader_elem_eq r_data r (3 * pref.length) (by omega)
    have h1 := reader_elem_eq r_data r (3 * pref.length + 1) (by omega)
    have h2 := reader_elem_eq r_data r (3 * pref.length + 2) (by omega)
    try rw [hm1]
    repeat'
      first
      | apply And.intro
      | rfl
      | trivial
      | exact Nat.le_refl _
      | (rw [‹_ = w_data'.toList›, Vector.length_toList])
      | omega
      | ( have htk := list_take_succ3 (Window.rest r_data r) (3 * pref.length) hrem
          have hmod := list_take_len_mod3 (Window.rest r_data r) pref.length (by omega)
          have hstep := h_writeTriple.1.1
          rw [show 3 * (pref.length + 1) = 3 * pref.length + 3 by omega]
          rw [show (List.take (r.hi - r.lo) (List.drop r.lo r_data.toList)) = Window.rest r_data r
              from rfl] at hwb ⊢
          rw [htk, encode_append_of_mod3 _ _ hmod, encode_triple_eq]
          simp_all [List.append_assoc, UInt8.ofNat_toNat])
  case loop_step.then =>
    obtain ⟨hre, hrl, hwe, hwp, hwb⟩ := hinv
    have hm0 : min pref.length ((r.hi - r.lo) / 3) = (r.hi - r.lo) / 3 := by
      have ht : (r.hi - r.lo) / 3 ≤ pref.length := by
        have := of_decide_eq_true (by cases h : decide ((r.hi - r.lo) / 3 ≤ cur) <;> simp_all)
        omega
      exact Nat.min_eq_right ht
    have hm1 : min 4294967295 ((r.hi - r.lo) / 3) = (r.hi - r.lo) / 3 := Nat.min_eq_right (by omega)
    rw [hm0] at hrl hwp hwb
    rw [hm1]
    exact ⟨hre, hrl, hwe, hwp, hwb⟩
  all_goals
    try
      obtain ⟨hre, hrl, hwe, hwp, hwb⟩ := hinv
      have hm1 : min 4294967295 ((r.hi - r.lo) / 3) = (r.hi - r.lo) / 3 :=
        Nat.min_eq_right (by omega)
      rw [hm1] at hrl hwp hwb
      have htk_eq :
        (Window.rest r_data r).take (3 * ((r.hi - r.lo) / 3)) ++ Window.rest r_data r' =
          Window.rest r_data r := by
        have hdrop :
          Window.rest r_data r' = (Window.rest r_data r).drop (3 * ((r.hi - r.lo) / 3)) := by
          rw [Window.rest_advance r_data r r' (3 * ((r.hi - r.lo) / 3)) (by omega) (by omega)]
        rw [hdrop]
        exact List.take_append_drop _ _
      have hlen_r : (Window.rest r_data r).length = r.hi - r.lo :=
        Window.rest_length_of_slice r_data r
      have hmod : ((Window.rest r_data r).take (3 * ((r.hi - r.lo) / 3))).length % 3 = 0 :=
        list_take_len_mod3 _ _ (by omega)
      have hwt := h_writeTail.1.1
      have hwt_lo := h_writeTail.1.2.1
      have hwt_hi := h_writeTail.1.2.2.1
      have hrem := h_writeTail.1.2.2.2
      have hsub :
        ∀ {a b : Nat} {s : Slice UInt8} {u : Window a b},
          Window.rest s u = [] → a ≤ u.lo ∧ u.lo ≤ u.hi ∧ u.hi ≤ b :=
        fun {_ _ _ u} _ => ⟨u.inside.1, u.inside.2.1, u.inside.2.2.1⟩
      have hlen_eq :
        (r.hi - r.lo + 2) / 3 =
          (r.hi - r.lo) / 3 + (r.hi - (r.lo + 3 * ((r.hi - r.lo) / 3)) + 2) / 3 := by
        omega
      have hwd := w_data.bounded
      simp only [sizeMax_eq] at hwd
      first
      |
        exact
          ⟨by
            have := hsub hrem; omega, by
            have := hsub hrem; omega, by
            have := hsub hrem; omega, by
            have := hsub hrem; omega⟩
      | exact ⟨by omega, by omega, by omega, hwbnd _⟩
      | ( refine ⟨⟨?_, by omega, by omega, ?_⟩, by omega⟩
          · have heq :
              encode (List.take (3 * ((r.hi - r.lo) / 3)) (Window.rest r_data r)) ++
                  encode (Window.rest r_data r') =
                encode (Window.rest r_data r) := by
              rw [← encode_append_of_mod3 _ _ hmod, htk_eq]
            simp only [Window.rest] at hwt hwb heq ⊢
            simp_all [List.append_assoc]
          · simp_all [Window.rest])

private mp def readAndDecodeQuad (rd : &mut Reader UInt8) (w : &mut Writer UInt8) requires
  4 ≤ rd.len ∧ w.pos + 3 ≤ w.end ensures
  (result = ok () →
      ∃ c0 c1 c2 c3 tail out,
        rd.bytes = c0 :: c1 :: c2 :: c3 :: tail ∧
          decodeQuad c0 c1 c2 c3 = some out ∧
          out.length = 3 ∧
          w'.bytes = w.bytes ++ out ∧
          w'.pos = w.pos + 3 ∧
          w'.end = w.end ∧ rd'.lo = rd.lo + 4 ∧ rd'.end = rd.end ∧ rd'.bytes = tail) ∧
    (result = err () →
      ∃ c0 c1 c2 c3 tail,
        rd.bytes = c0 :: c1 :: c2 :: c3 :: tail ∧ decodeQuad c0 c1 c2 c3 = none) ∧
    rd'.end = rd.end ∧ w'.end = w.end :
  Result Unit Unit := do
  match b64ValExec rd[0] with
  | err _ =>
    return err ()
  | ok v0 =>
    match b64ValExec rd[1] with
    | err _ =>
      return err ()
    | ok v1 =>
      match b64ValExec rd[2] with
      | err _ =>
        return err ()
      | ok v2 =>
        match b64ValExec rd[3] with
        | err _ =>
          return err ()
        | ok v3 =>
          rd.advance 4
          w.put ((v0 <<< 2) ||| (v1 >>> 4)).toUInt8
          w.put (((v1 &&& 15) <<< 4) ||| (v2 >>> 2)).toUInt8
          w.put (((v2 &&& 3) <<< 6) ||| v3).toUInt8
          return ok ()

private theorem b64_byte0_lt (v0 v1 : UInt64) (h0 : v0 < 64) (h1 : v1 < 64) :
    ((v0 <<< 2) ||| (v1 >>> 4)).toNat < 256 := by
  have h0n : v0.toNat < 64 := UInt64.lt_iff_toNat_lt.mp h0
  have h1n : v1.toNat < 64 := UInt64.lt_iff_toNat_lt.mp h1
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, UInt64.reduceToNat,
    Nat.reduceMod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  exact Nat.or_lt_two_pow (n := 8) (by omega) (by omega)

private theorem b64_byte1_lt (v1 v2 : UInt64) (h1 : v1 < 64) (h2 : v2 < 64) :
    (((v1 &&& 15) <<< 4) ||| (v2 >>> 2)).toNat < 256 := by
  have h1n : v1.toNat < 64 := UInt64.lt_iff_toNat_lt.mp h1
  have h2n : v2.toNat < 64 := UInt64.lt_iff_toNat_lt.mp h2
  have h15 : v1.toNat &&& 15 = v1.toNat % 16 := Nat.and_two_pow_sub_one_eq_mod _ 4
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, UInt64.toNat_and,
    UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, h15]
  exact Nat.or_lt_two_pow (n := 8) (by omega) (by omega)

private theorem b64_byte2_lt (v2 v3 : UInt64) (h2 : v2 < 64) (h3 : v3 < 64) :
    (((v2 &&& 3) <<< 6) ||| v3).toNat < 256 := by
  have h2n : v2.toNat < 64 := UInt64.lt_iff_toNat_lt.mp h2
  have h3n : v3.toNat < 64 := UInt64.lt_iff_toNat_lt.mp h3
  have h3m : v2.toNat &&& 3 = v2.toNat % 4 := Nat.and_two_pow_sub_one_eq_mod _ 2
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_and, UInt64.reduceToNat,
    Nat.reduceMod, Nat.shiftLeft_eq, h3m]
  exact Nat.or_lt_two_pow (n := 8) (by omega) (by omega)

mp prove readAndDecodeQuad by
  mp_vcgen
  all_goals try have := rd.inside
  all_goals try have := w.inside
  all_goals
    simp only [readAndDecodeQuad.Pre, readAndDecodeQuad.Post, b64ValExec.Pre, b64ValExec.Post,
      Window.pos, Window.end, Window.len, Window.start_lo, Window.start_hi, Slice.len, Scalar.toNat,
      Scalar.bound, id_eq, Nat.zero_add, Nat.add_zero, sizeMax_eq, UInt64.reduceToNat,
      UInt8.ofNat_toNat, and_true, true_and, reduceCtorEq, false_implies, true_implies] at *
  all_goals
    try
      first
      | exact trivial
      | exact Nat.le_refl _
      | ( exfalso
          have hl0 := (h_b64ValExec.1 _ h_b64ValExec_ok).2
          have hl1 := (h_b64ValExec_2.1 _ h_b64ValExec_ok_2).2
          try have hl2 := (h_b64ValExec_3.1 _ h_b64ValExec_ok_3).2
          try have hl3 := (h_b64ValExec_4.1 _ h_b64ValExec_ok_4).2
          first
          | exact absurd (b64_byte0_lt _ _ hl0 hl1) (by assumption)
          | exact absurd (b64_byte1_lt _ _ hl1 hl2) (by assumption)
          | exact absurd (b64_byte2_lt _ _ hl2 hl3) (by assumption))
      | omega
  all_goals
    have hlen : 4 ≤ (Window.rest rd_data rd).length := by
      rw [Window.rest_length_of_slice]
      omega
    obtain ⟨c0, c1, c2, c3, tail, hr⟩ := list_ge_four hlen
    have h0 := reader_elem_eq rd_data rd 0 (by omega)
    have h1 := reader_elem_eq rd_data rd 1 (by omega)
    have h2 := reader_elem_eq rd_data rd 2 (by omega)
    have h3 := reader_elem_eq rd_data rd 3 (by omega)
    simp only [hr, Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
  case post.b64ValExec_err =>
    exact
      ⟨c0, c1, c2, c3, tail, hr, by
        have hnone := h_b64ValExec.2 h_b64ValExec_err
        simp [decodeQuad, ← h0, hnone]⟩
  case post.b64ValExec_ok.b64ValExec_err =>
    exact
      ⟨c0, c1, c2, c3, tail, hr, by
        have hv0 := (h_b64ValExec.1 _ h_b64ValExec_ok).1
        have hnone := h_b64ValExec_2.2 h_b64ValExec_err
        simp [decodeQuad, ← h0, ← h1, hv0, hnone]⟩
  case post.b64ValExec_ok.b64ValExec_ok.b64ValExec_err =>
    exact
      ⟨c0, c1, c2, c3, tail, hr, by
        have hv0 := (h_b64ValExec.1 _ h_b64ValExec_ok).1
        have hv1 := (h_b64ValExec_2.1 _ h_b64ValExec_ok_2).1
        have hnone := h_b64ValExec_3.2 h_b64ValExec_err
        simp [decodeQuad, ← h0, ← h1, ← h2, hv0, hv1, hnone]⟩
  case post.b64ValExec_ok.b64ValExec_ok.b64ValExec_ok.b64ValExec_err =>
    exact
      ⟨c0, c1, c2, c3, tail, hr, by
        have hv0 := (h_b64ValExec.1 _ h_b64ValExec_ok).1
        have hv1 := (h_b64ValExec_2.1 _ h_b64ValExec_ok_2).1
        have hv2 := (h_b64ValExec_3.1 _ h_b64ValExec_ok_3).1
        have hnone := h_b64ValExec_4.2 h_b64ValExec_err
        simp [decodeQuad, ← h0, ← h1, ← h2, ← h3, hv0, hv1, hv2, hnone]⟩
  case
    post.b64ValExec_ok.b64ValExec_ok.b64ValExec_ok.b64ValExec_ok =>
    obtain ⟨hv0, hl0⟩ := h_b64ValExec.1 _ h_b64ValExec_ok
    obtain ⟨hv1, hl1⟩ := h_b64ValExec_2.1 _ h_b64ValExec_ok_2
    obtain ⟨hv2, hl2⟩ := h_b64ValExec_3.1 _ h_b64ValExec_ok_3
    obtain ⟨hv3, hl3⟩ := h_b64ValExec_4.1 _ h_b64ValExec_ok_4
    refine ⟨⟨?_, by omega, by omega⟩, by omega⟩
    refine
      ⟨c0, c1, c2, c3, tail,
        [UInt8.ofNat (_ * 4 + _ / 16), UInt8.ofNat ((_ % 16) * 16 + _ / 4),
          UInt8.ofNat ((_ % 4) * 64 + _)],
        hr, by
        simp only [decodeQuad, ← h0, ← h1, ← h2, ← h3, hv0, hv1, hv2, hv3,
          Option.bind_eq_bind, Option.bind_some]
        rfl, rfl, ?_, ?_⟩
    · rw [← b64_byte0 _ _ hl0 hl1, ← b64_byte1 _ _ hl1 hl2, ← b64_byte2 _ _ hl2 hl3]
      grind only [written_set, Slice.toList_toVector, List.append_assoc, List.cons_append,
        List.nil_append]
    · refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      have hdrop :
        ∀ (u : Window rd.lo rd.hi),
          u.lo = rd.lo + 4 →
            u.hi = rd.hi → Window.rest rd_data u = (Window.rest rd_data rd).drop 4 :=
        fun u hlo hhi => Window.rest_advance rd_data rd u 4 hlo hhi
      simpa [hr] using hdrop _ (by omega) (by omega)

private mp def readAndDecodeFinalQuad (rd : &mut Reader UInt8) (w : &mut Writer UInt8) requires
  rd.len = 4 ∧ w.pos + 3 ≤ w.end ensures
  (result = ok () →
      ∃ out,
        decode rd.bytes = some out ∧
          w'.bytes = w.bytes ++ out ∧
          w'.pos = w.pos + out.length ∧ w'.end = w.end ∧ rd'.bytes = []) ∧
    (result = err () → decode rd.bytes = none) :
  Result Unit Unit := do
  let c2 := rd[2]
  let c3 := rd[3]
  if c3 == padByte then
    if c2 == padByte then
      match b64ValExec rd[0] with
      | err _ =>
        return err ()
      | ok v0 =>
        match b64ValExec rd[1] with
        | err _ =>
          return err ()
        | ok v1 =>
          if (v1 &&& 15) != 0 then
            return err ()
          rd.advance 4
          w.put ((v0 <<< 2) ||| (v1 >>> 4)).toUInt8
          return ok ()
    else
      match b64ValExec rd[0] with
      | err _ =>
        return err ()
      | ok v0 =>
        match b64ValExec rd[1] with
        | err _ =>
          return err ()
        | ok v1 =>
          match b64ValExec rd[2] with
          | err _ =>
            return err ()
          | ok v2 =>
            if (v2 &&& 3) != 0 then
              return err ()
            rd.advance 4
            w.put ((v0 <<< 2) ||| (v1 >>> 4)).toUInt8
            w.put (((v1 &&& 15) <<< 4) ||| (v2 >>> 2)).toUInt8
            return ok ()
  else
    match readAndDecodeQuad (&mut rd) (&mut w) with
    | err _ =>
      return err ()
    | ok _ =>
      return ok ()

private theorem decodeFinalQuad_eq2 {c0 c1 c2 c3 : UInt8} {v0 v1 : Nat} (h2 : c2 = 61)
    (h3 : c3 = 61) (hv0 : b64Val c0 = some v0) (hv1 : b64Val c1 = some v1) (hm : v1 % 16 = 0) :
    decode [c0, c1, c2, c3] = some [UInt8.ofNat (v0 * 4 + v1 / 16)] := by
  simp [decode, decodeFinalQuad, h2, h3, hv0, hv1, hm]

private theorem decodeFinalQuad_eq3 {c0 c1 c2 c3 : UInt8} {v0 v1 v2 : Nat} (h2 : c2 ≠ 61)
    (h3 : c3 = 61) (hv0 : b64Val c0 = some v0) (hv1 : b64Val c1 = some v1)
    (hv2 : b64Val c2 = some v2) (hm : v2 % 4 = 0) :
    decode [c0, c1, c2, c3] =
      some [UInt8.ofNat (v0 * 4 + v1 / 16), UInt8.ofNat ((v1 % 16) * 16 + v2 / 4)] := by
  simp [decode, decodeFinalQuad, h2, h3, hv0, hv1, hv2, hm]

mp prove readAndDecodeFinalQuad by
  mp_vcgen
  all_goals try have := rd.inside
  all_goals try have := w.inside
  all_goals
    simp only [readAndDecodeFinalQuad.Pre, readAndDecodeFinalQuad.Post, b64ValExec.Pre,
      b64ValExec.Post, readAndDecodeQuad.Pre, readAndDecodeQuad.Post, Window.pos, Window.end,
      Window.len, Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector,
      Slice.toList_ofVector, Vector.length_toList, Scalar.toNat, Scalar.bound, id_eq, Nat.zero_add,
      Nat.add_zero, Nat.sub_zero, and_self, ↓reduceIte, sizeMax_eq, UInt64.reduceToNat,
      UInt8.ofNat_toNat, beq_iff_eq, bne_iff_ne, and_true, true_and, reduceCtorEq, false_implies,
      true_implies] at *
  all_goals
    try
      first
      | exact trivial
      | exact Nat.le_refl _
      | exact window_vec_bounds _ _ (by assumption)
      | exact window_sub_vec_bounds _ _ _ (by assumption)
      | (exact ⟨Nat.le_refl _, (congrArg List.length ‹_ = w_data.toList›)⟩)
      | ( have hb :
            ∀ {s t : Slice UInt8} (u : Window 0 s.toList.length),
              t.toList = s.toList →
                0 ≤ u.lo ∧ u.lo ≤ u.hi ∧
                  u.hi ≤ t.toList.length ∧ t.toList.length ≤ 4294967295 :=
            fun u heq => by
            have := u.inside
            simp only [sizeMax_eq] at this
            rw [heq]
            exact this
          exact hb _ (by assumption))
      | ( have hsb :
            ∀ {s t : Slice UInt8} (u : Window 0 s.toList.length) (v : Window 0 t.toList.length)
              (x : Window v.lo v.hi),
              v.lo = u.lo ∧ v.hi = u.hi →
                u.lo ≤ x.lo ∧ x.lo ≤ x.hi ∧ x.hi ≤ u.hi ∧ u.hi ≤ 4294967295 :=
            fun u v x ⟨_hlo, _hhi⟩ => by
            have := u.inside
            have := x.inside
            simp only [sizeMax_eq] at *
            omega
          exact hsb _ _ _ (by assumption))
      | ( exfalso
          have hl0 := (h_b64ValExec.1 _ h_b64ValExec_ok).2
          have hl1 := (h_b64ValExec_2.1 _ h_b64ValExec_ok_2).2
          try have hl2 := (h_b64ValExec_3.1 _ h_b64ValExec_ok_3).2
          first
          | exact absurd (b64_byte0_lt _ _ hl0 hl1) (by assumption)
          | exact absurd (b64_byte1_lt _ _ hl1 hl2) (by assumption))
      | omega
  all_goals
    have hpad : padByte = 61 := by decide
    have hlen4 : (Window.rest rd_data rd).length = 4 := by
      rw [Window.rest_length_of_slice]
      omega
    have hlist :=
      list_eq_four hlen4 (by simpa using (reader_elem_eq rd_data rd 0 (by omega)).symm)
        (reader_elem_eq rd_data rd 1 (by omega)).symm (reader_elem_eq rd_data rd 2 (by omega)).symm
        (reader_elem_eq rd_data rd 3 (by omega)).symm
  case post.then.then.b64ValExec_err =>
    rw [hlist]
    unfold decode decodeFinalQuad
    simp only [hpad, h_then, h_then_2, h_b64ValExec.2 h_b64ValExec_err, and_self, ↓reduceIte,
      Option.bind_eq_bind, Option.bind_none]
  case post.then.then.b64ValExec_ok.b64ValExec_err =>
    rw [hlist]
    unfold decode decodeFinalQuad
    simp only [hpad, h_then, h_then_2, (h_b64ValExec.1 _ h_b64ValExec_ok).1,
      h_b64ValExec_2.2 h_b64ValExec_err, and_self, ↓reduceIte, Option.bind_eq_bind,
      Option.bind_some, Option.bind_none]
  case
    post.then.then.b64ValExec_ok.b64ValExec_ok.then =>
    have hmod_ne : ∀ v : UInt64, (v &&& 15) ≠ 0 → v.toNat % 16 ≠ 0 := fun v hv heq => by
      have hm : v.toNat &&& 15 = v.toNat % 16 := Nat.and_two_pow_sub_one_eq_mod _ 4
      exact hv (UInt64.toNat_inj.mp (by simp only [UInt64.toNat_and, UInt64.reduceToNat, hm, heq]))
    rw [hlist]
    unfold decode decodeFinalQuad
    simp only [hpad, h_then, h_then_2, (h_b64ValExec.1 _ h_b64ValExec_ok).1,
      (h_b64ValExec_2.1 _ h_b64ValExec_ok_2).1, hmod_ne _ h_then_3, and_self, ↓reduceIte,
      Option.bind_eq_bind, Option.bind_some]
  case
    post.then.then.b64ValExec_ok.b64ValExec_ok.else =>
    obtain ⟨hv0, hl0⟩ := h_b64ValExec.1 _ h_b64ValExec_ok
    obtain ⟨hv1, hl1⟩ := h_b64ValExec_2.1 _ h_b64ValExec_ok_2
    have hmod_eq : ∀ v : UInt64, (v &&& 15) = 0 → v.toNat % 16 = 0 := fun v hv => by
      have hm : v.toNat &&& 15 = v.toNat % 16 := Nat.and_two_pow_sub_one_eq_mod _ 4
      have h0 : (v &&& 15).toNat = 0 := by
        rw [hv]; rfl
      simp only [UInt64.toNat_and, UInt64.reduceToNat, hm] at h0
      exact h0
    have hdec :=
      decodeFinalQuad_eq2 h_then_2 h_then hv0 hv1 (hmod_eq _ (Classical.not_not.mp h_else))
    constructor
    · refine
        ⟨_, by
          rw [hlist]; exact hdec, ?_, by
          simp; omega, by omega, Window.rest_empty rd_data _ (by omega)⟩
      rw [← b64_byte0 _ _ hl0 hl1]
      grind only [written_set, Slice.toList_toVector, List.append_assoc, List.cons_append,
        List.nil_append]
    · omega
  case post.then.else.b64ValExec_err =>
    rw [hlist]
    unfold decode decodeFinalQuad
    simp only [hpad, h_then, h_else, h_b64ValExec.2 h_b64ValExec_err, false_and, ↓reduceIte,
      Option.bind_eq_bind, Option.bind_none]
  case post.then.else.b64ValExec_ok.b64ValExec_err =>
    rw [hlist]
    unfold decode decodeFinalQuad
    simp only [hpad, h_then, h_else, (h_b64ValExec.1 _ h_b64ValExec_ok).1,
      h_b64ValExec_2.2 h_b64ValExec_err, false_and, ↓reduceIte, Option.bind_eq_bind,
      Option.bind_some, Option.bind_none]
  case post.then.else.b64ValExec_ok.b64ValExec_ok.b64ValExec_err =>
    rw [hlist]
    unfold decode decodeFinalQuad
    simp only [hpad, h_then, h_else, (h_b64ValExec.1 _ h_b64ValExec_ok).1,
      (h_b64ValExec_2.1 _ h_b64ValExec_ok_2).1, h_b64ValExec_3.2 h_b64ValExec_err, false_and,
      ↓reduceIte, Option.bind_eq_bind, Option.bind_some, Option.bind_none]
  case
    post.then.else.b64ValExec_ok.b64ValExec_ok.b64ValExec_ok.then =>
    have hmod_ne : ∀ v : UInt64, (v &&& 3) ≠ 0 → v.toNat % 4 ≠ 0 := fun v hv heq => by
      have hm : v.toNat &&& 3 = v.toNat % 4 := Nat.and_two_pow_sub_one_eq_mod _ 2
      exact hv (UInt64.toNat_inj.mp (by simp only [UInt64.toNat_and, UInt64.reduceToNat, hm, heq]))
    rw [hlist]
    unfold decode decodeFinalQuad
    simp only [hpad, h_then, h_else, (h_b64ValExec.1 _ h_b64ValExec_ok).1,
      (h_b64ValExec_2.1 _ h_b64ValExec_ok_2).1, (h_b64ValExec_3.1 _ h_b64ValExec_ok_3).1,
      hmod_ne _ h_then_2, false_and, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
  case
    post.then.else.b64ValExec_ok.b64ValExec_ok.b64ValExec_ok.else =>
    obtain ⟨hv0, hl0⟩ := h_b64ValExec.1 _ h_b64ValExec_ok
    obtain ⟨hv1, hl1⟩ := h_b64ValExec_2.1 _ h_b64ValExec_ok_2
    obtain ⟨hv2, hl2⟩ := h_b64ValExec_3.1 _ h_b64ValExec_ok_3
    have hmod_eq : ∀ v : UInt64, (v &&& 3) = 0 → v.toNat % 4 = 0 := fun v hv => by
      have hm : v.toNat &&& 3 = v.toNat % 4 := Nat.and_two_pow_sub_one_eq_mod _ 2
      have h0 : (v &&& 3).toNat = 0 := by
        rw [hv]; rfl
      simp only [UInt64.toNat_and, UInt64.reduceToNat, hm] at h0
      exact h0
    have hdec :=
      decodeFinalQuad_eq3 h_else h_then hv0 hv1 hv2 (hmod_eq _ (Classical.not_not.mp h_else_2))
    constructor
    · refine
        ⟨_, by
          rw [hlist]; exact hdec, ?_, by
          simp; omega, by omega, Window.rest_empty rd_data _ (by omega)⟩
      rw [← b64_byte0 _ _ hl0 hl1, ← b64_byte1 _ _ hl1 hl2]
      grind only [written_set, Slice.toList_toVector, List.append_assoc, List.cons_append,
        List.nil_append]
    · omega
  case post.else.err =>
    obtain ⟨c0, c1, c2, c3, tail, heq, hn⟩ := h_readAndDecodeQuad.1.2.1 h_err
    have hrest_eq :
      ∀ {s : Slice UInt8} {u : Window 0 s.toList.length},
        s.toList = rd_data.toList →
          u.lo = rd.lo ∧ u.hi = rd.hi → Window.rest s u = Window.rest rd_data rd :=
      fun hs ⟨hlo, hhi⟩ => by simp only [Window.rest, hs, hlo, hhi]
    rw [hrest_eq (by assumption) (by assumption)] at heq
    rw [heq] at hlist
    injection hlist with _ hrest
    injection hrest with _ hrest
    injection hrest with _ hrest
    injection hrest with hc3 hnil
    constructor
    · rw [heq, hnil]
      unfold decode decodeFinalQuad
      rw [hpad, hc3]
      simp only [h_else, and_false, ↓reduceIte]
      rw [← hc3]
      exact hn
    · omega
  case
    post.else.ok =>
    obtain ⟨c0, c1, c2, c3, tail, out, heq, hqd, hlen, hwb, hwp, hwe, hrb⟩ :=
      h_readAndDecodeQuad.1.1 h_ok
    have hrest_eq :
      ∀ {s : Slice UInt8} {u : Window 0 s.toList.length},
        s.toList = rd_data.toList →
          u.lo = rd.lo ∧ u.hi = rd.hi → Window.rest s u = Window.rest rd_data rd :=
      fun hs ⟨hlo, hhi⟩ => by simp only [Window.rest, hs, hlo, hhi]
    rw [hrest_eq (by assumption) (by assumption)] at heq
    rw [heq] at hlist
    injection hlist with _ hrest
    injection hrest with _ hrest
    injection hrest with _ hrest
    injection hrest with hc3 hnil
    constructor
    · refine ⟨out, ?_, ?_, by omega, by omega, ?_⟩
      · rw [heq, hnil]
        unfold decode decodeFinalQuad
        rw [hpad, hc3]
        simp only [h_else, and_false, ↓reduceIte]
        rw [← hc3]
        exact hqd
      · simp_all only [written]
      · exact Window.rest_empty rd_data _ (by omega)
    · omega

-- Strictly decode RFC 4648 Base64 bytes from `r` into `w`.
public mp def decodeBase64 (r : &mut Reader UInt8) (w : &mut Writer UInt8) requires
  w.pos + (r.len / 4) * 3 ≤ w.end ensures
  (result = ok () →
      ∃ out,
        decode r.bytes = some out ∧
          w'.bytes = w.bytes ++ out ∧
          w'.pos = w.pos + out.length ∧ w'.end = w.end ∧ r'.bytes = []) ∧
    (result = err () → decode r.bytes = none) :
  Result Unit Unit := do
  if r.len == 0 then
    return ok ()
  if r.len % 4 != 0 then
    return err ()
  let fullQuads := r.len / 4 - 1
  let mut failed : Bool := false
  for _ in 0...<min fullQuads sizeMax
      invariant pref _ =>
      r'.end = r.end ∧
        w'.end = w.end ∧
        (if failed' then decode r.bytes = none
        else
          r'.lo = r.lo + 4 * min pref.length (r.len / 4 - 1) ∧
            w'.pos = w.pos + 3 * min pref.length (r.len / 4 - 1) ∧
            ∀ out,
              decode r'.bytes = some out →
                ∃ head,
                  head.length = 3 * min pref.length (r.len / 4 - 1) ∧
                    decode r.bytes = some (head ++ out) ∧ w'.bytes = w.bytes ++ head) do
    if failed then
      break
    match readAndDecodeQuad (&mut r) (&mut w) with
    | err _ =>
      failed := true
      break
    | ok _ =>
      let _ := 0
  if failed then
    return err ()
  match readAndDecodeFinalQuad (&mut r) (&mut w) with
  | err _ =>
    return err ()
  | ok _ =>
    return ok ()

mp prove decodeBase64 by
  mp_vcgen
  all_goals try have := r.inside
  all_goals try have := w.inside
  all_goals
    try
      have hwbnd : ∀ (u : Window 0 w_data.toList.length), u.hi ≤ 4294967295 := fun u => by
        have := u.inside
        simp only [sizeMax_eq] at this
        omega
  all_goals try have hsp := Range.split_usize hsplit
  all_goals
    simp only [decodeBase64.Pre, decodeBase64.Post, readAndDecodeQuad.Pre, readAndDecodeQuad.Post,
      readAndDecodeFinalQuad.Pre, readAndDecodeFinalQuad.Post, Window.pos, Window.end, Window.len,
      Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector, Slice.toList_ofVector,
      Vector.length_toList, Scalar.toNat, id_eq, range_usize_length, List.length_append,
      List.length_singleton, List.length_nil, Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self,
      ↓reduceIte, sizeMax_eq, beq_iff_eq, bne_iff_ne, and_true, true_and, reduceCtorEq,
      false_implies, true_implies, not_false_eq_true, not_true_eq_false] at *
  all_goals
    try
      first
      | exact trivial
      | exact Nat.le_refl _
      | exact hwbnd _
      | exact window_vec_bounds _ _ (by assumption)
      | exact window_sub_vec_bounds _ _ _ (by assumption)
      |
        (exact
            ⟨Nat.le_refl _,
              (congrArg List.length ‹_ = w_data'.toList›).trans (Vector.length_toList)⟩)
      | (exact (congrArg List.length ‹_ = w_data'.toList›).trans (Vector.length_toList))
      | ( obtain ⟨_, _, hinv'⟩ := hinv
          have hcur_eq : cur = pref.length := hsp.1
          have hlt : pref.length < (r.hi - r.lo) / 4 - 1 := by
            have hf : decide ((r.hi - r.lo) / 4 - 1 ≤ cur) = false := by
              cases h : decide ((r.hi - r.lo) / 4 - 1 ≤ cur) <;> simp_all <;> try omega
            have := of_decide_eq_false hf
            omega
          have hff : ¬failed' = true := by assumption
          rw [if_neg hff] at hinv'
          rw [Nat.min_eq_left (by omega)] at hinv'
          have hri := r'.inside
          have hxlen :
            ∀ {s : Slice UInt8},
              s.toList = r_data.toList → s.toList.length = r_data.toList.length :=
            fun h => congrArg List.length h
          first
          | (have := hxlen (by assumption); exact ⟨by omega, by omega, by omega, by omega⟩)
          | ( have h_sub_eq :
                ∀ {a b : Nat} {u : Window a b} {hi : Nat},
                  u.hi = hi → a ≤ u.lo ∧ u.lo ≤ u.hi ∧ u.hi ≤ b :=
                fun {_ _ u _} _ => ⟨u.inside.1, u.inside.2.1, u.inside.2.2.1⟩
              have hrb := h_sub_eq h_readAndDecodeQuad.1.2.2.1
              exact ⟨by omega, by omega, by omega, by omega⟩)
          | ( have h_sub_eq :
                ∀ {a b : Nat} {u : Window a b} {hi : Nat},
                  u.hi = hi → a ≤ u.lo ∧ u.lo ≤ u.hi ∧ u.hi ≤ b :=
                fun {_ _ u _} _ => ⟨u.inside.1, u.inside.2.1, u.inside.2.2.1⟩
              have hwb := h_sub_eq h_readAndDecodeQuad.2
              exact ⟨by omega, by omega, by omega, hwbnd _⟩)
          | omega)
      | ( obtain ⟨_, _, hinv'⟩ := hinv
          have hff : ¬failed' = true := by assumption
          rw [if_neg hff] at hinv'
          have hm1 : min 4294967295 ((r.hi - r.lo) / 4 - 1) = (r.hi - r.lo) / 4 - 1 :=
            Nat.min_eq_right (by omega)
          rw [hm1] at hinv'
          have hri := r'.inside
          have hxlen :
            ∀ {s : Slice UInt8},
              s.toList = r_data.toList → s.toList.length = r_data.toList.length :=
            fun h => congrArg List.length h
          first
          | (have := hxlen (by assumption); exact ⟨by omega, by omega, by omega, by omega⟩)
          | ( have h_sub_fn :
                ∀ {P : Prop} {s : Slice UInt8} {a b : Nat} {u : Window a b}
                  {R S T U : List UInt8 → Prop},
                  (P → ∃ out, R out ∧ S out ∧ T out ∧ U out ∧ Window.rest s u = []) →
                    a ≤ u.lo ∧ u.lo ≤ u.hi ∧ u.hi ≤ b :=
                fun {_ _ _ _ u _ _ _ _} _ => ⟨u.inside.1, u.inside.2.1, u.inside.2.2.1⟩
              have hrb := h_sub_fn h_readAndDecodeFinalQuad.1.1
              exact ⟨by omega, by omega, by omega, by omega⟩)
          | ( have h_sub_eq :
                ∀ {a b : Nat} {u : Window a b} {hi : Nat},
                  u.hi = hi → a ≤ u.lo ∧ u.lo ≤ u.hi ∧ u.hi ≤ b :=
                fun {_ _ u _} _ => ⟨u.inside.1, u.inside.2.1, u.inside.2.2.1⟩
              have hwb := h_sub_eq h_readAndDecodeFinalQuad.2
              exact ⟨by omega, by omega, by omega, hwbnd _⟩)
          | omega)
      | omega
  case post.then =>
    refine
      ⟨[], by simp [Window.rest_empty r_data r (by omega), decode], by simp, by simp,
        Window.rest_empty r_data r (by omega)⟩
  case post.else.then =>
    exact
      Classical.byContradiction fun hne => by
        cases hd : decode (Window.rest r_data r) with
        | none => exact hne hd
        | some out =>
          have hb := (decode_bounds hd).1
          rw [Window.rest_length_of_slice] at hb
          omega
  case loop_entry =>
    exact ⟨by omega, by omega, fun out hd => ⟨[], by simp, by simpa using hd, by simp⟩⟩
  case loop_step.else.else.then =>
    obtain ⟨hre, hwe, hinv'⟩ := hinv
    cases failed' with
    | true => exact ⟨hre, hwe, hinv'⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hinv' ⊢
      obtain ⟨hrl, hwp, hinv_dec⟩ := hinv'
      have hm0 : min pref.length ((r.hi - r.lo) / 4 - 1) = (r.hi - r.lo) / 4 - 1 := by
        have hge : (r.hi - r.lo) / 4 - 1 ≤ pref.length := by
          have ht : (r.hi - r.lo) / 4 - 1 ≤ cur :=
            of_decide_eq_true
              (by cases h : decide ((r.hi - r.lo) / 4 - 1 ≤ cur) <;> simp_all <;> omega)
          omega
        exact Nat.min_eq_right hge
      have hm1 : min 4294967295 ((r.hi - r.lo) / 4 - 1) = (r.hi - r.lo) / 4 - 1 :=
        Nat.min_eq_right (by omega)
      rw [hm0] at hrl hwp hinv_dec
      rw [hm1]
      exact ⟨hre, hwe, hrl, hwp, hinv_dec⟩
  case loop_step.else.else.else.then =>
    obtain ⟨hre, hwe, hinv'⟩ := hinv
    have hft : failed' = true := by simpa using h_then
    rw [if_pos hft] at hinv' ⊢
    exact ⟨hre, hwe, hinv'⟩
  case loop_step.else.else.else.else.err =>
    obtain ⟨hre, hwe, hinv'⟩ := hinv
    have hff : ¬failed' = true := by simpa using h_else_4
    rw [if_neg hff] at hinv'
    have hlt : pref.length < (r.hi - r.lo) / 4 - 1 := by
      have hf : decide ((r.hi - r.lo) / 4 - 1 ≤ cur) = false := by
        cases h : decide ((r.hi - r.lo) / 4 - 1 ≤ cur) <;> simp_all <;> omega
      have := of_decide_eq_false hf
      omega
    have hm0 : min pref.length ((r.hi - r.lo) / 4 - 1) = pref.length := Nat.min_eq_left (by omega)
    obtain ⟨hrl, hwp, _⟩ := hinv'
    rw [hm0] at hrl hwp
    obtain ⟨c0, c1, c2, c3, tail, heq, hnone⟩ := h_readAndDecodeQuad.1.2.1 h_err
    have hre_step := h_readAndDecodeQuad.1.2.2.1
    have hwe_step := h_readAndDecodeQuad.1.2.2.2
    have hrest_eq :
      ∀ {s : Slice UInt8} {u : Window 0 s.toList.length} {v : Window r.lo r.hi},
        s.toList = r_data.toList →
          u.lo = v.lo ∧ u.hi = v.hi → Window.rest s u = Window.rest r_data v :=
      fun hs ⟨hlo, hhi⟩ => by simp only [Window.rest, hs, hlo, hhi]
    rw [hrest_eq (by assumption) (by assumption)] at heq
    have hlen : 5 ≤ (Window.rest r_data r').length := by
      have hv := r'.inside
      simp only [Window.rest, List.length_take, List.length_drop]
      omega
    have htail_none : decode (Window.rest r_data r') = none := by
      rw [heq] at hlen ⊢
      cases tail with
      | nil => simp at hlen
      | cons _ _ => simp [decode, hnone]
    refine ⟨by omega, by omega, Classical.byContradiction fun hsome => ?_⟩
    cases htot : decode (Window.rest r_data r) with
    | none => exact hsome htot
    | some
      out =>
      have hdrop : (Window.rest r_data r).drop (4 * pref.length) = Window.rest r_data r' :=
        (Window.rest_advance r_data r r' (4 * pref.length) (by omega) (by omega)).symm
      exact decode_drop_4k_none pref.length (Window.rest r_data r) out (by rwa [hdrop]) htot
  case loop_step.else.else.else.else.ok =>
    obtain ⟨hre, hwe, hinv'⟩ := hinv
    have hff : ¬failed' = true := by simpa using h_else_4
    rw [if_neg hff] at hinv'
    have hlt : pref.length < (r.hi - r.lo) / 4 - 1 := by
      have hf : decide ((r.hi - r.lo) / 4 - 1 ≤ cur) = false := by
        cases h : decide ((r.hi - r.lo) / 4 - 1 ≤ cur) <;> simp_all <;> omega
      have := of_decide_eq_false hf
      omega
    have hm0 : min pref.length ((r.hi - r.lo) / 4 - 1) = pref.length := Nat.min_eq_left (by omega)
    have hm1 : min (pref.length + 1) ((r.hi - r.lo) / 4 - 1) = pref.length + 1 :=
      Nat.min_eq_left (by omega)
    obtain ⟨hrl, hwp, hinv_dec⟩ := hinv'
    rw [hm0] at hrl hwp hinv_dec
    rw [hm1]
    obtain
      ⟨c0, c1, c2, c3, tail, headStep, heq, hqd, hlenStep, hwbStep, hwpStep, hweStep, hrlStep,
        hreStep, hrbStep⟩ :=
      h_readAndDecodeQuad.1.1 h_ok
    have hrest_eq :
      ∀ {s : Slice UInt8} {u : Window 0 s.toList.length} {v : Window r.lo r.hi},
        s.toList = r_data.toList →
          u.lo = v.lo ∧ u.hi = v.hi → Window.rest s u = Window.rest r_data v :=
      fun hs ⟨hlo, hhi⟩ => by simp only [Window.rest, hs, hlo, hhi]
    rw [hrest_eq (by assumption) (by assumption)] at heq
    rw [if_neg hff]
    refine ⟨by omega, by omega, by omega, by omega, fun out hdOut => ?_⟩
    have hlen : 5 ≤ (Window.rest r_data r').length := by
      have hv := r'.inside
      simp only [Window.rest, List.length_take, List.length_drop]
      omega
    have hdec_cur : decode (Window.rest r_data r') = some (headStep ++ out) := by
      rw [heq] at hlen ⊢
      cases htl : tail with
      | nil => simp [htl] at hlen
      | cons d
        tl =>
        have hrb_eq :
          ∀ {s : Slice UInt8} {a b : Nat} {u : Window a b} {v : Window r.lo r.hi},
            s.toList = r_data.toList →
              v.lo = u.lo ∧ v.hi = u.hi →
              Window.rest s u = List.take (v.hi - v.lo) (List.drop v.lo r_data.toList) :=
          fun hs ⟨hlo, hhi⟩ => by simp only [Window.rest, hs, hlo, hhi]
        rw [← hrb_eq (by assumption) (by assumption), hrbStep, htl] at hdOut
        simp [decode, hqd, hdOut]
    obtain ⟨prevHead, hprevLen, htot, hprevW⟩ := hinv_dec (headStep ++ out) hdec_cur
    exact
      ⟨prevHead ++ headStep, by
        simp [hprevLen, hlenStep]; omega, by simpa [List.append_assoc] using htot, by
        simp_all [List.append_assoc]⟩
  case loop_exit.else.else.then => exact ⟨by simpa [h_then] using hinv.2.2, hinv.2.1⟩
  case loop_exit.else.else.else.ok =>
    obtain ⟨_, hwe, hinv'⟩ := hinv
    have hff : ¬failed' = true := by simpa using h_else_3
    rw [if_neg hff] at hinv'
    obtain ⟨hrl, hwp, hinv_dec⟩ := hinv'
    have hm1 : min 4294967295 ((r.hi - r.lo) / 4 - 1) = (r.hi - r.lo) / 4 - 1 :=
      Nat.min_eq_right (by omega)
    rw [hm1] at hrl hwp hinv_dec
    obtain ⟨tailOut, hdt, hwt, hwpt, hwet, hrbt⟩ := h_readAndDecodeFinalQuad.1.1 h_ok
    have hrest_eq :
      ∀ {s : Slice UInt8} {u : Window 0 s.toList.length} {v : Window r.lo r.hi},
        s.toList = r_data.toList →
          u.lo = v.lo ∧ u.hi = v.hi → Window.rest s u = Window.rest r_data v :=
      fun hs ⟨hlo, hhi⟩ => by simp only [Window.rest, hs, hlo, hhi]
    rw [hrest_eq (by assumption) (by assumption)] at hdt
    obtain ⟨head, hheadLen, htot, hwh⟩ := hinv_dec tailOut hdt
    constructor
    · exact
        ⟨head ++ tailOut, htot, by simp_all [List.append_assoc], by
          simp [hheadLen]; omega, by omega, by simp_all [Window.rest]⟩
    · omega
  case loop_exit.else.else.else.err =>
    obtain ⟨_, hwe, hinv'⟩ := hinv
    have hff : ¬failed' = true := by simpa using h_else_3
    rw [if_neg hff] at hinv'
    obtain ⟨hrl, hwp, _⟩ := hinv'
    have hm1 : min 4294967295 ((r.hi - r.lo) / 4 - 1) = (r.hi - r.lo) / 4 - 1 :=
      Nat.min_eq_right (by omega)
    rw [hm1] at hrl hwp
    have hnone := h_readAndDecodeFinalQuad.1.2 h_err
    have hrest_eq :
      ∀ {s : Slice UInt8} {u : Window 0 s.toList.length} {v : Window r.lo r.hi},
        s.toList = r_data.toList →
          u.lo = v.lo ∧ u.hi = v.hi → Window.rest s u = Window.rest r_data v :=
      fun hs ⟨hlo, hhi⟩ => by simp only [Window.rest, hs, hlo, hhi]
    rw [hrest_eq (by assumption) (by assumption)] at hnone
    have hdrop :
      (Window.rest r_data r).drop (4 * ((r.hi - r.lo) / 4 - 1)) = Window.rest r_data r' :=
      (Window.rest_advance r_data r r' (4 * ((r.hi - r.lo) / 4 - 1)) (by omega) (by omega)).symm
    constructor
    · exact
        Classical.byContradiction fun hsome => by
          cases htot : decode (Window.rest r_data r) with
          | none => exact hsome htot
          | some out =>
            exact
              decode_drop_4k_none ((r.hi - r.lo) / 4 - 1) (Window.rest r_data r) out
                (by rwa [hdrop]) htot
    · omega

end Millipede.Examples.Ssh.Base64

mp unit
