module

public import Millipede.Examples.Crypto.Blake2s
public import Millipede.Examples.Crypto.Rfc7693
import Millipede.Examples.Crypto.AeadFacts

/-!
# HMAC-BLAKE2s and the key derivation of WireGuard

This module computes HMAC of RFC 2104 over BLAKE2s and the key derivation that WireGuard's
handshake builds on it, in constant-time mode. A key of HMAC is 32 bytes, the size of every
chaining key and hash of WireGuard, and it is padded with zeros to a block of 64 bytes. The
functions are generic over a label of secrecy like those of `Examples/Crypto/Blake2s.lean`, so a chaining
key derived from a secret stays secret and a public input flows in where a secret one may.

Every variable-length input is passed as a slice `&[Labeled ℓ UInt8]`, whose length is public
even when the slice views an array of secret bytes.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Blake2s

open Millipede Millipede.Examples.Ct Millipede.Examples.Rfc8439

variable {ℓ : Secrecy}

/-- The byte that pads HMAC's inner key, `ipad` of RFC 2104. -/
public abbrev ipad : UInt8 := 0x36

/-- The byte that pads HMAC's outer key, `opad` of RFC 2104. -/
public abbrev opad : UInt8 := 0x5c

/-- Every `usize` range `lo...<hi` has length `hi - lo` when `lo ≤ hi`. -/
private theorem length_range_sub (lo hi : Nat) :
    ({ lo := lo, hi := hi } : Range usize).toList.length = hi - lo := by
  simp [Range.toList]

/-- A prefix slice of a vector has `.toList` equal to `List.take len v.toList`. -/
private theorem span_slice_eq {n : Nat} {v : Vector UInt8 n} {len : Nat} (_ : len ≤ n)
    {s : Slice UInt8}
    (hs : if True ∧ len - 0 = n then s.toList = v.toList
          else s.toList = List.take (len - 0) (List.drop 0 v.toList)) :
    s.toList = List.take len v.toList := by
  simp only [Nat.sub_zero, List.drop_zero, true_and] at hs
  split at hs
  · next heq => rw [hs, heq, List.take_of_length_le (by simp)]
  · exact hs

/-- A full-list slice hypothesis gives `s.toList = l`. -/
private theorem full_slice_eq {α : Type} {l : List α} {s : Slice α}
    (hs : if True ∧ True then s.toList = l else s.toList = List.take l.length (List.drop 0 l)) :
    s.toList = l := by
  simpa using hs

/-- Every element of a slice's vector equals the element of its list. -/
private theorem slice_toVector_getElem {α : Type} (s : Slice α) (i : Nat) (_ : i < s.len) :
    s.toVector[i] = s.toList[i] :=
  rfl

/-- An 8-word state from `hashInto` with `hashParam` serialized by `putHash` is `Rfc7693.hash`. -/
private theorem blocks_hashParam_eq_hash (d : List Nat) (h : Vector UInt64 8)
    (out : Vector UInt8 32)
    (hh : nats h = Rfc7693.blocks d.length (max 1 ((d.length + 63) / 64)) 0 d
      ((word Rfc7693.iv 0 ^^^ hashParam.toNat) :: Rfc7693.iv.drop 1))
    (ho : out.toList.map UInt8.toNat = Rfc8439.serialize (nats h)) :
    out.toList.map UInt8.toNat = Rfc7693.hash d := by
  have htake : out.toList.map UInt8.toNat = (out.toList.map UInt8.toNat).take 32 :=
    (List.take_of_length_le (by simp only [List.length_map, Vector.length_toList,
      Nat.le_refl])).symm
  rw [htake, ho, hh]
  have hinit : word Rfc7693.iv 0 ^^^ hashParam.toNat =
      word Rfc7693.iv 0 ^^^ 16842752 ^^^ 32 := by decide
  simp [Rfc7693.hash, Rfc7693.blake2s, Rfc7693.initState, hinit]

-- HMAC-BLAKE2s under `key` of the message that is `msg` followed by `tail`, 32 bytes into `out`:
-- the hash of the key padded with `opad` and the inner hash, which is the hash of the key padded
-- with `ipad` and the message.
set_option mp.autoProve false in
mp def hmacInto (key : &Arr (Labeled ℓ UInt8) hashLen) (msg : &[Labeled ℓ UInt8])
    (tail : &[Labeled ℓ UInt8]) (out : &mut Arr (Labeled ℓ UInt8) hashLen)
    requires msg.len ≤ blockLen ∧ tail.len ≤ maxLen
    ensures out'.toList.map UInt8.toNat =
      Rfc7693.hmac (key.toList.map UInt8.toNat) ((msg.toList ++ tail.toList).map UInt8.toNat) :
    Unit := do
  -- the inner hash: the padded key's block, then the message
  let mut head : Arr (Labeled ℓ UInt8) headCap := .replicate _ 0
  for i in 0...<hashLen invariant pref _ => ∀ j, j < hashLen →
      j < pref.length → head'[j]! = key[j]! ^^^ ipad do
    head[i] := key[i] ^^^ ipad
  for i in hashLen...<blockLen invariant pref _ => ∀ j, j < blockLen →
      j < hashLen + pref.length → head'[j]! = if j < hashLen then key[j]! ^^^ ipad else ipad do
    head[i] := ipad
  for i in 0...<min msg.len blockLen invariant pref _ =>
      ∀ j, j < blockLen + min pref.length msg.len →
        head'[j]! = if j < blockLen then (if j < hashLen then key[j]! ^^^ ipad else ipad)
          else msg[j - blockLen]! do
    head[blockLen + i] := msg[i]
  let mut st : Arr (Labeled ℓ UInt64) 8 := .replicate _ 0
  hashInto hashParam (&head[0...<blockLen + msg.len]) tail (&mut st)
  let mut inner : Arr (Labeled ℓ UInt8) hashLen := .replicate _ 0
  putHash (&st) (&mut inner)
  -- the outer hash: the padded key's block, then the inner hash
  for i in 0...<hashLen invariant pref _ =>
      (∀ j, j < hashLen → j < pref.length → head'[j]! = key[j]! ^^^ opad) ∧
      (∀ j, j < hashLen → j < pref.length → head'[blockLen + j]! = inner[j]!) do
    head[i] := key[i] ^^^ opad
    head[blockLen + i] := inner[i]
  for i in hashLen...<blockLen invariant pref _ =>
      (∀ j, j < blockLen → j < hashLen + pref.length →
        head'[j]! = if j < hashLen then key[j]! ^^^ opad else opad) ∧
      (∀ j, j < hashLen → head'[blockLen + j]! = inner[j]!) do
    head[i] := opad
  let none : Arr UInt8 1 := #v[0]
  hashInto hashParam (&head[0...<blockLen + hashLen]) (&none[0...<0]) (&mut st)
  putHash (&st) (&mut out)

mp prove hmacInto by
  mp_vcgen
  all_goals try (
    have := msg.bounded; have := tail.bounded
    try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
    try have := Range.split_eq ‹_ = _ ++ _ :: _›
    simp_all [hmacInto.Pre, hashInto.Pre, putHash.Pre, Slice.len, sizeMax,
      Scalar.toNat_usize] <;> omega)
  mp_case pre =>
    have := msg.bounded; have := tail.bounded
    simp only [hmacInto.Pre, hashInto.Pre, Slice.len, sizeMax, Scalar.toNat_usize] at *
    have h1 := span_slice_eq (by omega : 64 + msg.toList.length ≤ 128)
      ‹if True ∧ 64 + msg.toList.length - 0 = 128 then _ else _›
    have h2 := full_slice_eq ‹if True ∧ True then _ = Vector.toList tail.toVector else _›
    rw [h1, h2]
    simp only [List.length_take, Vector.length_toList, Slice.toList_toVector]
    omega
  mp_case loop_entry.i =>
    first
      | ((try simp only [List.length_nil] at *); exact absurd ‹_ < 0› (Nat.not_lt_zero _))
      | ((try simp only [List.length_nil, Nat.zero_min, Nat.add_zero,
           length_range_sub] at *)
         rw [if_pos (by omega)]
         exact hinv _ (by omega) (by omega))
      | exact ⟨fun _ _ h => absurd h (by simp only [List.length_nil]; exact Nat.not_lt_zero _),
          fun _ _ h => absurd h (by simp only [List.length_nil]; exact Nat.not_lt_zero _)⟩
      | ((try simp only [length_range_usize] at hinv)
         refine ⟨fun j _ hl => ?_, fun j hj => ?_⟩
         · simp only [List.length_nil, Nat.add_zero] at hl
           rw [if_pos (by omega)]; exact hinv.1 j hl (by omega)
         · exact hinv.2 j hj (by omega))
  mp_case loop_step.i =>
    first
      | (obtain ⟨rfl, hsp⟩ := Range.split_usize (n := 32) hsplit
         obtain ⟨h1, h2⟩ := hinv
         refine ⟨fun j hj hl => ?_, fun j hj hl => ?_⟩
         · simp only [List.length_append, List.length_singleton] at hl
           rw [getElem!_pos _ j (by omega), Vector.getElem_set, if_neg (by omega),
             Vector.getElem_set]
           split
           · subst_vars; rw [getElem!_pos key _ (by omega)]; try rfl
           · rw [← getElem!_pos _ j (by omega)]; exact h1 j hj (by omega)
         · simp only [List.length_append, List.length_singleton] at hl
           rw [getElem!_pos _ (64 + j) (by omega), Vector.getElem_set]
           split
           · have hjp : j = pref.length := by omega
             subst hjp
             rw [getElem!_pos _ _ (by omega)]
             try rfl
           · rw [Vector.getElem_set, if_neg (by omega), ← getElem!_pos _ (64 + j) (by omega)]
             exact h2 j hj (by omega))
      | (obtain ⟨hi_eq, hsp⟩ := Range.split_eq (r := ({ lo := 32, hi := 64 } : Range usize)) hsplit
         simp only [Scalar.toNat_usize] at hi_eq hsp
         subst hi_eq
         obtain ⟨h1, h2⟩ := hinv
         refine ⟨fun j hj hl => ?_, fun j hj => ?_⟩
         · simp only [List.length_append, List.length_singleton] at hl
           rw [getElem!_pos _ j (by omega), Vector.getElem_set]
           split
           · rw [if_neg (by omega)]; try rfl
           · rw [← getElem!_pos _ j (by omega)]; exact h1 j hj (by omega)
         · rw [getElem!_pos _ (64 + j) (by omega), Vector.getElem_set, if_neg (by omega),
             ← getElem!_pos _ (64 + j) (by omega)]
           exact h2 j hj)
      | (obtain ⟨rfl, hsp⟩ := Range.split_usize (n := 32) hsplit
         intro j hj hl
         simp only [List.length_append, List.length_singleton] at hl
         rw [getElem!_pos _ j (by omega), Vector.getElem_set]
         split
         · subst_vars; rw [getElem!_pos key _ (by omega)]; try rfl
         · rw [← getElem!_pos _ j (by omega)]; exact hinv j hj (by omega))
      | (obtain ⟨hi_eq, hsp⟩ := Range.split_eq (r := ({ lo := 32, hi := 64 } : Range usize)) hsplit
         simp only [Scalar.toNat_usize] at hi_eq hsp
         subst hi_eq
         intro j hj hl
         simp only [List.length_append, List.length_singleton] at hl
         rw [getElem!_pos _ j (by omega), Vector.getElem_set]
         split
         · rw [if_neg (by omega)]; try rfl
         · rw [← getElem!_pos _ j (by omega)]; exact hinv j hj (by omega))
      | (obtain ⟨rfl, hsp⟩ := Range.split_usize (n := 64) hsplit
         simp only [decide_eq_true_eq] at *
         intro j hj
         first
           | (simp only [length_range_usize] at hj
              rw [Nat.min_eq_right (by omega)] at hj
              exact hinv j (by rw [Nat.min_eq_right (by omega)]; exact hj))
           | (simp only [List.length_append, List.length_singleton] at hj
              rw [Nat.min_eq_left (by omega)] at hj
              rw [getElem!_pos _ j (by omega), Vector.getElem_set]
              split
              · subst_vars
                rw [if_neg (by omega), show 64 + pref.length - 64 = pref.length by omega,
                  getElem!_pos msg pref.length (by simp only [Slice.len]; omega)]
                simp only [Nat.zero_add]
                exact slice_toVector_getElem msg pref.length (by simp only [Slice.len]; omega)
              · rw [← getElem!_pos _ j (by omega)]
                exact hinv j (by rw [Nat.min_eq_left (by omega)]; omega)))
  mp_case loop_exit.i =>
    simp only [hmacInto.Post, hashInto.Post, putHash.Post, Slice.toList_toVector,
      length_range_sub] at *
    have hmsg_le : msg.toList.length ≤ 64 := by
      simp only [hmacInto.Pre, Slice.len] at h_pre; exact h_pre.1
    obtain ⟨-, hhash_inner⟩ := h_hashInto (by decide)
    have hinner := blocks_hashParam_eq_hash _ _ _ hhash_inner h_putHash
    obtain ⟨-, hhash_outer⟩ := h_hashInto_2 (by decide)
    have houter := blocks_hashParam_eq_hash _ _ _ hhash_outer h_putHash_2
    have hinv_in := ‹∀ j, j < 64 + min (64 - 0) msg.toList.length → _›
    have hx_in := span_slice_eq (by omega : 64 + msg.toList.length ≤ 128)
      ‹if True ∧ 64 + msg.toList.length - 0 = 128 then _ else _›
    have hx_tail := full_slice_eq ‹if True ∧ True then _ = tail.toList else _›
    have hx_out := span_slice_eq (by decide : 96 ≤ 128) ‹if True ∧ 96 - 0 = 128 then _ else _›
    have hx_nil := span_slice_eq (by decide : 0 ≤ 1) ‹if True ∧ 0 - 0 = 1 then _ else _›
    have hpad_in : ∀ (v : Vector UInt8 128),
        (∀ j, j < 64 + min (64 - 0) msg.toList.length →
          v[j]! = if j < 64 then if j < 32 then key[j]! ^^^ ipad else ipad
            else msg[j - 64]!) →
        (List.take (64 + msg.toList.length) v.toList).map UInt8.toNat =
          (key.toList.map UInt8.toNat ++ List.replicate 32 0).map (· ^^^ 0x36) ++
            msg.toList.map UInt8.toNat := by
      intro v hv
      apply List.ext_getElem
        (by simp only [List.length_map, List.length_take, Vector.length_toList,
          List.length_append, List.length_replicate]; omega)
      intro j hj1 _
      simp only [List.length_map, List.length_take, Vector.length_toList,
        Nat.min_eq_left (by omega : 64 + msg.toList.length ≤ 128)] at hj1
      rw [List.getElem_map, List.getElem_take, Vector.getElem_toList, ← getElem!_pos _ j (by omega),
        hv j (by simp only [Nat.sub_zero, Nat.min_eq_right hmsg_le]; exact hj1)]
      by_cases hj64 : j < 64
      · rw [if_pos hj64, List.getElem_append_left (by simp; omega), List.getElem_map]
        by_cases hj32 : j < 32
        · rw [if_pos hj32, List.getElem_append_left (by simp; omega), List.getElem_map,
            getElem!_pos key j hj32]
          simp [ipad, UInt8.toNat_xor]
        · rw [if_neg hj32, List.getElem_append_right (by simp; omega), List.getElem_replicate]
          decide
      · rw [if_neg hj64, List.getElem_append_right (by simp; omega), List.getElem_map,
          getElem!_pos msg (j - 64) (by simp only [Slice.len]; omega)]
        simp only [Slice.getElem_eq, List.length_map, List.length_append, List.length_replicate,
          Vector.length_toList]
    have hpad_out : ∀ (v : Vector UInt8 128) (inn : Vector UInt8 32),
        (∀ j, j < 64 → j < 32 + (64 - 32) → v[j]! = if j < 32 then key[j]! ^^^ opad else opad) →
        (∀ j, j < 32 → v[64 + j]! = inn[j]!) →
        (List.take 96 v.toList).map UInt8.toNat =
          (key.toList.map UInt8.toNat ++ List.replicate 32 0).map (· ^^^ 0x5c) ++
            inn.toList.map UInt8.toNat := by
      intro v inn hv1 hv2
      apply List.ext_getElem
        (by simp only [List.length_map, List.length_take, Vector.length_toList,
          List.length_append, List.length_replicate]; omega)
      intro j hj1 _
      simp only [List.length_map, List.length_take, Vector.length_toList,
        Nat.min_eq_left (by decide : 96 ≤ 128)] at hj1
      rw [List.getElem_map, List.getElem_take, Vector.getElem_toList, ← getElem!_pos _ j (by omega)]
      by_cases hj64 : j < 64
      · rw [hv1 j hj64 (by omega), List.getElem_append_left (by simp; omega), List.getElem_map]
        by_cases hj32 : j < 32
        · rw [if_pos hj32, List.getElem_append_left (by simp; omega), List.getElem_map,
            getElem!_pos key j hj32]
          simp [opad, UInt8.toNat_xor]
        · rw [if_neg hj32, List.getElem_append_right (by simp; omega), List.getElem_replicate]
          decide
      · have hge := hv2 (j - 64) (by omega)
        rw [Nat.add_sub_cancel' (by omega : 64 ≤ j)] at hge
        rw [hge, List.getElem_append_right (by simp; omega), List.getElem_map,
          getElem!_pos inn (j - 64) (by omega)]
        simp
    have hkey_in := hpad_in _ hinv_in
    have hkey_out := hpad_out _ _ hinv.1 hinv.2
    rw [hx_in, hx_tail, List.map_append, hkey_in] at hinner
    rw [houter, hx_out, hx_nil, List.take_zero, List.append_nil, hkey_out, hinner]
    simp only [Rfc7693.hmac, List.length_map, Vector.length_toList, show 64 - 32 = 32 by decide,
      List.map_append, List.append_assoc]

-- HMAC-BLAKE2s of `data` under `key`, 32 bytes into `out`.
set_option mp.autoProve false in
public mp def hmac (key : &Arr (Labeled ℓ UInt8) hashLen) (data : &[Labeled ℓ UInt8])
    (out : &mut Arr (Labeled ℓ UInt8) hashLen) requires data.len ≤ maxLen
    ensures out'.toList.map UInt8.toNat =
      Rfc7693.hmac (key.toList.map UInt8.toNat) (data.toList.map UInt8.toNat) : Unit := do
  let none : Arr UInt8 1 := #v[0]
  hmacInto (&key) (&none[0...<0]) data (&mut out)

mp prove hmac by
  mp_vcgen
  all_goals try (
    have := data.bounded
    simp_all [hmac.Pre, hmacInto.Pre, Slice.len, sizeMax] <;> omega)
  mp_case post =>
    simp only [hmac.Post, hmacInto.Post, Slice.toList_toVector, Nat.sub_zero,
      List.take_zero, and_self, show ¬(True ∧ 0 = 1) by decide, ↓reduceIte] at *
    clear h_pre
    simp_all only [List.nil_append]

-- The output after `prev` in the key derivation from `t0`: HMAC under `t0` of `prev` followed by
-- the byte `i`.
set_option mp.autoProve false in
mp def kdfNext (t0 : &Arr (Labeled ℓ UInt8) hashLen) (prev : &[Labeled ℓ UInt8])
    (i : UInt8) (out : &mut Arr (Labeled ℓ UInt8) hashLen)
    requires prev.len ≤ hashLen
    ensures out'.toList.map UInt8.toNat =
      Rfc7693.hmac (t0.toList.map UInt8.toNat) (prev.toList.map UInt8.toNat ++ [i]) :
    Unit := do
  let mut msg : Arr (Labeled ℓ UInt8) blockLen := .replicate _ 0
  for k in 0...<min prev.len hashLen invariant pref _ => ∀ j, j < prev.len →
      j < min pref.length prev.len → msg'[j]! = prev[j]! do
    msg[k] := prev[k]
  msg[prev.len] := i
  let none : Arr UInt8 1 := #v[0]
  hmacInto (&t0) (&msg[0...<prev.len + 1]) (&none[0...<0]) (&mut out)

mp prove kdfNext by
  mp_vcgen
  all_goals try (
    have := prev.bounded
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    simp_all [kdfNext.Pre, hmacInto.Pre, Slice.len, sizeMax] <;> omega)
  mp_case pre =>
    have := prev.bounded
    simp only [kdfNext.Pre, hmacInto.Pre, Slice.len, sizeMax, Scalar.toNat_usize,
      true_and, Nat.sub_zero, List.drop_zero, List.take_zero, show ¬(0 = 1) by decide,
      ↓reduceIte] at *
    have hm := ‹if prev.toList.length + 1 = 64 then _ = _ else _ = _›
    rw [if_neg (by omega)] at hm
    clear hinv h_pre
    rw [hm]
    simp_all only [List.length_take, Vector.length_toList, List.length_nil]
    omega
  mp_case loop_step.k =>
    obtain ⟨rfl, hsp⟩ := Range.split_usize hsplit
    simp only [decide_eq_true_eq] at *
    intro j hj hl
    simp only [List.length_append, List.length_singleton] at hl ⊢
    rw [Nat.min_eq_left (by omega)] at hl
    rw [getElem!_pos _ j (by omega), Vector.getElem_set]
    split
    · subst_vars
      rw [getElem!_pos prev pref.length (by simp only [Slice.len]; omega)]
      simp only [Nat.zero_add]
      exact slice_toVector_getElem prev pref.length (by simp only [Slice.len]; omega)
    · rw [← getElem!_pos _ j (by omega)]
      exact hinv j hj (by rw [Nat.min_eq_left (by omega)]; omega)
  mp_case loop_exit.k =>
    simp only [kdfNext.Post, kdfNext.Pre, hmacInto.Post, Slice.len, length_range_usize,
      true_and, Nat.sub_zero, List.drop_zero, List.take_zero, show ¬(0 = 1) by decide,
      ↓reduceIte] at *
    have hm := ‹if prev.toList.length + 1 = 64 then _ = _ else _ = _›
    rw [if_neg (by omega)] at hm
    have hprev_msg : List.take (prev.toList.length + 1)
        (Vector.set msg' prev.toList.length i (by omega)).toList = prev.toList ++ [i] := by
      apply List.ext_getElem (by simp; omega)
      intro j hj1 _
      simp only [List.length_take, Vector.length_toList] at hj1
      rw [List.getElem_take, Vector.getElem_toList, Vector.getElem_set]
      split
      · subst_vars; simp [List.getElem_append_right]
      · rw [List.getElem_append_left (by omega), ← getElem!_pos _ j (by omega),
          hinv j (by omega) (by rw [Nat.min_eq_right (by omega)]; omega),
          getElem!_pos prev j (by simp only [Slice.len]; omega)]
        rfl
    rw [h_hmacInto]
    clear hinv h_pre h_hmacInto
    simp_all only [List.map_append, List.map_cons, List.map_nil, List.append_nil]

-- The key `τ₀` of the key derivation: HMAC under `key` of `input`.
set_option mp.autoProve false in
mp def kdfKey (key : &Arr (Labeled ℓ UInt8) hashLen) (input : &[Labeled ℓ UInt8])
    (t0 : &mut Arr (Labeled ℓ UInt8) hashLen) requires input.len ≤ hashLen
    ensures t0'.toList.map UInt8.toNat =
      Rfc7693.hmac (key.toList.map UInt8.toNat) (input.toList.map UInt8.toNat) :
    Unit := do
  let none : Arr UInt8 1 := #v[0]
  hmacInto (&key) input (&none[0...<0]) (&mut t0)

mp prove kdfKey by
  mp_vcgen
  all_goals try (
    have := input.bounded
    simp_all [kdfKey.Pre, hmacInto.Pre, Slice.len, sizeMax] <;> omega)
  mp_case post =>
    simp only [kdfKey.Post, hmacInto.Post, Slice.toList_toVector, Nat.sub_zero,
      List.drop_zero, List.take_zero, and_self, show ¬(True ∧ 0 = 1) by decide,
      ↓reduceIte] at *
    clear h_pre
    simp_all only [List.append_nil]

-- The key derivation of WireGuard with one output: `t1` from the chaining key `key` and `input`.
set_option mp.autoProve false in
public mp def kdf1 (key : &Arr (Labeled ℓ UInt8) hashLen) (input : &[Labeled ℓ UInt8])
    (t1 : &mut Arr (Labeled ℓ UInt8) hashLen) requires input.len ≤ hashLen
    ensures [t1'.toList.map UInt8.toNat] =
      Rfc7693.kdf (key.toList.map UInt8.toNat) (input.toList.map UInt8.toNat) 1 :
    Unit := do
  let mut t0 : Arr (Labeled ℓ UInt8) hashLen := .replicate _ 0
  kdfKey (&key) input (&mut t0)
  kdfNext (&t0) (&t0[0...<0]) 1 (&mut t1)

mp prove kdf1 by
  mp_vcgen
  all_goals try (
    have := input.bounded
    simp_all [kdf1.Pre, kdfKey.Pre, kdfNext.Pre, Slice.len, sizeMax] <;> omega)
  mp_case post =>
    simp only [kdf1.Post, kdfKey.Post, kdfNext.Post, Slice.toList_toVector,
      Nat.sub_zero, List.drop_zero, List.take_zero, and_self,
      show ¬(True ∧ 0 = 32) by decide, ↓reduceIte] at *
    clear h_pre
    simp_all only [List.map_nil, List.nil_append, UInt8.reduceToNat]
    simp [Rfc7693.kdf, Rfc7693.kdf.go]

-- The key derivation of WireGuard with two outputs, `t1` and `t2`.
set_option mp.autoProve false in
public mp def kdf2 (key : &Arr (Labeled ℓ UInt8) hashLen) (input : &[Labeled ℓ UInt8])
    (t1 t2 : &mut Arr (Labeled ℓ UInt8) hashLen) requires input.len ≤ hashLen
    ensures [t1'.toList.map UInt8.toNat, t2'.toList.map UInt8.toNat] =
      Rfc7693.kdf (key.toList.map UInt8.toNat) (input.toList.map UInt8.toNat) 2 :
    Unit := do
  let mut t0 : Arr (Labeled ℓ UInt8) hashLen := .replicate _ 0
  kdfKey (&key) input (&mut t0)
  kdfNext (&t0) (&t0[0...<0]) 1 (&mut t1)
  kdfNext (&t0) (&t1[0...<hashLen]) 2 (&mut t2)

mp prove kdf2 by
  mp_vcgen
  all_goals try (
    have := input.bounded
    simp_all [kdf2.Pre, kdfKey.Pre, kdfNext.Pre, Slice.len, sizeMax] <;> omega)
  mp_case post =>
    simp only [kdf2.Post, kdfKey.Post, kdfNext.Post, Slice.toList_toVector,
      Nat.sub_zero, List.drop_zero, List.take_zero, and_self,
      show ¬(True ∧ 0 = 32) by decide, ↓reduceIte] at *
    clear h_pre
    simp_all only [List.map_nil, List.nil_append, UInt8.reduceToNat]
    simp [Rfc7693.kdf, Rfc7693.kdf.go]

-- The key derivation of WireGuard with three outputs, `t1`, `t2` and `t3`.
set_option mp.autoProve false in
public mp def kdf3 (key : &Arr (Labeled ℓ UInt8) hashLen) (input : &[Labeled ℓ UInt8])
    (t1 t2 t3 : &mut Arr (Labeled ℓ UInt8) hashLen) requires input.len ≤ hashLen
    ensures [t1'.toList.map UInt8.toNat, t2'.toList.map UInt8.toNat,
        t3'.toList.map UInt8.toNat] =
      Rfc7693.kdf (key.toList.map UInt8.toNat) (input.toList.map UInt8.toNat) 3 :
    Unit := do
  let mut t0 : Arr (Labeled ℓ UInt8) hashLen := .replicate _ 0
  kdfKey (&key) input (&mut t0)
  kdfNext (&t0) (&t0[0...<0]) 1 (&mut t1)
  kdfNext (&t0) (&t1[0...<hashLen]) 2 (&mut t2)
  kdfNext (&t0) (&t2[0...<hashLen]) 3 (&mut t3)

mp prove kdf3 by
  mp_vcgen
  all_goals try (
    have := input.bounded
    simp_all [kdf3.Pre, kdfKey.Pre, kdfNext.Pre, Slice.len, sizeMax] <;> omega)
  mp_case post =>
    simp only [kdf3.Post, kdfKey.Post, kdfNext.Post, Slice.toList_toVector,
      Nat.sub_zero, List.drop_zero, List.take_zero, and_self,
      show ¬(True ∧ 0 = 32) by decide, ↓reduceIte] at *
    clear h_pre
    simp_all only [List.map_nil, List.nil_append, UInt8.reduceToNat]
    simp [Rfc7693.kdf, Rfc7693.kdf.go]

end Millipede.Examples.Blake2s

mp unit
