module

public import Millipede.Examples.Wg.WgHandshake

/-!
# The responder's half of WireGuard's handshake

This module takes an initiation, the first message of WireGuard's handshake, and writes the
response, the second, for the peer that answers, in constant-time mode, with the functions of
`Examples/Wg/WgNoise.lean` and `Examples/Wg/WgHandshake.lean`. `consumeInit` opens the initiation's
sealed static key and timestamp and keeps what the response needs in an `Init`, and `respond`
writes the response of 92 bytes and derives the keys of the transport. The responder receives with
the first key the last step of the handshake derives and sends with the second, the reverse of the
initiator. `stampAfter` compares two TAI64N timestamps, because a responder accepts an initiation
only when its timestamp is later than that of the last one it accepted from the same peer, which
refuses a replayed initiation.

The static key and the timestamp leave the AEAD as secret bytes, and `openReleased` releases them,
since they are the initiator's public key and a time it chose. `sealEmpty` releases the transcript
hash after the pre-shared key's output is mixed into it, which is the additional data of the
response's empty sealed message, as `openEmpty` does for the initiator. The chaining key reaches
the `Init` through `storeKey`.

Nothing here is proved: the run of `wg` against boringtun as its responder tests it.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib Millipede.Lib.Crypto Millipede.Lib.Crypto.Aead Millipede.Lib.Crypto.Blake2s
  Millipede.Lib.Crypto.X25519 Millipede.Lib.Crypto.Ct

/-- What a responder keeps of an initiation it has opened, for its response. This is data. -/
public structure Init where
  /-- the initiator's static public key -/
  peer : Arr UInt8 32
  /-- the initiator's TAI64N timestamp -/
  stamp : Arr UInt8 12
  /-- the chaining key after the initiation -/
  ck : Arr (Secret UInt8) 32
  /-- the transcript hash after the initiation -/
  h : Arr UInt8 32
  /-- the initiator's ephemeral public key -/
  epub : Arr UInt8 32
  /-- the initiator's index, which the response carries back -/
  sender : UInt64
  deriving Data

/-- Pure `Noise_IKpsk2` state kept by the responder between initiation and response. -/
public structure InitSpec where
  peer : List Nat
  stamp : List Nat
  ck : List Nat
  h : List Nat
  epub : List Nat
  sender : Nat

/-- Pure projection of `Init` into `InitSpec`. -/
@[expose] public def Init.toSpec (init : Init) : InitSpec :=
  { peer := init.peer.toList.map UInt8.toNat
  , stamp := init.stamp.toList.map UInt8.toNat
  , ck := init.ck.toList.map UInt8.toNat
  , h := init.h.toList.map UInt8.toNat
  , epub := init.epub.toList.map UInt8.toNat
  , sender := init.sender.toNat }

/-- Pure 4-byte little-endian decoder. -/
@[expose] public def decodeLE4Spec (bs : List Nat) : Nat :=
  bs[0]! + 256 * bs[1]! + 65536 * bs[2]! + 16777216 * bs[3]!

/-- Pure `Noise_IKpsk2` responder DH-and-open step. -/
@[expose] public def openPartSpec (dh : List Nat → List Nat → List Nat)
    (priv peer sealed ck h : List Nat) (n : Nat) :
    Option (List Nat × List Nat × List Nat) :=
  if sealed.length ≠ n + 16 then none
  else
    let ss := dh priv peer
    if isZeroBytes ss then none
    else
      let ks := Rfc7693.kdf ck ss 2
      let ck' := ks[0]!
      let k := ks[1]!
      match Rfc8439.aeadOpen k (wgNonceSpec 0) h (sealed.take n) (sealed.drop n) with
      | none => none
      | some pt => some (pt, ck', mixHashSpec h sealed)

/-- Pure `Noise_IKpsk2` responder initiation consumption (after MAC1 check). -/
@[expose] public def consumeInitSpec (dh : List Nat → List Nat → List Nat)
    (priv pub msg : List Nat) : Option InitSpec :=
  if msg.length ≠ initiationLen then none
  else
    let epub := (msg.drop 8).take 32
    let ck1 := (Rfc7693.kdf chainStartCkSpec epub 1)[0]!
    let h1 := mixHashSpec (chainStartHSpec pub) epub
    match openPartSpec dh priv epub ((msg.drop 40).take 48) ck1 h1 32 with
    | none => none
    | some (peer, ck2, h2) =>
      match openPartSpec dh priv peer ((msg.drop 88).take 28) ck2 h2 12 with
      | none => none
      | some (stamp, ck3, h3) =>
        some { peer := peer
             , stamp := stamp
             , ck := ck3
             , h := h3
             , epub := epub
             , sender := decodeLE4Spec ((msg.drop 4).take 4) }

/-- Pure `Noise_IKpsk2` responder response construction and transport key derivation. -/
@[expose] public def respMsgSpec (dh : List Nat → List Nat → List Nat)
    (pk : List Nat → List Nat) (psk eph : List Nat) (init : InitSpec) (index : Nat) :
    Option (List Nat × List Nat × List Nat) :=
  let epr := pk eph
  let msg44 := [2, 0, 0, 0] ++ le4Spec index ++ le4Spec init.sender ++ epr
  let h1 := mixHashSpec init.h epr
  let ck1 := (Rfc7693.kdf init.ck epr 1)[0]!
  let ss1 := dh eph init.epub
  if isZeroBytes ss1 then none
  else
    let ck2 := (Rfc7693.kdf ck1 ss1 1)[0]!
    let ss2 := dh eph init.peer
    if isZeroBytes ss2 then none
    else
      let ck3 := (Rfc7693.kdf ck2 ss2 1)[0]!
      let ks3 := Rfc7693.kdf ck3 psk 3
      let ck4 := ks3[0]!
      let tau := ks3[1]!
      let k := ks3[2]!
      let aad := mixHashSpec h1 tau
      let tag := Rfc8439.aeadSeal k (wgNonceSpec 0) aad []
      let body60 := msg44 ++ tag
      let m1 := mac1NatSpec init.peer body60
      let resp92 := body60 ++ m1 ++ List.replicate 16 0
      let ks2 := Rfc7693.kdf ck4 [] 2
      some (resp92, ks2[1]!, ks2[0]!)

private theorem bool_not_bang {b : Bool} (h : (¬(!b) = true)) : b = true := by
  cases b <;> simp_all

private theorem nat_lor_mul_pow2 {a b k : Nat} (ha : a < 2 ^ k) :
    a ||| (b * 2 ^ k) = a + b * 2 ^ k := by
  rw [Nat.add_comm]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.mul_comm b (2 ^ k), Nat.testBit_two_pow_mul_add _ ha, Nat.mul_comm (2 ^ k) b,
    Nat.testBit_mul_two_pow]
  by_cases hi : i < k
  · simp [hi, Nat.not_le_of_lt hi]
  · have ha' : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hi, ha', Nat.le_of_not_lt hi]

private theorem u64_lor_le4 (b0 b1 b2 b3 : UInt8) :
    (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) |||
      (b3.toUInt64 <<< 24)).toNat =
      decodeLE4Spec [b0.toNat, b1.toNat, b2.toNat, b3.toNat] := by
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
    Nat.shiftLeft_eq, UInt64.reduceToNat,
    Nat.mod_eq_of_lt (show b1.toNat * 2 ^ 8 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b2.toNat * 2 ^ 16 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b3.toNat * 2 ^ 24 < 2 ^ 64 by omega)]
  rw [nat_lor_mul_pow2 h0, nat_lor_mul_pow2 (by omega : b0.toNat + b1.toNat * 2 ^ 8 < 2 ^ 16),
    nat_lor_mul_pow2 (by omega : b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 < 2 ^ 24)]
  simp only [decodeLE4Spec, List.getElem!_cons_zero, List.getElem!_cons_succ]
  omega

/-! ## Taking the initiation -/

-- Open the first `n` bytes sealed at the front of `sealed`, with their tag after them, under `k`
-- with the additional data `h`, into `out`, released: false, with `out` as it was, when the tag
-- does not hold. The bytes are the initiator's static public key or its timestamp, and they are
-- opened into a local array, which only a function that releases may lend.
set_option mp.autoProve false in
mp def openReleased (k : &Arr (Secret UInt8) 32) (h : &Arr UInt8 32) (sealed : &[UInt8])
    (n : usize) (out : &mut Arr UInt8 32) requires n ≤ 32
    ensures
      (result = true ↔
        sealed.len = n + 16 ∧
        (Rfc8439.aeadOpen (k.toList.map UInt8.toNat) (wgNonceSpec 0)
          (h.toList.map UInt8.toNat)
          ((sealed.toList.take n).map UInt8.toNat)
          (((sealed.toList.drop n).take 16).map UInt8.toNat)).isSome = true) ∧
      (result = true →
        ∃ pt,
          Rfc8439.aeadOpen (k.toList.map UInt8.toNat) (wgNonceSpec 0)
            (h.toList.map UInt8.toNat)
            ((sealed.toList.take n).map UInt8.toNat)
            (((sealed.toList.drop n).take 16).map UInt8.toNat) = some pt ∧
          (out'.toList.take n).map UInt8.toNat = pt) ∧
      (result = false → out' = out) : Bool := do
  if sealed.len != n + 16 then
    return false
  let mut plain : Arr (Secret UInt8) 32 := .replicate _ 0
  if !openMsg (&k) 0 (&h[0...<32]) (&sealed[0...<n]) (&sealed[n...<n + 16])
      (&mut plain[0...<n]) then
    return false
  let plain2 : Arr (Secret UInt8) 32 := plain
  for i in 0...<32 invariant pref _ =>
      ∀ (j : Nat) (_ : j < 32),
        (j < pref.length ∧ j < n → out'[j] = plain2[j]) ∧
        (¬(j < pref.length ∧ j < n) → out'[j] = out[j]) do
    if i < n then
      out[i] := declassify plain2[i]
  return true

mp prove openReleased by
  mp_vcgen
  mp_norm
  mp_case loop_entry.i.else.else =>
    refine ⟨fun h => absurd h (by simp), fun _ => rfl⟩
  mp_case loop_step.i.else.else.then =>
    first
      | (exfalso
         have := Range.bounds_of_split hsplit
         simp only [Scalar.toNat_usize, Scalar.bound_usize, sizeMax_eq] at *
         omega)
      | (obtain ⟨rfl, -⟩ := Range.split_usize hsplit
         simp only [List.length_append, List.length_singleton, decide_eq_true_eq] at *
         intro j hj
         refine ⟨fun h => ?_, fun h => ?_⟩
         · rw [Vector.getElem_set]
           split
           · subst_vars; rfl
           · exact (hinv j hj).1 ⟨by omega, h.2⟩
         · rw [Vector.getElem_set]
           split
           · exfalso; omega
           · exact (hinv j hj).2 (fun h' => h ⟨by omega, h'.2⟩))
  mp_case loop_step.i.else.else.else =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton, decide_eq_true_eq,
      Bool.not_eq_true'] at *
    intro j hj
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => ?_⟩
    · have hji : j = pref.length ∨ j < pref.length := by omega
      rcases hji with rfl | hjlt
      · exfalso
        try simp only [Scalar.toNat, id] at *
        omega
      · exact (hinv j hj).1 ⟨hjlt, h2⟩
    · exact (hinv j hj).2 (fun h' => h ⟨by omega, h'.2⟩)
  mp_case loop_exit.i.else.else =>
    simp only [openReleased.Post, openMsg.Post] at h_openMsg ⊢
    have h_t : _ = true := bool_not_bang h_else_2
    have hlen_n : n ≤ 32 := by omega
    have h_len_sealed : sealed.toList.length = n + 16 := by
      have h_eq := bool_not_bang h_else
      exact Nat.eq_of_beq_eq_true h_eq
    rename_i h_bnd1 h_bnd2 h_n x2 a4 x1 a3 x0 a2 res b h_vec h_a
    have hx2 : x2.toList = h.toList := by
      try simp only [Nat.sub_zero, and_self, ite_true] at a4; exact a4
    have hx1 : x1.toList = sealed.toList.take n := by
      try simp only [Nat.zero_add, Nat.sub_zero, Slice.toList_toVector] at a3
      split at a3
      · next h_eq => rw [a3, h_eq.2, List.take_length]
      · exact a3
    have hx0 : x0.toList = (sealed.toList.drop n).take 16 := by
      try simp only [Nat.zero_add, Slice.toList_toVector] at a2
      split at a2
      · next h_eq =>
        simp only [Nat.add_sub_cancel_left] at h_eq
        rw [a2, h_eq.1, List.drop_zero, h_eq.2, List.take_length]
      · simp only [Nat.add_sub_cancel_left] at a2; exact a2
    have hx_len : x.toList.length = n := by
      try simp only [Nat.sub_zero] at res
      split at res
      · next h_eq => rw [res]; simp only [Vector.length_toList]; exact h_eq.2.symm
      · rw [res]; simp only [List.length_take, List.length_drop, Vector.length_toList, Nat.sub_zero, Nat.min_eq_left hlen_n]
    have ha_take : List.take n a.toList = h_vec.toList := by
      try simp only [Nat.sub_zero, List.take_zero, List.nil_append, Slice.toList_ofVector] at h_a
      split at h_a
      · next h_eq => rw [h_a, h_eq.2]; exact List.take_of_length_le (by simp only [Vector.length_toList, hx_len, h_eq.2]; exact Nat.le_refl _)
      · rw [h_a, List.take_append_of_le_length (by simp only [Vector.length_toList, hx_len]; omega), List.take_of_length_le (by simp only [Vector.length_toList, hx_len]; omega)]
    have hout_take : List.take n out'.toList = List.take n a.toList := by
      apply List.ext_getElem
      · simp only [List.length_take, Vector.length_toList]
      · intro j hj1 _
        have hj_n : j < n := by simp only [List.length_take, Vector.length_toList] at hj1; omega
        have hj_32 : j < 32 := by omega
        have h_at := (hinv j hj_32).1 ⟨hj_32, hj_n⟩
        simp only [List.getElem_take, Vector.getElem_toList]
        exact h_at
    have h_u64 : (0 : UInt64).toNat = 0 := rfl
    have h_x1_len : x1.len = n := by
      simp only [Slice.len, hx1, List.length_take, h_len_sealed]; omega
    rcases h_openMsg with ⟨h_iff, h_pt, -⟩
    obtain ⟨pt, hpt_eq, hpt_take⟩ := h_pt h_t
    refine ⟨⟨fun _ => ⟨h_len_sealed, ?_⟩, fun _ => by first | rfl | exact True.intro⟩,
      fun _ => ⟨pt, ?_, ?_⟩, fun h => absurd h (by decide)⟩
    · rw [← hx2, ← hx1, ← hx0, ← h_u64]; exact h_iff.mp h_t
    · rw [← hx2, ← hx1, ← hx0, ← h_u64]; exact hpt_eq
    · rw [hout_take, ha_take]
      have h_take_eq : List.take x1.len h_vec.toList = h_vec.toList :=
        List.take_of_length_le (by rw [h_x1_len, Vector.length_toList, hx_len]; exact Nat.le_refl _)
      rw [h_take_eq] at hpt_take
      exact hpt_take
  mp_case pre.Millipede.Examples.Wg.openMsg.else =>
    have h_sl : sealed.toList.length = n + 16 :=
      Nat.eq_of_beq_eq_true (bool_not_bang h_else)
    have h_ne : n ≠ sealed.toList.length := by omega
    have h_ne1 : ¬(True ∧ n = sealed.toList.length) := fun h => h_ne h.2
    simp only [openReleased.Pre, openMsg.Pre, Slice.len, Slice.toList_toVector,
      Nat.zero_add, Nat.sub_zero, h_ne1, ↓reduceIte] at *
    by_cases hn0 : n = 0
    · subst hn0; simp_all [Vector.length_toList]; try omega
    · have h_ne2 : ¬(n = 0 ∧ n + 16 - n = sealed.toList.length) := by omega
      simp only [h_ne2, ↓reduceIte] at *
      by_cases hn32 : n = 32
      · subst hn32; simp_all [List.length_take, Vector.length_toList]; try omega
      · simp_all [List.length_take, Vector.length_toList]; try omega
  mp_case post.else.then =>
    simp only [openReleased.Post, Slice.len, Slice.toList_toVector, Nat.sub_zero, Nat.zero_add] at *
    refine ⟨⟨fun h => absurd h (by decide), fun h => ?_⟩, fun h => absurd h (by decide),
      fun _ => by first | rfl | exact True.intro⟩
    exfalso
    simp only [Bool.not_eq_true'] at h_then
    rcases h_openMsg with ⟨h_iff, -, -⟩
    rw [h_then] at h_iff
    have h_eq : sealed.toList.length = n + 16 := h.1
    have h_ne1 : ¬(True ∧ n = sealed.toList.length) := by omega
    have h2 := h.2
    simp only [UInt64.toNat_zero] at h_iff
    by_cases hn0 : n = 0
    · subst hn0
      have _h_ne0 : ¬(True ∧ 0 = sealed.toList.length) := by omega
      have _h_t16 : List.take 16 (List.drop 0 sealed.toList) = sealed.toList :=
        List.take_of_length_le (by rw [List.length_drop, Nat.sub_zero]; omega)
      have _h_mt : List.take 16 (List.map UInt8.toNat sealed.toList) = List.map UInt8.toNat sealed.toList :=
        List.take_of_length_le (by simp [h_eq])
      simp_all
    · have _h_ne2 : ¬(n = 0 ∧ 16 = sealed.toList.length) := by omega
      simp_all [List.map_take, List.map_drop]
  mp_case post.then =>
    simp only [openReleased.Post, Slice.len] at *
    refine ⟨⟨fun h => absurd h (by decide), fun h => ?_⟩, fun h => absurd h (by decide),
      fun _ => by first | rfl | exact True.intro⟩
    exfalso
    have h_eq : sealed.toList.length = n + 16 := h.1
    simp [h_eq] at h_then
  all_goals
    (try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›)
    (try have := Range.split_usize ‹_ = _ ++ _ :: _›)
    (try have := sealed.bounded)
    (try have := bool_not_bang ‹¬(_ != _) = true›)
    (try simp only [openReleased.Pre,
      Scalar.bound_usize, sizeMax_eq, Scalar.toNat, id, bne_iff_ne, ne_eq,
      Nat.sub_zero, and_self, ite_true] at *)
    first
      | done
      | exact True.intro
      | exact fun _ _ _ => True
      | omega
      | (exfalso; omega)
      | (exfalso; simp only [not_true_eq_false] at *; assumption)
      | (refine ⟨by omega, ?_⟩
         simp only [Slice.toList_ofVector]
         rw [Vector.length_toList]
         by_cases hn32 : n = 32
         · subst hn32; simp_all [Slice.len]
         · simp_all [Slice.len, List.length_take]; try omega)
      | (exfalso; simp_all; done)

-- The start of an initiation `msg` to the responder whose public key is `pub`: the initiator's
-- ephemeral key into `epub`, and the chaining key and hash after it into `ck` and `h`.
set_option mp.autoProve false in
mp def initStart (pub : &Arr UInt8 32) (msg : &[UInt8]) (epub : &mut Arr UInt8 32)
    (ck : &mut Arr UInt8 32) (h : &mut Arr UInt8 32) requires msg.len = 148
    ensures
      epub'.toList = (msg.toList.drop 8).take 32 ∧
      ck'.toList.map UInt8.toNat =
        (Rfc7693.kdf chainStartCkSpec (epub'.toList.map UInt8.toNat) 1)[0]! ∧
      h'.toList.map UInt8.toNat =
        mixHashSpec (chainStartHSpec (pub.toList.map UInt8.toNat)) (epub'.toList.map UInt8.toNat) : Unit := do
  let mut start : Arr UInt8 32 := .replicate _ 0
  chainStart (&pub) (&mut start) (&mut h)
  for i in 0...<32 invariant pref _ =>
      ∀ (j : Nat) (_ : j < 32), j < pref.length → epub'[j] = msg.toList[8 + j]! do
    epub[i] := msg[8 + i]
  kdf1 (&start) (&epub[0...<32]) (&mut ck)
  Blake2s.mixHash (&mut h) (&epub[0...<32])

mp prove initStart by
  mp_vcgen
  mp_norm
  all_goals
    (try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›)
    (try have := Range.split_usize ‹_ = _ ++ _ :: _›)
    (try have h_sb : Scalar.bound Nat = 4294967296 := rfl)
    (try simp only [initStart.Pre, initStart.Post, Slice.len, chainStart.Pre, chainStart.Post,
      kdf1.Pre, kdf1.Post, mixHash.Pre, mixHash.Post, sizeMax_eq, Scalar.toNat, id, h_sb,
      length_range_usize, Nat.sub_zero, List.length_nil, and_self, ite_true] at *)
    first
      | done
      | exact True.intro
      | omega
      | (have hx : x.toList = epub'.toList := by assumption
         rw [hx, Vector.length_toList]; decide)
      | (intro j hj hlt
         simp only [List.length_append, List.length_singleton] at *
         rw [Vector.getElem_set]
         split
         · rw [getElem!_pos msg.toList (8 + j) (by omega)]
           have h_eq : i = j := by omega
           simp only [h_eq, Nat.zero_add]
           have h_len : msg.len = msg.toList.length := by
             rw [← Slice.toList_toVector, Vector.length_toList]
           have h1 : msg.toVector[8 + j]'(by omega) =
               msg.toVector.toList[8 + j]'(by rw [Vector.length_toList]; omega) :=
             (Vector.getElem_toList _).symm
           rw [h1, ← getElem!_pos msg.toVector.toList (8 + j) (by rw [Vector.length_toList]; omega),
             Slice.toList_toVector, getElem!_pos msg.toList (8 + j) (by omega)]
         · obtain ⟨hi, -⟩ : i = pref.length ∧ pref.length + suff.length + 1 = 32 := by assumption
           exact hinv j hj (by
             cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with
             | inl h => exact h
             | inr h => exact absurd (hi.trans h.symm) (by assumption)))
      | (have h_epub : epub'.toList = (msg.toList.drop 8).take 32 := by
           apply List.ext_getElem
           · simp at *; omega
           · intro j hj1 hj2
             have hj32 : j < 32 := by simp at hj1; exact hj1
             have h_at := hinv j hj32 (by omega)
             rw [getElem!_pos msg.toList (8 + j) (by omega)] at h_at
             simpa [Vector.getElem_toList, Nat.add_comm] using h_at
         refine ⟨h_epub, ?_, ?_⟩
         · have h_k1 := congrArg (·[0]!) h_kdf1
           simp only [List.getElem!_cons_zero] at h_k1
           rw [h_k1, h_chainStart.1]
           exact congrArg (fun l => (Rfc7693.kdf chainStartCkSpec (List.map UInt8.toNat l) 1)[0]!)
             (by assumption)
         · rw [h_mixHash]
           simp only [mixHashSpec, List.map_append, h_chainStart.2]
           exact congrArg (fun l => Rfc7693.hash
             (chainStartHSpec (List.map UInt8.toNat pub.toList) ++ List.map UInt8.toNat l))
             (by assumption))

private theorem slice_len_of_if (x msg : List UInt8) (off len : Nat)
    (hm : msg.length ≥ off + len) (hx : x = (msg.drop off).take len) :
    x.length = len := by
  rw [hx, List.length_take, List.length_drop]; omega

private theorem aeadOpen_slice_val (k n h0 : List Nat) (x msg : List UInt8) (off m len : Nat)
    (hlen_eq : len = m + 16) (hm : msg.length ≥ off + len)
    (hx : x = (msg.drop off).take len) :
    Rfc8439.aeadOpen k n h0 ((x.take m).map UInt8.toNat)
      (((x.drop m).take 16).map UInt8.toNat) =
    Rfc8439.aeadOpen k n h0 ((((msg.drop off).take len).map UInt8.toNat).take m)
      ((((msg.drop off).take len).map UInt8.toNat).drop m) := by
  subst hlen_eq hx
  have hlen : ((msg.drop off).take (m + 16)).length = m + 16 := by
    rw [List.length_take, List.length_drop]; omega
  have h_drop : (((msg.drop off).take (m + 16)).drop m).take 16 =
      ((msg.drop off).take (m + 16)).drop m := by
    rw [List.take_of_length_le]; rw [List.length_drop, hlen]; omega
  rw [h_drop, List.map_take, List.map_drop]

private theorem aeadOpen_slice_eq (k n h0 : List Nat) (x msg : List UInt8) (off m len : Nat)
    (pt : List Nat) (hlen_eq : len = m + 16) (hm : msg.length ≥ off + len)
    (h_eq : Rfc8439.aeadOpen k n h0 ((x.take m).map UInt8.toNat)
      (((x.drop m).take 16).map UInt8.toNat) = some pt)
    (hx : x = (msg.drop off).take len) :
    Rfc8439.aeadOpen k n h0 ((((msg.drop off).take len).map UInt8.toNat).take m)
      ((((msg.drop off).take len).map UInt8.toNat).drop m) = some pt :=
  (aeadOpen_slice_val k n h0 x msg off m len hlen_eq hm hx).symm.trans h_eq

private theorem aeadOpen_eq_of_args {k1 k2 n1 n2 h1 h2 ct1 ct2 t1 t2 pt1 pt2 : List Nat}
    (hk : k1 = k2) (hn : n1 = n2) (hh : h1 = h2) (hct : ct1 = ct2) (ht : t1 = t2)
    (ho1 : Rfc8439.aeadOpen k1 n1 h1 ct1 t1 = some pt1)
    (ho2 : Rfc8439.aeadOpen k2 n2 h2 ct2 t2 = some pt2) : pt1 = pt2 := by
  subst hk hn hh hct ht
  exact Option.some.inj (ho1.symm.trans ho2)

private theorem aeadOpen_ne_none {k1 k2 n1 n2 h1 h2 ct1 ct2 t1 t2 pt : List Nat}
    (hk : k1 = k2) (hn : n1 = n2) (hh : h1 = h2) (hct : ct1 = ct2) (ht : t1 = t2)
    (ho1 : Rfc8439.aeadOpen k1 n1 h1 ct1 t1 = none)
    (ho2 : Rfc8439.aeadOpen k2 n2 h2 ct2 t2 = some pt) : False := by
  subst hk hn hh hct ht
  have h := ho1.symm.trans ho2
  cases h

private theorem openPartSpec_eq_some (dh : List Nat → List Nat → List Nat)
    (priv peer sealed ck h : List Nat) (n : Nat) (pt : List Nat)
    (hlen : sealed.length = n + 16) (hdh : isZeroBytes (dh priv peer) = false)
    (haead : Rfc8439.aeadOpen ((Rfc7693.kdf ck (dh priv peer) 2)[1]!) (wgNonceSpec 0) h
      (sealed.take n) (sealed.drop n) = some pt) :
    openPartSpec dh priv peer sealed ck h n =
      some (pt, (Rfc7693.kdf ck (dh priv peer) 2)[0]!, mixHashSpec h sealed) := by
  simp only [openPartSpec, ne_eq, hlen, not_true_eq_false, ↓reduceIte, hdh, Bool.false_eq_true,
    haead]

-- Open the static key and the timestamp of the initiation `msg` with the responder's private key
-- `priv`, from the chaining key `ck` and the hash `h` after its ephemeral key `epub`, into `peer`
-- and `stamp`, and keep the chaining key and the hash after them: false when a shared secret is
-- zero or a tag does not hold.
set_option mp.autoProve false in
mp def initOpen (priv : &Arr (Secret UInt8) 32) (msg : &[UInt8]) (epub : &Arr UInt8 32)
    (ck : &mut Arr (Secret UInt8) 32) (h : &mut Arr UInt8 32) (peer : &mut Arr UInt8 32)
    (stamp : &mut Arr UInt8 32) requires msg.len = 148
    ensures
      (result = true ↔
        (∃ peer1 ck2 h2,
          openPartSpec Rfc7748.x25519 (priv.toList.map UInt8.toNat) (epub.toList.map UInt8.toNat)
            (((msg.toList.drop 40).take 48).map UInt8.toNat)
            (ck.toList.map UInt8.toNat) (h.toList.map UInt8.toNat) 32 = some (peer1, ck2, h2) ∧
          (openPartSpec Rfc7748.x25519 (priv.toList.map UInt8.toNat) peer1
            (((msg.toList.drop 88).take 28).map UInt8.toNat) ck2 h2 12).isSome = true)) ∧
      (result = true →
        ∃ peer1 ck2 h2 stamp1 ck3 h3,
          openPartSpec Rfc7748.x25519 (priv.toList.map UInt8.toNat) (epub.toList.map UInt8.toNat)
            (((msg.toList.drop 40).take 48).map UInt8.toNat)
            (ck.toList.map UInt8.toNat) (h.toList.map UInt8.toNat) 32 = some (peer1, ck2, h2) ∧
          openPartSpec Rfc7748.x25519 (priv.toList.map UInt8.toNat) peer1
            (((msg.toList.drop 88).take 28).map UInt8.toNat) ck2 h2 12 = some (stamp1, ck3, h3) ∧
          peer'.toList.map UInt8.toNat = peer1 ∧
          (stamp'.toList.take 12).map UInt8.toNat = stamp1 ∧
          ck'.toList.map UInt8.toNat = ck3 ∧
          h'.toList.map UInt8.toNat = h3) : Bool := do
  let mut k : Arr (Secret UInt8) 32 := .replicate _ 0
  if !mixDh (&mut ck) (&mut k) (&priv) (&epub) then
    return false
  if !openReleased (&k) (&h) (&msg[40...<88]) 32 (&mut peer) then
    return false
  Blake2s.mixHash (&mut h) (&msg[40...<88])
  if !mixDh (&mut ck) (&mut k) (&priv) (&peer) then
    return false
  if !openReleased (&k) (&h) (&msg[88...<116]) 12 (&mut stamp) then
    return false
  Blake2s.mixHash (&mut h) (&msg[88...<116])
  return true

set_option maxRecDepth 2048 in
mp prove initOpen by
  mp_vcgen
  mp_norm
  mp_case post.then =>
    simp only [initOpen.Post, openPartSpec, mixDh.Post] at *
    refine ⟨⟨fun h => by simp at h, ?_⟩, fun h => by simp at h⟩
    rintro ⟨peer1, ck2, h2, h1, -⟩
    have hz : isZeroBytes (Rfc7748.x25519 (priv.toList.map UInt8.toNat)
        (epub.toList.map UInt8.toNat)) = true := by
      cases hc : isZeroBytes (Rfc7748.x25519 (priv.toList.map UInt8.toNat)
          (epub.toList.map UInt8.toNat)) with
      | true => rfl
      | false =>
        have ht := h_mixDh.1.mpr hc
        rw [ht] at h_then
        simp at h_then
    simp [hz] at h1
  mp_case post.else.then =>
    simp only [initOpen.Pre, initOpen.Post, openPartSpec, mixDh.Post, openReleased.Post,
      Slice.len, Slice.toList_toVector, Nat.zero_add] at *
    refine ⟨⟨fun h => by simp at h, ?_⟩, fun h => by simp at h⟩
    have hdh : isZeroBytes (Rfc7748.x25519 (priv.toList.map UInt8.toNat)
        (epub.toList.map UInt8.toNat)) = false :=
      h_mixDh.1.mp (bool_not_bang h_else)
    have hkdf := h_mixDh.2.1 (bool_not_bang h_else)
    rintro ⟨peer1, ck2, h2, h1, -⟩
    have hlen48 : (((msg.toList.drop 40).take 48).map UInt8.toNat).length = 48 := by
      simp; omega
    simp only [hlen48, ne_eq, not_true_eq_false, ite_false, hdh, Bool.false_eq_true] at h1
    have hk_eq := congrArg (·[1]!) hkdf
    split at h1
    · simp at h1
    · next pt hopen =>
      have h_op := h_openReleased.1.mpr (by
        clear h_mixDh hkdf h1 hdh hlen48 h_else h_then
        refine ⟨by simp_all,
          by simp_all [List.map_take, List.map_drop, List.drop_take, List.take_take]⟩)
      rw [h_op] at h_then
      simp at h_then
  mp_case post.else.else.then =>
    have hne40 : ¬(40 = 0 ∧ 48 = msg.toList.length) := fun h => absurd h.1 (by decide)
    have hsub48 : 88 - 40 = 48 := rfl
    simp only [initOpen.Pre, initOpen.Post, openPartSpec, mixDh.Post, openReleased.Post,
      mixHash.Post, Slice.len, Slice.toList_toVector, Nat.zero_add, hsub48, hne40, ite_false] at *
    refine ⟨⟨fun h => by simp at h, ?_⟩, fun h => by simp at h⟩
    have hdh1 : isZeroBytes (Rfc7748.x25519 (priv.toList.map UInt8.toNat)
        (epub.toList.map UInt8.toNat)) = false :=
      h_mixDh.1.mp (bool_not_bang h_else)
    have hkdf1 := h_mixDh.2.1 (bool_not_bang h_else)
    have ⟨pt1, hpt1_eq, hpt1_take⟩ := h_openReleased.2.1 (bool_not_bang h_else_2)
    rw [List.take_of_length_le (by simp)] at hpt1_take
    have h_m2 := h_mixDh_2
    rw [hpt1_take] at h_m2
    have hz2 : isZeroBytes (Rfc7748.x25519 (priv.toList.map UInt8.toNat) pt1) = true := by
      cases hc : isZeroBytes (Rfc7748.x25519 (priv.toList.map UInt8.toNat) pt1) with
      | true => rfl
      | false =>
        have ht := h_m2.1.mpr hc
        rw [ht] at h_then
        simp at h_then
    rintro ⟨peer1, ck2, h2, h1, h2s⟩
    have hlen48 : (((msg.toList.drop 40).take 48).map UInt8.toNat).length = 48 := by
      simp [h_pre]
    rw [if_neg (by rw [hlen48]; decide), if_neg (by rw [hdh1]; decide)] at h1
    have hk1_eq := congrArg (·[1]!) hkdf1
    simp only [List.getElem!_cons_succ, List.getElem!_cons_zero] at hk1_eq
    have hpt1_eq' := aeadOpen_slice_eq _ _ _ _ msg.toList 40 32 48 pt1 rfl (by omega)
      hpt1_eq (by (try clear h_mixDh); (try clear hkdf1); (try clear h_openReleased); (try clear h_mixHash); (try clear h_mixDh_2); (try clear h_m2); (try clear hkdf2); (try clear h1); (try clear h2s); (try clear hdh1); (try clear hdh2); (try clear hz2); (try clear hpt1_take); (try clear hck1_eq); (try clear hk1_eq); (try clear hlen48); assumption)
    split at h1
    · simp at h1
    · next pt hopen =>
      have hp1 : peer1 = pt1 := by
        rw [← hk1_eq] at hopen
        have h_eq : pt = pt1 :=
          aeadOpen_eq_of_args rfl rfl rfl rfl rfl hopen hpt1_eq'
        have h1' := Option.some.inj h1
        exact (congrArg Prod.fst h1').symm.trans h_eq
      rw [hp1] at h2s
      simp only [hz2, ite_true, ite_self, Option.isSome_none, Bool.false_eq_true] at h2s
  mp_case post.else.else.else.then =>
    have hne40 : ¬(40 = 0 ∧ 48 = msg.toList.length) := fun h => absurd h.1 (by decide)
    have hne88 : ¬(88 = 0 ∧ 28 = msg.toList.length) := fun h => absurd h.1 (by decide)
    have hsub48 : 88 - 40 = 48 := rfl
    have hsub28 : 116 - 88 = 28 := rfl
    simp only [initOpen.Pre, initOpen.Post, openPartSpec, mixDh.Post, openReleased.Post,
      mixHash.Post, Slice.len, Slice.toList_toVector, Nat.zero_add, hsub48, hsub28, hne40, hne88,
      ite_false] at *
    refine ⟨⟨fun h => by simp at h, ?_⟩, fun h => by simp at h⟩
    have hdh1 : isZeroBytes (Rfc7748.x25519 (priv.toList.map UInt8.toNat)
        (epub.toList.map UInt8.toNat)) = false :=
      h_mixDh.1.mp (bool_not_bang h_else)
    have hkdf1 := h_mixDh.2.1 (bool_not_bang h_else)
    have ⟨pt1, hpt1_eq, hpt1_take⟩ := h_openReleased.2.1 (bool_not_bang h_else_2)
    rw [List.take_of_length_le (by simp)] at hpt1_take
    have h_m2 := h_mixDh_2
    rw [hpt1_take] at h_m2
    have hdh2 : isZeroBytes (Rfc7748.x25519 (priv.toList.map UInt8.toNat) pt1) = false :=
      h_m2.1.mp (bool_not_bang h_else_3)
    have hkdf2 := h_m2.2.1 (bool_not_bang h_else_3)
    rintro ⟨peer1, ck2, h2, h1, h2s⟩
    have hlen48 : (((msg.toList.drop 40).take 48).map UInt8.toNat).length = 48 := by
      simp [h_pre]
    rw [if_neg (by rw [hlen48]; decide), if_neg (by rw [hdh1]; decide)] at h1
    have hck1_eq := congrArg (·[0]!) hkdf1
    simp only [List.getElem!_cons_zero] at hck1_eq
    have hk1_eq := congrArg (·[1]!) hkdf1
    simp only [List.getElem!_cons_succ, List.getElem!_cons_zero] at hk1_eq
    have hpt1_eq' := aeadOpen_slice_eq _ _ _ _ msg.toList 40 32 48 pt1 rfl (by omega)
      hpt1_eq (by (try clear h_mixDh); (try clear hkdf1); (try clear h_openReleased); (try clear h_mixHash); (try clear h_mixDh_2); (try clear h_m2); (try clear hkdf2); (try clear h1); (try clear h2s); (try clear hdh1); (try clear hdh2); (try clear hz2); (try clear hpt1_take); (try clear hck1_eq); (try clear hk1_eq); (try clear hlen48); assumption)
    split at h1
    · simp at h1
    · next pt hopen =>
      rw [← hk1_eq] at hopen
      have h_eq : pt = pt1 := aeadOpen_eq_of_args rfl rfl rfl rfl rfl hopen hpt1_eq'
      have h1' := Option.some.inj h1
      have hp1 : peer1 = pt1 := (congrArg Prod.fst h1').symm.trans h_eq
      have hck2 : ck2 = _ := (congrArg (Prod.fst ∘ Prod.snd) h1').symm.trans hck1_eq.symm
      have hh2_eq := h_mixHash.trans (congrArg
        (fun l => Rfc7693.hash (List.map UInt8.toNat (h.toList ++ l)))
        (by (try clear h_mixDh); (try clear hkdf1); (try clear h_openReleased); (try clear h_mixHash); (try clear h_mixDh_2); (try clear h_m2); (try clear hkdf2); (try clear h1'); (try clear h2s); (try clear hdh1); (try clear hdh2); (try clear hpt1_take); (try clear hck1_eq); (try clear hk1_eq); (try clear hlen48); (try clear hopen); (try clear hpt1_eq'); (try clear h_eq); (try clear hp1); (try clear hck2); assumption))
      simp only [List.map_append] at hh2_eq
      have hh2 : h2 = mixHashSpec (List.map UInt8.toNat h.toList)
          (((msg.toList.drop 40).take 48).map UInt8.toNat) :=
        (congrArg (Prod.snd ∘ Prod.snd) h1').symm
      rw [hp1, hck2, hh2] at h2s
      have hlen28 : (((msg.toList.drop 88).take 28).map UInt8.toNat).length = 28 := by
        simp [h_pre]
      rw [if_neg (by rw [hlen28]; decide), if_neg (by rw [hdh2]; decide)] at h2s
      have hk2_eq := congrArg (·[1]!) hkdf2
      simp only [List.getElem!_cons_succ, List.getElem!_cons_zero] at hk2_eq
      split at h2s
      · simp at h2s
      · next pt2 hopen2 =>
        try dsimp only at hopen2
        simp only [mixHashSpec] at hopen2
        rw [← hk2_eq, ← hh2_eq] at hopen2
        have h_op2 := h_openReleased_2.1.mpr (by
          refine ⟨slice_len_of_if _ msg.toList 88 28 (by omega) ?_, ?_⟩
          · (try clear h_mixDh); (try clear hkdf1); (try clear h_openReleased); (try clear h_mixHash); (try clear h_mixDh_2); (try clear h_m2); (try clear hkdf2); (try clear h_openReleased_2); (try clear hdh1); (try clear hdh2); (try clear hpt1_take); (try clear hck1_eq); (try clear hk1_eq); (try clear hlen48); (try clear hlen28); (try clear h_eq); (try clear hp1); (try clear hck2); (try clear hh2); (try clear hopen2); assumption
          · rw [aeadOpen_slice_val _ _ _ _ msg.toList 88 12 28 rfl (by omega) ?_, hopen2]
            all_goals (try rfl)
            all_goals ((try clear h_mixDh); (try clear hkdf1); (try clear h_openReleased); (try clear h_mixHash); (try clear h_mixDh_2); (try clear h_m2); (try clear hkdf2); (try clear h_openReleased_2); (try clear hdh1); (try clear hdh2); (try clear hpt1_take); (try clear hck1_eq); (try clear hk1_eq); (try clear hlen48); (try clear hlen28); (try clear h_eq); (try clear hp1); (try clear hck2); (try clear hh2); (try clear hopen2); try assumption))
        rw [h_op2] at h_then
        simp at h_then
  mp_case post.else.else.else.else =>
    have hne40 : ¬(40 = 0 ∧ 48 = msg.toList.length) := fun h => absurd h.1 (by decide)
    have hne88 : ¬(88 = 0 ∧ 28 = msg.toList.length) := fun h => absurd h.1 (by decide)
    have hsub48 : 88 - 40 = 48 := rfl
    have hsub28 : 116 - 88 = 28 := rfl
    simp only [initOpen.Pre, mixDh.Post, openReleased.Post,
      mixHash.Post, Slice.len, Slice.toList_toVector, Nat.zero_add, hsub48, hsub28, hne40, hne88,
      ite_false] at *
    first
      | (simp only [sizeMax_eq] at *; first | done | omega)
      | (
    have hdh1 : isZeroBytes (Rfc7748.x25519 (priv.toList.map UInt8.toNat)
        (epub.toList.map UInt8.toNat)) = false :=
      h_mixDh.1.mp (bool_not_bang h_else)
    have hkdf1 := h_mixDh.2.1 (bool_not_bang h_else)
    have ⟨pt1, hpt1_eq, hpt1_take⟩ := h_openReleased.2.1 (bool_not_bang h_else_2)
    rw [List.take_of_length_le (by simp)] at hpt1_take
    have h_m2 := h_mixDh_2
    rw [hpt1_take] at h_m2
    have hdh2 : isZeroBytes (Rfc7748.x25519 (priv.toList.map UInt8.toNat) pt1) = false :=
      h_m2.1.mp (bool_not_bang h_else_3)
    have hkdf2 := h_m2.2.1 (bool_not_bang h_else_3)
    have ⟨pt2, hpt2_eq, hpt2_take⟩ := h_openReleased_2.2.1 (bool_not_bang h_else_4)
    have hlen48 : (((msg.toList.drop 40).take 48).map UInt8.toNat).length = 48 := by
      simp [h_pre]
    have hlen28 : (((msg.toList.drop 88).take 28).map UInt8.toNat).length = 28 := by
      simp [h_pre]
    have hck1_eq := congrArg (·[0]!) hkdf1
    simp only [List.getElem!_cons_zero] at hck1_eq
    have hk1_eq := congrArg (·[1]!) hkdf1
    simp only [List.getElem!_cons_succ, List.getElem!_cons_zero] at hk1_eq
    have hpt1_eq' := aeadOpen_slice_eq _ _ _ _ msg.toList 40 32 48 pt1 rfl (by omega)
      hpt1_eq (by (try clear h_mixDh); (try clear hkdf1); (try clear h_openReleased); (try clear h_mixHash); (try clear h_mixDh_2); (try clear h_m2); (try clear hkdf2); (try clear h1); (try clear h2s); (try clear hdh1); (try clear hdh2); (try clear hz2); (try clear hpt1_take); (try clear hck1_eq); (try clear hk1_eq); (try clear hlen48); assumption)
    have hpt1_eq'' : Rfc8439.aeadOpen ((Rfc7693.kdf (List.map UInt8.toNat ck.toList)
        (Rfc7748.x25519 (List.map UInt8.toNat priv.toList) (List.map UInt8.toNat epub.toList)) 2)[1]!)
        (wgNonceSpec 0) (List.map UInt8.toNat h.toList)
        (((msg.toList.drop 40).take 48).map UInt8.toNat |>.take 32)
        (((msg.toList.drop 40).take 48).map UInt8.toNat |>.drop 32) = some pt1 := by
      rw [← hk1_eq]; exact hpt1_eq'
    have hop1 := openPartSpec_eq_some Rfc7748.x25519 (List.map UInt8.toNat priv.toList)
        (List.map UInt8.toNat epub.toList) (((msg.toList.drop 40).take 48).map UInt8.toNat)
        (List.map UInt8.toNat ck.toList) (List.map UInt8.toNat h.toList) 32 pt1 hlen48 hdh1
        hpt1_eq''
    have hh2_eq := h_mixHash
    rw [List.map_append] at hh2_eq
    have hh2_eq' : _ = mixHashSpec (List.map UInt8.toNat h.toList)
        (((msg.toList.drop 40).take 48).map UInt8.toNat) :=
      hh2_eq.trans (by
        congr 3
        (try clear h_mixDh); (try clear hkdf1); (try clear h_openReleased); (try clear h_mixHash); (try clear h_mixDh_2); (try clear h_m2); (try clear hkdf2); (try clear h_openReleased_2); (try clear hpt1_eq'); (try clear hpt1_eq''); (try clear hpt1_eq); (try clear hpt1_take); (try clear hck1_eq); (try clear hk1_eq); (try clear hdh1); (try clear hdh2); (try clear hop1); (try clear hh2_eq); try assumption)
    have hck2_eq := congrArg (·[0]!) hkdf2
    simp only [List.getElem!_cons_zero] at hck2_eq
    have hk2_eq := congrArg (·[1]!) hkdf2
    simp only [List.getElem!_cons_succ, List.getElem!_cons_zero] at hk2_eq
    have hpt2_eq' := aeadOpen_slice_eq _ _ _ _ msg.toList 88 12 28 pt2 rfl (by omega)
      hpt2_eq (by (try clear h_mixDh); (try clear hkdf1); (try clear h_openReleased); (try clear h_mixHash); (try clear h_mixDh_2); (try clear h_m2); (try clear hkdf2); (try clear h_openReleased_2); (try clear hdh1); (try clear hdh2); (try clear hpt1_take); (try clear hck1_eq); (try clear hk1_eq); (try clear hck2_eq); (try clear hk2_eq); (try clear hlen48); (try clear hlen28); (try clear hop1); (try clear hh2_eq); (try clear hpt1_eq'); (try clear hpt1_eq''); (try clear hpt1_eq); assumption)
    have hpt2_eq'' : Rfc8439.aeadOpen ((Rfc7693.kdf
        ((Rfc7693.kdf (List.map UInt8.toNat ck.toList)
          (Rfc7748.x25519 (List.map UInt8.toNat priv.toList) (List.map UInt8.toNat epub.toList)) 2)[0]!)
        (Rfc7748.x25519 (List.map UInt8.toNat priv.toList) pt1) 2)[1]!)
        (wgNonceSpec 0)
        (mixHashSpec (List.map UInt8.toNat h.toList) (((msg.toList.drop 40).take 48).map UInt8.toNat))
        (((msg.toList.drop 88).take 28).map UInt8.toNat |>.take 12)
        (((msg.toList.drop 88).take 28).map UInt8.toNat |>.drop 12) = some pt2 := by
      rw [← hck1_eq, ← hh2_eq', ← hk2_eq]; exact hpt2_eq'
    have hop2 := openPartSpec_eq_some Rfc7748.x25519 (List.map UInt8.toNat priv.toList)
        pt1 (((msg.toList.drop 88).take 28).map UInt8.toNat)
        ((Rfc7693.kdf (List.map UInt8.toNat ck.toList)
          (Rfc7748.x25519 (List.map UInt8.toNat priv.toList) (List.map UInt8.toNat epub.toList)) 2)[0]!)
        (mixHashSpec (List.map UInt8.toNat h.toList) (((msg.toList.drop 40).take 48).map UInt8.toNat))
        12 pt2 hlen28 hdh2 hpt2_eq''
    have hh3_eq : _ = mixHashSpec
        (mixHashSpec (List.map UInt8.toNat h.toList) (((msg.toList.drop 40).take 48).map UInt8.toNat))
        (((msg.toList.drop 88).take 28).map UInt8.toNat) :=
      h_mixHash_2.trans (by
        rw [List.map_append, hh2_eq']
        congr 3
        (try clear h_mixDh); (try clear hkdf1); (try clear h_openReleased); (try clear h_mixHash); (try clear h_mixDh_2); (try clear h_m2); (try clear hkdf2); (try clear h_openReleased_2); (try clear hop1); (try clear hh2_eq); (try clear hh2_eq'); (try clear hop2); (try clear hpt1_eq'); (try clear hpt1_eq''); (try clear hpt2_eq'); (try clear hpt2_eq''); (try clear hpt1_eq); (try clear hpt2_eq); (try clear hpt1_take); (try clear hck1_eq); (try clear hk1_eq); (try clear hck2_eq); (try clear hk2_eq); (try clear hdh1); (try clear hdh2); try assumption)
    rw [hck1_eq] at hck2_eq
    simp only [initOpen.Post]
    have h_ex1 : ∃ peer1 ck2 h2,
        openPartSpec Rfc7748.x25519 (List.map UInt8.toNat priv.toList)
          (List.map UInt8.toNat epub.toList) (((msg.toList.drop 40).take 48).map UInt8.toNat)
          (List.map UInt8.toNat ck.toList) (List.map UInt8.toNat h.toList) 32 = some (peer1, ck2, h2) ∧
        (openPartSpec Rfc7748.x25519 (List.map UInt8.toNat priv.toList) peer1
          (((msg.toList.drop 88).take 28).map UInt8.toNat) ck2 h2 12).isSome = true :=
      ⟨pt1, _, _, hop1, by rw [hop2]; try trivial⟩
    exact ⟨⟨fun _ => h_ex1, fun _ => trivial⟩,
      fun _ => ⟨pt1, _, _, pt2, _, _, hop1, hop2, hpt1_take, hpt2_take, hck2_eq, hh3_eq⟩⟩)
  all_goals
    (try clear h_mixDh); (try clear h_openReleased); (try clear h_mixHash)
    (try clear h_mixDh_2); (try clear h_openReleased_2); (try clear h_mixHash_2)
    have hne40 : ¬(40 = 0 ∧ 48 = msg.toList.length) := fun h => absurd h.1 (by decide)
    have hne88 : ¬(88 = 0 ∧ 28 = msg.toList.length) := fun h => absurd h.1 (by decide)
    have hsub48 : 88 - 40 = 48 := rfl
    have hsub28 : 116 - 88 = 28 := rfl
    (try simp only [initOpen.Pre, mixDh.Pre, openReleased.Pre, mixHash.Pre,
      Slice.len, Slice.toList_toVector, Nat.zero_add, sizeMax_eq,
      hsub48, hsub28, hne40, hne88, ite_false] at *)
    all_goals
      first
        | done
        | exact True.intro
        | omega
        | (have hlen_sub : ∀ (s : Slice UInt8) (n m : Nat),
              s.toList = List.take n (List.drop m msg.toList) → n ≤ 65536 →
              s.toList.length ≤ 65536 := fun s n m hs hn => by
            rw [hs]; exact Nat.le_trans (List.length_take_le n _) hn
           first
             | (refine hlen_sub _ 48 40 ?_ (by omega) <;> assumption)
             | (refine hlen_sub _ 28 88 ?_ (by omega) <;> assumption))

-- Open the initiation `msg` of 148 bytes, whose MACs are already checked, to the responder whose
-- private and public keys are `priv` and `pub`, and keep what the response needs in `init`: false
-- when its length is wrong, a shared secret is zero or a tag does not hold.
set_option mp.autoProve false in
public mp def consumeInit (priv : &Arr (Secret UInt8) 32) (pub : &Arr UInt8 32) (msg : &[UInt8])
    (init : &mut Init)
    ensures
      (result = true ↔
        (consumeInitSpec Rfc7748.x25519 (priv.toList.map UInt8.toNat) (pub.toList.map UInt8.toNat)
          (msg.toList.map UInt8.toNat)).isSome = true) ∧
      (result = true →
        consumeInitSpec Rfc7748.x25519 (priv.toList.map UInt8.toNat) (pub.toList.map UInt8.toNat)
          (msg.toList.map UInt8.toNat) = some init'.toSpec) : Bool := do
  if msg.len != initiationLen then
    return false
  let mut ck0 : Arr UInt8 32 := .replicate _ 0
  initStart (&pub) msg (&mut init.epub) (&mut ck0) (&mut init.h)
  let mut ck : Arr (Secret UInt8) 32 := ck0
  let mut stamp : Arr UInt8 32 := .replicate _ 0
  if !initOpen (&priv) msg (&init.epub) (&mut ck) (&mut init.h) (&mut init.peer) (&mut stamp) then
    return false
  for i in 0...<12 invariant pref _ =>
      init'.peer = init.peer ∧ init'.h = init.h ∧ init'.epub = init.epub ∧
      ∀ (j : Nat) (_ : j < 12), j < pref.length → init'.stamp[j] = stamp[j] do
    init.stamp[i] := stamp[i]
  init.ck := ck
  init.sender := msg[4].toUInt64 ||| (msg[5].toUInt64 <<< 8) ||| (msg[6].toUInt64 <<< 16) |||
    (msg[7].toUInt64 <<< 24)
  return true

mp prove consumeInit by
  mp_vcgen
  mp_case post.then =>
    try simp only [consumeInit.Post, consumeInitSpec, bne_iff_ne, ne_eq] at *
    have hne : (msg.toList.map UInt8.toNat).length ≠ initiationLen := by
      simpa [initiationLen] using h_then
    try simp only [hne, Bool.false_eq_true, false_implies]
  mp_case post.else.then =>
    try simp only [consumeInit.Post, consumeInitSpec, initStart.Post, initOpen.Post,
      bne_iff_ne, ne_eq, Slice.toList_toVector, true_and, ite_true] at *
    have hlen : msg.toList.length = initiationLen := by
      simpa [initiationLen] using Decidable.not_not.mp h_else
    have hlen_nat : (msg.toList.map UInt8.toNat).length = initiationLen := by
      simp only [List.length_map, hlen]
    have hs1 : _ = List.take 32 (List.drop 8 msg.toList) :=
      h_initStart.1.trans (by
        congr 2
        (try clear h_initStart h_initOpen h_then h_else hlen hlen_nat)
        try assumption)
    refine ⟨⟨fun h => by simp_all, fun h => ?_⟩, fun h => by simp_all⟩
    try simp only [hlen_nat, not_true_eq_false, ite_false] at h
    rw [← List.map_drop, ← List.map_take, ← hs1, ← h_initStart.2.1, ← h_initStart.2.2] at h
    split at h
    · simp at h
    · next peer1 ck2 h2 heq1 =>
      split at h
      · simp at h
      · have h_op : _ = true := h_initOpen.1.mpr ⟨peer1, ck2, h2,
          by simp_all [← List.map_drop, ← List.map_take],
          by simp_all [← List.map_drop, ← List.map_take]⟩
        rw [h_op] at h_then
        simp at h_then
  mp_case loop_entry =>
    first | exact ⟨rfl, rfl, rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩ | (try (simp at *; omega))
  mp_case loop_step =>
    first
      | (simp only [sizeMax]; omega)
      | (exfalso; omega)
      | (obtain ⟨rfl, -⟩ := Range.split_usize hsplit
         try simp only [List.length_append, List.length_singleton] at *
         refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, fun j hj hlt => ?_⟩
         rw [Vector.getElem_set]
         split
         · subst_vars; rfl
         · have _h1 := (Range.split_usize hsplit).1
           exact hinv.2.2.2 j hj (by omega))
  mp_case loop_exit =>
    try simp only [consumeInit.Post, initStart.Post, initOpen.Post, Init.toSpec,
      length_range_usize, Slice.toList_toVector, true_and, ite_true] at *
    have hlen : msg.toList.length = initiationLen := by
      simpa [initiationLen] using bool_not_bang h_else
    have hlen_nat : (msg.toList.map UInt8.toNat).length = initiationLen := by
      simp only [List.length_map, hlen]
    have hs1 : _ = List.take 32 (List.drop 8 msg.toList) :=
      h_initStart.1.trans (by
        congr 2
        (try clear h_initStart h_initOpen h_then h_else hlen hlen_nat hinv)
        try assumption)
    have ⟨peer1, ck2, h2, stamp1, ck3, h3, hop1, hop2, hpeer, hstamp, hck, hh⟩ :=
      h_initOpen.2 (bool_not_bang ‹¬(!_) = true›)
    have hstamp_eq : List.map UInt8.toNat (Vector.toList init'.stamp) = stamp1 := by
      rw [← hstamp]
      congr 1
      apply List.ext_getElem
      · simp only [List.length_take, Vector.length_toList]; omega
      · intro j hj1 hj2
        have hj12 : j < 12 := by (try simp only [Vector.length_toList] at hj1); omega
        have := hinv.2.2.2 j hj12 hj12
        simpa [Vector.getElem_toList] using this
    have hsender : (msg.toVector[4].toUInt64 ||| (msg.toVector[5].toUInt64 <<< 8) |||
        (msg.toVector[6].toUInt64 <<< 16) ||| (msg.toVector[7].toUInt64 <<< 24)).toNat =
        decodeLE4Spec ((List.take 4 (List.drop 4 (List.map UInt8.toNat msg.toList)))) := by
      rw [u64_lor_le4]
      simp only [decodeLE4Spec, ← List.map_drop, ← List.map_take]
      have _hd4 : (List.take 4 (List.drop 4 msg.toList)).length = 4 := by
        simp [initiationLen] at *; omega
      have g0 : (List.map UInt8.toNat (List.take 4 (List.drop 4 msg.toList)))[0]! = msg.toVector[4].toNat := by
        rw [getElem!_pos _ 0 (by simp only [List.length_map, List.length_take, List.length_drop, hlen, initiationLen]; omega)]
        try simp [← Slice.toList_toVector]
      have g1 : (List.map UInt8.toNat (List.take 4 (List.drop 4 msg.toList)))[1]! = msg.toVector[5].toNat := by
        rw [getElem!_pos _ 1 (by simp only [List.length_map, List.length_take, List.length_drop, hlen, initiationLen]; omega)]
        try simp [← Slice.toList_toVector]
      have g2 : (List.map UInt8.toNat (List.take 4 (List.drop 4 msg.toList)))[2]! = msg.toVector[6].toNat := by
        rw [getElem!_pos _ 2 (by simp only [List.length_map, List.length_take, List.length_drop, hlen, initiationLen]; omega)]
        try simp [← Slice.toList_toVector]
      have g3 : (List.map UInt8.toNat (List.take 4 (List.drop 4 msg.toList)))[3]! = msg.toVector[7].toNat := by
        rw [getElem!_pos _ 3 (by simp only [List.length_map, List.length_take, List.length_drop, hlen, initiationLen]; omega)]
        try simp [← Slice.toList_toVector]
      rw [g0, g1, g2, g3]
      rfl
    have hspec : consumeInitSpec Rfc7748.x25519 (List.map UInt8.toNat priv.toList)
        (List.map UInt8.toNat pub.toList) (List.map UInt8.toNat msg.toList) =
        some (InitSpec.mk peer1 stamp1 ck3 h3
          (List.map UInt8.toNat ((msg.toList.drop 8).take 32))
          (decodeLE4Spec (List.take 4 (List.drop 4 (List.map UInt8.toNat msg.toList))))) := by
      try simp only [consumeInitSpec, hlen_nat, ne_eq, not_true_eq_false, ite_false]
      rw [← List.map_drop, ← List.map_take, ← hs1, ← h_initStart.2.1, ← h_initStart.2.2]
      simp_all [← List.map_drop, ← List.map_take]
    refine ⟨⟨fun _ => by simp only [hspec, Option.isSome_some], fun _ => True.intro⟩, fun _ => ?_⟩
    rw [hspec]
    congr 1
    try simp_all [hinv.1, hinv.2.1, hinv.2.2.1, List.map_drop, List.map_take]
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    try have := msg.bounded
    (try have h_st : ({ start := 0, len := msg.toList.length, bounded := ‹_› } : Slice UInt8).start = 0 := rfl)
    (try simp_all [consumeInit.Pre, initStart.Pre, initOpen.Pre,
      bne_iff_ne, ne_eq, UInt64.reduceToNat, Scalar.toNat_u64,
      Scalar.toNat_usize, Slice.len, sizeMax_eq])
    first | done | exact True.intro | omega | (exfalso; simp_all [initiationLen]; omega)

/-- `a` is strictly later than `b` in 12-byte big-endian (TAI64N) order. -/
@[expose] public def stampAfterSpec (a b : List UInt8) : Prop :=
  ∃ i < 12, (∀ j < i, a[j]! = b[j]!) ∧ b[i]! < a[i]!

/-- `stampAfterSpec` is irreflexive. -/
public theorem stampAfterSpec_irrefl (a : List UInt8) : ¬ stampAfterSpec a a := by
  rintro ⟨i, -, -, hlt⟩
  exact Nat.lt_irrefl _ hlt

/-- `stampAfterSpec` is transitive. -/
public theorem stampAfterSpec_trans {a b c : List UInt8}
    (hab : stampAfterSpec b a) (hbc : stampAfterSpec c b) : stampAfterSpec c a := by
  rcases hab with ⟨i, hi, heq1, hlt1⟩
  rcases hbc with ⟨k, hk, heq2, hlt2⟩
  by_cases hik : i < k
  · refine ⟨i, hi, fun j hj => (heq2 j (Nat.lt_trans hj hik)).trans (heq1 j hj), ?_⟩
    rw [heq2 i hik]; exact hlt1
  · by_cases hki : k < i
    · refine ⟨k, hk, fun j hj => (heq2 j hj).trans (heq1 j (Nat.lt_trans hj hki)), ?_⟩
      rw [← heq1 k hki]; exact hlt2
    · have : i = k := Nat.le_antisymm (Nat.not_lt.mp hki) (Nat.not_lt.mp hik)
      subst this
      exact ⟨i, hi, fun j hj => (heq2 j hj).trans (heq1 j hj), Nat.lt_trans hlt1 hlt2⟩

-- Whether the timestamp `a` is later than `b`: the first byte in which they differ is larger in
-- `a`, both being big-endian.
set_option mp.autoProve false in
public mp def stampAfter (a b : &Arr UInt8 12)
    ensures result = true ↔ stampAfterSpec a.toList b.toList : Bool := do
  let mut decided := false
  let mut later := false
  for i in 0...<12 invariant pref _ =>
      (decided' = false → (∀ j < pref.length, a[j]! = b[j]!) ∧ later' = false) ∧
      (decided' = true → ∃ i < pref.length, (∀ j < i, a[j]! = b[j]!) ∧
        a[i]! ≠ b[i]! ∧ (later' = true ↔ b[i]! < a[i]!)) do
    if !decided && a[i] != b[i] then
      decided := true
      later := a[i] > b[i]
  return later

mp prove stampAfter by
  mp_vcgen
  mp_case loop_entry =>
    exact ⟨fun _ => ⟨fun j hj => by simp at hj, rfl⟩, fun h => by simp at h⟩
  mp_case loop_step.i.then.then =>
    first
      | (obtain ⟨rfl, -⟩ := Range.split_usize ‹_ = _ ++ _ :: _›; omega)
      | (obtain ⟨rfl, -⟩ := Range.split_usize hsplit
         try simp only [List.length_append, List.length_singleton, decide_eq_true_eq] at *
         refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
         have hpre : ∀ j < pref.length, a[j]! = b[j]! :=
           (hinv.1 (by cases decided' <;> first | rfl | simp_all)).1
         have hne : a[pref.length]! ≠ b[pref.length]! := by
           rw [getElem!_pos a pref.length (by (try simp); omega),
               getElem!_pos b pref.length (by (try simp); omega)]
           try simp only [bne_iff_ne, ne_eq] at *
           assumption
         refine ⟨pref.length, by omega, hpre, hne, ?_⟩
         rw [getElem!_pos a pref.length (by (try simp); omega),
             getElem!_pos b pref.length (by (try simp); omega)]
         try simp only [gt_iff_lt, decide_eq_true_eq]
         first | done | exact Iff.rfl | (simp only [UInt8.lt_iff_toNat_lt]; exact Iff.rfl))
  mp_case loop_step.i.else.then =>
    first
      | (exfalso; cases ‹false = true›)
      | (obtain ⟨rfl, -⟩ := Range.split_usize ‹_ = _ ++ _ :: _›; first | omega | (exfalso; omega))
  mp_case loop_step =>
    first
      | (obtain ⟨rfl, -⟩ := Range.split_usize ‹_ = _ ++ _ :: _›; first | omega | (exfalso; omega))
      | (obtain ⟨rfl, -⟩ := Range.split_usize hsplit
         try simp only [List.length_append, List.length_singleton] at *
         have hlt12 : pref.length < 12 := by
           have := Range.split_usize hsplit; omega
         refine ⟨fun hdec => ?_, fun hdec => ?_⟩
         · have hdec' : decided' = false := by
             cases decided'
             · rfl
             · exfalso
               try simp only [Bool.not_eq_true'] at *
               first | contradiction | cases hdec | decide
           have hpre : (∀ j < pref.length, a[j]! = b[j]!) ∧ later' = false := by
             first | exact hinv.1 | exact (hinv.1 hdec')
           refine ⟨fun j hj => ?_, hpre.2⟩
           have hji : j = pref.length ∨ j < pref.length := by omega
           rcases hji with rfl | hjlt
           · first
               | (exfalso; rw [hdec'] at h_else; simp at h_else)
               | (have heq : a[pref.length] = b[pref.length] := by
                    try simp only [bne_iff_ne, ne_eq, Decidable.not_not] at *
                    assumption
                  rw [getElem!_pos a pref.length hlt12,
                      getElem!_pos b pref.length hlt12]
                  exact heq)
           · exact hpre.1 j hjlt
         · have hdec' : decided' = true := by
             cases decided'
             · exfalso
               try simp only [Bool.not_eq_true'] at *
               first | contradiction | cases hdec | decide
             · rfl
           have h2 : ∃ i, i < pref.length ∧ (∀ j < i, a[j]! = b[j]!) ∧
               a[i]! ≠ b[i]! ∧ (later' = true ↔ b[i]! < a[i]!) := by
             first | exact hinv.2 | exact hinv.2 hdec'
           rcases h2 with ⟨k, hk, hpre, hne, hiff⟩
           exact ⟨k, by omega, hpre, hne, hiff⟩)
  mp_case loop_exit =>
    try simp only [stampAfter.Post, stampAfterSpec, length_range_usize] at *
    by_cases hdec : decided' = false
    · have hpre := hinv.1 hdec
      rw [hpre.2]
      constructor
      · intro h; cases h
      · rintro ⟨k, hk, -, hlt⟩
        have heq := hpre.1 k hk
        have ha_k : a.toList[k]! = a[k]! := by
          rw [getElem!_pos a.toList k (by (try simp); omega), getElem!_pos a k (by (try simp); omega)]
          simp [Vector.getElem_toList]
        have hb_k : b.toList[k]! = b[k]! := by
          rw [getElem!_pos b.toList k (by (try simp); omega), getElem!_pos b k (by (try simp); omega)]
          simp [Vector.getElem_toList]
        rw [ha_k, hb_k, heq] at hlt
        exact False.elim (Nat.lt_irrefl _ hlt)
    · have hdec_t : decided' = true := by cases decided' <;> simp_all
      rcases hinv.2 hdec_t with ⟨i, hi, hpre, hne, hiff⟩
      rw [hiff]
      constructor
      · intro hlt
        have ha_i : a[i]! = a.toList[i]! := by
          rw [getElem!_pos a i (by (try simp); omega), getElem!_pos a.toList i (by (try simp); omega)]
          simp [Vector.getElem_toList]
        have hb_i : b[i]! = b.toList[i]! := by
          rw [getElem!_pos b i (by (try simp); omega), getElem!_pos b.toList i (by (try simp); omega)]
          simp [Vector.getElem_toList]
        refine ⟨i, hi, fun j hj => ?_, by rw [← ha_i, ← hb_i]; exact hlt⟩
        have ha_j : a.toList[j]! = a[j]! := by
          rw [getElem!_pos a.toList j (by (try simp); omega), getElem!_pos a j (by (try simp); omega)]
          simp [Vector.getElem_toList]
        have hb_j : b.toList[j]! = b[j]! := by
          rw [getElem!_pos b.toList j (by (try simp); omega), getElem!_pos b j (by (try simp); omega)]
          simp [Vector.getElem_toList]
        rw [ha_j, hb_j]
        exact hpre j hj
      · rintro ⟨k, hk, hprek, hltk⟩
        have heq_list : ∀ m < 12, a[m]! = a.toList[m]! ∧ b[m]! = b.toList[m]! := fun m hm => by
          rw [getElem!_pos a m (by (try simp); exact hm), getElem!_pos a.toList m (by (try simp); exact hm),
              getElem!_pos b m (by (try simp); exact hm), getElem!_pos b.toList m (by (try simp); exact hm)]
          simp [Vector.getElem_toList]
        by_cases hik : i < k
        · have := (heq_list i hi); have := hprek i hik; exact absurd (by simp_all) hne
        · by_cases hki : k < i
          · have := heq_list k hk; have := hpre k hki; simp_all
            try exact absurd hltk (Nat.lt_irrefl _)
          · have : i = k := by omega
            subst this; have := heq_list i hi; simp_all
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    (try simp [stampAfter.Pre] at *)
    first | done | exact True.intro | omega

/-! ## Writing the response -/

-- The empty message of the response under `k`, sealed into `tag` with the additional data that is
-- the hash `h` with `τ` mixed into it: false when it does not fit. The hash is released, since the
-- initiator computes it from the same values and it is only additional data.
set_option mp.autoProve false in
mp def sealEmpty (h : &Arr UInt8 32) (tau : &Arr (Secret UInt8) 32) (k : &Arr (Secret UInt8) 32)
    (tag : &mut [UInt8]) requires 16 ≤ tag.len
    ensures
      result = true →
        (tag'.toList.take 16).map UInt8.toNat =
          Rfc8439.aeadSeal (k.toList.map UInt8.toNat) (wgNonceSpec 0)
            (mixHashSpec (h.toList.map UInt8.toNat) (tau.toList.map UInt8.toNat)) [] : Bool := do
  let mut mixed : Arr (Secret UInt8) 32 := .replicate _ 0
  for i in 0...<32 invariant pref _ =>
      ∀ (j : Nat) (_ : j < 32), j < pref.length → mixed'[j] = h[j] do
    mixed[i] := h[i]
  Blake2s.mixHash (&mut mixed) (&tau[0...<32])
  let mut aad : Arr UInt8 32 := .replicate _ 0
  for i in 0...<32 invariant pref _ =>
      ∀ (j : Nat) (_ : j < 32), j < pref.length → aad'[j] = mixed[j] do
    aad[i] := declassify mixed[i]
  let none : Arr UInt8 1 := #v[0]
  return sealMsg (&k) 0 (&aad[0...<32]) (&none[0...<0]) tag

mp prove sealEmpty by
  mp_vcgen
  mp_norm
  mp_case loop_entry =>
    first | exact ⟨rfl, rfl, rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩ | (try (simp at *; omega))
  mp_case loop_step =>
    first
      | (simp only [sizeMax]; omega)
      | (exfalso; omega)
      | (obtain ⟨rfl, -⟩ := Range.split_usize hsplit
         try simp only [List.length_append, List.length_singleton] at *
         intro j hj hlt
         rw [Vector.getElem_set]
         split
         · subst_vars; rfl
         · have _h1 := (Range.split_usize hsplit).1
           exact hinv j hj (by omega))
  mp_case loop_exit =>
    first
      | (have := tag.bounded; simp only [sizeMax] at *; omega)
      | (constructor <;> first | exact Nat.le_refl _ | simp [*])
      | (simp only [sealMsg.Post, length_range_usize, Nat.zero_add, Nat.sub_zero,
           Slice.len, Slice.toList_ofVector, Slice.toList_toVector,
           ite_true, and_self] at *
         intro h_res
         have h_seal' := h_sealMsg h_res
         have hm_eq : Vector.toList mixed' = h.toList := by
           apply List.ext_getElem
           · simp
           · intro j hj1 _
             have hj32 : j < 32 := by simp at hj1; exact hj1
             simpa [Vector.getElem_toList] using ‹∀ (j : Nat) (_ : j < 32), j < 32 → mixed'[j] = h[j]› j hj32 hj32
         have haad_map : List.map UInt8.toNat aad'.toList =
             mixHashSpec (h.toList.map UInt8.toNat) (tau.toList.map UInt8.toNat) := by
           have h_mh := h_mixHash
           simp only [Blake2s.mixHash.Post] at h_mh
           have haad_b : ∃ v : Vector UInt8 32, aad'.toList = v.toList ∧
               List.map UInt8.toNat v.toList =
                 mixHashSpec (h.toList.map UInt8.toNat) (tau.toList.map UInt8.toNat) :=
             ⟨_, List.ext_getElem (by simp) (fun j hj1 _ => by
                have hj32 : j < 32 := by simp at hj1; exact hj1
                simpa [Vector.getElem_toList] using hinv j hj32 hj32),
              by simp only [*, mixHashSpec, List.map_append]⟩
           rcases haad_b with ⟨v, hv1, hv2⟩
           rw [hv1, hv2]
         have hne0' : ¬(True ∧ 0 = 1) := fun h => absurd h.2 (by decide)
         simp only [hne0', ↓reduceIte, List.drop_zero, List.take_zero] at *
         simp only [*] at h_seal'
         simpa [*] using h_seal')
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    try have := tag.bounded
    (try simp_all [sealEmpty.Pre, Blake2s.mixHash.Pre, sealMsg.Pre,
      Slice.len, Slice.toList_toVector, Vector.length_toList,
      Scalar.toNat_usize, sizeMax_eq])
    first | done | exact True.intro | omega

-- The head of the response to `init` in `msg`: its type, the responder's index `index`, the
-- initiator's index and the public key of the ephemeral private key `eph`, with the hash and the
-- chaining key after the public key into `h` and `ck`.
set_option mp.autoProve false in
mp def respHead (eph : &Arr (Secret UInt8) 32) (init : &Init) (index : UInt64)
    (msg : &mut Arr UInt8 256) (h : &mut Arr UInt8 32) (ck : &mut Arr (Secret UInt8) 32)
    ensures
      (msg'.toList.take 44).map UInt8.toNat =
        [2, 0, 0, 0] ++ le4Spec index ++ le4Spec init.sender.toNat ++
          pkOf Rfc7748.x25519 (eph.toList.map UInt8.toNat) ∧
      h'.toList.map UInt8.toNat =
        mixHashSpec (init.h.toList.map UInt8.toNat)
          (pkOf Rfc7748.x25519 (eph.toList.map UInt8.toNat)) ∧
      ck'.toList.map UInt8.toNat =
        (Rfc7693.kdf (init.ck.toList.map UInt8.toNat)
          (pkOf Rfc7748.x25519 (eph.toList.map UInt8.toNat)) 1)[0]! : Unit := do
  let mut epub : Arr UInt8 32 := .replicate _ 0
  publicKey (&eph) (&mut epub)
  msg[0] := 2
  msg[1] := 0
  msg[2] := 0
  msg[3] := 0
  putLE4 (&mut msg) 4 index
  putLE4 (&mut msg) 8 init.sender
  for i in 0...<32 invariant pref _ =>
      (msg'.toList.take 12).map UInt8.toNat =
        [2, 0, 0, 0] ++ le4Spec index.toNat ++ le4Spec init.sender.toNat ∧
      ∀ (j : Nat) (_ : j < 32), j < pref.length → msg'[12 + j] = epub[j] do
    msg[12 + i] := epub[i]
  h := init.h
  Blake2s.mixHash (&mut h) (&epub[0...<32])
  let start : Arr (Secret UInt8) 32 := init.ck
  kdf1 (&start) (&epub[0...<32]) (&mut ck)

mp prove respHead by
  mp_vcgen
  mp_norm
  mp_case loop_entry =>
    refine ⟨?_, fun j _ hj => by simp at hj⟩
    simp only [putLE4.Post] at h_putLE4 h_putLE4_2
    rcases h_putLE4 with ⟨h_p1, h_t1, -⟩
    rcases h_putLE4_2 with ⟨h_p2, h_t2, -⟩
    rw [show 12 = 8 + 4 by rfl, List.take_add, List.map_append, h_p2]
    congr 1
    rw [h_t2, show 8 = 4 + 4 by rfl, List.take_add, List.map_append, h_p1]
    congr 1
    rw [h_t1]
    apply List.ext_getElem
    · simp
    · intro k hk1 _
      have hk4 : k < 4 := by simp at hk1; exact hk1
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
        simp [Vector.getElem_toList]
  mp_case loop_step =>
    first
      | ((try obtain ⟨rfl, -⟩ := Range.split_usize ‹_ = _ ++ _ :: _›)
         (try simp only [Scalar.bound_usize, Scalar.toNat_usize, sizeMax_eq] at *)
         first | omega | (exfalso; omega))
      | (obtain ⟨rfl, -⟩ := Range.split_usize hsplit
         simp only [List.length_append, List.length_singleton,
           Scalar.toNat_usize, Scalar.bound_usize, sizeMax_eq] at *
         refine ⟨?_, fun j hj hlt => ?_⟩
         · rw [← hinv.1]
           with_reducible congr 1
           rw [Vector.toList_set, List.take_set_of_le (by omega)]
         · rw [Vector.getElem_set]
           split
           · have : pref.length = j := by omega
             subst this; rfl
           · exact hinv.2 j hj (by omega)
         done)
  mp_case loop_exit =>
    first
      | (simp only [sizeMax]; omega)
      | (simp only [publicKey.Post, Blake2s.mixHash.Post, kdf1.Post,
           length_range_usize, Nat.sub_zero, and_self, ite_true] at *
         have h_m44 : (msg'.toList.take 44).map UInt8.toNat =
             [2, 0, 0, 0] ++ le4Spec index.toNat ++ le4Spec init.sender.toNat ++
               pkOf Rfc7748.x25519 (List.map UInt8.toNat eph.toList) := by
           have h_app : (msg'.toList.take 44).map UInt8.toNat =
               (msg'.toList.take 12).map UInt8.toNat ++ ((msg'.toList.drop 12).take 32).map UInt8.toNat := by
             rw [show 44 = 12 + 32 by rfl, List.take_add, List.map_append]
           have h_32 : ((msg'.toList.drop 12).take 32).map UInt8.toNat =
               pkOf Rfc7748.x25519 (List.map UInt8.toNat eph.toList) := by
             simp only [pkOf]
             rw [← h_publicKey]
             with_reducible congr 1
             apply List.ext_getElem
             · simp
             · intro j hj1 hj2
               have hj32 : j < 32 := by simp at hj1; exact hj1
               have := hinv.2 j hj32 hj32
               simpa [Vector.getElem_toList] using this
           rw [h_app, hinv.1, h_32]
         refine ⟨h_m44, ?_, ?_⟩
         · simp only [mixHashSpec, h_mixHash, ← h_publicKey, pkOf]
           congr 2
           rw [List.map_append]
           with_reducible congr 1
           exact congrArg (List.map UInt8.toNat) (by assumption)
         · have h_k1 := congrArg (·[0]!) h_kdf1
           simp only [List.getElem!_cons_zero] at h_k1
           rw [h_k1]
           simp only [← h_publicKey, pkOf]
           congr 2
           exact congrArg (List.map UInt8.toNat) (by assumption))
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    (try simp_all only [respHead.Pre, publicKey.Pre, putLE4.Pre, Blake2s.mixHash.Pre,
      kdf1.Pre, Nat.sub_zero, and_self, ite_true,
      Slice.len, Vector.length_toList, Scalar.toNat_usize, Scalar.bound_usize, sizeMax])
    (try have := congrArg List.length ‹Slice.toList _ = Vector.toList _›)
    (try simp only [Vector.length_toList] at *)
    first | done | exact True.intro | omega

-- Mix the two shared secrets of `eph` with the initiator's ephemeral and static keys, and the
-- pre-shared key `psk`, into the chaining key `ck`, and seal the empty message into bytes 44 to 60
-- of `msg` with the hash `h`: false when a shared secret is zero.
set_option mp.autoProve false in
mp def respMix (eph psk : &Arr (Secret UInt8) 32) (init : &Init) (h : &Arr UInt8 32)
    (msg : &mut Arr UInt8 256) (ck : &mut Arr (Secret UInt8) 32)
    ensures
      result = true →
        isZeroBytes (Rfc7748.x25519 (eph.toList.map UInt8.toNat) (init.epub.toList.map UInt8.toNat)) = false ∧
        isZeroBytes (Rfc7748.x25519 (eph.toList.map UInt8.toNat) (init.peer.toList.map UInt8.toNat)) = false ∧
        (let ck2 := (Rfc7693.kdf (ck.toList.map UInt8.toNat)
          (Rfc7748.x25519 (eph.toList.map UInt8.toNat) (init.epub.toList.map UInt8.toNat)) 1)[0]!
         let ck3 := (Rfc7693.kdf ck2
          (Rfc7748.x25519 (eph.toList.map UInt8.toNat) (init.peer.toList.map UInt8.toNat)) 1)[0]!
         let ks3 := Rfc7693.kdf ck3 (psk.toList.map UInt8.toNat) 3
         ck'.toList.map UInt8.toNat = ks3[0]! ∧
         msg'.toList.take 44 = msg.toList.take 44 ∧
         ((msg'.toList.drop 44).take 16).map UInt8.toNat =
           Rfc8439.aeadSeal ks3[2]! (wgNonceSpec 0)
             (mixHashSpec (h.toList.map UInt8.toNat) ks3[1]!) []) : Bool := do
  if !mixDh1 (&mut ck) (&eph) (&init.epub) then
    return false
  if !mixDh1 (&mut ck) (&eph) (&init.peer) then
    return false
  let mut tau : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut k : Arr (Secret UInt8) 32 := .replicate _ 0
  let last : Arr (Secret UInt8) 32 := ck
  kdf3 (&last) (&psk[0...<32]) (&mut ck) (&mut tau) (&mut k)
  return sealEmpty (&h) (&tau) (&k) (&mut msg[44...<60])

private theorem respMix_post_helper
    {msg msg' : Vector UInt8 256} {x : Slice UInt8} {b : Vector UInt8 x.len}
    {ck' tau k : Vector UInt8 32}
    {ks3 : List (List Nat)} {ad : List Nat}
    (hx : x.toList = List.take (60 - 44) (List.drop 44 msg.toList))
    (hmsg' : msg'.toList = List.take 44 msg.toList ++ b.toList ++ List.drop (44 + (60 - 44)) msg.toList)
    (hck' : ck'.toList.map UInt8.toNat = ks3[0]!)
    (htau : tau.toList.map UInt8.toNat = ks3[1]!)
    (hk : k.toList.map UInt8.toNat = ks3[2]!)
    (hs : (List.take 16 b.toList).map UInt8.toNat =
      Rfc8439.aeadSeal (k.toList.map UInt8.toNat) (wgNonceSpec 0)
        (mixHashSpec ad (tau.toList.map UInt8.toNat)) []) :
    ck'.toList.map UInt8.toNat = ks3[0]! ∧
    msg'.toList.take 44 = msg.toList.take 44 ∧
    ((msg'.toList.drop 44).take 16).map UInt8.toNat =
      Rfc8439.aeadSeal ks3[2]! (wgNonceSpec 0) (mixHashSpec ad ks3[1]!) [] := by
  refine ⟨hck', ?_, ?_⟩
  · have hp : (List.take 44 msg.toList).length = 44 := by
      simp only [List.length_take, Vector.length_toList]; omega
    rw [hmsg', List.append_assoc, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]
  · have hp : (List.take 44 msg.toList).length = 44 := by
      simp only [List.length_take, Vector.length_toList]; omega
    have hb : b.toList.length = 16 := by
      rw [Vector.length_toList, Slice.len, hx, List.length_take, List.length_drop,
        Vector.length_toList]
      omega
    rw [hmsg', List.append_assoc, List.drop_append_of_le_length (by omega),
      List.drop_of_length_le (by omega), List.nil_append,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    rw [← htau, ← hk]
    have hb16 : List.take 16 b.toList = b.toList := List.take_of_length_le (by omega)
    rwa [hb16] at hs

private theorem respMix_full_helper
    {eph psk h ck ck1 ck2 ck' tau k : Vector UInt8 32} {init : Init}
    {msg msg' : Vector UInt8 256} {x_psk x_msg : Slice UInt8}
    {b : Vector UInt8 x_msg.len} {b1 b2 : Bool}
    (h_else : ¬(!b1) = true) (h_else_2 : ¬(!b2) = true)
    (h_mixDh1 :
      (b1 = true ↔
        isZeroBytes (Rfc7748.x25519 (List.map UInt8.toNat eph.toList)
          (List.map UInt8.toNat (Vector.toList init.epub))) = false) ∧
      (b1 = true → List.map UInt8.toNat ck1.toList =
        (Rfc7693.kdf (List.map UInt8.toNat ck.toList)
          (Rfc7748.x25519 (List.map UInt8.toNat eph.toList)
            (List.map UInt8.toNat (Vector.toList init.epub))) 1).head!) ∧
      (b1 = false → ck1 = ck))
    (h_mixDh1_2 :
      (b2 = true ↔
        isZeroBytes (Rfc7748.x25519 (List.map UInt8.toNat eph.toList)
          (List.map UInt8.toNat (Vector.toList init.peer))) = false) ∧
      (b2 = true → List.map UInt8.toNat ck2.toList =
        (Rfc7693.kdf (List.map UInt8.toNat ck1.toList)
          (Rfc7748.x25519 (List.map UInt8.toNat eph.toList)
            (List.map UInt8.toNat (Vector.toList init.peer))) 1).head!) ∧
      (b2 = false → ck2 = ck1))
    (h_kdf3 :
      [List.map UInt8.toNat ck'.toList, List.map UInt8.toNat tau.toList,
        List.map UInt8.toNat k.toList] =
        Rfc7693.kdf (List.map UInt8.toNat ck2.toList) (List.map UInt8.toNat x_psk.toList) 3)
    (hs :
      List.map UInt8.toNat (List.take 16 b.toList) =
        Rfc8439.aeadSeal (List.map UInt8.toNat k.toList) (wgNonceSpec 0)
          (mixHashSpec (List.map UInt8.toNat h.toList) (List.map UInt8.toNat tau.toList)) [])
    (hx_psk : x_psk.toList = psk.toList)
    (hx_msg : x_msg.toList = List.take (60 - 44) (List.drop 44 msg.toList))
    (hmsg' : msg'.toList = List.take 44 msg.toList ++ b.toList ++ List.drop (44 + (60 - 44)) msg.toList) :
    isZeroBytes (Rfc7748.x25519 (eph.toList.map UInt8.toNat) (init.epub.toList.map UInt8.toNat)) = false ∧
    isZeroBytes (Rfc7748.x25519 (eph.toList.map UInt8.toNat) (init.peer.toList.map UInt8.toNat)) = false ∧
    (let ck2_s := (Rfc7693.kdf (ck.toList.map UInt8.toNat)
      (Rfc7748.x25519 (eph.toList.map UInt8.toNat) (init.epub.toList.map UInt8.toNat)) 1)[0]!
     let ck3_s := (Rfc7693.kdf ck2_s
      (Rfc7748.x25519 (eph.toList.map UInt8.toNat) (init.peer.toList.map UInt8.toNat)) 1)[0]!
     let ks3 := Rfc7693.kdf ck3_s (psk.toList.map UInt8.toNat) 3
     ck'.toList.map UInt8.toNat = ks3[0]! ∧
     msg'.toList.take 44 = msg.toList.take 44 ∧
     ((msg'.toList.drop 44).take 16).map UInt8.toNat =
       Rfc8439.aeadSeal ks3[2]! (wgNonceSpec 0) (mixHashSpec (h.toList.map UInt8.toNat) ks3[1]!) []) := by
  have h1 := h_mixDh1.1.mp (bool_not_bang h_else)
  have h2 := h_mixDh1_2.1.mp (bool_not_bang h_else_2)
  have hk1 := h_mixDh1.2.1 (bool_not_bang h_else)
  have hk2 := h_mixDh1_2.2.1 (bool_not_bang h_else_2)
  have hck' := congrArg (·[0]!) h_kdf3
  have htau := congrArg (·[1]!) h_kdf3
  have hk := congrArg (·[2]!) h_kdf3
  simp only [List.getElem!_cons_zero] at hck'
  simp only [List.getElem!_cons_succ, List.getElem!_cons_zero] at htau hk
  have h_psk_eq : List.map UInt8.toNat x_psk.toList = List.map UInt8.toNat psk.toList :=
    congrArg (List.map UInt8.toNat) hx_psk
  rw [h_psk_eq] at hck' htau hk
  have h_head0 : ∀ (l : List (List Nat)), l.head! = l[0]! := fun l => by cases l <;> rfl
  rw [h_head0] at hk1 hk2
  rw [hk2, hk1] at hck' htau hk
  exact ⟨h1, h2, respMix_post_helper hx_msg hmsg' hck' htau hk hs⟩

mp prove respMix by
  mp_vcgen
  mp_case post.then =>
    simp only [respMix.Post] at *; intro h; simp at h
  mp_case post.else.then =>
    simp only [respMix.Post] at *; intro h; simp at h
  mp_case post.else.else =>
    first
      | (simp only [sizeMax]; omega)
      | (refine ⟨by omega, ?_⟩
         simp only [Nat.reduceEqDiff, false_and, ite_false] at *
         have h_x_eq : x.toList = List.take (60 - 44) (List.drop 44 msg.toList) := by assumption
         have h_len := congrArg List.length h_x_eq
         rw [List.length_take, List.length_drop, Vector.length_toList] at h_len
         rw [Slice.toList_ofVector, Vector.length_toList, Slice.len, h_len]
         try omega)
      | (intro h_res
         simp only [mixDh1.Post, kdf3.Post, sealEmpty.Post] at h_mixDh1 h_mixDh1_2 h_kdf3 h_sealEmpty
         simp only [Slice.toList_ofVector, Nat.sub_zero, and_self, ite_true,
           Nat.reduceEqDiff, false_and, ite_false] at *
         with_reducible
           exact respMix_full_helper h_else h_else_2 h_mixDh1 h_mixDh1_2 h_kdf3
             (h_sealEmpty h_res) (by assumption) (by assumption) (by assumption))
  all_goals
    (try simp only [respMix.Pre, mixDh1.Pre, kdf3.Pre, sealEmpty.Pre,
      Slice.len, Nat.sub_zero, and_self, ite_true,
      Nat.reduceEqDiff, false_and, ite_false] at *)
    (try rw [‹x.toList = psk.toList›, Vector.length_toList])
    (try rw [‹x.toList = List.take (60 - 44) (List.drop 44 msg.toList)›,
      List.length_take, List.length_drop, Vector.length_toList])
    first | done | exact True.intro | (try omega)

-- Write the response to `init` of 92 bytes into `msg`, with the responder's index `index`, its
-- ephemeral private key `eph` and the pre-shared key `psk`, and derive the keys of the transport,
-- `send` and `recv`, which are the initiator's receiving and sending keys: false when a shared
-- secret is zero. The response's second MAC is zero.
set_option mp.autoProve false in
public mp def respond (psk eph : &Arr (Secret UInt8) 32) (init : &Init) (index : UInt64)
    (msg : &mut Arr UInt8 256) (send recv : &mut Arr (Secret UInt8) 32)
    ensures
      result = true →
        ∃ resp92 ks kr,
          respMsgSpec Rfc7748.x25519 (pkOf Rfc7748.x25519)
            (psk.toList.map UInt8.toNat) (eph.toList.map UInt8.toNat) init.toSpec index =
              some (resp92, ks, kr) ∧
          (msg'.toList.take 92).map UInt8.toNat = resp92 ∧
          send'.toList.map UInt8.toNat = ks ∧
          recv'.toList.map UInt8.toNat = kr : Bool := do
  let mut h : Arr UInt8 32 := .replicate _ 0
  let mut ck : Arr (Secret UInt8) 32 := .replicate _ 0
  respHead (&eph) (&init) index (&mut msg) (&mut h) (&mut ck)
  if !respMix (&eph) (&psk) (&init) (&h) (&mut msg) (&mut ck) then
    return false
  let mut m : Arr UInt8 16 := .replicate _ 0
  mac1 (&init.peer) (&msg[0...<60]) (&mut m)
  for i in 0...<16 invariant pref _ =>
      (∀ (j : Nat) (_ : j < 60), msg'[j] = msg[j]) ∧
      ∀ (j : Nat) (_ : j < 16), j < pref.length → msg'[60 + j] = m[j] ∧ msg'[76 + j] = 0 do
    msg[60 + i] := m[i]
    msg[76 + i] := 0
  let none : Arr UInt8 1 := #v[0]
  let mut t1 : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut t2 : Arr (Secret UInt8) 32 := .replicate _ 0
  kdf2 (&ck) (&none[0...<0]) (&mut t1) (&mut t2)
  recv := t1
  send := t2
  return true

private theorem respond_loop_exit_helper
    {psk eph h ck ck' t1 t2 : Vector UInt8 32} {init : Init} {index : UInt64}
    {msg_head msg_mix msg' : Vector UInt8 256} {m : Vector UInt8 16}
    {x60 x0 : Slice UInt8} {res_mix : Bool}
    (h_respHead :
      (msg_head.toList.take 44).map UInt8.toNat =
          [2, 0, 0, 0] ++ le4Spec index.toNat ++ le4Spec init.sender.toNat ++
            pkOf Rfc7748.x25519 (eph.toList.map UInt8.toNat) ∧
        h.toList.map UInt8.toNat =
          mixHashSpec (init.h.toList.map UInt8.toNat)
            (pkOf Rfc7748.x25519 (eph.toList.map UInt8.toNat)) ∧
          ck.toList.map UInt8.toNat =
            (Rfc7693.kdf (init.ck.toList.map UInt8.toNat)
              (pkOf Rfc7748.x25519 (eph.toList.map UInt8.toNat)) 1)[0]!)
    (h_respMix :
      res_mix = true →
        isZeroBytes (Rfc7748.x25519 (eph.toList.map UInt8.toNat)
          (init.epub.toList.map UInt8.toNat)) = false ∧
        isZeroBytes (Rfc7748.x25519 (eph.toList.map UInt8.toNat)
          (init.peer.toList.map UInt8.toNat)) = false ∧
        (let ck2_s := (Rfc7693.kdf (ck.toList.map UInt8.toNat)
          (Rfc7748.x25519 (eph.toList.map UInt8.toNat)
            (init.epub.toList.map UInt8.toNat)) 1)[0]!
         let ck3_s := (Rfc7693.kdf ck2_s
          (Rfc7748.x25519 (eph.toList.map UInt8.toNat)
            (init.peer.toList.map UInt8.toNat)) 1)[0]!
         let ks3 := Rfc7693.kdf ck3_s (psk.toList.map UInt8.toNat) 3
         ck'.toList.map UInt8.toNat = ks3[0]! ∧
         msg_mix.toList.take 44 = msg_head.toList.take 44 ∧
         ((msg_mix.toList.drop 44).take 16).map UInt8.toNat =
           Rfc8439.aeadSeal ks3[2]! (wgNonceSpec 0)
             (mixHashSpec (h.toList.map UInt8.toNat) ks3[1]!) []))
    (h_else : ¬(!res_mix) = true)
    (h_mac1 :
      m.toList.map UInt8.toNat =
        Rfc7693.mac (mac1KeySpec init.peer.toList) (x60.toList.map UInt8.toNat))
    (hx60 : x60.toList = List.take 60 (List.drop 0 msg_mix.toList))
    (h_kdf2 :
      [t1.toList.map UInt8.toNat, t2.toList.map UInt8.toNat] =
        Rfc7693.kdf (ck'.toList.map UInt8.toNat) (x0.toList.map UInt8.toNat) 2)
    (hx0 : x0.toList = [])
    (hinv :
      (∀ (j : Nat) (_ : j < 60), msg'[j] = msg_mix[j]) ∧
        ∀ (j : Nat) (_ : j < 16), j < 16 → msg'[60 + j] = m[j] ∧ msg'[76 + j] = 0) :
    ∃ resp92 ks kr,
      respMsgSpec Rfc7748.x25519 (pkOf Rfc7748.x25519)
        (psk.toList.map UInt8.toNat) (eph.toList.map UInt8.toNat) init.toSpec index.toNat =
          some (resp92, ks, kr) ∧
      (msg'.toList.take 92).map UInt8.toNat = resp92 ∧
      t2.toList.map UInt8.toNat = ks ∧
      t1.toList.map UInt8.toNat = kr := by
  have hm := h_respMix (bool_not_bang h_else)
  rcases hm with ⟨hdh1, hdh2, hck, hm44, htag⟩
  have h_take60_eq : List.take 60 msg'.toList = List.take 60 msg_mix.toList := by
    apply List.ext_getElem
    · simp
    · intro j hj1 _
      have hj60 : j < 60 := by simp at hj1; exact hj1
      simpa [Vector.getElem_toList] using hinv.1 j hj60
  have h_take44 : (msg'.toList.take 44).map UInt8.toNat =
      [2, 0, 0, 0] ++ le4Spec index.toNat ++ le4Spec init.sender.toNat ++
        pkOf Rfc7748.x25519 (eph.toList.map UInt8.toNat) := by
    have h1 : msg'.toList.take 44 = msg_mix.toList.take 44 := by
      have h_lhs : msg'.toList.take 44 = (msg'.toList.take 60).take 44 := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      have h_rhs : (msg_mix.toList.take 60).take 44 = msg_mix.toList.take 44 := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [h_lhs, h_take60_eq, h_rhs]
    rw [h1, hm44]
    exact h_respHead.1
  have h_take16 : ((msg'.toList.drop 44).take 16).map UInt8.toNat =
      ((msg_mix.toList.drop 44).take 16).map UInt8.toNat := by
    apply congrArg (List.map UInt8.toNat)
    apply List.ext_getElem
    · simp
    · intro j hj1 _
      have hj16 : j < 16 := by simp at hj1; exact hj1
      simpa [Vector.getElem_toList] using hinv.1 (44 + j) (by omega)
  have hm60 : (msg'.toList.take 60).map UInt8.toNat =
      ([2, 0, 0, 0] ++ le4Spec index.toNat ++ le4Spec init.sender.toNat ++
        pkOf Rfc7748.x25519 (eph.toList.map UInt8.toNat)) ++
        Rfc8439.aeadSeal
          (Rfc7693.kdf
            (Rfc7693.kdf
              (Rfc7693.kdf (ck.toList.map UInt8.toNat)
                (Rfc7748.x25519 (eph.toList.map UInt8.toNat) (init.epub.toList.map UInt8.toNat)) 1)[0]!
              (Rfc7748.x25519 (eph.toList.map UInt8.toNat) (init.peer.toList.map UInt8.toNat)) 1)[0]!
            (psk.toList.map UInt8.toNat) 3)[2]!
          (wgNonceSpec 0)
          (mixHashSpec (h.toList.map UInt8.toNat)
            (Rfc7693.kdf
              (Rfc7693.kdf
                (Rfc7693.kdf (ck.toList.map UInt8.toNat)
                  (Rfc7748.x25519 (eph.toList.map UInt8.toNat) (init.epub.toList.map UInt8.toNat)) 1)[0]!
                (Rfc7748.x25519 (eph.toList.map UInt8.toNat) (init.peer.toList.map UInt8.toNat)) 1)[0]!
              (psk.toList.map UInt8.toNat) 3)[1]!) [] := by
    rw [show 60 = 44 + 16 by rfl, List.take_add, List.map_append, h_take44, h_take16, htag]
  have h_m16 : ((msg'.toList.drop 60).take 16).map UInt8.toNat = m.toList.map UInt8.toNat := by
    with_reducible congr 1
    apply List.ext_getElem
    · simp
    · intro j hj1 _
      have hj16 : j < 16 := by simp at hj1; exact hj1
      simpa [Vector.getElem_toList] using (hinv.2 j hj16 hj16).1
  have h_mac_val : ((msg'.toList.drop 60).take 16).map UInt8.toNat =
      Rfc7693.mac (mac1KeySpec init.peer.toList) ((msg'.toList.take 60).map UInt8.toNat) := by
    rw [h_m16, h_mac1, hx60, List.drop_zero, h_take60_eq]
  have h_z16 : ((msg'.toList.drop 76).take 16).map UInt8.toNat = List.replicate 16 0 := by
    apply List.ext_getElem
    · simp
    · intro j hj1 _
      have hj16 : j < 16 := by simp at hj1; exact hj1
      have hz := (hinv.2 j hj16 hj16).2
      simp only [List.getElem_map, List.getElem_take, List.getElem_drop,
        Vector.getElem_toList, List.getElem_replicate]
      rw [hz]; rfl
  have h_m92 : (msg'.toList.take 92).map UInt8.toNat =
      (msg'.toList.take 60).map UInt8.toNat ++
        Rfc7693.mac (mac1KeySpec init.peer.toList) ((msg'.toList.take 60).map UInt8.toNat) ++
        List.replicate 16 0 := by
    rw [show 92 = 60 + 32 by rfl, List.take_add, List.map_append]
    simp only [show 32 = 16 + 16 by rfl, List.take_add, List.drop_drop, List.map_append,
        ← List.append_assoc, h_mac_val, h_z16]
  rw [hx0] at h_kdf2
  have hk_send : t2.toList.map UInt8.toNat = (Rfc7693.kdf (ck'.toList.map UInt8.toNat) [] 2)[1]! := by
    have h := congrArg (·[1]!) h_kdf2
    simpa [List.getElem!_cons_succ, List.getElem!_cons_zero] using h
  have hk_recv : t1.toList.map UInt8.toNat = (Rfc7693.kdf (ck'.toList.map UInt8.toNat) [] 2)[0]! := by
    have h := congrArg (·[0]!) h_kdf2
    simpa [List.getElem!_cons_zero] using h
  rw [hm60, h_respHead.2.1, h_respHead.2.2, mac1KeySpec, labelKeySpec] at h_m92
  simp only [respMsgSpec, Init.toSpec, mac1NatSpec, hdh1, hdh2, Bool.false_eq_true, ite_false]
  refine ⟨_, _, _, rfl, h_m92, ?_, ?_⟩
  · rw [hk_send, hck, h_respHead.2.2]
  · rw [hk_recv, hck, h_respHead.2.2]

mp prove respond by
  mp_vcgen
  mp_case post.then =>
    simp only [respond.Post] at *; intro h; simp at h
  mp_case loop_entry =>
    exact ⟨fun j _ => rfl, fun j _ hj => by simp at hj⟩
  mp_case loop_step =>
    first
      | (simp only [sizeMax]; omega)
      | (exfalso
         simp only [Scalar.toNat, id] at *
         have _h_sb : Scalar.bound Nat = 4294967296 := rfl
         omega)
      | (obtain ⟨rfl, -⟩ := Range.split_usize hsplit
         simp only [List.length_append, List.length_singleton] at *
         refine ⟨fun j hj => ?_, fun j hj hlt => ?_⟩
         · rw [Vector.getElem_set_ne _ _ (by omega), Vector.getElem_set_ne _ _ (by omega)]
           exact hinv.1 j hj
         · rw [Vector.getElem_set_ne _ _ (by omega), Vector.getElem_set]
           split
           · refine ⟨by congr 1; omega, ?_⟩
             rw [Vector.getElem_set]
             split <;> first | rfl | (exfalso; omega)
           · rw [Vector.getElem_set_ne _ _ (by omega), Vector.getElem_set_ne _ _ (by omega)]
             exact hinv.2 j hj (by omega))
  mp_case loop_exit =>
    first
      | (simp only [sizeMax]; omega)
      | (simp only [respHead.Post, respMix.Post, mac1.Post, kdf2.Post, mac1Spec,
           length_range_usize, Nat.sub_zero, true_and, Nat.reduceEqDiff, ite_false,
           List.take_zero] at *
         intro _
         with_reducible
           exact respond_loop_exit_helper h_respHead h_respMix h_else h_mac1
             (by assumption) h_kdf2 (by assumption) hinv)
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    (try simp only [respond.Pre, respHead.Pre, respMix.Pre, mac1.Pre, kdf2.Pre,
      Slice.len, Nat.zero_add, Nat.sub_zero, true_and, Nat.reduceEqDiff, ite_false,
      Scalar.toNat_usize, sizeMax] at *)
    (try rw [‹x.toList = []›, List.length_nil])
    (try rw [‹x.toList = List.take 60 (List.drop 0 _)›,
      List.length_take, List.length_drop, Vector.length_toList])
    (try have _h_sb : Scalar.bound Nat = 4294967296 := rfl)
    first | done | exact True.intro | (try omega)

private theorem length_leBytes (n x : Nat) : (Rfc8439.leBytes n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => simp [Rfc8439.leBytes, ih]

private theorem length_serialize (ws : List Nat) :
    (Rfc8439.serialize ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [Rfc8439.serialize, List.flatMap_cons, List.length_append, length_leBytes,
      List.length_cons] at ih ⊢
    omega

private theorem length_compress (h m : List Nat) (t : Nat) (last : Bool) :
    (Rfc7693.compress h m t last).length = 8 := by
  simp [Rfc7693.compress]

private theorem length_blocks (total n t : Nat) (d h : List Nat) (hh : h.length = 8) :
    (Rfc7693.blocks total n t d h).length = 8 := by
  induction n generalizing t d h with
  | zero => exact hh
  | succ k ih => exact ih _ _ _ (length_compress _ _ _ _)

private theorem length_initState (kk nn : Nat) :
    (Rfc7693.initState kk nn).length = 8 := by
  simp [Rfc7693.initState, Rfc7693.iv]

private theorem length_blake2s (key input : List Nat) (outLen : Nat)
    (hout : outLen ≤ 32) : (Rfc7693.blake2s key input outLen).length = outLen := by
  simp only [Rfc7693.blake2s]
  rw [List.length_take, length_serialize, length_blocks _ _ _ _ _ (length_initState _ _)]
  omega

private theorem length_mac (key input : List Nat) : (Rfc7693.mac key input).length = 16 :=
  length_blake2s key input 16 (by omega)

private theorem length_hmac (key data : List Nat) : (Rfc7693.hmac key data).length = 32 :=
  length_blake2s _ _ 32 (by omega)

private theorem length_kdf_get (ck input : List Nat) (n j : Nat) (hj : j < n) :
    ((Rfc7693.kdf ck input n)[j]!).length = 32 := by
  simp only [Rfc7693.kdf]
  suffices h : ∀ (prk : List Nat) (m i : Nat) (prev : List Nat) (idx : Nat), idx < m →
      ((Rfc7693.kdf.go prk m i prev)[idx]!).length = 32 by
    exact h _ n 1 [] j hj
  intro prk m i prev idx hidx
  induction m generalizing i prev idx with
  | zero => omega
  | succ k ih =>
    simp only [Rfc7693.kdf.go]
    cases idx with
    | zero => exact length_hmac _ _
    | succ idx' => exact ih (i + 1) _ idx' (by omega)

private theorem kdf_head_eq_get0 (ck input : List Nat) :
    (Rfc7693.kdf ck input 1).head! = (Rfc7693.kdf ck input 1)[0]! := rfl

private theorem length_aeadSeal (key nonce aad pt : List Nat)
    (hk : key.length = 32) (hn : nonce.length = 12) :
    (Rfc8439.aeadSeal key nonce aad pt).length = pt.length + 16 := by
  have hkw : (Rfc8439.leWords key).length = 8 := by rw [Rfc8439.length_leWords, hk]
  have hnw : (Rfc8439.leWords nonce).length = 3 := by rw [Rfc8439.length_leWords, hn]
  simp only [Rfc8439.aeadSeal, Rfc8439.encrypt, List.length_append,
    Rfc8439.length_encryptWords _ _ _ _ hkw hnw, Rfc8439.tag, Rfc8439.mac, length_leBytes]

private theorem length_wgNonceSpec (n : Nat) : (wgNonceSpec n).length = 12 := by
  simp [wgNonceSpec]

private theorem length_le4Spec (n : Nat) : (le4Spec n).length = 4 := by
  simp [le4Spec]

private theorem list_drop_take_mid {α : Type} (a b c : List α) :
    ((a ++ b ++ c).drop a.length).take b.length = b := by
  rw [List.append_assoc, List.drop_left' rfl, List.take_left' rfl]

private theorem list_drop_take_prefix {α : Type} (a b : List α) :
    (a ++ b).take a.length = a := by
  rw [List.take_left' rfl]

private theorem openPart_sealPart (dh : List Nat → List Nat → List Nat)
    (aPriv bPub aPub bPriv plain ck h : List Nat)
    (h_comm : dh aPriv bPub = dh bPriv aPub)
    (h_nz : isZeroBytes (dh aPriv bPub) = false) :
    match sealPartSpec dh aPriv bPub plain ck h with
    | none => False
    | some (ct, ck', h') =>
      openPartSpec dh bPriv aPub ct ck h plain.length = some (plain, ck', h') := by
  simp only [sealPartSpec, openPartSpec, h_nz, Bool.false_eq_true, ↓reduceIte]
  rw [← h_comm, h_nz]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hk_len : ((Rfc7693.kdf ck (dh aPriv bPub) 2)[1]!).length = 32 :=
    length_kdf_get ck (dh aPriv bPub) 2 1 (by omega)
  have h_ct_len : (Rfc8439.aeadSeal (Rfc7693.kdf ck (dh aPriv bPub) 2)[1]!
      (wgNonceSpec 0) h plain).length = plain.length + 16 :=
    length_aeadSeal _ _ _ _ hk_len (length_wgNonceSpec 0)
  rw [ite_eq_right_iff.mpr (fun hne => absurd h_ct_len hne)]
  have h_open := Rfc8439.aeadOpen_aeadSeal
    ((Rfc7693.kdf ck (dh aPriv bPub) 2)[1]!) (wgNonceSpec 0) h plain hk_len
    (length_wgNonceSpec 0)
  rw [h_open]

/-- End-to-end `Noise_IKpsk2` key-agreement roundtrip: given DH commutativity and non-zero DH
outputs, the initiator's `(send_i, recv_i)` equals `(recv_r, send_r)` from the responder. -/
public theorem noise_ikpsk2_roundtrip
    (dh : List Nat → List Nat → List Nat)
    (s_i s_r e_i e_r psk ts : List Nat) (sender index : Nat)
    (hs_i : s_i.length = 32) (hs_r : s_r.length = 32)
    (he_i : e_i.length = 32) (he_r : e_r.length = 32)
    (hts : ts.length = 12)
    (h_pk_len : ∀ k, k.length = 32 → (pkOf dh k).length = 32)
    (h_comm : ∀ a b, a.length = 32 → b.length = 32 → dh a (pkOf dh b) = dh b (pkOf dh a))
    (h_nz1 : isZeroBytes (dh e_i (pkOf dh s_r)) = false)
    (h_nz2 : isZeroBytes (dh s_i (pkOf dh s_r)) = false)
    (h_nz3 : isZeroBytes (dh e_r (pkOf dh e_i)) = false)
    (h_nz4 : isZeroBytes (dh e_r (pkOf dh s_i)) = false) :
    ∃ msg1 ck_i h_i init msg2 send_r recv_r send_i recv_i,
      initMsgSpec dh (pkOf dh) (pkOf dh s_r) (pkOf dh s_i) s_i e_i sender ts = some (msg1, ck_i, h_i) ∧
      consumeInitSpec dh s_r (pkOf dh s_r) msg1 = some init ∧
      respMsgSpec dh (pkOf dh) psk e_r init index = some (msg2, send_r, recv_r) ∧
      consumeRespSpec dh (pkOf dh s_i) s_i psk e_i ck_i h_i msg2 = some (send_i, recv_i) ∧
      send_i = recv_r ∧ recv_i = send_r := by
  have hp_si : (pkOf dh s_i).length = 32 := h_pk_len s_i hs_i
  have hp_sr : (pkOf dh s_r).length = 32 := h_pk_len s_r hs_r
  have hp_ei : (pkOf dh e_i).length = 32 := h_pk_len e_i he_i
  have hp_er : (pkOf dh e_r).length = 32 := h_pk_len e_r he_r
  let head := initHeadSpec (pkOf dh) (pkOf dh s_r) e_i sender
  let msg40 := head.1
  let ck1 := head.2.1
  let h1 := head.2.2
  have h_s1 := openPart_sealPart dh e_i (pkOf dh s_r) (pkOf dh e_i) s_r (pkOf dh s_i) ck1 h1
    (h_comm e_i s_r he_i hs_r) h_nz1
  cases h_seal1 : sealPartSpec dh e_i (pkOf dh s_r) (pkOf dh s_i) ck1 h1 with
  | none => rw [h_seal1] at h_s1; exact False.elim h_s1
  | some p1 =>
    rcases p1 with ⟨encS, ck2, h2⟩
    rw [h_seal1] at h_s1
    have h_s2 := openPart_sealPart dh s_i (pkOf dh s_r) (pkOf dh s_i) s_r ts ck2 h2
      (h_comm s_i s_r hs_i hs_r) h_nz2
    cases h_seal2 : sealPartSpec dh s_i (pkOf dh s_r) ts ck2 h2 with
    | none => rw [h_seal2] at h_s2; exact False.elim h_s2
    | some p2 =>
      rcases p2 with ⟨encT, ck3, h3⟩
      rw [h_seal2] at h_s2
      have h_encS_len : encS.length = 48 := by
        simp only [sealPartSpec, h_nz1, Bool.false_eq_true, ↓reduceIte] at h_seal1
        cases h_seal1
        rw [length_aeadSeal _ _ _ _ (length_kdf_get _ _ 2 1 (by omega)) (length_wgNonceSpec 0), hp_si]
      have h_encT_len : encT.length = 28 := by
        simp only [sealPartSpec, h_nz2, Bool.false_eq_true, ↓reduceIte] at h_seal2
        cases h_seal2
        rw [length_aeadSeal _ _ _ _ (length_kdf_get _ _ 2 1 (by omega)) (length_wgNonceSpec 0), hts]
      let body116 := msg40 ++ encS ++ encT
      let mac1 := mac1NatSpec (pkOf dh s_r) body116
      let msg1 := body116 ++ mac1 ++ List.replicate 16 0
      have hm1_len : mac1.length = 16 := length_mac _ _
      have h_msg40_len : msg40.length = 40 := by
        simp [msg40, head, initHeadSpec, length_le4Spec, hp_ei]
      have h_msg1_len : msg1.length = initiationLen := by
        simp only [msg1, body116, List.length_append, List.length_replicate,
          h_msg40_len, h_encS_len, h_encT_len, hm1_len, initiationLen]
      have h_epub_slice : (msg1.drop 8).take 32 = pkOf dh e_i := by
        have h_eq : msg1 = ([1, 0, 0, 0] ++ le4Spec sender) ++ pkOf dh e_i ++
            (encS ++ encT ++ mac1 ++ List.replicate 16 0) := by
          simp only [msg1, body116, msg40, head, initHeadSpec, List.append_assoc]
        have h_l1 : ([1, 0, 0, 0] ++ le4Spec sender).length = 8 := by simp [length_le4Spec]
        rw [h_eq, ← h_l1, ← hp_ei, list_drop_take_mid]
      have h_encS_slice : (msg1.drop 40).take 48 = encS := by
        have h_eq : msg1 = msg40 ++ encS ++ (encT ++ mac1 ++ List.replicate 16 0) := by
          simp only [msg1, body116, List.append_assoc]
        rw [h_eq, ← h_msg40_len, ← h_encS_len, list_drop_take_mid]
      have h_encT_slice : (msg1.drop 88).take 28 = encT := by
        have h_eq : msg1 = (msg40 ++ encS) ++ encT ++ (mac1 ++ List.replicate 16 0) := by
          simp only [msg1, body116, List.append_assoc]
        have h_l1 : (msg40 ++ encS).length = 88 := by simp [h_msg40_len, h_encS_len]
        rw [h_eq, ← h_l1, ← h_encT_len, list_drop_take_mid]
      have h_init_eq : initMsgSpec dh (pkOf dh) (pkOf dh s_r) (pkOf dh s_i) s_i e_i sender ts =
          some (msg1, ck3, h3) := by
        simp only [initMsgSpec]
        change (match sealPartSpec dh e_i (pkOf dh s_r) (pkOf dh s_i) ck1 h1 with
          | none => none
          | some (encStatic, ck2', h2') =>
            match sealPartSpec dh s_i (pkOf dh s_r) ts ck2' h2' with
            | none => none
            | some (encTs, ck3', h3') =>
              let body116 := msg40 ++ encStatic ++ encTs
              some (body116 ++ mac1NatSpec (pkOf dh s_r) body116 ++ List.replicate 16 0, ck3', h3')) = _
        rw [h_seal1]; dsimp only; rw [h_seal2]
      have h_consume_init : consumeInitSpec dh s_r (pkOf dh s_r) msg1 =
          some { peer := pkOf dh s_i, stamp := ts, ck := ck3, h := h3,
                 epub := pkOf dh e_i, sender := decodeLE4Spec ((msg1.drop 4).take 4) } := by
        simp only [consumeInitSpec, h_msg1_len, ne_eq, not_true_eq_false, ↓reduceIte]
        rw [h_epub_slice, h_encS_slice, h_encT_slice]
        have h_ck1 : (Rfc7693.kdf chainStartCkSpec (pkOf dh e_i) 1)[0]! = ck1 := by
          simp [ck1, head, initHeadSpec, kdf_head_eq_get0]
        have h_h1 : mixHashSpec (chainStartHSpec (pkOf dh s_r)) (pkOf dh e_i) = h1 := rfl
        rw [h_ck1, h_h1]
        rw [hp_si] at h_s1
        rw [h_s1]
        dsimp only
        rw [hts] at h_s2
        rw [h_s2]
      let init : InitSpec :=
        { peer := pkOf dh s_i, stamp := ts, ck := ck3, h := h3,
          epub := pkOf dh e_i, sender := decodeLE4Spec ((msg1.drop 4).take 4) }
      have h_resp_nz1 : isZeroBytes (dh e_r init.epub) = false := h_nz3
      have h_resp_nz2 : isZeroBytes (dh e_r init.peer) = false := h_nz4
      let epr := pkOf dh e_r
      let msg44 := [2, 0, 0, 0] ++ le4Spec index ++ le4Spec init.sender ++ epr
      let h1_r := mixHashSpec h3 epr
      let ck1_r := (Rfc7693.kdf ck3 epr 1)[0]!
      let ck2_r := (Rfc7693.kdf ck1_r (dh e_r (pkOf dh e_i)) 1)[0]!
      let ck3_r := (Rfc7693.kdf ck2_r (dh e_r (pkOf dh s_i)) 1)[0]!
      let ks3 := Rfc7693.kdf ck3_r psk 3
      let ck4_r := ks3[0]!
      let tau_r := ks3[1]!
      let k_r := ks3[2]!
      let aad_r := mixHashSpec h1_r tau_r
      let tag_r := Rfc8439.aeadSeal k_r (wgNonceSpec 0) aad_r []
      let body60 := msg44 ++ tag_r
      let m1_r := mac1NatSpec (pkOf dh s_i) body60
      let msg2_r := body60 ++ m1_r ++ List.replicate 16 0
      let ks2 := Rfc7693.kdf ck4_r [] 2
      have h_resp_eq : respMsgSpec dh (pkOf dh) psk e_r init index =
          some (msg2_r, ks2[1]!, ks2[0]!) := by
        simp only [respMsgSpec, init, h_resp_nz1, h_resp_nz2, Bool.false_eq_true, ↓reduceIte]
        rfl
      have h_msg44_len : msg44.length = 44 := by
        simp [msg44, length_le4Spec, hp_er, epr]
      have h_kr_len : k_r.length = 32 := length_kdf_get ck3_r psk 3 2 (by omega)
      have h_tag_len : tag_r.length = 16 := by
        simpa using length_aeadSeal k_r (wgNonceSpec 0) aad_r [] h_kr_len (length_wgNonceSpec 0)
      have h_body60_len : body60.length = 60 := by
        simp [body60, h_msg44_len, h_tag_len]
      have h_m1r_len : m1_r.length = 16 := length_mac _ _
      have h_msg2_len : msg2_r.length = responseLen := by
        simp only [msg2_r, List.length_append, List.length_replicate, h_body60_len, h_m1r_len, responseLen]
      have h_resp_take60 : msg2_r.take 60 = body60 := by
        have h_eq : msg2_r = body60 ++ (m1_r ++ List.replicate 16 0) := by
          simp only [msg2_r, List.append_assoc]
        rw [h_eq, ← h_body60_len, list_drop_take_prefix]
      have h_resp_mac : (msg2_r.drop 60).take 16 = m1_r := by
        have h_eq : msg2_r = body60 ++ m1_r ++ List.replicate 16 0 := rfl
        rw [h_eq, ← h_body60_len, ← h_m1r_len, list_drop_take_mid]
      have h_epr_slice : (msg2_r.drop 12).take 32 = epr := by
        have h_eq : msg2_r = ([2, 0, 0, 0] ++ le4Spec index ++ le4Spec init.sender) ++ epr ++
            (tag_r ++ m1_r ++ List.replicate 16 0) := by
          simp only [msg2_r, body60, msg44, List.append_assoc]
        have h_l1 : ([2, 0, 0, 0] ++ le4Spec index ++ le4Spec init.sender).length = 12 := by
          simp [length_le4Spec]
        rw [h_eq, ← h_l1, ← hp_er, list_drop_take_mid]
      have h_tag_slice : (msg2_r.drop 44).take 16 = tag_r := by
        have h_eq : msg2_r = msg44 ++ tag_r ++ (m1_r ++ List.replicate 16 0) := by
          simp only [msg2_r, body60, List.append_assoc]
        rw [h_eq, ← h_msg44_len, ← h_tag_len, list_drop_take_mid]
      have h_open_tag : Rfc8439.aeadOpen k_r (wgNonceSpec 0) aad_r [] tag_r = some [] := by
        have h_o := Rfc8439.aeadOpen_aeadSeal k_r (wgNonceSpec 0) aad_r [] h_kr_len (length_wgNonceSpec 0)
        simpa using h_o
      have h_consume_resp : consumeRespSpec dh (pkOf dh s_i) s_i psk e_i ck3 h3 msg2_r =
          some (ks2[0]!, ks2[1]!) := by
        simp only [consumeRespSpec, h_msg2_len, ne_eq, not_true_eq_false, ↓reduceIte]
        rw [ite_eq_right_iff.mpr (fun hne => absurd (by rw [h_resp_mac, h_resp_take60]) hne)]
        rw [h_epr_slice, h_tag_slice]
        have h_ss1 : dh e_i epr = dh e_r (pkOf dh e_i) := h_comm e_i e_r he_i he_r
        have h_ss2 : dh s_i epr = dh e_r (pkOf dh s_i) := h_comm s_i e_r hs_i he_r
        rw [kdf_head_eq_get0 ck3 epr, h_ss1, h_nz3]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [kdf_head_eq_get0, h_ss2, h_nz4]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [kdf_head_eq_get0]
        rw [h_open_tag]
      exact ⟨msg1, ck3, h3, init, msg2_r, ks2[1]!, ks2[0]!, ks2[0]!, ks2[1]!,
        h_init_eq, h_consume_init, h_resp_eq, h_consume_resp, rfl, rfl⟩

end Millipede.Examples.Wg

mp unit
