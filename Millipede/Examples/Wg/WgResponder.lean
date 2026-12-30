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

open Millipede Millipede.Lib Millipede.Lib.Crypto Millipede.Lib.Crypto.Aead
  Millipede.Lib.Crypto.Blake2s Millipede.Lib.Crypto.X25519 Millipede.Lib.Crypto.Ct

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

/-- Pure `Noise_IKpsk2` state kept by the responder between initiation and response. This is
proof-only data. -/
public structure InitSpec where
  /-- initiator static public key bytes -/
  peer : List Nat
  /-- initiator TAI64N timestamp bytes -/
  stamp : List Nat
  /-- chaining key bytes after initiation -/
  ck : List Nat
  /-- transcript hash bytes after initiation -/
  h : List Nat
  /-- initiator ephemeral public key bytes -/
  epub : List Nat
  /-- initiator sender index -/
  sender : Nat

/-- Pure projection of `Init` into `InitSpec`. -/
@[expose]
public def Init.toSpec (init : Init) : InitSpec :=
  { peer := init.peer.toList.map UInt8.toNat, stamp := init.stamp.toList.map UInt8.toNat,
    ck := init.ck.toList.map UInt8.toNat, h := init.h.toList.map UInt8.toNat,
    epub := init.epub.toList.map UInt8.toNat, sender := init.sender.toNat }

/-- Pure 4-byte little-endian decoder. -/
@[expose]
public def decodeLE4Spec (bs : List Nat) : Nat :=
  bs[0]! + 256 * bs[1]! + 65536 * bs[2]! + 16777216 * bs[3]!

/-- Pure `Noise_IKpsk2` responder DH-and-open step. -/
@[expose]
public def openPartSpec (dh : List Nat → List Nat → List Nat) (priv peer sealed ck h : List Nat)
    (n : Nat) : Option (List Nat × List Nat × List Nat) :=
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
@[expose]
public def consumeInitSpec (dh : List Nat → List Nat → List Nat) (priv pub msg : List Nat) :
    Option InitSpec :=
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
        some
          { peer := peer, stamp := stamp, ck := ck3, h := h3, epub := epub,
            sender := decodeLE4Spec ((msg.drop 4).take 4) }

/-- Pure `Noise_IKpsk2` responder response construction and transport key derivation. -/
@[expose]
public def respMsgSpec (dh : List Nat → List Nat → List Nat) (pk : List Nat → List Nat)
    (psk eph : List Nat) (init : InitSpec) (index : Nat) :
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

private theorem u64_lor_le4 (b0 b1 b2 b3 : UInt8) :
    (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24)).toNat =
      decodeLE4Spec [b0.toNat, b1.toNat, b2.toNat, b3.toNat] := by
  rw [u64_lor_le4_val]
  rfl

/-! ## Taking the initiation -/

-- Open the first `n` bytes sealed at the front of `sealed`, with their tag after them, under `k`
-- with the additional data `h`, into `out`, released: false, with `out` as it was, when the tag
-- does not hold. The bytes are the initiator's static public key or its timestamp, and they are
-- opened into a local array, which only a function that releases may lend.
set_option mp.autoProve false in
mp def openReleased (k : &Arr (Secret UInt8) 32) (h : &Arr UInt8 32) (sealed : &[UInt8]) (n : usize)
  (out : &mut Arr UInt8 32) requires n ≤ 32 ensures
  (result = true ↔
      sealed.len = n + 16 ∧
        (Rfc8439.aeadOpen (k.toList.map UInt8.toNat) (wgNonceSpec 0) (h.toList.map UInt8.toNat)
              ((sealed.toList.take n).map UInt8.toNat)
              (((sealed.toList.drop n).take 16).map UInt8.toNat)).isSome =
          true) ∧
    (result = true →
      ∃ pt,
        Rfc8439.aeadOpen (k.toList.map UInt8.toNat) (wgNonceSpec 0) (h.toList.map UInt8.toNat)
              ((sealed.toList.take n).map UInt8.toNat)
              (((sealed.toList.drop n).take 16).map UInt8.toNat) =
            some pt ∧
          (out'.toList.take n).map UInt8.toNat = pt) ∧
    (result = false → out' = out) :
  Bool := do
  if sealed.len != n + 16 then
    return false
  let mut plain : Arr (Secret UInt8) 32 := .replicate _ 0
  if
      !openMsg (&k) 0 (&h[0...<32]) (&sealed[0...<n]) (&sealed[n...<n + 16])
          (&mut plain[0...<n]) then
    return false
  let plain2 : Arr (Secret UInt8) 32 := plain
  for i in 0...<32
      invariant pref _ =>
      ∀ (j : Nat) (_ : j < 32),
        (j < pref.length ∧ j < n → out'[j] = plain2[j]) ∧
          (¬(j < pref.length ∧ j < n) → out'[j] = out[j]) do
    if i < n then
      out[i] := declassify plain2[i]
  return true

mp prove openReleased by
  mp_vcgen
  mp_norm
  mp_case loop_entry.i.else.else => exact ⟨fun h => absurd h (by simp), fun _ => rfl⟩
  mp_case
    loop_step.i.else.else.then =>
    all_goals
      try
        have := Range.bounds_of_split hsplit
        simp only [Scalar.toNat_usize, Scalar.bound_usize, sizeMax_eq] at *
        omega
    all_goals
      obtain ⟨rfl, -⟩ := Range.split_usize hsplit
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
        · exact (hinv j hj).2 (fun h' => h ⟨by omega, h'.2⟩)
  mp_case loop_step.i.else.else.else =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton, decide_eq_true_eq, Bool.not_eq_true'] at *
    intro j hj
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => (hinv j hj).2 (fun h' => h ⟨by omega, h'.2⟩)⟩
    rcases (by omega : j = pref.length ∨ j < pref.length) with rfl | hjlt
    · exfalso; try simp only [Scalar.toNat, id] at *; omega
    · exact (hinv j hj).1 ⟨hjlt, h2⟩
  mp_case
    loop_exit.i.else.else =>
    simp only [openReleased.Post, openMsg.Post, Slice.len, Slice.toList_toVector,
      Slice.toList_ofVector, Vector.length_toList, length_range_usize, Nat.zero_add, Nat.sub_zero,
      Nat.add_sub_cancel_left, List.drop_zero, ite_true, and_self] at *
    have h_t : _ = true := bool_not_bang h_else_2
    have hlen_n : n ≤ 32 := by omega
    have h_len_sealed : sealed.toList.length = n + 16 :=
      Nat.eq_of_beq_eq_true (bool_not_bang h_else)
    rename_i h_bnd1 h_bnd2 h_n x2 a4 x1 a3 x0 hx2 ha4_if hx1_if hx_if hwrite
    have ha4 : a4.toList = List.take n sealed.toList := by
      simp only [true_and, show n ≠ sealed.toList.length by omega, ite_false] at ha4_if
      exact ha4_if
    have hx1 : x1.toList = List.take 16 (List.drop n sealed.toList) := by
      by_cases hn0 : n = 0
      · subst hn0
        simp only [true_and, show 16 = sealed.toList.length by omega, ite_true] at hx1_if
        simpa [List.drop_zero, List.take_of_length_le (by omega : sealed.toList.length ≤ 16)] using
          hx1_if
      · simp only [hn0, false_and, ite_false] at hx1_if; exact hx1_if
    have hx_len : x.toList.length = n := by
      by_cases hn32 : n = 32
      · subst hn32; simp only [and_self, ite_true] at hx_if; rw [hx_if, Vector.length_toList]
      · simp only [true_and, hn32, ite_false] at hx_if
        rw [hx_if, List.length_take, Vector.length_toList, Nat.min_eq_left hlen_n]
    have ha_take : List.take n a.toList = x0.toList := by
      by_cases hn32 : n = 32
      · subst hn32; simp only [and_self, ite_true] at hwrite
        rw [List.take_of_length_le (by simp [Vector.length_toList]), hwrite]
      · simp only [true_and, hn32, ite_false, List.take_zero, List.nil_append] at hwrite
        rw [hwrite, List.take_left' (by rw [Vector.length_toList, hx_len])]
    have hout_take : List.take n out'.toList = List.take n a.toList :=
      List.ext_getElem (by simp) fun j hj _ => by
        have hj_n : j < n := by
          simp only [List.length_take, Vector.length_toList] at hj; omega
        simpa [List.getElem_take, Vector.getElem_toList] using
          (hinv j (by omega)).1 ⟨by omega, hj_n⟩
    have ha4_len : a4.toList.length = n := by
      rw [ha4, List.length_take, h_len_sealed]; omega
    rcases h_openMsg with ⟨h_iff, h_pt, -⟩
    obtain ⟨pt, hpt_eq, hpt_take⟩ := h_pt h_t
    have h_u64 : (0 : UInt64).toNat = 0 := rfl
    refine
      ⟨⟨fun _ => ⟨h_len_sealed, ?_⟩, fun _ => by trivial⟩, fun _ => ⟨pt, ?_, ?_⟩, fun h =>
        absurd h (by decide)⟩
    · rw [← hx2, ← ha4, ← hx1, ← h_u64]; exact h_iff.mp h_t
    · rw [← hx2, ← ha4, ← hx1, ← h_u64]; exact hpt_eq
    · rw [hout_take, ha_take]
      rw [ha4_len,
        List.take_of_length_le
          (by
            rw [Vector.length_toList]; omega)] at hpt_take
      exact hpt_take
  mp_case
    pre.Millipede.Examples.Wg.openMsg.else =>
    have h_sl : sealed.toList.length = n + 16 := Nat.eq_of_beq_eq_true (bool_not_bang h_else)
    have h_ne1 : ¬(True ∧ n = sealed.toList.length) := by omega
    simp only [openReleased.Pre, openMsg.Pre, Slice.len, Slice.toList_toVector, Nat.zero_add,
      Nat.sub_zero, h_ne1, ↓reduceIte] at *
    by_cases hn0 : n = 0
    · subst hn0; simp_all [Vector.length_toList]; try omega
    · have h_ne2 : ¬(n = 0 ∧ n + 16 - n = sealed.toList.length) := by omega
      simp only [h_ne2, ↓reduceIte] at *
      by_cases hn32 : n = 32 <;>
        (subst_vars; simp_all [List.length_take, Vector.length_toList]; try omega)
  mp_case
    post.else.then =>
    simp only [openReleased.Post, Slice.len, Slice.toList_toVector, Nat.sub_zero, Nat.zero_add] at *
    refine
      ⟨⟨fun h => absurd h (by decide), fun h => ?_⟩, fun h => absurd h (by decide), fun _ => by
        trivial⟩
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
        List.take_of_length_le
          (by
            rw [List.length_drop, Nat.sub_zero]; omega)
      have _h_mt :
        List.take 16 (List.map UInt8.toNat sealed.toList) = List.map UInt8.toNat sealed.toList :=
        List.take_of_length_le (by simp [h_eq])
      simp_all
    · have _h_ne2 : ¬(n = 0 ∧ 16 = sealed.toList.length) := by omega
      simp_all [List.map_take, List.map_drop]
  mp_case post.then =>
    simp only [openReleased.Post, Slice.len] at *
    refine
      ⟨⟨fun h => absurd h (by decide), fun h => ?_⟩, fun h => absurd h (by decide), fun _ => by
        trivial⟩
    have h_eq : sealed.toList.length = n + 16 := h.1
    simp [h_eq] at h_then
  all_goals try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try have := sealed.bounded
  all_goals try have := bool_not_bang ‹¬(_ != _) = true›
  all_goals
    try
      simp only [openReleased.Pre, Scalar.bound_usize, sizeMax_eq, Scalar.toNat, id, bne_iff_ne,
        ne_eq, Nat.sub_zero, and_self, ite_true] at *
  all_goals try exact True.intro
  all_goals try exact fun _ _ _ => True
  all_goals try omega
  all_goals try (exfalso; simp only [not_true_eq_false] at *; assumption)
  all_goals
    try
      refine ⟨by omega, ?_⟩
      simp only [Slice.toList_ofVector]
      rw [Vector.length_toList]
      by_cases hn32 : n = 32 <;> (subst_vars; simp_all [Slice.len, List.length_take]; try omega)
  all_goals (exfalso; simp_all)

-- The start of an initiation `msg` to the responder whose public key is `pub`: the initiator's
-- ephemeral key into `epub`, and the chaining key and hash after it into `ck` and `h`.
set_option mp.autoProve false in
mp def initStart (pub : &Arr UInt8 32) (msg : &[UInt8]) (epub : &mut Arr UInt8 32)
  (ck : &mut Arr UInt8 32) (h : &mut Arr UInt8 32) requires msg.len = 148 ensures
  epub'.toList = (msg.toList.drop 8).take 32 ∧
    ck'.toList.map UInt8.toNat =
      (Rfc7693.kdf chainStartCkSpec (epub'.toList.map UInt8.toNat) 1)[0]! ∧
    h'.toList.map UInt8.toNat =
      mixHashSpec (chainStartHSpec (pub.toList.map UInt8.toNat)) (epub'.toList.map UInt8.toNat) :
  Unit := do
  let mut start : Arr UInt8 32 := .replicate _ 0
  chainStart (&pub) (&mut start) (&mut h)
  for i in 0...<32
      invariant pref _ =>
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
    (try
        simp only [initStart.Pre, initStart.Post, Slice.len, chainStart.Pre, chainStart.Post,
          kdf1.Pre, kdf1.Post, mixHash.Pre, mixHash.Post, sizeMax_eq, Scalar.toNat, id, h_sb,
          length_range_usize, Nat.sub_zero, List.length_nil, and_self, ite_true] at *)
    first
    | done
    | exact True.intro
    | omega
    | ( have hx : x.toList = epub'.toList := by assumption
        rw [hx, Vector.length_toList]; decide)
    | ( intro j hj hlt
        simp only [List.length_append, List.length_singleton] at *
        rw [Vector.getElem_set]
        split
        · rw [getElem!_pos msg.toList (8 + j) (by omega)]
          have h_eq : i = j := by omega
          simp only [h_eq, Nat.zero_add]
          have h_len : msg.len = msg.toList.length := by
            rw [← Slice.toList_toVector, Vector.length_toList]
          have h1 :
            msg.toVector[8 + j]'(by omega) =
              msg.toVector.toList[8 + j]'(by
                  rw [Vector.length_toList]; omega) :=
            (Vector.getElem_toList _).symm
          rw [h1, ←
            getElem!_pos msg.toVector.toList (8 + j)
              (by
                rw [Vector.length_toList]; omega),
            Slice.toList_toVector, getElem!_pos msg.toList (8 + j) (by omega)]
        · obtain ⟨hi, -⟩ : i = pref.length ∧ pref.length + suff.length + 1 = 32 := by assumption
          exact
            hinv j hj
              (by
                cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with
                | inl h => exact h
                | inr h => exact absurd (hi.trans h.symm) (by assumption)))
    | ( have h_epub : epub'.toList = (msg.toList.drop 8).take 32 :=
          vec_toList_of_copy (by omega) fun j hj => hinv j hj (by omega)
        refine ⟨h_epub, ?_, ?_⟩
        · have h_k1 := congrArg (·[0]!) h_kdf1
          simp only [List.getElem!_cons_zero] at h_k1
          rw [h_k1, h_chainStart.1]
          exact
            congrArg (fun l => (Rfc7693.kdf chainStartCkSpec (List.map UInt8.toNat l) 1)[0]!)
              (by assumption)
        · rw [h_mixHash]
          simp only [mixHashSpec, List.map_append, h_chainStart.2]
          exact
            congrArg
              (fun l =>
                Rfc7693.hash
                  (chainStartHSpec (List.map UInt8.toNat pub.toList) ++ List.map UInt8.toNat l))
              (by assumption))

/-- Inputs and step-1 evidence for `openPartSpec`. This is proof-only data. -/
private structure OpenPartStep where
  /-- responder static private key bytes -/
  priv : List Nat
  /-- peer key bytes for DH -/
  peer : List Nat
  /-- sealed ciphertext-plus-tag slice -/
  sealed : List Nat
  /-- input chaining key bytes -/
  ck : List Nat
  /-- input transcript hash bytes -/
  h : List Nat
  /-- expected plaintext length -/
  n : Nat
  /-- recovered plaintext bytes -/
  pt : List Nat

private theorem openPartSpec_eq_some {s : OpenPartStep} (hlen : s.sealed.length = s.n + 16)
    (hdh : isZeroBytes (Rfc7748.x25519 s.priv s.peer) = false)
    (haead :
      Rfc8439.aeadOpen ((Rfc7693.kdf s.ck (Rfc7748.x25519 s.priv s.peer) 2)[1]!) (wgNonceSpec 0) s.h
          (s.sealed.take s.n) (s.sealed.drop s.n) =
        some s.pt) :
    openPartSpec Rfc7748.x25519 s.priv s.peer s.sealed s.ck s.h s.n =
      some
        (s.pt, (Rfc7693.kdf s.ck (Rfc7748.x25519 s.priv s.peer) 2)[0]!,
          mixHashSpec s.h s.sealed) := by
  simp only [openPartSpec, ne_eq, hlen, not_true_eq_false, ↓reduceIte, hdh, Bool.false_eq_true,
    haead]

-- Open the static key and the timestamp of the initiation `msg` with the responder's private key
-- `priv`, from the chaining key `ck` and the hash `h` after its ephemeral key `epub`, into `peer`
-- and `stamp`, and keep the chaining key and the hash after them: false when a shared secret is
-- zero or a tag does not hold.
set_option mp.autoProve false in
mp def initOpen (priv : &Arr (Secret UInt8) 32) (msg : &[UInt8]) (epub : &Arr UInt8 32)
  (ck : &mut Arr (Secret UInt8) 32) (h : &mut Arr UInt8 32) (peer : &mut Arr UInt8 32)
  (stamp : &mut Arr UInt8 32) requires msg.len = 148 ensures
  (result = true ↔
      (∃ peer1 ck2 h2,
        openPartSpec Rfc7748.x25519 (priv.toList.map UInt8.toNat) (epub.toList.map UInt8.toNat)
              (((msg.toList.drop 40).take 48).map UInt8.toNat) (ck.toList.map UInt8.toNat)
              (h.toList.map UInt8.toNat) 32 =
            some (peer1, ck2, h2) ∧
          (openPartSpec Rfc7748.x25519 (priv.toList.map UInt8.toNat) peer1
                (((msg.toList.drop 88).take 28).map UInt8.toNat) ck2 h2 12).isSome =
            true)) ∧
    (result = true →
      ∃ peer1 ck2 h2 stamp1 ck3 h3,
        openPartSpec Rfc7748.x25519 (priv.toList.map UInt8.toNat) (epub.toList.map UInt8.toNat)
              (((msg.toList.drop 40).take 48).map UInt8.toNat) (ck.toList.map UInt8.toNat)
              (h.toList.map UInt8.toNat) 32 =
            some (peer1, ck2, h2) ∧
          openPartSpec Rfc7748.x25519 (priv.toList.map UInt8.toNat) peer1
              (((msg.toList.drop 88).take 28).map UInt8.toNat) ck2 h2 12 =
            some (stamp1, ck3, h3) ∧
          peer'.toList.map UInt8.toNat = peer1 ∧
          (stamp'.toList.take 12).map UInt8.toNat = stamp1 ∧
          ck'.toList.map UInt8.toNat = ck3 ∧ h'.toList.map UInt8.toNat = h3) :
  Bool := do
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

private theorem initOpen_step1_unique {s : OpenPartStep} {peer1 ck2 h2 : List Nat}
    (hstep :
      s.sealed.length = s.n + 16 ∧
        isZeroBytes (Rfc7748.x25519 s.priv s.peer) = false ∧
        Rfc8439.aeadOpen ((Rfc7693.kdf s.ck (Rfc7748.x25519 s.priv s.peer) 2)[1]!) (wgNonceSpec 0)
            s.h (s.sealed.take s.n) (s.sealed.drop s.n) =
          some s.pt)
    (h1 : openPartSpec Rfc7748.x25519 s.priv s.peer s.sealed s.ck s.h s.n = some (peer1, ck2, h2)) :
    peer1 = s.pt ∧
      ck2 = (Rfc7693.kdf s.ck (Rfc7748.x25519 s.priv s.peer) 2)[0]! ∧
      h2 = mixHashSpec s.h s.sealed := by
  rw [openPartSpec_eq_some hstep.1 hstep.2.1 hstep.2.2] at h1
  cases h1
  exact ⟨rfl, rfl, rfl⟩

private theorem initOpen_part_spec {priv epub ck h ck' k' : Vector UInt8 32} {msg : List UInt8}
    {x : Slice UInt8} {off m : Nat} {pt : List Nat}
    (hstep :
      Rfc8439.aeadOpen (k'.toList.map UInt8.toNat) (wgNonceSpec 0) (h.toList.map UInt8.toNat)
            ((x.toList.take m).map UInt8.toNat) (((x.toList.drop m).take 16).map UInt8.toNat) =
          some pt ∧
        [ck'.toList.map UInt8.toNat, k'.toList.map UInt8.toNat] =
          Rfc7693.kdf (ck.toList.map UInt8.toNat)
            (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (epub.toList.map UInt8.toNat)) 2 ∧
        isZeroBytes (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (epub.toList.map UInt8.toNat)) =
          false ∧
        off + (m + 16) ≤ msg.length ∧ x.toList = (msg.drop off).take (m + 16)) :
    openPartSpec Rfc7748.x25519 (priv.toList.map UInt8.toNat) (epub.toList.map UInt8.toNat)
        (((msg.drop off).take (m + 16)).map UInt8.toNat) (ck.toList.map UInt8.toNat)
        (h.toList.map UInt8.toNat) m =
      some
        (pt, ck'.toList.map UInt8.toNat,
          mixHashSpec (h.toList.map UInt8.toNat)
            (((msg.drop off).take (m + 16)).map UInt8.toNat)) := by
  have ⟨hck, hk⟩ := pair_eq_get01 hstep.2.1
  have hpt :=
    (aeadOpenSlice_val (msg := msg) (off := off) (m := m) hstep.2.2.2.1 hstep.2.2.2.2).symm.trans
      hstep.1
  rw [hk] at hpt
  have hop :=
    openPartSpec_eq_some (s :=
      ⟨priv.toList.map UInt8.toNat, epub.toList.map UInt8.toNat,
        ((msg.drop off).take (m + 16)).map UInt8.toNat, ck.toList.map UInt8.toNat,
        h.toList.map UInt8.toNat, m, pt⟩)
      (by
        simp only [List.length_map, List.length_take, List.length_drop]
        omega)
      hstep.2.2.1 hpt
  simpa only [← hck] using hop

set_option mp.proofHeartbeats 800000 in
set_option maxRecDepth 2048 in
mp prove initOpen by
  mp_vcgen
  mp_norm
  mp_case post.then =>
    simp only [initOpen.Post, openPartSpec, mixDh.Post] at *
    refine ⟨⟨fun h => by simp at h, fun ⟨_, _, _, h1, _⟩ => ?_⟩, fun h => by simp at h⟩
    simp [isZeroBytes_of_false h_mixDh.1 h_then] at h1
  mp_case
    post.else.then =>
    simp only [initOpen.Pre, initOpen.Post, openPartSpec, mixDh.Post, openReleased.Post, Slice.len,
      Slice.toList_toVector, Nat.zero_add] at *
    refine ⟨⟨fun h => by simp at h, fun ⟨_, _, _, h1, _⟩ => ?_⟩, fun h => by simp at h⟩
    have hdh := h_mixDh.1.mp (bool_not_bang h_else)
    have hkdf := h_mixDh.2.1 (bool_not_bang h_else)
    have hlen48 : (((msg.toList.drop 40).take 48).map UInt8.toNat).length = 48 := by
      simp; omega
    simp only [hlen48, ne_eq, not_true_eq_false, ite_false, hdh, Bool.false_eq_true] at h1
    have hk_eq := congrArg (·[1]!) hkdf
    split at h1
    · simp at h1
    · have h_op :=
        h_openReleased.1.mpr
          (by
            clear h_mixDh hkdf h1 hdh hlen48 h_else h_then
            exact
              ⟨by simp_all, by
                simp_all [List.map_take, List.map_drop, List.drop_take, List.take_take]⟩)
      rw [h_op] at h_then; simp at h_then
  mp_case
    post.else.else.then =>
    have hne40 : ¬(40 = 0 ∧ 48 = msg.toList.length) := fun h => absurd h.1 (by decide)
    have hsub48 : 88 - 40 = 48 := rfl
    simp only [initOpen.Pre, initOpen.Post, mixDh.Post, openReleased.Post, mixHash.Post, Slice.len,
      Slice.toList_toVector, Nat.zero_add, hsub48, hne40, ite_false] at *
    refine ⟨⟨fun h => by simp at h, fun ⟨_, _, _, h1, h2s⟩ => ?_⟩, fun h => by simp at h⟩
    have ⟨pt1, hpt1_eq, hpt1_take⟩ := h_openReleased.2.1 (bool_not_bang h_else_2)
    rw [List.take_of_length_le (by simp)] at hpt1_take
    have hop1 :=
      initOpen_part_spec (msg := msg.toList) (off := 40) (m := 32)
        ⟨hpt1_eq, h_mixDh.2.1 (bool_not_bang h_else), h_mixDh.1.mp (bool_not_bang h_else), by omega,
          by with_reducible assumption⟩
    with_reducible rw [hop1] at h1
    cases h1
    have h_m2 := h_mixDh_2; rw [hpt1_take] at h_m2
    simp only [openPartSpec, isZeroBytes_of_false h_m2.1 h_then, ite_true, ite_self,
      Option.isSome_none, Bool.false_eq_true] at h2s
  mp_case
    post.else.else.else.then =>
    have hne40 : ¬(40 = 0 ∧ 48 = msg.toList.length) := fun h => absurd h.1 (by decide)
    have hne88 : ¬(88 = 0 ∧ 28 = msg.toList.length) := fun h => absurd h.1 (by decide)
    have hsub48 : 88 - 40 = 48 := rfl; have hsub28 : 116 - 88 = 28 := rfl
    simp only [initOpen.Pre, initOpen.Post, mixDh.Post, openReleased.Post, mixHash.Post, Slice.len,
      Slice.toList_toVector, Nat.zero_add, hsub48, hsub28, hne40, hne88, ite_false] at *
    refine ⟨⟨fun h => by simp at h, fun ⟨_, _, _, h1, h2s⟩ => ?_⟩, fun h => by simp at h⟩
    have ⟨pt1, hpt1_eq, hpt1_take⟩ := h_openReleased.2.1 (bool_not_bang h_else_2)
    rw [List.take_of_length_le (by simp)] at hpt1_take
    have hop1 :=
      initOpen_part_spec (msg := msg.toList) (off := 40) (m := 32)
        ⟨hpt1_eq, h_mixDh.2.1 (bool_not_bang h_else), h_mixDh.1.mp (bool_not_bang h_else), by omega,
          by with_reducible assumption⟩
    with_reducible rw [hop1] at h1
    cases h1
    have h_m2 := h_mixDh_2; rw [hpt1_take] at h_m2
    have hdh2 := h_m2.1.mp (bool_not_bang h_else_3)
    have hk2_eq := (pair_eq_get01 (h_m2.2.1 (bool_not_bang h_else_3))).2
    have hh2_eq :=
      h_mixHash.trans
        (congrArg (fun l => Rfc7693.hash (List.map UInt8.toNat (h.toList ++ l))) (by assumption))
    simp only [List.map_append] at hh2_eq
    have hlen28 : (((msg.toList.drop 88).take 28).map UInt8.toNat).length = 28 := by simp [h_pre]
    simp only [openPartSpec, hlen28, ne_eq, not_true_eq_false, ite_false, hdh2,
      Bool.false_eq_true] at h2s
    split at h2s
    · simp at h2s
    · next pt2 hopen2 =>
        try dsimp only at hopen2
        have h_op2 :=
          h_openReleased_2.1.mpr
            (by
              clear h_mixDh h_openReleased h_mixHash h_mixDh_2 h_m2 h_openReleased_2 hdh2 hpt1_take
                hlen28 h2s hop1
              have hx28 : x.toList = (msg.toList.drop 88).take 28 := by assumption
              refine
                ⟨by
                  rw [hx28, List.length_take, List.length_drop]; omega, ?_⟩
              rw [aeadOpenSlice_val (msg := msg.toList) (off := 88) (m := 12) (by omega) hx28,
                hk2_eq, hh2_eq]
              simp only [mixHashSpec] at hopen2 ⊢
              rw [hopen2]
              trivial)
        rw [h_op2] at h_then; simp at h_then
  mp_case
    post.else.else.else.else =>
    have hne40 : ¬(40 = 0 ∧ 48 = msg.toList.length) := fun h => absurd h.1 (by decide)
    have hne88 : ¬(88 = 0 ∧ 28 = msg.toList.length) := fun h => absurd h.1 (by decide)
    have hsub48 : 88 - 40 = 48 := rfl; have hsub28 : 116 - 88 = 28 := rfl
    simp only [initOpen.Pre, mixDh.Post, openReleased.Post, mixHash.Post, Slice.len,
      Slice.toList_toVector, Nat.zero_add, hsub48, hsub28, hne40, hne88, ite_false] at *
    all_goals try (simp only [sizeMax_eq] at *; omega)
    all_goals
      have ⟨pt1, hpt1_eq, hpt1_take⟩ := h_openReleased.2.1 (bool_not_bang h_else_2)
      rw [List.take_of_length_le (by simp)] at hpt1_take
      have h_m2 := h_mixDh_2; rw [hpt1_take] at h_m2
      have ⟨pt2, hpt2_eq, hpt2_take⟩ := h_openReleased_2.2.1 (bool_not_bang h_else_4)
      have hop1 :=
        initOpen_part_spec (msg := msg.toList) (off := 40) (m := 32)
          ⟨hpt1_eq, h_mixDh.2.1 (bool_not_bang h_else), h_mixDh.1.mp (bool_not_bang h_else), by
            omega, by with_reducible assumption⟩
      have hop2 :=
        initOpen_part_spec (msg := msg.toList) (off := 88) (m := 12)
          ⟨hpt2_eq, h_mixDh_2.2.1 (bool_not_bang h_else_3), h_mixDh_2.1.mp (bool_not_bang h_else_3),
            by omega, by with_reducible assumption⟩
      with_reducible rw [hpt1_take] at hop2
      have h_mix_apply :
        ∀ {s : Slice UInt8} {h0 : Vector UInt8 32} {off len : Nat},
          s.toList = List.take len (List.drop off msg.toList) →
            Rfc7693.hash (List.map UInt8.toNat (h0.toList ++ s.toList)) =
              mixHashSpec (h0.toList.map UInt8.toNat)
                (((msg.toList.drop off).take len).map UInt8.toNat) :=
        fun hs => by
        rw [hs, List.map_append]; rfl
      have hmix1 :=
        h_mixHash.trans (h_mix_apply (off := 40) (len := 48) (by with_reducible assumption))
      have hmix2 :=
        h_mixHash_2.trans (h_mix_apply (off := 88) (len := 28) (by with_reducible assumption))
      clear h_mixDh h_openReleased h_mixDh_2 h_m2 h_openReleased_2 h_mixHash h_mixHash_2
      rw [hmix1] at hop2 hmix2
      simp only [initOpen.Post]
      with_reducible
        exact
          ⟨⟨fun _ =>
              ⟨pt1, _, _, hop1, by
                rw [hop2]; exact Option.isSome_some⟩,
              fun _ => trivial⟩,
            fun _ => ⟨pt1, _, _, pt2, _, _, hop1, hop2, hpt1_take, hpt2_take, rfl, hmix2⟩⟩
  all_goals try clear h_mixDh h_openReleased h_mixHash h_mixDh_2 h_openReleased_2 h_mixHash_2
  all_goals
    have hne40 : ¬(40 = 0 ∧ 48 = msg.toList.length) := fun h => absurd h.1 (by decide)
    have hne88 : ¬(88 = 0 ∧ 28 = msg.toList.length) := fun h => absurd h.1 (by decide)
    have hsub48 : 88 - 40 = 48 := rfl; have hsub28 : 116 - 88 = 28 := rfl
    try
      simp only [initOpen.Pre, mixDh.Pre, openReleased.Pre, mixHash.Pre, Slice.len,
        Slice.toList_toVector, Nat.zero_add, sizeMax_eq, hsub48, hsub28, hne40, hne88, ite_false,
        List.length_take] at *
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    have hlen_sub :
      ∀ (s : Slice UInt8) (n m : Nat),
        s.toList = List.take n (List.drop m msg.toList) → n ≤ 65536 → s.toList.length ≤ 65536 :=
      fun s n m hs hn => by
      rw [hs]; exact Nat.le_trans (List.length_take_le n _) hn
    first
    | (refine hlen_sub _ 48 40 ?_ (by omega) <;> assumption)
    | (refine hlen_sub _ 28 88 ?_ (by omega) <;> assumption)

-- Open the initiation `msg` of 148 bytes, whose MACs are already checked, to the responder whose
-- private and public keys are `priv` and `pub`, and keep what the response needs in `init`: false
-- when its length is wrong, a shared secret is zero or a tag does not hold.
set_option mp.autoProve false in
public mp def consumeInit (priv : &Arr (Secret UInt8) 32) (pub : &Arr UInt8 32) (msg : &[UInt8])
  (init : &mut Init) ensures
  (result = true ↔
      (consumeInitSpec Rfc7748.x25519 (priv.toList.map UInt8.toNat) (pub.toList.map UInt8.toNat)
            (msg.toList.map UInt8.toNat)).isSome =
        true) ∧
    (result = true →
      consumeInitSpec Rfc7748.x25519 (priv.toList.map UInt8.toNat) (pub.toList.map UInt8.toNat)
          (msg.toList.map UInt8.toNat) =
        some init'.toSpec) :
  Bool := do
  if msg.len != initiationLen then
    return false
  let mut ck0 : Arr UInt8 32 := .replicate _ 0
  initStart (&pub) msg (&mut init.epub) (&mut ck0) (&mut init.h)
  let mut ck : Arr (Secret UInt8) 32 := ck0
  let mut stamp : Arr UInt8 32 := .replicate _ 0
  if !initOpen (&priv) msg (&init.epub) (&mut ck) (&mut init.h) (&mut init.peer) (&mut stamp) then
    return false
  for i in 0...<12
      invariant pref _ =>
      init'.peer = init.peer ∧
        init'.h = init.h ∧
        init'.epub = init.epub ∧
        ∀ (j : Nat) (_ : j < 12), j < pref.length → init'.stamp[j] = stamp[j] do
    init.stamp[i] := stamp[i]
  init.ck := ck
  init.sender :=
    msg[4].toUInt64 ||| (msg[5].toUInt64 <<< 8) ||| (msg[6].toUInt64 <<< 16) |||
      (msg[7].toUInt64 <<< 24)
  return true

private theorem decodeLE4_at4 {msg : Slice UInt8} (hlen : msg.len = 148) :
    (msg.toVector[4].toUInt64 ||| (msg.toVector[5].toUInt64 <<< 8) |||
          (msg.toVector[6].toUInt64 <<< 16) |||
          (msg.toVector[7].toUInt64 <<< 24)).toNat =
      decodeLE4Spec ((msg.toList.map UInt8.toNat).drop 4 |>.take 4) := by
  have hlen' : msg.toList.length = 148 := by simpa [Slice.len] using hlen
  have hg :
    ∀ k (hk : k < 4),
      (List.map UInt8.toNat (List.take 4 (List.drop 4 msg.toList)))[k]! =
        (msg.toVector[4 + k]'(by omega)).toNat := by
    intro k hk
    rw [getElem!_pos _ k
        (by
          simp [hlen']
          omega)]
    simp [← Slice.toList_toVector]
  rw [u64_lor_le4]
  simp only [decodeLE4Spec, ← List.map_drop, ← List.map_take, hg 0 (by omega), hg 1 (by omega),
    hg 2 (by omega), hg 3 (by omega)]
  rfl

mp prove consumeInit by
  mp_vcgen
  mp_case post.then =>
    try simp only [consumeInit.Post, consumeInitSpec, bne_iff_ne, ne_eq] at *
    have hne : (msg.toList.map UInt8.toNat).length ≠ initiationLen := by
      simpa [initiationLen] using h_then
    try simp only [hne, Bool.false_eq_true, false_implies]
  mp_case
    post.else.then =>
    try
      simp only [consumeInit.Post, consumeInitSpec, initStart.Post, initOpen.Post, bne_iff_ne,
        ne_eq, Slice.toList_toVector, true_and, ite_true] at *
    have hlen : msg.toList.length = initiationLen := by
      simpa [initiationLen] using Decidable.not_not.mp h_else
    have hlen_nat : (msg.toList.map UInt8.toNat).length = initiationLen := by
      simp only [List.length_map, hlen]
    have hs1 : _ = List.take 32 (List.drop 8 msg.toList) :=
      h_initStart.1.trans
        (by
          congr 2; try clear h_initStart h_initOpen h_then h_else hlen hlen_nat; assumption)
    refine ⟨⟨fun h => by simp_all, fun h => ?_⟩, fun h => by simp_all⟩
    try simp only [hlen_nat, not_true_eq_false, ite_false] at h
    rw [← List.map_drop, ← List.map_take, ← hs1, ← h_initStart.2.1, ← h_initStart.2.2] at h
    split at h
    · simp at h
    · next peer1 ck2 h2 heq1 =>
        split at h
        · simp at h
        · have h_op : _ = true :=
            h_initOpen.1.mpr
              ⟨peer1, ck2, h2, by simp_all [← List.map_drop, ← List.map_take], by
                simp_all [← List.map_drop, ← List.map_take]⟩
          rw [h_op] at h_then; simp at h_then
  mp_case
    loop_entry =>
    all_goals try exact ⟨rfl, rfl, rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    all_goals try (simp at *; try omega)
  mp_case loop_step =>
    all_goals try (simp only [sizeMax]; omega)
    all_goals
      obtain ⟨rfl, -⟩ := Range.split_usize hsplit
      simp only [List.length_append, List.length_singleton] at *
      exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, copy_loop_step (by omega) hinv.2.2.2⟩
  mp_case
    loop_exit =>
    try
      simp only [consumeInit.Post, initStart.Post, initOpen.Post, Init.toSpec, length_range_usize,
        Slice.toList_toVector, true_and, ite_true] at *
    have hlen : msg.toList.length = initiationLen := by
      simpa [initiationLen] using bool_not_bang h_else
    have hlen_nat : (msg.toList.map UInt8.toNat).length = initiationLen := by
      simp only [List.length_map, hlen]
    have hs1 : _ = List.take 32 (List.drop 8 msg.toList) :=
      h_initStart.1.trans
        (by
          congr 2; try clear h_initStart h_initOpen h_then h_else hlen hlen_nat hinv; assumption)
    have ⟨peer1, ck2, h2, stamp1, ck3, h3, hop1, hop2, hpeer, hstamp, hck, hh⟩ :=
      h_initOpen.2 (bool_not_bang ‹¬(!_) = true›)
    have hstamp_eq : List.map UInt8.toNat (Vector.toList init'.stamp) = stamp1 := by
      rw [← hstamp]; congr 1
      apply
        List.ext_getElem
          (by
            simp only [List.length_take, Vector.length_toList]; omega)
      intro j hj1 _
      have hj12 : j < 12 := by
        simp only [Vector.length_toList] at hj1; omega
      simpa [Vector.getElem_toList] using hinv.2.2.2 j hj12 hj12
    have hsender := decodeLE4_at4 (by simpa [Slice.len, initiationLen] using hlen)
    have hspec :
      consumeInitSpec Rfc7748.x25519 (List.map UInt8.toNat priv.toList)
          (List.map UInt8.toNat pub.toList) (List.map UInt8.toNat msg.toList) =
        some
          (InitSpec.mk peer1 stamp1 ck3 h3 (List.map UInt8.toNat ((msg.toList.drop 8).take 32))
            (decodeLE4Spec (List.take 4 (List.drop 4 (List.map UInt8.toNat msg.toList))))) := by
      simp only [consumeInitSpec, hlen_nat, ne_eq, not_true_eq_false, ite_false]
      rw [← List.map_drop, ← List.map_take, ← hs1, ← h_initStart.2.1, ← h_initStart.2.2]
      simp_all [← List.map_drop, ← List.map_take]
    refine ⟨⟨fun _ => by simp only [hspec, Option.isSome_some], fun _ => True.intro⟩, fun _ => ?_⟩
    rw [hspec]; congr 1
    simp_all [hinv.1, hinv.2.1, hinv.2.2.1, List.map_drop, List.map_take]
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try have := msg.bounded
  all_goals
    try
      have h_st :
        ({ start := 0, len := msg.toList.length, bounded := ‹_› } : Slice UInt8).start = 0 := rfl
    try
      simp_all [consumeInit.Pre, initStart.Pre, initOpen.Pre, bne_iff_ne, ne_eq, UInt64.reduceToNat,
        Scalar.toNat_u64, Scalar.toNat_usize, Slice.len, sizeMax_eq]
  all_goals try exact True.intro
  all_goals try omega
  all_goals (exfalso; simp_all [initiationLen]; omega)

/-- `a` is strictly later than `b` in 12-byte big-endian (TAI64N) order. -/
@[expose]
public def stampAfterSpec (a b : List UInt8) : Prop :=
  ∃ i < 12, (∀ j < i, a[j]! = b[j]!) ∧ b[i]! < a[i]!

/-- `stampAfterSpec` is irreflexive. -/
public theorem stampAfterSpec_irrefl (a : List UInt8) : ¬stampAfterSpec a a := by
  rintro ⟨i, -, -, hlt⟩
  exact Nat.lt_irrefl _ hlt

/-- `stampAfterSpec` is transitive. -/
public theorem stampAfterSpec_trans {a b c : List UInt8} (hab : stampAfterSpec b a)
    (hbc : stampAfterSpec c b) : stampAfterSpec c a := by
  rcases hab with ⟨i, hi, heq1, hlt1⟩
  rcases hbc with ⟨k, hk, heq2, hlt2⟩
  by_cases hik : i < k
  · refine ⟨i, hi, fun j hj => (heq2 j (Nat.lt_trans hj hik)).trans (heq1 j hj), ?_⟩
    rw [heq2 i hik]
    exact hlt1
  · by_cases hki : k < i
    · refine ⟨k, hk, fun j hj => (heq2 j hj).trans (heq1 j (Nat.lt_trans hj hki)), ?_⟩
      rw [← heq1 k hki]
      exact hlt2
    · have : i = k := Nat.le_antisymm (Nat.not_lt.mp hki) (Nat.not_lt.mp hik)
      subst this
      exact ⟨i, hi, fun j hj => (heq2 j hj).trans (heq1 j hj), Nat.lt_trans hlt1 hlt2⟩

-- Whether the timestamp `a` is later than `b`: the first byte in which they differ is larger in
-- `a`, both being big-endian.
set_option mp.autoProve false in
public mp def stampAfter (a b : &Arr UInt8 12) ensures
  result = true ↔ stampAfterSpec a.toList b.toList : Bool := do
  let mut decided := false
  let mut later := false
  for i in 0...<12
      invariant pref _ =>
      (decided' = false → (∀ j < pref.length, a[j]! = b[j]!) ∧ later' = false) ∧
        (decided' = true →
          ∃ i < pref.length,
            (∀ j < i, a[j]! = b[j]!) ∧ a[i]! ≠ b[i]! ∧ (later' = true ↔ b[i]! < a[i]!)) do
    if !decided && a[i] != b[i] then
      decided := true
      later := a[i] > b[i]
  return later

private theorem stampAfter_loop_exit_helper {a b : Vector UInt8 12} {decided' later' : Bool}
    (hinv :
      (decided' = false → (∀ j < 12, a[j]! = b[j]!) ∧ later' = false) ∧
        (decided' = true →
          ∃ i < 12, (∀ j < i, a[j]! = b[j]!) ∧ a[i]! ≠ b[i]! ∧ (later' = true ↔ b[i]! < a[i]!))) :
    later' = true ↔ stampAfterSpec a.toList b.toList := by
  have heq_list : ∀ m < 12, a[m]! = a.toList[m]! ∧ b[m]! = b.toList[m]! := fun m hm => by
    have hm' : m < a.toList.length := by
      simp
      exact hm
    have hmb : m < b.toList.length := by
      simp
      exact hm
    rw [getElem!_pos a m hm, getElem!_pos a.toList m hm', getElem!_pos b m hm,
      getElem!_pos b.toList m hmb]
    simp [Vector.getElem_toList]
  by_cases hdec : decided' = false
  · have hpre := hinv.1 hdec
    rw [hpre.2]
    refine ⟨fun h => Bool.noConfusion h, fun ⟨k, hk, _, hlt⟩ => ?_⟩
    have := heq_list k hk
    have heq := hpre.1 k hk
    simp_all
  · have hdec_t : decided' = true := by cases decided' <;> simp_all
    rcases hinv.2 hdec_t with ⟨i, hi, hpre, hne, hiff⟩
    rw [hiff]
    refine ⟨fun hlt => ⟨i, hi, (fun j hj => ?_), ?_⟩, fun ⟨k, hk, hprek, hltk⟩ => ?_⟩
    · have hj' := heq_list j (by omega)
      exact (hj'.1.symm.trans (hpre j hj)).trans hj'.2
    · have hi' := heq_list i hi
      rw [← hi'.1, ← hi'.2]
      exact hlt
    · by_cases hik : i < k
      · have hi' := heq_list i hi
        have hpk := hprek i hik
        exact absurd (by simp_all) hne
      · by_cases hki : k < i
        · have hk' := heq_list k hk
          have hpi := hpre k hki
          simp_all
        · have heq : i = k := by omega
          subst heq
          have hi' := heq_list i hi
          simp_all

mp prove stampAfter by
  mp_vcgen
  mp_case loop_entry => exact ⟨fun _ => ⟨fun j hj => by simp at hj, rfl⟩, fun h => by simp at h⟩
  mp_case loop_step.i.then.then =>
    obtain ⟨rfl, -⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    all_goals try omega
    all_goals
      simp only [List.length_append, List.length_singleton, decide_eq_true_eq] at *
      refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
      have hpre := (hinv.1 (by cases decided' <;> simp_all)).1
      have hlt : pref.length < 12 := by omega
      rw [← getElem!_pos a pref.length hlt, ← getElem!_pos b pref.length hlt] at *
      refine ⟨pref.length, by omega, hpre, by simpa [bne_iff_ne] using h_then_2, ?_⟩
      simp [gt_iff_lt, UInt8.lt_iff_toNat_lt]
  mp_case loop_step.i.else.then =>
    all_goals try (exfalso; cases ‹false = true›)
    all_goals (obtain ⟨rfl, -⟩ := Range.split_usize ‹_ = _ ++ _ :: _›; omega)
  mp_case loop_step =>
    obtain ⟨rfl, -⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
    all_goals try simp only [List.length_append, List.length_singleton, Scalar.toNat_usize] at *
    all_goals try omega
    all_goals
      have hlt12 : pref.length < 12 := by omega
      refine ⟨fun hdec => ?_, fun hdec => ?_⟩
      · have hpre := hinv.1 (by cases decided' <;> simp_all)
        refine ⟨fun j hj => ?_, hpre.2⟩
        rcases (by omega : j = pref.length ∨ j < pref.length) with rfl | hjlt
        · first
          | (exfalso; simp_all; done)
          | ( rw [getElem!_pos a pref.length hlt12, getElem!_pos b pref.length hlt12]
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at *; assumption)
        · exact hpre.1 j hjlt
      · rcases hinv.2 (by cases decided' <;> simp_all) with ⟨k, hk, hpre, hne, hiff⟩
        exact ⟨k, by omega, hpre, hne, hiff⟩
  mp_case loop_exit =>
    simp only [stampAfter.Post, length_range_usize] at *
    exact stampAfter_loop_exit_helper hinv
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try simp [stampAfter.Pre] at *
  all_goals try exact True.intro
  all_goals omega

/-! ## Writing the response -/

-- The empty message of the response under `k`, sealed into `tag` with the additional data that is
-- the hash `h` with `τ` mixed into it: false when it does not fit. The hash is released, since the
-- initiator computes it from the same values and it is only additional data.
set_option mp.autoProve false in
mp def sealEmpty (h : &Arr UInt8 32) (tau : &Arr (Secret UInt8) 32) (k : &Arr (Secret UInt8) 32)
  (tag : &mut [UInt8]) requires 16 ≤ tag.len ensures
  result = true →
    (tag'.toList.take 16).map UInt8.toNat =
      Rfc8439.aeadSeal (k.toList.map UInt8.toNat) (wgNonceSpec 0)
        (mixHashSpec (h.toList.map UInt8.toNat) (tau.toList.map UInt8.toNat)) [] :
  Bool := do
  let mut mixed : Arr (Secret UInt8) 32 := .replicate _ 0
  for i in 0...<32
      invariant pref _ => ∀ (j : Nat) (_ : j < 32), j < pref.length → mixed'[j] = h[j] do
    mixed[i] := h[i]
  Blake2s.mixHash (&mut mixed) (&tau[0...<32])
  let mut aad : Arr UInt8 32 := .replicate _ 0
  for i in 0...<32
      invariant pref _ => ∀ (j : Nat) (_ : j < 32), j < pref.length → aad'[j] = mixed[j] do
    aad[i] := declassify mixed[i]
  let none : Arr UInt8 1 := #v[0]
  return sealMsg (&k) 0 (&aad[0...<32]) (&none[0...<0]) tag

mp prove sealEmpty by
  mp_vcgen
  mp_norm
  mp_case
    loop_entry =>
    all_goals try exact ⟨rfl, rfl, rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    all_goals try (simp at *; try omega)
  mp_case loop_step =>
    all_goals try (simp only [sizeMax]; omega)
    all_goals
      obtain ⟨rfl, -⟩ := Range.split_usize hsplit
      simpa [List.length_append, List.length_singleton] using copy_loop_step (by omega) hinv
  mp_case loop_exit =>
    all_goals try (have := tag.bounded; simp only [sizeMax] at *; omega)
    all_goals
      simp only [sealMsg.Post, length_range_usize, Nat.zero_add, Nat.sub_zero, Slice.len,
        Slice.toList_ofVector, Slice.toList_toVector, ite_true, and_self] at *
    all_goals
      try
        exact
          ⟨Nat.le_refl _, by
            rw [Vector.length_toList]; exact congrArg List.length (by with_reducible assumption)⟩
    all_goals
      rename_i htau _ _ _ _
      intro h_res
      have h_seal' := h_sealMsg h_res
      have hm_eq : Vector.toList mixed' = h.toList :=
        congrArg Vector.toList
          (Vector.ext fun j hj => ‹∀ (j : Nat) (_ : j < 32), j < 32 → mixed'[j] = h[j]› j hj hj)
      have haad_eq : aad' = _ := Vector.ext fun j hj => hinv j hj hj
      have haad_map :
        List.map UInt8.toNat aad'.toList =
          mixHashSpec (h.toList.map UInt8.toNat) (tau.toList.map UInt8.toNat) := by
        simp only [Blake2s.mixHash.Post] at h_mixHash
        rw [haad_eq, h_mixHash, hm_eq, htau, List.map_append]
        rfl
      clear haad_eq hm_eq
      have hne0' : ¬(True ∧ 0 = 1) := fun h => absurd h.2 (by decide)
      simp only [hne0', ↓reduceIte, List.drop_zero, List.take_zero] at *
      simp only [*] at h_seal'
      simpa [*] using h_seal'
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try have := tag.bounded
  all_goals
    try
      simp_all [sealEmpty.Pre, Blake2s.mixHash.Pre, sealMsg.Pre, Slice.len, Slice.toList_toVector,
        Vector.length_toList, Scalar.toNat_usize, sizeMax_eq]
  all_goals try exact True.intro
  all_goals omega

-- The head of the response to `init` in `msg`: its type, the responder's index `index`, the
-- initiator's index and the public key of the ephemeral private key `eph`, with the hash and the
-- chaining key after the public key into `h` and `ck`.
set_option mp.autoProve false in
mp def respHead (eph : &Arr (Secret UInt8) 32) (init : &Init) (index : UInt64)
  (msg : &mut Arr UInt8 256) (h : &mut Arr UInt8 32) (ck : &mut Arr (Secret UInt8) 32) ensures
  (msg'.toList.take 44).map UInt8.toNat =
      [2, 0, 0, 0] ++ le4Spec index ++ le4Spec init.sender.toNat ++
        pkOf Rfc7748.x25519 (eph.toList.map UInt8.toNat) ∧
    h'.toList.map UInt8.toNat =
      mixHashSpec (init.h.toList.map UInt8.toNat)
        (pkOf Rfc7748.x25519 (eph.toList.map UInt8.toNat)) ∧
    ck'.toList.map UInt8.toNat =
      (Rfc7693.kdf (init.ck.toList.map UInt8.toNat)
          (pkOf Rfc7748.x25519 (eph.toList.map UInt8.toNat)) 1)[0]! :
  Unit := do
  let mut epub : Arr UInt8 32 := .replicate _ 0
  publicKey (&eph) (&mut epub)
  msg[0] := 2
  msg[1] := 0
  msg[2] := 0
  msg[3] := 0
  putLE4 (&mut msg) 4 index
  putLE4 (&mut msg) 8 init.sender
  for i in 0...<32
      invariant pref _ =>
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
      have hk4 : k < 4 := by
        simp at hk1; exact hk1
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
        simp [Vector.getElem_toList]
  mp_case loop_step =>
    first
    | ( (try obtain ⟨rfl, -⟩ := Range.split_usize ‹_ = _ ++ _ :: _›)
        (try simp only [Scalar.bound_usize, Scalar.toNat_usize, sizeMax_eq] at *)
        first
        | omega
        | (exfalso; omega))
    | ( obtain ⟨rfl, -⟩ := Range.split_usize hsplit
        simp only [List.length_append, List.length_singleton, Scalar.toNat_usize,
          Scalar.bound_usize, sizeMax_eq] at *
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
    | ( simp only [publicKey.Post, Blake2s.mixHash.Post, kdf1.Post, length_range_usize,
          Nat.sub_zero, and_self, ite_true] at *
        have h_m44 :
          (msg'.toList.take 44).map UInt8.toNat =
            [2, 0, 0, 0] ++ le4Spec index.toNat ++ le4Spec init.sender.toNat ++
              pkOf Rfc7748.x25519 (List.map UInt8.toNat eph.toList) := by
          have h_app :
            (msg'.toList.take 44).map UInt8.toNat =
              (msg'.toList.take 12).map UInt8.toNat ++
                ((msg'.toList.drop 12).take 32).map UInt8.toNat := by
            rw [show 44 = 12 + 32 by rfl, List.take_add, List.map_append]
          have h_32 :
            ((msg'.toList.drop 12).take 32).map UInt8.toNat =
              pkOf Rfc7748.x25519 (List.map UInt8.toNat eph.toList) := by
            simp only [pkOf]
            rw [← h_publicKey]
            with_reducible congr 1
            apply List.ext_getElem
            · simp
            · intro j hj1 hj2
              have hj32 : j < 32 := by
                simp at hj1; exact hj1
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
    (try
        simp_all only [respHead.Pre, publicKey.Pre, putLE4.Pre, Blake2s.mixHash.Pre, kdf1.Pre,
          Nat.sub_zero, and_self, ite_true, Slice.len, Vector.length_toList, Scalar.toNat_usize,
          Scalar.bound_usize, sizeMax])
    (try have := congrArg List.length ‹Slice.toList _ = Vector.toList _›)
    (try simp only [Vector.length_toList] at *)
    first
    | done
    | exact True.intro
    | omega

-- Mix the two shared secrets of `eph` with the initiator's ephemeral and static keys, and the
-- pre-shared key `psk`, into the chaining key `ck`, and seal the empty message into bytes 44 to 60
-- of `msg` with the hash `h`: false when a shared secret is zero.
set_option mp.autoProve false in
mp def respMix (eph psk : &Arr (Secret UInt8) 32) (init : &Init) (h : &Arr UInt8 32)
  (msg : &mut Arr UInt8 256) (ck : &mut Arr (Secret UInt8) 32) ensures
  result = true →
    isZeroBytes (Rfc7748.x25519 (eph.toList.map UInt8.toNat) (init.epub.toList.map UInt8.toNat)) =
        false ∧
      isZeroBytes (Rfc7748.x25519 (eph.toList.map UInt8.toNat) (init.peer.toList.map UInt8.toNat)) =
          false ∧
        (let ck2 :=
          (Rfc7693.kdf (ck.toList.map UInt8.toNat)
              (Rfc7748.x25519 (eph.toList.map UInt8.toNat) (init.epub.toList.map UInt8.toNat))
              1)[0]!
         let ck3 :=
          (Rfc7693.kdf ck2
              (Rfc7748.x25519 (eph.toList.map UInt8.toNat) (init.peer.toList.map UInt8.toNat))
              1)[0]!
         let ks3 := Rfc7693.kdf ck3 (psk.toList.map UInt8.toNat) 3
         ck'.toList.map UInt8.toNat = ks3[0]! ∧
          msg'.toList.take 44 = msg.toList.take 44 ∧
          ((msg'.toList.drop 44).take 16).map UInt8.toNat =
            Rfc8439.aeadSeal ks3[2]! (wgNonceSpec 0)
              (mixHashSpec (h.toList.map UInt8.toNat) ks3[1]!) []) :
  Bool := do
  if !mixDh1 (&mut ck) (&eph) (&init.epub) then
    return false
  if !mixDh1 (&mut ck) (&eph) (&init.peer) then
    return false
  let mut tau : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut k : Arr (Secret UInt8) 32 := .replicate _ 0
  let last : Arr (Secret UInt8) 32 := ck
  kdf3 (&last) (&psk[0...<32]) (&mut ck) (&mut tau) (&mut k)
  return sealEmpty (&h) (&tau) (&k) (&mut msg[44...<60])

private theorem respMix_post_step {msg msg' : Vector UInt8 256} {xMsg : Slice UInt8}
    {b : Vector UInt8 xMsg.len} {h ck' tau k ck's taus ks : List Nat}
    (hslice :
      xMsg.toList = List.take (60 - 44) (List.drop 44 msg.toList) ∧
        msg'.toList = List.take 44 msg.toList ++ b.toList ++ List.drop (44 + (60 - 44)) msg.toList)
    (hkeys :
      (ck' = ck's ∧ tau = taus ∧ k = ks) ∧
        (b.toList.take 16).map UInt8.toNat =
          Rfc8439.aeadSeal k (wgNonceSpec 0) (mixHashSpec h tau) []) :
    ck' = ck's ∧
      msg'.toList.take 44 = msg.toList.take 44 ∧
      ((msg'.toList.drop 44).take 16).map UInt8.toNat =
        Rfc8439.aeadSeal ks (wgNonceSpec 0) (mixHashSpec h taus) [] := by
  have hb : b.toList.length = 16 := by
    rw [Vector.length_toList, Slice.len, hslice.1, List.length_take, List.length_drop,
      Vector.length_toList]
    omega
  have hframe :=
    slice_write_frame (out := msg) (a := msg') (lo := 44) (n := 16) ⟨by omega, hb⟩
      (by simpa using hslice.2)
  refine ⟨hkeys.1.1, hframe.prefixEq, ?_⟩
  have hwin : (msg'.toList.drop 44).take 16 = b.toList := by simpa [hb] using hframe.windowEq
  rw [hwin, ← hkeys.1.2.1, ← hkeys.1.2.2]
  have hs := hkeys.2
  rwa [List.take_of_length_le (by omega : b.toList.length ≤ 16)] at hs

mp prove respMix by
  mp_vcgen
  mp_case post.then =>
    simp only [respMix.Post] at *
    intro h
    simp at h
  mp_case post.else.then =>
    simp only [respMix.Post] at *
    intro h
    simp at h
  mp_case post.else.else =>
    first
    | (simp only [sizeMax]; omega)
    | ( refine ⟨by omega, ?_⟩
        simp only [Nat.reduceEqDiff, false_and, ite_false] at *
        have h_x_eq : x.toList = List.take (60 - 44) (List.drop 44 msg.toList) := by assumption
        have h_len := congrArg List.length h_x_eq
        rw [List.length_take, List.length_drop, Vector.length_toList] at h_len
        rw [Slice.toList_ofVector, Vector.length_toList, Slice.len, h_len]
        try omega)
    | ( intro h_res
        simp only [mixDh1.Post, kdf3.Post, sealEmpty.Post] at h_mixDh1 h_mixDh1_2 h_kdf3 h_sealEmpty
        simp only [Slice.toList_ofVector, Nat.sub_zero, and_self, ite_true, Nat.reduceEqDiff,
          false_and, ite_false] at *
        have hnz1 := h_mixDh1.1.mp (bool_not_bang h_else)
        have hck1 := h_mixDh1.2.1 (bool_not_bang h_else)
        have hnz2 := h_mixDh1_2.1.mp (bool_not_bang h_else_2)
        have hck2 := h_mixDh1_2.2.1 (bool_not_bang h_else_2)
        have h_head0 : ∀ (l : List (List Nat)), l.head! = l[0]! := fun l => by cases l <;> rfl
        rw [h_head0] at hck1 hck2
        have hck' := congrArg (·[0]!) h_kdf3
        have htau := congrArg (·[1]!) h_kdf3
        have hk := congrArg (·[2]!) h_kdf3
        simp only [List.getElem!_cons_zero] at hck'
        simp only [List.getElem!_cons_succ, List.getElem!_cons_zero] at htau hk
        rename_i hpsk hxmsg hmsg'
        have hpsk_m := congrArg (List.map UInt8.toNat) hpsk
        rw [hpsk_m, hck2, hck1] at hck' htau hk
        with_reducible
          exact
            ⟨hnz1, hnz2, respMix_post_step ⟨hxmsg, hmsg'⟩ ⟨⟨hck', htau, hk⟩, h_sealEmpty h_res⟩⟩)
  all_goals
    (try
        simp only [respMix.Pre, mixDh1.Pre, kdf3.Pre, sealEmpty.Pre, Slice.len, Nat.sub_zero,
          and_self, ite_true, Nat.reduceEqDiff, false_and, ite_false] at *)
    (try rw [‹x.toList = psk.toList›, Vector.length_toList])
    (try
        rw [‹x.toList = List.take (60 - 44) (List.drop 44 msg.toList)›, List.length_take,
          List.length_drop, Vector.length_toList])
    first
    | done
    | exact True.intro
    | (try omega)

-- Write the response to `init` of 92 bytes into `msg`, with the responder's index `index`, its
-- ephemeral private key `eph` and the pre-shared key `psk`, and derive the keys of the transport,
-- `send` and `recv`, which are the initiator's receiving and sending keys: false when a shared
-- secret is zero. The response's second MAC is zero.
set_option mp.autoProve false in
public mp def respond (psk eph : &Arr (Secret UInt8) 32) (init : &Init) (index : UInt64)
  (msg : &mut Arr UInt8 256) (send recv : &mut Arr (Secret UInt8) 32) ensures
  result = true →
    ∃ resp92 ks kr,
      respMsgSpec Rfc7748.x25519 (pkOf Rfc7748.x25519) (psk.toList.map UInt8.toNat)
            (eph.toList.map UInt8.toNat) init.toSpec index =
          some (resp92, ks, kr) ∧
        (msg'.toList.take 92).map UInt8.toNat = resp92 ∧
        send'.toList.map UInt8.toNat = ks ∧ recv'.toList.map UInt8.toNat = kr :
  Bool := do
  let mut h : Arr UInt8 32 := .replicate _ 0
  let mut ck : Arr (Secret UInt8) 32 := .replicate _ 0
  respHead (&eph) (&init) index (&mut msg) (&mut h) (&mut ck)
  if !respMix (&eph) (&psk) (&init) (&h) (&mut msg) (&mut ck) then
    return false
  let mut m : Arr UInt8 16 := .replicate _ 0
  mac1 (&init.peer) (&msg[0...<60]) (&mut m)
  for i in 0...<16
      invariant pref _ =>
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

/-- Slice framing facts after the MAC1/zero-tail copy loop of `respond`. This is proof-only
evidence. -/
private structure RespondSlices (msgMix msg' : Vector UInt8 256) (m : Vector UInt8 16) : Prop where
  /-- bytes `[0, 60)` are preserved -/
  take60 : List.take 60 msg'.toList = List.take 60 msgMix.toList
  /-- bytes `[44, 60)` are preserved -/
  tag16 :
    ((msg'.toList.drop 44).take 16).map UInt8.toNat =
      ((msgMix.toList.drop 44).take 16).map UInt8.toNat
  /-- bytes `[60, 76)` hold `m` -/
  mac16 : ((msg'.toList.drop 60).take 16).map UInt8.toNat = m.toList.map UInt8.toNat
  /-- bytes `[76, 92)` are zero -/
  zero16 : ((msg'.toList.drop 76).take 16).map UInt8.toNat = List.replicate 16 0

private theorem respond_loop_exit_slices {msg_mix msg' : Vector UInt8 256} {m : Vector UInt8 16}
    (hinv :
      (∀ (j : Nat) (_ : j < 60), msg'[j] = msg_mix[j]) ∧
        ∀ (j : Nat) (_ : j < 16), j < 16 → msg'[60 + j] = m[j] ∧ msg'[76 + j] = 0) :
    RespondSlices msg_mix msg' m := by
  refine ⟨List.ext_getElem (by simp) fun j hj1 _ => ?_, ?_, ?_, ?_⟩
  · have hj60 : j < 60 := by
      simp at hj1
      exact hj1
    simpa [Vector.getElem_toList] using hinv.1 j hj60
  · apply congrArg (List.map UInt8.toNat)
    apply List.ext_getElem (by simp) fun j hj1 _ => ?_
    have hj60 : 44 + j < 60 := by
      simp at hj1
      omega
    simpa [Vector.getElem_toList] using hinv.1 (44 + j) hj60
  · with_reducible congr 1
    apply List.ext_getElem (by simp) fun j hj1 _ => ?_
    have hj16 : j < 16 := by
      simp at hj1
      exact hj1
    simpa [Vector.getElem_toList] using (hinv.2 j hj16 hj16).1
  · apply List.ext_getElem (by simp) fun j hj1 _ => ?_
    have hj16 : j < 16 := by
      simp at hj1
      exact hj1
    have hz := (hinv.2 j hj16 hj16).2
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop, Vector.getElem_toList,
      List.getElem_replicate]
    rw [hz]
    rfl

private theorem respMsgSpec_eq {dh : List Nat → List Nat → List Nat} {pk : List Nat → List Nat}
    {psk eph : List Nat} {init : InitSpec} {index : Nat}
    (hnz : isZeroBytes (dh eph init.epub) = false ∧ isZeroBytes (dh eph init.peer) = false) :
    let epr := pk eph
    let ck1 := (Rfc7693.kdf init.ck epr 1)[0]!
    let ck2 := (Rfc7693.kdf ck1 (dh eph init.epub) 1)[0]!
    let ck3 := (Rfc7693.kdf ck2 (dh eph init.peer) 1)[0]!
    let ks3 := Rfc7693.kdf ck3 psk 3
    let body60 :=
      ([2, 0, 0, 0] ++ le4Spec index ++ le4Spec init.sender ++ epr) ++
        Rfc8439.aeadSeal ks3[2]! (wgNonceSpec 0) (mixHashSpec (mixHashSpec init.h epr) ks3[1]!) []
    let ks2 := Rfc7693.kdf ks3[0]! [] 2
    respMsgSpec dh pk psk eph init index =
      some (body60 ++ mac1NatSpec init.peer body60 ++ List.replicate 16 0, ks2[1]!, ks2[0]!) := by
  simp only [respMsgSpec, hnz.1, hnz.2, Bool.false_eq_true, ↓reduceIte]

mp prove respond by
  mp_vcgen
  mp_case post.then =>
    simp only [respond.Post] at *
    intro h
    simp at h
  mp_case loop_entry => exact ⟨fun j _ => rfl, fun j _ hj => by simp at hj⟩
  mp_case loop_step =>
    first
    | (simp only [sizeMax]; omega)
    | ( exfalso
        simp only [Scalar.toNat, id] at *
        have _h_sb : Scalar.bound Nat = 4294967296 := rfl
        omega)
    | ( obtain ⟨rfl, -⟩ := Range.split_usize hsplit
        simp only [List.length_append, List.length_singleton] at *
        refine ⟨fun j hj => ?_, fun j hj hlt => ?_⟩
        · rw [Vector.getElem_set_ne _ _ (by omega), Vector.getElem_set_ne _ _ (by omega)]
          exact hinv.1 j hj
        · rw [Vector.getElem_set_ne _ _ (by omega), Vector.getElem_set]
          split
          · refine
              ⟨by
                congr 1; omega, ?_⟩
            rw [Vector.getElem_set]
            split <;>
              first
              | rfl
              | (exfalso; omega)
          · rw [Vector.getElem_set_ne _ _ (by omega), Vector.getElem_set_ne _ _ (by omega)]
            exact hinv.2 j hj (by omega))
  mp_case loop_exit =>
    first
    | (simp only [sizeMax]; omega)
    | ( simp only [respond.Post, respHead.Post, respMix.Post, mac1.Post, kdf2.Post,
          length_range_usize, Nat.sub_zero, List.drop_zero, true_and, Nat.reduceEqDiff, ite_false,
          List.take_zero] at *
        intro _
        rcases h_respMix (bool_not_bang h_else) with ⟨hdh1, hdh2, hck, hm44, htag⟩
        have hsl := respond_loop_exit_slices hinv
        have h_mac1_apply :
          ∀ {s : Slice UInt8} {v : Vector UInt8 256},
            s.toList = List.take 60 v.toList →
              mac1Spec init.peer.toList s.toList =
                mac1NatSpec (init.peer.toList.map UInt8.toNat)
                  ((List.take 60 v.toList).map UInt8.toNat) :=
          fun h => by
          rw [h]
          rfl
        have h_mac1' := h_mac1.trans (h_mac1_apply (by with_reducible assumption))
        have hx0 : x.toList = [] := by with_reducible assumption
        rw [hx0, List.map_nil] at h_kdf2
        have hk_send := congrArg (·[1]!) h_kdf2
        simp only [List.getElem!_cons_succ, List.getElem!_cons_zero] at hk_send
        have hk_recv := congrArg (·[0]!) h_kdf2
        simp only [List.getElem!_cons_zero] at hk_recv
        have h_take44 :
          (msg'.toList.take 44).map UInt8.toNat =
            [2, 0, 0, 0] ++ le4Spec index.toNat ++ le4Spec init.sender.toNat ++
              pkOf Rfc7748.x25519 (eph.toList.map UInt8.toNat) := by
          have h1 := congrArg (List.take 44) hsl.take60
          simp only [List.take_take, Nat.min_eq_left (by omega : 44 ≤ 60)] at h1
          rw [h1, hm44]
          exact h_respHead.1
        have h60 : (60 : Nat) = 44 + 16 := rfl
        have h76 : (76 : Nat) = 60 + 16 := rfl
        have h92 : (92 : Nat) = 76 + 16 := rfl
        with_reducible rw [h_respHead.2.1, h_respHead.2.2] at htag
        with_reducible rw [h_respHead.2.2] at hck
        have hm60 :
          (msg'.toList.take 60).map UInt8.toNat =
            ([2, 0, 0, 0] ++ le4Spec index.toNat ++ le4Spec init.sender.toNat ++
                pkOf Rfc7748.x25519 (eph.toList.map UInt8.toNat)) ++
              ((msg'.toList.drop 44).take 16).map UInt8.toNat := by
          rw [h60, List.take_add, List.map_append, h_take44]
        with_reducible rw [hsl.tag16, htag] at hm60
        have hspec :=
          respMsgSpec_eq (dh := Rfc7748.x25519) (pk := pkOf Rfc7748.x25519) (psk :=
            psk.toList.map UInt8.toNat) (eph := eph.toList.map UInt8.toNat) (init := init.toSpec)
            (index := index.toNat) ⟨hdh1, hdh2⟩
        dsimp only at hspec
        with_reducible refine ⟨_, _, _, hspec, ?_, ?_, ?_⟩
        · dsimp only [Init.toSpec]
          with_reducible
            rw [h92, List.take_add, h76, List.take_add, List.map_append, List.map_append, hsl.mac16,
              h_mac1', ← hsl.take60, hsl.zero16, hm60]
        · dsimp only [Init.toSpec]
          with_reducible rw [hk_send, hck]
        · dsimp only [Init.toSpec]
          with_reducible rw [hk_recv, hck])
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    (try clear h_respHead h_respMix h_mac1 h_kdf2)
    (try
        simp only [respond.Pre, respHead.Pre, respMix.Pre, mac1.Pre, kdf2.Pre, Slice.len,
          Nat.zero_add, Nat.sub_zero, true_and, Nat.reduceEqDiff, ite_false, Scalar.toNat_usize,
          sizeMax] at *)
    (try rw [‹x.toList = []›, List.length_nil])
    (try
        rw [‹x.toList = List.take 60 (List.drop 0 _)›, List.length_take, List.length_drop,
          Vector.length_toList])
    (try have _h_sb : Scalar.bound Nat = 4294967296 := rfl)
    first
    | done
    | exact True.intro
    | (try omega)

private theorem length_le4Spec (n : Nat) : (le4Spec n).length = 4 := by simp [le4Spec]

private theorem list_drop_take_mid {α : Type} (a b c : List α) :
    ((a ++ b ++ c).drop a.length).take b.length = b := by
  rw [List.append_assoc, List.drop_left' rfl, List.take_left' rfl]

private theorem list_drop_take_prefix {α : Type} (a b : List α) : (a ++ b).take a.length = a := by
  rw [List.take_left' rfl]

/-- Abstract Diffie-Hellman function together with its public-key length and commutativity laws.
This is a mix: `dh` is data and `pkLen` and `comm` are proofs. -/
public structure NoiseDhSpec where
  /-- the Diffie-Hellman function on 32-byte key lists -/
  dh : List Nat → List Nat → List Nat
  /-- public keys derived from 32-byte private keys have length 32 -/
  pkLen : ∀ k, k.length = 32 → (pkOf dh k).length = 32
  /-- DH commutes across static/ephemeral public-key derivation -/
  comm : ∀ a b, a.length = 32 → b.length = 32 → dh a (pkOf dh b) = dh b (pkOf dh a)

/-- Inputs for a two-party `Noise_IKpsk2` handshake roundtrip. This is proof-only data. -/
public structure NoiseHandshakeInputs where
  /-- initiator static private key -/
  s_i : List Nat
  /-- responder static private key -/
  s_r : List Nat
  /-- initiator ephemeral private key -/
  e_i : List Nat
  /-- responder ephemeral private key -/
  e_r : List Nat
  /-- pre-shared key -/
  psk : List Nat
  /-- 12-byte TAI64N timestamp -/
  ts : List Nat
  /-- initiator sender index -/
  sender : Nat
  /-- responder sender index -/
  index : Nat

/-- Validity assumptions on key lengths and non-zero DH shared secrets for a `Noise_IKpsk2`
handshake. This is proof-only evidence. -/
public structure NoiseHandshakeValid (dhSpec : NoiseDhSpec) (inp : NoiseHandshakeInputs) :
    Prop where
  /-- initiator static private key has 32 bytes -/
  hs_i : inp.s_i.length = 32
  /-- responder static private key has 32 bytes -/
  hs_r : inp.s_r.length = 32
  /-- initiator ephemeral private key has 32 bytes -/
  he_i : inp.e_i.length = 32
  /-- responder ephemeral private key has 32 bytes -/
  he_r : inp.e_r.length = 32
  /-- TAI64N timestamp has 12 bytes -/
  hts : inp.ts.length = 12
  /-- DH `(e_i, pk s_r)` is non-zero -/
  nz1 : isZeroBytes (dhSpec.dh inp.e_i (pkOf dhSpec.dh inp.s_r)) = false
  /-- DH `(s_i, pk s_r)` is non-zero -/
  nz2 : isZeroBytes (dhSpec.dh inp.s_i (pkOf dhSpec.dh inp.s_r)) = false
  /-- DH `(e_r, pk e_i)` is non-zero -/
  nz3 : isZeroBytes (dhSpec.dh inp.e_r (pkOf dhSpec.dh inp.e_i)) = false
  /-- DH `(e_r, pk s_i)` is non-zero -/
  nz4 : isZeroBytes (dhSpec.dh inp.e_r (pkOf dhSpec.dh inp.s_i)) = false

/-- Outcome of the initiation half of `Noise_IKpsk2`: responder's decoded `InitSpec`,
initiation message, and spec proofs. This is proof-only evidence. -/
private structure NoiseInitHalf (dhSpec : NoiseDhSpec) (inp : NoiseHandshakeInputs)
    (init : InitSpec) (msg1 : List Nat) : Prop where
  /-- responder recovered the initiator's static public key -/
  peerEq : init.peer = pkOf dhSpec.dh inp.s_i
  /-- responder recovered the initiation timestamp -/
  stampEq : init.stamp = inp.ts
  /-- responder recovered the initiator's ephemeral public key -/
  epubEq : init.epub = pkOf dhSpec.dh inp.e_i
  /-- `initMsgSpec` succeeds with `(msg1, init.ck, init.h)` -/
  initEq :
    initMsgSpec dhSpec.dh (pkOf dhSpec.dh) (pkOf dhSpec.dh inp.s_r) (pkOf dhSpec.dh inp.s_i) inp.s_i
        inp.e_i inp.sender inp.ts =
      some (msg1, init.ck, init.h)
  /-- `consumeInitSpec` recovers `init` -/
  consumeEq : consumeInitSpec dhSpec.dh inp.s_r (pkOf dhSpec.dh inp.s_r) msg1 = some init

/-- End-to-end `Noise_IKpsk2` handshake roundtrip outcome: initiator and responder agree on
complementary 32-byte transport keys `(kSend, kRecv)`. This is proof-only evidence. -/
public structure NoiseRoundtrip (dhSpec : NoiseDhSpec) (inp : NoiseHandshakeInputs)
    (kSend kRecv : List Nat) : Prop where
  /-- initiator's send key has 32 bytes -/
  kSendLen : kSend.length = 32
  /-- initiator's receive key has 32 bytes -/
  kRecvLen : kRecv.length = 32
  /-- a valid initiation and response exist deriving complementary keys `(kSend, kRecv)` -/
  transcript :
    ∃ msg1 ck_i h_i init msg2,
      initMsgSpec dhSpec.dh (pkOf dhSpec.dh) (pkOf dhSpec.dh inp.s_r) (pkOf dhSpec.dh inp.s_i)
            inp.s_i inp.e_i inp.sender inp.ts =
          some (msg1, ck_i, h_i) ∧
        consumeInitSpec dhSpec.dh inp.s_r (pkOf dhSpec.dh inp.s_r) msg1 = some init ∧
        respMsgSpec dhSpec.dh (pkOf dhSpec.dh) inp.psk inp.e_r init inp.index =
          some (msg2, kRecv, kSend) ∧
        consumeRespSpec dhSpec.dh (pkOf dhSpec.dh inp.s_i) inp.s_i inp.psk inp.e_i ck_i h_i msg2 =
          some (kSend, kRecv)

private theorem openPart_sealPart (dh : List Nat → List Nat → List Nat)
    (aPriv bPub aPub bPriv plain ck h : List Nat) (h_comm : dh aPriv bPub = dh bPriv aPub)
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
  have h_ct_len :
    (Rfc8439.aeadSeal (Rfc7693.kdf ck (dh aPriv bPub) 2)[1]! (wgNonceSpec 0) h plain).length =
      plain.length + 16 :=
    length_aeadSeal h plain ⟨hk_len, length_wgNonceSpec 0⟩
  rw [ite_eq_right_iff.mpr (fun hne => absurd h_ct_len hne)]
  have h_open :=
    Rfc8439.aeadOpen_aeadSeal ((Rfc7693.kdf ck (dh aPriv bPub) 2)[1]!) (wgNonceSpec 0) h plain
      hk_len (length_wgNonceSpec 0)
  rw [h_open]

private theorem sealPartSpec_ct_len {dh : List Nat → List Nat → List Nat}
    {priv peer plain ck h ct ck' h' : List Nat} (hnz : isZeroBytes (dh priv peer) = false)
    (hs : sealPartSpec dh priv peer plain ck h = some (ct, ck', h')) :
    ct.length = plain.length + 16 := by
  simp only [sealPartSpec, hnz, Bool.false_eq_true, ↓reduceIte] at hs
  cases hs
  exact
    length_aeadSeal h plain ⟨length_kdf_get ck (dh priv peer) 2 1 (by omega), length_wgNonceSpec 0⟩

private theorem initMsg_slices {sender : Nat} {epub encS encT mac1 : List Nat}
    (he : epub.length = 32) (hs : encS.length = 48) (ht : encT.length = 28)
    (hm : mac1.length = 16) :
    let msg40 := [1, 0, 0, 0] ++ le4Spec sender ++ epub
    let msg1 := msg40 ++ encS ++ encT ++ mac1 ++ List.replicate 16 0
    msg1.length = initiationLen ∧
      (msg1.drop 8).take 32 = epub ∧
      (msg1.drop 40).take 48 = encS ∧ (msg1.drop 88).take 28 = encT := by
  dsimp only
  have hm40 : ([1, 0, 0, 0] ++ le4Spec sender ++ epub).length = 40 := by simp [length_le4Spec, he]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_replicate, hm40, hs, ht, hm, initiationLen]
  · have hl : ([1, 0, 0, 0] ++ le4Spec sender).length = 8 := by simp [length_le4Spec]
    have heq :
      [1, 0, 0, 0] ++ le4Spec sender ++ epub ++ encS ++ encT ++ mac1 ++ List.replicate 16 0 =
        ([1, 0, 0, 0] ++ le4Spec sender) ++ epub ++
          (encS ++ encT ++ mac1 ++ List.replicate 16 0) := by
      simp only [List.append_assoc]
    rw [heq, ← hl, ← he, list_drop_take_mid]
  · have heq :
      [1, 0, 0, 0] ++ le4Spec sender ++ epub ++ encS ++ encT ++ mac1 ++ List.replicate 16 0 =
        ([1, 0, 0, 0] ++ le4Spec sender ++ epub) ++ encS ++
          (encT ++ mac1 ++ List.replicate 16 0) := by
      simp only [List.append_assoc]
    rw [heq, ← hm40, ← hs, list_drop_take_mid]
  · have hl : ([1, 0, 0, 0] ++ le4Spec sender ++ epub ++ encS).length = 88 := by
      simp [length_le4Spec, he, hs]
    have heq :
      [1, 0, 0, 0] ++ le4Spec sender ++ epub ++ encS ++ encT ++ mac1 ++ List.replicate 16 0 =
        ([1, 0, 0, 0] ++ le4Spec sender ++ epub ++ encS) ++ encT ++
          (mac1 ++ List.replicate 16 0) := by
      simp only [List.append_assoc]
    rw [heq, ← hl, ← ht, list_drop_take_mid]

private theorem respMsg_slices {index sender : Nat} {epr tag mac1 : List Nat} (he : epr.length = 32)
    (ht : tag.length = 16) (hm : mac1.length = 16) :
    let msg44 := [2, 0, 0, 0] ++ le4Spec index ++ le4Spec sender ++ epr
    let body60 := msg44 ++ tag
    let msg2 := body60 ++ mac1 ++ List.replicate 16 0
    msg2.length = responseLen ∧
      msg2.take 60 = body60 ∧
      (msg2.drop 60).take 16 = mac1 ∧
      (msg2.drop 12).take 32 = epr ∧ (msg2.drop 44).take 16 = tag := by
  dsimp only
  have hm44 : ([2, 0, 0, 0] ++ le4Spec index ++ le4Spec sender ++ epr).length = 44 := by
    simp [length_le4Spec, he]
  have hb60 : ([2, 0, 0, 0] ++ le4Spec index ++ le4Spec sender ++ epr ++ tag).length = 60 := by
    simp [length_le4Spec, he, ht]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_replicate, hb60, hm, responseLen]
  · have heq :
      [2, 0, 0, 0] ++ le4Spec index ++ le4Spec sender ++ epr ++ tag ++ mac1 ++ List.replicate 16 0 =
        ([2, 0, 0, 0] ++ le4Spec index ++ le4Spec sender ++ epr ++ tag) ++
          (mac1 ++ List.replicate 16 0) := by
      simp only [List.append_assoc]
    rw [heq, ← hb60, list_drop_take_prefix]
  · rw [← hb60, ← hm, list_drop_take_mid]
  · have hl : ([2, 0, 0, 0] ++ le4Spec index ++ le4Spec sender).length = 12 := by
      simp [length_le4Spec]
    have heq :
      [2, 0, 0, 0] ++ le4Spec index ++ le4Spec sender ++ epr ++ tag ++ mac1 ++ List.replicate 16 0 =
        ([2, 0, 0, 0] ++ le4Spec index ++ le4Spec sender) ++ epr ++
          (tag ++ mac1 ++ List.replicate 16 0) := by
      simp only [List.append_assoc]
    rw [heq, ← hl, ← he, list_drop_take_mid]
  · have heq :
      [2, 0, 0, 0] ++ le4Spec index ++ le4Spec sender ++ epr ++ tag ++ mac1 ++ List.replicate 16 0 =
        ([2, 0, 0, 0] ++ le4Spec index ++ le4Spec sender ++ epr) ++ tag ++
          (mac1 ++ List.replicate 16 0) := by
      simp only [List.append_assoc]
    rw [heq, ← hm44, ← ht, list_drop_take_mid]

private theorem noise_ikpsk2_init_half (dhSpec : NoiseDhSpec) (inp : NoiseHandshakeInputs)
    (valid : NoiseHandshakeValid dhSpec inp) : ∃ init msg1, NoiseInitHalf dhSpec inp init msg1 := by
  let dh := dhSpec.dh
  have hp_si : (pkOf dh inp.s_i).length = 32 := dhSpec.pkLen inp.s_i valid.hs_i
  have hp_ei : (pkOf dh inp.e_i).length = 32 := dhSpec.pkLen inp.e_i valid.he_i
  let head := initHeadSpec (pkOf dh) (pkOf dh inp.s_r) inp.e_i inp.sender
  let msg40 := head.1
  let ck1 := head.2.1
  let h1 := head.2.2
  have h_s1 :=
    openPart_sealPart dh inp.e_i (pkOf dh inp.s_r) (pkOf dh inp.e_i) inp.s_r (pkOf dh inp.s_i) ck1
      h1 (dhSpec.comm inp.e_i inp.s_r valid.he_i valid.hs_r) valid.nz1
  cases h_seal1 : sealPartSpec dh inp.e_i (pkOf dh inp.s_r) (pkOf dh inp.s_i) ck1 h1 with
  | none =>
    rw [h_seal1] at h_s1
    exact False.elim h_s1
  | some p1 =>
    rcases p1 with ⟨encS, ck2, h2⟩
    rw [h_seal1] at h_s1
    have h_s2 :=
      openPart_sealPart dh inp.s_i (pkOf dh inp.s_r) (pkOf dh inp.s_i) inp.s_r inp.ts ck2 h2
        (dhSpec.comm inp.s_i inp.s_r valid.hs_i valid.hs_r) valid.nz2
    cases h_seal2 : sealPartSpec dh inp.s_i (pkOf dh inp.s_r) inp.ts ck2 h2 with
    | none =>
      rw [h_seal2] at h_s2
      exact False.elim h_s2
    | some p2 =>
      rcases p2 with ⟨encT, ck3, h3⟩
      rw [h_seal2] at h_s2
      have h_encS_len : encS.length = 48 := by rw [sealPartSpec_ct_len valid.nz1 h_seal1, hp_si]
      have h_encT_len : encT.length = 28 := by rw [sealPartSpec_ct_len valid.nz2 h_seal2, valid.hts]
      let body116 := msg40 ++ encS ++ encT
      let mac1 := mac1NatSpec (pkOf dh inp.s_r) body116
      let msg1 := body116 ++ mac1 ++ List.replicate 16 0
      have hmac_len : mac1.length = 16 := length_mac _ _
      have hsl :=
        initMsg_slices (sender := inp.sender) (mac1 := mac1) hp_ei h_encS_len h_encT_len hmac_len
      refine
        ⟨⟨pkOf dh inp.s_i, inp.ts, ck3, h3, pkOf dh inp.e_i, decodeLE4Spec ((msg1.drop 4).take 4)⟩,
          msg1, ⟨rfl, rfl, rfl, ?_, ?_⟩⟩
      · dsimp only [dh, ck1, h1, head] at h_seal1 h_seal2
        simp only [initMsgSpec, h_seal1, h_seal2]
        rfl
      · dsimp only at hsl
        dsimp only [msg1, body116, msg40, head]
        simp only [consumeInitSpec, initHeadSpec, hsl.1, ne_eq, not_true_eq_false, ↓reduceIte]
        rw [hsl.2.1, hsl.2.2.1, hsl.2.2.2]
        have h_ck1 : (Rfc7693.kdf chainStartCkSpec (pkOf dh inp.e_i) 1)[0]! = ck1 := by
          simp [ck1, head, initHeadSpec, kdf_head_eq_get0]
        rw [h_ck1,
          show mixHashSpec (chainStartHSpec (pkOf dh inp.s_r)) (pkOf dh inp.e_i) = h1 from rfl]
        rw [hp_si] at h_s1
        rw [h_s1]
        dsimp only
        rw [valid.hts] at h_s2
        rw [h_s2]

private theorem noise_ikpsk2_resp_half (dhSpec : NoiseDhSpec) (inp : NoiseHandshakeInputs)
    (valid : NoiseHandshakeValid dhSpec inp) {init : InitSpec} {msg1 : List Nat}
    (half : NoiseInitHalf dhSpec inp init msg1) :
    ∃ kSend kRecv, NoiseRoundtrip dhSpec inp kSend kRecv := by
  let dh := dhSpec.dh
  have hp_er : (pkOf dh inp.e_r).length = 32 := dhSpec.pkLen inp.e_r valid.he_r
  let epr := pkOf dh inp.e_r
  let h1_r := mixHashSpec init.h epr
  let ck1_r := (Rfc7693.kdf init.ck epr 1)[0]!
  let ck2_r := (Rfc7693.kdf ck1_r (dh inp.e_r (pkOf dh inp.e_i)) 1)[0]!
  let ck3_r := (Rfc7693.kdf ck2_r (dh inp.e_r (pkOf dh inp.s_i)) 1)[0]!
  let ks3 := Rfc7693.kdf ck3_r inp.psk 3
  let ck4_r := ks3[0]!
  let tau_r := ks3[1]!
  let k_r := ks3[2]!
  let aad_r := mixHashSpec h1_r tau_r
  let tag_r := Rfc8439.aeadSeal k_r (wgNonceSpec 0) aad_r []
  let body60 := [2, 0, 0, 0] ++ le4Spec inp.index ++ le4Spec init.sender ++ epr ++ tag_r
  let m1_r := mac1NatSpec (pkOf dh inp.s_i) body60
  let msg2_r := body60 ++ m1_r ++ List.replicate 16 0
  let ks2 := Rfc7693.kdf ck4_r [] 2
  have h_kr_len : k_r.length = 32 := length_kdf_get ck3_r inp.psk 3 2 (by omega)
  have h_tag_len : tag_r.length = 16 := by
    simpa using length_aeadSeal aad_r [] ⟨h_kr_len, length_wgNonceSpec 0⟩
  have hmac_len : m1_r.length = 16 := length_mac _ _
  have hsl :=
    respMsg_slices (index := inp.index) (sender := init.sender) (mac1 := m1_r) hp_er h_tag_len
      hmac_len
  have h_open_tag : Rfc8439.aeadOpen k_r (wgNonceSpec 0) aad_r [] tag_r = some [] := by
    simpa using
      Rfc8439.aeadOpen_aeadSeal k_r (wgNonceSpec 0) aad_r [] h_kr_len (length_wgNonceSpec 0)
  refine
    ⟨ks2[0]!, ks2[1]!, length_kdf_get ck4_r [] 2 0 (by omega),
      length_kdf_get ck4_r [] 2 1 (by omega),
      ⟨msg1, init.ck, init.h, init, msg2_r, half.initEq, half.consumeEq, ?_, ?_⟩⟩
  · simp only [respMsgSpec, half.peerEq, half.epubEq, valid.nz3, valid.nz4, Bool.false_eq_true,
      ↓reduceIte]
    rfl
  · dsimp only at hsl
    dsimp only [msg2_r, body60, epr]
    simp only [consumeRespSpec, hsl.1, ne_eq, not_true_eq_false, ↓reduceIte]
    rw [ite_eq_right_iff.mpr (fun hne => absurd (by rw [hsl.2.2.1, hsl.2.1]) hne)]
    rw [hsl.2.2.2.1, hsl.2.2.2.2, kdf_head_eq_get0 init.ck (pkOf dh inp.e_r),
      dhSpec.comm inp.e_i inp.e_r valid.he_i valid.he_r, valid.nz3]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [kdf_head_eq_get0, dhSpec.comm inp.s_i inp.e_r valid.hs_i valid.he_r, valid.nz4]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [kdf_head_eq_get0, h_open_tag]

/-- End-to-end `Noise_IKpsk2` key-agreement roundtrip: given DH commutativity and non-zero DH
outputs, the initiator and responder derive complementary 32-byte transport keys. -/
public theorem noise_ikpsk2_roundtrip (dhSpec : NoiseDhSpec) (inp : NoiseHandshakeInputs)
    (valid : NoiseHandshakeValid dhSpec inp) :
    ∃ kSend kRecv, NoiseRoundtrip dhSpec inp kSend kRecv := by
  obtain ⟨init, msg1, hinit⟩ := noise_ikpsk2_init_half dhSpec inp valid
  exact noise_ikpsk2_resp_half dhSpec inp valid hinit

end Millipede.Examples.Wg

mp unit
