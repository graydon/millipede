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

/-- Extends the release-copy loop invariant when `i < n` and `out[i] := plain2[i]`. Proved by
`Vector.getElem_set`. -/
private theorem openReleased_step_then {n k : Nat} {out out' plain2 : Vector UInt8 32} (hk : k < 32)
    (hkn : k < n)
    (hinv :
      ∀ (j : Nat) (_ : j < 32),
        (j < k ∧ j < n → out'[j] = plain2[j]) ∧ (¬(j < k ∧ j < n) → out'[j] = out[j])) :
    ∀ (j : Nat) (_ : j < 32),
      (j < k + 1 ∧ j < n → (out'.set k plain2[k])[j] = plain2[j]) ∧
        (¬(j < k + 1 ∧ j < n) → (out'.set k plain2[k])[j] = out[j]) := by
  intro j hj
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [Vector.getElem_set]
    split
    · subst_vars
      rfl
    · exact (hinv j hj).1 ⟨by omega, h.2⟩
  · rw [Vector.getElem_set]
    split
    · exfalso
      omega
    · exact (hinv j hj).2 fun h' => h ⟨by omega, h'.2⟩

/-- Extends the release-copy loop invariant when `¬(i < n)` and `out'` is unchanged. Proved by
splitting `j < k + 1` into `j = k` and `j < k`. -/
private theorem openReleased_step_else {n k : Nat} {out out' plain2 : Vector UInt8 32}
    (hge : ¬(k < n))
    (hinv :
      ∀ (j : Nat) (_ : j < 32),
        (j < k ∧ j < n → out'[j] = plain2[j]) ∧ (¬(j < k ∧ j < n) → out'[j] = out[j])) :
    ∀ (j : Nat) (_ : j < 32),
      (j < k + 1 ∧ j < n → out'[j] = plain2[j]) ∧ (¬(j < k + 1 ∧ j < n) → out'[j] = out[j]) := by
  intro j hj
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => (hinv j hj).2 fun h' => h ⟨by omega, h'.2⟩⟩
  rcases (by omega : j = k ∨ j < k) with rfl | hjlt
  · exfalso
    omega
  · exact (hinv j hj).1 ⟨hjlt, h2⟩

/-- Slice and open-result facts for the success branch of `openReleased`. This is a mix of data
and proofs. -/
private structure OpenReleasedOkCtx where
  /-- AEAD key -/
  k : Vector UInt8 32
  /-- transcript hash AAD -/
  h : Vector UInt8 32
  /-- ciphertext-plus-tag slice -/
  sealed : Slice UInt8
  /-- expected plaintext length -/
  n : Nat
  /-- prior output vector -/
  out : Vector UInt8 32
  /-- released output vector -/
  out' : Vector UInt8 32
  /-- secret buffer written by `openMsg` -/
  plain : Vector UInt8 32
  /-- AAD slice borrowed from `h` -/
  xH : Slice UInt8
  /-- ciphertext slice borrowed from `sealed` -/
  xCt : Slice UInt8
  /-- tag slice borrowed from `sealed` -/
  xTag : Slice UInt8
  /-- output slice borrowed from `plain` -/
  xOut : Slice UInt8
  /-- vector written back into `plain` -/
  bOut : Vector UInt8 xOut.len
  /-- `n` fits in 32 bytes -/
  nLe : n ≤ 32
  /-- `sealed` has length `n + 16` -/
  sealedLen : sealed.toList.length = n + 16
  /-- `xH` equals `h` -/
  hEq : xH.toList = h.toList
  /-- `xCt` slice equality -/
  ctIf :
    if True ∧ n = sealed.toList.length then xCt.toList = sealed.toList
    else xCt.toList = List.take n sealed.toList
  /-- `xTag` slice equality -/
  tagIf :
    if n = 0 ∧ 16 = sealed.toList.length then xTag.toList = sealed.toList
    else xTag.toList = List.take 16 (List.drop n sealed.toList)
  /-- `xOut` slice equality -/
  outIf :
    if True ∧ n = 32 then xOut.toList = (Vector.replicate 32 (0 : UInt8)).toList
    else xOut.toList = List.take n (Vector.replicate 32 (0 : UInt8)).toList
  /-- `plain` write-back equality -/
  writeEq :
    if True ∧ n = 32 then plain.toList = bOut.toList
    else
      plain.toList =
        List.take 0 (Vector.replicate 32 (0 : UInt8)).toList ++ bOut.toList ++
          List.drop n (Vector.replicate 32 (0 : UInt8)).toList
  /-- release copy loop preserved the first `n` bytes of `plain` in `out'` -/
  copyInv :
    ∀ (j : Nat) (_ : j < 32),
      (j < 32 ∧ j < n → out'[j] = plain[j]) ∧ (¬(j < 32 ∧ j < n) → out'[j] = out[j])

/-- Closes the success branch of `openReleased` given a passing `openMsg` postcondition. Proved by
normalizing each borrowed slice and rewriting `openMsg.Post`. -/
private theorem openReleased_ok_post (c : OpenReleasedOkCtx)
    (hopen :
      (Rfc8439.aeadOpen (c.k.toList.map UInt8.toNat) (wgNonceSpec (0 : UInt64).toNat)
              (c.xH.toList.map UInt8.toNat) (c.xCt.toList.map UInt8.toNat)
              (c.xTag.toList.map UInt8.toNat)).isSome =
          true ∧
        ∃ pt,
          Rfc8439.aeadOpen (c.k.toList.map UInt8.toNat) (wgNonceSpec (0 : UInt64).toNat)
                (c.xH.toList.map UInt8.toNat) (c.xCt.toList.map UInt8.toNat)
                (c.xTag.toList.map UInt8.toNat) =
              some pt ∧
            (c.bOut.toList.take c.xCt.toList.length).map UInt8.toNat = pt) :
    openReleased.Post c.k c.h c.sealed c.n c.out true c.out' := by
  have hlen_n := c.nLe
  have h_len_sealed := c.sealedLen
  have ha4 : c.xCt.toList = List.take c.n c.sealed.toList := by
    have hif := c.ctIf
    simp only [true_and, show c.n ≠ c.sealed.toList.length by omega, ite_false] at hif
    exact hif
  have hx1 : c.xTag.toList = List.take 16 (List.drop c.n c.sealed.toList) := by
    have hif := c.tagIf
    by_cases hn0 : c.n = 0
    · simp only [hn0, true_and, show 16 = c.sealed.toList.length by omega, ite_true] at hif
      simpa [hn0, List.drop_zero,
        List.take_of_length_le (by omega : c.sealed.toList.length ≤ 16)] using hif
    · simp only [hn0, false_and, ite_false] at hif
      exact hif
  have hx_len : c.xOut.toList.length = c.n := by
    have hif := c.outIf
    by_cases hn32 : c.n = 32
    · simp only [hn32, and_self, ite_true] at hif
      rw [hif, Vector.length_toList, hn32]
    · simp only [true_and, hn32, ite_false] at hif
      rw [hif, List.length_take, Vector.length_toList, Nat.min_eq_left hlen_n]
  have ha_take : List.take c.n c.plain.toList = c.bOut.toList := by
    have hw := c.writeEq
    by_cases hn32 : c.n = 32
    · simp only [hn32, and_self, ite_true] at hw
      rw [List.take_of_length_le (by simp [Vector.length_toList, hn32]), hw]
    · simp only [true_and, hn32, ite_false, List.take_zero, List.nil_append] at hw
      rw [hw, List.take_left' (by rw [Vector.length_toList, Slice.len, hx_len])]
  have hout_take : List.take c.n c.out'.toList = List.take c.n c.plain.toList :=
    List.ext_getElem (by simp) fun j hj _ => by
      have hj_n : j < c.n := by
        simp only [List.length_take, Vector.length_toList] at hj
        omega
      simpa [List.getElem_take, Vector.getElem_toList] using
        (c.copyInv j (by omega)).1 ⟨by omega, hj_n⟩
  have ha4_len : c.xCt.toList.length = c.n := by
    rw [ha4, List.length_take, h_len_sealed]
    omega
  obtain ⟨h_some, hrest⟩ := hopen
  obtain ⟨pt, hpt_eq, hpt_take⟩ := hrest
  have h_u64 : (0 : UInt64).toNat = 0 := rfl
  refine
    ⟨⟨fun _ => ⟨h_len_sealed, ?_⟩, fun _ => rfl⟩, fun _ => ⟨pt, ?_, ?_⟩, fun h =>
      absurd h (by decide)⟩
  · rw [← c.hEq, ← ha4, ← hx1, ← h_u64]
    exact h_some
  · rw [← c.hEq, ← ha4, ← hx1, ← h_u64]
    exact hpt_eq
  · rw [hout_take, ha_take]
    rw [ha4_len,
      List.take_of_length_le
        (Nat.le_of_eq (by rw [Vector.length_toList, Slice.len, hx_len]))] at hpt_take
    exact hpt_take

/-- Closes the `openMsg`-failure branch of `openReleased`. Proved by contradicting `hiff` after
normalizing the ciphertext and tag slice views. -/
private theorem openReleased_fail_post {k h out : Vector UInt8 32} {sealed xCt xTag : Slice UInt8}
    {n : Nat}
    (hslice :
      xCt.toList = List.take n sealed.toList ∧
        (if n = 0 ∧ 16 = sealed.toList.length then xTag.toList = sealed.toList
        else xTag.toList = List.take 16 (List.drop n sealed.toList)))
    (hiff :
      false = true ↔
        (Rfc8439.aeadOpen (k.toList.map UInt8.toNat) (wgNonceSpec 0) (h.toList.map UInt8.toNat)
              (xCt.toList.map UInt8.toNat) (xTag.toList.map UInt8.toNat)).isSome =
          true) :
    openReleased.Post k h sealed n out false out := by
  refine
    ⟨⟨fun h => absurd h (by decide), fun ⟨h_eq, h2⟩ => ?_⟩, fun h => absurd h (by decide), fun _ =>
      rfl⟩
  exfalso
  simp only [Slice.len] at h_eq
  have hxtag : xTag.toList = List.take 16 (List.drop n sealed.toList) := by
    have ht := hslice.2
    by_cases hn0 : n = 0
    · simp only [hn0, true_and, show 16 = sealed.toList.length by omega, ite_true] at ht
      simpa [hn0, List.drop_zero,
        List.take_of_length_le (by omega : sealed.toList.length ≤ 16)] using ht
    · simp only [hn0, false_and, ite_false] at ht
      exact ht
  rw [hslice.1, hxtag] at hiff
  exact Bool.noConfusion (hiff.mpr h2)

/-- Slice equality preconditions for the `openMsg` call inside `openReleased`. This is proof-only
evidence. -/
private structure OpenReleasedSlices (n : Nat) (sealed xH xCt xTag xOut : Slice UInt8) : Prop where
  /-- AAD slice has 32 bytes -/
  hLen : xH.toList.length = 32
  /-- ciphertext slice matches the first `n` bytes of `sealed` -/
  ctEq : xCt.toList = List.take n sealed.toList
  /-- tag slice matches bytes `[n, n + 16)` of `sealed` -/
  tagIf :
    if n = 0 ∧ 16 = sealed.toList.length then xTag.toList = sealed.toList
    else xTag.toList = List.take 16 (List.drop n sealed.toList)
  /-- output slice matches the first `n` bytes of the zeroed 32-byte buffer -/
  outIf :
    if True ∧ n = 32 then xOut.toList = (Vector.replicate 32 (0 : UInt8)).toList
    else xOut.toList = List.take n (Vector.replicate 32 (0 : UInt8)).toList

/-- Proves `openMsg.Pre` for `openReleased`. Proved by case splitting on `n = 0` and `n = 32`. -/
private theorem openReleased_pre_openMsg {k : Vector UInt8 32} {n : Nat}
    {sealed xH xCt xTag xOut : Slice UInt8} (hb : n ≤ 32 ∧ sealed.toList.length = n + 16)
    (hs : OpenReleasedSlices n sealed xH xCt xTag xOut) : openMsg.Pre k 0 xH xCt xTag xOut := by
  have h1 := hb.1
  have h2 := hb.2
  have hh := hs.hLen
  have hctEq := hs.ctEq
  have ht := hs.tagIf
  have ho := hs.outIf
  have hct : xCt.toList.length = n := by
    rw [hctEq, List.length_take, h2]
    omega
  have htag : xTag.toList.length = 16 := by
    by_cases hn0 : n = 0
    · simp only [hn0, true_and, show 16 = sealed.toList.length by omega, ite_true] at ht
      rw [ht, h2]
      omega
    · simp only [hn0, false_and, ite_false] at ht
      rw [ht, List.length_take, List.length_drop, h2]
      omega
  have hout : xOut.toList.length = n := by
    by_cases hn32 : n = 32
    · simp only [hn32, and_self, ite_true] at ho
      rw [ho, Vector.length_toList, hn32]
    · simp only [true_and, hn32, ite_false] at ho
      rw [ho, List.length_take, Vector.length_toList]
      omega
  simp only [openMsg.Pre, Slice.len]
  exact ⟨by omega, by omega, htag, by omega⟩

/-- Closes the length-rejection branch of `openReleased`. Proved by unfolding `openReleased.Post`. -/
private theorem openReleased_len_fail {k h : Vector UInt8 32} {sealed : Slice UInt8} {n : Nat}
    {out : Vector UInt8 32} (hneq : (sealed.len != n + 16) = true) :
    openReleased.Post k h sealed n out false out := by
  simp only [openReleased.Post, Slice.len] at *
  exact
    ⟨⟨fun h => absurd h (by decide), fun h => by simp [h.1] at hneq⟩, fun h => absurd h (by decide),
      fun _ => trivial⟩

/-- Establishes the slice-length precondition of `openReleased` for the `n`-byte output buffer.
Proved by case split on `n = 32`. -/
private theorem openReleased_out_bound {n : Nat} {x : Slice UInt8} {v : Vector UInt8 32}
    (hx : if True ∧ n = 32 then x.toList = v.toList else x.toList = List.take n v.toList)
    (hn : n ≤ 32) : n ≤ 32 ∧ x.toList.length = n := by
  refine ⟨hn, ?_⟩
  by_cases hn32 : n = 32
  · simp_all
  · simp_all [List.length_take]

mp prove openReleased by
  mp_vcgen
  mp_norm
  mp_case loop_entry.i.else.else => exact ⟨fun h => absurd h (by simp), fun _ => rfl⟩
  mp_case loop_step.i.else.else.then =>
    obtain ⟨rfl, _⟩ := Range.split_usize hsplit
    all_goals
      try
        simp only [List.length_append, List.length_singleton, decide_eq_true_eq, Scalar.toNat_usize,
          Scalar.bound_usize, sizeMax_eq] at *
      try exact openReleased_step_then (by omega) (by omega) hinv
      try omega
  mp_case loop_step.i.else.else.else =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton, decide_eq_true_eq, Bool.not_eq_true',
      Scalar.toNat, id] at *
    exact openReleased_step_else (by omega) hinv
  mp_case loop_exit.i.else.else =>
    simp only [openMsg.Post, Slice.len, Slice.toList_toVector, Slice.toList_ofVector,
      Vector.length_toList, length_range_usize, Nat.zero_add, Nat.sub_zero, Nat.add_sub_cancel_left,
      List.drop_zero, ite_true, and_self] at *
    have h_t := bool_not_bang h_else_2
    rename_i hxH hctIf htagIf houtIf hwrite
    exact openReleased_ok_post
      { k, h, sealed, n, out, out', plain := a, xH := _, xCt := _, xTag := _, xOut := _, bOut := _,
        nLe := by omega, sealedLen := Nat.eq_of_beq_eq_true (bool_not_bang h_else), hEq := hxH,
        ctIf := hctIf, tagIf := htagIf, outIf := houtIf, writeEq := hwrite, copyInv := hinv }
      ⟨h_openMsg.1.mp h_t, h_openMsg.2.1 h_t⟩
  mp_case post.else.then =>
    simp only [openMsg.Post, Slice.len, Slice.toList_toVector, Nat.sub_zero, Nat.zero_add,
      Nat.add_sub_cancel_left, List.drop_zero, ite_true, and_self, Bool.not_eq_true',
      UInt64.toNat_zero] at *
    have h_sl := Nat.eq_of_beq_eq_true (bool_not_bang h_else)
    simp only [show ¬(True ∧ n = sealed.toList.length) by omega, ite_false] at *
    rw [h_then, ‹Slice.toList _ = h.toList›] at h_openMsg
    exact openReleased_fail_post ⟨by assumption, by assumption⟩ h_openMsg.1
  mp_case post.then => exact openReleased_len_fail h_then
  all_goals
    try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try have := sealed.bounded
    try have := bool_not_bang ‹¬(_ != _) = true›
    try
      simp only [openReleased.Pre, Scalar.bound_usize, sizeMax_eq, Scalar.toNat, id, bne_iff_ne,
        ne_eq, Nat.zero_add, Nat.sub_zero, Nat.add_sub_cancel_left, List.drop_zero, Slice.len,
        Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList, and_self, ite_true] at *
    try exact True.intro
    try exact fun _ _ _ => True
    try omega
    try exact absurd (by assumption : ¬True) (by decide)
  all_goals
    try
      have h_sl : sealed.toList.length = n + 16 := by omega
      simp only [show ¬(True ∧ n = sealed.toList.length) by omega, ite_false] at *
      exact openReleased_pre_openMsg ⟨by omega, h_sl⟩ ⟨by simp_all, ‹_›, ‹_›, ‹_›⟩
  all_goals exact openReleased_out_bound (by assumption) (by omega)

-- The start of an initiation `msg` to the responder whose public key is `pub`: the initiator's
-- ephemeral key into `epub`, and the chaining key and hash after it into `ck` and `h`.
set_option mp.autoProve false in
mp def initStart (pub : &Arr UInt8 32) (msg : &[UInt8]) (epub : &mut Arr UInt8 32)
  (ck : &mut Arr UInt8 32) (h : &mut Arr UInt8 32) requires msg.len = initiationLen ensures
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

/-- Loop invariant stating that the first `n` bytes of `epub` match bytes `[8, 8 + n)` of `msg`. -/
private def InitStartCopyInv (msg : Slice UInt8) (epub : Vector UInt8 32) (n : Nat) : Prop :=
  ∀ (j : Nat) (_ : j < 32), j < n → epub[j] = msg.toList[8 + j]!

/-- Proves `k < msg.len` when `msg.len = initiationLen` and `k < initiationLen`. Proved by
rewriting `msg.len`. -/
private theorem init_len_lt {msg : Slice UInt8} {k : Nat} (h : msg.len = initiationLen)
    (hk : k < initiationLen) : k < msg.len := by
  rw [h]
  exact hk

/-- Extends the ephemeral-key copy invariant in `initStart` by one byte. Proved by
`Vector.getElem_set` and `getElem!_pos`. -/
private theorem initStart_loop_step {msg : Slice UInt8} {epub : Vector UInt8 32} {pref : List Nat}
    {i : Nat} (hi : i = pref.length ∧ i < 32 ∧ msg.len = initiationLen)
    (hinv : InitStartCopyInv msg epub pref.length) :
    InitStartCopyInv msg
      (epub.set i
        (msg.toVector[0 + (8 + i)]'(init_len_lt hi.2.2
          (Nat.lt_trans (by omega : 0 + (8 + i) < 40) (by decide))))
        hi.2.1)
      (pref ++ [i]).length := by
  intro j hj hlt
  simp only [List.length_append, List.length_singleton] at hlt
  rw [Vector.getElem_set]
  split
  · subst_vars
    have hlen : msg.toList.length = initiationLen := by simpa [Slice.len] using hi.2.2
    simp only [initiationLen] at hlen
    rw [getElem!_pos msg.toList (8 + j) (by omega)]
    simp only [Nat.zero_add, ← Slice.toList_toVector, Vector.getElem_toList]
  · exact hinv j hj (by omega)

mp prove initStart by
  mp_vcgen
  mp_norm
  mp_case loop_entry =>
    simp only [List.length_nil] at *
    omega
  mp_case loop_step =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    all_goals
      try (
          simp only [initStart.Pre, Slice.len, Scalar.toNat, Scalar.bound, id, sizeMax_eq] at *
          omega)
    all_goals exact initStart_loop_step ⟨rfl, by omega, h_pre⟩ hinv
  mp_case
    loop_exit =>
    all_goals
      try (
          simp only [sizeMax_eq] at *
          omega)
    all_goals
      simp only [initStart.Pre, initStart.Post, Slice.len, chainStart.Post, kdf1.Post, mixHash.Post,
        length_range_usize, Nat.sub_zero, and_self, ite_true] at *
      have h_epub : epub'.toList = (msg.toList.drop 8).take 32 :=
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
            (by assumption)
  all_goals try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try have h_sb : Scalar.bound Nat = 4294967296 := rfl
  all_goals
    try
      simp only [initStart.Pre, Slice.len, chainStart.Pre, kdf1.Pre, mixHash.Pre, sizeMax_eq,
        Scalar.toNat, id, h_sb, Nat.sub_zero, and_self, ite_true] at *
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    have hx : x.toList = epub'.toList := by assumption
    rw [hx, Vector.length_toList]
    decide

/-- Inputs and step-1 evidence for `openPartSpec`. This is data. -/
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
  (stamp : &mut Arr UInt8 32) requires msg.len = initiationLen ensures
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

/-- Hypotheses for one `openPartSpec` derivation step inside `initOpen`. This is proof-only
evidence. -/
private structure InitOpenPartCtx (priv epub ck h ck' k' : Vector UInt8 32) (msg : List UInt8)
    (x : Slice UInt8) (off m : Nat) (pt : List Nat) : Prop where
  /-- AEAD opening of slice `x` recovers `pt` -/
  openEq :
    Rfc8439.aeadOpen (k'.toList.map UInt8.toNat) (wgNonceSpec 0) (h.toList.map UInt8.toNat)
        ((x.toList.take m).map UInt8.toNat) (((x.toList.drop m).take 16).map UInt8.toNat) =
      some pt
  /-- KDF2 produced `(ck', k')` from `(ck, dh)` -/
  kdfEq :
    [ck'.toList.map UInt8.toNat, k'.toList.map UInt8.toNat] =
      Rfc7693.kdf (ck.toList.map UInt8.toNat)
        (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (epub.toList.map UInt8.toNat)) 2
  /-- DH shared secret is non-zero -/
  dhNz :
    isZeroBytes (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (epub.toList.map UInt8.toNat)) = false
  /-- slice window lies inside `msg` -/
  bounds : off + (m + 16) ≤ msg.length
  /-- slice `x` matches `(msg.drop off).take (m + 16)` -/
  sliceEq : x.toList = (msg.drop off).take (m + 16)

/-- Rewrites one `openPartSpec` call in `initOpen` to `some (pt, ck', mixHash h slice)`. Proved by
`aeadOpenSlice_val` and `openPartSpec_eq_some`. -/
private theorem initOpen_part_spec {priv epub ck h ck' k' : Vector UInt8 32} {msg : List UInt8}
    {x : Slice UInt8} {off m : Nat} {pt : List Nat}
    (hstep : InitOpenPartCtx priv epub ck h ck' k' msg x off m pt) :
    openPartSpec Rfc7748.x25519 (priv.toList.map UInt8.toNat) (epub.toList.map UInt8.toNat)
        (((msg.drop off).take (m + 16)).map UInt8.toNat) (ck.toList.map UInt8.toNat)
        (h.toList.map UInt8.toNat) m =
      some
        (pt, ck'.toList.map UInt8.toNat,
          mixHashSpec (h.toList.map UInt8.toNat)
            (((msg.drop off).take (m + 16)).map UInt8.toNat)) := by
  have ⟨hck, hk⟩ := pair_eq_get01 hstep.kdfEq
  have hpt :=
    (aeadOpenSlice_val (msg := msg) (off := off) (m := m) hstep.bounds hstep.sliceEq).symm.trans
      hstep.openEq
  rw [hk] at hpt
  have hop :=
    openPartSpec_eq_some (s :=
      ⟨priv.toList.map UInt8.toNat, epub.toList.map UInt8.toNat,
        ((msg.drop off).take (m + 16)).map UInt8.toNat, ck.toList.map UInt8.toNat,
        h.toList.map UInt8.toNat, m, pt⟩)
      (by
        have := hstep.bounds
        simp only [List.length_map, List.length_take, List.length_drop]
        omega)
      hstep.dhNz hpt
  simpa only [← hck] using hop

/-- Closes the first-`openReleased`-failure branch of `initOpen`. Proved by contradicting
`openReleased.Post` against the `some` branch of `openPartSpec`. -/
private theorem initOpen_fail_open1 {priv epub ck h ck' k' peer stamp : Vector UInt8 32}
    {msg x : Slice UInt8} {ok : Bool}
    (hlen : msg.toList.length = initiationLen ∧ x.toList = List.take 48 (List.drop 40 msg.toList))
    (hstep :
      isZeroBytes (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (epub.toList.map UInt8.toNat)) =
          false ∧
        [ck'.toList.map UInt8.toNat, k'.toList.map UInt8.toNat] =
          Rfc7693.kdf (ck.toList.map UInt8.toNat)
            (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (epub.toList.map UInt8.toNat)) 2)
    (hopen :
      (ok = true ↔
          x.toList.length = 48 ∧
            (Rfc8439.aeadOpen (k'.toList.map UInt8.toNat) (wgNonceSpec 0) (h.toList.map UInt8.toNat)
                  ((x.toList.take 32).map UInt8.toNat)
                  (((x.toList.drop 32).take 16).map UInt8.toNat)).isSome =
              true) ∧
        (!ok) = true) :
    initOpen.Post priv msg epub ck h peer stamp false ck' h peer stamp := by
  simp only [initOpen.Post, openPartSpec]
  refine ⟨⟨fun h => by simp at h, fun hex => ?_⟩, fun h => by simp at h⟩
  obtain ⟨_, _, hrest⟩ := hex
  obtain ⟨_, h1, _⟩ := hrest
  have hlen48 : (((msg.toList.drop 40).take 48).map UInt8.toNat).length = 48 := by
    simp [hlen.1, initiationLen]
  simp only [hlen48, ne_eq, not_true_eq_false, ite_false, hstep.1, Bool.false_eq_true] at h1
  have hk_eq := (pair_eq_get01 hstep.2).2
  split at h1
  · simp at h1
  · next pt
      hdec =>
      have hlen148 : msg.toList.length = 148 := hlen.1
      have hok : ok = true :=
        hopen.1.mpr
          ⟨by simp [hlen.2, hlen148], by
            rw [aeadOpenSlice_val (msg := msg.toList) (off := 40) (m := 32) (by omega) hlen.2,
              hk_eq, hdec]
            rfl⟩
      have hnot := hopen.2
      simp [hok] at hnot

/-- Closes the second-DH-failure branch of `initOpen`. Proved by rewriting the first
`openPartSpec` and observing the second DH shared secret is zero. -/
private theorem initOpen_fail_dh2 {priv epub ck h ck1 ckOut h1 peer0 peer stamp : Vector UInt8 32}
    {msg : Slice UInt8} {b2 : Bool}
    (hop1 :
      openPartSpec Rfc7748.x25519 (priv.toList.map UInt8.toNat) (epub.toList.map UInt8.toNat)
          (((msg.toList.drop 40).take 48).map UInt8.toNat) (ck.toList.map UInt8.toNat)
          (h.toList.map UInt8.toNat) 32 =
        some
          (peer.toList.map UInt8.toNat, ck1.toList.map UInt8.toNat,
            mixHashSpec (h.toList.map UInt8.toNat)
              (((msg.toList.drop 40).take 48).map UInt8.toNat)))
    (hdh2 :
      (b2 = true ↔
          isZeroBytes (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (peer.toList.map UInt8.toNat)) =
            false) ∧
        (!b2) = true) :
    initOpen.Post priv msg epub ck h peer0 stamp false ckOut h1 peer stamp := by
  simp only [initOpen.Post]
  refine ⟨⟨fun h => by simp at h, fun hex => ?_⟩, fun h => by simp at h⟩
  obtain ⟨_, _, hrest⟩ := hex
  obtain ⟨_, h1s, h2s⟩ := hrest
  with_reducible rw [hop1] at h1s
  cases h1s
  simp only [openPartSpec, isZeroBytes_of_false hdh2.1 hdh2.2, ite_true, ite_self,
    Option.isSome_none, Bool.false_eq_true] at h2s

/-- Closes the second-`openReleased`-failure branch of `initOpen`. Proved by rewriting the first
`openPartSpec` and contradicting the second `openReleased.Post`. -/
private theorem initOpen_fail_open2
    {priv epub ck h ck1 ck2 k2 peer0 h1 peer stamp stamp' : Vector UInt8 32} {msg x : Slice UInt8}
    {ok : Bool}
    (hpre1 :
      msg.toList.length = initiationLen ∧
        x.toList = List.take 28 (List.drop 88 msg.toList) ∧
        openPartSpec Rfc7748.x25519 (priv.toList.map UInt8.toNat) (epub.toList.map UInt8.toNat)
            (((msg.toList.drop 40).take 48).map UInt8.toNat) (ck.toList.map UInt8.toNat)
            (h.toList.map UInt8.toNat) 32 =
          some
            (peer.toList.map UInt8.toNat, ck1.toList.map UInt8.toNat,
              mixHashSpec (h.toList.map UInt8.toNat)
                (((msg.toList.drop 40).take 48).map UInt8.toNat)))
    (hstep2 :
      isZeroBytes (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (peer.toList.map UInt8.toNat)) =
          false ∧
        [ck2.toList.map UInt8.toNat, k2.toList.map UInt8.toNat] =
          Rfc7693.kdf (ck1.toList.map UInt8.toNat)
            (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (peer.toList.map UInt8.toNat)) 2)
    (hopen2 :
      (ok = true ↔
          x.toList.length = 28 ∧
            (Rfc8439.aeadOpen (k2.toList.map UInt8.toNat) (wgNonceSpec 0)
                  (mixHashSpec (h.toList.map UInt8.toNat)
                    (((msg.toList.drop 40).take 48).map UInt8.toNat))
                  ((x.toList.take 12).map UInt8.toNat)
                  (((x.toList.drop 12).take 16).map UInt8.toNat)).isSome =
              true) ∧
        (!ok) = true) :
    initOpen.Post priv msg epub ck h peer0 stamp false ck2 h1 peer stamp' := by
  simp only [initOpen.Post]
  refine ⟨⟨fun h => by simp at h, fun hex => ?_⟩, fun h => by simp at h⟩
  obtain ⟨_, _, hrest⟩ := hex
  obtain ⟨_, h1, h2s⟩ := hrest
  with_reducible rw [hpre1.2.2] at h1
  cases h1
  have hlen28 : (((msg.toList.drop 88).take 28).map UInt8.toNat).length = 28 := by
    simp [hpre1.1, initiationLen]
  simp only [openPartSpec, hlen28, ne_eq, not_true_eq_false, ite_false, hstep2.1,
    Bool.false_eq_true] at h2s
  have hk2_eq := (pair_eq_get01 hstep2.2).2
  split at h2s
  · simp at h2s
  · next pt2
      hdec2 =>
      have hlen148 := hpre1.1
      simp only [initiationLen] at hlen148
      have hok : ok = true :=
        hopen2.1.mpr
          ⟨by simp [hpre1.2.1, hlen148], by
            rw [aeadOpenSlice_val (msg := msg.toList) (off := 88) (m := 12) (by omega) hpre1.2.1,
              hk2_eq, hdec2]
            rfl⟩
      have hnot := hopen2.2
      simp [hok] at hnot

/-- Rewrites a `mixHash.Post` equality along a slice-view equality `s.toList = (msg.drop off).take len`.
Proved by rewriting `hs` and `List.map_append`. -/
private theorem initOpen_mix_apply {msg : List UInt8} {s : Slice UInt8} {h0 h1 : Vector UInt8 32}
    {off len : Nat}
    (hmix : h1.toList.map UInt8.toNat = Rfc7693.hash ((h0.toList ++ s.toList).map UInt8.toNat))
    (hs : s.toList = List.take len (List.drop off msg)) :
    h1.toList.map UInt8.toNat =
      mixHashSpec (h0.toList.map UInt8.toNat) (((msg.drop off).take len).map UInt8.toNat) := by
  rw [hmix, hs, List.map_append]
  rfl

/-- Closes the success branch of `initOpen` from the two `openPartSpec` equalities and final hash
equality. Proved directly by instantiating the existential witnesses. -/
private theorem initOpen_ok_post
    {priv epub ck h ck1 ck2 h2 peer0 peer stamp0 stamp : Vector UInt8 32} {msg : Slice UInt8}
    {pt1 pt2 : List Nat}
    (hop1 :
      openPartSpec Rfc7748.x25519 (priv.toList.map UInt8.toNat) (epub.toList.map UInt8.toNat)
          (((msg.toList.drop 40).take 48).map UInt8.toNat) (ck.toList.map UInt8.toNat)
          (h.toList.map UInt8.toNat) 32 =
        some
          (pt1, ck1.toList.map UInt8.toNat,
            mixHashSpec (h.toList.map UInt8.toNat)
              (((msg.toList.drop 40).take 48).map UInt8.toNat)))
    (hop2 :
      openPartSpec Rfc7748.x25519 (priv.toList.map UInt8.toNat) pt1
          (((msg.toList.drop 88).take 28).map UInt8.toNat) (ck1.toList.map UInt8.toNat)
          (mixHashSpec (h.toList.map UInt8.toNat) (((msg.toList.drop 40).take 48).map UInt8.toNat))
          12 =
        some
          (pt2, ck2.toList.map UInt8.toNat,
            mixHashSpec
              (mixHashSpec (h.toList.map UInt8.toNat)
                (((msg.toList.drop 40).take 48).map UInt8.toNat))
              (((msg.toList.drop 88).take 28).map UInt8.toNat)))
    (hout :
      peer.toList.map UInt8.toNat = pt1 ∧
        (stamp.toList.take 12).map UInt8.toNat = pt2 ∧
        h2.toList.map UInt8.toNat =
          mixHashSpec
            (mixHashSpec (h.toList.map UInt8.toNat)
              (((msg.toList.drop 40).take 48).map UInt8.toNat))
            (((msg.toList.drop 88).take 28).map UInt8.toNat)) :
    initOpen.Post priv msg epub ck h peer0 stamp0 true ck2 h2 peer stamp := by
  simp only [initOpen.Post]
  refine
    ⟨⟨fun _ =>
        ⟨pt1, _, _, hop1, by
          rw [hop2]
          exact Option.isSome_some⟩,
        fun _ => trivial⟩,
      fun _ => ⟨pt1, _, _, pt2, _, _, hop1, hop2, hout.1, hout.2.1, rfl, hout.2.2⟩⟩

/-- Slice length bound for `initOpen` sub-slices passed to `mixHash`. Proved by
`List.length_take_le`. -/
private theorem initOpen_slice_le {msg : List UInt8} {s : Slice UInt8} {n m : Nat}
    (hs : s.toList = List.take n (List.drop m msg)) (hn : n ≤ 65536) : s.toList.length ≤ 65536 := by
  rw [hs]
  exact Nat.le_trans (List.length_take_le n _) hn

/-- Non-zero slice offsets never equal the full-buffer identity guard. Proved by `Nat.ne_of_gt`. -/
private theorem initOpen_slice_ne {off len tot : Nat} (h : 0 < off) : ¬(off = 0 ∧ len = tot) :=
  fun hc => absurd hc.1 (Nat.ne_of_gt h)

/-- Closes the first DH-failure branch of `initOpen`. Proved by `isZeroBytes_of_false`. -/
private theorem initOpen_dh1_fail
    {priv epub ck h peer0 stamp0 peer' ckOut hOut stamp' : Vector UInt8 32} {msg : Slice UInt8}
    {g : Bool}
    (hdh :
      g = true ↔
        isZeroBytes (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (epub.toList.map UInt8.toNat)) =
          false)
    (hfalse : (!g) = true) :
    initOpen.Post priv msg epub ck h peer0 stamp0 false ckOut hOut peer' stamp' := by
  simp only [initOpen.Post, openPartSpec]
  refine ⟨⟨fun hb => by simp at hb, fun hex => ?_⟩, fun hb => by simp at hb⟩
  obtain ⟨_, _, hrest⟩ := hex
  obtain ⟨_, h1, _⟩ := hrest
  simp [isZeroBytes_of_false hdh hfalse] at h1

/-- Bundled static inputs for closing the final success branch of `initOpen`. This is data. -/
private structure InitOpenStep2Ctx where
  /-- responder static private key -/
  priv : Vector UInt8 32
  /-- initiator ephemeral public key -/
  epub : Vector UInt8 32
  /-- initiation message slice -/
  msg : Slice UInt8
  /-- initial chaining key -/
  ck : Vector UInt8 32
  /-- initial transcript hash -/
  h : Vector UInt8 32
  /-- initial peer static key buffer -/
  peer0 : Vector UInt8 32
  /-- initial timestamp buffer -/
  stamp0 : Vector UInt8 32

/-- Bundled second-stage DH, AEAD open, and `mixHash` evidence for `initOpen`. This is proof-only
evidence. -/
private structure InitOpenStep2Ev (c : InitOpenStep2Ctx)
    (ck1 h1 peer' ck2 k2 h2 stamp' : Vector UInt8 32) (x2 xh2 : Slice UInt8) (g3 g4 : Bool) :
    Prop where
  /-- initiation message length equals `initiationLen` -/
  lenOk : c.msg.toList.length = initiationLen
  /-- first-stage transcript hash after mixing encrypted static key -/
  h1Eq :
    h1.toList.map UInt8.toNat =
      mixHashSpec (c.h.toList.map UInt8.toNat) (((c.msg.toList.drop 40).take 48).map UInt8.toNat)
  /-- second `mixDh` non-zero check equivalence -/
  dhIff :
    g3 = true ↔
      isZeroBytes (Rfc7748.x25519 (c.priv.toList.map UInt8.toNat) (peer'.toList.map UInt8.toNat)) =
        false
  /-- second `mixDh` KDF2 output equation -/
  dhKdf :
    g3 = true →
      [ck2.toList.map UInt8.toNat, k2.toList.map UInt8.toNat] =
        Rfc7693.kdf (ck1.toList.map UInt8.toNat)
          (Rfc7748.x25519 (c.priv.toList.map UInt8.toNat) (peer'.toList.map UInt8.toNat)) 2
  /-- second `mixDh` succeeded -/
  dhGuard : (!g3) ≠ true
  /-- second `openReleased` plaintext output -/
  open2Ok :
    g4 = true →
      ∃ pt,
        Rfc8439.aeadOpen (k2.toList.map UInt8.toNat) (wgNonceSpec 0) (h1.toList.map UInt8.toNat)
              ((x2.toList.take 12).map UInt8.toNat)
              (((x2.toList.drop 12).take 16).map UInt8.toNat) =
            some pt ∧
          (stamp'.toList.take 12).map UInt8.toNat = pt
  /-- second `openReleased` succeeded -/
  open2Guard : (!g4) ≠ true
  /-- ciphertext slice matches bytes `[88, 116)` of `msg` -/
  x2Eq : x2.toList = (c.msg.toList.drop 88).take 28
  /-- second `mixHash` output equation -/
  mix2Eq : h2.toList.map UInt8.toNat = Rfc7693.hash ((h1.toList ++ xh2.toList).map UInt8.toNat)
  /-- second `mixHash` slice matches bytes `[88, 116)` of `msg` -/
  xh2Eq : xh2.toList = (c.msg.toList.drop 88).take 28

/-- Closes the final success branch of `initOpen` from the first-stage proof and the second DH,
AEAD open, and `mixHash` postconditions. Proved by `initOpen_part_spec` and `initOpen_ok_post`. -/
private theorem initOpen_step2_ok {c : InitOpenStep2Ctx}
    {ck1 h1 peer' ck2 k2 h2 stamp' : Vector UInt8 32} {x2 xh2 : Slice UInt8} {g3 g4 : Bool}
    (hop1 :
      openPartSpec Rfc7748.x25519 (c.priv.toList.map UInt8.toNat) (c.epub.toList.map UInt8.toNat)
          ((c.msg.toList.drop 40).take 48 |>.map UInt8.toNat) (c.ck.toList.map UInt8.toNat)
          (c.h.toList.map UInt8.toNat) 32 =
        some
          (peer'.toList.map UInt8.toNat, ck1.toList.map UInt8.toNat,
            mixHashSpec (c.h.toList.map UInt8.toNat)
              (((c.msg.toList.drop 40).take 48).map UInt8.toNat)))
    (hmid : InitOpenStep2Ev c ck1 h1 peer' ck2 k2 h2 stamp' x2 xh2 g3 g4) :
    initOpen.Post c.priv c.msg c.epub c.ck c.h c.peer0 c.stamp0 true ck2 h2 peer' stamp' := by
  have hlen : c.msg.toList.length = 148 := hmid.lenOk
  have ⟨pt2, hpt2_eq, hpt2_take⟩ := hmid.open2Ok (bool_not_bang hmid.open2Guard)
  have hop2 :=
    initOpen_part_spec (msg := c.msg.toList) (off := 88) (m := 12)
      ⟨hpt2_eq, hmid.dhKdf (bool_not_bang hmid.dhGuard),
        hmid.dhIff.mp (bool_not_bang hmid.dhGuard), by omega, hmid.x2Eq⟩
  have hmix2 := initOpen_mix_apply (off := 88) (len := 28) hmid.mix2Eq hmid.xh2Eq
  rw [hmid.h1Eq] at hop2 hmix2
  exact initOpen_ok_post hop1 hop2 ⟨rfl, hpt2_take, hmix2⟩

set_option mp.proofHeartbeats 800000 in
set_option maxRecDepth 2048 in
mp prove initOpen by
  mp_vcgen
  mp_norm
  mp_case post.then => exact initOpen_dh1_fail h_mixDh.1 h_then
  mp_case
    post.else.then =>
    simp only [initOpen.Pre, mixDh.Post, openReleased.Post, Slice.len, Slice.toList_toVector,
      Nat.zero_add, show 88 - 40 = 48 from rfl, initOpen_slice_ne (by decide : 0 < 40),
      ite_false] at *
    exact
      initOpen_fail_open1 ⟨h_pre, by with_reducible assumption⟩
        ⟨h_mixDh.1.mp (bool_not_bang h_else), h_mixDh.2.1 (bool_not_bang h_else)⟩
        ⟨h_openReleased.1, h_then⟩
  mp_case
    post.else.else =>
    all_goals
      try (
          simp only [sizeMax_eq] at *
          omega)
    all_goals
      try
        simp only [initOpen.Pre, mixDh.Post, openReleased.Post, mixHash.Post, Slice.len,
          Slice.toList_toVector, Nat.zero_add, show 88 - 40 = 48 from rfl,
          show 116 - 88 = 28 from rfl, initOpen_slice_ne (by decide : 0 < 40),
          initOpen_slice_ne (by decide : 0 < 88), ite_false] at *
        have ⟨pt1, hpt1_eq, hpt1_take⟩ := h_openReleased.2.1 (bool_not_bang h_else_2)
        rw [List.take_of_length_le (by simp)] at hpt1_take
        have hop1 :=
          initOpen_part_spec (msg := msg.toList) (off := 40) (m := 32)
            ⟨hpt1_eq, h_mixDh.2.1 (bool_not_bang h_else), h_mixDh.1.mp (bool_not_bang h_else), by
              omega, by with_reducible assumption⟩
        have hmix1 :=
          initOpen_mix_apply (off := 40) (len := 48) h_mixHash (by with_reducible assumption)
        rw [← hpt1_take] at hop1
    all_goals try exact initOpen_fail_dh2 hop1 ⟨h_mixDh_2.1, h_then⟩
    all_goals
      try
        rw [hmix1] at h_openReleased_2
        exact
          initOpen_fail_open2 ⟨h_pre, by assumption, hop1⟩
            ⟨h_mixDh_2.1.mp (bool_not_bang h_else_3), h_mixDh_2.2.1 (bool_not_bang h_else_3)⟩
            ⟨h_openReleased_2.1, h_then⟩
    all_goals
      try
        exact
          initOpen_step2_ok (c := ⟨priv, epub, msg, ck, h, peer, stamp⟩) hop1
            ⟨h_pre, hmix1, h_mixDh_2.1, h_mixDh_2.2.1, h_else_3, h_openReleased_2.2.1, h_else_4, by
              with_reducible assumption, h_mixHash_2, by with_reducible assumption⟩
  all_goals
    try clear h_mixDh h_openReleased h_mixHash h_mixDh_2 h_openReleased_2 h_mixHash_2
    try
      simp only [initOpen.Pre, mixDh.Pre, openReleased.Pre, mixHash.Pre, Slice.len,
        Slice.toList_toVector, Nat.zero_add, sizeMax_eq, show 88 - 40 = 48 from rfl,
        show 116 - 88 = 28 from rfl, initOpen_slice_ne (by decide : 0 < 40),
        initOpen_slice_ne (by decide : 0 < 88), ite_false, List.length_take] at *
    try exact True.intro
    try omega
  all_goals try exact initOpen_slice_le (n := 48) (m := 40) (by assumption) (by omega)
  all_goals exact initOpen_slice_le (n := 28) (m := 88) (by assumption) (by omega)

/-- Loop invariant for copying the 12-byte TAI64N timestamp in `consumeInit`. This is proof-only
evidence. -/
private structure ConsumeInitInv (init init' : Init) (stamp : Vector UInt8 32) (n : Nat) :
    Prop where
  /-- peer static public key is unchanged -/
  peerEq : init'.peer = init.peer
  /-- transcript hash is unchanged -/
  hEq : init'.h = init.h
  /-- initiator ephemeral public key is unchanged -/
  epubEq : init'.epub = init.epub
  /-- first `n` timestamp bytes match `stamp` -/
  stampEq : ∀ (j : Nat) (_ : j < 12), j < n → init'.stamp[j] = stamp[j]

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
      invariant pref _ => ConsumeInitInv init init' stamp pref.length do
    init.stamp[i] := stamp[i]
  init.ck := ck
  init.sender :=
    msg[4].toUInt64 ||| (msg[5].toUInt64 <<< 8) ||| (msg[6].toUInt64 <<< 16) |||
      (msg[7].toUInt64 <<< 24)
  return true

private theorem decodeLE4_at4 {msg : Slice UInt8} (hlen : msg.len = initiationLen) :
    ((msg.toVector[4]'(init_len_lt hlen (by decide))).toUInt64 |||
          ((msg.toVector[5]'(init_len_lt hlen (by decide))).toUInt64 <<< 8) |||
          ((msg.toVector[6]'(init_len_lt hlen (by decide))).toUInt64 <<< 16) |||
          ((msg.toVector[7]'(init_len_lt hlen (by decide))).toUInt64 <<< 24)).toNat =
      decodeLE4Spec ((msg.toList.map UInt8.toNat).drop 4 |>.take 4) := by
  have hlen' : msg.toList.length = initiationLen := by simpa [Slice.len] using hlen
  simp only [initiationLen] at hlen'
  have hg :
    ∀ k (hk : k < 4),
      (List.map UInt8.toNat (List.take 4 (List.drop 4 msg.toList)))[k]! =
        (msg.toVector[4 + k]'(init_len_lt hlen
          (Nat.lt_trans (by omega : 4 + k < 8) (by decide)))).toNat := by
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

/-- Verified length and `initStart` outputs for `consumeInit`. This is proof-only evidence. -/
private structure ConsumeInitStart (pub epub ck0 h1 : Vector UInt8 32) (msg : Slice UInt8) :
    Prop where
  /-- initiation message has length `initiationLen` -/
  lenOk : msg.toList.length = initiationLen
  /-- `epub` matches bytes `[8, 40)` of `msg` -/
  epubEq : epub.toList = (msg.toList.drop 8).take 32
  /-- `ck0` matches the KDF1 output after mixing `epub` -/
  ck0Eq :
    ck0.toList.map UInt8.toNat = (Rfc7693.kdf chainStartCkSpec (epub.toList.map UInt8.toNat) 1)[0]!
  /-- `h1` matches the transcript hash after mixing `epub` -/
  h1Eq :
    h1.toList.map UInt8.toNat =
      mixHashSpec (chainStartHSpec (pub.toList.map UInt8.toNat)) (epub.toList.map UInt8.toNat)

/-- Closes the `initOpen`-failure branch of `consumeInit`. Proved by unfolding `consumeInitSpec`
and contradicting `hopen` when both `openPartSpec` steps succeed. -/
private theorem consumeInit_fail_post {priv pub epub ck0 h1 : Vector UInt8 32} {msg : Slice UInt8}
    {init init' : Init} {ok : Bool} (hstart : ConsumeInitStart pub epub ck0 h1 msg)
    (hopen :
      (ok = true ↔
          ∃ peer1 ck2 h2,
            openPartSpec Rfc7748.x25519 (priv.toList.map UInt8.toNat) (epub.toList.map UInt8.toNat)
                  (((msg.toList.drop 40).take 48).map UInt8.toNat) (ck0.toList.map UInt8.toNat)
                  (h1.toList.map UInt8.toNat) 32 =
                some (peer1, ck2, h2) ∧
              (openPartSpec Rfc7748.x25519 (priv.toList.map UInt8.toNat) peer1
                    (((msg.toList.drop 88).take 28).map UInt8.toNat) ck2 h2 12).isSome =
                true) ∧
        (!ok) = true) :
    consumeInit.Post priv pub msg init false init' := by
  have hlen_nat : (msg.toList.map UInt8.toNat).length = initiationLen := by
    simp only [List.length_map, hstart.lenOk]
  refine ⟨⟨fun h => by simp at h, fun h => ?_⟩, fun h => by simp at h⟩
  simp only [consumeInitSpec, hlen_nat, ne_eq, not_true_eq_false, ite_false] at h
  rw [← List.map_drop, ← List.map_take, ← hstart.epubEq, ← hstart.ck0Eq, ← hstart.h1Eq] at h
  split at h
  · simp at h
  · next peer1 ck2 h2 heq1 =>
      split at h
      · simp at h
      · next stamp1 ck3 h3
          heq2 =>
          have h_op : ok = true :=
            hopen.1.mpr
              ⟨peer1, ck2, h2, by simpa [← List.map_drop, ← List.map_take] using heq1,
                Option.isSome_iff_exists.mpr
                  ⟨(stamp1, ck3, h3), by simpa [← List.map_drop, ← List.map_take] using heq2⟩⟩
          have hnot := hopen.2
          simp [h_op] at hnot

/-- Proves `k < msg.len` for any byte offset `k < initiationLen` in an initiation slice. Proved by
rewriting `Slice.len`. -/
private theorem init_idx_lt {msg : Slice UInt8} {k : Nat} (h : msg.toList.length = initiationLen)
    (hk : k < initiationLen) : k < msg.len := by simpa [Slice.len, h] using hk

/-- Mid-state invariant linking the timestamp copy loop to the decoded fields of `initMid` in
`consumeInit`. This is proof-only evidence. -/
private structure ConsumeInitMid (initMid init' : Init) (peer h' epub stamp : Vector UInt8 32) :
    Prop where
  /-- timestamp copy loop invariant at loop exit -/
  inv : ConsumeInitInv initMid init' stamp 12
  /-- intermediate peer key matches `peer` -/
  peerEq : initMid.peer = peer
  /-- intermediate transcript hash matches `h'` -/
  hEq : initMid.h = h'
  /-- intermediate ephemeral key matches `epub` -/
  epubEq : initMid.epub = epub

/-- Closes the success branch of `consumeInit`. Proved by unfolding `consumeInitSpec`, matching
the two `openPartSpec` calls, and decoding the 4-byte sender index via `decodeLE4_at4`. -/
private theorem consumeInit_ok_post {priv pub epub ck0 h1 ck' h' peer stamp : Vector UInt8 32}
    {msg : Slice UInt8} {init0 initMid init' : Init} (hstart : ConsumeInitStart pub epub ck0 h1 msg)
    (hinv : ConsumeInitMid initMid init' peer h' epub stamp)
    (hopen :
      ∃ peer1 ck2 h2 stamp1 ck3 h3,
        openPartSpec Rfc7748.x25519 (priv.toList.map UInt8.toNat) (epub.toList.map UInt8.toNat)
              (((msg.toList.drop 40).take 48).map UInt8.toNat) (ck0.toList.map UInt8.toNat)
              (h1.toList.map UInt8.toNat) 32 =
            some (peer1, ck2, h2) ∧
          openPartSpec Rfc7748.x25519 (priv.toList.map UInt8.toNat) peer1
              (((msg.toList.drop 88).take 28).map UInt8.toNat) ck2 h2 12 =
            some (stamp1, ck3, h3) ∧
          peer.toList.map UInt8.toNat = peer1 ∧
          (stamp.toList.take 12).map UInt8.toNat = stamp1 ∧
          ck'.toList.map UInt8.toNat = ck3 ∧ h'.toList.map UInt8.toNat = h3) :
    consumeInit.Post priv pub msg init0 true
      { init' with
        ck := ck',
        sender :=
          (msg.toVector[4]'(init_idx_lt hstart.lenOk (by decide))).toUInt64 |||
            ((msg.toVector[5]'(init_idx_lt hstart.lenOk (by decide))).toUInt64 <<< 8) |||
            ((msg.toVector[6]'(init_idx_lt hstart.lenOk (by decide))).toUInt64 <<< 16) |||
            ((msg.toVector[7]'(init_idx_lt hstart.lenOk (by decide))).toUInt64 <<< 24) } := by
  have hlen := hstart.lenOk
  have hlen_nat : (msg.toList.map UInt8.toNat).length = initiationLen := by
    simp only [List.length_map, hlen]
  obtain ⟨peer1, ck2, hrest0⟩ := hopen
  obtain ⟨h2, stamp1, hrest1⟩ := hrest0
  obtain ⟨ck3, h3, hrest2⟩ := hrest1
  obtain ⟨hop1, hop2, hrest3⟩ := hrest2
  obtain ⟨hpeer, hstamp, hrest4⟩ := hrest3
  obtain ⟨hck, hh⟩ := hrest4
  have hstamp_eq : List.map UInt8.toNat init'.stamp.toList = stamp1 := by
    rw [← hstamp]
    congr 1
    apply List.ext_getElem (by simp)
    intro j hj1 _
    have hj12 : j < 12 := by
      simp only [Vector.length_toList] at hj1
      omega
    simpa [Vector.getElem_toList] using hinv.inv.stampEq j hj12 hj12
  have hsender := decodeLE4_at4 (by simpa [Slice.len] using hlen)
  have hspec :
    consumeInitSpec Rfc7748.x25519 (List.map UInt8.toNat priv.toList)
        (List.map UInt8.toNat pub.toList) (List.map UInt8.toNat msg.toList) =
      some
        (InitSpec.mk peer1 stamp1 ck3 h3 (List.map UInt8.toNat ((msg.toList.drop 8).take 32))
          (decodeLE4Spec (List.take 4 (List.drop 4 (List.map UInt8.toNat msg.toList))))) := by
    simp only [consumeInitSpec, hlen_nat, ne_eq, not_true_eq_false, ite_false]
    rw [← List.map_drop, ← List.map_take, ← hstart.epubEq, ← hstart.ck0Eq, ← hstart.h1Eq]
    simp_all [← List.map_drop, ← List.map_take]
  refine ⟨⟨fun _ => by simp only [hspec, Option.isSome_some], fun _ => rfl⟩, fun _ => ?_⟩
  rw [hspec]
  congr 1
  simp_all [Init.toSpec, hinv.inv.peerEq, hinv.inv.hEq, hinv.inv.epubEq, hinv.peerEq, hinv.hEq,
    hinv.epubEq, hstart.epubEq, List.map_drop, List.map_take]

mp prove consumeInit by
  mp_vcgen
  mp_case post.then =>
    simp only [consumeInit.Post, consumeInitSpec, bne_iff_ne, ne_eq] at *
    have hne : (msg.toList.map UInt8.toNat).length ≠ initiationLen := by
      simpa [initiationLen] using h_then
    simp only [hne, Bool.false_eq_true, false_implies]
  mp_case
    post.else.then =>
    simp only [initStart.Post, initOpen.Post, bne_iff_ne, ne_eq, Slice.toList_toVector, true_and,
      ite_true] at *
    rename_i hx1 hx2
    rw [hx1] at h_initStart
    rw [hx2] at h_initOpen
    exact
      consumeInit_fail_post
        ⟨by simpa [initiationLen] using Decidable.not_not.mp h_else, h_initStart.1, h_initStart.2.1,
          h_initStart.2.2⟩
        ⟨h_initOpen.1, h_then⟩
  mp_case
    loop_entry =>
    all_goals try exact ⟨rfl, rfl, rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    all_goals try simp at *
    all_goals omega
  mp_case
    loop_step =>
    all_goals
      try (
          simp only [sizeMax] at *
          omega)
    all_goals
      obtain ⟨rfl, -⟩ := Range.split_usize hsplit
      simp only [List.length_append, List.length_singleton] at *
      exact ⟨hinv.peerEq, hinv.hEq, hinv.epubEq, copy_loop_step (by omega) hinv.stampEq⟩
  mp_case
    loop_exit =>
    simp only [initStart.Post, initOpen.Post, length_range_usize, Slice.toList_toVector, true_and,
      ite_true] at *
    rename_i hx1 hx2
    rw [hx1] at h_initStart
    rw [hx2] at h_initOpen
    exact
      consumeInit_ok_post
        ⟨by simpa [initiationLen] using bool_not_bang h_else, h_initStart.1, h_initStart.2.1,
          h_initStart.2.2⟩
        ⟨hinv, rfl, rfl, rfl⟩ (h_initOpen.2 (bool_not_bang ‹¬(!_) = true›))
  all_goals
    try exact fun _ _ _ => True
    try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try have := msg.bounded
    try
      simp_all [consumeInit.Pre, initStart.Pre, initOpen.Pre, bne_iff_ne, ne_eq, UInt64.reduceToNat,
        Scalar.toNat_u64, Scalar.toNat_usize, Slice.len, sizeMax_eq, initiationLen]
  all_goals try exact True.intro
  all_goals omega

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
  mp_case
    loop_step.i.else.then =>
    all_goals
      try (
          exfalso
          cases ‹false = true›)
    all_goals
      obtain ⟨rfl, -⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
      omega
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
        · all_goals
            try (
                exfalso
                simp_all
                done)
          all_goals
            rw [getElem!_pos a pref.length hlt12, getElem!_pos b pref.length hlt12]
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at *
            assumption
        · exact hpre.1 j hjlt
      · obtain ⟨k, hk, hrest⟩ := hinv.2 (by cases decided' <;> simp_all)
        exact ⟨k, by omega, hrest⟩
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

/-- Derives the mapped AAD bytes `mixHashSpec h tau` from the two copy loops and `Blake2s.mixHash`
postcondition in `sealEmpty`. Proved by `Vector.ext` and `Blake2s.mixHash.Post`. -/
private theorem sealEmpty_aad_map {h tau mixed' aad' mixedOut : Vector UInt8 32} {x : Slice UInt8}
    (hm : ∀ j (hj : j < 32), j < 32 → mixed'[j] = h[j])
    (ha : ∀ j (hj : j < 32), j < 32 → aad'[j] = mixedOut[j]) (htau : x.toList = tau.toList)
    (hmix : Blake2s.mixHash.Post mixed' x () mixedOut) :
    aad'.toList.map UInt8.toNat =
      mixHashSpec (h.toList.map UInt8.toNat) (tau.toList.map UInt8.toNat) := by
  have hm_eq : mixed'.toList = h.toList :=
    congrArg Vector.toList (Vector.ext fun j hj => hm j hj hj)
  have ha_eq : aad' = mixedOut := Vector.ext fun j hj => ha j hj hj
  simp only [Blake2s.mixHash.Post] at hmix
  rw [ha_eq, hmix, hm_eq, htau, List.map_append]
  rfl

mp prove sealEmpty by
  mp_vcgen
  mp_norm
  mp_case
    loop_entry =>
    all_goals try exact ⟨rfl, rfl, rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    all_goals simp at *
    all_goals omega
  mp_case
    loop_step =>
    all_goals
      try (
          simp only [sizeMax] at *
          omega)
    all_goals
      obtain ⟨rfl, -⟩ := Range.split_usize hsplit
      simpa [List.length_append, List.length_singleton] using copy_loop_step (by omega) hinv
  mp_case
    loop_exit =>
    all_goals
      try (
          have := tag.bounded
          simp only [sizeMax] at *
          omega)
    all_goals
      simp only [sealMsg.Post, length_range_usize, Nat.zero_add, Nat.sub_zero, Slice.len,
        Slice.toList_ofVector, Slice.toList_toVector, ite_true, and_self] at *
    all_goals
      try
        refine ⟨Nat.le_refl _, ?_⟩
        rw [Vector.length_toList]
        exact congrArg List.length (by with_reducible assumption)
    all_goals
      rename_i htau hx1 hx2 hx3 hx4
      intro h_res
      have h_seal' := h_sealMsg h_res
      have haad_map :=
        sealEmpty_aad_map ‹∀ j (hj : j < 32), j < 32 → mixed'[j] = h[j]› hinv htau h_mixHash
      have hne0' : ¬(True ∧ 0 = 1) := fun h => absurd h.2 (by decide)
      simp only [hne0', ↓reduceIte, List.drop_zero, List.take_zero] at *
      simp only [*] at h_seal'
      simpa [*] using h_seal'
  all_goals
    try exact fun _ _ _ => True
    try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try have := tag.bounded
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

/-- Establishes the 12-byte response header prefix at loop entry of `respHead`. Proved by
splitting `take 12` at offsets 8 and 4 and applying the two `putLE4.Post` equalities. -/
private theorem respHead_entry_helper {msg m1 m2 : Vector UInt8 256} {index sender : UInt64}
    (hp1 : putLE4.Post ((((msg.set 0 2).set 1 0).set 2 0).set 3 0) 4 index () m1)
    (hp2 : putLE4.Post m1 8 sender () m2) :
    (m2.toList.take 12).map UInt8.toNat =
      [2, 0, 0, 0] ++ le4Spec index.toNat ++ le4Spec sender.toNat := by
  simp only [putLE4.Post] at hp1 hp2
  rcases hp1 with ⟨h_p1, h_t1, -⟩
  rcases hp2 with ⟨h_p2, h_t2, -⟩
  rw [show 12 = 8 + 4 by rfl, List.take_add, List.map_append, h_p2]
  congr 1
  rw [h_t2, show 8 = 4 + 4 by rfl, List.take_add, List.map_append, h_p1]
  congr 1
  rw [h_t1]
  apply List.ext_getElem (by simp)
  intro k hk1 _
  have hk4 : k < 4 := by
    simp at hk1
    exact hk1
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp [Vector.getElem_toList]

/-- Assembles the 44-byte response header slice at loop exit of `respHead`. Proved by splitting
`take 44` into the 12-byte prefix and the 32-byte copied ephemeral public key. -/
private theorem respHead_m44_helper {msg' : Vector UInt8 256} {epub eph : Vector UInt8 32}
    {index sender : UInt64}
    (h12 :
      (msg'.toList.take 12).map UInt8.toNat =
        [2, 0, 0, 0] ++ le4Spec index.toNat ++ le4Spec sender.toNat)
    (hcopy : ∀ (j : Nat) (_ : j < 32), msg'[12 + j] = epub[j])
    (hpk :
      epub.toList.map UInt8.toNat = Rfc7748.x25519 (eph.toList.map UInt8.toNat) Rfc7748.basePoint) :
    (msg'.toList.take 44).map UInt8.toNat =
      [2, 0, 0, 0] ++ le4Spec index.toNat ++ le4Spec sender.toNat ++
        pkOf Rfc7748.x25519 (eph.toList.map UInt8.toNat) := by
  have h_app :
    (msg'.toList.take 44).map UInt8.toNat =
      (msg'.toList.take 12).map UInt8.toNat ++ ((msg'.toList.drop 12).take 32).map UInt8.toNat := by
    rw [show 44 = 12 + 32 by rfl, List.take_add, List.map_append]
  have h_32 :
    ((msg'.toList.drop 12).take 32).map UInt8.toNat =
      pkOf Rfc7748.x25519 (eph.toList.map UInt8.toNat) := by
    simp only [pkOf]
    rw [← hpk]
    with_reducible congr 1
    apply List.ext_getElem (by simp)
    intro j hj1 _
    have hj32 : j < 32 := by
      simp at hj1
      exact hj1
    simpa [Vector.getElem_toList] using hcopy j hj32
  rw [h_app, h12, h_32]

mp prove respHead by
  mp_vcgen
  mp_norm
  mp_case loop_entry =>
    exact ⟨respHead_entry_helper h_putLE4 h_putLE4_2, fun _ _ hj => by simp at hj⟩
  mp_case loop_step =>
    obtain ⟨rfl, -⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    all_goals
      try (
          simp only [Scalar.bound_usize, Scalar.toNat_usize, sizeMax_eq] at *
          omega)
    all_goals
      simp only [List.length_append, List.length_singleton] at *
      refine ⟨?_, fun j hj hlt => ?_⟩
      · rw [← hinv.1]
        with_reducible congr 1
        rw [Vector.toList_set, List.take_set_of_le (by omega)]
      · rw [Vector.getElem_set]
        split
        · have : pref.length = j := by omega
          subst this
          rfl
        · exact hinv.2 j hj (by omega)
  mp_case
    loop_exit =>
    all_goals
      try (
          simp only [sizeMax]
          omega)
    all_goals
      simp only [respHead.Post, publicKey.Post, Blake2s.mixHash.Post, kdf1.Post, length_range_usize,
        Nat.sub_zero, and_self, ite_true] at *
      refine ⟨respHead_m44_helper hinv.1 (fun j hj => hinv.2 j hj hj) h_publicKey, ?_, ?_⟩
      · rw [mixHashSpec, h_mixHash, pkOf, ← h_publicKey]
        congr 2
        rw [List.map_append]
        with_reducible congr 1
        exact congrArg (List.map UInt8.toNat) (by assumption)
      · have h_k1 := congrArg (·[0]!) h_kdf1
        simp only [List.getElem!_cons_zero] at h_k1
        rw [h_k1, pkOf, ← h_publicKey]
        congr 2
        exact congrArg (List.map UInt8.toNat) (by assumption)
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    try
      simp only [respHead.Pre, publicKey.Pre, putLE4.Pre, Blake2s.mixHash.Pre, kdf1.Pre,
        Nat.sub_zero, and_self, ite_true, Slice.len, Vector.length_toList, Scalar.toNat_usize,
        Scalar.bound_usize, sizeMax_eq] at *
  all_goals
    try
      have hlen := congrArg List.length ‹Slice.toList _ = Vector.toList _›
      simp only [Vector.length_toList] at hlen
      omega
  all_goals try exact True.intro
  all_goals omega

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

/-- Slice write-back evidence for sealing bytes `[44, 60)` of `msg` in `respMix`. This is
proof-only evidence. -/
private structure RespMixSlice (msg msg' : Vector UInt8 256) (xMsg : Slice UInt8)
    (b : Vector UInt8 xMsg.len) : Prop where
  /-- `xMsg` views bytes `[44, 60)` of `msg` -/
  viewEq : xMsg.toList = List.take (60 - 44) (List.drop 44 msg.toList)
  /-- `msg'` splices `b` back into `[44, 60)` of `msg` -/
  writeEq :
    msg'.toList = List.take 44 msg.toList ++ b.toList ++ List.drop (44 + (60 - 44)) msg.toList

/-- KDF3 key equalities and empty-ciphertext seal equation for `respMix`. This is proof-only
evidence. -/
private structure RespMixKeys {n : Nat} (b : Vector UInt8 n) (h ck' tau k ck's taus ks : List Nat) :
    Prop where
  /-- chaining key matches `ck's` -/
  ckEq : ck' = ck's
  /-- PSK mix input matches `taus` -/
  tauEq : tau = taus
  /-- AEAD key matches `ks` -/
  kEq : k = ks
  /-- sealed 16-byte tag matches `b` -/
  sealEq :
    (b.toList.take 16).map UInt8.toNat = Rfc8439.aeadSeal k (wgNonceSpec 0) (mixHashSpec h tau) []

/-- Framed output bundle for the `respMix` postcondition. This is proof-only evidence. -/
private structure RespMixPost (msg msg' : Vector UInt8 256) (h ck' ck's taus ks : List Nat) :
    Prop where
  /-- chaining key equals `ck's` -/
  ckEq : ck' = ck's
  /-- header bytes `[0, 44)` are preserved -/
  headEq : msg'.toList.take 44 = msg.toList.take 44
  /-- bytes `[44, 60)` hold the sealed empty-message tag -/
  tagEq :
    ((msg'.toList.drop 44).take 16).map UInt8.toNat =
      Rfc8439.aeadSeal ks (wgNonceSpec 0) (mixHashSpec h taus) []

/-- Combines slice write-back framing with the sealed empty tag for `respMix`. Proved using
`slice_write_frame`. -/
private theorem respMix_post_step {msg msg' : Vector UInt8 256} {xMsg : Slice UInt8}
    {b : Vector UInt8 xMsg.len} {h ck' tau k ck's taus ks : List Nat}
    (hslice : RespMixSlice msg msg' xMsg b) (hkeys : RespMixKeys b h ck' tau k ck's taus ks) :
    RespMixPost msg msg' h ck' ck's taus ks := by
  have hb : b.toList.length = 16 := by
    rw [Vector.length_toList, Slice.len, hslice.viewEq, List.length_take, List.length_drop,
      Vector.length_toList]
    omega
  have hframe :=
    slice_write_frame (out := msg) (a := msg') (lo := 44) (n := 16) ⟨by omega, hb⟩
      (by simpa using hslice.writeEq)
  refine ⟨hkeys.ckEq, hframe.prefixEq, ?_⟩
  have hwin : (msg'.toList.drop 44).take 16 = b.toList := by simpa [hb] using hframe.windowEq
  rw [hwin, ← hkeys.tauEq, ← hkeys.kEq]
  have hs := hkeys.sealEq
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
  mp_case
    post.else.else =>
    all_goals
      try (
          simp only [sizeMax]
          omega)
    all_goals
      try (
          refine ⟨by omega, ?_⟩
          simp only [Nat.reduceEqDiff, false_and, ite_false] at *
          have h_x_eq : x.toList = List.take (60 - 44) (List.drop 44 msg.toList) := by assumption
          have h_len := congrArg List.length h_x_eq
          rw [List.length_take, List.length_drop, Vector.length_toList] at h_len
          rw [Slice.toList_ofVector, Vector.length_toList, Slice.len, h_len]
          omega)
    all_goals
      intro h_res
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
      have hpost := respMix_post_step ⟨hxmsg, hmsg'⟩ ⟨hck', htau, hk, h_sealEmpty h_res⟩
      with_reducible exact ⟨hnz1, hnz2, hpost.ckEq, hpost.headEq, hpost.tagEq⟩
  all_goals
    try
      simp only [respMix.Pre, mixDh1.Pre, kdf3.Pre, sealEmpty.Pre, Slice.len, Nat.sub_zero,
        and_self, ite_true, Nat.reduceEqDiff, false_and, ite_false] at *
  all_goals try rw [‹x.toList = psk.toList›, Vector.length_toList]
  all_goals
    try
      rw [‹x.toList = List.take (60 - 44) (List.drop 44 msg.toList)›, List.length_take,
        List.length_drop, Vector.length_toList]
  all_goals try exact True.intro
  all_goals omega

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
        (msg'.toList.take responseLen).map UInt8.toNat = resp92 ∧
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

/-- Loop-exit invariant of the MAC1 and zero-tail copy loop in `respond`. This is proof-only
evidence. -/
private structure RespondMacInv (msgMix msg' : Vector UInt8 256) (m : Vector UInt8 16) : Prop where
  /-- bytes `[0, 60)` match `msgMix` -/
  headEq : ∀ (j : Nat) (_ : j < 60), msg'[j] = msgMix[j]
  /-- bytes `[60, 76)` hold `m` and bytes `[76, 92)` are zero -/
  tailEq : ∀ (j : Nat) (_ : j < 16), j < 16 → msg'[60 + j] = m[j] ∧ msg'[76 + j] = 0

/-- Derives `RespondSlices` from the completed MAC1/zero copy loop invariant. Proved by
`List.ext_getElem` on each slice window. -/
private theorem respond_loop_exit_slices {msg_mix msg' : Vector UInt8 256} {m : Vector UInt8 16}
    (hinv : RespondMacInv msg_mix msg' m) : RespondSlices msg_mix msg' m := by
  refine ⟨List.ext_getElem (by simp) fun j hj1 _ => ?_, ?_, ?_, ?_⟩
  · have hj60 : j < 60 := by
      simp at hj1
      exact hj1
    simpa [Vector.getElem_toList] using hinv.headEq j hj60
  · apply congrArg (List.map UInt8.toNat)
    apply List.ext_getElem (by simp) fun j hj1 _ => ?_
    have hj60 : 44 + j < 60 := by
      simp at hj1
      omega
    simpa [Vector.getElem_toList] using hinv.headEq (44 + j) hj60
  · with_reducible congr 1
    apply List.ext_getElem (by simp) fun j hj1 _ => ?_
    have hj16 : j < 16 := by
      simp at hj1
      exact hj1
    simpa [Vector.getElem_toList] using (hinv.tailEq j hj16 hj16).1
  · apply List.ext_getElem (by simp) fun j hj1 _ => ?_
    have hj16 : j < 16 := by
      simp at hj1
      exact hj1
    have hz := (hinv.tailEq j hj16 hj16).2
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop, Vector.getElem_toList,
      List.getElem_replicate]
    rw [hz]
    rfl

/-- Pure response KDF3 output triple after mixing `eph`, `init.epub`, `init.peer`, and `psk`. -/
private abbrev respKdf3Out (dh pk : List Nat → List Nat → List Nat) (pkF : List Nat → List Nat)
    (psk eph : List Nat) (init : InitSpec) : List (List Nat) :=
  let _ := pk
  let ck1 := (Rfc7693.kdf init.ck (pkF eph) 1)[0]!
  let ck2 := (Rfc7693.kdf ck1 (dh eph init.epub) 1)[0]!
  let ck3 := (Rfc7693.kdf ck2 (dh eph init.peer) 1)[0]!
  Rfc7693.kdf ck3 psk 3

/-- Pure 60-byte pre-MAC1 response body for `respMsgSpec`. -/
private abbrev respBody60Spec (dh : List Nat → List Nat → List Nat) (pk : List Nat → List Nat)
    (psk eph : List Nat) (init : InitSpec) (index : Nat) : List Nat :=
  let ks3 := respKdf3Out dh dh pk psk eph init
  ([2, 0, 0, 0] ++ le4Spec index ++ le4Spec init.sender ++ pk eph) ++
    Rfc8439.aeadSeal ks3[2]! (wgNonceSpec 0) (mixHashSpec (mixHashSpec init.h (pk eph)) ks3[1]!) []

/-- Unfolds `respMsgSpec` when both ephemeral DH shared secrets are non-zero. Proved by simplifying
`respMsgSpec` with the two non-zero hypotheses. -/
private theorem respMsgSpec_eq {dh : List Nat → List Nat → List Nat} {pk : List Nat → List Nat}
    {psk eph : List Nat} {init : InitSpec} {index : Nat}
    (hnz : isZeroBytes (dh eph init.epub) = false ∧ isZeroBytes (dh eph init.peer) = false) :
    respMsgSpec dh pk psk eph init index =
      some
        (respBody60Spec dh pk psk eph init index ++
            mac1NatSpec init.peer (respBody60Spec dh pk psk eph init index) ++
            List.replicate 16 0,
          (Rfc7693.kdf (respKdf3Out dh dh pk psk eph init)[0]! [] 2)[1]!,
          (Rfc7693.kdf (respKdf3Out dh dh pk psk eph init)[0]! [] 2)[0]!) := by
  simp only [respMsgSpec, respBody60Spec, respKdf3Out, hnz.1, hnz.2, Bool.false_eq_true, ↓reduceIte]

/-- One step of the MAC1/zero-tail copy loop in `respond`. Proved by `Vector.getElem_set`. -/
private theorem respond_mac_step {msg msg' : Vector UInt8 256} {m : Vector UInt8 16} {k : Nat}
    (hk : k < 16)
    (hinv :
      (∀ (j : Nat) (_ : j < 60), msg'[j] = msg[j]) ∧
        ∀ (j : Nat) (_ : j < 16), j < k → msg'[60 + j] = m[j] ∧ msg'[76 + j] = 0) :
    (∀ (j : Nat) (_ : j < 60), ((msg'.set (60 + k) m[k]).set (76 + k) 0)[j] = msg[j]) ∧
      ∀ (j : Nat) (_ : j < 16),
        j < k + 1 →
          ((msg'.set (60 + k) m[k]).set (76 + k) 0)[60 + j] = m[j] ∧
            ((msg'.set (60 + k) m[k]).set (76 + k) 0)[76 + j] = 0 := by
  refine ⟨fun j hj => ?_, fun j hj hlt => ?_⟩
  · rw [Vector.getElem_set_ne _ _ (by omega), Vector.getElem_set_ne _ _ (by omega)]
    exact hinv.1 j hj
  · rw [Vector.getElem_set_ne _ _ (by omega), Vector.getElem_set]
    split
    · refine
        ⟨by
          congr 1
          omega, ?_⟩
      rw [Vector.getElem_set]
      split
      · rfl
      · omega
    · rw [Vector.getElem_set_ne _ _ (by omega), Vector.getElem_set_ne _ _ (by omega)]
      exact hinv.2 j hj (by omega)

/-- Bundles the post-call evidence needed to assemble `respond.Post` at loop exit. This is a mix of
data and proofs. -/
private structure RespondExitCtx where
  /-- pre-shared key -/
  psk : Vector UInt8 32
  /-- responder ephemeral private key -/
  eph : Vector UInt8 32
  /-- decoded initiation state -/
  init : Init
  /-- responder sender index -/
  index : UInt64
  /-- initial buffer input to `respond` -/
  msg0 : Vector UInt8 256
  /-- buffer after `respHead` -/
  msgHead : Vector UInt8 256
  /-- buffer after `respMix` -/
  msgMix : Vector UInt8 256
  /-- final buffer after MAC1/zero loop -/
  msg' : Vector UInt8 256
  /-- initial send-key input -/
  send0 : Vector UInt8 32
  /-- initial recv-key input -/
  recv0 : Vector UInt8 32
  /-- hash after `respHead` -/
  h1 : Vector UInt8 32
  /-- chaining key after `respHead` -/
  ck1 : Vector UInt8 32
  /-- chaining key after `respMix` -/
  ck2 : Vector UInt8 32
  /-- derived recv key `t1` -/
  t1 : Vector UInt8 32
  /-- derived send key `t2` -/
  t2 : Vector UInt8 32
  /-- computed 16-byte MAC1 -/
  mac : Vector UInt8 16
  /-- `respHead` postcondition -/
  headPost : respHead.Post eph init index msg0 h1 ck1 () msgHead h1 ck1
  /-- `respMix` postcondition -/
  mixPost : respMix.Post eph psk init h1 msgHead ck1 true msgMix ck2
  /-- `mac` equals `mac1Spec` of the first 60 bytes of `msgMix` -/
  macEq : mac.toList.map UInt8.toNat = mac1Spec init.peer.toList (List.take 60 msgMix.toList)
  /-- final KDF2 produced `[t1, t2]` -/
  kdf2Eq :
    [t1.toList.map UInt8.toNat, t2.toList.map UInt8.toNat] =
      Rfc7693.kdf (ck2.toList.map UInt8.toNat) [] 2
  /-- MAC1/zero copy loop invariant -/
  inv : RespondMacInv msgMix msg' mac

/-- Closes the success branch of `respond`. Proved by combining `respond_loop_exit_slices`,
`respHead.Post`, `respMix.Post`, and `respMsgSpec_eq`. -/
private theorem respond_exit_helper (c : RespondExitCtx) :
    respond.Post c.psk c.eph c.init c.index c.msg0 c.send0 c.recv0 true c.msg' c.t2 c.t1 := by
  intro _
  obtain ⟨hdh1, hdh2, hrest⟩ := c.mixPost rfl
  obtain ⟨hck, hm44, htag⟩ := hrest
  have hsl := respond_loop_exit_slices c.inv
  have h_mac1' :
    c.mac.toList.map UInt8.toNat =
      mac1NatSpec (c.init.peer.toList.map UInt8.toNat)
        ((List.take 60 c.msgMix.toList).map UInt8.toNat) :=
    c.macEq
  have hk_send := congrArg (·[1]!) c.kdf2Eq
  simp only [List.getElem!_cons_succ, List.getElem!_cons_zero] at hk_send
  have hk_recv := congrArg (·[0]!) c.kdf2Eq
  simp only [List.getElem!_cons_zero] at hk_recv
  have hhead := c.headPost
  simp only [respHead.Post] at hhead
  have h_take44 :
    (c.msg'.toList.take 44).map UInt8.toNat =
      [2, 0, 0, 0] ++ le4Spec c.index.toNat ++ le4Spec c.init.sender.toNat ++
        pkOf Rfc7748.x25519 (c.eph.toList.map UInt8.toNat) := by
    have h1 := congrArg (List.take 44) hsl.take60
    simp only [List.take_take, Nat.min_eq_left (by omega : 44 ≤ 60)] at h1
    rw [h1, hm44]
    exact hhead.1
  have h60 : (60 : Nat) = 44 + 16 := rfl
  have h76 : (76 : Nat) = 60 + 16 := rfl
  have h92 : (responseLen : Nat) = 76 + 16 := rfl
  with_reducible rw [hhead.2.1, hhead.2.2] at htag
  with_reducible rw [hhead.2.2] at hck
  have hm60 :
    (c.msg'.toList.take 60).map UInt8.toNat =
      ([2, 0, 0, 0] ++ le4Spec c.index.toNat ++ le4Spec c.init.sender.toNat ++
          pkOf Rfc7748.x25519 (c.eph.toList.map UInt8.toNat)) ++
        ((c.msg'.toList.drop 44).take 16).map UInt8.toNat := by
    rw [h60, List.take_add, List.map_append, h_take44]
  with_reducible rw [hsl.tag16, htag] at hm60
  have hspec :=
    respMsgSpec_eq (dh := Rfc7748.x25519) (pk := pkOf Rfc7748.x25519) (psk :=
      c.psk.toList.map UInt8.toNat) (eph := c.eph.toList.map UInt8.toNat) (init := c.init.toSpec)
      (index := c.index.toNat) ⟨hdh1, hdh2⟩
  dsimp only [respBody60Spec, respKdf3Out] at hspec
  with_reducible refine ⟨_, _, _, hspec, ?_, ?_, ?_⟩
  · dsimp only [Init.toSpec]
    change List.map UInt8.toNat (List.take responseLen c.msg'.toList) = _
    with_reducible
      rw [h92, List.take_add, h76, List.take_add, List.map_append, List.map_append, hsl.mac16,
        h_mac1', ← hsl.take60, hsl.zero16, hm60]
  · dsimp only [Init.toSpec]
    with_reducible rw [hk_send, hck]
  · dsimp only [Init.toSpec]
    with_reducible rw [hk_recv, hck]

mp prove respond by
  mp_vcgen
  mp_case post.then =>
    simp only [respond.Post] at *
    intro h
    simp at h
  mp_case loop_entry => exact ⟨fun _ _ => rfl, fun _ _ hj => by simp at hj⟩
  mp_case
    loop_step =>
    all_goals
      try (
          simp only [sizeMax]
          omega)
    all_goals
      try (
          exfalso
          simp only [Scalar.toNat, id] at *
          have _h_sb : Scalar.bound Nat = 4294967296 := rfl
          omega)
    all_goals
      obtain ⟨rfl, -⟩ := Range.split_usize hsplit
      simp only [List.length_append, List.length_singleton] at *
      exact respond_mac_step (by omega) hinv
  mp_case
    loop_exit =>
    all_goals
      try (
          simp only [sizeMax]
          omega)
    all_goals
      simp only [mac1.Post, kdf2.Post, length_range_usize, Nat.sub_zero, List.drop_zero, true_and,
        Nat.reduceEqDiff, ite_false, List.take_zero] at *
      rename_i hx60 hx0
      rw [hx60] at h_mac1
      rw [hx0, List.map_nil] at h_kdf2
      exact
        respond_exit_helper
          { psk := psk, eph := eph, init := init, index := index, msg0 := msg, msgHead := _,
            msgMix := _, msg' := msg', send0 := send, recv0 := recv, h1 := _, ck1 := _, ck2 := _,
            t1 := _, t2 := _, mac := _, headPost := h_respHead,
            mixPost := fun _ => h_respMix (bool_not_bang h_else),
            macEq := by simpa [mac1Spec, mac1NatSpec, mac1KeySpec, labelKeySpec] using h_mac1,
            kdf2Eq := h_kdf2, inv := ⟨hinv.1, hinv.2⟩ }
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try clear h_respHead h_respMix h_mac1 h_kdf2
  all_goals
    try
      simp only [respond.Pre, respHead.Pre, respMix.Pre, mac1.Pre, kdf2.Pre, Slice.len,
        Nat.zero_add, Nat.sub_zero, true_and, Nat.reduceEqDiff, ite_false, Scalar.toNat_usize,
        sizeMax] at *
  all_goals try rw [‹x.toList = []›, List.length_nil]
  all_goals
    try
      rw [‹x.toList = List.take 60 (List.drop 0 _)›, List.length_take, List.length_drop,
        Vector.length_toList]
  all_goals try have _h_sb : Scalar.bound Nat = 4294967296 := rfl
  all_goals try exact True.intro
  all_goals omega

private theorem length_le4Spec (n : Nat) : (le4Spec n).length = 4 := by simp [le4Spec]

private theorem list_drop_take_mid {α : Type} (a b c : List α) :
    ((a ++ b ++ c).drop a.length).take b.length = b := by
  rw [List.append_assoc, List.drop_left' rfl, List.take_left' rfl]

private theorem list_drop_take_prefix {α : Type} (a b : List α) : (a ++ b).take a.length = a := by
  rw [List.take_left' rfl]

/-- Abstract Diffie-Hellman function together with its public-key length and commutativity laws.
This mixes data and proof fields. -/
public structure NoiseDhSpec where
  /-- the Diffie-Hellman function on 32-byte key lists -/
  dh : List Nat → List Nat → List Nat
  /-- public keys derived from 32-byte private keys have length 32 -/
  pkLen : ∀ k, k.length = 32 → (pkOf dh k).length = 32
  /-- DH commutes across static/ephemeral public-key derivation -/
  comm : ∀ a b, a.length = 32 → b.length = 32 → dh a (pkOf dh b) = dh b (pkOf dh a)

/-- Inputs for a two-party `Noise_IKpsk2` handshake roundtrip. This is data. -/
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

/-- Outcome of the initiation half of `Noise_IKpsk2`, carrying the responder's decoded `InitSpec`,
the initiation message, and the matching specification proofs. This is proof-only evidence. -/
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

/-- Wire messages and intermediate handshake state of a `Noise_IKpsk2` roundtrip. This is data. -/
public structure NoiseTranscriptData where
  /-- 148-byte initiation message -/
  msg1 : List Nat
  /-- initiator chaining key after initiation -/
  ckI : List Nat
  /-- initiator transcript hash after initiation -/
  hI : List Nat
  /-- responder decoded initiation state -/
  init : InitSpec
  /-- 92-byte response message -/
  msg2 : List Nat

/-- Specification equations witnessing that a `NoiseTranscriptData` derives complementary transport
keys `(kSend, kRecv)` for initiator and responder. This is proof-only evidence. -/
public structure NoiseTranscriptValid (dhSpec : NoiseDhSpec) (inp : NoiseHandshakeInputs)
    (kSend kRecv : List Nat) (tr : NoiseTranscriptData) : Prop where
  /-- `initMsgSpec` produces `msg1`, `ckI`, and `hI` -/
  initEq :
    initMsgSpec dhSpec.dh (pkOf dhSpec.dh) (pkOf dhSpec.dh inp.s_r) (pkOf dhSpec.dh inp.s_i) inp.s_i
        inp.e_i inp.sender inp.ts =
      some (tr.msg1, tr.ckI, tr.hI)
  /-- `consumeInitSpec` decodes `msg1` to `init` -/
  consumeInitEq : consumeInitSpec dhSpec.dh inp.s_r (pkOf dhSpec.dh inp.s_r) tr.msg1 = some tr.init
  /-- `respMsgSpec` produces `msg2` and responder keys `(kRecv, kSend)` -/
  respEq :
    respMsgSpec dhSpec.dh (pkOf dhSpec.dh) inp.psk inp.e_r tr.init inp.index =
      some (tr.msg2, kRecv, kSend)
  /-- `consumeRespSpec` derives initiator keys `(kSend, kRecv)` from `msg2` -/
  consumeRespEq :
    consumeRespSpec dhSpec.dh (pkOf dhSpec.dh inp.s_i) inp.s_i inp.psk inp.e_i tr.ckI tr.hI
        tr.msg2 =
      some (kSend, kRecv)

/-- End-to-end `Noise_IKpsk2` handshake roundtrip outcome stating that initiator and responder agree
on complementary 32-byte transport keys `(kSend, kRecv)`. This is proof-only evidence. -/
public structure NoiseRoundtrip (dhSpec : NoiseDhSpec) (inp : NoiseHandshakeInputs)
    (kSend kRecv : List Nat) : Prop where
  /-- initiator's send key has 32 bytes -/
  kSendLen : kSend.length = 32
  /-- initiator's receive key has 32 bytes -/
  kRecvLen : kRecv.length = 32
  /-- a valid initiation and response transcript exists deriving `(kSend, kRecv)` -/
  hasTranscript : ∃ tr, NoiseTranscriptValid dhSpec inp kSend kRecv tr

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

/-- Assembled 148-byte initiation wire message from its component slices. -/
private abbrev initMsgList (sender : Nat) (epub encS encT mac1 : List Nat) : List Nat :=
  [1, 0, 0, 0] ++ le4Spec sender ++ epub ++ encS ++ encT ++ mac1 ++ List.replicate 16 0

/-- Slice projections of an assembled 148-byte initiation message. This is proof-only evidence. -/
private structure InitMsgSlices (msg1 epub encS encT : List Nat) : Prop where
  /-- total length equals `initiationLen` -/
  lenOk : msg1.length = initiationLen
  /-- bytes `[8, 40)` equal `epub` -/
  epubEq : (msg1.drop 8).take 32 = epub
  /-- bytes `[40, 88)` equal `encS` -/
  encSEq : (msg1.drop 40).take 48 = encS
  /-- bytes `[88, 116)` equal `encT` -/
  encTEq : (msg1.drop 88).take 28 = encT

/-- Extracts the length and field slices of `initMsgList`. Proved by `list_drop_take_mid` and list
append associativity. -/
private theorem initMsg_slices {sender : Nat} {epub encS encT mac1 : List Nat}
    (he : epub.length = 32) (hs : encS.length = 48) (ht : encT.length = 28)
    (hm : mac1.length = 16) :
    InitMsgSlices (initMsgList sender epub encS encT mac1) epub encS encT := by
  have hm40 : ([1, 0, 0, 0] ++ le4Spec sender ++ epub).length = 40 := by simp [length_le4Spec, he]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [initMsgList, List.length_append, List.length_replicate, hm40, hs, ht, hm,
      initiationLen]
  · have hl : ([1, 0, 0, 0] ++ le4Spec sender).length = 8 := by simp [length_le4Spec]
    have heq :
      initMsgList sender epub encS encT mac1 =
        ([1, 0, 0, 0] ++ le4Spec sender) ++ epub ++
          (encS ++ encT ++ mac1 ++ List.replicate 16 0) := by
      simp only [initMsgList, List.append_assoc]
    rw [heq, ← hl, ← he, list_drop_take_mid]
  · have heq :
      initMsgList sender epub encS encT mac1 =
        ([1, 0, 0, 0] ++ le4Spec sender ++ epub) ++ encS ++
          (encT ++ mac1 ++ List.replicate 16 0) := by
      simp only [initMsgList, List.append_assoc]
    rw [heq, ← hm40, ← hs, list_drop_take_mid]
  · have hl : ([1, 0, 0, 0] ++ le4Spec sender ++ epub ++ encS).length = 88 := by
      simp [length_le4Spec, he, hs]
    have heq :
      initMsgList sender epub encS encT mac1 =
        ([1, 0, 0, 0] ++ le4Spec sender ++ epub ++ encS) ++ encT ++
          (mac1 ++ List.replicate 16 0) := by
      simp only [initMsgList, List.append_assoc]
    rw [heq, ← hl, ← ht, list_drop_take_mid]

/-- Assembled 60-byte pre-MAC1 response body from its component slices. -/
private abbrev respBodyList (index sender : Nat) (epr tag : List Nat) : List Nat :=
  [2, 0, 0, 0] ++ le4Spec index ++ le4Spec sender ++ epr ++ tag

/-- Assembled 92-byte response wire message from its component slices. -/
private abbrev respMsgList (index sender : Nat) (epr tag mac1 : List Nat) : List Nat :=
  respBodyList index sender epr tag ++ mac1 ++ List.replicate 16 0

/-- Slice projections of an assembled 92-byte response message. This is proof-only evidence. -/
private structure RespMsgSlices (msg2 body60 epr tag mac1 : List Nat) : Prop where
  /-- total length equals `responseLen` -/
  lenOk : msg2.length = responseLen
  /-- bytes `[0, 60)` equal `body60` -/
  bodyEq : msg2.take 60 = body60
  /-- bytes `[60, 76)` equal `mac1` -/
  macEq : (msg2.drop 60).take 16 = mac1
  /-- bytes `[12, 44)` equal `epr` -/
  eprEq : (msg2.drop 12).take 32 = epr
  /-- bytes `[44, 60)` equal `tag` -/
  tagEq : (msg2.drop 44).take 16 = tag

/-- Extracts the length and field slices of `respMsgList`. Proved by `list_drop_take_prefix` and
`list_drop_take_mid`. -/
private theorem respMsg_slices {index sender : Nat} {epr tag mac1 : List Nat} (he : epr.length = 32)
    (ht : tag.length = 16) (hm : mac1.length = 16) :
    RespMsgSlices (respMsgList index sender epr tag mac1) (respBodyList index sender epr tag) epr
      tag mac1 := by
  have hm44 : ([2, 0, 0, 0] ++ le4Spec index ++ le4Spec sender ++ epr).length = 44 := by
    simp [length_le4Spec, he]
  have hb60 : (respBodyList index sender epr tag).length = 60 := by
    simp [respBodyList, length_le4Spec, he, ht]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [respMsgList, List.length_append, List.length_replicate, hb60, hm, responseLen]
  · have heq :
      respMsgList index sender epr tag mac1 =
        respBodyList index sender epr tag ++ (mac1 ++ List.replicate 16 0) := by
      simp only [respMsgList, List.append_assoc]
    rw [heq, ← hb60, list_drop_take_prefix]
  · rw [respMsgList, ← hb60, ← hm, list_drop_take_mid]
  · have hl : ([2, 0, 0, 0] ++ le4Spec index ++ le4Spec sender).length = 12 := by
      simp [length_le4Spec]
    have heq :
      respMsgList index sender epr tag mac1 =
        ([2, 0, 0, 0] ++ le4Spec index ++ le4Spec sender) ++ epr ++
          (tag ++ mac1 ++ List.replicate 16 0) := by
      simp only [respMsgList, respBodyList, List.append_assoc]
    rw [heq, ← hl, ← he, list_drop_take_mid]
  · have heq :
      respMsgList index sender epr tag mac1 =
        ([2, 0, 0, 0] ++ le4Spec index ++ le4Spec sender ++ epr) ++ tag ++
          (mac1 ++ List.replicate 16 0) := by
      simp only [respMsgList, respBodyList, List.append_assoc]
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
      · have hmsg1 : msg1 = initMsgList inp.sender (pkOf dh inp.e_i) encS encT mac1 := rfl
        rw [hmsg1]
        simp only [consumeInitSpec, hsl.lenOk, ne_eq, not_true_eq_false, ↓reduceIte]
        rw [hsl.epubEq, hsl.encSEq, hsl.encTEq]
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
  let body60 := respBodyList inp.index init.sender epr tag_r
  let m1_r := mac1NatSpec (pkOf dh inp.s_i) body60
  let msg2_r := respMsgList inp.index init.sender epr tag_r m1_r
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
      ⟨⟨msg1, init.ck, init.h, init, msg2_r⟩, ⟨half.initEq, half.consumeEq, ?_, ?_⟩⟩⟩
  · simp only [respMsgSpec, half.peerEq, half.epubEq, valid.nz3, valid.nz4, Bool.false_eq_true,
      ↓reduceIte]
    rfl
  · simp only [consumeRespSpec, msg2_r, epr, hsl.lenOk, ne_eq, not_true_eq_false, ↓reduceIte]
    rw [ite_eq_right_iff.mpr (fun hne => absurd (by rw [hsl.macEq, hsl.bodyEq]) hne)]
    rw [hsl.eprEq, hsl.tagEq, kdf_head_eq_get0 init.ck (pkOf dh inp.e_r),
      dhSpec.comm inp.e_i inp.e_r valid.he_i valid.he_r, valid.nz3]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [kdf_head_eq_get0, dhSpec.comm inp.s_i inp.e_r valid.hs_i valid.he_r, valid.nz4]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [kdf_head_eq_get0, h_open_tag]

/-- Given DH commutativity and non-zero DH outputs, an initiator and responder executing
`Noise_IKpsk2` derive complementary 32-byte transport keys. Proved by composing
`noise_ikpsk2_init_half` with `noise_ikpsk2_resp_half`. -/
public theorem noise_ikpsk2_roundtrip (dhSpec : NoiseDhSpec) (inp : NoiseHandshakeInputs)
    (valid : NoiseHandshakeValid dhSpec inp) :
    ∃ kSend kRecv, NoiseRoundtrip dhSpec inp kSend kRecv := by
  obtain ⟨init, msg1, hinit⟩ := noise_ikpsk2_init_half dhSpec inp valid
  exact noise_ikpsk2_resp_half dhSpec inp valid hinit

end Millipede.Examples.Wg

mp unit
