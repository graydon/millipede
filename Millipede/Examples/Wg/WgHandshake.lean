module

public import Millipede.Examples.Wg.WgNoise

/-!
# The two messages of WireGuard's handshake

This module writes the initiation, the first message of WireGuard's handshake, and checks the
response, the second, for the peer that starts the handshake, in constant-time mode, with the
functions of `Examples/Wg/WgNoise.lean`. The initiation is 148 bytes: its type 1, the sender's
index,
the ephemeral public key, the static public key and a TAI64N timestamp each sealed under a key
that the chaining key gives, and two MACs, of which only the first is computed and the second is
zero. The response is 92 bytes, and `consume` checks its first MAC and its empty sealed message
and derives the keys of the transport from it.

A response that fails a check leaves the state of the handshake as it was, because `consume`
works on copies of the chaining key and the hash, so the peer goes on waiting for the true one.
-/

set_option experimental.vcgen true
set_option mp.constantTime true
set_option mp.autoProve false

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib Millipede.Lib.Crypto Millipede.Lib.Crypto.Aead
  Millipede.Lib.Crypto.Blake2s Millipede.Lib.Crypto.X25519 Millipede.Lib.Crypto.Ct

-- The four little-endian bytes of the low 32 bits of `v`.
@[expose]
public def le4Spec (v : Nat) : List Nat :=
  [v % 256, (v / 256) % 256, (v / 65536) % 256, (v / 16777216) % 256]

/-- Pure `Noise_IKpsk2` transcript hash mix: `BLAKE2s(h || data)`. -/
@[expose]
public def mixHashSpec (h data : List Nat) : List Nat :=
  Rfc7693.hash (h ++ data)

/-- Pure `mac1` on `List Nat` byte lists. -/
@[expose]
public def mac1NatSpec (pub msg : List Nat) : List Nat :=
  Rfc7693.mac (Rfc7693.hash ("mac1----".toList.map Char.toNat ++ pub)) msg

/-- Public key derived from an abstract DH function. -/
@[expose]
public def pkOf (dh : List Nat → List Nat → List Nat) (sk : List Nat) : List Nat :=
  dh sk Rfc7748.basePoint

/-- Pure `Noise_IKpsk2` initiation header: 40-byte prefix, chaining key, and hash. -/
@[expose]
public def initHeadSpec (pk : List Nat → List Nat) (peer eph : List Nat) (sender : Nat) :
    List Nat × List Nat × List Nat :=
  let epub := pk eph
  let ck0 := chainStartCkSpec
  let h0 := chainStartHSpec peer
  let msg40 := [1, 0, 0, 0] ++ le4Spec sender ++ epub
  let ck1 := (Rfc7693.kdf ck0 epub 1).head!
  let h1 := mixHashSpec h0 epub
  (msg40, ck1, h1)

/-- Pure `Noise_IKpsk2` DH-mix + AEAD-seal step. -/
@[expose]
public def sealPartSpec (dh : List Nat → List Nat → List Nat) (dhPriv peer plain ck h : List Nat) :
    Option (List Nat × List Nat × List Nat) :=
  let ss := dh dhPriv peer
  if isZeroBytes ss then none
  else
    let kdfOut := Rfc7693.kdf ck ss 2
    let ck' := kdfOut[0]!
    let k := kdfOut[1]!
    let ct := Rfc8439.aeadSeal k (wgNonceSpec 0) h plain
    let h' := mixHashSpec h ct
    some (ct, ck', h')

/-- Pure `Noise_IKpsk2` initiation message (148 bytes), final chaining key, and hash. -/
@[expose]
public def initMsgSpec (dh : List Nat → List Nat → List Nat) (pk : List Nat → List Nat)
    (peer pub priv eph : List Nat) (sender : Nat) (ts : List Nat) :
    Option (List Nat × List Nat × List Nat) :=
  let (msg40, ck1, h1) := initHeadSpec pk peer eph sender
  match sealPartSpec dh eph peer pub ck1 h1 with
  | none => none
  | some (encStatic, ck2, h2) =>
    match sealPartSpec dh priv peer ts ck2 h2 with
    | none => none
    | some (encTs, ck3, h3) =>
      let body116 := msg40 ++ encStatic ++ encTs
      let m1 := mac1NatSpec peer body116
      some (body116 ++ m1 ++ List.replicate 16 0, ck3, h3)

/-- Pure `Noise_IKpsk2` initiator response consumption: returns `(sendKey, recvKey)`. -/
@[expose]
public def consumeRespSpec (dh : List Nat → List Nat → List Nat)
    (pub priv psk eph ck0 h0 resp : List Nat) : Option (List Nat × List Nat) :=
  if resp.length ≠ responseLen then none
  else
    if (resp.drop 60).take 16 ≠ mac1NatSpec pub (resp.take 60) then none
    else
      let epr := (resp.drop 12).take 32
      let h1 := mixHashSpec h0 epr
      let ck1 := (Rfc7693.kdf ck0 epr 1).head!
      let ss1 := dh eph epr
      if isZeroBytes ss1 then none
      else
        let ck2 := (Rfc7693.kdf ck1 ss1 1).head!
        let ss2 := dh priv epr
        if isZeroBytes ss2 then none
        else
          let ck3 := (Rfc7693.kdf ck2 ss2 1).head!
          let kdf3Out := Rfc7693.kdf ck3 psk 3
          let ck4 := kdf3Out[0]!
          let tau := kdf3Out[1]!
          let k := kdf3Out[2]!
          let aad := mixHashSpec h1 tau
          match Rfc8439.aeadOpen k (wgNonceSpec 0) aad [] ((resp.drop 44).take 16) with
          | none => none
          | some _ =>
            let kdf2Out := Rfc7693.kdf ck4 [] 2
            some (kdf2Out[0]!, kdf2Out[1]!)

/-- Little-endian byte values for the four bytes of a 32-bit word `v`. This is proof-only
evidence. -/
private structure PutLE4Bytes (b0 b1 b2 b3 : UInt8) (v : UInt64) : Prop where
  /-- byte 0 equals `v % 256` -/
  b0Eq : b0.toNat = v.toNat % 256
  /-- byte 1 equals `(v >>> 8) % 256` -/
  b1Eq : b1.toNat = (v >>> 8).toNat % 256
  /-- byte 2 equals `(v >>> 16) % 256` -/
  b2Eq : b2.toNat = (v >>> 16).toNat % 256
  /-- byte 3 equals `(v >>> 24) % 256` -/
  b3Eq : b3.toNat = (v >>> 24).toNat % 256

/-- Updates four consecutive bytes starting at `pos` in a 256-byte message buffer. -/
private abbrev putLE4Vec (msg : Vector UInt8 256) (pos : Nat) (b0 b1 b2 b3 : UInt8)
    (hpos : pos + 4 ≤ 256) : Vector UInt8 256 :=
  (((msg.set pos b0 (by omega)).set (pos + 1) b1 (by omega)).set (pos + 2) b2 (by omega)).set
    (pos + 3) b3 (by omega)

/-- Postcondition bundle for `putLE4`: the four-byte window holds `le4Spec v` and surrounding
bytes are preserved. This is proof-only evidence. -/
private structure PutLE4Post (msg msg' : Vector UInt8 256) (pos : Nat) (v : UInt64) : Prop where
  /-- bytes `[pos, pos + 4)` encode `le4Spec v` -/
  winEq : ((msg'.toList.drop pos).take 4).map UInt8.toNat = le4Spec v.toNat
  /-- bytes before `pos` are unchanged -/
  preEq : msg'.toList.take pos = msg.toList.take pos
  /-- bytes from `pos + 4` onward are unchanged -/
  sufEq : msg'.toList.drop (pos + 4) = msg.toList.drop (pos + 4)

/-- Writing the four little-endian bytes of `v` at `pos` encodes `le4Spec v` and frames all other
bytes. Proved by `List.ext_getElem` on the window, prefix, and suffix. -/
private theorem putLE4_helper {msg : Vector UInt8 256} {pos : Nat} {b0 b1 b2 b3 : UInt8}
    {v : UInt64} (hpos : pos + 4 ≤ 256) (hb : PutLE4Bytes b0 b1 b2 b3 v) :
    PutLE4Post msg (putLE4Vec msg pos b0 b1 b2 b3 hpos) pos v := by
  refine ⟨?_, ?_, ?_⟩
  · apply List.ext_getElem
    · simp [putLE4Vec, le4Spec]
      omega
    · intro i hi1 hi2
      simp only [List.length_map, List.length_take, List.length_drop, Vector.length_toList] at hi1
      have hi4 : i < 4 := by omega
      simp only [List.getElem_map, List.getElem_take, List.getElem_drop, Vector.getElem_toList,
        le4Spec]
      have h0 := hb.b0Eq
      have h1' : b1.toNat = (v.toNat / 256) % 256 := by
        simpa [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] using hb.b1Eq
      have h2' : b2.toNat = (v.toNat / 65536) % 256 := by
        simpa [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] using hb.b2Eq
      have h3' : b3.toNat = (v.toNat / 16777216) % 256 := by
        simpa [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] using hb.b3Eq
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        simp [putLE4Vec, h0, h1', h2', h3']
  · apply List.ext_getElem (by simp [putLE4Vec])
    intro i hi1 _
    simp only [List.length_take, Vector.length_toList] at hi1
    simp only [List.getElem_take, Vector.getElem_toList, putLE4Vec,
      Vector.getElem_set_ne _ _ (by omega : pos + 3 ≠ i),
      Vector.getElem_set_ne _ _ (by omega : pos + 2 ≠ i),
      Vector.getElem_set_ne _ _ (by omega : pos + 1 ≠ i),
      Vector.getElem_set_ne _ _ (by omega : pos ≠ i)]
  · apply List.ext_getElem (by simp [putLE4Vec])
    intro i hi1 _
    simp only [List.length_drop, Vector.length_toList] at hi1
    simp only [List.getElem_drop, Vector.getElem_toList, putLE4Vec,
      Vector.getElem_set_ne _ _ (by omega : pos + 3 ≠ pos + 4 + i),
      Vector.getElem_set_ne _ _ (by omega : pos + 2 ≠ pos + 4 + i),
      Vector.getElem_set_ne _ _ (by omega : pos + 1 ≠ pos + 4 + i),
      Vector.getElem_set_ne _ _ (by omega : pos ≠ pos + 4 + i)]

-- The four little-endian bytes of the low 32 bits of `v` at `pos` in `msg`.
public mp def putLE4 (msg : &mut Arr UInt8 256) (pos : usize) (v : UInt64) requires
  pos + 4 ≤ 256 ensures
  ((msg'.toList.drop pos).take 4).map UInt8.toNat = le4Spec v ∧
    msg'.toList.take pos = msg.toList.take pos ∧
    msg'.toList.drop (pos + 4) = msg.toList.drop (pos + 4) :
  Unit := do
  msg[pos] := lowByte v
  msg[pos + 1] := lowByte (v >>> 8)
  msg[pos + 2] := lowByte (v >>> 16)
  msg[pos + 3] := lowByte (v >>> 24)

mp prove putLE4 by
  mp_vcgen
  mp_case post =>
    simp only [putLE4.Post, lowByte.Post] at *
    have hp := putLE4_helper (msg := msg) (pos := pos) (by omega)
      ⟨h_lowByte, h_lowByte_2, h_lowByte_3, h_lowByte_4⟩
    exact ⟨hp.winEq, hp.preEq, hp.sufEq⟩
  all_goals
    try
      simp only [putLE4.Pre, lowByte.Pre, UInt64.reduceToNat, Scalar.toNat_u64, Scalar.toNat_usize,
        Scalar.bound_usize, sizeMax] at *
  all_goals try exact True.intro
  all_goals omega

private theorem initHead_entry_helper {msg m1 : Vector UInt8 256} {sender : Nat}
    (htake : m1.toList.take 4 = ((((msg.set 0 1).set 1 0).set 2 0).set 3 0).toList.take 4)
    (hdrop : ((m1.toList.drop 4).take 4).map UInt8.toNat = le4Spec sender) :
    (m1.toList.take 8).map UInt8.toNat = [1, 0, 0, 0] ++ le4Spec sender := by
  have h4 : (m1.toList.take 4).map UInt8.toNat = [1, 0, 0, 0] := by
    rw [htake]
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_map, List.length_take, Vector.length_toList] at hi1
      have hi4 : i < 4 := by omega
      simp only [List.getElem_map, List.getElem_take, Vector.getElem_toList]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> simp
  have hsplit : m1.toList.take 8 = m1.toList.take 4 ++ (m1.toList.drop 4).take 4 := by
    rw [← List.take_add (l := m1.toList) (i := 4) (j := 4)]
  rw [hsplit, List.map_append, h4, hdrop]

private theorem initHead_exit_helper {msg : Vector UInt8 256} {epub : Vector UInt8 32}
    {sender : Nat} (h8 : (msg.toList.take 8).map UInt8.toNat = [1, 0, 0, 0] ++ le4Spec sender)
    (h32 : ∀ j (hj : j < 32), msg[8 + j] = epub[j]) :
    (msg.toList.take 40).map UInt8.toNat =
      [1, 0, 0, 0] ++ le4Spec sender ++ epub.toList.map UInt8.toNat := by
  have hsplit : msg.toList.take 40 = msg.toList.take 8 ++ (msg.toList.drop 8).take 32 := by
    rw [← List.take_add (l := msg.toList) (i := 8) (j := 32)]
  have hrest : (msg.toList.drop 8).take 32 = epub.toList := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_take, List.length_drop, Vector.length_toList] at hi1
      simp only [List.getElem_take, List.getElem_drop, Vector.getElem_toList]
      exact h32 i (by omega)
  rw [hsplit, List.map_append, h8, hrest, List.append_assoc]

-- The start of the initiation: its type, the sender's index `sender` and the public key of the
-- ephemeral private key `eph` in `msg`, and the chaining key `ck` and hash `h` after them, which
-- are still public.
public mp def initHead (peer : &Arr UInt8 32) (eph : &Arr (Secret UInt8) 32) (sender : UInt64)
  (msg : &mut Arr UInt8 256) (ck : &mut Arr UInt8 32) (h : &mut Arr UInt8 32) ensures
  (msg'.toList.take 40).map UInt8.toNat =
      (initHeadSpec (pkOf Rfc7748.x25519) (peer.toList.map UInt8.toNat) (eph.toList.map UInt8.toNat)
          sender).1 ∧
    ck'.toList.map UInt8.toNat =
      (initHeadSpec (pkOf Rfc7748.x25519) (peer.toList.map UInt8.toNat) (eph.toList.map UInt8.toNat)
          sender).2.1 ∧
    h'.toList.map UInt8.toNat =
      (initHeadSpec (pkOf Rfc7748.x25519) (peer.toList.map UInt8.toNat) (eph.toList.map UInt8.toNat)
          sender).2.2 :
  Unit := do
  let mut start : Arr UInt8 32 := .replicate _ 0
  chainStart (&peer) (&mut start) (&mut h)
  let mut epub : Arr UInt8 32 := .replicate _ 0
  publicKey (&eph) (&mut epub)
  msg[0] := 1
  msg[1] := 0
  msg[2] := 0
  msg[3] := 0
  putLE4 (&mut msg) 4 sender
  for i in 0...<32
      invariant pref _ =>
      (msg'.toList.take 8).map UInt8.toNat = [1, 0, 0, 0] ++ le4Spec sender.toNat ∧
        (∀ j (hj : j < 32), j < pref.length → msg'[8 + j] = epub[j]) do
    msg[8 + i] := epub[i]
  kdf1 (&start) (&epub[0...<32]) (&mut ck)
  Blake2s.mixHash (&mut h) (&epub[0...<32])

mp prove initHead by
  mp_vcgen
  mp_case loop_entry =>
    simp only [putLE4.Post] at h_putLE4
    refine ⟨initHead_entry_helper h_putLE4.2.1 h_putLE4.1, fun j _ hj => by simp at hj⟩
  mp_case loop_step =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton] at *
    refine ⟨?_, fun j hj hl => ?_⟩
    · rw [Vector.toList_set, List.take_set_of_le (by omega)]
      exact hinv.1
    · rw [Vector.getElem_set]
      split
      · have h_eq : pref.length = j := by omega
        subst h_eq
        rfl
      · exact hinv.2 j hj (by omega)
  mp_case
    loop_exit =>
    all_goals
      try (
          exfalso
          omega)
    all_goals
      try (
          simp only [sizeMax]
          omega)
    all_goals
      simp only [initHead.Post, initHeadSpec, pkOf, mixHashSpec, chainStart.Post, publicKey.Post,
        kdf1.Post, Blake2s.mixHash.Post, length_range_usize, ite_true, and_self] at *
      rename_i hx_kdf hx_mix
      rw [hx_kdf] at h_kdf1
      rw [hx_mix] at h_mixHash
      refine ⟨(initHead_exit_helper hinv.1 (fun j hj => hinv.2 j hj hj)).trans ?_, ?_, ?_⟩
      · rw [h_publicKey]
      · rw [h_chainStart.1, h_publicKey] at h_kdf1
        rw [← h_kdf1]
        rfl
      · rw [h_mixHash, List.map_append, h_chainStart.2, h_publicKey]
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    try
      simp_all only [initHead.Pre, chainStart.Pre, publicKey.Pre, putLE4.Pre, kdf1.Pre,
        Blake2s.mixHash.Pre, Slice.len, Vector.length_toList, Nat.sub_zero, and_self, ite_true,
        Scalar.toNat_usize, Scalar.bound_usize, sizeMax]
  all_goals try exact True.intro
  all_goals omega

/-- Postcondition bundle for one `sealPart` DH-mix + AEAD-seal + hash-mix step: the spec
produces `(ct, ck's, h's)`, bytes outside `[lo, hi)` of `out` are framed, `[lo, hi)` holds `ct`,
and `ck'` and `h'` match `ck's` and `h's`. This is proof-only evidence. -/
public structure SealPartOk (dhPriv peer plain ck h : List Nat) (out out' : Vector UInt8 256)
    (lo hi : Nat) (ck' h' : Vector UInt8 32) (ct ck's h's : List Nat) : Prop where
  /-- the pure `sealPartSpec` succeeds with `(ct, ck's, h's)` -/
  spec : sealPartSpec Rfc7748.x25519 dhPriv peer plain ck h = some (ct, ck's, h's)
  /-- bytes before `lo` in `out'` are unchanged -/
  prefixEq : out'.toList.take lo = out.toList.take lo
  /-- bytes in `[lo, hi)` of `out'` equal `ct` -/
  ctEq : ((out'.toList.drop lo).take (hi - lo)).map UInt8.toNat = ct
  /-- bytes after `hi` in `out'` are unchanged -/
  suffixEq : out'.toList.drop hi = out.toList.drop hi
  /-- the updated chaining key matches `ck's` -/
  ckEq : ck'.toList.map UInt8.toNat = ck's
  /-- the updated transcript hash matches `h's` -/
  hEq : h'.toList.map UInt8.toNat = h's

/-- Bundles the pure DH, KDF, AEAD-seal, and mixHash facts of one `sealPart` step. This is
proof-only evidence. -/
private structure SealPartStep (dhPriv peer plain ck h : List Nat) (outSlice : List UInt8)
    (ck' k' h' : Vector UInt8 32) : Prop where
  /-- the DH shared secret is non-zero -/
  dhNonZero : isZeroBytes (Rfc7748.x25519 dhPriv peer) = false
  /-- KDF2 produced `(ck', k')` from `(ck, dh)` -/
  kdf2Eq :
    [ck'.toList.map UInt8.toNat, k'.toList.map UInt8.toNat] =
      Rfc7693.kdf ck (Rfc7748.x25519 dhPriv peer) 2
  /-- `outSlice` has length `plain.length + 16` -/
  sliceLen : outSlice.length = plain.length + 16
  /-- sealing `plain` under `(k', 0, h)` wrote `outSlice` -/
  sealEq :
    (outSlice.take (plain.length + 16)).map UInt8.toNat =
      Rfc8439.aeadSeal (k'.toList.map UInt8.toNat) (wgNonceSpec 0) h plain
  /-- mixing `outSlice` into `h` produced `h'` -/
  mixEq : h'.toList.map UInt8.toNat = mixHashSpec h (outSlice.map UInt8.toNat)

private theorem sealPart_step_spec {dhPriv peer plain ck h : List Nat} {outSlice : List UInt8}
    {ck' k' h' : Vector UInt8 32} (step : SealPartStep dhPriv peer plain ck h outSlice ck' k' h') :
    sealPartSpec Rfc7748.x25519 dhPriv peer plain ck h =
      some (outSlice.map UInt8.toNat, ck'.toList.map UInt8.toNat, h'.toList.map UInt8.toNat) := by
  have hlen := step.sliceLen
  have hnz := step.dhNonZero
  have hseal := step.sealEq
  rw [List.take_of_length_le (by omega : outSlice.length ≤ plain.length + 16)] at hseal
  have hkdf_ck :
    ck'.toList.map UInt8.toNat = (Rfc7693.kdf ck (Rfc7748.x25519 dhPriv peer) 2)[0]! := by
    rw [← step.kdf2Eq]
    rfl
  have hkdf_k :
    k'.toList.map UInt8.toNat = (Rfc7693.kdf ck (Rfc7748.x25519 dhPriv peer) 2)[1]! := by
    rw [← step.kdf2Eq]
    rfl
  unfold sealPartSpec
  rw [ite_eq_right_iff.mpr (fun hz => by simp [hz] at hnz)]
  dsimp only
  rw [← hkdf_ck, ← hkdf_k, ← hseal, ← step.mixEq]

-- Mix `dhPriv` and `peer` into `ck` and `k`, seal `plain` into `out[lo...<hi]` and mix into `h`.
public mp def sealPart (dhPriv : &Arr (Secret UInt8) 32) (peer : &Arr UInt8 32) (plain : &[UInt8])
  (out : &mut Arr UInt8 256) (lo hi : usize) (ck : &mut Arr (Secret UInt8) 32)
  (h : &mut Arr UInt8 32) (k : &mut Arr (Secret UInt8) 32) requires
  lo ≤ hi ∧ hi ≤ 256 ∧ plain.len + 16 = hi - lo ensures
  result = true →
    ∃ ct ck's h's,
      SealPartOk (dhPriv.toList.map UInt8.toNat) (peer.toList.map UInt8.toNat)
        (plain.toList.map UInt8.toNat) (ck.toList.map UInt8.toNat) (h.toList.map UInt8.toNat) out
        out' lo hi ck' h' ct ck's h's :
  Bool := do
  if !mixDh (&mut ck) (&mut k) (&dhPriv) (&peer) then
    return false
  if !sealMsg (&k) 0 (&h[0...<32]) plain (&mut out[lo...<hi]) then
    return false
  Blake2s.mixHash (&mut h) (&out[lo...<hi])
  return true

private theorem slice_vec_view {k lo n : Nat} {x : List UInt8} {v : Vector UInt8 k} :
    (if lo = 0 ∧ n = k then x = v.toList else x = List.take n (List.drop lo v.toList)) ↔
      x = List.take n (List.drop lo v.toList) := by
  simpa [Vector.length_toList] using (slice_view_eq (lo := lo) (n := n) (x := x) (l := v.toList))

/-- Post-call facts for `sealPart` after `mixDh`, `sealMsg`, and `mixHash` succeed. This is
proof-only evidence. -/
private structure SealPartPostCtx {lo hi : Nat} (dhPriv peer ck h ck' k' hOut : Vector UInt8 32)
    (plain : Slice UInt8) (out a : Vector UInt8 256) (bLen : Nat) (b : Vector UInt8 bLen) :
    Prop where
  /-- start offset does not exceed end offset -/
  loLe : lo ≤ hi
  /-- end offset lies within the 256-byte buffer -/
  hiLe : hi ≤ 256
  /-- plaintext length plus 16-byte tag fills `hi - lo` -/
  lenEq : plain.toList.length + 16 = hi - lo
  /-- the DH shared secret is non-zero -/
  nz :
    isZeroBytes (Rfc7748.x25519 (dhPriv.toList.map UInt8.toNat) (peer.toList.map UInt8.toNat)) =
      false
  /-- KDF2 produced `(ck', k')` from `(ck, dh)` -/
  kdf :
    [ck'.toList.map UInt8.toNat, k'.toList.map UInt8.toNat] =
      Rfc7693.kdf (ck.toList.map UInt8.toNat)
        (Rfc7748.x25519 (dhPriv.toList.map UInt8.toNat) (peer.toList.map UInt8.toNat)) 2
  /-- `bLen` equals the length of the borrowed output slice -/
  bLenEq : bLen = (List.take (hi - lo) (List.drop lo out.toList)).length
  /-- slice write-back relates `a` to `out` and `b` -/
  writeBack :
    (if lo = 0 ∧ hi - lo = 256 then a.toList = b.toList
    else a.toList = List.take lo out.toList ++ b.toList ++ List.drop (lo + (hi - lo)) out.toList)
  /-- AEAD seal output matches `b` -/
  sealEq :
    (b.toList.take (plain.toList.length + 16)).map UInt8.toNat =
      Rfc8439.aeadSeal (k'.toList.map UInt8.toNat) (wgNonceSpec 0) (h.toList.map UInt8.toNat)
        (plain.toList.map UInt8.toNat)
  /-- `mixHash` mixed the written slice of `a` into `h` to give `hOut` -/
  mixEq :
    hOut.toList.map UInt8.toNat =
      Rfc7693.hash ((h.toList ++ List.take (hi - lo) (List.drop lo a.toList)).map UInt8.toNat)

/-- Combines slice write-back framing with `sealPart_step_spec` to close the success branch of
`sealPart`. Proved using `slice_write_frame` and `sealPart_step_spec`. -/
private theorem sealPart_post_helper {lo hi bLen : Nat}
    {dhPriv peer ck h ck' k' hOut : Vector UInt8 32} {plain : Slice UInt8}
    {out a : Vector UInt8 256} {b : Vector UInt8 bLen}
    (ctx : SealPartPostCtx (lo := lo) (hi := hi) dhPriv peer ck h ck' k' hOut plain out a bLen b) :
    ∃ ct ck's h's,
      SealPartOk (dhPriv.toList.map UInt8.toNat) (peer.toList.map UInt8.toNat)
        (plain.toList.map UInt8.toNat) (ck.toList.map UInt8.toNat) (h.toList.map UInt8.toNat) out a
        lo hi ck' hOut ct ck's h's := by
  have hlo := ctx.loLe
  have hhi := ctx.hiLe
  have hlen := ctx.lenEq
  have h_bvlen : b.toList.length = hi - lo := by
    rw [Vector.length_toList, ctx.bLenEq, List.length_take, List.length_drop, Vector.length_toList]
    omega
  have h_frame :=
    slice_write_frame (out := out) (a := a) (lo := lo) (n := hi - lo) ⟨by omega, h_bvlen⟩
      ctx.writeBack
  have h_suf : a.toList.drop hi = out.toList.drop hi := by
    simpa [h_bvlen, show lo + (hi - lo) = hi by omega] using h_frame.suffixEq
  have h_win := h_frame.windowEq
  rw [h_bvlen] at h_win
  have h_len_b :
    (List.take (hi - lo) (List.drop lo a.toList)).length =
      (plain.toList.map UInt8.toNat).length + 16 := by
    simp only [List.length_take, List.length_drop, Vector.length_toList, List.length_map]
    omega
  have hseal := ctx.sealEq
  rw [← List.length_map (f := UInt8.toNat)] at hseal
  have hseal'' :=
    (congrArg (fun l => (l.take ((plain.toList.map UInt8.toNat).length + 16)).map UInt8.toNat)
          h_win).trans
      hseal
  have h_mix' :
    hOut.toList.map UInt8.toNat =
      mixHashSpec (h.toList.map UInt8.toNat)
        ((List.take (hi - lo) (List.drop lo a.toList)).map UInt8.toNat) := by
    simpa [mixHashSpec, List.map_append] using ctx.mixEq
  have hspec := sealPart_step_spec ⟨ctx.nz, ctx.kdf, h_len_b, hseal'', h_mix'⟩
  exact ⟨_, _, _, ⟨hspec, h_frame.prefixEq, rfl, h_suf, rfl, rfl⟩⟩

mp prove sealPart by
  mp_vcgen
  mp_case post.then =>
    simp only [sealPart.Post]
    intro h_eq
    simp at h_eq
  mp_case post.else.then =>
    simp only [sealPart.Post]
    intro h_eq
    simp at h_eq
  mp_case
    post.else.else =>
    all_goals
      try (
          exfalso
          omega)
    all_goals
      try (
          simp only [sizeMax]
          omega)
    all_goals
      simp only [sealPart.Post, sealPart.Pre, mixDh.Post, sealMsg.Post, Blake2s.mixHash.Post,
        Slice.toList_ofVector, Slice.toList_toVector, Slice.len, slice_vec_view, ite_true, and_self,
        Nat.sub_zero, List.drop_zero] at *
      intro _
      rename_i b ha_slice _ _ h_out hx_h hx_pt hx_out hx_mix _
      have hseal := h_sealMsg (bool_not_bang h_else_2)
      rw [hx_h, hx_pt] at hseal
      simp only [UInt64.toNat_zero] at hseal
      rw [hx_mix] at h_mixHash
      exact
        sealPart_post_helper
          ⟨by omega, by omega, by omega, h_mixDh.1.mp (bool_not_bang h_else),
            h_mixDh.2.1 (bool_not_bang h_else), congrArg List.length hx_out, ha_slice, hseal,
            h_mixHash⟩
  all_goals try clear h_mixDh
  all_goals try clear h_sealMsg
  all_goals
    try
      simp only [sealPart.Pre, sealMsg.Pre, mixDh.Pre, Blake2s.mixHash.Pre, Slice.toList_ofVector,
        Slice.toList_toVector, Slice.len, Vector.length_toList, Nat.zero_add, Nat.sub_zero,
        slice_vec_view, List.drop_zero, and_self, ite_true, sizeMax] at *
  all_goals try simp_all only [Vector.length_toList, List.length_take, List.length_drop]
  all_goals try refine ⟨?_, ?_⟩
  all_goals try refine ⟨?_, ?_⟩
  all_goals try refine ⟨?_, ?_⟩
  all_goals try rfl
  all_goals try exact True.intro
  all_goals
    try (
        exfalso
        simp_all
        done)
  all_goals omega

private theorem initiation_slices {mS2 mFin : Vector UInt8 256} {mac : Vector UInt8 16}
    (hpre : ∀ j (hj : j < 116), mFin[j] = mS2[j])
    (hrest : ∀ j (hj : j < 16), mFin[116 + j] = mac[j] ∧ mFin[132 + j] = 0) :
    (mFin.toList.take initiationLen).map UInt8.toNat =
      (mS2.toList.take 116).map UInt8.toNat ++ mac.toList.map UInt8.toNat ++
        List.replicate 16 0 := by
  have h116 : mFin.toList.take 116 = mS2.toList.take 116 := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_take, Vector.length_toList] at hi
    simpa [List.getElem_take, Vector.getElem_toList] using
      hpre i (Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _))
  have hmac : ((mFin.toList.drop 116).take 16).map UInt8.toNat = mac.toList.map UInt8.toNat := by
    apply congrArg (List.map UInt8.toNat)
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_take, List.length_drop, Vector.length_toList] at hi
    simpa [List.getElem_take, List.getElem_drop, Vector.getElem_toList] using (hrest i (by omega)).1
  have hzero : ((mFin.toList.drop 132).take 16).map UInt8.toNat = List.replicate 16 0 := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_map, List.length_take, List.length_drop, Vector.length_toList] at hi
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop, Vector.getElem_toList,
      List.getElem_replicate, (hrest i (by omega)).2]
    rfl
  have h148 : initiationLen = 132 + 16 := rfl
  have h132 : (132 : Nat) = 116 + 16 := rfl
  rw [h148, List.take_add, h132, List.take_add, List.map_append, List.map_append, h116, hmac, hzero]

private theorem mac1Spec_eq_mac1NatSpec (pub msg : List UInt8) :
    mac1Spec pub msg = mac1NatSpec (pub.map UInt8.toNat) (msg.map UInt8.toNat) :=
  rfl

/-- The three specification outputs that assemble `initMsgSpec` from `initHeadSpec` and both
`sealPartSpec` steps. This is proof-only evidence. -/
private structure InitMsgParts (dh : List Nat → List Nat → List Nat) (pk : List Nat → List Nat)
    (peer pub priv eph ts msg40 ck1 h1 ct1 ck2 h2 ct2 ck3 h3 : List Nat) (sender : Nat) : Prop where
  /-- `initHeadSpec` produces `(msg40, ck1, h1)` -/
  headEq : initHeadSpec pk peer eph sender = (msg40, ck1, h1)
  /-- first `sealPartSpec` produces `(ct1, ck2, h2)` -/
  seal1Eq : sealPartSpec dh eph peer pub ck1 h1 = some (ct1, ck2, h2)
  /-- second `sealPartSpec` produces `(ct2, ck3, h3)` -/
  seal2Eq : sealPartSpec dh priv peer ts ck2 h2 = some (ct2, ck3, h3)

/-- Unfolds `initMsgSpec` when `initHeadSpec` and both `sealPartSpec` calls succeed. Proved by
rewriting `initMsgSpec` with the three part equations. -/
private theorem initMsgSpec_eq {dh : List Nat → List Nat → List Nat} {pk : List Nat → List Nat}
    {peer pub priv eph ts msg40 ck1 h1 ct1 ck2 h2 ct2 ck3 h3 : List Nat} {sender : Nat}
    (h : InitMsgParts dh pk peer pub priv eph ts msg40 ck1 h1 ct1 ck2 h2 ct2 ck3 h3 sender) :
    initMsgSpec dh pk peer pub priv eph sender ts =
      some
        ((msg40 ++ ct1 ++ ct2) ++ mac1NatSpec peer (msg40 ++ ct1 ++ ct2) ++ List.replicate 16 0,
          ck3, h3) := by
  simp only [initMsgSpec, h.headEq, h.seal1Eq, h.seal2Eq]

-- Write the initiation of 148 bytes into `msg` with the sender's index `sender`, the ephemeral
-- private key `eph`, the static private key `priv` and the TAI64N timestamp `ts`, and keep the
-- chaining key in `ckOut` and the hash in `h` for the response. False when a shared secret is
-- zero.
public mp def initiation (keys : &Statics) (priv eph : &Arr (Secret UInt8) 32) (sender : UInt64)
  (ts : &Arr UInt8 12) (ckOut : &mut Arr (Secret UInt8) 32) (h : &mut Arr UInt8 32)
  (msg : &mut Arr UInt8 256) ensures
  result = true →
    ∃ msg148 ck's h's,
      initMsgSpec Rfc7748.x25519 (pkOf Rfc7748.x25519) (keys.peer.toList.map UInt8.toNat)
            (keys.pub.toList.map UInt8.toNat) (priv.toList.map UInt8.toNat)
            (eph.toList.map UInt8.toNat) sender (ts.toList.map UInt8.toNat) =
          some (msg148, ck's, h's) ∧
        (msg'.toList.take initiationLen).map UInt8.toNat = msg148 ∧
        ckOut'.toList.map UInt8.toNat = ck's ∧ h'.toList.map UInt8.toNat = h's :
  Bool := do
  let mut ck0 : Arr UInt8 32 := .replicate _ 0
  initHead (&keys.peer) (&eph) sender (&mut msg) (&mut ck0) (&mut h)
  let mut ck : Arr (Secret UInt8) 32 := .replicate _ 0
  for i in 0...<32
      invariant pref _ => ∀ j (hj : j < 32), j < pref.length → ck'[j] = ck0[j] do
    ck[i] := ck0[i]
  let mut k : Arr (Secret UInt8) 32 := .replicate _ 0
  if
      !sealPart (&eph) (&keys.peer) (&keys.pub[0...<32]) (&mut msg) 40 88 (&mut ck) (&mut h)
          (&mut k) then
    return false
  if
      !sealPart (&priv) (&keys.peer) (&ts[0...<12]) (&mut msg) 88 116 (&mut ck) (&mut h)
          (&mut k) then
    return false
  ckOut := ck
  let mut m : Arr UInt8 16 := .replicate _ 0
  mac1 (&keys.peer) (&msg[0...<116]) (&mut m)
  for i in 0...<16
      invariant pref _ =>
      (∀ j (hj : j < 116), msg'[j] = msg[j]) ∧
        (∀ j (hj : j < 16), j < pref.length → msg'[116 + j] = m[j] ∧ msg'[132 + j] = 0) do
    msg[116 + i] := m[i]
    msg[132 + i] := 0
  return true

/-- Bundles the post-call state and evidence needed to establish `initiation.Post` after both
`sealPart` steps, `mac1`, and the trailing copy loop succeed. This mixes data and proof fields. -/
private structure InitiationPostCtx where
  /-- static public keys -/
  keys : Statics
  /-- initiator static private key -/
  priv : Vector UInt8 32
  /-- initiator ephemeral private key -/
  eph : Vector UInt8 32
  /-- sender index -/
  sender : UInt64
  /-- TAI64N timestamp -/
  ts : Vector UInt8 12
  /-- initial buffer input to `initiation` -/
  m0 : Vector UInt8 256
  /-- buffer after `initHead` -/
  mHead : Vector UInt8 256
  /-- buffer after first `sealPart` -/
  mS1 : Vector UInt8 256
  /-- buffer after second `sealPart` -/
  mS2 : Vector UInt8 256
  /-- final buffer after MAC1/zero loop -/
  mFin : Vector UInt8 256
  /-- initial chaining key input to `initiation` -/
  ckIn : Vector UInt8 32
  /-- initial transcript hash input to `initiation` -/
  hIn : Vector UInt8 32
  /-- chaining key after `initHead` -/
  ck0 : Vector UInt8 32
  /-- transcript hash after `initHead` -/
  h1 : Vector UInt8 32
  /-- chaining key after first `sealPart` -/
  ck2 : Vector UInt8 32
  /-- transcript hash after first `sealPart` -/
  h2 : Vector UInt8 32
  /-- chaining key after second `sealPart` -/
  ck3 : Vector UInt8 32
  /-- transcript hash after second `sealPart` -/
  h3 : Vector UInt8 32
  /-- MAC1 computed over `[0, 116)` of `mS2` -/
  mac : Vector UInt8 16
  /-- `initHead` produced `mHead`, `ck0`, and `h1` -/
  headPost : initHead.Post keys.peer eph sender m0 ck0 hIn () mHead ck0 h1
  /-- first `sealPart` succeeded on `keys.pub` -/
  seal1 :
    ∃ ct1 ck2s h2s,
      SealPartOk (eph.toList.map UInt8.toNat) (keys.peer.toList.map UInt8.toNat)
        (keys.pub.toList.map UInt8.toNat) (ck0.toList.map UInt8.toNat) (h1.toList.map UInt8.toNat)
        mHead mS1 40 88 ck2 h2 ct1 ck2s h2s
  /-- second `sealPart` succeeded on `ts` -/
  seal2 :
    ∃ ct2 ck3s h3s,
      SealPartOk (priv.toList.map UInt8.toNat) (keys.peer.toList.map UInt8.toNat)
        (ts.toList.map UInt8.toNat) (ck2.toList.map UInt8.toNat) (h2.toList.map UInt8.toNat) mS1 mS2
        88 116 ck3 h3 ct2 ck3s h3s
  /-- `mac` equals `mac1Spec` of the first 116 bytes of `mS2` -/
  macEq : mac.toList.map UInt8.toNat = mac1Spec keys.peer.toList (mS2.toList.take 116)
  /-- the trailing loop preserved `[0, 116)` and wrote `mac` and 16 zero bytes -/
  finEq :
    (mFin.toList.take initiationLen).map UInt8.toNat =
      (mS2.toList.take 116).map UInt8.toNat ++ mac.toList.map UInt8.toNat ++ List.replicate 16 0

/-- Assembles `initiation.Post` from the head, two sealed parts, MAC1, and final buffer slices.
Proved by splitting the 116-byte prefix at offsets 40 and 88 and applying `initMsgSpec_eq`. -/
private theorem initiation_post_helper (ctx : InitiationPostCtx) :
    initiation.Post ctx.keys ctx.priv ctx.eph ctx.sender ctx.ts ctx.ckIn ctx.hIn ctx.m0 true ctx.ck3
      ctx.h3 ctx.mFin := by
  intro _
  obtain ⟨ct1, hrest1⟩ := ctx.seal1
  obtain ⟨ck2s, h2s, hs1⟩ := hrest1
  obtain ⟨ct2, hrest2⟩ := ctx.seal2
  obtain ⟨ck3s, h3s, hs2⟩ := hrest2
  have h40 := congrArg (List.take 40) hs2.prefixEq
  simp only [List.take_take, Nat.min_eq_left (by omega : 40 ≤ 88)] at h40
  rw [hs1.prefixEq] at h40
  have h48 := congrArg (List.drop 40) hs2.prefixEq
  simp only [List.drop_take] at h48
  have hhead := ctx.headPost
  have hs1s := hs1.spec
  rw [hhead.2.1, hhead.2.2] at hs1s
  have hs2s := hs2.spec
  rw [hs1.ckEq, hs1.hEq] at hs2s
  have h_head1 := hhead.1
  rcases hih :
    initHeadSpec (pkOf Rfc7748.x25519) (ctx.keys.peer.toList.map UInt8.toNat)
      (ctx.eph.toList.map UInt8.toNat) ctx.sender.toNat with
    ⟨msg40, ck1, h1s⟩
  rw [hih] at hs1s h_head1
  dsimp only at hs1s h_head1
  refine
    ⟨(msg40 ++ ct1 ++ ct2) ++
        mac1NatSpec (ctx.keys.peer.toList.map UInt8.toNat) (msg40 ++ ct1 ++ ct2) ++
        List.replicate 16 0,
      ck3s, h3s, initMsgSpec_eq ⟨hih, hs1s, hs2s⟩, ?_, hs2.ckEq, hs2.hEq⟩
  have h88 : (88 : Nat) = 40 + (88 - 40) := rfl
  have h116 : (116 : Nat) = 88 + (116 - 88) := rfl
  rw [ctx.finEq, ctx.macEq, mac1Spec_eq_mac1NatSpec, h116, List.take_add, h88, List.take_add,
    List.map_append, List.map_append, h40, h48, h_head1, hs1.ctEq, hs2.ctEq]

/-- One iteration of the MAC1 and zero-tail copy loop in `initiation` preserves `[0, 116)` and
extends the MAC1/zero invariant to `k + 1`. Proved by `Vector.getElem_set`. -/
private theorem initiation_mac_step {msg msg' : Vector UInt8 256} {m : Vector UInt8 16} {k : Nat}
    (hk : k < 16)
    (hinv :
      (∀ j (hj : j < 116), msg'[j] = msg[j]) ∧
        ∀ j (hj : j < 16), j < k → msg'[116 + j] = m[j] ∧ msg'[132 + j] = 0) :
    (∀ j (hj : j < 116), ((msg'.set (116 + k) m[k]).set (132 + k) 0)[j] = msg[j]) ∧
      ∀ j (hj : j < 16),
        j < k + 1 →
          ((msg'.set (116 + k) m[k]).set (132 + k) 0)[116 + j] = m[j] ∧
            ((msg'.set (116 + k) m[k]).set (132 + k) 0)[132 + j] = 0 := by
  refine ⟨fun j hj => ?_, fun j hj hl => ?_⟩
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

mp prove initiation by
  mp_vcgen
  mp_case loop_exit.i.then => exact fun h => by simp at h
  mp_case loop_exit.i.else.then => exact fun h => by simp at h
  mp_case loop_entry =>
    all_goals try exact ⟨fun _ _ => rfl, fun _ _ hj => by simp at hj⟩
    all_goals
      exfalso
      simp only [List.length_nil] at *
      omega
  mp_case loop_step =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    all_goals
      try
        simp only [List.length_append, List.length_singleton, Scalar.toNat, Scalar.bound, id,
          sizeMax] at *
    all_goals try omega
    all_goals try exact copy_loop_step (by omega) hinv
    all_goals exact initiation_mac_step (by omega) hinv
  mp_case
    loop_exit.i.else.else =>
    all_goals
      try (
          exfalso
          omega)
    all_goals
      try (
          simp only [sizeMax]
          omega)
    all_goals
      simp only [initHead.Post, sealPart.Post, mac1.Post, length_range_usize, ite_true, and_self,
        Nat.sub_zero, List.drop_zero, Nat.reduceEqDiff, and_false, ite_false] at *
      have hck_eq : ck' = _ :=
        Vector.ext fun j hj => ‹∀ j (hj : j < 32), j < 32 → ck'[j] = _› j hj hj
      have hs1 := h_sealPart (bool_not_bang h_else)
      have hs2 := h_sealPart_2 (bool_not_bang h_else_2)
      rw [hck_eq, ‹Slice.toList _ = Vector.toList keys.pub›] at hs1
      rw [‹Slice.toList _ = ts.toList›] at hs2
      rw [‹Slice.toList _ = List.take 116 _›] at h_mac1
      exact
        initiation_post_helper
          { keys := keys, priv := priv, eph := eph, sender := sender, ts := ts, m0 := msg,
            mHead := _, mS1 := _, mS2 := _, mFin := msg', ckIn := ckOut, hIn := h, ck0 := _,
            h1 := _, ck2 := _, h2 := _, ck3 := _, h3 := _, mac := _, headPost := h_initHead,
            seal1 := hs1, seal2 := hs2, macEq := h_mac1,
            finEq := initiation_slices hinv.1 fun j hj => hinv.2 j hj hj }
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try clear h_initHead h_sealPart h_sealPart_2 h_mac1
  all_goals
    try
      simp only [initiation.Pre, sealPart.Pre, mac1.Pre, Slice.len, Nat.zero_add, Nat.sub_zero,
        Vector.length_toList, slice_view_zero, List.drop_zero, true_and, ite_true, Nat.reduceEqDiff,
        and_false, ite_false, Scalar.toNat, Scalar.bound, id, sizeMax, List.length_take] at *
  all_goals try exact True.intro
  all_goals try omega
  all_goals simp_all only [List.length_take, Vector.length_toList]
  all_goals try exact True.intro
  all_goals try decide
  all_goals omega

-- Open the empty message `tag` of the response under `k` with the additional data that is the
-- hash `h` with `τ` mixed into it: whether its tag holds. The hash is released, since the
-- responder computes it from the same values and it is only additional data, and the empty
-- plaintext is written into a slice of a local array, which only a function that releases may lend.
public mp def openEmpty (h : &Arr UInt8 32) (tau : &Arr (Secret UInt8) 32)
  (k : &Arr (Secret UInt8) 32) (tag : &[UInt8]) requires tag.len = 16 ensures
  result = true ↔
    (Rfc8439.aeadOpen (k.toList.map UInt8.toNat) (wgNonceSpec 0)
        (mixHashSpec (h.toList.map UInt8.toNat) (tau.toList.map UInt8.toNat)) []
        (tag.toList.map UInt8.toNat)).isSome :
  Bool := do
  let mut mixed : Arr (Secret UInt8) 32 := .replicate _ 0
  for i in 0...<32
      invariant pref _ => ∀ j (hj : j < 32), j < pref.length → mixed'[j] = h[j] do
    mixed[i] := h[i]
  Blake2s.mixHash (&mut mixed) (&tau[0...<32])
  let mut aad : Arr UInt8 32 := .replicate _ 0
  for i in 0...<32
      invariant pref _ => ∀ j (hj : j < 32), j < pref.length → aad'[j] = mixed[j] do
    aad[i] := declassify mixed[i]
  let mut none : Arr (Secret UInt8) 1 := #v[0]
  if openMsg (&k) 0 (&aad[0...<32]) (&tag[0...<0]) tag (&mut none[0...<0]) then
    return true
  else
    return false

/-- Evidence that `openEmpty` copied `h` into `mixed'`, mixed `tau` into `mixed2`, and released
`mixed2` into `aad'`. This is proof-only evidence. -/
private structure OpenEmptyCopy (h tau mixed' mixed2 aad' : Vector UInt8 32) : Prop where
  /-- `mixed'` is a byte-for-byte copy of `h` -/
  mixedEq : ∀ j (hj : j < 32), j < 32 → mixed'[j] = h[j]
  /-- `aad'` is a byte-for-byte copy of `mixed2` -/
  aadEq : ∀ j (hj : j < 32), j < 32 → aad'[j] = mixed2[j]
  /-- `mixed2` equals the BLAKE2s hash of `mixed' ++ tau` -/
  hashEq :
    mixed2.toList.map UInt8.toNat = Rfc7693.hash ((mixed'.toList ++ tau.toList).map UInt8.toNat)

/-- Rewrites the `openMsg` verdict of `openEmpty` in terms of `mixHashSpec h tau`. Proved by
extensionality on `mixed'` and `aad'`. -/
private theorem openEmpty_iff {h tau k mixed' mixed2 aad' : Vector UInt8 32} {tag : Slice UInt8}
    {ok : Bool} (hcopy : OpenEmptyCopy h tau mixed' mixed2 aad')
    (hopen :
      ok = true ↔
        (Rfc8439.aeadOpen (k.toList.map UInt8.toNat) (wgNonceSpec (UInt64.toNat 0))
              (aad'.toList.map UInt8.toNat) [] (tag.toList.map UInt8.toNat)).isSome =
          true) :
    ok = true ↔
      (Rfc8439.aeadOpen (k.toList.map UInt8.toNat) (wgNonceSpec 0)
            (mixHashSpec (h.toList.map UInt8.toNat) (tau.toList.map UInt8.toNat)) []
            (tag.toList.map UInt8.toNat)).isSome =
        true := by
  have ha : aad' = mixed2 := Vector.ext fun j hj => hcopy.aadEq j hj hj
  have hm : mixed' = h := Vector.ext fun j hj => hcopy.mixedEq j hj hj
  rw [ha, hcopy.hashEq, hm, List.map_append] at hopen
  simpa [mixHashSpec] using hopen

mp prove openEmpty by
  mp_vcgen
  mp_case
    loop_entry =>
    all_goals
      try
        exact fun _ _ hj =>
          (by
            simp only [List.length_nil] at hj
            omega)
    all_goals
      exfalso
      simp only [List.length_nil] at *
      omega
  mp_case loop_step =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simpa [List.length_append, List.length_singleton] using copy_loop_step (by omega) hinv
  mp_case
    pre.Millipede.Lib.Crypto.Blake2s.mixHash =>
    simp only [Blake2s.mixHash.Pre, Slice.len] at *
    rw [‹x.toList = _›]
    simp
  mp_case loop_exit.i.then
    loop_exit.i.else =>
    have h_tag16 : tag.toList.length = 16 := by simpa [openEmpty.Pre, Slice.len] using h_pre
    simp only [openEmpty.Post, openMsg.Post, Blake2s.mixHash.Post, h_tag16, Nat.reduceEqDiff,
      ite_true, ite_false, and_self, true_and, Nat.add_zero, Nat.sub_zero, List.drop_zero,
      List.take_zero, length_range_usize] at *
    rename_i hx_aad hx_pt hx_tag hx_out _ha_eq
    have hx_tau : _ = tau.toList := ‹_ = tau.toList›
    rw [hx_aad, hx_pt, hx_tag, hx_out] at h_openMsg
    rw [hx_tau] at h_mixHash
    have hiff :=
      openEmpty_iff ⟨‹_›, hinv, h_mixHash⟩ (by simpa [Slice.toList_toVector] using h_openMsg.1)
    all_goals try exact ⟨fun _ => hiff.mp h_then, fun _ => trivial⟩
    all_goals exact ⟨fun h => by simp at h, fun h => absurd (hiff.mpr h) h_else⟩
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    try have h_tag16 : tag.toList.length = 16 := by simpa [openEmpty.Pre, Slice.len] using h_pre
    try have h_0_16 : (0 : Nat) ≠ 16 := by decide
    try have := tag.bounded
    try
      simp only [openEmpty.Pre, openMsg.Pre, Slice.toList_ofVector, Slice.toList_toVector,
        Slice.len, Vector.length_toList, Nat.add_zero, Nat.zero_add, Nat.sub_zero, Nat.reduceEqDiff,
        List.drop_zero, List.take_zero, true_and, and_self, ite_true, ite_false, Nat.zero_le,
        not_true, sizeMax] at *
    try simp_all only [Vector.length_toList, List.length_nil, ite_false]
  all_goals try refine ⟨?_, ?_⟩
  all_goals try refine ⟨?_, ?_⟩
  all_goals try refine ⟨?_, ?_⟩
  all_goals try rfl
  all_goals try exact True.intro
  all_goals try omega

-- Mix the shared secret of `priv` and `pub` into the chaining key `ck`: false, with `ck` as it
-- was, when it is zero.
public mp def mixDh1 (ck : &mut Arr (Secret UInt8) 32) (priv : &Arr (Secret UInt8) 32)
  (pub : &Arr UInt8 32) ensures
  (result = true ↔
      isZeroBytes (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (pub.toList.map UInt8.toNat)) =
        false) ∧
    (result = true →
      ck'.toList.map UInt8.toNat =
        (Rfc7693.kdf (ck.toList.map UInt8.toNat)
            (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (pub.toList.map UInt8.toNat)) 1).head!) ∧
    (result = false → ck' = ck) :
  Bool := do
  let mut dh : Arr (Secret UInt8) 32 := .replicate _ 0
  x25519 (&mut dh) (&priv) (&pub)
  if isZero (&dh) then
    return false
  let prev : Arr (Secret UInt8) 32 := ck
  kdf1 (&prev) (&dh[0...<32]) (&mut ck)
  return true

private theorem mixDh1_then_step {ck priv pub dh : Vector UInt8 32}
    (hx :
      dh.toList.map UInt8.toNat =
        Rfc7748.x25519 (priv.toList.map UInt8.toNat) (pub.toList.map UInt8.toNat))
    (hz : ∀ i (hi : i < 32), dh[i] = 0) : mixDh1.Post ck priv pub false ck := by
  have htrue :
    isZeroBytes (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (pub.toList.map UInt8.toNat)) =
      true := by
    rw [← hx]
    exact isZero_bytes_true hz
  exact ⟨by simp [htrue], fun h => by simp at h, fun _ => rfl⟩

private theorem mixDh1_else_step {ck priv pub dh ck' : Vector UInt8 32}
    (hx :
      dh.toList.map UInt8.toNat =
        Rfc7748.x25519 (priv.toList.map UInt8.toNat) (pub.toList.map UInt8.toNat))
    (hnz : ∃ i, ∃ (hi : i < 32), ¬dh[i] = 0)
    (hkdf :
      [ck'.toList.map UInt8.toNat] =
        Rfc7693.kdf (ck.toList.map UInt8.toNat) (dh.toList.map UInt8.toNat) 1) :
    mixDh1.Post ck priv pub true ck' := by
  have hfalse :
    isZeroBytes (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (pub.toList.map UInt8.toNat)) =
      false := by
    rw [← hx]
    exact isZero_bytes_false hnz
  refine ⟨by simp [hfalse], fun _ => ?_, fun h => by simp at h⟩
  rw [← hx, ← hkdf]
  rfl

mp prove mixDh1 by
  mp_vcgen
  mp_case post.then =>
    simp only [x25519.Post, isZero.Post] at h_x25519 h_isZero
    exact
      mixDh1_then_step h_x25519 fun i hi => by
        have h2 := (decide_eq_true_eq.mp (h_isZero.symm.trans h_then)) i hi
        rwa [getElem!_pos _ i hi] at h2
  mp_case
    post.else =>
    all_goals
      try (
          exfalso
          omega)
    all_goals
      try (
          simp only [sizeMax]
          omega)
    all_goals
      simp only [x25519.Post, isZero.Post, kdf1.Post, Nat.sub_zero] at *
      refine mixDh1_else_step h_x25519 ?_ ?_
      · have h2 := decide_eq_false_iff_not.mp (h_isZero.symm.trans (Bool.eq_false_iff.mpr h_else))
        exact
          Classical.byContradiction fun h_none =>
            h2 fun i hi => by
              rw [getElem!_pos _ i hi]
              exact Classical.byContradiction fun hne => h_none ⟨i, hi, hne⟩
      · rw [‹x.toList = _›] at h_kdf1
        exact h_kdf1
  all_goals try simp only [mixDh1.Pre, x25519.Pre, isZero.Pre, kdf1.Pre, Slice.len] at *
  all_goals
    try (
        rw [‹x.toList = _›]
        simp)
  all_goals try exact True.intro
  all_goals try decide
  all_goals omega

private theorem consume_mac_helper {resp : List UInt8} {mac : Vector UInt8 16}
    (hlen : resp.length = responseLen) (hsame : ∀ j (hj : j < 16), mac[j] = resp[60 + j]!) :
    ((resp.map UInt8.toNat).drop 60).take 16 = mac.toList.map UInt8.toNat := by
  rw [← List.map_drop, ← List.map_take]
  exact
    congrArg (List.map UInt8.toNat) (vec_toList_of_copy (by simp [hlen, responseLen]) hsame).symm

private theorem consume_mac_ne_helper {resp : List UInt8} {mac : Vector UInt8 16}
    (hlen : resp.length = responseLen) (hne : ∃ j, ∃ (hj : j < 16), mac[j] ≠ resp[60 + j]!) :
    ((resp.map UInt8.toNat).drop 60).take 16 ≠ mac.toList.map UInt8.toNat := by
  intro heq
  rcases hne with ⟨j, hj, hne⟩
  have hget :
    (((resp.map UInt8.toNat).drop 60).take 16)[j]! = (mac.toList.map UInt8.toNat)[j]! := by rw [heq]
  have hlt : 60 + j < resp.length := by
    rw [hlen]
    simp [responseLen]
    omega
  have hlen1 : j < (((resp.map UInt8.toNat).drop 60).take 16).length := by
    simp [List.length_take, List.length_drop, List.length_map, hlen, responseLen]
    omega
  have hlen2 : j < (mac.toList.map UInt8.toNat).length := by
    simp [List.length_map, Vector.length_toList]
    omega
  rw [getElem!_pos _ j hlen1, getElem!_pos _ j hlen2] at hget
  simp only [List.getElem_take, List.getElem_drop, List.getElem_map, Vector.getElem_toList] at hget
  rw [getElem!_pos _ (60 + j) hlt] at hne
  exact hne (UInt8.toNat_inj.mp (by simpa using hget.symm))

private theorem consume_epr_helper {resp : List UInt8} {epr : Vector UInt8 32}
    (hlen : resp.length = responseLen) (hepr : ∀ i (hi : i < 32), epr[i] = resp[12 + i]!) :
    epr.toList.map UInt8.toNat = ((resp.map UInt8.toNat).drop 12).take 32 := by
  rw [← List.map_drop, ← List.map_take]
  exact congrArg (List.map UInt8.toNat) (vec_toList_of_copy (by simp [hlen, responseLen]) hepr)

/-- Inputs to `consumeRespSpec` bundled for step-wise unfolding. This is data. -/
private structure ConsumeCtx where
  /-- initiator static public key bytes -/
  pub : List Nat
  /-- initiator static private key bytes -/
  priv : List Nat
  /-- pre-shared key bytes -/
  psk : List Nat
  /-- initiator ephemeral private key bytes -/
  eph : List Nat
  /-- chaining key after initiation -/
  ck0 : List Nat
  /-- transcript hash after initiation -/
  h0 : List Nat
  /-- 92-byte response message bytes -/
  resp : List Nat

/-- Verified prefix of `consumeRespSpec` through ephemeral KDF1 mixing. This is proof-only
evidence. -/
private structure ConsumePre (c : ConsumeCtx) (epr h1 ck1 : List Nat) : Prop where
  /-- response length equals `responseLen` -/
  lenOk : c.resp.length = responseLen
  /-- MAC1 matches the first 60 bytes of the response -/
  macOk : (c.resp.drop 60).take 16 = mac1NatSpec c.pub (c.resp.take 60)
  /-- `epr` equals bytes `[12, 44)` of the response -/
  eprEq : epr = (c.resp.drop 12).take 32
  /-- `h1` equals `mixHashSpec h0 epr` -/
  h1Eq : h1 = mixHashSpec c.h0 epr
  /-- `ck1` equals `(kdf ck0 epr 1).head!` -/
  ck1Eq : ck1 = (Rfc7693.kdf c.ck0 epr 1).head!

/-- Verified DH1 and DH2 steps after `ConsumePre`. This is proof-only evidence. -/
private structure ConsumeDh (c : ConsumeCtx) (epr ck1 ck2 ck3 : List Nat) : Prop where
  /-- first DH shared secret `(eph, epr)` is non-zero -/
  nz1 : isZeroBytes (Rfc7748.x25519 c.eph epr) = false
  /-- `ck2` equals `(kdf ck1 (dh eph epr) 1).head!` -/
  ck2Eq : ck2 = (Rfc7693.kdf ck1 (Rfc7748.x25519 c.eph epr) 1).head!
  /-- second DH shared secret `(priv, epr)` is non-zero -/
  nz2 : isZeroBytes (Rfc7748.x25519 c.priv epr) = false
  /-- `ck3` equals `(kdf ck2 (dh priv epr) 1).head!` -/
  ck3Eq : ck3 = (Rfc7693.kdf ck2 (Rfc7748.x25519 c.priv epr) 1).head!

private theorem consume_false_mac_helper {c : ConsumeCtx} (hlen : c.resp.length = responseLen)
    (hmac_ne : (c.resp.drop 60).take 16 ≠ mac1NatSpec c.pub (c.resp.take 60)) :
    consumeRespSpec Rfc7748.x25519 c.pub c.priv c.psk c.eph c.ck0 c.h0 c.resp = none := by
  unfold consumeRespSpec
  rw [ite_eq_right_iff.mpr (fun h => absurd hlen h)]
  dsimp only
  rw [ite_eq_left_iff.mpr (fun h => absurd hmac_ne h)]

private theorem consume_false_nz1_helper {c : ConsumeCtx} {epr h1 ck1 : List Nat}
    (pre : ConsumePre c epr h1 ck1) (hz1 : isZeroBytes (Rfc7748.x25519 c.eph epr) = true) :
    consumeRespSpec Rfc7748.x25519 c.pub c.priv c.psk c.eph c.ck0 c.h0 c.resp = none := by
  unfold consumeRespSpec
  rw [ite_eq_right_iff.mpr (fun h => absurd pre.lenOk h),
    ite_eq_right_iff.mpr (fun h => absurd pre.macOk h)]
  dsimp only
  rw [← pre.eprEq, ← pre.ck1Eq, ite_eq_left_iff.mpr (fun h => absurd hz1 h)]

private theorem consume_false_nz2_helper {c : ConsumeCtx} {epr h1 ck1 ck2 : List Nat}
    (pre : ConsumePre c epr h1 ck1)
    (hdh1 :
      isZeroBytes (Rfc7748.x25519 c.eph epr) = false ∧
        ck2 = (Rfc7693.kdf ck1 (Rfc7748.x25519 c.eph epr) 1).head!)
    (hz2 : isZeroBytes (Rfc7748.x25519 c.priv epr) = true) :
    consumeRespSpec Rfc7748.x25519 c.pub c.priv c.psk c.eph c.ck0 c.h0 c.resp = none := by
  unfold consumeRespSpec
  rw [ite_eq_right_iff.mpr (fun h => absurd pre.lenOk h),
    ite_eq_right_iff.mpr (fun h => absurd pre.macOk h)]
  dsimp only
  rw [← pre.eprEq, ← pre.ck1Eq, ite_eq_right_iff.mpr (fun h => by simp [hdh1.1] at h)]
  rw [← hdh1.2, ite_eq_left_iff.mpr (fun h => absurd hz2 h)]

private theorem consume_after_kdf3 {c : ConsumeCtx} {epr h1 ck1 ck2 ck3 ck4 tau k : List Nat}
    (pre : ConsumePre c epr h1 ck1) (dh : ConsumeDh c epr ck1 ck2 ck3)
    (hkdf3 : [ck4, tau, k] = Rfc7693.kdf ck3 c.psk 3) :
    consumeRespSpec Rfc7748.x25519 c.pub c.priv c.psk c.eph c.ck0 c.h0 c.resp =
      match
        Rfc8439.aeadOpen k (wgNonceSpec 0) (mixHashSpec h1 tau) [] ((c.resp.drop 44).take 16) with
      | none => none
      | some _ => some ((Rfc7693.kdf ck4 [] 2)[0]!, (Rfc7693.kdf ck4 [] 2)[1]!) := by
  unfold consumeRespSpec
  rw [ite_eq_right_iff.mpr (fun h => absurd pre.lenOk h),
    ite_eq_right_iff.mpr (fun h => absurd pre.macOk h)]
  dsimp only
  rw [← pre.eprEq, ← pre.h1Eq, ← pre.ck1Eq, ite_eq_right_iff.mpr (fun h => by simp [dh.nz1] at h)]
  rw [← dh.ck2Eq, ite_eq_right_iff.mpr (fun h => by simp [dh.nz2] at h), ← dh.ck3Eq]
  have h4 : (Rfc7693.kdf ck3 c.psk 3)[0]! = ck4 := by
    rw [← hkdf3]
    rfl
  have h5 : (Rfc7693.kdf ck3 c.psk 3)[1]! = tau := by
    rw [← hkdf3]
    rfl
  have h6 : (Rfc7693.kdf ck3 c.psk 3)[2]! = k := by
    rw [← hkdf3]
    rfl
  rw [h4, h5, h6]

/-- Loop-step hypotheses for the MAC1 comparison loop in `consume`. This is proof-only evidence. -/
private structure ConsumeSameStep (resp : Slice UInt8) (mac : Vector UInt8 16) (pref : List Nat)
    (i : Nat) : Prop where
  /-- the loop index equals the prefix length -/
  idxEq : i = pref.length
  /-- the loop index is below 16 -/
  idxLt : i < 16
  /-- the response has length `responseLen` -/
  lenOk : resp.len = responseLen
  /-- byte `i` of `mac` matches byte `60 + i` of `resp` -/
  byteEq : mac[i]! = resp.toVector[0 + (60 + i)]!

/-- Extends the MAC1 byte-equality invariant across one matching iteration. Proved by case split
on `j < pref.length` versus `j = pref.length`. -/
private theorem consume_same_step {resp : Slice UInt8} {mac : Vector UInt8 16} {pref : List Nat}
    {i : Nat} (hstep : ConsumeSameStep resp mac pref i) :
    (∀ j (hj : j < 16), j < pref.length → mac[j] = resp.toList[60 + j]!) ↔
      (∀ j (hj : j < 16), j < (pref ++ [i]).length → mac[j] = resp.toList[60 + j]!) := by
  have hi_eq := hstep.idxEq
  have hi := hstep.idxLt
  have h_len := hstep.lenOk
  have h_eq := hstep.byteEq
  simp only [List.length_append, List.length_singleton]
  simp only [Nat.zero_add] at h_eq
  constructor
  · intro hall j hj hlt
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | rfl
    · exact hall j hj hlt'
    · subst hi_eq
      have h_lt : 60 + pref.length < resp.toList.length := by
        simp [Slice.len, responseLen] at h_len
        omega
      rw [getElem!_pos resp.toList (60 + pref.length) h_lt]
      rw [getElem!_pos mac pref.length hi,
        getElem!_pos resp.toVector (60 + pref.length) (by omega)] at h_eq
      simp only [← Slice.toList_toVector, Vector.getElem_toList]
      exact h_eq
  · intro hall j hj hlt
    exact hall j hj (by omega)

-- Check the response `resp` of 92 bytes to the initiation that left the chaining key `ck0` and the
-- hash `h0`, made with the static private key `priv` and the ephemeral private key `eph`, with
-- the pre-shared key `psk`, and keep the keys of the transport in `send` and `recv`: false, with
-- both as they were, when its MAC, a shared secret or its empty sealed message is wrong.
public mp def consume (keys : &Statics) (priv psk eph ck0 : &Arr (Secret UInt8) 32)
  (h0 : &Arr UInt8 32) (resp : &[UInt8]) (send recv : &mut Arr (Secret UInt8) 32) ensures
  (result = true ↔
      (consumeRespSpec Rfc7748.x25519 (keys.pub.toList.map UInt8.toNat)
          (priv.toList.map UInt8.toNat) (psk.toList.map UInt8.toNat) (eph.toList.map UInt8.toNat)
          (ck0.toList.map UInt8.toNat) (h0.toList.map UInt8.toNat)
          (resp.toList.map UInt8.toNat)).isSome) ∧
    (result = true →
      consumeRespSpec Rfc7748.x25519 (keys.pub.toList.map UInt8.toNat) (priv.toList.map UInt8.toNat)
          (psk.toList.map UInt8.toNat) (eph.toList.map UInt8.toNat) (ck0.toList.map UInt8.toNat)
          (h0.toList.map UInt8.toNat) (resp.toList.map UInt8.toNat) =
        some (send'.toList.map UInt8.toNat, recv'.toList.map UInt8.toNat)) ∧
    (result = false → send' = send ∧ recv' = recv) :
  Bool := do
  if resp.len != responseLen then
    return false
  let mut mac : Arr UInt8 16 := .replicate _ 0
  mac1 (&keys.pub) (&resp[0...<60]) (&mut mac)
  let mut same := true
  for i in 0...<16
      invariant pref _ =>
      same' = true ↔ ∀ j (hj : j < 16), j < pref.length → mac[j] = resp.toList[60 + j]! do
    if mac[i] != resp[60 + i] then
      same := false
  if !same then
    return false
  let mut epr : Arr UInt8 32 := .replicate _ 0
  for i in 0...<32
      invariant pref _ => ∀ j (hj : j < 32), j < pref.length → epr'[j] = resp.toList[12 + j]! do
    epr[i] := resp[12 + i]
  let mut h : Arr UInt8 32 := h0
  Blake2s.mixHash (&mut h) (&epr[0...<32])
  let mut ck : Arr (Secret UInt8) 32 := ck0
  kdf1 (&ck0) (&epr[0...<32]) (&mut ck)
  if !mixDh1 (&mut ck) (&eph) (&epr) then
    return false
  if !mixDh1 (&mut ck) (&priv) (&epr) then
    return false
  let mut tau : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut k : Arr (Secret UInt8) 32 := .replicate _ 0
  let last : Arr (Secret UInt8) 32 := ck
  kdf3 (&last) (&psk[0...<32]) (&mut ck) (&mut tau) (&mut k)
  if !openEmpty (&h) (&tau) (&k) (&resp[44...<60]) then
    return false
  let none : Arr UInt8 1 := #v[0]
  let mut ks : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut kr : Arr (Secret UInt8) 32 := .replicate _ 0
  kdf2 (&ck) (&none[0...<0]) (&mut ks) (&mut kr)
  send := ks
  recv := kr
  return true

/-- Loop-index bounds for copying bytes `[12, 44)` of `resp` into `epr`. This is proof-only
evidence. -/
private structure ConsumeEprBounds (resp : Slice UInt8) (pref : List Nat) (i : Nat) : Prop where
  /-- loop index equals prefix length -/
  idxEq : i = pref.length
  /-- loop index is below 32 -/
  idxLt : i < 32
  /-- `12 + i` lies inside `resp.toList` -/
  listLt : 12 + i < resp.toList.length
  /-- `0 + (12 + i)` lies inside `resp.len` -/
  lenLt : 0 + (12 + i) < resp.len

/-- Loop invariant asserting the first `n` bytes of `epr` match bytes `[12, 12 + n)` of `resp`. -/
private def EprCopyInv (resp : Slice UInt8) (epr : Vector UInt8 32) (n : Nat) : Prop :=
  ∀ (j : Nat) (_ : j < 32), j < n → epr[j] = resp.toList[12 + j]!

/-- Extends the ephemeral-key copy invariant by one byte. Proved by `Vector.getElem_set` and
`getElem!_pos`. -/
private theorem consume_epr_step_helper {resp : Slice UInt8} {epr' : Vector UInt8 32}
    {pref : List Nat} {i : Nat} (hb : ConsumeEprBounds resp pref i)
    (hinv : EprCopyInv resp epr' pref.length) :
    EprCopyInv resp (epr'.set i (resp.toVector[0 + (12 + i)]'hb.lenLt) hb.idxLt)
      (pref ++ [i]).length := by
  intro j hj hl
  have hi_eq := hb.idxEq
  have h_lt := hb.listLt
  simp only [List.length_append, List.length_singleton] at hl
  rw [Vector.getElem_set]
  split
  · rename_i hij
    rw [← hij, getElem!_pos resp.toList (12 + i) h_lt]
    simp only [Nat.zero_add, ← Slice.toList_toVector, Vector.getElem_toList]
  · exact hinv j hj (by omega)

/-- Evidence that MAC1 computed over `resp[0..60)` matches bytes `[60, 76)` of `resp`. This mixes
data and proof fields. -/
private structure ConsumeMacSlice (resp : Slice UInt8) (pub : Vector UInt8 32) where
  /-- the 60-byte prefix slice of `resp` -/
  xMac : Slice UInt8
  /-- computed 16-byte MAC1 -/
  mac : Vector UInt8 16
  /-- boolean result of the MAC1 comparison loop -/
  ok : Bool
  /-- response has length `responseLen` -/
  lenOk : resp.toList.length = responseLen
  /-- `xMac` is the 60-byte prefix slice of `resp` -/
  sliceEq :
    if True ∧ 60 = resp.toList.length then xMac.toList = resp.toList
    else xMac.toList = List.take 60 (List.drop (0 + 0) resp.toList)
  /-- `mac` equals the BLAKE2s MAC1 of `xMac` under `pub` -/
  macEq :
    mac.toList.map UInt8.toNat =
      Rfc7693.mac (labelKeySpec ("mac1----".toList.map Char.toNat) pub.toList)
        (xMac.toList.map UInt8.toNat)
  /-- `ok` reflects bytewise equality of `mac` with `resp[60..76)` -/
  sameIff : ok = true ↔ ∀ j (hj : j < 16), j < 16 → mac[j] = resp.toList[60 + j]!
  /-- the `!ok` guard was not taken -/
  okNotFalse : ¬(!ok) = true

/-- Derives the specification MAC1 equality from a passing `ConsumeMacSlice` bundle. Proved by
rewriting the 60-byte slice and invoking `consume_mac_helper`. -/
private theorem consume_mac_eq_of_slice {resp : Slice UInt8} {pub : Vector UInt8 32}
    (hcond : ConsumeMacSlice resp pub) :
    ((resp.toList.map UInt8.toNat).drop 60).take 16 =
      mac1NatSpec (pub.toList.map UInt8.toNat) ((resp.toList.map UInt8.toNat).take 60) := by
  have hlen := hcond.lenOk
  have hx := hcond.sliceEq
  rw [hlen] at hx
  simp only [responseLen, Nat.reduceEqDiff, and_false, ite_false, Nat.add_zero,
    List.drop_zero] at hx
  have h1 :=
    consume_mac_helper hlen fun j hj => hcond.sameIff.mp (bool_not_bang hcond.okNotFalse) j hj hj
  rw [hcond.macEq, hx] at h1
  simpa [mac1NatSpec, labelKeySpec, List.map_take, List.map_drop] using h1

private abbrev mkConsumeCtx (pub priv psk eph ck0 h0 : Vector UInt8 32) (resp : Slice UInt8) :
    ConsumeCtx :=
  ⟨pub.toList.map UInt8.toNat, priv.toList.map UInt8.toNat, psk.toList.map UInt8.toNat,
    eph.toList.map UInt8.toNat, ck0.toList.map UInt8.toNat, h0.toList.map UInt8.toNat,
    resp.toList.map UInt8.toNat⟩

/-- Input arguments to `consume` bundled for post-branch helper lemmas. This is data. -/
private structure ConsumeArgs where
  /-- static public keys -/
  keys : Statics
  /-- initiator static private key -/
  priv : Vector UInt8 32
  /-- pre-shared key -/
  psk : Vector UInt8 32
  /-- initiator ephemeral private key -/
  eph : Vector UInt8 32
  /-- chaining key after initiation -/
  ck0 : Vector UInt8 32
  /-- transcript hash after initiation -/
  h0 : Vector UInt8 32
  /-- incoming response slice -/
  resp : Slice UInt8
  /-- prior send-key buffer -/
  send : Vector UInt8 32
  /-- prior receive-key buffer -/
  recv : Vector UInt8 32

/-- Converts `ConsumeArgs` to its pure `ConsumeCtx`. -/
private abbrev ConsumeArgs.toCtx (a : ConsumeArgs) : ConsumeCtx :=
  mkConsumeCtx a.keys.pub a.priv a.psk a.eph a.ck0 a.h0 a.resp

/-- Hypotheses for the MAC1-rejection branch of `consume`. This is proof-only evidence. -/
private structure ConsumeMacFail (a : ConsumeArgs) (xMac : Slice UInt8) (mac : Vector UInt8 16)
    (same : Bool) : Prop where
  /-- response has length `responseLen` -/
  lenOk : a.resp.toList.length = responseLen
  /-- `xMac` is the 60-byte prefix of `resp` -/
  sliceEq : xMac.toList = List.take 60 a.resp.toList
  /-- `mac` equals `mac1Spec` of `xMac` under `keys.pub` -/
  macEq : mac.toList.map UInt8.toNat = mac1Spec a.keys.pub.toList xMac.toList
  /-- `same` reflects bytewise equality of `mac` with `resp[60..76)` -/
  sameIff : same = true ↔ ∀ j (hj : j < 16), j < 16 → mac[j] = a.resp.toList[60 + j]!
  /-- the `!same` branch was taken -/
  notSame : (!same) = true

/-- Closes the MAC1-rejection branch of `consume`. Proved by finding a differing byte via
classical contradiction and rewriting `consumeRespSpec` with `consume_false_mac_helper`. -/
private theorem consume_mac_fail_post {a : ConsumeArgs} {xMac : Slice UInt8} {mac : Vector UInt8 16}
    {same : Bool} (hfail : ConsumeMacFail a xMac mac same) :
    consume.Post a.keys a.priv a.psk a.eph a.ck0 a.h0 a.resp a.send a.recv false a.send a.recv := by
  have hne : ∃ j, ∃ (hj : j < 16), mac[j] ≠ a.resp.toList[60 + j]! :=
    Classical.byContradiction fun hnone => by
      have hok :=
        hfail.sameIff.mpr (fun j hj _ => Classical.byContradiction fun hne' => hnone ⟨j, hj, hne'⟩)
      have hns := hfail.notSame
      simp [hok] at hns
  have hmac_ne := consume_mac_ne_helper hfail.lenOk hne
  rw [hfail.macEq, hfail.sliceEq] at hmac_ne
  simp only [consume.Post]
  rw [consume_false_mac_helper (c := a.toCtx) (by simp [hfail.lenOk])
      (by
        simp only [mac1NatSpec, ← List.map_take, ← List.map_drop]
        simpa [mac1Spec, mac1KeySpec, labelKeySpec] using hmac_ne)]
  exact ⟨by simp, fun h => by simp at h, fun _ => ⟨trivial, trivial⟩⟩

/-- Bundled pre-AEAD derivation state through KDF3 in `consume`. This is proof-only evidence. -/
private structure ConsumeKdf3Step (a : ConsumeArgs)
    (epr h1 ck1 ck2 ck3 ck4 tau k : Vector UInt8 32) : Prop where
  /-- verified MAC1, `epr`, `mixHash`, and `kdf1` prefix -/
  pre :
    ConsumePre a.toCtx (epr.toList.map UInt8.toNat) (h1.toList.map UInt8.toNat)
      (ck1.toList.map UInt8.toNat)
  /-- verified DH1 and DH2 steps -/
  dh :
    ConsumeDh a.toCtx (epr.toList.map UInt8.toNat) (ck1.toList.map UInt8.toNat)
      (ck2.toList.map UInt8.toNat) (ck3.toList.map UInt8.toNat)
  /-- KDF3 of `ck3` and `psk` produced `(ck4, tau, k)` -/
  kdf3 :
    [ck4.toList.map UInt8.toNat, tau.toList.map UInt8.toNat, k.toList.map UInt8.toNat] =
      Rfc7693.kdf (ck3.toList.map UInt8.toNat) (a.psk.toList.map UInt8.toNat) 3

/-- Closes the `openEmpty`-rejection branch of `consume`. Proved by rewriting `consumeRespSpec`
with `consume_after_kdf3` and `aeadOpen_none_of_false`. -/
private theorem consume_open_fail_post {a : ConsumeArgs}
    {epr h1 ck1 ck2 ck3 ck4 tau k : Vector UInt8 32} {openOk : Bool}
    (step : ConsumeKdf3Step a epr h1 ck1 ck2 ck3 ck4 tau k)
    (hopen :
      (openOk = true ↔
          (Rfc8439.aeadOpen (k.toList.map UInt8.toNat) (wgNonceSpec 0)
                (mixHashSpec (h1.toList.map UInt8.toNat) (tau.toList.map UInt8.toNat)) []
                ((List.take (60 - 44) (List.drop 44 a.resp.toList)).map UInt8.toNat)).isSome =
            true) ∧
        (!openOk) = true) :
    consume.Post a.keys a.priv a.psk a.eph a.ck0 a.h0 a.resp a.send a.recv false a.send a.recv := by
  have hnone := aeadOpen_none_of_false hopen.1 hopen.2
  simp only [consume.Post]
  rw [consume_after_kdf3 (c := a.toCtx) step.pre step.dh step.kdf3]
  simp only [mixHashSpec, ← List.map_take, ← List.map_drop,
    show (60 - 44 : Nat) = 16 from rfl] at hnone ⊢
  rw [hnone]
  exact ⟨by simp, fun h => by simp at h, fun _ => ⟨trivial, trivial⟩⟩

/-- Closes the success branch of `consume`. Proved by rewriting `consumeRespSpec` with
`consume_after_kdf3`, the passing AEAD tag, and the final 2-output KDF. -/
private theorem consume_ok_post {a : ConsumeArgs}
    {epr h1 ck1 ck2 ck3 ck4 tau k ks kr : Vector UInt8 32}
    (step : ConsumeKdf3Step a epr h1 ck1 ck2 ck3 ck4 tau k)
    (htail :
      (Rfc8439.aeadOpen (k.toList.map UInt8.toNat) (wgNonceSpec 0)
              (mixHashSpec (h1.toList.map UInt8.toNat) (tau.toList.map UInt8.toNat)) []
              ((List.take (60 - 44) (List.drop 44 a.resp.toList)).map UInt8.toNat)).isSome =
          true ∧
        [ks.toList.map UInt8.toNat, kr.toList.map UInt8.toNat] =
          Rfc7693.kdf (ck4.toList.map UInt8.toNat) [] 2) :
    consume.Post a.keys a.priv a.psk a.eph a.ck0 a.h0 a.resp a.send a.recv true ks kr := by
  rcases Option.isSome_iff_exists.mp htail.1 with ⟨pt, hpt⟩
  simp only [consume.Post]
  rw [consume_after_kdf3 (c := a.toCtx) step.pre step.dh step.kdf3]
  simp only [mixHashSpec, ← List.map_take, ← List.map_drop,
    show (60 - 44 : Nat) = 16 from rfl] at hpt ⊢
  rw [hpt, ← htail.2]
  exact ⟨by simp, fun _ => rfl, fun h => by simp at h⟩

/-- Bundles the `epr`, `mixHash`, and `kdf1` equations for `consume_mk_pre`. This is proof-only
evidence. -/
private structure ConsumePreEqs (a : ConsumeArgs) (epr h1 ck1 : Vector UInt8 32) : Prop where
  /-- `epr` matches bytes `[12, 44)` of `resp` -/
  eprCopy : ∀ i (hi : i < 32), epr[i] = a.resp.toList[12 + i]!
  /-- `h1` equals BLAKE2s of `h0 ++ epr` -/
  h1Eq : h1.toList.map UInt8.toNat = Rfc7693.hash ((a.h0.toList ++ epr.toList).map UInt8.toNat)
  /-- `ck1` equals KDF1 of `ck0` and `epr` -/
  ck1Eq :
    [ck1.toList.map UInt8.toNat] =
      Rfc7693.kdf (a.ck0.toList.map UInt8.toNat) (epr.toList.map UInt8.toNat) 1

/-- Builds `ConsumePre` for `consume` after the MAC1, `epr`, `mixHash`, and `kdf1` steps. Proved
by assembling `consume_mac_eq_of_slice` and `consume_epr_helper`. -/
private theorem consume_mk_pre {a : ConsumeArgs} {epr h1 ck1 : Vector UInt8 32}
    (hmac : ConsumeMacSlice a.resp a.keys.pub) (heqs : ConsumePreEqs a epr h1 ck1) :
    ConsumePre a.toCtx (epr.toList.map UInt8.toNat) (h1.toList.map UInt8.toNat)
      (ck1.toList.map UInt8.toNat) :=
  ⟨by simp [hmac.lenOk, responseLen], consume_mac_eq_of_slice hmac,
    consume_epr_helper hmac.lenOk heqs.eprCopy, by
    simpa [ConsumeArgs.toCtx, mkConsumeCtx, mixHashSpec, List.map_append] using heqs.h1Eq, by
    rw [← heqs.ck1Eq]
    rfl⟩

/-- Closes the `loop_step.i.else.then` branch of `consume` when a MAC1 byte mismatches. Proved by
contradicting the universal equality hypothesis at index `i`. -/
private theorem consume_same_mismatch {resp : Slice UInt8} {mac : Vector UInt8 16} {pref : List Nat}
    {i : Nat} (hi : i = pref.length ∧ i < 16 ∧ 60 + i < resp.toList.length)
    (hne :
      (mac[i]'hi.2.1 != resp.toVector[0 + (60 + i)]'(by simpa [Slice.len] using hi.2.2)) = true) :
    false = true ↔ ∀ j (hj : j < 16), j < (pref ++ [i]).length → mac[j] = resp.toList[60 + j]! := by
  simp only [List.length_append, List.length_singleton, bne_iff_ne, ne_eq, Nat.zero_add] at *
  refine ⟨fun h => by simp at h, fun hall => False.elim ?_⟩
  have h1 := hall i hi.2.1 (by omega)
  rw [getElem!_pos resp.toList (60 + i) hi.2.2] at h1
  exact hne (by simpa [← Slice.toList_toVector, Vector.getElem_toList] using h1)

/-- Closes the first-DH failure branch of `consume`. Proved by rewriting `consumeRespSpec` with
`consume_false_nz1_helper`. -/
private theorem consume_dh1_fail_post {a : ConsumeArgs} {epr h1 ck1 : Vector UInt8 32} {b : Bool}
    (hpre :
      ConsumePre a.toCtx (epr.toList.map UInt8.toNat) (h1.toList.map UInt8.toNat)
        (ck1.toList.map UInt8.toNat))
    (hiff :
      b = true ↔
        isZeroBytes (Rfc7748.x25519 (a.eph.toList.map UInt8.toNat) (epr.toList.map UInt8.toNat)) =
          false)
    (hthen : (!b) = true) :
    consume.Post a.keys a.priv a.psk a.eph a.ck0 a.h0 a.resp a.send a.recv false a.send a.recv := by
  simp only [consume.Post]
  rw [consume_false_nz1_helper (c := a.toCtx) hpre (isZeroBytes_of_false hiff hthen)]
  exact ⟨by simp, fun h => by simp at h, fun _ => ⟨trivial, trivial⟩⟩

/-- Closes the second-DH failure branch of `consume`. Proved by rewriting `consumeRespSpec` with
`consume_false_nz2_helper`. -/
private theorem consume_dh2_fail_post {a : ConsumeArgs} {epr h1 ck1 ck2 : Vector UInt8 32}
    {b2 : Bool}
    (hpre :
      ConsumePre a.toCtx (epr.toList.map UInt8.toNat) (h1.toList.map UInt8.toNat)
        (ck1.toList.map UInt8.toNat))
    (hdh1 :
      isZeroBytes (Rfc7748.x25519 (a.eph.toList.map UInt8.toNat) (epr.toList.map UInt8.toNat)) =
          false ∧
        ck2.toList.map UInt8.toNat =
          (Rfc7693.kdf (ck1.toList.map UInt8.toNat)
              (Rfc7748.x25519 (a.eph.toList.map UInt8.toNat) (epr.toList.map UInt8.toNat)) 1).head!)
    (hiff2 :
      (b2 = true ↔
          isZeroBytes
              (Rfc7748.x25519 (a.priv.toList.map UInt8.toNat) (epr.toList.map UInt8.toNat)) =
            false) ∧
        (!b2) = true) :
    consume.Post a.keys a.priv a.psk a.eph a.ck0 a.h0 a.resp a.send a.recv false a.send a.recv := by
  simp only [consume.Post]
  rw [consume_false_nz2_helper (c := a.toCtx) hpre hdh1 (isZeroBytes_of_false hiff2.1 hiff2.2)]
  exact ⟨by simp, fun h => by simp at h, fun _ => ⟨trivial, trivial⟩⟩

/-- Extracts `resp.toList.length = responseLen` from the negated length guard `¬(resp.len != 92)`.
Proved by simplifying `bne_iff_ne` and `Slice.len`. -/
private theorem consume_resp_len {resp : Slice UInt8} (h : ¬(resp.len != responseLen) = true) :
    resp.toList.length = responseLen := by
  simpa [bne_iff_ne, ne_eq, Decidable.not_not, Slice.len] using h

/-- Converts a response-slice index bound to `0 + (12 + i) < resp.len`. Proved by `Slice.len`. -/
private theorem consume_epr_len_lt {resp : Slice UInt8} {i : Nat}
    (hlt : 12 + i < resp.toList.length) : 0 + (12 + i) < resp.len := by simpa [Slice.len] using hlt

/-- Loop state for one MAC1 byte comparison step in `consume`. This is data. -/
private structure ConsumeMatchCtx where
  /-- response message slice -/
  resp : Slice UInt8
  /-- computed 16-byte MAC1 -/
  mac : Vector UInt8 16
  /-- processed loop prefix -/
  pref : List Nat
  /-- current loop index -/
  i : Nat
  /-- running equality flag -/
  same : Bool

/-- Advances the MAC1 equality loop invariant across a matching byte. Proved by applying
`consume_same_step` with `consume_resp_len`. -/
private theorem consume_same_match_step {c : ConsumeMatchCtx}
    (hi : c.i = c.pref.length ∧ c.i < 16 ∧ ¬(c.resp.len != responseLen) = true)
    (heq :
      ¬(c.mac[c.i]'hi.2.1 !=
            c.resp.toVector[0 + (60 + c.i)]'(by
                have := consume_resp_len hi.2.2
                simp [Slice.len, responseLen] at this ⊢
                omega)) =
          true)
    (hinv :
      c.same = true ↔ ∀ j (hj : j < 16), j < c.pref.length → c.mac[j] = c.resp.toList[60 + j]!) :
    c.same = true ↔
      ∀ j (hj : j < 16), j < (c.pref ++ [c.i]).length → c.mac[j] = c.resp.toList[60 + j]! := by
  have hlen : c.resp.len = responseLen := by simpa [Slice.len] using consume_resp_len hi.2.2
  have hlt : 0 + (60 + c.i) < c.resp.len := by
    rw [hlen]
    simp [responseLen]
    omega
  refine hinv.trans (consume_same_step ⟨hi.1, hi.2.1, hlen, ?_⟩)
  rw [getElem!_pos c.mac c.i hi.2.1, getElem!_pos c.resp.toVector (0 + (60 + c.i)) hlt]
  simpa [bne_iff_ne, ne_eq, Decidable.not_not] using heq

/-- Verified non-zero DH1 and DH2 postconditions from `mixDh1` calls in `consume`. This is
proof-only evidence. -/
private structure ConsumeDhPosts (a : ConsumeArgs) (epr ck1 ck2 ck3 : Vector UInt8 32) : Prop where
  /-- first `mixDh1` succeeded -/
  dh1 : ∃ b, mixDh1.Post ck1 a.eph epr b ck2 ∧ ¬(!b) = true
  /-- second `mixDh1` succeeded -/
  dh2 : ∃ b, mixDh1.Post ck2 a.priv epr b ck3 ∧ ¬(!b) = true

/-- Bundles `mixDh1.Post` outputs for the two DH steps of `consume` into `ConsumeKdf3Step`. Proved
by unpacking `hdh` and applying `bool_not_bang` to each branch guard. -/
private theorem consume_mk_kdf3 {a : ConsumeArgs} {epr h1 ck1 ck2 ck3 ck4 tau k : Vector UInt8 32}
    (hpre :
      ConsumePre a.toCtx (epr.toList.map UInt8.toNat) (h1.toList.map UInt8.toNat)
        (ck1.toList.map UInt8.toNat))
    (hdh : ConsumeDhPosts a epr ck1 ck2 ck3)
    (hkdf3 :
      [ck4.toList.map UInt8.toNat, tau.toList.map UInt8.toNat, k.toList.map UInt8.toNat] =
        Rfc7693.kdf (ck3.toList.map UInt8.toNat) (a.psk.toList.map UInt8.toNat) 3) :
    ConsumeKdf3Step a epr h1 ck1 ck2 ck3 ck4 tau k := by
  obtain ⟨b1, hp1, hg1⟩ := hdh.dh1
  obtain ⟨b2, hp2, hg2⟩ := hdh.dh2
  exact
    ⟨hpre,
      ⟨hp1.1.mp (bool_not_bang hg1), hp1.2.1 (bool_not_bang hg1), hp2.1.mp (bool_not_bang hg2),
        hp2.2.1 (bool_not_bang hg2)⟩,
      hkdf3⟩

/-- Closes the `post.then` length-rejection branch of `consume`. Proved by unfolding `consume.Post`
and `consumeRespSpec`. -/
private theorem consume_len_fail_post {a : ConsumeArgs}
    (hneq : (a.resp.len != responseLen) = true) :
    consume.Post a.keys a.priv a.psk a.eph a.ck0 a.h0 a.resp a.send a.recv false a.send a.recv := by
  simp only [consume.Post, consumeRespSpec, bne_iff_ne, ne_eq, Slice.len] at *
  exact ⟨by simp [hneq], fun h => by simp at h, fun _ => ⟨trivial, trivial⟩⟩

/-- Bundled hypotheses for the `loop_exit.i.else.then` MAC1-mismatch branch of `consume`. This is
proof-only evidence. -/
private structure ConsumeMacFailExit (a : ConsumeArgs) (xMac : Slice UInt8) (mac : Vector UInt8 16)
    (same : Bool) : Prop where
  /-- the response length guard passed -/
  lenGuard : ¬(a.resp.len != responseLen) = true
  /-- the 60-byte slice view equation from `mac1` -/
  sliceIf :
    if 60 = a.resp.toList.length then xMac.toList = a.resp.toList
    else xMac.toList = List.take 60 (List.drop 0 a.resp.toList)
  /-- `mac1` output matches `mac1Spec` -/
  macEq : mac.toList.map UInt8.toNat = mac1Spec a.keys.pub.toList xMac.toList
  /-- loop invariant relates `same` to bytewise MAC1 equality -/
  sameIff : same = true ↔ ∀ j (hj : j < 16), j < 16 → mac[j] = a.resp.toList[60 + j]!
  /-- the `!same` branch was taken -/
  notSame : (!same) = true

/-- Closes the `loop_exit.i.else.then` MAC1-mismatch branch of `consume`. Proved by rewriting the
slice guard using `consume_resp_len` and calling `consume_mac_fail_post`. -/
private theorem consume_mac_fail_exit {a : ConsumeArgs} {xMac : Slice UInt8} {mac : Vector UInt8 16}
    {same : Bool} (h : ConsumeMacFailExit a xMac mac same) :
    consume.Post a.keys a.priv a.psk a.eph a.ck0 a.h0 a.resp a.send a.recv false a.send a.recv := by
  have hlen := consume_resp_len h.lenGuard
  have hx := h.sliceIf
  rw [ite_eq_right_iff.mpr
      (fun heq => by
        rw [hlen] at heq
        simp [responseLen] at heq),
    List.drop_zero] at hx
  exact consume_mac_fail_post ⟨hlen, hx, h.macEq, h.sameIff, h.notSame⟩

/-- Closes the second-DH failure branch of `consume` directly from the `mixDh1` postconditions.
Proved by delegating to `consume_dh2_fail_post`. -/
private theorem consume_dh2_fail_exit {a : ConsumeArgs} {epr h1 ck1 ck2 : Vector UInt8 32}
    {b1 b2 : Bool}
    (hpre :
      ConsumePre a.toCtx (epr.toList.map UInt8.toNat) (h1.toList.map UInt8.toNat)
        (ck1.toList.map UInt8.toNat))
    (hdh1 : mixDh1.Post ck1 a.eph epr b1 ck2 ∧ ¬(!b1) = true)
    (hiff2 :
      (b2 = true ↔
          isZeroBytes
              (Rfc7748.x25519 (a.priv.toList.map UInt8.toNat) (epr.toList.map UInt8.toNat)) =
            false) ∧
        (!b2) = true) :
    consume.Post a.keys a.priv a.psk a.eph a.ck0 a.h0 a.resp a.send a.recv false a.send a.recv := by
  obtain ⟨hp1, hg1⟩ := hdh1
  exact consume_dh2_fail_post hpre ⟨hp1.1.mp (bool_not_bang hg1), hp1.2.1 (bool_not_bang hg1)⟩ hiff2

set_option maxHeartbeats 800000 in
mp prove consume by
  mp_vcgen
  mp_case loop_entry =>
    all_goals try exact ⟨fun _ _ _ hj => by simp at hj, fun _ => rfl⟩
    all_goals grind only [List.length_nil]
  mp_case loop_step.i.else.then
    loop_step.i.else.else =>
    obtain ⟨hi_eq, _⟩ := Range.split_usize hsplit
    all_goals
      try exact consume_same_mismatch ⟨hi_eq, by omega, by omega⟩ h_then
      try exact consume_epr_step_helper ⟨hi_eq, ‹_›, by omega, consume_epr_len_lt (by omega)⟩ hinv
      try
        exact
          consume_same_match_step (c := { resp, mac := _, pref := _, i := _, same := _ })
            ⟨hi_eq, ‹_›, h_else⟩ h_else_2 hinv
      try simp only [Scalar.toNat, Scalar.bound, id, sizeMax] at *
      try omega
  mp_case loop_exit.i.else.then =>
    simp only [mac1.Post, length_range_usize, and_self, true_and, Nat.sub_zero, Nat.zero_add,
      Slice.toList_toVector] at *
    rename_i _ _ mac hx_mac
    exact consume_mac_fail_exit (a := ⟨keys, priv, psk, eph, ck0, h0, resp, send, recv⟩)
      ⟨h_else, hx_mac, h_mac1, hinv, h_then⟩
  mp_case loop_exit.i.else.else =>
    all_goals
      try
        simp only [mac1.Post, mac1Spec, mac1KeySpec, Blake2s.mixHash.Post, kdf1.Post, mixDh1.Post,
          kdf3.Post, openEmpty.Post, kdf2.Post, length_range_usize, ite_true, and_self,
          Nat.sub_zero, List.drop_zero, Slice.toList_toVector, sizeMax, Nat.reduceEqDiff, and_false,
          false_and, ite_false, Nat.zero_add, List.take_zero] at *
      try omega
    all_goals
      try rw [‹Slice.toList _ = epr'.toList›] at h_mixHash h_kdf1
      try rw [‹Slice.toList _ = psk.toList›] at h_kdf3
      try rw [‹Slice.toList _ = List.take (60 - 44) (List.drop 44 resp.toList)›] at h_openEmpty
      try simp only [‹Slice.toList _ = []›, List.map_nil] at h_kdf2
      have hpre := consume_mk_pre (a := ⟨keys, priv, psk, eph, ck0, h0, resp, send, recv⟩)
        ⟨_, _, _, consume_resp_len h_else, ‹_›, h_mac1, ‹_›, h_else_2⟩
        ⟨fun i hi => hinv i hi hi, h_mixHash, h_kdf1⟩
      try exact consume_dh1_fail_post hpre h_mixDh1.1 h_then
      try exact consume_dh2_fail_exit hpre ⟨h_mixDh1, h_else_3⟩ ⟨h_mixDh1_2.1, h_then⟩
      try
        have hstep := consume_mk_kdf3 hpre
          ⟨⟨_, h_mixDh1, h_else_3⟩, ⟨_, h_mixDh1_2, h_else_4⟩⟩ h_kdf3
        try exact consume_open_fail_post hstep ⟨h_openEmpty, h_then⟩
        try exact consume_ok_post hstep ⟨h_openEmpty.mp (bool_not_bang h_else_5), h_kdf2⟩
  all_goals
    try exact fun _ _ _ => True
    try exact consume_len_fail_post (a := ⟨keys, priv, psk, eph, ck0, h0, resp, send, recv⟩) h_then
    try have := Range.split_usize ‹_ = _ ++ _ :: _›
    try have := resp.bounded
    try
      simp_all only [mac1.Pre, Blake2s.mixHash.Pre, kdf1.Pre, kdf3.Pre, kdf2.Pre, openEmpty.Pre,
        Slice.len, Nat.add_zero, Nat.zero_add, Nat.sub_zero, Scalar.toNat, Scalar.bound, id,
        sizeMax, Nat.reduceEqDiff, true_and, false_and, ite_true, ite_false, List.drop_zero,
        List.length_take, List.length_drop, Vector.length_toList, Slice.toList_toVector,
        responseLen, bne_iff_ne, ne_eq, Decidable.not_not]
    try exact True.intro
    try omega
    try grind only

end Millipede.Examples.Wg

mp unit
