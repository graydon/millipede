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

private theorem putLE4_helper {msg : Vector UInt8 256} {pos : Nat} {b0 b1 b2 b3 : UInt8}
    {v : UInt64} (hpos : pos + 4 ≤ 256)
    (hb :
      b0.toNat = v.toNat % 256 ∧
        b1.toNat = (v >>> 8).toNat % 256 ∧
        b2.toNat = (v >>> 16).toNat % 256 ∧ b3.toNat = (v >>> 24).toNat % 256) :
    let m := (((msg.set pos b0).set (pos + 1) b1).set (pos + 2) b2).set (pos + 3) b3
    ((m.toList.drop pos).take 4).map UInt8.toNat = le4Spec v.toNat ∧
      m.toList.take pos = msg.toList.take pos ∧
      m.toList.drop (pos + 4) = msg.toList.drop (pos + 4) := by
  intro m
  refine ⟨?_, ?_, ?_⟩
  · apply List.ext_getElem
    · simp [m, le4Spec]
      omega
    · intro i hi1 hi2
      simp only [List.length_map, List.length_take, List.length_drop, Vector.length_toList] at hi1
      have hi4 : i < 4 := by omega
      simp only [List.getElem_map, List.getElem_take, List.getElem_drop, Vector.getElem_toList,
        le4Spec]
      have h0 := hb.1
      have h1' : b1.toNat = (v.toNat / 256) % 256 := by
        simpa [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] using hb.2.1
      have h2' : b2.toNat = (v.toNat / 65536) % 256 := by
        simpa [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] using hb.2.2.1
      have h3' : b3.toNat = (v.toNat / 16777216) % 256 := by
        simpa [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] using hb.2.2.2
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        simp [m, h0, h1', h2', h3']
  · apply List.ext_getElem (by simp [m])
    intro i hi1 _
    simp only [List.length_take, Vector.length_toList] at hi1
    simp only [List.getElem_take, Vector.getElem_toList, m,
      Vector.getElem_set_ne _ _ (by omega : pos + 3 ≠ i),
      Vector.getElem_set_ne _ _ (by omega : pos + 2 ≠ i),
      Vector.getElem_set_ne _ _ (by omega : pos + 1 ≠ i),
      Vector.getElem_set_ne _ _ (by omega : pos ≠ i)]
  · apply List.ext_getElem (by simp [m])
    intro i hi1 _
    simp only [List.length_drop, Vector.length_toList] at hi1
    simp only [List.getElem_drop, Vector.getElem_toList, m,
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
    exact putLE4_helper (by omega) ⟨h_lowByte, h_lowByte_2, h_lowByte_3, h_lowByte_4⟩
  all_goals
    (try
        simp only [putLE4.Pre, lowByte.Pre, UInt64.reduceToNat, Scalar.toNat_u64,
          Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *)
    first
    | done
    | exact True.intro
    | omega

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
  mp_case loop_exit =>
    first
    | (exfalso; omega)
    | (simp only [sizeMax]; omega)
    | ( simp only [initHead.Post, initHeadSpec, pkOf, mixHashSpec, chainStart.Post, publicKey.Post,
          kdf1.Post, Blake2s.mixHash.Post, length_range_usize, ite_true, and_self] at *
        rename_i hx_kdf hx_mix
        rw [hx_kdf] at h_kdf1
        rw [hx_mix] at h_mixHash
        refine ⟨(initHead_exit_helper hinv.1 (fun j hj => hinv.2 j hj hj)).trans ?_, ?_, ?_⟩
        · rw [h_publicKey]
        · rw [h_chainStart.1, h_publicKey] at h_kdf1
          rw [← h_kdf1]
          rfl
        · rw [h_mixHash, List.map_append, h_chainStart.2, h_publicKey])
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    (try
        simp_all only [initHead.Pre, chainStart.Pre, publicKey.Pre, putLE4.Pre, kdf1.Pre,
          Blake2s.mixHash.Pre, Slice.len, Vector.length_toList, Nat.sub_zero, and_self, ite_true,
          Scalar.toNat_usize, Scalar.bound_usize, sizeMax])
    first
    | done
    | exact True.intro
    | omega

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
  mp_case post.else.else =>
    first
    | (exfalso; omega)
    | (simp only [sizeMax]; omega)
    | ( simp only [sealPart.Post, mixDh.Post, sealMsg.Post, Blake2s.mixHash.Post,
          Slice.toList_ofVector, Slice.toList_toVector, Slice.len, slice_vec_view, ite_true,
          and_self, Nat.sub_zero, List.drop_zero] at *
        intro _
        rename_i b ha_slice _ _ h_out hx_h hx_pt hx_out hx_mix _
        have hmix_nz := h_mixDh.1.mp (bool_not_bang h_else)
        have hmix_kdf := h_mixDh.2.1 (bool_not_bang h_else)
        have hseal := h_sealMsg (bool_not_bang h_else_2)
        clear h_mixDh h_sealMsg
        have h_len_bv : (List.take (hi - lo) (List.drop lo out.toList)).length = hi - lo := by
          simp only [List.length_take, List.length_drop, Vector.length_toList]
          omega
        have h_bvlen : b.toList.length = hi - lo := by
          rw [Vector.length_toList, hx_out]
          exact h_len_bv
        have h_frame :=
          slice_write_frame (out := out) (a := a) (lo := lo) (n := hi - lo) ⟨by omega, h_bvlen⟩
            ha_slice
        have h_suf : a.toList.drop hi = out.toList.drop hi := by
          simpa [h_bvlen, show lo + (hi - lo) = hi by omega] using h_frame.suffixEq
        have h_win := h_frame.windowEq
        rw [h_bvlen] at h_win
        rw [hx_h, hx_pt] at hseal
        simp only [UInt64.toNat_zero] at hseal
        rw [hx_mix] at h_mixHash
        have h_len_b :
          (List.take (hi - lo) (List.drop lo a.toList)).length =
            (plain.toList.map UInt8.toNat).length + 16 := by
          simp only [sealPart.Pre, Slice.len] at h_pre
          simp only [List.length_take, List.length_drop, Vector.length_toList, List.length_map]
          omega
        rw [← List.length_map (f := UInt8.toNat)] at hseal
        have hseal'' :=
          (congrArg (fun l => (l.take ((plain.toList.map UInt8.toNat).length + 16)).map UInt8.toNat)
                h_win).trans
            hseal
        have h_mix' :
          h_out.toList.map UInt8.toNat =
            mixHashSpec (h.toList.map UInt8.toNat)
              ((List.take (hi - lo) (List.drop lo a.toList)).map UInt8.toNat) := by
          simpa [mixHashSpec, List.map_append] using h_mixHash
        have hspec := sealPart_step_spec ⟨hmix_nz, hmix_kdf, h_len_b, hseal'', h_mix'⟩
        exact ⟨_, _, _, ⟨hspec, h_frame.prefixEq, rfl, h_suf, rfl, rfl⟩⟩)
  all_goals
    (try clear h_mixDh)
    (try clear h_sealMsg)
    (try
        simp only [sealPart.Pre, sealMsg.Pre, mixDh.Pre, Blake2s.mixHash.Pre, Slice.toList_ofVector,
          Slice.toList_toVector, Slice.len, Vector.length_toList, Nat.zero_add, Nat.sub_zero,
          slice_vec_view, List.drop_zero, and_self, ite_true, sizeMax] at *)
    (try simp_all only [Vector.length_toList, List.length_take, List.length_drop])
  all_goals (try refine ⟨?_, ?_⟩)
  all_goals (try refine ⟨?_, ?_⟩)
  all_goals (try refine ⟨?_, ?_⟩)
  all_goals
    first
    | done
    | rfl
    | exact True.intro
    | (exfalso; simp_all; done)
    | omega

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

private theorem initMsgSpec_eq {dh : List Nat → List Nat → List Nat} {pk : List Nat → List Nat}
    {peer pub priv eph ts msg40 ck1 h1 ct1 ck2 h2 ct2 ck3 h3 : List Nat} {sender : Nat}
    (h :
      initHeadSpec pk peer eph sender = (msg40, ck1, h1) ∧
        sealPartSpec dh eph peer pub ck1 h1 = some (ct1, ck2, h2) ∧
        sealPartSpec dh priv peer ts ck2 h2 = some (ct2, ck3, h3)) :
    initMsgSpec dh pk peer pub priv eph sender ts =
      some
        ((msg40 ++ ct1 ++ ct2) ++ mac1NatSpec peer (msg40 ++ ct1 ++ ct2) ++ List.replicate 16 0,
          ck3, h3) := by
  simp only [initMsgSpec, h.1, h.2.1, h.2.2]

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

mp prove initiation by
  mp_vcgen
  mp_case loop_exit.i.then =>
    intro h; simp at h
  mp_case loop_exit.i.else.then =>
    intro h; simp at h
  mp_case loop_entry =>
    all_goals try exact ⟨fun j _ => rfl, fun j _ hj => by simp at hj⟩
    all_goals (exfalso; simp only [List.length_nil] at *; omega)
  mp_case loop_step =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    all_goals
      try
        simp only [List.length_append, List.length_singleton, Scalar.toNat, Scalar.bound, id,
          sizeMax] at *
    all_goals try omega
    all_goals try exact copy_loop_step (by omega) hinv
    all_goals
      refine ⟨fun j hj => ?_, fun j hj hl => ?_⟩
      · rw [Vector.getElem_set_ne _ _ (by omega), Vector.getElem_set_ne _ _ (by omega)]
        exact hinv.1 j hj
      · rw [Vector.getElem_set_ne _ _ (by omega), Vector.getElem_set]
        split
        · refine
            ⟨by
              congr 1; omega, ?_⟩
          rw [Vector.getElem_set]
          split
          · rfl
          · exfalso; omega
        · rw [Vector.getElem_set_ne _ _ (by omega), Vector.getElem_set_ne _ _ (by omega)]
          exact hinv.2 j hj (by omega)
  mp_case loop_exit.i.else.else =>
    all_goals try (exfalso; omega)
    all_goals try (simp only [sizeMax]; omega)
    all_goals
      simp only [initiation.Post, initHead.Post, sealPart.Post, mac1.Post, length_range_usize,
        ite_true, and_self, Nat.sub_zero, List.drop_zero, Nat.reduceEqDiff, and_false,
        ite_false] at *
      intro _
      have hck_eq : ck' = _ :=
        Vector.ext fun j hj => ‹∀ j (hj : j < 32), j < 32 → ck'[j] = _› j hj hj
      obtain ⟨ct1, ck2s, h2s, hs1⟩ := h_sealPart (bool_not_bang h_else)
      obtain ⟨ct2, ck3s, h3s, hs2⟩ := h_sealPart_2 (bool_not_bang h_else_2)
      rw [hck_eq, ‹Slice.toList _ = Vector.toList keys.pub›] at hs1
      rw [‹Slice.toList _ = ts.toList›] at hs2
      rw [‹Slice.toList _ = List.take 116 _›] at h_mac1
      have h40 := congrArg (List.take 40) hs2.prefixEq
      simp only [List.take_take, Nat.min_eq_left (by omega : 40 ≤ 88)] at h40
      rw [hs1.prefixEq] at h40
      have h48 := congrArg (List.drop 40) hs2.prefixEq
      simp only [List.drop_take] at h48
      have hfin := initiation_slices hinv.1 fun j hj => hinv.2 j hj hj
      have hs1s := hs1.spec
      rw [h_initHead.2.1, h_initHead.2.2] at hs1s
      have hs2s := hs2.spec
      rw [hs1.ckEq, hs1.hEq] at hs2s
      have h_head1 := h_initHead.1
      rcases hih :
        initHeadSpec (pkOf Rfc7748.x25519) (keys.peer.toList.map UInt8.toNat)
          (eph.toList.map UInt8.toNat) sender.toNat with
        ⟨msg40, ck1, h1⟩
      rw [hih] at hs1s h_head1
      dsimp only at hs1s h_head1
      refine
        ⟨(msg40 ++ ct1 ++ ct2) ++
            mac1NatSpec (keys.peer.toList.map UInt8.toNat) (msg40 ++ ct1 ++ ct2) ++
            List.replicate 16 0,
          ck3s, h3s, initMsgSpec_eq ⟨hih, hs1s, hs2s⟩, ?_, hs2.ckEq, hs2.hEq⟩
      have h88 : (88 : Nat) = 40 + (88 - 40) := rfl
      have h116 : (116 : Nat) = 88 + (116 - 88) := rfl
      rw [hfin, h_mac1, mac1Spec_eq_mac1NatSpec, h116, List.take_add, h88, List.take_add,
        List.map_append, List.map_append, h40, h48, h_head1, hs1.ctEq, hs2.ctEq]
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

private theorem openEmpty_iff {h tau k mixed' mixed2 aad' : Vector UInt8 32} {tag : Slice UInt8}
    {ok : Bool}
    (hcopy :
      (∀ j (hj : j < 32), j < 32 → mixed'[j] = h[j]) ∧
        (∀ j (hj : j < 32), j < 32 → aad'[j] = mixed2[j]) ∧
        mixed2.toList.map UInt8.toNat =
          Rfc7693.hash ((mixed'.toList ++ tau.toList).map UInt8.toNat))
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
  have ha : aad' = mixed2 := Vector.ext fun j hj => hcopy.2.1 j hj hj
  have hm : mixed' = h := Vector.ext fun j hj => hcopy.1 j hj hj
  rw [ha, hcopy.2.2, hm, List.map_append] at hopen
  simpa [mixHashSpec] using hopen

mp prove openEmpty by
  mp_vcgen
  mp_case
    loop_entry =>
    all_goals
      try
        exact fun j _ hj => by
          simp only [List.length_nil] at hj; omega
    all_goals (exfalso; simp only [List.length_nil] at *; omega)
  mp_case loop_step =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simpa [List.length_append, List.length_singleton] using copy_loop_step (by omega) hinv
  mp_case
    pre.Millipede.Lib.Crypto.Blake2s.mixHash =>
    simp only [Blake2s.mixHash.Pre, Slice.len] at *
    rw [‹x.toList = _›]
    simp
  mp_case
    loop_exit.i.then =>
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
    exact ⟨fun _ => hiff.mp h_then, fun _ => trivial⟩
  mp_case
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
    exact ⟨fun h => by simp at h, fun h => absurd (hiff.mpr h) h_else⟩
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
  mp_case post.else =>
    first
    | (exfalso; omega)
    | (simp only [sizeMax]; omega)
    | ( simp only [x25519.Post, isZero.Post, kdf1.Post, Nat.sub_zero] at *
        refine mixDh1_else_step h_x25519 ?_ ?_
        · have h2 := decide_eq_false_iff_not.mp (h_isZero.symm.trans (Bool.eq_false_iff.mpr h_else))
          exact
            Classical.byContradiction fun h_none =>
              h2 fun i hi => by
                rw [getElem!_pos _ i hi]
                exact Classical.byContradiction fun hne => h_none ⟨i, hi, hne⟩
        · rw [‹x.toList = _›] at h_kdf1
          exact h_kdf1)
  all_goals
    (try simp only [mixDh1.Pre, x25519.Pre, isZero.Pre, kdf1.Pre, Slice.len] at *)
    (try (rw [‹x.toList = _›]; simp))
    first
    | done
    | exact True.intro
    | decide
    | omega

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

/-- Inputs to `consumeRespSpec` bundled for step-wise unfolding. This is proof-only data. -/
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
      | some _ =>
        let kdf2Out := Rfc7693.kdf ck4 [] 2
        some (kdf2Out[0]!, kdf2Out[1]!) := by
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

private theorem consume_same_step {resp : Slice UInt8} {mac : Vector UInt8 16} {pref : List Nat}
    {i : Nat}
    (hstep : i = pref.length ∧ i < 16 ∧ resp.len = 92 ∧ mac[i]! = resp.toVector[0 + (60 + i)]!) :
    (∀ j (hj : j < 16), j < pref.length → mac[j] = resp.toList[60 + j]!) ↔
      (∀ j (hj : j < 16), j < (pref ++ [i]).length → mac[j] = resp.toList[60 + j]!) := by
  have hi_eq := hstep.1
  have hi := hstep.2.1
  have h_len92 := hstep.2.2.1
  have h_eq := hstep.2.2.2
  simp only [List.length_append, List.length_singleton]
  simp only [Nat.zero_add] at h_eq
  constructor
  · intro hall j hj hlt
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | rfl
    · exact hall j hj hlt'
    · subst hi_eq
      have h_lt : 60 + pref.length < resp.toList.length := by
        simp [Slice.len] at h_len92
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

private theorem consume_epr_step_helper {resp : Slice UInt8} {epr' : Vector UInt8 32}
    {pref : List Nat} {i : Nat}
    (hb : i = pref.length ∧ i < 32 ∧ 12 + i < resp.toList.length ∧ 0 + (12 + i) < resp.len)
    (hinv : ∀ (j : Nat) (hj : j < 32), j < pref.length → epr'[j] = resp.toList[12 + j]!) :
    ∀ (j : Nat) (hj : j < 32),
      j < (pref ++ [i]).length →
        (epr'.set i resp.toVector[0 + (12 + i)] hb.2.1)[j] = resp.toList[12 + j]! := by
  intro j hj hl
  have hi_eq := hb.1
  have h_lt := hb.2.2.1
  simp only [List.length_append, List.length_singleton] at hl
  rw [Vector.getElem_set]
  split
  · rename_i hij
    rw [← hij, getElem!_pos resp.toList (12 + i) h_lt]
    simp only [Nat.zero_add, ← Slice.toList_toVector, Vector.getElem_toList]
  · exact hinv j hj (by omega)

private theorem consume_mac_eq_of_slice {resp : Slice UInt8} {pub : Vector UInt8 32}
    {x_mac : Slice UInt8} {mac : Vector UInt8 16} {ok : Bool}
    (hcond :
      resp.toList.length = 92 ∧
        (if True ∧ 60 = resp.toList.length then x_mac.toList = resp.toList
        else x_mac.toList = List.take 60 (List.drop (0 + 0) resp.toList)) ∧
        mac.toList.map UInt8.toNat =
          Rfc7693.mac (labelKeySpec ("mac1----".toList.map Char.toNat) pub.toList)
            (x_mac.toList.map UInt8.toNat) ∧
        (ok = true ↔ ∀ j (hj : j < 16), j < 16 → mac[j] = resp.toList[60 + j]!) ∧ ¬(!ok) = true) :
    ((resp.toList.map UInt8.toNat).drop 60).take 16 =
      mac1NatSpec (pub.toList.map UInt8.toNat) ((resp.toList.map UInt8.toNat).take 60) := by
  have hlen := hcond.1
  have hx := hcond.2.1
  have hmac := hcond.2.2.1
  have hsame := hcond.2.2.2.1
  have helse := hcond.2.2.2.2
  rw [hlen] at hx
  simp only [Nat.reduceEqDiff, and_false, ite_false, Nat.add_zero, List.drop_zero] at hx
  have h1 := consume_mac_helper hlen fun j hj => hsame.mp (bool_not_bang helse) j hj hj
  rw [hmac, hx] at h1
  simpa [mac1NatSpec, labelKeySpec, List.map_take, List.map_drop] using h1

private abbrev mkConsumeCtx (pub priv psk eph ck0 h0 : Vector UInt8 32) (resp : Slice UInt8) :
    ConsumeCtx :=
  ⟨pub.toList.map UInt8.toNat, priv.toList.map UInt8.toNat, psk.toList.map UInt8.toNat,
    eph.toList.map UInt8.toNat, ck0.toList.map UInt8.toNat, h0.toList.map UInt8.toNat,
    resp.toList.map UInt8.toNat⟩

set_option maxHeartbeats 800000 in
mp prove consume by
  mp_vcgen
  mp_case loop_entry =>
    first
    | (simp only [List.length_nil] at *; exact ⟨fun _ j _ hj => by simp at hj, fun _ => trivial⟩)
    | (exfalso; simp only [List.length_nil] at *; omega)
  mp_case loop_step.i.else.then =>
    obtain ⟨hi_eq, -⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton] at *
    refine ⟨fun h => by simp at h, fun hall => False.elim ?_⟩
    have h1 := hall i (by omega) (by omega)
    try simp only [bne_iff_ne, ne_eq, Nat.zero_add] at h_then
    exact
      h_then
        (by
          rw [getElem!_pos _ _ (by omega)] at h1
          try simp only [← Slice.toList_toVector, Vector.getElem_toList] at h1
          exact h1)
  mp_case loop_step.i.else.else =>
    obtain ⟨hi_eq, _⟩ := Range.split_usize hsplit
    first
    | (exfalso; simp only [Scalar.toNat, Scalar.bound, id, sizeMax] at *; omega)
    |
      exact
        consume_epr_step_helper
          ⟨hi_eq, ‹_›, by omega, by
            simp [Slice.len]; omega⟩
          hinv
    |
      exact
        hinv.trans
          (consume_same_step
            ⟨hi_eq, ‹_›, by simpa [bne_iff_ne, ne_eq, Decidable.not_not] using h_else, by
              have hlen92 : resp.len = 92 := by
                simpa [bne_iff_ne, ne_eq, Decidable.not_not] using h_else
              rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)]
              simp_all [bne_iff_ne, ne_eq, Nat.zero_add]⟩)
  mp_case post.then =>
    simp only [consume.Post, consumeRespSpec, bne_iff_ne, ne_eq] at *
    exact ⟨by simp [h_then], fun h => by simp at h, fun _ => ⟨trivial, trivial⟩⟩
  mp_case
    loop_exit.i.else.then =>
    simp only [consume.Post, mac1.Post, mac1Spec, mac1KeySpec, length_range_usize, and_self,
      Nat.sub_zero, Slice.toList_toVector] at *
    rename_i _ _ mac hx_mac
    have h_len92 : resp.toList.length = 92 := by
      simpa [bne_iff_ne, ne_eq, Decidable.not_not, Slice.len] using h_else
    rw [ite_eq_right_iff.mpr (fun h => by omega), Nat.zero_add, List.drop_zero] at hx_mac
    rw [hx_mac] at h_mac1
    have hne : ∃ j, ∃ (hj : j < 16), mac[j] ≠ resp.toList[60 + j]! :=
      Classical.byContradiction fun hnone => by
        have hok :=
          hinv.mpr (fun j hj _ => Classical.byContradiction fun hne' => hnone ⟨j, hj, hne'⟩)
        simp [hok] at h_then
    have hmac_ne := consume_mac_ne_helper h_len92 hne
    rw [h_mac1] at hmac_ne
    rw [consume_false_mac_helper (c := mkConsumeCtx keys.pub priv psk eph ck0 h0 resp)
        (by simp [mkConsumeCtx, h_len92, responseLen])
        (by
          simp only [mkConsumeCtx, mac1NatSpec, ← List.map_take, ← List.map_drop]
          simpa [labelKeySpec] using hmac_ne)]
    exact ⟨by simp, fun h => by simp at h, fun _ => trivial⟩
  mp_case
    loop_exit.i.else.else.then =>
    simp only [consume.Post, mac1.Post, mac1Spec, mac1KeySpec, kdf1.Post, mixDh1.Post,
      length_range_usize, ite_true, and_self, Nat.sub_zero, List.drop_zero,
      Slice.toList_toVector] at *
    rename_i hx_mac hinv_same _ hx_kdf1
    have h_len92 : resp.toList.length = 92 := by
      simpa [bne_iff_ne, ne_eq, Decidable.not_not, Slice.len] using h_else
    rw [hx_kdf1] at h_kdf1
    have hpre :
      ConsumePre (mkConsumeCtx keys.pub priv psk eph ck0 h0 resp) (epr'.toList.map UInt8.toNat)
        (mixHashSpec (h0.toList.map UInt8.toNat) (epr'.toList.map UInt8.toNat)) _ :=
      ⟨by simp [mkConsumeCtx, h_len92, responseLen],
        consume_mac_eq_of_slice ⟨h_len92, hx_mac, h_mac1, hinv_same, h_else_2⟩,
        consume_epr_helper h_len92 fun i hi => hinv i hi hi, rfl, by rw [← h_kdf1]⟩
    rw [consume_false_nz1_helper hpre (isZeroBytes_of_false h_mixDh1.1 h_then)]
    exact ⟨by simp, fun h => by simp at h, fun _ => trivial⟩
  mp_case
    loop_exit.i.else.else.else.then =>
    simp only [consume.Post, mac1.Post, mac1Spec, mac1KeySpec, kdf1.Post, mixDh1.Post,
      length_range_usize, ite_true, and_self, Nat.sub_zero, List.drop_zero,
      Slice.toList_toVector] at *
    rename_i hx_mac hinv_same _ hx_kdf1
    have h_len92 : resp.toList.length = 92 := by
      simpa [bne_iff_ne, ne_eq, Decidable.not_not, Slice.len] using h_else
    rw [hx_kdf1] at h_kdf1
    have hpre :
      ConsumePre (mkConsumeCtx keys.pub priv psk eph ck0 h0 resp) (epr'.toList.map UInt8.toNat)
        (mixHashSpec (h0.toList.map UInt8.toNat) (epr'.toList.map UInt8.toNat)) _ :=
      ⟨by simp [mkConsumeCtx, h_len92, responseLen],
        consume_mac_eq_of_slice ⟨h_len92, hx_mac, h_mac1, hinv_same, h_else_2⟩,
        consume_epr_helper h_len92 fun i hi => hinv i hi hi, rfl, by rw [← h_kdf1]⟩
    rw [consume_false_nz2_helper hpre
        ⟨h_mixDh1.1.mp (bool_not_bang h_else_3), h_mixDh1.2.1 (bool_not_bang h_else_3)⟩
        (isZeroBytes_of_false h_mixDh1_2.1 h_then)]
    exact ⟨by simp, fun h => by simp at h, fun _ => trivial⟩
  mp_case
    loop_exit.i.else.else.else.else.then =>
    simp only [consume.Post, mac1.Post, mac1Spec, mac1KeySpec, mixHashSpec, Blake2s.mixHash.Post,
      kdf1.Post, mixDh1.Post, kdf3.Post, openEmpty.Post, length_range_usize, ite_true, and_self,
      Nat.sub_zero, List.drop_zero, Slice.toList_toVector] at *
    have h_len92 : resp.toList.length = 92 := by
      simpa [bne_iff_ne, ne_eq, Decidable.not_not, Slice.len] using h_else
    rename_i hx_mac hinv_same hx_mix hx_kdf1 hx_kdf3 hx_open
    rw [h_len92] at hx_open
    simp only [Nat.reduceEqDiff, false_and, ite_false] at hx_open
    rw [hx_mix] at h_mixHash; rw [hx_kdf1] at h_kdf1; rw [hx_kdf3] at h_kdf3;
    rw [hx_open] at h_openEmpty
    have hpre :
      ConsumePre (mkConsumeCtx keys.pub priv psk eph ck0 h0 resp) (epr'.toList.map UInt8.toNat) _
        _ :=
      ⟨by simp [mkConsumeCtx, h_len92, responseLen],
        consume_mac_eq_of_slice ⟨h_len92, hx_mac, h_mac1, hinv_same, h_else_2⟩,
        consume_epr_helper h_len92 fun i hi => hinv i hi hi, by
        simpa [mkConsumeCtx, mixHashSpec, List.map_append] using h_mixHash, by rw [← h_kdf1]⟩
    have hdh :
      ConsumeDh (mkConsumeCtx keys.pub priv psk eph ck0 h0 resp) (epr'.toList.map UInt8.toNat) _ _
        _ :=
      ⟨h_mixDh1.1.mp (bool_not_bang h_else_3), h_mixDh1.2.1 (bool_not_bang h_else_3),
        h_mixDh1_2.1.mp (bool_not_bang h_else_4), h_mixDh1_2.2.1 (bool_not_bang h_else_4)⟩
    have hnone := aeadOpen_none_of_false h_openEmpty h_then
    rw [consume_after_kdf3 hpre hdh h_kdf3]
    simp only [mkConsumeCtx, mixHashSpec, ← List.map_take, ← List.map_drop, Nat.zero_add,
      show (60 - 44 : Nat) = 16 from rfl] at hnone ⊢
    rw [hnone]
    exact ⟨by simp, fun h => by simp at h, fun _ => trivial⟩
  mp_case loop_exit.i.else.else.else.else.else =>
    first
    | (exfalso; omega)
    | (simp only [sizeMax]; omega)
    | exact False.elim (‹¬(0 ≤ 0 ∧ 0 ≤ 1)› ⟨Nat.le_refl 0, Nat.zero_le 1⟩)
    | ( simp only [consume.Post, mac1.Post, mac1Spec, mac1KeySpec, mixHashSpec,
          Blake2s.mixHash.Post, kdf1.Post, mixDh1.Post, kdf3.Post, openEmpty.Post, kdf2.Post,
          length_range_usize, ite_true, and_self, Nat.sub_zero, List.drop_zero,
          Slice.toList_toVector] at *
        have h_len92 : resp.toList.length = 92 := by
          simpa [bne_iff_ne, ne_eq, Decidable.not_not, Slice.len] using h_else
        rename_i hx_mac hinv_same hx_mix hx_kdf1 hx_kdf3 hx_open hx_kdf2
        rw [h_len92] at hx_open
        simp only [Nat.reduceEqDiff, and_false, false_and, ite_false] at hx_open hx_kdf2
        rw [hx_mix] at h_mixHash; rw [hx_kdf1] at h_kdf1; rw [hx_kdf3] at h_kdf3
        rw [hx_open] at h_openEmpty; rw [hx_kdf2] at h_kdf2
        rcases Option.isSome_iff_exists.mp (h_openEmpty.mp (bool_not_bang h_else_5)) with ⟨pt, hpt⟩
        have hpre :
          ConsumePre (mkConsumeCtx keys.pub priv psk eph ck0 h0 resp) (epr'.toList.map UInt8.toNat)
            _ _ :=
          ⟨by simp [mkConsumeCtx, h_len92, responseLen],
            consume_mac_eq_of_slice ⟨h_len92, hx_mac, h_mac1, hinv_same, h_else_2⟩,
            consume_epr_helper h_len92 fun i hi => hinv i hi hi, by
            simpa [mkConsumeCtx, mixHashSpec, List.map_append] using h_mixHash, by rw [← h_kdf1]⟩
        have hdh :
          ConsumeDh (mkConsumeCtx keys.pub priv psk eph ck0 h0 resp) (epr'.toList.map UInt8.toNat) _
            _ _ :=
          ⟨h_mixDh1.1.mp (bool_not_bang h_else_3), h_mixDh1.2.1 (bool_not_bang h_else_3),
            h_mixDh1_2.1.mp (bool_not_bang h_else_4), h_mixDh1_2.2.1 (bool_not_bang h_else_4)⟩
        rw [consume_after_kdf3 hpre hdh h_kdf3]
        simp only [mkConsumeCtx, mixHashSpec, ← List.map_take, ← List.map_drop, Nat.zero_add,
          show (60 - 44 : Nat) = 16 from rfl] at hpt ⊢
        simp only [List.take_zero, List.map_nil] at h_kdf2
        rw [hpt, ← h_kdf2]
        exact ⟨by simp, fun _ => rfl, fun h => by simp at h⟩)
  mp_case pre.Millipede.Examples.Wg.mac1.else =>
    simp only [mac1.Pre, Slice.len]
    rename_i _ hx
    have h_len92 : resp.toList.length = 92 := by
      simpa [bne_iff_ne, ne_eq, Decidable.not_not, Slice.len] using h_else
    simp only [Slice.toList_toVector, h_len92, true_and, Nat.zero_add, List.drop_zero] at hx
    rw [hx]; simp only [List.length_take]; omega
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try exact True.intro
  all_goals try clear h_mac1
  all_goals try clear h_mixHash
  all_goals try clear h_kdf1
  all_goals try clear h_mixDh1
  all_goals try clear h_mixDh1_1
  all_goals try clear h_kdf3
  all_goals try clear h_openEmpty
  all_goals try clear h_kdf2
  all_goals
    try have := resp.bounded
    try
      simp only [Blake2s.mixHash.Pre, kdf1.Pre, kdf3.Pre, kdf2.Pre, openEmpty.Pre, Slice.len,
        Nat.add_zero, Nat.zero_add, Nat.sub_zero, Scalar.toNat, Scalar.bound, id, sizeMax,
        Nat.reduceEqDiff, true_and, false_and, ite_true, ite_false, List.drop_zero,
        Slice.toList_toVector] at *
    try simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h_else
    try rw [‹x.toList = _›]
    try rw [‹x_1.toList = _›]
    try rw [‹x_2.toList = _›]
    try rw [‹x_3.toList = _›]
    try rw [‹x_4.toList = _›]
    try rw [‹x_5.toList = _›]
    try simp only [List.length_take, List.length_drop, Vector.length_toList] at *
  all_goals try exact True.intro
  all_goals try omega
  all_goals (try clear hinv; grind only)

end Millipede.Examples.Wg

mp unit
