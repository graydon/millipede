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

open Millipede Millipede.Lib Millipede.Lib.Crypto Millipede.Lib.Crypto.Aead Millipede.Lib.Crypto.Blake2s
  Millipede.Lib.Crypto.X25519 Millipede.Lib.Crypto.Ct

-- Slice-borrowing length identities for arrays and slices.
private theorem slice_vec_eq {α : Type} {m lo n : Nat} {x : List α} {v : Vector α m} :
    (if lo = 0 ∧ n = m then x = v.toList else x = List.take n (List.drop lo v.toList)) ↔
    x = List.take n (List.drop lo v.toList) := by
  by_cases h : lo = 0 ∧ n = m
  · have hlen : List.take m v.toList = v.toList := List.take_of_length_le (by simp)
    simp [h, hlen]
  · simp [h]

private theorem slice_vec_zero {α : Type} {m n : Nat} {x : List α} {v : Vector α m} :
    (if n = m then x = v.toList else x = List.take n v.toList) ↔
    x = List.take n v.toList := by
  by_cases h : n = m
  · have hlen : List.take m v.toList = v.toList := List.take_of_length_le (by simp)
    simp [h, hlen]
  · simp [h]

private theorem slice_list_eq {α : Type} {x v : List α} {k n : Nat} :
    (if k = 0 ∧ n = v.length then x = v else x = List.take n (List.drop k v)) ↔
    x = List.take n (List.drop k v) := by
  by_cases h : k = 0 ∧ n = v.length
  · simp [h]
  · simp [h]

private theorem slice_list_zero {α : Type} {x v : List α} {n : Nat} :
    (if n = v.length then x = v else x = List.take n v) ↔
    x = List.take n v := by
  by_cases h : n = v.length
  · simp [h]
  · simp [h]

-- The four little-endian bytes of the low 32 bits of `v`.
@[expose] public def le4Spec (v : Nat) : List Nat :=
  [v % 256, (v / 256) % 256, (v / 65536) % 256, (v / 16777216) % 256]

/-- Pure `Noise_IKpsk2` transcript hash mix: `BLAKE2s(h || data)`. -/
@[expose] public def mixHashSpec (h data : List Nat) : List Nat :=
  Rfc7693.hash (h ++ data)

/-- Pure `mac1` on `List Nat` byte lists. -/
@[expose] public def mac1NatSpec (pub msg : List Nat) : List Nat :=
  Rfc7693.mac (Rfc7693.hash ("mac1----".toList.map Char.toNat ++ pub)) msg

/-- Public key derived from an abstract DH function. -/
@[expose] public def pkOf (dh : List Nat → List Nat → List Nat) (sk : List Nat) : List Nat :=
  dh sk Rfc7748.basePoint

/-- Pure `Noise_IKpsk2` initiation header: 40-byte prefix, chaining key, and hash. -/
@[expose] public def initHeadSpec (pk : List Nat → List Nat) (peer eph : List Nat)
    (sender : Nat) : List Nat × List Nat × List Nat :=
  let epub := pk eph
  let ck0 := chainStartCkSpec
  let h0 := chainStartHSpec peer
  let msg40 := [1, 0, 0, 0] ++ le4Spec sender ++ epub
  let ck1 := (Rfc7693.kdf ck0 epub 1).head!
  let h1 := mixHashSpec h0 epub
  (msg40, ck1, h1)

/-- Pure `Noise_IKpsk2` DH-mix + AEAD-seal step. -/
@[expose] public def sealPartSpec (dh : List Nat → List Nat → List Nat)
    (dhPriv peer plain ck h : List Nat) : Option (List Nat × List Nat × List Nat) :=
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
@[expose] public def initMsgSpec (dh : List Nat → List Nat → List Nat) (pk : List Nat → List Nat)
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
@[expose] public def consumeRespSpec (dh : List Nat → List Nat → List Nat)
    (pub priv psk eph ck0 h0 resp : List Nat) : Option (List Nat × List Nat) :=
  if resp.length ≠ responseLen then none
  else if (resp.drop 60).take 16 ≠ mac1NatSpec pub (resp.take 60) then none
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

private theorem putLE4_helper (msg : Vector UInt8 256) (pos : Nat) (hpos : pos + 4 ≤ 256)
    (b0 b1 b2 b3 : UInt8) (v : UInt64)
    (h0 : b0.toNat = v.toNat % 256)
    (h1 : b1.toNat = (v >>> 8).toNat % 256)
    (h2 : b2.toNat = (v >>> 16).toNat % 256)
    (h3 : b3.toNat = (v >>> 24).toNat % 256) :
    let m := (((msg.set pos b0).set (pos + 1) b1).set (pos + 2) b2).set (pos + 3) b3
    ((m.toList.drop pos).take 4).map UInt8.toNat = le4Spec v.toNat ∧
      m.toList.take pos = msg.toList.take pos ∧
      m.toList.drop (pos + 4) = msg.toList.drop (pos + 4) := by
  intro m
  refine ⟨?_, ?_, ?_⟩
  · apply List.ext_getElem
    · simp [m, le4Spec]; omega
    · intro i hi1 hi2
      simp only [List.length_map, List.length_take, List.length_drop, Vector.length_toList] at hi1
      have hi4 : i < 4 := by omega
      simp only [List.getElem_map, List.getElem_take, List.getElem_drop, Vector.getElem_toList,
        le4Spec]
      have h1' : b1.toNat = (v.toNat / 256) % 256 := by
        simpa [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] using h1
      have h2' : b2.toNat = (v.toNat / 65536) % 256 := by
        simpa [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] using h2
      have h3' : b3.toNat = (v.toNat / 16777216) % 256 := by
        simpa [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] using h3
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        simp [m, h0, h1', h2', h3']
  · apply List.ext_getElem
    · simp [m]
    · intro i hi1 hi2
      simp only [List.length_take, Vector.length_toList] at hi1
      simp only [List.getElem_take, Vector.getElem_toList, m, Vector.getElem_set]
      repeat (first | rfl | omega | split)
  · apply List.ext_getElem
    · simp [m]
    · intro i hi1 hi2
      simp only [List.length_drop, Vector.length_toList] at hi1
      simp only [List.getElem_drop, Vector.getElem_toList, m, Vector.getElem_set]
      repeat (first | rfl | omega | split)

-- The four little-endian bytes of the low 32 bits of `v` at `pos` in `msg`.
public mp def putLE4 (msg : &mut Arr UInt8 256) (pos : usize) (v : UInt64) requires pos + 4 ≤ 256
    ensures ((msg'.toList.drop pos).take 4).map UInt8.toNat = le4Spec v ∧
      msg'.toList.take pos = msg.toList.take pos ∧
      msg'.toList.drop (pos + 4) = msg.toList.drop (pos + 4) : Unit := do
  msg[pos] := lowByte v
  msg[pos + 1] := lowByte (v >>> 8)
  msg[pos + 2] := lowByte (v >>> 16)
  msg[pos + 3] := lowByte (v >>> 24)

mp prove putLE4 by
  mp_vcgen
  mp_case post =>
    simp only [putLE4.Post, lowByte.Post] at *
    exact putLE4_helper msg pos (by omega) _ _ _ _ v h_lowByte h_lowByte_2 h_lowByte_3 h_lowByte_4
  all_goals
    (try simp only [putLE4.Pre, lowByte.Pre, UInt64.reduceToNat,
      Scalar.toNat_u64, Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *)
    first | done | exact True.intro | omega

private theorem initHead_entry_helper (msg m1 : Vector UInt8 256) (sender : Nat)
    (htake : m1.toList.take 4 =
      ((((msg.set 0 1).set 1 0).set 2 0).set 3 0).toList.take 4)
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
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        simp
  have hsplit : m1.toList.take 8 = m1.toList.take 4 ++ (m1.toList.drop 4).take 4 := by
    rw [← List.take_add (l := m1.toList) (i := 4) (j := 4)]
  rw [hsplit, List.map_append, h4, hdrop]

private theorem initHead_exit_helper (msg : Vector UInt8 256) (epub : Vector UInt8 32)
    (sender : Nat)
    (h8 : (msg.toList.take 8).map UInt8.toNat = [1, 0, 0, 0] ++ le4Spec sender)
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
    (msg : &mut Arr UInt8 256) (ck : &mut Arr UInt8 32) (h : &mut Arr UInt8 32)
    ensures (msg'.toList.take 40).map UInt8.toNat =
        (initHeadSpec (pkOf Rfc7748.x25519) (peer.toList.map UInt8.toNat)
          (eph.toList.map UInt8.toNat) sender).1 ∧
      ck'.toList.map UInt8.toNat =
        (initHeadSpec (pkOf Rfc7748.x25519) (peer.toList.map UInt8.toNat)
          (eph.toList.map UInt8.toNat) sender).2.1 ∧
      h'.toList.map UInt8.toNat =
        (initHeadSpec (pkOf Rfc7748.x25519) (peer.toList.map UInt8.toNat)
          (eph.toList.map UInt8.toNat) sender).2.2 : Unit := do
  let mut start : Arr UInt8 32 := .replicate _ 0
  chainStart (&peer) (&mut start) (&mut h)
  let mut epub : Arr UInt8 32 := .replicate _ 0
  publicKey (&eph) (&mut epub)
  msg[0] := 1
  msg[1] := 0
  msg[2] := 0
  msg[3] := 0
  putLE4 (&mut msg) 4 sender
  for i in 0...<32 invariant pref _ =>
      (msg'.toList.take 8).map UInt8.toNat = [1, 0, 0, 0] ++ le4Spec sender.toNat ∧
      (∀ j (hj : j < 32), j < pref.length → msg'[8 + j] = epub[j]) do
    msg[8 + i] := epub[i]
  kdf1 (&start) (&epub[0...<32]) (&mut ck)
  Blake2s.mixHash (&mut h) (&epub[0...<32])

mp prove initHead by
  mp_vcgen
  mp_case loop_entry =>
    simp only [putLE4.Post] at h_putLE4
    refine ⟨initHead_entry_helper msg _ sender.toNat h_putLE4.2.1 h_putLE4.1, fun j _ hj => by
      simp at hj⟩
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
      | (simp only [initHead.Post, initHeadSpec, pkOf, mixHashSpec, chainStart.Post, publicKey.Post,
           kdf1.Post, Blake2s.mixHash.Post, length_range_usize, ite_true, and_self] at *
         rename_i hx_kdf hx_mix
         rw [hx_kdf] at h_kdf1
         rw [hx_mix] at h_mixHash
         refine ⟨initHead_exit_helper _ _ sender.toNat hinv.1 (fun j hj => hinv.2 j hj hj) |>.trans ?_,
           ?_, ?_⟩
         · rw [h_publicKey]
         · rw [h_chainStart.1, h_publicKey] at h_kdf1
           rw [← h_kdf1]
           rfl
         · rw [h_mixHash, List.map_append, h_chainStart.2, h_publicKey])
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    (try simp_all only [initHead.Pre, chainStart.Pre, publicKey.Pre, putLE4.Pre,
      kdf1.Pre, Blake2s.mixHash.Pre, Slice.len, Vector.length_toList,
      Nat.sub_zero, and_self, ite_true,
      Scalar.toNat_usize, Scalar.bound_usize, sizeMax])
    first | done | exact True.intro | omega

private theorem bool_not_bang {b : Bool} (h : ¬(!b) = true) : b = true := by
  cases b <;> simp_all

private theorem sealPart_slice_helper {out : Vector UInt8 256} {lo hi : Nat}
    {a : Vector UInt8 256} {bv : List UInt8}
    (hle : lo ≤ hi) (hhi : hi ≤ 256) (hbv : bv.length = hi - lo)
    (ha : if lo = 0 ∧ hi - lo = 256 then a.toList = bv
          else a.toList = out.toList.take lo ++ bv ++ out.toList.drop (lo + (hi - lo))) :
    a.toList.take lo = out.toList.take lo ∧
    (a.toList.drop lo).take (hi - lo) = bv ∧
    a.toList.drop hi = out.toList.drop hi := by
  by_cases hfull : lo = 0 ∧ hi - lo = 256
  · rw [ite_eq_left_iff.mpr (fun h => absurd hfull h)] at ha
    rcases hfull with ⟨rfl, hdiff⟩
    have hhi256 : hi = 256 := by omega
    subst hhi256
    refine ⟨by simp, ?_, ?_⟩
    · rw [ha, List.drop_zero, List.take_of_length_le (by omega)]
    · rw [ha, List.drop_of_length_le (by omega), List.drop_of_length_le (by simp)]
  · simp only [hfull, ite_false] at ha
    have hsum : lo + (hi - lo) = hi := by omega
    rw [hsum] at ha
    have htake_len : (out.toList.take lo).length = lo := by simp; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [ha, List.append_assoc, List.take_left' htake_len]
    · rw [ha, List.append_assoc, List.drop_left' htake_len, List.take_left' hbv]
    · rw [ha, List.drop_append_of_le_length (by simp [htake_len, hbv]; omega)]
      simp [htake_len, hbv]
      omega

private theorem sealPart_seal_rewrite {k' h_vec : Vector UInt8 32}
    {x_h x_pt b_out plain_list : List UInt8} {n : Nat}
    (hx_h : x_h = h_vec.toList) (hx_pt : x_pt = plain_list)
    (hn : n = x_pt.length + 16)
    (hseal : (b_out.take n).map UInt8.toNat =
      Rfc8439.aeadSeal (k'.toList.map UInt8.toNat) (wgNonceSpec (UInt64.toNat 0))
        (x_h.map UInt8.toNat) (x_pt.map UInt8.toNat)) :
    (b_out.take ((plain_list.map UInt8.toNat).length + 16)).map UInt8.toNat =
      Rfc8439.aeadSeal (k'.toList.map UInt8.toNat) (wgNonceSpec 0)
        (h_vec.toList.map UInt8.toNat) (plain_list.map UInt8.toNat) := by
  subst hx_h
  subst hx_pt
  subst hn
  rw [List.length_map]
  exact hseal

private theorem sealPart_mix_rewrite {h' h_vec : Vector UInt8 32}
    {x_mix b_out : List UInt8}
    (hx_mix : x_mix = b_out)
    (hmix : h'.toList.map UInt8.toNat = Rfc7693.hash ((h_vec.toList ++ x_mix).map UInt8.toNat)) :
    h'.toList.map UInt8.toNat =
      mixHashSpec (h_vec.toList.map UInt8.toNat) (b_out.map UInt8.toNat) := by
  subst hx_mix
  unfold mixHashSpec
  rw [← List.map_append]
  exact hmix

private theorem sealPart_post_helper {dhPriv peer plain ck h : List Nat}
    {out_slice : List UInt8} {ck' k' : Vector UInt8 32} {h' : Vector UInt8 32}
    (h_nz : isZeroBytes (Rfc7748.x25519 dhPriv peer) = false)
    (h_kdf : [ck'.toList.map UInt8.toNat, k'.toList.map UInt8.toNat] =
      Rfc7693.kdf ck (Rfc7748.x25519 dhPriv peer) 2)
    (h_seal : (out_slice.take (plain.length + 16)).map UInt8.toNat =
      Rfc8439.aeadSeal (k'.toList.map UInt8.toNat) (wgNonceSpec 0) h plain)
    (h_len : out_slice.length = plain.length + 16)
    (h_mix : h'.toList.map UInt8.toNat =
      mixHashSpec h (out_slice.map UInt8.toNat)) :
    ∃ ct ck's h's,
      sealPartSpec Rfc7748.x25519 dhPriv peer plain ck h = some (ct, ck's, h's) ∧
      out_slice.map UInt8.toNat = ct ∧
      ck'.toList.map UInt8.toNat = ck's ∧
      h'.toList.map UInt8.toNat = h's := by
  have htake : out_slice.take (plain.length + 16) = out_slice :=
    List.take_of_length_le (by omega)
  rw [htake] at h_seal
  have hkdf_ck : ck'.toList.map UInt8.toNat = (Rfc7693.kdf ck (Rfc7748.x25519 dhPriv peer) 2)[0]! := by
    rw [← h_kdf]; rfl
  have hkdf_k : k'.toList.map UInt8.toNat = (Rfc7693.kdf ck (Rfc7748.x25519 dhPriv peer) 2)[1]! := by
    rw [← h_kdf]; rfl
  refine ⟨_, _, mixHashSpec h (Rfc8439.aeadSeal (k'.toList.map UInt8.toNat) (wgNonceSpec 0) h plain),
    ?_, h_seal, hkdf_ck, ?_⟩
  · unfold sealPartSpec
    rw [ite_eq_right_iff.mpr (fun h => by simp [h] at h_nz)]
    dsimp only
    rw [← hkdf_ck, ← hkdf_k]
  · rw [h_mix, h_seal]

-- Mix `dhPriv` and `peer` into `ck` and `k`, seal `plain` into `out[lo...<hi]` and mix into `h`.
public mp def sealPart (dhPriv : &Arr (Secret UInt8) 32) (peer : &Arr UInt8 32) (plain : &[UInt8])
    (out : &mut Arr UInt8 256) (lo hi : usize)
    (ck : &mut Arr (Secret UInt8) 32) (h : &mut Arr UInt8 32)
    (k : &mut Arr (Secret UInt8) 32)
    requires lo ≤ hi ∧ hi ≤ 256 ∧ plain.len + 16 = hi - lo
    ensures result = true →
      ∃ ct ck's h's,
        sealPartSpec Rfc7748.x25519 (dhPriv.toList.map UInt8.toNat) (peer.toList.map UInt8.toNat)
          (plain.toList.map UInt8.toNat) (ck.toList.map UInt8.toNat) (h.toList.map UInt8.toNat) =
          some (ct, ck's, h's) ∧
        out'.toList.take lo = out.toList.take lo ∧
        ((out'.toList.drop lo).take (hi - lo)).map UInt8.toNat = ct ∧
        out'.toList.drop hi = out.toList.drop hi ∧
        ck'.toList.map UInt8.toNat = ck's ∧
        h'.toList.map UInt8.toNat = h's : Bool := do
  if !mixDh (&mut ck) (&mut k) (&dhPriv) (&peer) then
    return false
  if !sealMsg (&k) 0 (&h[0...<32]) plain (&mut out[lo...<hi]) then
    return false
  Blake2s.mixHash (&mut h) (&out[lo...<hi])
  return true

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
      | (simp only [sealPart.Post, mixDh.Post, sealMsg.Post, Blake2s.mixHash.Post,
           Slice.toList_ofVector, Slice.toList_toVector, Slice.len, slice_vec_eq,
           ite_true, and_self, Nat.sub_zero, List.drop_zero] at *
         intro _
         rename_i ha_slice _ _ _h' hx_h hx_pt hx_out hx_mix _
         have _hmix_nz := h_mixDh.1.mp (bool_not_bang h_else)
         have _hmix_kdf := h_mixDh.2.1 (bool_not_bang h_else)
         have hseal := h_sealMsg (bool_not_bang h_else_2)
         clear h_mixDh h_sealMsg
         have h_len_bv : (List.take (hi - lo) (List.drop lo out.toList)).length = hi - lo := by
           simp only [List.length_take, List.length_drop, Vector.length_toList]
           omega
         have h_slice := sealPart_slice_helper h_pre.1 h_pre.2.1
           (by rw [Vector.length_toList, hx_out]; exact h_len_bv) ha_slice
         have hseal' := sealPart_seal_rewrite hx_h hx_pt rfl hseal
         have hseal'' :=
           (congrArg (fun l => (l.take ((plain.toList.map UInt8.toNat).length + 16)).map UInt8.toNat)
             h_slice.2.1).trans hseal'
         have h_mix' := sealPart_mix_rewrite hx_mix h_mixHash
         have h_len_plain : plain.toList.length + 16 = hi - lo := by
           simpa [Slice.len] using h_pre.2.2.1
         have h_len_b : (List.take (hi - lo) (List.drop lo a.toList)).length =
             (plain.toList.map UInt8.toNat).length + 16 := by
           simp only [List.length_take, List.length_drop, Vector.length_toList, List.length_map]
           omega
         have hp := sealPart_post_helper _hmix_nz _hmix_kdf hseal'' h_len_b h_mix'
         rcases hp with ⟨ct, ck's, h's, hspec, hct, hck, hh⟩
         exact ⟨ct, ck's, h's, hspec, h_slice.1, hct, h_slice.2.2, hck, hh⟩)
  all_goals
    (try clear h_mixDh)
    (try clear h_sealMsg)
    (try simp only [sealPart.Pre, sealMsg.Pre, mixDh.Pre, Blake2s.mixHash.Pre,
      Slice.toList_ofVector, Slice.toList_toVector, Slice.len, Vector.length_toList,
      Nat.zero_add, Nat.sub_zero, slice_vec_eq, List.drop_zero, and_self, ite_true, sizeMax] at *)
    (try simp_all only [Vector.length_toList, List.length_take, List.length_drop])
  all_goals
    (try refine ⟨?_, ?_⟩)
  all_goals
    (try refine ⟨?_, ?_⟩)
  all_goals
    (try refine ⟨?_, ?_⟩)
  all_goals first | done | rfl | exact True.intro | (exfalso; simp_all; done) | omega

private theorem initMsgSpec_step
    {dh : List Nat → List Nat → List Nat} {pk : List Nat → List Nat}
    {peer pub priv eph ts : List Nat} {sender : Nat}
    {msg40 ck1s h1s ct1 ck2s h2s ct2 ck3s h3s : List Nat}
    (h_ih : initHeadSpec pk peer eph sender = (msg40, ck1s, h1s))
    (h_s1 : sealPartSpec dh eph peer pub ck1s h1s = some (ct1, ck2s, h2s))
    (h_s2 : sealPartSpec dh priv peer ts ck2s h2s = some (ct2, ck3s, h3s)) :
    initMsgSpec dh pk peer pub priv eph sender ts =
      some ((msg40 ++ ct1 ++ ct2) ++ mac1NatSpec peer (msg40 ++ ct1 ++ ct2) ++ List.replicate 16 0, ck3s, h3s) := by
  unfold initMsgSpec
  rw [h_ih]
  dsimp only
  rw [h_s1]
  dsimp only
  rw [h_s2]

private theorem initiation_post_helper
    {peer pub priv eph ts : List Nat} {sender : Nat}
    {m_head : Vector UInt8 256} {ck1 h1 : Vector UInt8 32}
    {m_s1 : Vector UInt8 256} {ck2 h2 : Vector UInt8 32}
    {m_s2 : Vector UInt8 256} {ck3 h3 : Vector UInt8 32}
    {mac : Vector UInt8 16} {m_fin : Vector UInt8 256}
    (h_head40 : (m_head.toList.take 40).map UInt8.toNat = (initHeadSpec (pkOf Rfc7748.x25519) peer eph sender).1)
    (h_head_ck : ck1.toList.map UInt8.toNat = (initHeadSpec (pkOf Rfc7748.x25519) peer eph sender).2.1)
    (h_head_h : h1.toList.map UInt8.toNat = (initHeadSpec (pkOf Rfc7748.x25519) peer eph sender).2.2)
    {ct1 ck2s h2s}
    (h_s1_spec : sealPartSpec Rfc7748.x25519 eph peer pub (ck1.toList.map UInt8.toNat) (h1.toList.map UInt8.toNat) =
      some (ct1, ck2s, h2s))
    (h_s1_pre : m_s1.toList.take 40 = m_head.toList.take 40)
    (h_s1_ct : ((m_s1.toList.drop 40).take 48).map UInt8.toNat = ct1)
    (h_s1_ck : ck2.toList.map UInt8.toNat = ck2s)
    (h_s1_h : h2.toList.map UInt8.toNat = h2s)
    {ct2 ck3s h3s}
    (h_s2_spec : sealPartSpec Rfc7748.x25519 priv peer ts (ck2.toList.map UInt8.toNat) (h2.toList.map UInt8.toNat) =
      some (ct2, ck3s, h3s))
    (h_s2_pre : m_s2.toList.take 88 = m_s1.toList.take 88)
    (h_s2_ct : ((m_s2.toList.drop 88).take 28).map UInt8.toNat = ct2)
    (h_s2_ck : ck3.toList.map UInt8.toNat = ck3s)
    (h_s2_h : h3.toList.map UInt8.toNat = h3s)
    (h_mac : mac.toList.map UInt8.toNat = mac1NatSpec peer ((m_s2.toList.take 116).map UInt8.toNat))
    (h_fin_pre : ∀ j (hj : j < 116), m_fin[j] = m_s2[j])
    (h_fin_rest : ∀ j (hj : j < 16), m_fin[116 + j] = mac[j] ∧ m_fin[132 + j] = 0) :
    ∃ msg148 ck's h's,
      initMsgSpec Rfc7748.x25519 (pkOf Rfc7748.x25519) peer pub priv eph sender ts =
        some (msg148, ck's, h's) ∧
      (m_fin.toList.take initiationLen).map UInt8.toNat = msg148 ∧
      ck3.toList.map UInt8.toNat = ck's ∧
      h3.toList.map UInt8.toNat = h's := by
  rw [h_head_ck, h_head_h] at h_s1_spec
  rw [h_s1_ck, h_s1_h] at h_s2_spec
  have hm88 : (m_s2.toList.take 88).map UInt8.toNat =
      (initHeadSpec (pkOf Rfc7748.x25519) peer eph sender).1 ++ ct1 := by
    have hsplit : m_s2.toList.take 88 = m_s2.toList.take 40 ++ (m_s2.toList.drop 40).take 48 := by
      rw [← List.take_add (l := m_s2.toList) (i := 40) (j := 48)]
    have h40 : m_s2.toList.take 40 = m_head.toList.take 40 := by
      calc m_s2.toList.take 40 = (m_s2.toList.take 88).take 40 := by rw [List.take_take]; rfl
        _ = (m_s1.toList.take 88).take 40 := by rw [h_s2_pre]
        _ = m_s1.toList.take 40 := by rw [List.take_take]; rfl
        _ = m_head.toList.take 40 := h_s1_pre
    have h48 : (m_s2.toList.drop 40).take 48 = (m_s1.toList.drop 40).take 48 := by
      have h1 : (m_s2.toList.take 88).drop 40 = (m_s1.toList.take 88).drop 40 := by rw [h_s2_pre]
      simp only [List.drop_take] at h1
      exact h1
    rw [hsplit, List.map_append, h40, h48, h_head40, h_s1_ct]
  have hm116 : (m_s2.toList.take 116).map UInt8.toNat =
      (initHeadSpec (pkOf Rfc7748.x25519) peer eph sender).1 ++ ct1 ++ ct2 := by
    have hsplit : m_s2.toList.take 116 = m_s2.toList.take 88 ++ (m_s2.toList.drop 88).take 28 := by
      rw [← List.take_add (l := m_s2.toList) (i := 88) (j := 28)]
    rw [hsplit, List.map_append, hm88, h_s2_ct]
  have hm_mac : ((m_fin.toList.drop 116).take 16).map UInt8.toNat = mac.toList.map UInt8.toNat := by
    apply congrArg (List.map UInt8.toNat)
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, Vector.length_toList]
      decide
    · intro i hi1 _
      simp only [List.length_take, List.length_drop, Vector.length_toList] at hi1
      have hi16 : i < 16 := Nat.lt_of_lt_of_le hi1 (Nat.min_le_left _ _)
      simp only [List.getElem_take, List.getElem_drop, Vector.getElem_toList]
      exact (h_fin_rest i hi16).1
  have hm_zero : ((m_fin.toList.drop 132).take 16).map UInt8.toNat = List.replicate 16 0 := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_take, List.length_drop, Vector.length_toList,
        List.length_replicate]
      decide
    · intro i hi1 _
      simp only [List.length_map, List.length_take, List.length_drop, Vector.length_toList] at hi1
      have hi16 : i < 16 := Nat.lt_of_lt_of_le hi1 (Nat.min_le_left _ _)
      simp only [List.getElem_map, List.getElem_take, List.getElem_drop, Vector.getElem_toList,
        List.getElem_replicate]
      rw [(h_fin_rest i hi16).2]
      rfl
  have h_fin_take : m_fin.toList.take 116 = m_s2.toList.take 116 := by
    apply List.ext_getElem
    · simp only [List.length_take, Vector.length_toList]
    · intro i hi1 _
      simp only [List.length_take, Vector.length_toList] at hi1
      simp only [List.getElem_take, Vector.getElem_toList]
      exact h_fin_pre i (Nat.lt_of_lt_of_le hi1 (Nat.min_le_left _ _))
  refine ⟨((initHeadSpec (pkOf Rfc7748.x25519) peer eph sender).1 ++ ct1 ++ ct2) ++
    mac1NatSpec peer ((initHeadSpec (pkOf Rfc7748.x25519) peer eph sender).1 ++ ct1 ++ ct2) ++
    List.replicate 16 0, ck3s, h3s, initMsgSpec_step rfl h_s1_spec h_s2_spec, ?_, h_s2_ck, h_s2_h⟩
  have hs1 : m_fin.toList.take initiationLen =
      m_fin.toList.take 116 ++ (m_fin.toList.drop 116).take 16 ++ (m_fin.toList.drop 132).take 16 := by
    change m_fin.toList.take 148 = _
    rw [show (148 : Nat) = 132 + 16 by rfl, List.take_add,
      show (132 : Nat) = 116 + 16 by rfl, List.take_add]
  have hm_mac' : ((m_fin.toList.drop 116).take 16).map UInt8.toNat =
      mac1NatSpec peer ((initHeadSpec (pkOf Rfc7748.x25519) peer eph sender).1 ++ ct1 ++ ct2) :=
    hm_mac.trans (h_mac.trans (congrArg (mac1NatSpec peer) hm116))
  have h_lhs : (m_fin.toList.take initiationLen).map UInt8.toNat =
      ((m_s2.toList.take 116).map UInt8.toNat ++ ((m_fin.toList.drop 116).take 16).map UInt8.toNat) ++
        ((m_fin.toList.drop 132).take 16).map UInt8.toNat := by
    rw [hs1, List.map_append, List.map_append, h_fin_take]
  exact h_lhs.trans (congr (congrArg (· ++ ·) (congr (congrArg (· ++ ·) hm116) hm_mac')) hm_zero)

-- Write the initiation of 148 bytes into `msg` with the sender's index `sender`, the ephemeral
-- private key `eph`, the static private key `priv` and the TAI64N timestamp `ts`, and keep the
-- chaining key in `ckOut` and the hash in `h` for the response. False when a shared secret is
-- zero.
public mp def initiation (keys : &Statics) (priv eph : &Arr (Secret UInt8) 32) (sender : UInt64)
    (ts : &Arr UInt8 12) (ckOut : &mut Arr (Secret UInt8) 32) (h : &mut Arr UInt8 32)
    (msg : &mut Arr UInt8 256)
    ensures result = true →
      ∃ msg148 ck's h's,
        initMsgSpec Rfc7748.x25519 (pkOf Rfc7748.x25519) (keys.peer.toList.map UInt8.toNat)
          (keys.pub.toList.map UInt8.toNat) (priv.toList.map UInt8.toNat)
          (eph.toList.map UInt8.toNat) sender (ts.toList.map UInt8.toNat) =
          some (msg148, ck's, h's) ∧
        (msg'.toList.take initiationLen).map UInt8.toNat = msg148 ∧
        ckOut'.toList.map UInt8.toNat = ck's ∧
        h'.toList.map UInt8.toNat = h's : Bool := do
  let mut ck0 : Arr UInt8 32 := .replicate _ 0
  initHead (&keys.peer) (&eph) sender (&mut msg) (&mut ck0) (&mut h)
  let mut ck : Arr (Secret UInt8) 32 := .replicate _ 0
  for i in 0...<32 invariant pref _ =>
      ∀ j (hj : j < 32), j < pref.length → ck'[j] = ck0[j] do
    ck[i] := ck0[i]
  let mut k : Arr (Secret UInt8) 32 := .replicate _ 0
  if !sealPart (&eph) (&keys.peer) (&keys.pub[0...<32]) (&mut msg) 40 88
      (&mut ck) (&mut h) (&mut k) then
    return false
  if !sealPart (&priv) (&keys.peer) (&ts[0...<12]) (&mut msg) 88 116
      (&mut ck) (&mut h) (&mut k) then
    return false
  ckOut := ck
  let mut m : Arr UInt8 16 := .replicate _ 0
  mac1 (&keys.peer) (&msg[0...<116]) (&mut m)
  for i in 0...<16 invariant pref _ =>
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
    first
      | (exfalso; simp only [List.length_nil] at *; omega)
      | exact ⟨fun j _ => rfl, fun j _ hj => by simp at hj⟩
  mp_case loop_step =>
    first
      | (obtain ⟨rfl, -⟩ := Range.split_usize hsplit
         intro j hj hl
         simp only [List.length_append, List.length_singleton] at hl
         rw [Vector.getElem_set]
         split
         · subst_vars; rfl
         · exact hinv j hj (by omega))
      | (obtain ⟨rfl, -⟩ := Range.split_usize hsplit
         simp only [List.length_append, List.length_singleton] at *
         refine ⟨fun j hj => ?_, fun j hj hl => ?_⟩
         · rw [Vector.getElem_set]
           split
           · omega
           · rw [Vector.getElem_set]
             split
             · omega
             · exact hinv.1 j hj
         · rw [Vector.getElem_set]
           split
           · omega
           · rw [Vector.getElem_set]
             split
             · have h_eq : pref.length = j := by omega
               subst h_eq
               refine ⟨rfl, ?_⟩
               rw [Vector.getElem_set]
               split
               · rfl
               · omega
             · have hprev := hinv.2 j hj (by omega)
               refine ⟨hprev.1, ?_⟩
               rw [Vector.getElem_set]
               split
               · omega
               · rw [Vector.getElem_set]
                 split
                 · omega
                 · exact hprev.2)
  mp_case loop_exit.i.else.else =>
    first
      | (exfalso; omega)
      | (simp only [sizeMax]; omega)
      | (simp only [initiation.Post, initHead.Post, sealPart.Post, mac1.Post,
           length_range_usize, ite_true, and_self, Nat.sub_zero, List.drop_zero] at *
         intro _
         rename_i hinv_ck hx1 hx2 hx3 _
         have hck_eq : ck' = _ := Vector.ext fun j hj => hinv_ck j hj hj
         have hs1 := h_sealPart (bool_not_bang h_else)
         have hs2 := h_sealPart_2 (bool_not_bang h_else_2)
         rcases hs1 with ⟨ct1, ck2s, h2s, hs1_spec, hs1_pre, hs1_ct, _, hs1_ck, hs1_h⟩
         rcases hs2 with ⟨ct2, ck3s, h3s, hs2_spec, hs2_pre, hs2_ct, _, hs2_ck, hs2_h⟩
         rw [hck_eq] at hs1_spec
         rw [hx3] at h_mac1
         rw [hx1] at hs1_spec
         rw [hx2] at hs2_spec
         have h_mac1' := h_mac1
         simp only [mac1Spec] at h_mac1'
         exact initiation_post_helper h_initHead.1 h_initHead.2.1 h_initHead.2.2
           hs1_spec hs1_pre hs1_ct hs1_ck hs1_h
           hs2_spec hs2_pre hs2_ct hs2_ck hs2_h
           h_mac1'
           hinv.1 (fun j hj => hinv.2 j hj hj))
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals (
    (try clear h_initHead)
    (try clear h_sealPart)
    (try clear h_sealPart_1)
    (try clear h_mac1)
    (try simp only [initiation.Pre, sealPart.Pre, mac1.Pre,
      Slice.len, Nat.zero_add, Nat.sub_zero,
      slice_vec_zero, List.drop_zero, true_and, ite_true,
      Scalar.toNat, Scalar.bound, id, sizeMax] at *)
    (try simp only [List.length_take, Vector.length_toList] at *)
    first | done | exact True.intro | omega |
      (simp_all only [List.length_take, Vector.length_toList];
       first | done | exact True.intro | decide | omega))

-- Open the empty message `tag` of the response under `k` with the additional data that is the
-- hash `h` with `τ` mixed into it: whether its tag holds. The hash is released, since the
-- responder computes it from the same values and it is only additional data, and the empty
-- plaintext is written into a slice of a local array, which only a function that releases may lend.
public mp def openEmpty (h : &Arr UInt8 32) (tau : &Arr (Secret UInt8) 32)
    (k : &Arr (Secret UInt8) 32) (tag : &[UInt8])
    requires tag.len = 16
    ensures result = true ↔
      (Rfc8439.aeadOpen (k.toList.map UInt8.toNat) (wgNonceSpec 0)
        (mixHashSpec (h.toList.map UInt8.toNat) (tau.toList.map UInt8.toNat))
        [] (tag.toList.map UInt8.toNat)).isSome : Bool := do
  let mut mixed : Arr (Secret UInt8) 32 := .replicate _ 0
  for i in 0...<32 invariant pref _ =>
      ∀ j (hj : j < 32), j < pref.length → mixed'[j] = h[j] do
    mixed[i] := h[i]
  Blake2s.mixHash (&mut mixed) (&tau[0...<32])
  let mut aad : Arr UInt8 32 := .replicate _ 0
  for i in 0...<32 invariant pref _ =>
      ∀ j (hj : j < 32), j < pref.length → aad'[j] = mixed[j] do
    aad[i] := declassify mixed[i]
  let mut none : Arr (Secret UInt8) 1 := #v[0]
  if openMsg (&k) 0 (&aad[0...<32]) (&tag[0...<0]) tag (&mut none[0...<0]) then
    return true
  else
    return false

mp prove openEmpty by
  mp_vcgen
  mp_case loop_entry =>
    first
      | (exfalso; simp only [List.length_nil] at *; omega)
      | (exact fun j _ hj => by simp only [List.length_nil] at hj; omega)
  mp_case loop_step =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    intro j hj hl
    simp only [List.length_append, List.length_singleton] at hl
    rw [Vector.getElem_set]
    split
    · subst_vars; rfl
    · exact hinv j hj (by omega)
  mp_case pre.Millipede.Lib.Crypto.Blake2s.mixHash =>
    simp only [Blake2s.mixHash.Pre, Slice.len] at *
    rw [‹x.toList = _›]
    simp
  mp_case loop_exit.i.then =>
    have h_tag16 : tag.toList.length = 16 := by simpa [openEmpty.Pre, Slice.len] using h_pre
    simp only [openEmpty.Post, openMsg.Post, Blake2s.mixHash.Post,
      h_tag16, Nat.reduceEqDiff, ite_true, ite_false, and_self, true_and,
      Nat.add_zero, Nat.sub_zero, List.drop_zero, List.take_zero,
      length_range_usize] at *
    rename_i hx_aad hx_pt hx_tag hx_out _ha_eq
    have hx_tau : _ = tau.toList := ‹_ = tau.toList›
    rw [hx_aad, hx_pt, hx_tag, hx_out] at h_openMsg
    rw [hx_tau] at h_mixHash
    have ha_vec : aad' = _ := Vector.ext fun j hj => hinv j hj hj
    have hm_vec : _ = h := Vector.ext fun j hj =>
      ‹∀ (j : Nat) (hj : j < 32), j < 32 → _[j] = h[j]› j hj hj
    rw [ha_vec, h_mixHash, hm_vec, List.map_append] at h_openMsg
    have hres : (Rfc8439.aeadOpen (List.map UInt8.toNat k.toList) (wgNonceSpec (UInt64.toNat 0))
        (mixHashSpec (List.map UInt8.toNat h.toList) (List.map UInt8.toNat tau.toList)) []
        (List.map UInt8.toNat tag.toList)).isSome = true := by
      simpa [mixHashSpec, Slice.toList_toVector] using h_openMsg.1.mp h_then
    exact ⟨fun _ => hres, fun _ => True.intro⟩
  mp_case loop_exit.i.else =>
    have h_tag16 : tag.toList.length = 16 := by simpa [openEmpty.Pre, Slice.len] using h_pre
    simp only [openEmpty.Post, openMsg.Post, Blake2s.mixHash.Post,
      h_tag16, Nat.reduceEqDiff, ite_true, ite_false, and_self, true_and,
      Nat.add_zero, Nat.sub_zero, List.drop_zero, List.take_zero,
      length_range_usize] at *
    rename_i hx_aad hx_pt hx_tag hx_out _ha_eq
    have hx_tau : _ = tau.toList := ‹_ = tau.toList›
    rw [hx_aad, hx_pt, hx_tag, hx_out] at h_openMsg
    rw [hx_tau] at h_mixHash
    have ha_vec : aad' = _ := Vector.ext fun j hj => hinv j hj hj
    have hm_vec : _ = h := Vector.ext fun j hj =>
      ‹∀ (j : Nat) (hj : j < 32), j < 32 → _[j] = h[j]› j hj hj
    rw [ha_vec, h_mixHash, hm_vec, List.map_append] at h_openMsg
    exact ⟨fun h_eq => by simp at h_eq, fun h_is =>
      absurd (h_openMsg.1.mpr (by simpa [mixHashSpec, Slice.toList_toVector] using h_is)) h_else⟩
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    (try have h_tag16 : tag.toList.length = 16 := by simpa [openEmpty.Pre, Slice.len] using h_pre)
    (try have h_0_16 : (0 : Nat) ≠ 16 := by decide)
    (try have := tag.bounded)
    (try simp only [openEmpty.Pre, openMsg.Pre,
      Slice.toList_ofVector, Slice.toList_toVector,
      Slice.len, Vector.length_toList, Nat.add_zero, Nat.zero_add, Nat.sub_zero,
      Nat.reduceEqDiff, List.drop_zero, List.take_zero,
      true_and, and_self, ite_true, ite_false, Nat.zero_le, not_true, sizeMax] at *)
    (try simp_all only [Vector.length_toList, List.length_nil, ite_false])
  all_goals
    (try refine ⟨?_, ?_⟩)
  all_goals
    (try refine ⟨?_, ?_⟩)
  all_goals
    (try refine ⟨?_, ?_⟩)
  all_goals first | done | rfl | exact True.intro | (try omega)

-- Mix the shared secret of `priv` and `pub` into the chaining key `ck`: false, with `ck` as it
-- was, when it is zero.
public mp def mixDh1 (ck : &mut Arr (Secret UInt8) 32) (priv : &Arr (Secret UInt8) 32)
    (pub : &Arr UInt8 32)
    ensures (result = true ↔
        isZeroBytes (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (pub.toList.map UInt8.toNat)) =
          false) ∧
      (result = true →
        ck'.toList.map UInt8.toNat =
          (Rfc7693.kdf (ck.toList.map UInt8.toNat)
            (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (pub.toList.map UInt8.toNat)) 1).head!) ∧
      (result = false → ck' = ck) : Bool := do
  let mut dh : Arr (Secret UInt8) 32 := .replicate _ 0
  x25519 (&mut dh) (&priv) (&pub)
  if isZero (&dh) then
    return false
  let prev : Arr (Secret UInt8) 32 := ck
  kdf1 (&prev) (&dh[0...<32]) (&mut ck)
  return true

private theorem mixDh1_then_helper {ck priv pub dh : Vector UInt8 32}
    (hx : dh.toList.map UInt8.toNat =
      Rfc7748.x25519 (priv.toList.map UInt8.toNat) (pub.toList.map UInt8.toNat))
    (hz : ∀ i (hi : i < 32), dh[i] = 0) :
    mixDh1.Post ck priv pub false ck := by
  have htrue : isZeroBytes
      (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (pub.toList.map UInt8.toNat)) = true := by
    rw [← hx]; exact isZero_bytes_true hz
  exact ⟨by simp [htrue], fun h => by simp at h, fun _ => rfl⟩

private theorem mixDh1_else_helper {ck priv pub dh ck' : Vector UInt8 32}
    (hx : dh.toList.map UInt8.toNat =
      Rfc7748.x25519 (priv.toList.map UInt8.toNat) (pub.toList.map UInt8.toNat))
    (hnz : ∃ i, ∃ (hi : i < 32), ¬ dh[i] = 0)
    (hkdf : ck'.toList.map UInt8.toNat =
      (Rfc7693.kdf (ck.toList.map UInt8.toNat) (dh.toList.map UInt8.toNat) 1).head!) :
    mixDh1.Post ck priv pub true ck' := by
  have hfalse : isZeroBytes
      (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (pub.toList.map UInt8.toNat)) = false := by
    rw [← hx]; exact isZero_bytes_false hnz
  exact ⟨by simp [hfalse], fun _ => by rw [← hx]; exact hkdf, fun h => by simp at h⟩

mp prove mixDh1 by
  mp_vcgen
  mp_case post.then =>
    simp only [x25519.Post, isZero.Post] at h_x25519 h_isZero
    exact mixDh1_then_helper h_x25519 fun i hi => by
      have h2 := (decide_eq_true_eq.mp (h_isZero.symm.trans h_then)) i hi
      rwa [getElem!_pos _ i hi] at h2
  mp_case post.else =>
    first
      | (exfalso; omega)
      | (simp only [sizeMax]; omega)
      | (simp only [x25519.Post, isZero.Post, kdf1.Post, Nat.sub_zero] at *
         refine mixDh1_else_helper h_x25519 ?_ ?_
         · have h2 := decide_eq_false_iff_not.mp (h_isZero.symm.trans (Bool.eq_false_iff.mpr h_else))
           exact Classical.byContradiction fun h_none => h2 fun i hi => by
             rw [getElem!_pos _ i hi]
             exact Classical.byContradiction fun hne => h_none ⟨i, hi, hne⟩
         · rw [‹x.toList = _›] at h_kdf1
           rw [← h_kdf1]; rfl)
  all_goals
    (try simp only [mixDh1.Pre, x25519.Pre, isZero.Pre, kdf1.Pre, Slice.len] at *)
    (try (rw [‹x.toList = _›]; simp))
    first | done | exact True.intro | decide | omega

private theorem consume_mac_helper {resp : List UInt8} {mac : Vector UInt8 16}
    (hlen : resp.length = responseLen)
    (hsame : ∀ j (hj : j < 16), mac[j] = resp[60 + j]!) :
    ((resp.map UInt8.toNat).drop 60).take 16 = mac.toList.map UInt8.toNat := by
  congr 1
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop, List.length_map, hlen, responseLen, Vector.length_toList]
  · intro i hi1 hi2
    have hi16 : i < 16 := by simp [hlen, responseLen] at hi1; omega
    simp only [List.getElem_take, List.getElem_drop]
    have h1 := (hsame i hi16).symm
    have hlt1 : 60 + i < resp.length := by rw [hlen]; simp [responseLen]; omega
    rw [getElem!_pos _ (60 + i) hlt1] at h1
    simpa [Vector.getElem_toList] using congrArg UInt8.toNat h1

private theorem consume_mac_ne_helper {resp : List UInt8} {mac : Vector UInt8 16}
    (hlen : resp.length = responseLen)
    (hne : ∃ j, ∃ (hj : j < 16), mac[j] ≠ resp[60 + j]!) :
    ((resp.map UInt8.toNat).drop 60).take 16 ≠ mac.toList.map UInt8.toNat := by
  intro heq
  rcases hne with ⟨j, hj, hne⟩
  have hget : (((resp.map UInt8.toNat).drop 60).take 16)[j]! = (mac.toList.map UInt8.toNat)[j]! := by
    rw [heq]
  have hlt : 60 + j < resp.length := by rw [hlen]; simp [responseLen]; omega
  rw [getElem!_pos _ j (by simp [List.length_take, List.length_drop, List.length_map, hlen, responseLen]; omega),
      getElem!_pos _ j (by simp [List.length_map, Vector.length_toList]; omega)] at hget
  simp only [List.getElem_take, List.getElem_drop, List.getElem_map, Vector.getElem_toList] at hget
  rw [getElem!_pos _ (60 + j) hlt] at hne
  exact hne (UInt8.toNat_inj.mp (by simpa using hget.symm))

private theorem consume_epr_helper {resp : List UInt8} {epr : Vector UInt8 32}
    (hlen : resp.length = responseLen)
    (hepr : ∀ i (hi : i < 32), epr[i] = resp[12 + i]!) :
    epr.toList.map UInt8.toNat = ((resp.map UInt8.toNat).drop 12).take 32 := by
  rw [← List.map_drop, ← List.map_take]
  apply congrArg (List.map UInt8.toNat)
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop, hlen, responseLen, Vector.length_toList]
  · intro i hi1 hi2
    simp only [Vector.length_toList] at hi1
    simp only [Vector.getElem_toList, List.getElem_take, List.getElem_drop]
    have h1 := hepr i hi1
    have hlt : 12 + i < resp.length := by rw [hlen]; simp [responseLen]; omega
    rwa [getElem!_pos _ (12 + i) hlt] at h1

private theorem consume_false_mac_helper
    {pub priv psk eph ck0 h0 resp : List Nat}
    (hlen : resp.length = responseLen)
    (hmac_ne : (resp.drop 60).take 16 ≠ mac1NatSpec pub (resp.take 60)) :
    consumeRespSpec Rfc7748.x25519 pub priv psk eph ck0 h0 resp = none := by
  unfold consumeRespSpec
  rw [ite_eq_right_iff.mpr (fun h => absurd hlen h)]
  dsimp only
  rw [ite_eq_left_iff.mpr (fun h => absurd hmac_ne h)]

private theorem consume_false_nz1_helper
    {pub priv psk eph ck0 h0 resp epr ck1 : List Nat}
    (hlen : resp.length = responseLen)
    (hmac : (resp.drop 60).take 16 = mac1NatSpec pub (resp.take 60))
    (hepr : epr = (resp.drop 12).take 32)
    (hck1 : ck1 = (Rfc7693.kdf ck0 epr 1).head!)
    (hz1 : isZeroBytes (Rfc7748.x25519 eph epr) = true) :
    consumeRespSpec Rfc7748.x25519 pub priv psk eph ck0 h0 resp = none := by
  unfold consumeRespSpec
  rw [ite_eq_right_iff.mpr (fun h => absurd hlen h),
      ite_eq_right_iff.mpr (fun h => absurd hmac h)]
  dsimp only
  rw [← hepr, ← hck1, ite_eq_left_iff.mpr (fun h => absurd hz1 h)]

private theorem consume_false_nz2_helper
    {pub priv psk eph ck0 h0 resp epr ck1 ck2 : List Nat}
    (hlen : resp.length = responseLen)
    (hmac : (resp.drop 60).take 16 = mac1NatSpec pub (resp.take 60))
    (hepr : epr = (resp.drop 12).take 32)
    (hck1 : ck1 = (Rfc7693.kdf ck0 epr 1).head!)
    (hnz1 : isZeroBytes (Rfc7748.x25519 eph epr) = false)
    (hck2 : ck2 = (Rfc7693.kdf ck1 (Rfc7748.x25519 eph epr) 1).head!)
    (hz2 : isZeroBytes (Rfc7748.x25519 priv epr) = true) :
    consumeRespSpec Rfc7748.x25519 pub priv psk eph ck0 h0 resp = none := by
  unfold consumeRespSpec
  rw [ite_eq_right_iff.mpr (fun h => absurd hlen h),
      ite_eq_right_iff.mpr (fun h => absurd hmac h)]
  dsimp only
  rw [← hepr, ← hck1, ite_eq_right_iff.mpr (fun h => by simp [hnz1] at h)]
  rw [← hck2, ite_eq_left_iff.mpr (fun h => absurd hz2 h)]

private theorem consume_false_open_helper
    {pub priv psk eph ck0 h0 resp epr h1 ck1 ck2 ck3 ck4 tau k aad : List Nat}
    (hlen : resp.length = responseLen)
    (hmac : (resp.drop 60).take 16 = mac1NatSpec pub (resp.take 60))
    (hepr : epr = (resp.drop 12).take 32)
    (hh1 : h1 = mixHashSpec h0 epr)
    (hck1 : ck1 = (Rfc7693.kdf ck0 epr 1).head!)
    (hnz1 : isZeroBytes (Rfc7748.x25519 eph epr) = false)
    (hck2 : ck2 = (Rfc7693.kdf ck1 (Rfc7748.x25519 eph epr) 1).head!)
    (hnz2 : isZeroBytes (Rfc7748.x25519 priv epr) = false)
    (hck3 : ck3 = (Rfc7693.kdf ck2 (Rfc7748.x25519 priv epr) 1).head!)
    (hkdf3 : [ck4, tau, k] = Rfc7693.kdf ck3 psk 3)
    (haad : aad = mixHashSpec h1 tau)
    (hopen : Rfc8439.aeadOpen k (wgNonceSpec 0) aad [] ((resp.drop 44).take 16) = none) :
    consumeRespSpec Rfc7748.x25519 pub priv psk eph ck0 h0 resp = none := by
  unfold consumeRespSpec
  rw [ite_eq_right_iff.mpr (fun h => absurd hlen h),
      ite_eq_right_iff.mpr (fun h => absurd hmac h)]
  dsimp only
  rw [← hepr, ← hh1, ← hck1, ite_eq_right_iff.mpr (fun h => by simp [hnz1] at h)]
  rw [← hck2, ite_eq_right_iff.mpr (fun h => by simp [hnz2] at h)]
  rw [← hck3]
  have h4 : (Rfc7693.kdf ck3 psk 3)[0]! = ck4 := by rw [← hkdf3]; rfl
  have h5 : (Rfc7693.kdf ck3 psk 3)[1]! = tau := by rw [← hkdf3]; rfl
  have h6 : (Rfc7693.kdf ck3 psk 3)[2]! = k := by rw [← hkdf3]; rfl
  rw [h4, h5, h6, ← haad, hopen]

private theorem consume_true_helper
    {pub priv psk eph ck0 h0 resp ks kr : List Nat}
    (hlen : resp.length = responseLen)
    (hmac : (resp.drop 60).take 16 = mac1NatSpec pub (resp.take 60))
    {epr h1 ck1 ck2 ck3 ck4 tau k aad pt : List Nat}
    (hepr : epr = (resp.drop 12).take 32)
    (hh1 : h1 = mixHashSpec h0 epr)
    (hck1 : ck1 = (Rfc7693.kdf ck0 epr 1).head!)
    (hnz1 : isZeroBytes (Rfc7748.x25519 eph epr) = false)
    (hck2 : ck2 = (Rfc7693.kdf ck1 (Rfc7748.x25519 eph epr) 1).head!)
    (hnz2 : isZeroBytes (Rfc7748.x25519 priv epr) = false)
    (hck3 : ck3 = (Rfc7693.kdf ck2 (Rfc7748.x25519 priv epr) 1).head!)
    (hkdf3 : [ck4, tau, k] = Rfc7693.kdf ck3 psk 3)
    (haad : aad = mixHashSpec h1 tau)
    (hopen : Rfc8439.aeadOpen k (wgNonceSpec 0) aad [] ((resp.drop 44).take 16) = some pt)
    (hkdf2 : [ks, kr] = Rfc7693.kdf ck4 [] 2) :
    consumeRespSpec Rfc7748.x25519 pub priv psk eph ck0 h0 resp = some (ks, kr) := by
  unfold consumeRespSpec
  rw [ite_eq_right_iff.mpr (fun h => absurd hlen h),
      ite_eq_right_iff.mpr (fun h => absurd hmac h)]
  dsimp only
  rw [← hepr, ← hh1, ← hck1, ite_eq_right_iff.mpr (fun h => by simp [hnz1] at h)]
  rw [← hck2, ite_eq_right_iff.mpr (fun h => by simp [hnz2] at h)]
  rw [← hck3]
  have h4 : (Rfc7693.kdf ck3 psk 3)[0]! = ck4 := by rw [← hkdf3]; rfl
  have h5 : (Rfc7693.kdf ck3 psk 3)[1]! = tau := by rw [← hkdf3]; rfl
  have h6 : (Rfc7693.kdf ck3 psk 3)[2]! = k := by rw [← hkdf3]; rfl
  rw [h4, h5, h6, ← haad, hopen]
  dsimp only
  have h7 : (Rfc7693.kdf ck4 [] 2)[0]! = ks := by rw [← hkdf2]; rfl
  have h8 : (Rfc7693.kdf ck4 [] 2)[1]! = kr := by rw [← hkdf2]; rfl
  rw [h7, h8]

private theorem consume_mac_eq_of_inv {resp : List UInt8} {pub : Vector UInt8 32}
    {mac : Vector UInt8 16} {x : Slice UInt8} {same : Bool}
    (hlen : resp.length = 92) (hx : x.toList = List.take 60 (List.drop 0 resp))
    (hmac : mac.toList.map UInt8.toNat =
      Rfc7693.mac (labelKeySpec ("mac1----".toList.map Char.toNat) pub.toList)
        (x.toList.map UInt8.toNat))
    (hsame : same = true ↔ ∀ j (hj : j < 16), j < 16 → mac[j] = resp[60 + j]!)
    (hsame_true : (!same) ≠ true) :
    ((resp.map UInt8.toNat).drop 60).take 16 =
      mac1NatSpec (pub.toList.map UInt8.toNat) ((resp.map UInt8.toNat).take 60) := by
  have h1 := consume_mac_helper hlen fun j hj => hsame.mp (bool_not_bang hsame_true) j hj hj
  rw [hmac, hx, List.drop_zero] at h1
  simpa [mac1NatSpec, labelKeySpec, List.map_take, List.map_drop] using h1

private theorem consume_open_none_of_false {a : Bool} {k aad ct : List Nat}
    (hiff : a = true ↔ (Rfc8439.aeadOpen k (wgNonceSpec 0) aad [] ct).isSome = true)
    (hnot : (!a) = true) : Rfc8439.aeadOpen k (wgNonceSpec 0) aad [] ct = none := by
  cases h_eq : Rfc8439.aeadOpen k (wgNonceSpec 0) aad [] ct with
  | none => rfl
  | some _ => have ht := hiff.mpr (by simp [h_eq]); simp [ht] at hnot

private theorem consume_false_open_post
    {keys : Statics} {priv psk eph ck0 : Vector (Secret UInt8) 32} {h0 : Vector UInt8 32}
    {resp : Slice UInt8} {send recv : Vector (Secret UInt8) 32}
    {epr' h1_vec : Vector UInt8 32} {ck1 ck2 ck3 ck4 tau k : Vector (Secret UInt8) 32}
    {x_mix x_kdf1 : Slice UInt8} {res_open : Bool}
    (h_len92 : resp.toList.length = 92)
    (hmac_eq : ((resp.toList.map UInt8.toNat).drop 60).take 16 =
      mac1NatSpec (keys.pub.toList.map UInt8.toNat) ((resp.toList.map UInt8.toNat).take 60))
    (hepr_inv : ∀ j (hj : j < 32), j < 32 → epr'[j] = resp.toList[12 + j]!)
    (hx_mix : x_mix.toList = epr'.toList)
    (h_mixHash : h1_vec.toList.map UInt8.toNat = Rfc7693.hash ((h0.toList ++ x_mix.toList).map UInt8.toNat))
    (hx_kdf1 : x_kdf1.toList = epr'.toList)
    (h_kdf1 : [ck1.toList.map UInt8.toNat] = Rfc7693.kdf (ck0.toList.map UInt8.toNat) (x_kdf1.toList.map UInt8.toNat) 1)
    (h_nz1 : isZeroBytes (Rfc7748.x25519 (eph.toList.map UInt8.toNat) (epr'.toList.map UInt8.toNat)) = false)
    (h_ck2 : [ck2.toList.map UInt8.toNat] = Rfc7693.kdf (ck1.toList.map UInt8.toNat) (Rfc7748.x25519 (eph.toList.map UInt8.toNat) (epr'.toList.map UInt8.toNat)) 1)
    (h_nz2 : isZeroBytes (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (epr'.toList.map UInt8.toNat)) = false)
    (h_ck3 : [ck3.toList.map UInt8.toNat] = Rfc7693.kdf (ck2.toList.map UInt8.toNat) (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (epr'.toList.map UInt8.toNat)) 1)
    (h_kdf3 : [ck4.toList.map UInt8.toNat, tau.toList.map UInt8.toNat, k.toList.map UInt8.toNat] =
      Rfc7693.kdf (ck3.toList.map UInt8.toNat) (psk.toList.map UInt8.toNat) 3)
    (h_openEmpty : res_open = true ↔ (Rfc8439.aeadOpen (k.toList.map UInt8.toNat) (wgNonceSpec 0)
      (mixHashSpec (h1_vec.toList.map UInt8.toNat) (tau.toList.map UInt8.toNat)) []
      (((resp.toList.drop 44).take 16).map UInt8.toNat)).isSome = true)
    (h_then : (!res_open) = true) :
    (false = true ↔ (consumeRespSpec Rfc7748.x25519 (keys.pub.toList.map UInt8.toNat)
      (priv.toList.map UInt8.toNat) (psk.toList.map UInt8.toNat) (eph.toList.map UInt8.toNat)
      (ck0.toList.map UInt8.toNat) (h0.toList.map UInt8.toNat) (resp.toList.map UInt8.toNat)).isSome) ∧
    (false = true → consumeRespSpec Rfc7748.x25519 (keys.pub.toList.map UInt8.toNat)
      (priv.toList.map UInt8.toNat) (psk.toList.map UInt8.toNat) (eph.toList.map UInt8.toNat)
      (ck0.toList.map UInt8.toNat) (h0.toList.map UInt8.toNat) (resp.toList.map UInt8.toNat) =
      some (send.toList.map UInt8.toNat, recv.toList.map UInt8.toNat)) ∧
    (false = false → send = send ∧ recv = recv) := by
  have hepr_vec := consume_epr_helper h_len92 fun i hi => hepr_inv i hi hi
  rw [hx_mix] at h_mixHash; rw [hx_kdf1] at h_kdf1
  have h_open_none := consume_open_none_of_false h_openEmpty h_then
  rw [consume_false_open_helper (by simp [h_len92, responseLen]) hmac_eq
    hepr_vec (by simpa [mixHashSpec, List.map_append] using h_mixHash)
    (by rw [← h_kdf1]; rfl) h_nz1 (congrArg List.head! h_ck2) h_nz2
    (congrArg List.head! h_ck3) h_kdf3 rfl
    (by simpa [mixHashSpec, ← List.map_take, ← List.map_drop] using h_open_none)]
  exact ⟨by simp, fun h => by simp at h, fun _ => ⟨rfl, rfl⟩⟩

private theorem consume_true_post
    {keys : Statics} {priv psk eph ck0 : Vector (Secret UInt8) 32} {h0 : Vector UInt8 32}
    {resp : Slice UInt8} {send recv : Vector (Secret UInt8) 32}
    {epr' h1_vec : Vector UInt8 32} {ck1 ck2 ck3 ck4 tau k : Vector (Secret UInt8) 32}
    {x_mix x_kdf1 : Slice UInt8} {res_open : Bool}
    (h_len92 : resp.toList.length = 92)
    (hmac_eq : ((resp.toList.map UInt8.toNat).drop 60).take 16 =
      mac1NatSpec (keys.pub.toList.map UInt8.toNat) ((resp.toList.map UInt8.toNat).take 60))
    (hepr_inv : ∀ j (hj : j < 32), j < 32 → epr'[j] = resp.toList[12 + j]!)
    (hx_mix : x_mix.toList = epr'.toList)
    (h_mixHash : h1_vec.toList.map UInt8.toNat = Rfc7693.hash ((h0.toList ++ x_mix.toList).map UInt8.toNat))
    (hx_kdf1 : x_kdf1.toList = epr'.toList)
    (h_kdf1 : [ck1.toList.map UInt8.toNat] = Rfc7693.kdf (ck0.toList.map UInt8.toNat) (x_kdf1.toList.map UInt8.toNat) 1)
    (h_nz1 : isZeroBytes (Rfc7748.x25519 (eph.toList.map UInt8.toNat) (epr'.toList.map UInt8.toNat)) = false)
    (h_ck2 : [ck2.toList.map UInt8.toNat] = Rfc7693.kdf (ck1.toList.map UInt8.toNat) (Rfc7748.x25519 (eph.toList.map UInt8.toNat) (epr'.toList.map UInt8.toNat)) 1)
    (h_nz2 : isZeroBytes (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (epr'.toList.map UInt8.toNat)) = false)
    (h_ck3 : [ck3.toList.map UInt8.toNat] = Rfc7693.kdf (ck2.toList.map UInt8.toNat) (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (epr'.toList.map UInt8.toNat)) 1)
    (h_kdf3 : [ck4.toList.map UInt8.toNat, tau.toList.map UInt8.toNat, k.toList.map UInt8.toNat] =
      Rfc7693.kdf (ck3.toList.map UInt8.toNat) (psk.toList.map UInt8.toNat) 3)
    (h_openEmpty : res_open = true ↔ (Rfc8439.aeadOpen (k.toList.map UInt8.toNat) (wgNonceSpec 0)
      (mixHashSpec (h1_vec.toList.map UInt8.toNat) (tau.toList.map UInt8.toNat)) []
      (((resp.toList.drop 44).take 16).map UInt8.toNat)).isSome = true)
    (h_else_5 : (!res_open) ≠ true)
    (h_kdf2 : [send.toList.map UInt8.toNat, recv.toList.map UInt8.toNat] = Rfc7693.kdf (ck4.toList.map UInt8.toNat) [] 2) :
    (true = true ↔ (consumeRespSpec Rfc7748.x25519 (keys.pub.toList.map UInt8.toNat)
      (priv.toList.map UInt8.toNat) (psk.toList.map UInt8.toNat) (eph.toList.map UInt8.toNat)
      (ck0.toList.map UInt8.toNat) (h0.toList.map UInt8.toNat) (resp.toList.map UInt8.toNat)).isSome) ∧
    (true = true → consumeRespSpec Rfc7748.x25519 (keys.pub.toList.map UInt8.toNat)
      (priv.toList.map UInt8.toNat) (psk.toList.map UInt8.toNat) (eph.toList.map UInt8.toNat)
      (ck0.toList.map UInt8.toNat) (h0.toList.map UInt8.toNat) (resp.toList.map UInt8.toNat) =
      some (send.toList.map UInt8.toNat, recv.toList.map UInt8.toNat)) ∧
    (true = false → send = send ∧ recv = recv) := by
  have hepr_vec := consume_epr_helper h_len92 fun i hi => hepr_inv i hi hi
  rw [hx_mix] at h_mixHash; rw [hx_kdf1] at h_kdf1
  rcases Option.isSome_iff_exists.mp (h_openEmpty.mp (bool_not_bang h_else_5)) with ⟨pt, hpt⟩
  rw [consume_true_helper (by simp [h_len92, responseLen]) hmac_eq
    hepr_vec (by simpa [mixHashSpec, List.map_append] using h_mixHash)
    (by rw [← h_kdf1]; rfl) h_nz1 (congrArg List.head! h_ck2) h_nz2
    (congrArg List.head! h_ck3) h_kdf3 rfl
    (by simpa [mixHashSpec, ← List.map_take, ← List.map_drop] using hpt) h_kdf2]
  exact ⟨by simp, fun _ => rfl, fun h => by simp at h⟩

private theorem consume_same_step_helper {resp : Slice UInt8} {mac : Vector UInt8 16}
    {pref : List Nat} {i : Nat} {same : Bool} (hi_eq : i = pref.length) (hi : i < 16)
    (h_len92 : resp.len = 92) (h_eq : mac[i] = resp.toVector[0 + (60 + i)])
    (hinv : same = true ↔ ∀ j (hj : j < 16), j < pref.length → mac[j] = resp.toList[60 + j]!) :
    same = true ↔ ∀ j (hj : j < 16), j < (pref ++ [i]).length → mac[j] = resp.toList[60 + j]! := by
  simp only [List.length_append, List.length_singleton]
  simp only [Nat.zero_add] at h_eq
  constructor
  · intro hs j hj hlt
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | rfl
    · exact hinv.mp hs j hj hlt'
    · subst hi_eq
      have h_lt : 60 + pref.length < resp.toList.length := by simp [Slice.len] at h_len92; omega
      rw [getElem!_pos resp.toList (60 + pref.length) h_lt]
      simp only [← Slice.toList_toVector, Vector.getElem_toList]
      exact h_eq
  · intro hall; exact hinv.mpr fun j hj hlt => hall j hj (by omega)

-- Check the response `resp` of 92 bytes to the initiation that left the chaining key `ck0` and the
-- hash `h0`, made with the static private key `priv` and the ephemeral private key `eph`, with
-- the pre-shared key `psk`, and keep the keys of the transport in `send` and `recv`: false, with
-- both as they were, when its MAC, a shared secret or its empty sealed message is wrong.
public mp def consume (keys : &Statics) (priv psk eph ck0 : &Arr (Secret UInt8) 32)
    (h0 : &Arr UInt8 32) (resp : &[UInt8]) (send recv : &mut Arr (Secret UInt8) 32)
    ensures (result = true ↔
        (consumeRespSpec Rfc7748.x25519 (keys.pub.toList.map UInt8.toNat)
          (priv.toList.map UInt8.toNat) (psk.toList.map UInt8.toNat)
          (eph.toList.map UInt8.toNat) (ck0.toList.map UInt8.toNat)
          (h0.toList.map UInt8.toNat) (resp.toList.map UInt8.toNat)).isSome) ∧
      (result = true →
        consumeRespSpec Rfc7748.x25519 (keys.pub.toList.map UInt8.toNat)
          (priv.toList.map UInt8.toNat) (psk.toList.map UInt8.toNat)
          (eph.toList.map UInt8.toNat) (ck0.toList.map UInt8.toNat)
          (h0.toList.map UInt8.toNat) (resp.toList.map UInt8.toNat) =
          some (send'.toList.map UInt8.toNat, recv'.toList.map UInt8.toNat)) ∧
      (result = false → send' = send ∧ recv' = recv) : Bool := do
  if resp.len != responseLen then
    return false
  let mut mac : Arr UInt8 16 := .replicate _ 0
  mac1 (&keys.pub) (&resp[0...<60]) (&mut mac)
  let mut same := true
  for i in 0...<16 invariant pref _ =>
      same' = true ↔ ∀ j (hj : j < 16), j < pref.length → mac[j] = resp.toList[60 + j]! do
    if mac[i] != resp[60 + i] then
      same := false
  if !same then
    return false
  let mut epr : Arr UInt8 32 := .replicate _ 0
  for i in 0...<32 invariant pref _ =>
      ∀ j (hj : j < 32), j < pref.length → epr'[j] = resp.toList[12 + j]! do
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
    {pref : List Nat} {i : Nat} (hi_eq : i = pref.length) (hi : i < 32)
    (h_lt : 12 + i < resp.toList.length) (h_vec : 0 + (12 + i) < resp.len)
    (hinv : ∀ (j : Nat) (hj : j < 32), j < pref.length → epr'[j] = resp.toList[12 + j]!) :
    ∀ (j : Nat) (hj : j < 32), j < (pref ++ [i]).length →
      (epr'.set i resp.toVector[0 + (12 + i)] hi)[j] =
        resp.toList[12 + j]! := by
  intro j hj hl
  simp only [List.length_append, List.length_singleton] at hl
  rw [Vector.getElem_set]
  split
  · rename_i hij
    rw [← hij]
    rw [getElem!_pos resp.toList (12 + i) h_lt]
    simp only [Nat.zero_add, ← Slice.toList_toVector, Vector.getElem_toList]
  · exact hinv j hj (by omega)

private theorem consume_mac_eq_of_slice {resp : Slice UInt8} {pub : Vector UInt8 32}
    {x_mac : Slice UInt8} {mac : Vector UInt8 16} {ok : Bool} (h_len92 : resp.toList.length = 92)
    (hx_mac : if True ∧ 60 = resp.toList.length then x_mac.toList = resp.toList
      else x_mac.toList = List.take 60 (List.drop (0 + 0) resp.toList))
    (h_mac1 : mac.toList.map UInt8.toNat =
      Rfc7693.mac (labelKeySpec ("mac1----".toList.map Char.toNat) pub.toList) (x_mac.toList.map UInt8.toNat))
    (hinv_same : ok = true ↔ ∀ j (hj : j < 16), j < 16 → mac[j] = resp.toList[60 + j]!)
    (h_else : ¬(!ok) = true) :
    ((resp.toList.map UInt8.toNat).drop 60).take 16 =
      mac1NatSpec (pub.toList.map UInt8.toNat) ((resp.toList.map UInt8.toNat).take 60) := by
  rw [h_len92] at hx_mac
  simp only [Nat.reduceEqDiff, and_false, ite_false, Nat.add_zero, List.drop_zero] at hx_mac
  exact consume_mac_eq_of_inv h_len92 (by simpa using hx_mac) h_mac1 hinv_same h_else

set_option maxHeartbeats 800000 in
mp prove consume by
  mp_vcgen
  mp_case loop_entry =>
    first | (simp only [List.length_nil] at *; exact ⟨fun _ j _ hj => by simp at hj, fun _ => trivial⟩)
          | (exfalso; simp only [List.length_nil] at *; omega)
  mp_case loop_step.i.else.then =>
    obtain ⟨hi_eq, -⟩ := Range.split_usize hsplit; simp only [List.length_append, List.length_singleton] at *
    refine ⟨fun h => by simp at h, fun hall => False.elim ?_⟩
    have h1 := hall i (by omega) (by omega)
    (try simp only [bne_iff_ne, ne_eq, Nat.zero_add] at h_then)
    exact h_then (by rw [getElem!_pos _ _ (by omega)] at h1; (try simp only [← Slice.toList_toVector, Vector.getElem_toList] at h1); exact h1)
  mp_case loop_step.i.else.else =>
    obtain ⟨hi_eq, _⟩ := Range.split_usize hsplit
    first
      | (exfalso; simp only [Scalar.toNat, Scalar.bound, id, sizeMax] at *; omega)
      | exact consume_epr_step_helper hi_eq ‹_› (by omega) (by simp [Slice.len]; omega) hinv
      | exact consume_same_step_helper hi_eq ‹_› (by simpa [bne_iff_ne, ne_eq, Decidable.not_not] using h_else) (by simp_all [bne_iff_ne, ne_eq, Nat.zero_add]) hinv
  mp_case post.then =>
    simp only [consume.Post, consumeRespSpec, bne_iff_ne, ne_eq] at *
    refine ⟨by simp [h_then], fun h => by simp at h, fun _ => ⟨trivial, trivial⟩⟩
  mp_case loop_exit.i.else.then =>
    simp only [consume.Post, mac1.Post, mac1Spec, mac1KeySpec, length_range_usize, and_self,
      Nat.sub_zero, Slice.toList_toVector] at *
    rename_i _ _ mac hx_mac
    have h_len92 : resp.toList.length = 92 := by simpa [bne_iff_ne, ne_eq, Decidable.not_not, Slice.len] using h_else
    rw [ite_eq_right_iff.mpr (fun h => by omega), Nat.zero_add, List.drop_zero] at hx_mac; rw [hx_mac] at h_mac1
    have hne : ∃ j, ∃ (hj : j < 16), mac[j] ≠ resp.toList[60 + j]! := Classical.byContradiction fun hnone =>
      by simp [hinv.mpr (fun j hj _ => Classical.byContradiction fun hne' => hnone ⟨j, hj, hne'⟩)] at h_then
    have hmac_ne := consume_mac_ne_helper h_len92 hne; rw [h_mac1] at hmac_ne
    rw [consume_false_mac_helper (by simp [h_len92, responseLen])
      (by simp only [mac1NatSpec, ← List.map_take, ← List.map_drop]; simpa [labelKeySpec] using hmac_ne)]
    exact ⟨by simp, fun h => by simp at h, fun _ => trivial⟩
  mp_case loop_exit.i.else.else.then =>
    simp only [consume.Post, mac1.Post, mac1Spec, mac1KeySpec,
      kdf1.Post, mixDh1.Post, length_range_usize, ite_true, and_self, Nat.sub_zero, List.drop_zero,
      Slice.toList_toVector] at *
    rename_i hx_mac hinv_same _ hx_kdf1
    have h_len92 : resp.toList.length = 92 := by simpa [bne_iff_ne, ne_eq, Decidable.not_not, Slice.len] using h_else
    have hmac_eq := consume_mac_eq_of_slice h_len92 hx_mac h_mac1 hinv_same h_else_2
    rw [hx_kdf1] at h_kdf1
    have h_nz : isZeroBytes (Rfc7748.x25519 (eph.toList.map UInt8.toNat) (epr'.toList.map UInt8.toNat)) = true :=
      Classical.byContradiction fun hne => by have ht := h_mixDh1.1.mpr (by simpa using hne); simp [ht] at h_then
    rw [consume_false_nz1_helper (by simp [h_len92, responseLen]) hmac_eq
      (consume_epr_helper h_len92 fun i hi => hinv i hi hi) (by rw [← h_kdf1]) h_nz]
    exact ⟨by simp, fun h => by simp at h, fun _ => trivial⟩
  mp_case loop_exit.i.else.else.else.then =>
    simp only [consume.Post, mac1.Post, mac1Spec, mac1KeySpec,
      kdf1.Post, mixDh1.Post, length_range_usize, ite_true, and_self, Nat.sub_zero, List.drop_zero,
      Slice.toList_toVector] at *
    have h_len92 : resp.toList.length = 92 := by simpa [bne_iff_ne, ne_eq, Decidable.not_not, Slice.len] using h_else
    rename_i hx_mac hinv_same _ hx_kdf1
    have hmac_eq := consume_mac_eq_of_slice h_len92 hx_mac h_mac1 hinv_same h_else_2
    rw [hx_kdf1] at h_kdf1
    have h_nz2 : isZeroBytes (Rfc7748.x25519 (priv.toList.map UInt8.toNat) (epr'.toList.map UInt8.toNat)) = true :=
      Classical.byContradiction fun hne => by have ht := h_mixDh1_2.1.mpr (by simpa using hne); simp [ht] at h_then
    rw [consume_false_nz2_helper (by simp [h_len92, responseLen]) hmac_eq
      (consume_epr_helper h_len92 fun i hi => hinv i hi hi) (by rw [← h_kdf1]; rfl)
      (h_mixDh1.1.mp (bool_not_bang h_else_3)) (h_mixDh1.2.1 (bool_not_bang h_else_3)) h_nz2]
    exact ⟨by simp, fun h => by simp at h, fun _ => trivial⟩
  mp_case loop_exit.i.else.else.else.else.then =>
    simp only [consume.Post, mac1.Post, mac1Spec, mac1KeySpec,
      mixHashSpec, Blake2s.mixHash.Post, kdf1.Post, mixDh1.Post, kdf3.Post, openEmpty.Post,
      length_range_usize, ite_true, and_self, Nat.sub_zero, List.drop_zero, Slice.toList_toVector] at *
    have h_len92 : resp.toList.length = 92 := by simpa [bne_iff_ne, ne_eq, Decidable.not_not, Slice.len] using h_else
    rename_i hx_mac hinv_same hx_mix hx_kdf1 hx_kdf3 hx_open
    rw [h_len92] at hx_open; simp only [Nat.reduceEqDiff, false_and, ite_false] at hx_open
    rw [hx_mix] at h_mixHash; rw [hx_kdf1] at h_kdf1; rw [hx_kdf3] at h_kdf3; rw [hx_open] at h_openEmpty
    rw [consume_false_open_helper (by simp [h_len92, responseLen])
      (consume_mac_eq_of_slice h_len92 hx_mac h_mac1 hinv_same h_else_2)
      (consume_epr_helper h_len92 fun i hi => hinv i hi hi)
      (by simpa [mixHashSpec, List.map_append] using h_mixHash)
      (by rw [← h_kdf1]; rfl) (h_mixDh1.1.mp (bool_not_bang h_else_3)) (h_mixDh1.2.1 (bool_not_bang h_else_3))
      (h_mixDh1_2.1.mp (bool_not_bang h_else_4)) (h_mixDh1_2.2.1 (bool_not_bang h_else_4)) h_kdf3 rfl
      (by simpa [mixHashSpec, ← List.map_take, ← List.map_drop] using consume_open_none_of_false h_openEmpty h_then)]
    exact ⟨by simp, fun h => by simp at h, fun _ => trivial⟩
  mp_case loop_exit.i.else.else.else.else.else =>
    first
      | (exfalso; omega) | (simp only [sizeMax]; omega)
      | (exact False.elim (‹¬(0 ≤ 0 ∧ 0 ≤ 1)› ⟨Nat.le_refl 0, Nat.zero_le 1⟩))
      | (simp only [consume.Post, mac1.Post, mac1Spec, mac1KeySpec, mixHashSpec, Blake2s.mixHash.Post,
           kdf1.Post, mixDh1.Post, kdf3.Post, openEmpty.Post, kdf2.Post, length_range_usize, ite_true,
           and_self, Nat.sub_zero, List.drop_zero, Slice.toList_toVector] at *
         have h_len92 : resp.toList.length = 92 := by simpa [bne_iff_ne, ne_eq, Decidable.not_not, Slice.len] using h_else
         rename_i hx_mac hinv_same hx_mix hx_kdf1 hx_kdf3 hx_open hx_kdf2
         rw [h_len92] at hx_open; simp only [Nat.reduceEqDiff, and_false, false_and, ite_false] at hx_open hx_kdf2
         rw [hx_mix] at h_mixHash; rw [hx_kdf1] at h_kdf1; rw [hx_kdf3] at h_kdf3; rw [hx_open] at h_openEmpty; rw [hx_kdf2] at h_kdf2
         rcases Option.isSome_iff_exists.mp (h_openEmpty.mp (bool_not_bang h_else_5)) with ⟨pt, hpt⟩
         rw [consume_true_helper (by simp [h_len92, responseLen])
           (consume_mac_eq_of_slice h_len92 hx_mac h_mac1 hinv_same h_else_2)
           (consume_epr_helper h_len92 fun i hi => hinv i hi hi)
           (by simpa [mixHashSpec, List.map_append] using h_mixHash)
           (by rw [← h_kdf1]; rfl) (h_mixDh1.1.mp (bool_not_bang h_else_3)) (h_mixDh1.2.1 (bool_not_bang h_else_3))
           (h_mixDh1_2.1.mp (bool_not_bang h_else_4)) (h_mixDh1_2.2.1 (bool_not_bang h_else_4)) h_kdf3 rfl
           (by simpa [mixHashSpec, ← List.map_take, ← List.map_drop] using hpt) h_kdf2]
         exact ⟨by simp, fun _ => rfl, fun h => by simp at h⟩)
  mp_case pre.Millipede.Examples.Wg.mac1.else =>
    simp only [mac1.Pre, Slice.len]; rename_i _ hx
    have h_len92 : resp.toList.length = 92 := by simpa [bne_iff_ne, ne_eq, Decidable.not_not, Slice.len] using h_else
    simp only [Slice.toList_toVector, h_len92, true_and, Nat.zero_add, List.drop_zero] at hx
    rw [hx]; simp only [List.length_take]; omega
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals first
    | done | exact True.intro
    | ((try clear h_mac1); (try clear h_mixHash); (try clear h_kdf1); (try clear h_mixDh1)
       (try clear h_mixDh1_1); (try clear h_kdf3); (try clear h_openEmpty); (try clear h_kdf2)
       (try have := resp.bounded)
       (try simp only [Blake2s.mixHash.Pre, kdf1.Pre, kdf3.Pre, kdf2.Pre, openEmpty.Pre, Slice.len,
         Nat.add_zero, Nat.zero_add, Nat.sub_zero, Scalar.toNat, Scalar.bound, id, sizeMax,
         Nat.reduceEqDiff, true_and, false_and, ite_true, ite_false, List.drop_zero, Slice.toList_toVector] at *)
       (try simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h_else)
       (try rw [‹x.toList = _›]); (try rw [‹x_1.toList = _›]); (try rw [‹x_2.toList = _›])
       (try rw [‹x_3.toList = _›]); (try rw [‹x_4.toList = _›]); (try rw [‹x_5.toList = _›])
       (try simp only [List.length_take, List.length_drop, Vector.length_toList] at *)
       first | done | exact True.intro | omega | (try clear hinv; grind only))

end Millipede.Examples.Wg

mp unit
