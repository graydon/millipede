module

public import Millipede.Lib.Crypto.Aead
public import Millipede.Examples.Ssh.Keys

/-!
# AEAD cipher state and ChaCha20-Poly1305 framing for SSH-2.0 (`mp.constantTime true`)

Implements `CipherState` and `CipherKeys` with `mp guard` invariants, ChaCha20-Poly1305 AEAD
transport sealing/opening (`Examples.Aead`), and `ssh-ed25519` signature blob codecs.
-/

set_option experimental.vcgen true
set_option mp.targets "x86_64-linux"
set_option mp.constantTime true

namespace Millipede.Examples.Ssh.Crypto

open Millipede Millipede.Lib
open Millipede.Lib.Crypto Millipede.Lib.Crypto.Aead Millipede.Lib.Crypto.Ct
open Millipede.Examples.Ssh.Keys

/-- Length of an Ed25519 signature in bytes. -/
public abbrev sshEd25519SigLen : usize := 64

/-- Wire length of an `ssh-ed25519` public key blob (`string "ssh-ed25519" || string pk`). -/
public abbrev sshEd25519PubBlobLen : usize := 51

/-- Wire length of an `ssh-ed25519` signature blob (`string "ssh-ed25519" || string sig`). -/
public abbrev sshEd25519SigBlobLen : usize := 83

/-- Length of `Q_C` (`ek || x25519_pk`) for `mlkem768x25519-sha256`. -/
public abbrev hybridQcLen : usize := 1216

/-- Length of `Q_S` (`ct || x25519_pk`) for `mlkem768x25519-sha256`. -/
public abbrev hybridQsLen : usize := 1120

/-- Length of an AEAD authentication tag in bytes. -/
public abbrev aeadTagLen : usize := 16

/-- Maximum 32-bit SSH packet sequence number before refusing further packets. -/
public abbrev sshSeqMax : UInt64 := 0xFFFFFFFF

/-- `SSH_MSG_KEX_HYBRID_INIT` (30). -/
public abbrev msgKexHybridInit : UInt8 := 30

/-- `SSH_MSG_KEX_HYBRID_REPLY` (31). -/
public abbrev msgKexHybridReply : UInt8 := 31

/-- Transport AEAD cipher state (sequence numbers and activation flag). Sequence numbers advance
monotonically without silent wraparound, and `active` is only set after KEX and cleared on close.
This is data. -/
public structure CipherState where
  /-- outgoing packet sequence number -/
  sendSeq : UInt64
  /-- incoming packet sequence number -/
  recvSeq : UInt64
  /-- whether AEAD transport encryption is active -/
  active : Bool
  deriving Data

/-- Transport AEAD symmetric keys (`Secret UInt8`), separated from `CipherState` so sequence
numbers and `active` remain public under `mp.constantTime true`. This is data. -/
public structure CipherKeys where
  /-- 32-byte encryption key for outgoing packets -/
  encKey : Arr (Secret UInt8) 32
  /-- 32-byte decryption key for incoming packets -/
  decKey : Arr (Secret UInt8) 32
  deriving Data

/-- Valid state transitions of `CipherState` and `CipherKeys` are enforced via `mp guard` ops. -/
public abbrev CipherState.Step (_a _b : CipherState) : Prop := True
public abbrev CipherKeys.Step (_a _b : CipherKeys) : Prop := True

/- Initialize `cs` to inactive with zero sequence numbers. -/
public mp def CipherState.init (cs : &mut CipherState) ensures
    cs'.active = false ∧ cs'.sendSeq = 0 ∧ cs'.recvSeq = 0 : Unit := do
  cs.sendSeq := 0
  cs.recvSeq := 0
  cs.active := false

/- Activate `cs` after KEX; refuses if already active. -/
public mp def CipherState.install (cs : &mut CipherState) ensures
    (result = ok () → cs'.active = true ∧ cs'.sendSeq = cs.sendSeq ∧ cs'.recvSeq = cs.recvSeq) ∧
    (result = err () → cs' = cs) : Result Unit Unit := do
  if cs.active then
    return err ()
  cs.active := true
  return ok ()

/- Advance `cs.sendSeq` without silent wraparound and return the sequence number to use. -/
public mp def CipherState.nextSendSeq (cs : &mut CipherState) requires cs.active = true ensures
    cs'.active = cs.active ∧ cs.sendSeq.toNat ≤ cs'.sendSeq.toNat ∧ cs'.recvSeq = cs.recvSeq ∧
    (∀ s, result = ok s → s = cs.sendSeq ∧ cs'.sendSeq.toNat = cs.sendSeq.toNat + 1) :
    Result Unit UInt64 := do
  if cs.sendSeq ≥ sshSeqMax then
    return err ()
  let s := cs.sendSeq
  cs.sendSeq := s + 1
  return ok s

/- Advance `cs.recvSeq` without silent wraparound and return the sequence number to use. -/
public mp def CipherState.nextRecvSeq (cs : &mut CipherState) requires cs.active = true ensures
    cs'.active = cs.active ∧ cs'.sendSeq = cs.sendSeq ∧ cs.recvSeq.toNat ≤ cs'.recvSeq.toNat ∧
    (∀ s, result = ok s → s = cs.recvSeq ∧ cs'.recvSeq.toNat = cs.recvSeq.toNat + 1) :
    Result Unit UInt64 := do
  if cs.recvSeq ≥ sshSeqMax then
    return err ()
  let s := cs.recvSeq
  cs.recvSeq := s + 1
  return ok s

/- Deactivate `cs` on connection close or error. -/
public mp def CipherState.zeroize (cs : &mut CipherState) ensures
    cs'.active = false ∧ cs'.sendSeq = 0 ∧ cs'.recvSeq = 0 : Unit := do
  cs.sendSeq := 0
  cs.recvSeq := 0
  cs.active := false

/- Initialize `ck` to zeroized keys. -/
set_option mp.autoProve false in
public mp def CipherKeys.init (ck : &mut CipherKeys)
    ensures ∀ i (h : i < 32), ck'.encKey[i] = 0 ∧ ck'.decKey[i] = 0 : Unit := do
  for i in 0...<32 invariant pref _ =>
      ∀ j (h : j < 32), j < pref.length → ck'.encKey[j] = 0 ∧ ck'.decKey[j] = 0 do
    ck.encKey[i] := 0
    ck.decKey[i] := 0

mp prove CipherKeys.init by
  mp_vcgen
  mp_case loop_entry => simp_all
  mp_case loop_step =>
    first
      | intro j hj hl
        obtain ⟨rfl, -⟩ := Range.split_usize hsplit
        simp only [List.length_append, List.length_singleton] at hl
        rw [Vector.getElem_set, Vector.getElem_set]
        split
        · exact ⟨rfl, rfl⟩
        · exact hinv j hj (by omega)
      | (exfalso; simp_all)
  mp_case loop_exit =>
    simp only [CipherKeys.init.Post, length_range_usize] at *
    exact fun j hj => hinv j hj hj
  all_goals (try simp_all)
  all_goals (have := Range.split_usize ‹_ = _ ++ _ :: _›; omega)

/- Install encryption and decryption keys into `ck`. -/
public mp def CipherKeys.install (ck : &mut CipherKeys) (ek dk : &Arr (Secret UInt8) 32) :
    Unit := do
  for i in 0...<32 do
    ck.encKey[i] := ek[i]
    ck.decKey[i] := dk[i]

/- Zeroize both AEAD keys in `ck` on connection close or error. -/
set_option mp.autoProve false in
public mp def CipherKeys.zeroize (ck : &mut CipherKeys)
    ensures ∀ i (h : i < 32), ck'.encKey[i] = 0 ∧ ck'.decKey[i] = 0 : Unit := do
  for i in 0...<32 invariant pref _ =>
      ∀ j (h : j < 32), j < pref.length → ck'.encKey[j] = 0 ∧ ck'.decKey[j] = 0 do
    ck.encKey[i] := 0
    ck.decKey[i] := 0

mp prove CipherKeys.zeroize by
  mp_vcgen
  mp_case loop_entry => simp_all
  mp_case loop_step =>
    first
      | intro j hj hl
        obtain ⟨rfl, -⟩ := Range.split_usize hsplit
        simp only [List.length_append, List.length_singleton] at hl
        rw [Vector.getElem_set, Vector.getElem_set]
        split
        · exact ⟨rfl, rfl⟩
        · exact hinv j hj (by omega)
      | (exfalso; simp_all)
  mp_case loop_exit =>
    simp only [CipherKeys.zeroize.Post, length_range_usize] at *
    exact fun j hj => hinv j hj hj
  all_goals (try simp_all)
  all_goals (have := Range.split_usize ‹_ = _ ++ _ :: _›; omega)

/- Construct `CipherKeys` by widening 32-byte encryption and decryption key buffers. -/
public mp def CipherKeys.fromBytes (encBytes decBytes : &Arr UInt8 32) : CipherKeys := do
  let mut ek : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut dk : Arr (Secret UInt8) 32 := .replicate _ 0
  for i in 0...<32 do
    ek[i] := encBytes[i]
    dk[i] := decBytes[i]
  return ⟨ek, dk⟩

mp guard CipherState
  ops [CipherState.init, CipherState.install, CipherState.nextSendSeq, CipherState.nextRecvSeq,
    CipherState.zeroize]
  rel CipherState.Step

mp guard CipherKeys
  ops [CipherKeys.init, CipherKeys.install, CipherKeys.zeroize]
  rel CipherKeys.Step

/-! ## AEAD transport sealing and opening -/

/-- Pure 32-byte key as natural numbers (`0..255`). -/
@[expose]
public def sshKeyNats (key : Vector (Secret UInt8) 32) : List Nat :=
  key.toList.map (fun b => (declassify b).toNat)

/-- Pure 12-byte little-endian sequence nonce (`0^4 || LE64(seq)`). -/
@[expose]
public def sshNonceNats (seq : Nat) : List Nat :=
  [0, 0, 0, 0,
    seq % 256, (seq >>> 8) % 256,
    (seq >>> 16) % 256, (seq >>> 24) % 256,
    (seq >>> 32) % 256, (seq >>> 40) % 256,
    (seq >>> 48) % 256, (seq >>> 56) % 256]

/-- Pure 12-byte OpenSSH big-endian sequence nonce (`0^4 || BE64(seq)`). -/
@[expose]
public def sshNonceNatsBE (seq : Nat) : List Nat :=
  [0, 0, 0, 0,
    (seq >>> 56) % 256, (seq >>> 48) % 256,
    (seq >>> 40) % 256, (seq >>> 32) % 256,
    (seq >>> 24) % 256, (seq >>> 16) % 256,
    (seq >>> 8) % 256, seq % 256]

/-- Pure OpenSSH `chacha20-poly1305@openssh.com` 4-byte packet-length encryption/decryption
under `K_1` at ChaCha20 block counter `0` and big-endian sequence nonce. -/
@[expose]
public def sshChaChaLengthMaskSpec (k1 : List Nat) (seq : Nat) (lenBytes : List Nat) :
    List Nat :=
  Rfc8439.encrypt k1 0 (sshNonceNatsBE seq) lenBytes

/-- Encrypting the 4-byte packet length twice with `sshChaChaLengthMaskSpec` recovers the
original bytes. -/
public theorem sshChaChaLengthMask_involutive (k1 : List Nat) (seq : Nat) (lenBytes : List Nat)
    (hk : k1.length = 32) :
    sshChaChaLengthMaskSpec k1 seq (sshChaChaLengthMaskSpec k1 seq lenBytes) = lenBytes := by
  have hkw : (Rfc8439.leWords k1).length = 8 := by rw [Rfc8439.length_leWords, hk]
  have hnw : (Rfc8439.leWords (sshNonceNatsBE seq)).length = 3 := by
    simp [Rfc8439.length_leWords, sshNonceNatsBE]
  simp only [sshChaChaLengthMaskSpec, Rfc8439.encrypt]
  exact Rfc8439.encryptWords_encryptWords _ 0 _ _ hkw hnw

set_option mp.autoProve false in
mp def sshAeadKey (k : &Arr (Secret UInt8) 32) (out : &mut Arr (Secret LE4) 8)
    ensures Rfc8439.fieldBytes out' = sshKeyNats k : Unit := do
  for i in 0...<8 invariant pref _ =>
      ∀ j (h : j < 8), j < pref.length →
        out'[j].bytes.toList.map (fun b => (declassify b).toNat) =
          [k[4 * j].toNat, k[4 * j + 1].toNat, k[4 * j + 2].toNat, k[4 * j + 3].toNat] do
    out[i] := ⟨#v[k[4 * i], k[4 * i + 1], k[4 * i + 2], k[4 * i + 3]]⟩

mp prove sshAeadKey by
  mp_vcgen
  mp_case loop_entry => simp_all
  mp_case loop_step =>
    first
      | (intro j hj hl
         obtain ⟨rfl, -⟩ := Range.split_usize hsplit
         try simp only [List.length_append, List.length_singleton] at hl
         rw [Vector.getElem_set]
         split
         · subst_vars; simp [Vector.toList, declassify]
         · exact hinv j hj (by omega))
      | (obtain ⟨rfl, -⟩ := Range.split_usize hsplit; simp_all [sizeMax_eq]; omega)
  mp_case loop_exit =>
    simp only [sshAeadKey.Post, length_range_usize] at *
    have h8 : ∀ j (hj : j < 8), out'[j].bytes.toList.map (fun b => (declassify b).toNat) =
        [k[4 * j].toNat, k[4 * j + 1].toNat, k[4 * j + 2].toNat, k[4 * j + 3].toNat] :=
      fun j hj => hinv j hj hj
    unfold Rfc8439.fieldBytes sshKeyNats
    have hl : ∀ (v : Vector LE4 8) (kv : Vector UInt8 32),
        (∀ j (hj : j < 8), v[j].bytes.toList.map UInt8.toNat =
          [kv[4 * j].toNat, kv[4 * j + 1].toNat, kv[4 * j + 2].toNat, kv[4 * j + 3].toNat]) →
        (v.toList.map fun f => f.bytes.toList.map UInt8.toNat).flatten =
          kv.toList.map UInt8.toNat := by
      intro v kv hv
      have ha0 := hv 0 (by omega); have ha1 := hv 1 (by omega)
      have ha2 := hv 2 (by omega); have ha3 := hv 3 (by omega)
      have ha4 := hv 4 (by omega); have ha5 := hv 5 (by omega)
      have ha6 := hv 6 (by omega); have ha7 := hv 7 (by omega)
      have hv_eq : v.toList = [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7]] := by
        apply List.ext_getElem (by simp)
        intro i hi1 _
        simp only [Vector.length_toList] at hi1
        match i with
        | 0 => simp | 1 => simp | 2 => simp | 3 => simp
        | 4 => simp | 5 => simp | 6 => simp | 7 => simp
        | _ + 8 => omega
      have hkv_eq : kv.toList.map UInt8.toNat =
          [kv[0].toNat, kv[1].toNat, kv[2].toNat, kv[3].toNat,
           kv[4].toNat, kv[5].toNat, kv[6].toNat, kv[7].toNat,
           kv[8].toNat, kv[9].toNat, kv[10].toNat, kv[11].toNat,
           kv[12].toNat, kv[13].toNat, kv[14].toNat, kv[15].toNat,
           kv[16].toNat, kv[17].toNat, kv[18].toNat, kv[19].toNat,
           kv[20].toNat, kv[21].toNat, kv[22].toNat, kv[23].toNat,
           kv[24].toNat, kv[25].toNat, kv[26].toNat, kv[27].toNat,
           kv[28].toNat, kv[29].toNat, kv[30].toNat, kv[31].toNat] := by
        apply List.ext_getElem (by simp)
        intro i hi1 _
        simp only [List.length_map, Vector.length_toList] at hi1
        match i with
        | 0 => simp | 1 => simp | 2 => simp | 3 => simp
        | 4 => simp | 5 => simp | 6 => simp | 7 => simp
        | 8 => simp | 9 => simp | 10 => simp | 11 => simp
        | 12 => simp | 13 => simp | 14 => simp | 15 => simp
        | 16 => simp | 17 => simp | 18 => simp | 19 => simp
        | 20 => simp | 21 => simp | 22 => simp | 23 => simp
        | 24 => simp | 25 => simp | 26 => simp | 27 => simp
        | 28 => simp | 29 => simp | 30 => simp | 31 => simp
        | _ + 32 => omega
      rw [hv_eq, hkv_eq]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]
      rfl
    exact hl out' k h8
  all_goals (try simp_all [sizeMax_eq])
  all_goals (have := Range.split_usize ‹_ = _ ++ _ :: _›; omega)

set_option mp.autoProve false in
mp def sshNonceOf (seq : UInt64) (out : &mut Arr LE4 3)
    ensures Rfc8439.fieldBytes out' = sshNonceNats seq : Unit := do
  out[0] := ⟨#v[0, 0, 0, 0]⟩
  out[1] := ⟨#v[(seq % 256).toUInt8, ((seq >>> 8) % 256).toUInt8,
    ((seq >>> 16) % 256).toUInt8, ((seq >>> 24) % 256).toUInt8]⟩
  out[2] := ⟨#v[((seq >>> 32) % 256).toUInt8, ((seq >>> 40) % 256).toUInt8,
    ((seq >>> 48) % 256).toUInt8, ((seq >>> 56) % 256).toUInt8]⟩

mp prove sshNonceOf by
  mp_vcgen
  mp_case post =>
    simp only [sshNonceOf.Post, Rfc8439.fieldBytes, sshNonceNats, Vector.toList_set]
    have hmod : ∀ x : UInt64, (x % 256).toUInt8.toNat = x.toNat % 256 := by
      intro x
      change (UInt8.ofNat (x % 256).toNat).toNat = x.toNat % 256
      rw [UInt8.toNat_ofNat', UInt64.toNat_mod]
      exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
    have hshr : ∀ (k : UInt64), k.toNat < 64 →
        ((seq >>> k) % 256).toUInt8.toNat = (seq.toNat >>> k.toNat) % 256 := by
      intro k hk
      rw [hmod, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hk]
    have hout : out.toList = [out[0], out[1], out[2]] := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp only [Vector.length_toList] at hi
      match i with
      | 0 => simp | 1 => simp | 2 => simp | n + 3 => exact absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
    rw [hout]
    simp only [List.set, List.map_cons, List.map_nil, Vector.toList_mk,
      List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [hshr 8 (by decide), hshr 16 (by decide), hshr 24 (by decide),
      hshr 32 (by decide), hshr 40 (by decide), hshr 48 (by decide), hshr 56 (by decide), hmod]
    simp [UInt64.reduceToNat]
  all_goals try decide
  all_goals try (simp only [Scalar.toNat_u64]; decide)
  all_goals try (rw [UInt64.toNat_mod]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
  all_goals try (exfalso; simp_all [Scalar.toNat_u64, UInt64.toNat_mod, UInt64.reduceToNat])
  all_goals (exact absurd (Nat.mod_lt _ (by decide : 0 < 256)) (Nat.not_lt_of_ge ‹_›))

/- Construct OpenSSH big-endian sequence nonce (`0^4 || BE64(seq)`) in `out`. -/
set_option mp.autoProve false in
mp def sshNonceOfBE (seq : UInt64) (out : &mut Arr LE4 3)
    ensures Rfc8439.fieldBytes out' = sshNonceNatsBE seq : Unit := do
  out[0] := ⟨#v[0, 0, 0, 0]⟩
  out[1] := ⟨#v[((seq >>> 56) % 256).toUInt8, ((seq >>> 48) % 256).toUInt8,
    ((seq >>> 40) % 256).toUInt8, ((seq >>> 32) % 256).toUInt8]⟩
  out[2] := ⟨#v[((seq >>> 24) % 256).toUInt8, ((seq >>> 16) % 256).toUInt8,
    ((seq >>> 8) % 256).toUInt8, (seq % 256).toUInt8]⟩

mp prove sshNonceOfBE by
  mp_vcgen
  mp_case post =>
    simp only [sshNonceOfBE.Post, Rfc8439.fieldBytes, sshNonceNatsBE, Vector.toList_set]
    have hmod : ∀ x : UInt64, (x % 256).toUInt8.toNat = x.toNat % 256 := by
      intro x
      change (UInt8.ofNat (x % 256).toNat).toNat = x.toNat % 256
      rw [UInt8.toNat_ofNat', UInt64.toNat_mod]
      exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
    have hshr : ∀ (k : UInt64), k.toNat < 64 →
        ((seq >>> k) % 256).toUInt8.toNat = (seq.toNat >>> k.toNat) % 256 := by
      intro k hk
      rw [hmod, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hk]
    have hout : out.toList = [out[0], out[1], out[2]] := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp only [Vector.length_toList] at hi
      match i with
      | 0 => simp | 1 => simp | 2 => simp | n + 3 => exact absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
    rw [hout]
    simp only [List.set, List.map_cons, List.map_nil, Vector.toList_mk,
      List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [hshr 8 (by decide), hshr 16 (by decide), hshr 24 (by decide),
      hshr 32 (by decide), hshr 40 (by decide), hshr 48 (by decide), hshr 56 (by decide), hmod]
    simp [UInt64.reduceToNat]
  all_goals try decide
  all_goals try (simp only [Scalar.toNat_u64]; decide)
  all_goals try (rw [UInt64.toNat_mod]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
  all_goals try (exfalso; simp_all [Scalar.toNat_u64, UInt64.toNat_mod, UInt64.reduceToNat])
  all_goals (exact absurd (Nat.mod_lt _ (by decide : 0 < 256)) (Nat.not_lt_of_ge ‹_›))

set_option mp.autoProve false in
mp def widenSlice2048 (src : &[UInt8]) (dst : &mut Arr (Secret UInt8) 2048)
    requires src.len ≤ 2048
    ensures ∀ i (h : i < src.len ∧ i < 2048), (declassify dst'[i]).toNat = src[i].toNat : Unit := do
  for i in 0...<min src.len 2048 invariant pref _ =>
      ∀ j (h : j < src.len ∧ j < 2048), j < pref.length → (declassify dst'[j]).toNat = src[j].toNat do
    let b : Secret UInt8 := src[i]
    dst[i] := b

mp prove widenSlice2048 by
  mp_vcgen
  case loop_entry.i => simp_all
  case loop_step.i.then =>
    intro j hj _hl
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [decide_eq_true_eq] at h_then
    exact hinv j hj (by omega)
  case loop_step.i.else =>
    intro j hj hl
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton] at hl
    simp only [Vector.getElem_set]
    split
    · subst_vars; simp [Slice.toVector, declassify]
    · exact hinv j hj (by omega)
  case loop_exit.i =>
    simp only [widenSlice2048.Post] at *
    have h2048 : ({ lo := 0, hi := 2048 } : Range Nat).toList.length = 2048 := by simp [Range.toList]
    rw [h2048] at hinv
    intro j hj
    exact hinv j hj (by omega)
  all_goals (obtain ⟨rfl, -⟩ := Range.split_usize hsplit; simp_all [widenSlice2048.Pre, Slice.len]; try omega)

set_option mp.autoProve false in
mp def declassifySlice2048 (src : &Arr (Secret UInt8) 2048) (n : usize) (dst : &mut [UInt8])
    requires n ≤ 2048 ∧ n ≤ dst.len
    ensures ∀ i (h : i < n ∧ i < 2048 ∧ i < dst.len), dst'[i].toNat = (declassify src[i]).toNat : Unit := do
  for i in 0...<min n 2048 invariant pref _ =>
      ∀ j (h : j < n ∧ j < 2048 ∧ j < dst.len), j < pref.length → dst'[j].toNat = (declassify src[j]).toNat do
    dst[i] := declassify src[i]

mp prove declassifySlice2048 by
  mp_vcgen
  case loop_entry.i => simp_all
  case loop_step.i.then =>
    intro j hj _hl
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [decide_eq_true_eq] at h_then
    exact hinv j hj (by omega)
  case loop_step.i.else =>
    intro j hj hl
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton] at hl
    simp only [Vector.getElem_set]
    split
    · subst_vars; simp [declassify]
    · exact hinv j hj (by omega)
  case loop_exit.i =>
    simp only [declassifySlice2048.Post] at *
    have h2048 : ({ lo := 0, hi := 2048 } : Range Nat).toList.length = 2048 := by simp [Range.toList]
    rw [h2048] at hinv
    intro j hj
    exact hinv j hj (by omega)
  all_goals (obtain ⟨rfl, -⟩ := Range.split_usize hsplit; simp_all [declassifySlice2048.Pre, Slice.len]; try omega)

set_option mp.autoProve false in
public mp def copyArr32 (src : &Arr UInt8 32) (dst : &mut Arr UInt8 32)
    ensures dst' = src : Unit := do
  for i in 0...<32 invariant pref _ =>
      ∀ j (h : j < 32), j < pref.length → dst'[j] = src[j] do
    dst[i] := src[i]

mp prove copyArr32 by
  mp_vcgen
  mp_case loop_entry => simp_all
  mp_case loop_step =>
    first
      | intro j hj hl
        obtain ⟨rfl, -⟩ := Range.split_usize hsplit
        simp only [List.length_append, List.length_singleton] at hl
        rw [Vector.getElem_set]
        split
        · subst_vars; rfl
        · exact hinv j hj (by omega)
      | (exfalso; simp_all)
  mp_case loop_exit =>
    simp only [copyArr32.Post, length_range_usize] at *
    exact Vector.ext fun j hj => hinv j hj hj
  all_goals (try simp_all)
  all_goals (have := Range.split_usize ‹_ = _ ++ _ :: _›; omega)

mp def widenSlice512 (src : &[UInt8]) (dst : &mut Arr (Secret UInt8) 512)
    requires src.len ≤ 512 : Unit := do
  for i in 0...<min src.len 512 do
    let b : Secret UInt8 := src[i]
    dst[i] := b

/- Encrypt or decrypt the 4-byte SSH packet length under `K_1` at ChaCha20 block counter `0`
with big-endian sequence number `seq` (`chacha20-poly1305@openssh.com`). -/
set_option mp.autoProve false in
public mp def sshChaChaCryptLength (k1 : &Arr (Secret UInt8) 32) (seq : UInt64)
    (lenIn : &[UInt8]) (lenOut : &mut Arr UInt8 4)
    requires lenIn.len = 4 : Unit := do
  let mut kwSec : Arr (Secret LE4) 8 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩,
    ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  sshAeadKey (&k1) (&mut kwSec)
  let mut kw : Arr (Secret UInt64) 8 := .replicate _ 0
  keyWords (&kwSec) (&mut kw)
  let mut nonce : Arr LE4 3 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  sshNonceOfBE seq (&mut nonce)
  let mut nw : Arr UInt64 3 := .replicate _ 0
  nonceWords (&nonce) (&mut nw)
  let mut st : Arr (Secret UInt64) 16 := .replicate _ 0
  chachaState (&kw) 0 (&nw) (&mut st)
  let mut ks : Arr (Secret UInt64) 16 := .replicate _ 0
  chachaBlock (&st) (&mut ks)
  let w := ks[0]
  lenOut[0] := declassify (lenIn[0] ^^^ (w &&& 255).toUInt8)
  lenOut[1] := declassify (lenIn[1] ^^^ ((w >>> 8) &&& 255).toUInt8)
  lenOut[2] := declassify (lenIn[2] ^^^ ((w >>> 16) &&& 255).toUInt8)
  lenOut[3] := declassify (lenIn[3] ^^^ ((w >>> 24) &&& 255).toUInt8)

mp prove sshChaChaCryptLength by
  mp_vcgen
  all_goals try clear h_sshAeadKey h_keyWords h_sshNonceOfBE h_nonceWords h_chachaState h_chachaBlock
  all_goals simp only [sshChaChaCryptLength.Pre, sshChaChaCryptLength.Post, sshAeadKey.Pre,
    keyWords.Pre, sshNonceOfBE.Pre, nonceWords.Pre, chachaState.Pre, chachaBlock.Pre,
    Slice.len] at *
  all_goals try {
    simp only [UInt64.toNat_and, UInt64.reduceToNat] at *
    have hand : ∀ n : Nat, n &&& 255 < 256 := fun n => Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    first
    | exact hand _
    | (exfalso; exact absurd (hand _) (Nat.not_lt_of_ge ‹256 ≤ _ &&& 255›))
    | (exfalso; exact ‹¬ _ &&& 255 < 256› (hand _))
  }
  all_goals first | trivial | omega

/- Seal `pt` with `aad` under `key` and `seq` into `out` (`pt.len + 16` bytes), using `ptSec`
as the secret plaintext staging buffer. Exposes `Rfc8439.aeadSeal` from `Aead.aeadSeal.Post`. -/
set_option mp.autoProve false in
public mp def sshAeadSeal (key : &Arr (Secret UInt8) 32) (seq : UInt64) (aad : &[UInt8])
    (pt : &[UInt8]) (ptSec : &mut Arr (Secret UInt8) 2048) (out : &mut [UInt8]) ensures
    (∀ n, result = ok n → n = pt.len + 16 ∧
      (out'.toList.map UInt8.toNat).take n =
        Rfc8439.aeadSeal (sshKeyNats key) (sshNonceNats seq)
          (aad.toList.map UInt8.toNat) (pt.toList.map UInt8.toNat)) :
    Result Unit usize := do
  if pt.len > 2048 then
    return err ()
  if aad.len > 256 then
    return err ()
  if out.len < pt.len + aeadTagLen then
    return err ()
  let mut kw : Arr (Secret LE4) 8 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩,
    ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  sshAeadKey (&key) (&mut kw)
  let mut nonce : Arr LE4 3 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  sshNonceOf seq (&mut nonce)
  widenSlice2048 pt (&mut ptSec)
  match aeadSeal (&kw) (&nonce) aad (&ptSec[0...<pt.len]) out with
  | err _ => return err ()
  | ok n => return ok n

mp prove sshAeadSeal by
  mp_vcgen
  all_goals try have := out.bounded
  all_goals try have := pt.bounded
  all_goals try have := aad.bounded
  all_goals
    simp only [sshAeadSeal.Pre, sshAeadSeal.Post, sshAeadKey.Pre, sshNonceOf.Pre,
      widenSlice2048.Pre, aeadSeal.Pre, Slice.len, Slice.toList_ofVector,
      Vector.length_toList, Scalar.toNat_usize, Scalar.bound_usize, sizeMax, decide_eq_true_eq,
      true_and, and_self, ↓reduceIte, Nat.sub_zero] at *
  mp_case obligation => exfalso; omega
  all_goals try (intro _ hn; cases hn)
  all_goals try (first | trivial | omega |
    (rename_i hx; first
      | (have hxl := congrArg List.length hx; simp only [Vector.length_toList] at hxl; omega)
      | (split at hx <;> {
          have hxl := congrArg List.length hx
          simp only [Vector.length_toList, List.length_take, List.length_drop, Nat.sub_zero] at hxl
          omega })))
  all_goals try (rename_i hif _; split at hif <;> {
    have hxl := congrArg List.length hif
    simp only [Vector.length_toList] at hxl
    omega })
  case post.else.else.else.ok.refl =>
    rename_i h_pt_eq h_aad_eq hif _ hx
    have h_aeadSeal := ‹aeadSeal.Post _ _ _ _ _ _ _›
    have h_sshAeadKey := ‹sshAeadKey.Post _ _ _ _›
    have h_sshNonceOf := ‹sshNonceOf.Post _ _ _ _›
    have h_widenSlice2048 := ‹widenSlice2048.Post _ _ _ _›
    obtain ⟨hnEq, hseal⟩ := h_aeadSeal _ ‹_ = ok _›
    refine ⟨?_, ?_⟩
    · split at hif <;> have hlen := congrArg List.length hif <;>
        simp only [Vector.length_toList, List.length_take, List.length_drop, Nat.sub_zero,
          Slice.len] at hlen hnEq ⊢ <;> omega
    · rw [hx, hseal, h_sshAeadKey, h_sshNonceOf]
      congr 1
      · rw [h_aad_eq]; simp
      · have hx2len := congrArg List.length h_pt_eq
        simp only [Vector.length_toList] at hx2len
        apply List.ext_getElem
        · simp only [List.length_map, Slice.len] at *
          split at hif <;> have hlen2 := congrArg List.length hif <;>
            simp only [Vector.length_toList, List.length_take, List.length_drop, Nat.sub_zero] at hlen2 <;>
            omega
        · intro i hi1 hi2
          simp only [List.getElem_map, List.length_map] at hi1 hi2 ⊢
          have := h_widenSlice2048 i ⟨by simpa [Slice.len, hx2len] using hi2, by omega⟩
          split at hif <;> simp_all [declassify]

/- Open `ct` and 16-byte `tag` with `aad` under `key` and `seq` into `out` (`ct.len` bytes),
using `ptSec` as the secret plaintext staging buffer. Exposes `Rfc8439.aeadOpen` from
`Aead.aeadOpen.Post`. -/
set_option mp.autoProve false in
public mp def sshAeadOpen (key : &Arr (Secret UInt8) 32) (seq : UInt64) (aad : &[UInt8])
    (ct : &[UInt8]) (tag : &[UInt8]) (ptSec : &mut Arr (Secret UInt8) 2048)
    (out : &mut [UInt8]) ensures
    (∀ n, result = ok n → n = ct.len ∧
      Rfc8439.aeadOpen (sshKeyNats key) (sshNonceNats seq)
        (aad.toList.map UInt8.toNat) (ct.toList.map UInt8.toNat)
        (tag.toList.map UInt8.toNat) = some ((out'.toList.map UInt8.toNat).take n)) ∧
    (result = err () → ct.len > 2048 ∨ aad.len > 256 ∨ tag.len ≠ 16 ∨ out.len < ct.len ∨
      Rfc8439.aeadOpen (sshKeyNats key) (sshNonceNats seq)
        (aad.toList.map UInt8.toNat) (ct.toList.map UInt8.toNat)
        (tag.toList.map UInt8.toNat) = none) :
    Result Unit usize := do
  if ct.len > 2048 then
    return err ()
  if aad.len > 256 then
    return err ()
  if tag.len != aeadTagLen then
    return err ()
  if out.len < ct.len then
    return err ()
  let mut kw : Arr (Secret LE4) 8 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩,
    ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  sshAeadKey (&key) (&mut kw)
  let mut nonce : Arr LE4 3 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  sshNonceOf seq (&mut nonce)
  match aeadOpen (&kw) (&nonce) aad ct tag (&mut ptSec[0...<ct.len]) with
  | err _ => return err ()
  | ok n =>
    declassifySlice2048 (&ptSec) ct.len out
    return ok n

mp prove sshAeadOpen by
  mp_vcgen
  all_goals try have := out.bounded
  all_goals try have := ct.bounded
  all_goals try have := aad.bounded
  all_goals try have := tag.bounded
  all_goals
    simp only [sshAeadOpen.Pre, sshAeadOpen.Post, sshAeadKey.Pre, sshNonceOf.Pre,
      declassifySlice2048.Pre, aeadOpen.Pre, Slice.len, Slice.toList_ofVector,
      Vector.length_toList, sizeMax, bne_iff_ne, ne_eq,
      decide_eq_true_eq, true_and, and_self, ↓reduceIte, Nat.sub_zero] at *
  mp_case obligation => exfalso; omega
  all_goals
    try (
      refine ⟨fun _ hn => ?_, fun _ => ?_⟩
      · cases hn
      · try (left; omega)
        try (right; left; omega)
        try (right; right; left; omega)
        try (right; right; right; left; omega))
  all_goals try (first | trivial | omega |
    (rename_i hx; first
      | (have hxl := congrArg List.length hx; simp only [Vector.length_toList] at hxl; omega)
      | (split at hx <;> {
          have hxl := congrArg List.length hx
          simp only [Vector.length_toList, List.length_take, List.length_drop, Nat.sub_zero] at hxl
          omega })))
  all_goals try (rename_i hif _; split at hif <;> {
    have hxl := congrArg List.length hif
    simp only [Vector.length_toList] at hxl
    omega })
  case post.else.else.else.else.ok =>
    rename_i h_aad_eq h_ct_eq h_tag_eq _ hif2 h_out_eq hx
    have h_aeadOpen := ‹aeadOpen.Post _ _ _ _ _ _ _ _›
    have h_sshAeadKey := ‹sshAeadKey.Post _ _ _ _›
    have h_sshNonceOf := ‹sshNonceOf.Post _ _ _ _›
    have h_declassifySlice2048 := ‹declassifySlice2048.Post _ _ _ _ _›
    refine ⟨fun n hn => ?_, fun h => by cases h⟩
    cases hn
    obtain ⟨hnEq, hopen⟩ := h_aeadOpen.1.1 _ ‹_ = ok _›
    have hctlen := congrArg List.length h_ct_eq
    simp only [Vector.length_toList] at hctlen
    have hnout := hnEq.trans (by simpa [Slice.len] using hctlen)
    have houtlen := congrArg List.length h_out_eq
    simp only [Vector.length_toList] at houtlen
    rw [h_sshAeadKey, h_sshNonceOf, h_aad_eq, h_ct_eq, h_tag_eq] at hopen
    try simp only [Slice.toList_toVector] at hopen
    refine ⟨hnout, ?_⟩
    rw [hopen]
    congr 1
    apply List.ext_getElem
    · simp only [List.length_take, List.length_map, Vector.length_toList, Slice.len] at *
      split at hif2 <;> have hlen2 := congrArg List.length hif2 <;>
        simp only [Vector.length_toList, List.length_append, List.length_take,
          List.length_drop] at hlen2 <;> omega
    · intro i hi1 hi2
      simp only [List.getElem_take, List.getElem_map, List.length_take, List.length_map] at hi1 hi2 ⊢
      simp only [Vector.length_toList] at hi2
      have hdec := h_declassifySlice2048 i ⟨by omega, by omega, by simp only [Slice.len, houtlen]; omega⟩
      simp only [declassify] at hdec
      have hxlen := congrArg List.length hx
      simp only [Vector.length_toList] at hxlen
      have ha := congrArg (·[i]?) hx
      rw [List.getElem?_eq_getElem (by simp; omega),
        List.getElem?_eq_getElem (by simp; omega)] at ha
      simp only [Vector.getElem_toList, Option.some.injEq] at ha
      split at hif2
      · have hget := congrArg (·[i]?) hif2
        rw [List.getElem?_eq_getElem (by simp; omega),
          List.getElem?_eq_getElem (by simp_all [Slice.len])] at hget
        simp only [Vector.getElem_toList, Option.some.injEq] at hget
        simp only [Vector.getElem_toList]
        rw [← hget, ha, hdec]
      · have hget := congrArg (·[i]?) hif2
        rw [List.getElem?_append_left (by simp_all [Slice.len]),
          List.getElem?_eq_getElem (by simp; omega),
          List.getElem?_eq_getElem (by simp_all [Slice.len])] at hget
        simp only [List.take_zero, List.nil_append, Vector.getElem_toList, Option.some.injEq] at hget
        simp only [Vector.getElem_toList]
        rw [← hget, ha, hdec]
  case post.else.else.else.else.err =>
    -- `aeadOpen` returned `err ()`
    rename_i h_aad_eq h_ct_eq h_tag_eq hif1 _
    refine ⟨(fun _ hn => nomatch hn), fun _ => ?_⟩
    have h_aeadOpen := ‹aeadOpen.Post _ _ _ _ _ _ _ _›
    have h_sshAeadKey := ‹sshAeadKey.Post _ _ _ _›
    have h_sshNonceOf := ‹sshNonceOf.Post _ _ _ _›
    have herr := h_aeadOpen.1.2 ‹_ = err _›
    rw [h_sshAeadKey, h_sshNonceOf, h_aad_eq, h_ct_eq, h_tag_eq] at herr
    try simp only [Slice.toList_toVector] at herr
    have hctlen := congrArg List.length h_ct_eq
    simp only [Vector.length_toList] at hctlen
    have haadlen := congrArg List.length h_aad_eq
    simp only [Vector.length_toList] at haadlen
    have htaglen := congrArg List.length h_tag_eq
    simp only [Vector.length_toList] at htaglen
    rcases herr with h1 | h2 | h3 | h4 | h5
    · exfalso; simp only [Slice.len, haadlen] at h1; omega
    · exfalso; simp only [Slice.len, hctlen] at h2; omega
    · exfalso
      split at hif1 <;> have hlen1 := congrArg List.length hif1 <;>
        simp only [Vector.length_toList, List.length_take, List.length_drop, Nat.sub_zero,
          Slice.len] at hlen1 h3 <;> omega
    · exfalso; simp only [Slice.len, htaglen] at h4; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

/-! ## Secret array release / widen and signature blob codecs -/

/- Release a 32-byte public digest or signature from `Secret UInt8` to `UInt8`. -/
set_option mp.autoProve false in
public mp def releaseArr32 (src : &Arr (Secret UInt8) 32) (dst : &mut Arr UInt8 32)
    ensures ∀ j (h : j < 32), dst'[j] = declassify src[j] : Unit := do
  for i in 0...<32 invariant pref _ =>
      ∀ j (h : j < 32), j < pref.length → dst'[j] = declassify src[j] do
    dst[i] := declassify src[i]

mp prove releaseArr32 by
  mp_vcgen
  mp_case loop_entry => simp_all
  mp_case loop_step =>
    first
      | intro j hj hl
        obtain ⟨rfl, -⟩ := Range.split_usize hsplit
        simp only [List.length_append, List.length_singleton] at hl
        rw [Vector.getElem_set]
        split
        · subst_vars; rfl
        · exact hinv j hj (by omega)
      | (exfalso; simp_all)
  mp_case loop_exit =>
    simp only [releaseArr32.Post, length_range_usize] at *
    exact fun j hj => hinv j hj hj
  all_goals (try simp_all)
  all_goals (have := Range.split_usize ‹_ = _ ++ _ :: _›; omega)

/- Release a 64-byte Ed25519 signature from `Secret UInt8` to `UInt8`. -/
set_option mp.autoProve false in
public mp def releaseArr64 (src : &Arr (Secret UInt8) 64) (dst : &mut Arr UInt8 64)
    ensures ∀ j (h : j < 64), dst'[j] = declassify src[j] : Unit := do
  for i in 0...<64 invariant pref _ =>
      ∀ j (h : j < 64), j < pref.length → dst'[j] = declassify src[j] do
    dst[i] := declassify src[i]

mp prove releaseArr64 by
  mp_vcgen
  mp_case loop_entry => simp_all
  mp_case loop_step =>
    first
      | intro j hj hl
        obtain ⟨rfl, -⟩ := Range.split_usize hsplit
        simp only [List.length_append, List.length_singleton] at hl
        rw [Vector.getElem_set]
        split
        · subst_vars; rfl
        · exact hinv j hj (by omega)
      | (exfalso; simp_all)
  mp_case loop_exit =>
    simp only [releaseArr64.Post, length_range_usize] at *
    exact fun j hj => hinv j hj hj
  all_goals (try simp_all)
  all_goals (have := Range.split_usize ‹_ = _ ++ _ :: _›; omega)

/- Encode an `ssh-ed25519` signature blob (`string "ssh-ed25519" || string sig`). -/
set_option mp.autoProve false in
public mp def encodeEd25519SigBlob (w : &mut Writer UInt8) (sig : &[UInt8]) requires
    sig.len = sshEd25519SigLen ∧ w.pos + sshEd25519SigBlobLen ≤ w.end : Unit := do
  Codec.writeLengthPrefixed (&mut w) (&"ssh-ed25519")
  Codec.writeLengthPrefixed (&mut w) sig

mp prove encodeEd25519SigBlob by
  mp_vcgen
  all_goals
    try have := w.inside
    try have := w_data.bounded
    simp_all only [encodeEd25519SigBlob.Pre, encodeEd25519SigBlob.Post,
      Codec.writeLengthPrefixed.Pre, Codec.writeLengthPrefixed.Post,
      Window.pos, Window.end, Window.start_lo, Window.start_hi,
      Slice.len, Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList,
      Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self, true_and, ↓reduceIte, sizeMax_eq]
  all_goals
    try have _h_lit : (#b"ssh-ed25519").toList.length = 11 := by decide
  all_goals
    try
      first
      | exact trivial
      | decide
      | exact Nat.le_refl _
      | exact (slice_le_max _).2
      | exact (window_vec_bounds _ _ (by assumption)).2.2.1
      | exact window_vec_bounds _ _ (by assumption)
      | exact window_sub_vec_bounds _ _ _ (by assumption)
      | exact (by
          have hhi : ∀ {α : Type} {s : Slice α} {k : Nat} (u : Window 0 s.toList.length),
              0 ≤ k ∧ u.hi ≤ s.toList.length ∧ True :=
            fun u => ⟨Nat.zero_le _, u.inside.2.2.1, trivial⟩
          exact hhi (s := w_data) (by assumption))
      | (have := w_data.bounded; omega)
      | omega

/- Decode an `ssh-ed25519` signature blob (`string "ssh-ed25519" || string sig`) into
64-byte `sigOut`. -/
set_option mp.autoProve false in
public mp def decodeEd25519SigBlob (blob : &[UInt8]) (sigOut : &mut Arr UInt8 64) :
    Result Unit Unit := do
  if blob.len != sshEd25519SigBlobLen then
    return err ()
  if blob[0] != 0 then return err ()
  if blob[1] != 0 then return err ()
  if blob[2] != 0 then return err ()
  if blob[3] != 11 then return err ()
  let tag : Arr UInt8 11 := #v[115, 115, 104, 45, 101, 100, 50, 53, 53, 49, 57]
  let mut tagOk := true
  for i in 0...<11 invariant _ _ => True do
    if blob[4 + i] != tag[i] then
      tagOk := false
  if !tagOk then
    return err ()
  if blob[15] != 0 then return err ()
  if blob[16] != 0 then return err ()
  if blob[17] != 0 then return err ()
  if blob[18] != 64 then return err ()
  for i in 0...<64 invariant _ _ => True do
    sigOut[i] := blob[19 + i]
  return ok ()

mp prove decodeEd25519SigBlob by
  mp_vcgen
  all_goals try have := blob.bounded
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try simp only [decodeEd25519SigBlob.Pre, decodeEd25519SigBlob.Post,
    Scalar.toNat_usize, Scalar.bound_usize, sizeMax, bne_iff_ne, ne_eq] at *
  all_goals first | trivial | omega


end Millipede.Examples.Ssh.Crypto

mp unit
