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
  /-- KEX key epoch (strictly incremented on `install`) -/
  epoch : UInt64
  /-- outgoing packet sequence number -/
  sendSeq : UInt64
  /-- incoming packet sequence number -/
  recvSeq : UInt64
  /-- whether AEAD transport encryption is active -/
  active : Bool
  deriving Data

/-- Transport AEAD symmetric keys (`Secret UInt8`), separated from `CipherState` so sequence
numbers and `active` remain public under `mp.constantTime true`. Stores both payload AEAD keys
(`encKey`, `decKey`, `K_2`) and packet-length encryption keys (`encLenKey`, `decLenKey`, `K_1`).
This is data. -/
public structure CipherKeys where
  /-- 32-byte payload encryption key `K_2` for outgoing packets -/
  encKey : Arr (Secret UInt8) 32
  /-- 32-byte payload decryption key `K_2` for incoming packets -/
  decKey : Arr (Secret UInt8) 32
  /-- 32-byte length encryption key `K_1` for outgoing packets -/
  encLenKey : Arr (Secret UInt8) 32
  /-- 32-byte length decryption key `K_1` for incoming packets -/
  decLenKey : Arr (Secret UInt8) 32
  deriving Data

/-- Valid state transitions of `CipherState`: `epoch` is non-decreasing, and within any active
epoch, sequence numbers never decrease. -/
public abbrev CipherState.Step (a b : CipherState) : Prop :=
  a.epoch.toNat < b.epoch.toNat ∨
    (a.epoch = b.epoch ∧
      (b.active = false ∨
        (a.active = true ∧ a.sendSeq.toNat ≤ b.sendSeq.toNat ∧ a.recvSeq.toNat ≤ b.recvSeq.toNat)))

public abbrev CipherKeys.Step (_a _b : CipherKeys) : Prop := True

/- Initialize `cs` to inactive with zero sequence numbers. -/
public mp def CipherState.init (cs : &mut CipherState) ensures
    cs'.active = false ∧ cs'.sendSeq = 0 ∧ cs'.recvSeq = 0 ∧ cs'.epoch = cs.epoch : Unit := do
  cs.sendSeq := 0
  cs.recvSeq := 0
  cs.active := false

/- Activate `cs` after KEX, advance `epoch`, and reset sequence numbers to `0`; refuses if already
active or if `epoch` reached `sshSeqMax`. -/
public mp def CipherState.install (cs : &mut CipherState) ensures
    (cs' = cs ∨ (cs.active = false ∧ cs'.active = true ∧ cs'.sendSeq = 0 ∧ cs'.recvSeq = 0 ∧
      cs'.epoch.toNat = cs.epoch.toNat + 1)) ∧
    (result = ok () → cs.active = false ∧ cs'.active = true ∧ cs'.sendSeq = 0 ∧ cs'.recvSeq = 0 ∧
      cs'.epoch.toNat = cs.epoch.toNat + 1) ∧
    (result = err () → cs' = cs) : Result Unit Unit := do
  if cs.active || cs.epoch ≥ sshSeqMax then
    return err ()
  cs.epoch := cs.epoch + 1
  cs.sendSeq := 0
  cs.recvSeq := 0
  cs.active := true
  return ok ()

/-- Preserves `active` and `epoch` metadata across a `CipherState` sequence step. -/
public abbrev CipherState.SameMeta (a b : CipherState) : Prop :=
  b.active = a.active ∧ b.epoch = a.epoch

/- Advance `cs.sendSeq` without silent wraparound and return the sequence number to use. -/
public mp def CipherState.nextSendSeq (cs : &mut CipherState) requires cs.active = true ensures
    cs.SameMeta cs' ∧
    cs.sendSeq.toNat ≤ cs'.sendSeq.toNat ∧ cs'.recvSeq = cs.recvSeq ∧
    (∀ s, result = ok s → s = cs.sendSeq ∧ cs'.sendSeq.toNat = cs.sendSeq.toNat + 1) :
    Result Unit UInt64 := do
  if cs.sendSeq ≥ sshSeqMax then
    return err ()
  let s := cs.sendSeq
  cs.sendSeq := s + 1
  return ok s

/- Advance `cs.recvSeq` without silent wraparound and return the sequence number to use. -/
public mp def CipherState.nextRecvSeq (cs : &mut CipherState) requires cs.active = true ensures
    cs.SameMeta cs' ∧
    cs'.sendSeq = cs.sendSeq ∧ cs.recvSeq.toNat ≤ cs'.recvSeq.toNat ∧
    (∀ s, result = ok s → s = cs.recvSeq ∧ cs'.recvSeq.toNat = cs.recvSeq.toNat + 1) :
    Result Unit UInt64 := do
  if cs.recvSeq ≥ sshSeqMax then
    return err ()
  let s := cs.recvSeq
  cs.recvSeq := s + 1
  return ok s

/- Deactivate `cs` on connection close or error. -/
public mp def CipherState.zeroize (cs : &mut CipherState) ensures
    cs'.active = false ∧ cs'.sendSeq = 0 ∧ cs'.recvSeq = 0 ∧ cs'.epoch = cs.epoch : Unit := do
  cs.sendSeq := 0
  cs.recvSeq := 0
  cs.active := false

/- Initialize `ck` to zeroized keys. -/
set_option mp.autoProve false in
public mp def CipherKeys.init (ck : &mut CipherKeys)
    ensures ∀ i (h : i < 32),
      ck'.encKey[i] = 0 ∧ ck'.decKey[i] = 0 ∧
      ck'.encLenKey[i] = 0 ∧ ck'.decLenKey[i] = 0 : Unit := do
  for i in 0...<32 invariant pref _ =>
      ∀ j (h : j < 32), j < pref.length →
        ck'.encKey[j] = 0 ∧ ck'.decKey[j] = 0 ∧
        ck'.encLenKey[j] = 0 ∧ ck'.decLenKey[j] = 0 do
    ck.encKey[i] := 0
    ck.decKey[i] := 0
    ck.encLenKey[i] := 0
    ck.decLenKey[i] := 0

mp prove CipherKeys.init by
  mp_vcgen
  mp_case loop_entry => simp_all
  mp_case loop_step =>
    first
      | intro j hj hl
        obtain ⟨rfl, -⟩ := Range.split_usize hsplit
        simp only [List.length_append, List.length_singleton] at hl
        rw [Vector.getElem_set, Vector.getElem_set, Vector.getElem_set, Vector.getElem_set]
        split
        · exact ⟨rfl, rfl, rfl, rfl⟩
        · exact hinv j hj (by omega)
      | (exfalso; simp_all)
  mp_case loop_exit =>
    simp only [CipherKeys.init.Post, length_range_usize] at *
    exact fun j hj => hinv j hj hj
  all_goals (try simp_all)
  all_goals (have := Range.split_usize ‹_ = _ ++ _ :: _›; omega)

/- Install encryption and decryption keys (`K_2` and `K_1`) into `ck`. -/
public mp def CipherKeys.install (ck : &mut CipherKeys)
    (ek dk elk dlk : &Arr (Secret UInt8) 32) : Unit := do
  for i in 0...<32 do
    ck.encKey[i] := ek[i]
    ck.decKey[i] := dk[i]
    ck.encLenKey[i] := elk[i]
    ck.decLenKey[i] := dlk[i]

/- Zeroize all AEAD keys in `ck` on connection close or error by calling `CipherKeys.init`. -/
public mp def CipherKeys.zeroize (ck : &mut CipherKeys)
    ensures ∀ i (h : i < 32),
      ck'.encKey[i] = 0 ∧ ck'.decKey[i] = 0 ∧
      ck'.encLenKey[i] = 0 ∧ ck'.decLenKey[i] = 0 : Unit := do
  CipherKeys.init (&mut ck)

/- Construct `CipherKeys` by widening 32-byte encryption and decryption key buffers. -/
public mp def CipherKeys.fromBytes (encBytes decBytes : &Arr UInt8 32) : CipherKeys := do
  let mut ek : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut dk : Arr (Secret UInt8) 32 := .replicate _ 0
  for i in 0...<32 do
    ek[i] := encBytes[i]
    dk[i] := decBytes[i]
  return ⟨ek, dk, ek, dk⟩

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
  exact Rfc8439.encryptWords_encryptWords 0 _ hkw hnw

/-- Pure OpenSSH `chacha20-poly1305@openssh.com` Poly1305 MAC over raw `encLen || ct`
(without RFC 8439 `pad16` zero-padding or length trailer) using the ChaCha20 block-0 one-time key
under `K_2` and big-endian sequence nonce. -/
@[expose]
public def openSshPoly1305Spec (key : List Nat) (seq : Nat) (encLen ct : List Nat) : List Nat :=
  Rfc8439.mac (Rfc8439.macKey key (sshNonceNatsBE seq)) (encLen ++ ct)

/-- Pure OpenSSH `chacha20-poly1305@openssh.com` sealed body (`ct || tag`) given encrypted
4-byte length `encLen` and plaintext body `pt` (ChaCha20 from block counter `1`). -/
@[expose]
public def openSshSealSpec (key : List Nat) (seq : Nat) (encLen pt : List Nat) : List Nat :=
  let ct := Rfc8439.encrypt key 1 (sshNonceNatsBE seq) pt
  ct ++ openSshPoly1305Spec key seq encLen ct

/-- Pure OpenSSH `chacha20-poly1305@openssh.com` opening: verifies the Poly1305 MAC over
`encLen || ct` and returns `some pt` iff the tag matches, else `none`. -/
@[expose]
public def openSshOpenSpec (key : List Nat) (seq : Nat)
    (encLen ct receivedTag : List Nat) : Option (List Nat) :=
  if openSshPoly1305Spec key seq encLen ct = receivedTag then
    some (Rfc8439.encrypt key 1 (sshNonceNatsBE seq) ct)
  else
    none

/-- Pure OpenSSH `chacha20-poly1305@openssh.com` round-trip: opening a sealed body with the
matching encrypted length and key recovers the exact plaintext. -/
public theorem openSshOpenSpec_sealSpec (key encLen pt : List Nat) (seq : Nat)
    (hk : key.length = 32) :
    let ct := Rfc8439.encrypt key 1 (sshNonceNatsBE seq) pt
    let tag := openSshPoly1305Spec key seq encLen ct
    openSshOpenSpec key seq encLen ct tag = some pt := by
  have hkw : (Rfc8439.leWords key).length = 8 := by
    rw [Rfc8439.length_leWords, hk]
  have hnw : (Rfc8439.leWords (sshNonceNatsBE seq)).length = 3 := by
    simp [Rfc8439.length_leWords, sshNonceNatsBE]
  simp only [openSshOpenSpec, ↓reduceIte, Rfc8439.encrypt]
  exact congrArg some (Rfc8439.encryptWords_encryptWords 1 _ hkw hnw)

/-- Pure OpenSSH `chacha20-poly1305@openssh.com` tag rejection: any mismatched tag returns
`none`. -/
public theorem openSshOpenSpec_bad_tag (key encLen ct receivedTag : List Nat) (seq : Nat)
    (hne : receivedTag ≠ openSshPoly1305Spec key seq encLen ct) :
    openSshOpenSpec key seq encLen ct receivedTag = none := by
  simp [openSshOpenSpec, Ne.symm hne]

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
mp def sshNonceOfDir (isBE : Bool) (seq : UInt64) (out : &mut Arr LE4 3)
    ensures Rfc8439.fieldBytes out' = (if isBE then sshNonceNatsBE seq else sshNonceNats seq) :
    Unit := do
  out[0] := ⟨#v[0, 0, 0, 0]⟩
  if isBE then
    out[1] := ⟨#v[((seq >>> 56) % 256).toUInt8, ((seq >>> 48) % 256).toUInt8,
      ((seq >>> 40) % 256).toUInt8, ((seq >>> 32) % 256).toUInt8]⟩
    out[2] := ⟨#v[((seq >>> 24) % 256).toUInt8, ((seq >>> 16) % 256).toUInt8,
      ((seq >>> 8) % 256).toUInt8, (seq % 256).toUInt8]⟩
  else
    out[1] := ⟨#v[(seq % 256).toUInt8, ((seq >>> 8) % 256).toUInt8,
      ((seq >>> 16) % 256).toUInt8, ((seq >>> 24) % 256).toUInt8]⟩
    out[2] := ⟨#v[((seq >>> 32) % 256).toUInt8, ((seq >>> 40) % 256).toUInt8,
      ((seq >>> 48) % 256).toUInt8, ((seq >>> 56) % 256).toUInt8]⟩

mp prove sshNonceOfDir by
  mp_vcgen
  mp_case post.then =>
    simp only [sshNonceOfDir.Post, Rfc8439.fieldBytes, sshNonceNatsBE, Vector.toList_set]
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
      | 0 => simp | 1 => simp | 2 => simp
      | n + 3 => exact absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
    rw [hout]
    simp only [List.set, List.map_cons, List.map_nil, Vector.toList_mk,
      List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [hshr 8 (by decide), hshr 16 (by decide), hshr 24 (by decide),
      hshr 32 (by decide), hshr 40 (by decide), hshr 48 (by decide), hshr 56 (by decide), hmod]
    simp_all [UInt64.reduceToNat]
  mp_case post.else =>
    simp only [sshNonceOfDir.Post, Rfc8439.fieldBytes, sshNonceNats, Vector.toList_set]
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
      | 0 => simp | 1 => simp | 2 => simp
      | n + 3 => exact absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 3 n))
    rw [hout]
    simp only [List.set, List.map_cons, List.map_nil, Vector.toList_mk,
      List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [hshr 8 (by decide), hshr 16 (by decide), hshr 24 (by decide),
      hshr 32 (by decide), hshr 40 (by decide), hshr 48 (by decide), hshr 56 (by decide), hmod]
    simp_all [UInt64.reduceToNat]
  all_goals try (exfalso; simp only [Scalar.toNat_u64, UInt64.toNat_mod, UInt64.reduceToNat] at *; decide)
  all_goals try (
    exfalso
    simp only [Scalar.toNat_u64, UInt64.toNat_mod, UInt64.toNat_shiftRight, UInt64.reduceToNat] at *
    have hlt := fun n : Nat => Nat.mod_lt n (by decide : 0 < 256)
    have := hlt seq.toNat
    have := hlt (seq.toNat >>> 8)
    have := hlt (seq.toNat >>> 16)
    have := hlt (seq.toNat >>> 24)
    have := hlt (seq.toNat >>> 32)
    have := hlt (seq.toNat >>> 40)
    have := hlt (seq.toNat >>> 48)
    have := hlt (seq.toNat >>> 56)
    omega)
  all_goals (exfalso; omega)

mp def sshNonceOf (seq : UInt64) (out : &mut Arr LE4 3)
    ensures Rfc8439.fieldBytes out' = sshNonceNats seq : Unit := do
  sshNonceOfDir false seq (&mut out)

/- Construct OpenSSH big-endian sequence nonce (`0^4 || BE64(seq)`) in `out`. -/
mp def sshNonceOfBE (seq : UInt64) (out : &mut Arr LE4 3)
    ensures Rfc8439.fieldBytes out' = sshNonceNatsBE seq : Unit := do
  sshNonceOfDir true seq (&mut out)

set_option mp.autoProve false in
mp def widenSlice4160 (src : &[UInt8]) (dst : &mut Arr (Secret UInt8) 4160)
    requires src.len ≤ 4160
    ensures ∀ i (h : i < src.len ∧ i < 4160), (declassify dst'[i]).toNat = src[i].toNat : Unit := do
  for i in 0...<min src.len 4160 invariant pref _ =>
      ∀ j (h : j < src.len ∧ j < 4160), j < pref.length → (declassify dst'[j]).toNat = src[j].toNat do
    let b : Secret UInt8 := src[i]
    dst[i] := b

mp prove widenSlice4160 by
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
    · subst_vars
      simp [Slice.toVector, declassify]
    · exact hinv j hj (by omega)
  case loop_exit.i =>
    simp only [widenSlice4160.Post] at *
    have h4160 : ({ lo := 0, hi := 4160 } : Range Nat).toList.length = 4160 := by simp [Range.toList]
    rw [h4160] at hinv
    intro j hj
    exact hinv j hj (by omega)
  all_goals
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp_all [widenSlice4160.Pre, Slice.len]
    try omega

set_option mp.autoProve false in
mp def declassifySlice4160 (src : &Arr (Secret UInt8) 4160) (n : usize) (dst : &mut [UInt8])
    requires n ≤ 4160 ∧ n ≤ dst.len
    ensures ∀ i (h : i < n ∧ i < 4160 ∧ i < dst.len), dst'[i].toNat = (declassify src[i]).toNat : Unit := do
  for i in 0...<min n 4160 invariant pref _ =>
      ∀ j (h : j < n ∧ j < 4160 ∧ j < dst.len), j < pref.length → dst'[j].toNat = (declassify src[j]).toNat do
    dst[i] := declassify src[i]

mp prove declassifySlice4160 by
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
    · subst_vars
      simp [declassify]
    · exact hinv j hj (by omega)
  case loop_exit.i =>
    simp only [declassifySlice4160.Post] at *
    have h4160 : ({ lo := 0, hi := 4160 } : Range Nat).toList.length = 4160 := by simp [Range.toList]
    rw [h4160] at hinv
    intro j hj
    exact hinv j hj (by omega)
  all_goals
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp_all [declassifySlice4160.Pre, Slice.len]
    try omega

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

public mp def widenSlice512 (src : &[UInt8]) (dst : &mut Arr (Secret UInt8) 512)
    requires src.len ≤ 512 : Unit := do
  for i in 0...<min src.len 512 do
    let b : Secret UInt8 := src[i]
    dst[i] := b

/-- Bundled ChaCha20 block-0 state and hypotheses for `cryptLength_from_block`. -/
private structure CryptLenBlock where
  /-- Input 4-byte length slice. -/
  lenIn : Slice UInt8
  /-- Output 4-byte buffer before writing. -/
  lenOut : Vector UInt8 4
  /-- 32-byte length-encryption key `K_1`. -/
  k1 : Vector UInt8 32
  /-- Packet sequence number. -/
  seq : Nat
  /-- Little-endian key words derived from `k1`. -/
  kw : Vector UInt64 8
  /-- Little-endian nonce words derived from `seq`. -/
  nw : Vector UInt64 3
  /-- ChaCha20 block-0 keystream words. -/
  ks : Vector UInt64 16
  /-- Length of the input slice is 4 bytes. -/
  hlen : lenIn.len = 4
  /-- `kw` holds the RFC 8439 little-endian words of `k1`. -/
  hkw : Ct.nats kw = Rfc8439.leWords (sshKeyNats k1)
  /-- `nw` holds the RFC 8439 little-endian words of the big-endian `seq` nonce. -/
  hnw : Ct.nats nw = Rfc8439.leWords (sshNonceNatsBE seq)
  /-- `ks` is ChaCha20 block 0 for `(kw, nw)`. -/
  hks : Ct.nats ks = Rfc8439.blockOf (Rfc8439.stateOf (Ct.nats kw) (0 : UInt64).toNat (Ct.nats nw))

/-- Index `k < 4` is in bounds for `c.lenIn`. -/
private theorem CryptLenBlock.idxLt (c : CryptLenBlock) {k : Nat} (hk : k < 4) : k < c.lenIn.len := by
  have := c.hlen
  omega

/-- Pure helper linking the four XORed bytes from ChaCha20 block 0 to `sshChaChaLengthMaskSpec`. -/
private theorem cryptLength_from_block (c : CryptLenBlock) :
    let w := c.ks[0]
    let out :=
      c.lenOut.set 0 (declassify (c.lenIn.toVector[0]'(c.idxLt (by decide)) ^^^ (w &&& 255).toUInt8))
        |>.set 1 (declassify (c.lenIn.toVector[1]'(c.idxLt (by decide)) ^^^ ((w >>> 8) &&& 255).toUInt8))
        |>.set 2 (declassify (c.lenIn.toVector[2]'(c.idxLt (by decide)) ^^^ ((w >>> 16) &&& 255).toUInt8))
        |>.set 3 (declassify (c.lenIn.toVector[3]'(c.idxLt (by decide)) ^^^ ((w >>> 24) &&& 255).toUInt8))
    out.toList.map UInt8.toNat =
      sshChaChaLengthMaskSpec (sshKeyNats c.k1) c.seq (c.lenIn.toList.map UInt8.toNat) := by
  intro w out
  have hlenL : c.lenIn.toList.length = 4 := by
    simpa [Slice.len] using c.hlen
  have hlin : c.lenIn.toList =
      [c.lenIn.toList[0], c.lenIn.toList[1], c.lenIn.toList[2], c.lenIn.toList[3]] := by
    apply List.ext_getElem (by simp [hlenL])
    intro i hi _
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | _ + 4 => omega
  have hks0 : ∃ rest, Ct.nats c.ks = c.ks[0].toNat :: rest := by
    refine ⟨(Ct.nats c.ks).tail, ?_⟩
    cases h : Ct.nats c.ks with
    | nil =>
      have hlen_ks := congrArg List.length h
      simp [Ct.nats] at hlen_ks
    | cons hd tl =>
      have h0 : hd = c.ks[0].toNat := by
        have hg := congrArg (·[0]?) h
        have hg' : c.ks[0].toNat = hd := by
          simpa [Ct.nats] using hg
        exact hg'.symm
      rw [h0]
      rfl
  have hout : out.toList =
      [declassify (c.lenIn.toVector[0]'(c.idxLt (by decide)) ^^^ (w &&& 255).toUInt8),
       declassify (c.lenIn.toVector[1]'(c.idxLt (by decide)) ^^^ ((w >>> 8) &&& 255).toUInt8),
       declassify (c.lenIn.toVector[2]'(c.idxLt (by decide)) ^^^ ((w >>> 16) &&& 255).toUInt8),
       declassify (c.lenIn.toVector[3]'(c.idxLt (by decide)) ^^^ ((w >>> 24) &&& 255).toUInt8)] := by
    apply List.ext_getElem (by simp [out])
    intro i hi _
    simp only [Vector.length_toList] at hi
    match i with
    | 0 => simp [out]
    | 1 => simp [out]
    | 2 => simp [out]
    | 3 => simp [out]
    | _ + 4 => omega
  have hks_zero : Ct.nats c.ks = Rfc8439.blockOf (Rfc8439.stateOf (Ct.nats c.kw) 0 (Ct.nats c.nw)) :=
    c.hks
  rw [hout, sshChaChaLengthMaskSpec, Rfc8439.encrypt, ← c.hkw, ← c.hnw, hlin]
  simp only [List.map_cons, List.map_nil, Rfc8439.encryptWords, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceDiv, Rfc8439.keyStream, List.append_nil]
  rw [← hks_zero]
  rcases hks0 with ⟨rest, hks_cons⟩
  rw [hks_cons]
  simp only [Rfc8439.serialize, List.flatMap_cons, Rfc8439.leBytes, List.cons_append,
    List.nil_append, List.zipWith_cons_cons, List.zipWith_nil_left, declassify]
  simp only [List.cons.injEq, and_true, Slice.toVector, w]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Rfc8439.toNat_xor_low _ _
  · exact Rfc8439.toNat_xor_shift _ _ 8 (by decide)
  · rw [Rfc8439.toNat_xor_shift _ _ 16 (by decide), Nat.div_div_eq_div_mul]
    rfl
  · rw [Rfc8439.toNat_xor_shift _ _ 24 (by decide), Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    rfl

/- Encrypt or decrypt the 4-byte SSH packet length under `K_1` at ChaCha20 block counter `0`
with big-endian sequence number `seq` (`chacha20-poly1305@openssh.com`), refining
`sshChaChaLengthMaskSpec`. -/
set_option mp.autoProve false in
public mp def sshChaChaCryptLength (k1 : &Arr (Secret UInt8) 32) (seq : UInt64)
    (lenIn : &[UInt8]) (lenOut : &mut Arr UInt8 4)
    requires lenIn.len = 4
    ensures lenOut'.toList.map UInt8.toNat =
      sshChaChaLengthMaskSpec (sshKeyNats k1) seq (lenIn.toList.map UInt8.toNat) : Unit := do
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
  all_goals
    simp only [sshChaChaCryptLength.Pre, sshChaChaCryptLength.Post, sshAeadKey.Pre,
      keyWords.Pre, sshNonceOfBE.Pre, nonceWords.Pre, chachaState.Pre, chachaBlock.Pre,
      Slice.len] at *
  case post =>
    simp only [sshAeadKey.Post, keyWords.Post, sshNonceOfBE.Post, nonceWords.Post,
      chachaState.Post, chachaBlock.Post] at *
    have ⟨hkw_eq, hkw_w⟩ := Rfc8439.fields_words _ _ h_keyWords
    have ⟨hnw_eq, hnw_w⟩ := Rfc8439.fields_words _ _ h_nonceWords
    rw [h_sshAeadKey] at hkw_eq
    rw [h_sshNonceOfBE] at hnw_eq
    have hws := Rfc8439.words_stateOf hkw_w hnw_w (0 : UInt64).toNat
    rw [← h_chachaState] at hws
    have hks := h_chachaBlock hws
    rw [h_chachaState] at hks
    exact cryptLength_from_block {
      lenIn := lenIn
      lenOut := lenOut
      k1 := k1
      seq := seq.toNat
      kw := _
      nw := _
      ks := _
      hlen := by simpa [Slice.len] using ‹lenIn.toList.length = 4›
      hkw := hkw_eq
      hnw := hnw_eq
      hks := hks
    }
  all_goals try {
    simp only [UInt64.toNat_and, UInt64.reduceToNat] at *
    have hand : ∀ n : Nat, n &&& 255 < 256 := fun n => Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    first
    | exact hand _
    | (exfalso
       exact absurd (hand _) (Nat.not_lt_of_ge ‹256 ≤ _ &&& 255›))
    | (exfalso
       exact ‹¬ _ &&& 255 < 256› (hand _))
  }
  all_goals first | trivial | omega

/-! ## Secret array release / widen and signature blob codecs -/

/- Release up to 64 public bytes from `Secret UInt8` slice `src` to `dst`. -/
set_option mp.autoProve false in
public mp def releaseSlice (src : &[Secret UInt8]) (dst : &mut [UInt8])
    requires src.len = dst.len ∧ dst.len ≤ 64
    ensures ∀ j, j < dst.len → dst'[j]! = declassify src[j]! : Unit := do
  for i in 0...<min src.len 64 invariant pref _ =>
      ∀ j, j < dst.len → j < pref.length → dst'[j]! = declassify src[j]! do
    dst[i] := declassify src[i]

mp prove releaseSlice by
  mp_vcgen
  all_goals try have := dst.bounded
  all_goals try have := src.bounded
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals simp only [releaseSlice.Pre, releaseSlice.Post, Slice.len, sizeMax,
    length_range_usize, decide_eq_true_eq] at *
  all_goals try omega
  mp_case loop_entry => simp_all
  mp_case loop_step =>
    first
      | (intro j hj hl
         simp only [List.length_append, List.length_singleton] at hl
         rw [getElem!_pos _ _ (by omega), Vector.getElem_set]
         split
         · subst_vars; rw [getElem!_pos _ _ (by omega)]; rfl
         · have hp := hinv j hj (by omega)
           rw [getElem!_pos _ _ (by omega)] at hp
           exact hp)
      | (intro j hj _; exact hinv j hj (by omega))
      | (exfalso; simp_all; omega)
  mp_case loop_exit =>
    intro j hj
    exact hinv j hj (by omega)

/- Release a 32-byte public digest or signature from `Secret UInt8` to `UInt8`. -/
set_option mp.autoProve false in
public mp def releaseArr32 (src : &Arr (Secret UInt8) 32) (dst : &mut Arr UInt8 32)
    ensures ∀ j (h : j < 32), dst'[j] = declassify src[j] : Unit := do
  releaseSlice (&src[0...<32]) (&mut dst[0...<32])

mp prove releaseArr32 by
  mp_vcgen
  all_goals try have := sizeMax_eq
  all_goals try simp_all [releaseArr32.Post, releaseSlice.Pre, releaseSlice.Post, Slice.len, getElem!_pos]
  all_goals try omega
  mp_case post =>
    intro j hj
    have ha := congrArg (fun l : List UInt8 => l[j]!) ‹a.toList = _›
    rw [getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by simp_all)] at ha
    simp only [Vector.getElem_toList] at ha
    exact ha.trans (h_releaseSlice j hj)

/- Release a 64-byte Ed25519 signature from `Secret UInt8` to `UInt8`. -/
set_option mp.autoProve false in
public mp def releaseArr64 (src : &Arr (Secret UInt8) 64) (dst : &mut Arr UInt8 64)
    ensures ∀ j (h : j < 64), dst'[j] = declassify src[j] : Unit := do
  releaseSlice (&src[0...<64]) (&mut dst[0...<64])

mp prove releaseArr64 by
  mp_vcgen
  all_goals try have := sizeMax_eq
  all_goals try simp_all [releaseArr64.Post, releaseSlice.Pre, releaseSlice.Post, Slice.len, getElem!_pos]
  all_goals try omega
  mp_case post =>
    intro j hj
    have ha := congrArg (fun l : List UInt8 => l[j]!) ‹a.toList = _›
    rw [getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by simp_all)] at ha
    simp only [Vector.getElem_toList] at ha
    exact ha.trans (h_releaseSlice j hj)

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
  let tag := &"ssh-ed25519"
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


/- Extract the low 8 bits of a secret `UInt64` word. -/
set_option mp.autoProve false in
private mp def lowByte (x : Secret UInt64)
    ensures result = x % 256 : Secret UInt8 :=
  (x &&& 255).toUInt8

mp prove lowByte by
  mp_vcgen
  case post =>
    simp only [lowByte.Post, UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.reduceToNat,
      show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  all_goals
    have hlt := toNat_and_255_lt x
    simp_all [Scalar.toNat_u64]
    try omega

/-- Bundled Poly1305 state, four 32-bit block words, and bounds for `polyBlockNoPad_spec`. -/
private structure PolyBlockArgs where
  /-- Current Poly1305 accumulator and clamped key. -/
  st : Poly
  /-- First 32-bit little-endian word of the block. -/
  t0 : UInt64
  /-- Second 32-bit little-endian word of the block. -/
  t1 : UInt64
  /-- Third 32-bit little-endian word of the block. -/
  t2 : UInt64
  /-- Fourth 32-bit little-endian word of the block. -/
  t3 : UInt64
  /-- Limb bounds on the input accumulator. -/
  hacc : AccBound st.acc
  /-- Clamped limb bounds on the key `r`. -/
  hr : RBound st.r
  /-- Word 0 fits in 32 bits. -/
  ht0 : t0.toNat < 2 ^ 32
  /-- Word 1 fits in 32 bits. -/
  ht1 : t1.toNat < 2 ^ 32
  /-- Word 2 fits in 32 bits. -/
  ht2 : t2.toNat < 2 ^ 32
  /-- Word 3 fits in 32 bits. -/
  ht3 : t3.toNat < 2 ^ 32

/-- Pure algebraic correctness of `polyBlockNoPad`: adding four 32-bit words without `2^128`
and multiplying by `r` modulo `prime` preserves `AccBound` and computes the exact modular
product. -/
private theorem polyBlockNoPad_spec (a : PolyBlockArgs) :
    let h0 := a.st.acc[0] + (a.t0 &&& polyLimbMask)
    let h1 := a.st.acc[1] + (((a.t0 >>> polyLimbBits) ||| (a.t1 <<< 6)) &&& polyLimbMask)
    let h2 := a.st.acc[2] + (((a.t1 >>> 20) ||| (a.t2 <<< 12)) &&& polyLimbMask)
    let h3 := a.st.acc[3] + (((a.t2 >>> 14) ||| (a.t3 <<< 18)) &&& polyLimbMask)
    let h4 := a.st.acc[4] + (a.t3 >>> 8)
    let r0 := a.st.r[0]
    let r1 := a.st.r[1]
    let r2 := a.st.r[2]
    let r3 := a.st.r[3]
    let r4 := a.st.r[4]
    let s1 := r1 * polyFold
    let s2 := r2 * polyFold
    let s3 := r3 * polyFold
    let s4 := r4 * polyFold
    let d0 := h0 * r0 + h1 * s4 + h2 * s3 + h3 * s2 + h4 * s1
    let d1 := h0 * r1 + h1 * r0 + h2 * s4 + h3 * s3 + h4 * s2 + (d0 >>> polyLimbBits)
    let d2 := h0 * r2 + h1 * r1 + h2 * r0 + h3 * s4 + h4 * s3 + (d1 >>> polyLimbBits)
    let d3 := h0 * r3 + h1 * r2 + h2 * r1 + h3 * r0 + h4 * s4 + (d2 >>> polyLimbBits)
    let d4 := h0 * r4 + h1 * r3 + h2 * r2 + h3 * r1 + h4 * r0 + (d3 >>> polyLimbBits)
    let e0 := (d0 &&& polyLimbMask) + (d4 >>> polyLimbBits) * polyFold
    let acc' := ((((a.st.acc.set 0 (e0 &&& polyLimbMask)).set 1
      ((d1 &&& polyLimbMask) + (e0 >>> polyLimbBits))).set 2 (d2 &&& polyLimbMask)).set 3
      (d3 &&& polyLimbMask)).set 4 (d4 &&& polyLimbMask)
    AccBound acc' ∧
      limbs acc' % Rfc8439.prime =
        (limbs a.st.acc + a.t0.toNat + 2 ^ 32 * a.t1.toNat + 2 ^ 64 * a.t2.toNat +
          2 ^ 96 * a.t3.toNat) * limbs a.st.r % Rfc8439.prime := by
  intro h0 h1 h2 h3 h4 r0 r1 r2 r3 r4 s1 s2 s3 s4 d0 d1 d2 d3 d4 e0 acc'
  have hkl := keyLimbs a.t0 a.t1 a.t2 a.t3 ⟨a.ht0, a.ht1, a.ht2, a.ht3⟩
  have hb0 := hkl.b0
  have hb1 := hkl.b1
  have hb2 := hkl.b2
  have hb3 := hkl.b3
  have hb4 := hkl.b4
  have hv := hkl.valEq
  have hc0 := a.hacc.1
  have hc1 := a.hacc.2.1
  have hc2 := a.hacc.2.2.1
  have hc3 := a.hacc.2.2.2.1
  have hc4 := a.hacc.2.2.2.2
  have e0' : h0.toNat = a.st.acc[0].toNat + (a.t0 &&& 67108863).toNat := by
    simp only [h0, polyLimbMask, UInt64.toNat_add]
    omega
  have e1' : h1.toNat = a.st.acc[1].toNat + ((a.t0 >>> 26 ||| a.t1 <<< 6) &&& 67108863).toNat := by
    simp only [h1, polyLimbMask, polyLimbBits, UInt64.toNat_add]
    omega
  have e2' : h2.toNat = a.st.acc[2].toNat + ((a.t1 >>> 20 ||| a.t2 <<< 12) &&& 67108863).toNat := by
    simp only [h2, polyLimbMask, UInt64.toNat_add]
    omega
  have e3' : h3.toNat = a.st.acc[3].toNat + ((a.t2 >>> 14 ||| a.t3 <<< 18) &&& 67108863).toNat := by
    simp only [h3, polyLimbMask, UInt64.toNat_add]
    omega
  have e4' : h4.toNat = a.st.acc[4].toNat + (a.t3 >>> 8).toNat := by
    simp only [h4, UInt64.toNat_add]
    omega
  obtain ⟨mb, mv⟩ := mulStep h0 h1 h2 h3 h4 r0 r1 r2 r3 r4
    ⟨by omega, by omega, by omega, by omega, by omega⟩ a.hr
  refine ⟨?_, ?_⟩
  · simp only [acc', AccBound, Vector.getElem_set, Nat.reduceEqDiff, ↓reduceIte]
    exact mb
  · simp only [acc', limbs, Vector.getElem_set, Nat.reduceEqDiff, ↓reduceIte]
    rw [mv]
    congr 2
    simp only [val, e0', e1', e2', e3', e4'] at hv ⊢
    omega

/- Poly1305 final partial-block accumulation without the `2^128` padding bit (`hibits = 0`),
used when the `0x01` terminator byte has already been placed inside the 16-byte block. -/
set_option mp.autoProve false in
private mp def polyBlockNoPad (st : &mut Poly) (t0 t1 t2 t3 : Secret UInt64)
    ensures AccBound st.acc → RBound st.r → t0 < 2 ^ 32 → t1 < 2 ^ 32 → t2 < 2 ^ 32 →
      t3 < 2 ^ 32 → AccBound st'.acc ∧ st'.r = st.r ∧ st'.pad = st.pad ∧
      limbs st'.acc % Rfc8439.prime =
        (limbs st.acc + t0 + 2 ^ 32 * t1 + 2 ^ 64 * t2 + 2 ^ 96 * t3) *
          limbs st.r % Rfc8439.prime : Unit := do
  let h0 := st.acc[0] +% (t0 &&& polyLimbMask)
  let h1 := st.acc[1] +% (((t0 >>> polyLimbBits) ||| (t1 <<< 6)) &&& polyLimbMask)
  let h2 := st.acc[2] +% (((t1 >>> 20) ||| (t2 <<< 12)) &&& polyLimbMask)
  let h3 := st.acc[3] +% (((t2 >>> 14) ||| (t3 <<< 18)) &&& polyLimbMask)
  let h4 := st.acc[4] +% (t3 >>> 8)
  let r0 := st.r[0]
  let r1 := st.r[1]
  let r2 := st.r[2]
  let r3 := st.r[3]
  let r4 := st.r[4]
  let s1 := r1 *% polyFold
  let s2 := r2 *% polyFold
  let s3 := r3 *% polyFold
  let s4 := r4 *% polyFold
  let d0 := h0 *% r0 +% h1 *% s4 +% h2 *% s3 +% h3 *% s2 +% h4 *% s1
  let d1 := h0 *% r1 +% h1 *% r0 +% h2 *% s4 +% h3 *% s3 +% h4 *% s2 +% (d0 >>> polyLimbBits)
  let d2 := h0 *% r2 +% h1 *% r1 +% h2 *% r0 +% h3 *% s4 +% h4 *% s3 +% (d1 >>> polyLimbBits)
  let d3 := h0 *% r3 +% h1 *% r2 +% h2 *% r1 +% h3 *% r0 +% h4 *% s4 +% (d2 >>> polyLimbBits)
  let d4 := h0 *% r4 +% h1 *% r3 +% h2 *% r2 +% h3 *% r1 +% h4 *% r0 +% (d3 >>> polyLimbBits)
  let e0 := (d0 &&& polyLimbMask) +% (d4 >>> polyLimbBits) *% polyFold
  st.acc[0] := e0 &&& polyLimbMask
  st.acc[1] := (d1 &&& polyLimbMask) +% (e0 >>> polyLimbBits)
  st.acc[2] := d2 &&& polyLimbMask
  st.acc[3] := d3 &&& polyLimbMask
  st.acc[4] := d4 &&& polyLimbMask

mp prove polyBlockNoPad by
  mp_vcgen
  case post =>
    intro hacc hr ht0 ht1 ht2 ht3
    obtain ⟨hb, hm⟩ := polyBlockNoPad_spec {
      st := st
      t0 := t0
      t1 := t1
      t2 := t2
      t3 := t3
      hacc := hacc
      hr := hr
      ht0 := ht0
      ht1 := ht1
      ht2 := ht2
      ht3 := ht3
    }
    exact ⟨hb, rfl, rfl, hm⟩
  all_goals
    exfalso
    simp_all [Scalar.toNat_u64, polyLimbBits]

/-- `leNum` of all-zero bytes is `0`. -/
private theorem leNum_replicate_zero (m : Nat) : Rfc8439.leNum (List.replicate m 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Rfc8439.leNum, List.replicate, List.foldr_cons] at ih ⊢
    rw [ih]

/-- Proof-only layout invariant for a 16-byte partial Poly1305 tail block. -/
private structure LastBlockCond (last tail : List Nat) (rem : Nat) : Prop where
  /-- The padded block is 16 bytes long. -/
  hlast : last.length = 16
  /-- The partial tail is non-empty. -/
  hrem1 : 0 < rem
  /-- The partial tail is strictly shorter than one 16-byte block. -/
  hrem2 : rem < 16
  /-- `tail` has length `rem`. -/
  htail : tail.length = rem
  /-- Bytes `0..<rem` of `last` match `tail`. -/
  hcopy : ∀ k, k < rem → last.getD k 0 = tail.getD k 0
  /-- Byte `rem` holds the `0x01` terminator. -/
  hone : last.getD rem 0 = 1
  /-- Remaining bytes after `rem` are zero. -/
  hzero : ∀ k, rem < k → k < 16 → last.getD k 0 = 0

/-- Four words of a 16-byte final partial block containing `tail` followed by `1` and zeros
evaluate to `leNum tail + 2 ^ (8 * rem)`. -/
private theorem leNum_last_block (last tail : List Nat) (rem : Nat)
    (hc : LastBlockCond last tail rem) :
    Rfc8439.padWord last 0 + 2 ^ 32 * Rfc8439.padWord last 4 +
      2 ^ 64 * Rfc8439.padWord last 8 + 2 ^ 96 * Rfc8439.padWord last 12 =
      Rfc8439.leNum tail + 2 ^ (8 * rem) := by
  have hlast := hc.hlast
  have hrem1 := hc.hrem1
  have hrem2 := hc.hrem2
  have htail := hc.htail
  have hblk := (Rfc8439.leNum_block last 0 (by
    rw [hlast]
    decide)).1
  have hpad : Rfc8439.pad16 last = [] := by
    simp [Rfc8439.pad16, hlast]
  rw [hpad, List.append_nil, Nat.mul_zero, List.drop_zero,
    List.take_of_length_le (by omega)] at hblk
  simp only [Nat.zero_add] at hblk
  rw [← hblk]
  have hlast_eq : last = tail ++ ([1] ++ List.replicate (15 - rem) 0) := by
    apply List.ext_getElem (by
      simp [hlast, htail]
      omega)
    intro i hi1 hi2
    have hget : last[i] = last.getD i 0 := by
      simp [List.getD_eq_getElem?_getD, hi1]
    rw [hget]
    by_cases h1 : i < rem
    · rw [hc.hcopy i h1, List.getElem_append_left (by omega)]
      simp [List.getD_eq_getElem?_getD, htail, h1]
    · by_cases h2 : i = rem
      · subst h2
        rw [hc.hone, List.getElem_append_right (by omega)]
        simp [htail]
      · rw [hc.hzero i (by omega) (by omega), List.getElem_append_right (by omega),
          List.getElem_append_right (by
            simp
            omega)]
        simp
  rw [hlast_eq, Rfc8439.leNum_append, Rfc8439.leNum_append, leNum_replicate_zero]
  simp only [Rfc8439.leNum, List.foldr_cons, List.foldr_nil, htail, Nat.mul_zero, Nat.add_zero,
    Nat.mul_one]
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]

/-- Splitting `Rfc8439.macBlocks` into full 16-byte blocks plus an optional partial tail block. -/
private theorem macBlocks_full_split (r : Nat) (d : List Nat) :
    let fullLen := d.length / 16 * 16
    let rem := d.length - fullLen
    let fullAcc :=
      Rfc8439.macBlocks r (d.length / 16)
        (d.take fullLen ++ Rfc8439.pad16 (d.take fullLen)) 0
    if rem = 0 then
      Rfc8439.macBlocks r ((d.length + 15) / 16) d 0 = fullAcc
    else
      Rfc8439.macBlocks r ((d.length + 15) / 16) d 0 =
        (fullAcc + Rfc8439.leNum (d.drop fullLen) + 2 ^ (8 * rem)) * r % Rfc8439.prime := by
  intro fullLen rem fullAcc
  have hfl : fullLen ≤ d.length := Nat.div_mul_le_self d.length 16
  have htakeLen : (d.take fullLen).length = 16 * (d.length / 16) := by
    rw [List.length_take, Nat.min_eq_left hfl]
    omega
  have hpad : Rfc8439.pad16 (d.take fullLen) = [] := by
    simp [Rfc8439.pad16, htakeLen]
  have hfullAcc : fullAcc = Rfc8439.macBlocks r (d.length / 16) (d.take fullLen) 0 := by
    simp [fullAcc, hpad]
  rw [hfullAcc]
  split
  · next hrem0 =>
    have hd_eq : d.take fullLen = d := List.take_of_length_le (by omega)
    rw [hd_eq, show (d.length + 15) / 16 = d.length / 16 by omega]
  · next hremPos =>
    have hremLt : rem < 16 := by omega
    have hdropLen : (d.drop fullLen).length = rem := by
      rw [List.length_drop]
    have hsplit : d = d.take fullLen ++ d.drop fullLen := (List.take_append_drop fullLen d).symm
    have hcnt : (d.length + 15) / 16 = d.length / 16 + 1 := by omega
    have hmain := Rfc8439.macBlocks_append r (d.length / 16) 1 (d.take fullLen) (d.drop fullLen)
      htakeLen 0
    rw [← hsplit, ← hcnt] at hmain
    rw [hmain]
    simp only [Rfc8439.macBlocks, List.take_of_length_le (show (d.drop fullLen).length ≤ 16 by omega),
      hdropLen]

/-- Step helper for populating the partial Poly1305 tail buffer when `p < rem`. -/
private theorem lastStep_set {data : Slice UInt8} {fullLen rem p j : Nat}
    (last : Vector UInt8 16)
    (hb : p < 16 ∧ j < 16 ∧ p < rem ∧ fullLen + p < data.toList.length)
    (hinv : ∀ i (hi : i < 16), last[i].toNat =
      if i < p ∧ i < rem ∧ fullLen + i < data.toList.length then
        (data.toList.map UInt8.toNat).getD (fullLen + i) 0 else 0) :
    ((last.set p (data.toVector[fullLen + p]'hb.2.2.2) hb.1)[j]'hb.2.1).toNat =
      if j < p + 1 ∧ j < rem ∧ fullLen + j < data.toList.length then
        (data.toList.map UInt8.toNat).getD (fullLen + j) 0 else 0 := by
  have hp := hb.1
  have hj := hb.2.1
  have hpre := hb.2.2.1
  have hbound := hb.2.2.2
  rw [Vector.getElem_set]
  split
  · next heq =>
    subst heq
    simp only [Slice.toVector, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hbound]
    simp [show p < p + 1 by omega, hpre, hbound]
  · next hne =>
    rw [hinv j hj]
    by_cases hlt : j < p
    · simp [hlt, show j < p + 1 by omega]
    · simp [hlt, show ¬(j < p + 1) by omega]

/-- Step helper for the partial Poly1305 tail buffer when `p ≥ rem`. -/
private theorem lastStep_keep {data : Slice UInt8} {fullLen rem p j : Nat}
    (last : Vector UInt8 16) (hj : j < 16)
    (hnot : ¬(p < rem ∧ fullLen + p < data.toList.length))
    (hinv : ∀ i (hi : i < 16), last[i].toNat =
      if i < p ∧ i < rem ∧ fullLen + i < data.toList.length then
        (data.toList.map UInt8.toNat).getD (fullLen + i) 0 else 0) :
    last[j].toNat =
      if j < p + 1 ∧ j < rem ∧ fullLen + j < data.toList.length then
        (data.toList.map UInt8.toNat).getD (fullLen + j) 0 else 0 := by
  rw [hinv j hj]
  by_cases hlt : j < p
  · simp [hlt, show j < p + 1 by omega]
  · by_cases heq : j = p
    · rw [heq]
      simp only [Nat.lt_irrefl, false_and, ↓reduceIte]
      have hfalse : ¬(p < p + 1 ∧ p < rem ∧ fullLen + p < data.toList.length) := by omega
      rw [ite_eq_right hfalse]
    · simp [hlt, show ¬(j < p + 1) by omega]

/-- Bundled state and hypotheses for unpacking one 32-bit Poly1305 tag word into four bytes. -/
private structure TagUnpackStep where
  /-- Word index `0..3`. -/
  w : Nat
  /-- Target byte index `0..15`. -/
  j : Nat
  /-- Four 32-bit Poly1305 tag words. -/
  tagWords : Vector UInt64 4
  /-- Tag output buffer before unpacking word `w`. -/
  tagOut : Vector UInt8 16
  /-- Low byte of word `w`. -/
  b0 : UInt8
  /-- Byte 1 of word `w`. -/
  b1 : UInt8
  /-- Byte 2 of word `w`. -/
  b2 : UInt8
  /-- High byte of word `w`. -/
  b3 : UInt8
  /-- Word index bound. -/
  hw : w < 4
  /-- Target byte index bound. -/
  hj : j < 16
  /-- Target index lies within the unpacked prefix. -/
  hlt : j < 4 * (w + 1)
  /-- Byte 0 matches bits 0..7 of word `w`. -/
  hb0 : b0.toNat = tagWords[w].toNat % 256
  /-- Byte 1 matches bits 8..15 of word `w`. -/
  hb1 : b1.toNat = (tagWords[w] >>> 8).toNat % 256
  /-- Byte 2 matches bits 16..23 of word `w`. -/
  hb2 : b2.toNat = (tagWords[w] >>> 16).toNat % 256
  /-- Byte 3 matches bits 24..31 of word `w`. -/
  hb3 : b3.toNat = (tagWords[w] >>> 24).toNat % 256
  /-- Loop invariant for bytes unpacked in prior iterations. -/
  hinv : ∀ i (hi : i < 16), i < 4 * w →
    (declassify tagOut[i]).toNat = (Rfc8439.serialize (Ct.nats tagWords)).getD i 0

/-- Step helper for unpacking one 32-bit Poly1305 tag word into four consecutive bytes. -/
private theorem tagUnpack_step (s : TagUnpackStep) :
    let w := s.w
    let j := s.j
    have hw := s.hw
    have hj := s.hj
    (declassify
      ((((s.tagOut.set (4 * w) s.b0 (by omega)).set (4 * w + 1) s.b1 (by omega)).set
        (4 * w + 2) s.b2 (by omega)).set (4 * w + 3) s.b3 (by omega))[j]).toNat =
      (Rfc8439.serialize (Ct.nats s.tagWords)).getD j 0 := by
  intro w j hw hj
  have hlt := s.hlt
  rw [Rfc8439.getD_serialize]
  simp only [declassify]
  by_cases h0 : j = 4 * w
  · simp only [h0, Vector.getElem_set, show ¬(4 * w + 3 = 4 * w) by omega,
      show ¬(4 * w + 2 = 4 * w) by omega, show ¬(4 * w + 1 = 4 * w) by omega, ↓reduceIte,
      show 4 * w / 4 = w by omega, show 4 * w % 4 = 0 by omega, Nat.pow_zero, Nat.div_one]
    rw [s.hb0]
    simp [w, Ct.nats, List.getD_eq_getElem?_getD, s.hw]
  · by_cases h1 : j = 4 * w + 1
    · simp only [h1, Vector.getElem_set, show ¬(4 * w + 3 = 4 * w + 1) by omega,
        show ¬(4 * w + 2 = 4 * w + 1) by omega, ↓reduceIte,
        show (4 * w + 1) / 4 = w by omega, show (4 * w + 1) % 4 = 1 by omega, Nat.pow_one]
      rw [s.hb1]
      simp [w, Ct.nats, List.getD_eq_getElem?_getD, s.hw, UInt64.toNat_shiftRight,
        Nat.shiftRight_eq_div_pow]
    · by_cases h2 : j = 4 * w + 2
      · simp only [h2, Vector.getElem_set, show ¬(4 * w + 3 = 4 * w + 2) by omega, ↓reduceIte,
          show (4 * w + 2) / 4 = w by omega, show (4 * w + 2) % 4 = 2 by omega]
        rw [s.hb2]
        simp [w, Ct.nats, List.getD_eq_getElem?_getD, s.hw, UInt64.toNat_shiftRight,
          Nat.shiftRight_eq_div_pow]
      · by_cases h3 : j = 4 * w + 3
        · simp only [h3, Vector.getElem_set, ↓reduceIte,
            show (4 * w + 3) / 4 = w by omega, show (4 * w + 3) % 4 = 3 by omega]
          rw [s.hb3]
          simp [w, Ct.nats, List.getD_eq_getElem?_getD, s.hw, UInt64.toNat_shiftRight,
            Nat.shiftRight_eq_div_pow]
        · simp only [Vector.getElem_set, show ¬(4 * w + 3 = j) by omega,
            show ¬(4 * w + 2 = j) by omega, show ¬(4 * w + 1 = j) by omega,
            show ¬(4 * w = j) by omega, ↓reduceIte]
          have hprev := s.hinv j hj (by omega)
          rwa [Rfc8439.getD_serialize] at hprev

/-- Specialize `Rfc8439.span_read` to slices starting at offset `0` after `simp` reduces `0 = 0`. -/
private theorem span_read_zero {α : Type} {l x : List α} {len : Nat}
    (h : if True ∧ len = l.length then x = l else x = (l.drop 0).take len) :
    x = (l.drop 0).take len :=
  Rfc8439.span_read ⟨fun hc => ⟨rfl, by
    have := hc.2
    omega⟩, h⟩

/-- Specialize `Rfc8439.span_read` to slices starting at offset `0` on a `Vector UInt8 4160`. -/
private theorem span_read_zero_4160 {l : Vector UInt8 4160} {x : List UInt8} {len : Nat}
    (h : if True ∧ len = 4160 then x = l.toList else x = (l.toList.drop 0).take len) :
    x = (l.toList.drop 0).take len :=
  Rfc8439.span_read ⟨fun hc => ⟨rfl, by
    have := hc.2
    simp only [Vector.length_toList]
    omega⟩, h⟩

/-- Specialize `Rfc8439.span_read` to slices starting at offset `4` on a `Vector UInt8 4160`. -/
private theorem span_read_off4_4160 {l : Vector UInt8 4160} {x : List UInt8} {len : Nat}
    (h : if 4 = 0 ∧ len = 4160 then x = l.toList else x = (l.toList.drop 4).take len) :
    x = (l.toList.drop 4).take len :=
  Rfc8439.span_read ⟨fun hc => by
    have := hc.1
    omega, h⟩

/-- Specialize `Rfc8439.span_write` to slices starting at offset `4` on a `Vector UInt8 4160`. -/
private theorem span_write_off4_4160 {l : Vector UInt8 4160} {a v : List UInt8} {len hi : Nat}
    (h : if 4 = 0 ∧ len = 4160 then a = v else a = l.toList.take 4 ++ v ++ l.toList.drop hi) :
    a = l.toList.take 4 ++ v ++ l.toList.drop hi :=
  Rfc8439.span_write (fun hc => by
    have := hc.1
    omega) h

/-- Accumulator invariant carried across full and partial blocks in `sshPolyMac`. -/
private def PolyAccInv (pst0 pst : Poly) (blocks : Nat) (bytes : List Nat) : Prop :=
  AccBound pst.acc ∧ pst.r = pst0.r ∧ pst.pad = pst0.pad ∧
    limbs pst.acc % Rfc8439.prime = Rfc8439.macBlocks (limbs pst0.r) blocks bytes 0

/-- Bundled ChaCha20 block-0 one-time key derivation and `polyInit` state for `sshPolyMac`. -/
private structure PolyMacInit where
  /-- Key words for ChaCha20 block 0. -/
  kw : Vector UInt64 8
  /-- Nonce words for ChaCha20 block 0. -/
  nw : Vector UInt64 3
  /-- Initial scratch state for `chachaState`. -/
  st0_in : Vector UInt64 16
  /-- Output ChaCha20 state at counter 0. -/
  st0 : Vector UInt64 16
  /-- Initial scratch buffer for `chachaBlock`. -/
  otk_in : Vector UInt64 16
  /-- Output ChaCha20 block-0 keystream words. -/
  otk : Vector UInt64 16
  /-- Initial Poly1305 state before `polyInit`. -/
  pst_in : Poly
  /-- Initialized Poly1305 state after `polyInit`. -/
  pst0 : Poly
  /-- Key words are 32-bit values. -/
  hkw : Ct.Words (Ct.nats kw)
  /-- Nonce words are 32-bit values. -/
  hnw : Ct.Words (Ct.nats nw)
  /-- Postcondition of `chachaState` at counter 0. -/
  hst : chachaState.Post kw 0 nw st0_in () st0
  /-- Postcondition of `chachaBlock` on `st0`. -/
  hblk : chachaBlock.Post st0 otk_in () otk
  /-- Postcondition of `polyInit` on `otk`. -/
  hinit : polyInit.Post otk pst_in () pst0

/-- One-time key block equals `Rfc8439.blockOf` at counter 0. -/
private theorem PolyMacInit.otkEq (c : PolyMacInit) :
    Ct.nats c.otk = Rfc8439.blockOf (Rfc8439.stateOf (Ct.nats c.kw) 0 (Ct.nats c.nw)) := by
  have hws : Ct.Words (Ct.nats c.st0) := by
    rw [c.hst]
    exact Rfc8439.words_stateOf c.hkw c.hnw 0
  rw [c.hblk hws, c.hst]
  rfl

/-- One-time key words from ChaCha20 block 0 satisfy `Ct.Words`. -/
private theorem PolyMacInit.otkWords (c : PolyMacInit) : Ct.Words (Ct.nats c.otk) := by
  rw [c.otkEq]
  exact Rfc8439.words_blockOf _

/-- Bundled finalization state and hypotheses for `sshPolyMac_finish`. -/
private structure PolyMacTag (c : PolyMacInit) where
  /-- Input message slice authenticated by `sshPolyMac`. -/
  data : Slice UInt8
  /-- Final Poly1305 state after all blocks. -/
  pstFin : Poly
  /-- Scratch buffer passed to `polyFinish`. -/
  tw_in : Vector UInt64 4
  /-- Four output tag words from `polyFinish`. -/
  tagWords : Vector UInt64 4
  /-- 16-byte serialized tag buffer. -/
  tagOut : Vector UInt8 16
  /-- Accumulator matches `Rfc8439.macBlocks` over `data`. -/
  hacc : PolyAccInv c.pst0 pstFin ((data.toList.length + 15) / 16) (data.toList.map UInt8.toNat)
  /-- Postcondition of `polyFinish`. -/
  hfin : polyFinish.Post pstFin tw_in () tagWords
  /-- Unpacking loop invariant after all 4 words. -/
  htag : ∀ j (hj : j < 16), j < 4 * 4 →
    (declassify tagOut[j]).toNat = (Rfc8439.serialize (Ct.nats tagWords)).getD j 0

/-- Pure helper assembling the final Poly1305 tag equality from the accumulator invariant. -/
private theorem sshPolyMac_finish (c : PolyMacInit) (t : PolyMacTag c) :
    t.tagOut.toList.map (fun b => (declassify b).toNat) =
      Rfc8439.mac
        ((Rfc8439.serialize
          (Rfc8439.blockOf (Rfc8439.stateOf (Ct.nats c.kw) 0 (Ct.nats c.nw)))).take 32)
        (t.data.toList.map UInt8.toNat) := by
  have hotk := c.otkEq
  have hotk_w := c.otkWords
  have hinit_post := c.hinit hotk_w
  have hr0 := hinit_post.2.2.2.1
  have hpad0 := hinit_post.2.2.2.2
  have hpad_w : Ct.Words (Ct.nats c.pst0.pad) := by
    rw [hpad0]
    intro x hx
    exact hotk_w x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  have hA_fin := t.hacc.1
  have hP_fin := t.hacc.2.2.1
  have hM_fin := t.hacc.2.2.2
  have hpad_fin : Ct.Words (Ct.nats t.pstFin.pad) := by
    rw [hP_fin]
    exact hpad_w
  obtain ⟨htw_w, htw_num⟩ := t.hfin hA_fin hpad_fin
  rw [hP_fin, hpad0, hM_fin, hr0] at htw_num
  have hser_eq : Rfc8439.serialize (Ct.nats t.tagWords) =
      Rfc8439.mac
        ((Rfc8439.serialize
          (Rfc8439.blockOf (Rfc8439.stateOf (Ct.nats c.kw) 0 (Ct.nats c.nw)))).take 32)
        (t.data.toList.map UInt8.toNat) := by
    rw [Rfc8439.serialize_eq_leBytes _ htw_w,
      show 4 * (Ct.nats t.tagWords).length = 16 by simp [Ct.nats],
      htw_num, show (2 : Nat) ^ 128 = 256 ^ 16 from rfl, Rfc8439.leBytes_mod, ← hotk,
      Rfc8439.mac_words _ hotk_w]
    simp only [List.length_map]
  rw [← hser_eq]
  apply List.ext_getElem (by simp [Ct.nats])
  intro j hj1 hj2
  have h16 : j < 16 := by simpa using hj1
  have hj_inv := t.htag j h16 (by omega)
  simp only [List.getElem_map, Vector.getElem_toList, declassify] at hj_inv ⊢
  rw [hj_inv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some]

/-- Pure helper feeding the full 16-byte blocks via `polyPadded`. -/
private theorem sshPolyMac_full_some (c : PolyMacInit) {data sub : Slice UInt8} {pst1 : Poly}
    (hsub : sub.toList = (data.toList.drop 0).take (data.toList.length / 16 * 16))
    (hpp : polyPadded.Post c.pst0 sub () pst1) :
    PolyAccInv c.pst0 pst1 (data.toList.length / 16)
      ((data.toList.map UInt8.toNat).take (data.toList.length / 16 * 16) ++
        Rfc8439.pad16 ((data.toList.map UInt8.toNat).take (data.toList.length / 16 * 16))) := by
  have hinit_post := c.hinit c.otkWords
  have hR0 := hinit_post.1
  have hA0 := hinit_post.2.1
  have hacc0 := hinit_post.2.2.1
  have hres := hpp hA0 hR0
  simp only [List.drop_zero] at hsub
  simp only [Slice.len] at hres
  rw [hsub] at hres
  have hlen_t : (List.take (data.toList.length / 16 * 16) data.toList).length =
      data.toList.length / 16 * 16 := by
    rw [List.length_take]
    omega
  rw [show ((List.take (data.toList.length / 16 * 16) data.toList).length + 15) / 16 =
      data.toList.length / 16 by omega, List.map_take, hacc0, Nat.zero_mod] at hres
  exact hres

/-- Bundled partial 16-byte tail block and `wordAt` readings for `sshPolyMac`. -/
private structure PolyTailBlock (data : Slice UInt8) where
  /-- Slice view of `last` used for word 0. -/
  sub0 : Slice UInt8
  /-- Slice view of `last` used for word 1. -/
  sub1 : Slice UInt8
  /-- Slice view of `last` used for word 2. -/
  sub2 : Slice UInt8
  /-- Slice view of `last` used for word 3. -/
  sub3 : Slice UInt8
  /-- 16-byte partial block before writing the `0x01` terminator. -/
  last : Vector UInt8 16
  /-- Word 0 read from `last`. -/
  t0 : UInt64
  /-- Word 1 read from `last`. -/
  t1 : UInt64
  /-- Word 2 read from `last`. -/
  t2 : UInt64
  /-- Word 3 read from `last`. -/
  t3 : UInt64
  /-- Partial remainder is non-empty. -/
  hrem_pos : 0 < data.toList.length - data.toList.length / 16 * 16
  /-- Partial remainder is strictly less than 16 bytes. -/
  hrem_lt : data.toList.length - data.toList.length / 16 * 16 < 16
  /-- Loop invariant establishing the copied tail bytes in `last`. -/
  hlast : ∀ j (hj : j < 16), last[j].toNat =
    if j < 16 ∧ j < data.toList.length - data.toList.length / 16 * 16 ∧
        data.toList.length / 16 * 16 + j < data.toList.length then
      (data.toList.map UInt8.toNat).getD (data.toList.length / 16 * 16 + j) 0 else 0
  /-- Postcondition of `wordAt` at offset 0. -/
  ht0 : wordAt.Post sub0 0 t0
  /-- Postcondition of `wordAt` at offset 4. -/
  ht1 : wordAt.Post sub1 4 t1
  /-- Postcondition of `wordAt` at offset 8. -/
  ht2 : wordAt.Post sub2 8 t2
  /-- Postcondition of `wordAt` at offset 12. -/
  ht3 : wordAt.Post sub3 12 t3
  /-- Slice 0 matches `last` with the `0x01` terminator written. -/
  hsub0 : sub0.toList = (last.set (data.toList.length - data.toList.length / 16 * 16) 1 hrem_lt).toList
  /-- Slice 1 matches `last` with the `0x01` terminator written. -/
  hsub1 : sub1.toList = (last.set (data.toList.length - data.toList.length / 16 * 16) 1 hrem_lt).toList
  /-- Slice 2 matches `last` with the `0x01` terminator written. -/
  hsub2 : sub2.toList = (last.set (data.toList.length - data.toList.length / 16 * 16) 1 hrem_lt).toList
  /-- Slice 3 matches `last` with the `0x01` terminator written. -/
  hsub3 : sub3.toList = (last.set (data.toList.length - data.toList.length / 16 * 16) 1 hrem_lt).toList

/-- The four words of a `PolyTailBlock` sum to `leNum (tail) + 2 ^ (8 * rem)`. -/
private theorem PolyTailBlock.lastSum {data : Slice UInt8} (tb : PolyTailBlock data) :
    let rem := data.toList.length - data.toList.length / 16 * 16
    let lastBytes := (tb.last.set rem 1 tb.hrem_lt).toList.map UInt8.toNat
    Rfc8439.padWord lastBytes 0 +
      2 ^ 32 * Rfc8439.padWord lastBytes 4 +
      2 ^ 64 * Rfc8439.padWord lastBytes 8 +
      2 ^ 96 * Rfc8439.padWord lastBytes 12 =
    Rfc8439.leNum ((data.toList.map UInt8.toNat).drop (data.toList.length / 16 * 16)) +
      2 ^ (8 * rem) := by
  intro rem lastBytes
  apply leNum_last_block lastBytes
    ((data.toList.map UInt8.toNat).drop (data.toList.length / 16 * 16)) rem
  refine {
    hlast := by simp [lastBytes]
    hrem1 := tb.hrem_pos
    hrem2 := tb.hrem_lt
    htail := by simp [rem]
    hcopy := by
      intro k hk
      simp only [lastBytes]
      rw [Rfc8439.getD_map_set, ite_eq_right (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_getElem (by
          simp only [Vector.length_toList]
          omega)]
      simp only [Vector.getElem_toList, Option.map_some, Option.getD_some]
      rw [tb.hlast k (by omega)]
      simp [show k < 16 by omega, hk,
        show data.toList.length / 16 * 16 + k < data.toList.length by omega,
        List.getD_eq_getElem?_getD, rem]
    hone := by
      simp only [lastBytes]
      rw [Rfc8439.getD_map_set, ite_eq_left rfl]
      rfl
    hzero := by
      intro k hk1 hk2
      simp only [lastBytes]
      rw [Rfc8439.getD_map_set, ite_eq_right (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_getElem (by
          simp only [Vector.length_toList]
          omega)]
      simp only [Vector.getElem_toList, Option.map_some, Option.getD_some]
      rw [tb.hlast k hk2]
      simp [show ¬(k < rem) by omega, rem]
  }

/-- Pure helper feeding the optional non-empty partial tail block via `polyBlockNoPad`. -/
private theorem sshPolyMac_rem_some (c : PolyMacInit) {data : Slice UInt8}
    (tb : PolyTailBlock data) {pst1 pst2 : Poly}
    (hfull : PolyAccInv c.pst0 pst1 (data.toList.length / 16)
      ((data.toList.map UInt8.toNat).take (data.toList.length / 16 * 16) ++
        Rfc8439.pad16 ((data.toList.map UInt8.toNat).take (data.toList.length / 16 * 16))))
    (hpb : polyBlockNoPad.Post pst1 tb.t0 tb.t1 tb.t2 tb.t3 () pst2) :
    PolyAccInv c.pst0 pst2 ((data.toList.length + 15) / 16) (data.toList.map UInt8.toNat) := by
  have hR0 := (c.hinit c.otkWords).1
  have hAf := hfull.1
  have hRf := hfull.2.1
  have hPf := hfull.2.2.1
  have hMf := hfull.2.2.2
  have hrem_pos := tb.hrem_pos
  let lastBytes := (tb.last.set (data.toList.length - data.toList.length / 16 * 16) 1 tb.hrem_lt).toList.map UInt8.toNat
  have hlt_u8 : ∀ v ∈ lastBytes, v < 256 := by
    intro v hv
    simp only [lastBytes, List.mem_map] at hv
    rcases hv with ⟨b, _, rfl⟩
    exact b.toNat_lt
  have ht0' : tb.t0.toNat = Rfc8439.padWord lastBytes 0 := by rw [tb.ht0, tb.hsub0]
  have ht1' : tb.t1.toNat = Rfc8439.padWord lastBytes 4 := by rw [tb.ht1, tb.hsub1]
  have ht2' : tb.t2.toNat = Rfc8439.padWord lastBytes 8 := by rw [tb.ht2, tb.hsub2]
  have ht3' : tb.t3.toNat = Rfc8439.padWord lastBytes 12 := by rw [tb.ht3, tb.hsub3]
  have hRfR0 : RBound pst1.r := by
    rw [hRf]
    exact hR0
  have hpb_res := hpb hAf hRfR0
    (by
      rw [ht0']
      exact Rfc8439.padWord_lt _ hlt_u8 0)
    (by
      rw [ht1']
      exact Rfc8439.padWord_lt _ hlt_u8 4)
    (by
      rw [ht2']
      exact Rfc8439.padWord_lt _ hlt_u8 8)
    (by
      rw [ht3']
      exact Rfc8439.padWord_lt _ hlt_u8 12)
  refine ⟨hpb_res.1, hpb_res.2.1.trans hRf, hpb_res.2.2.1.trans hPf, ?_⟩
  have hsplit := macBlocks_full_split (limbs c.pst0.r) (data.toList.map UInt8.toNat)
  simp only [List.length_map, show ¬(data.toList.length - data.toList.length / 16 * 16 = 0) by omega,
    ↓reduceIte] at hsplit
  rw [hsplit, ← hMf, hpb_res.2.2.2, hRf, ht0', ht1', ht2', ht3']
  have hadd : ∀ a b c d e : Nat, a + b + c + d + e = a + (b + c + d + e) := by omega
  rw [hadd, tb.lastSum, Nat.add_assoc (limbs pst1.acc % Rfc8439.prime)]
  exact Rfc8439.mod_add_mul _ _ _

/-- Pure helper for the branch with `fullLen > 0` and `rem = 0`. -/
private theorem sshPolyMac_full_only (c : PolyMacInit) {data sub : Slice UInt8} {pst1 : Poly}
    (h : data.toList.length - data.toList.length / 16 * 16 = 0 ∧
      sub.toList = (data.toList.drop 0).take (data.toList.length / 16 * 16) ∧
      polyPadded.Post c.pst0 sub () pst1) :
    PolyAccInv c.pst0 pst1 ((data.toList.length + 15) / 16) (data.toList.map UInt8.toNat) := by
  have hfull := sshPolyMac_full_some c h.2.1 h.2.2
  have hsplit := macBlocks_full_split (limbs c.pst0.r) (data.toList.map UInt8.toNat)
  simp only [List.length_map, h.1, ↓reduceIte] at hsplit
  exact ⟨hfull.1, hfull.2.1, hfull.2.2.1, hfull.2.2.2.trans hsplit.symm⟩

/-- Pure helper for the branch with `fullLen = 0` and `0 < rem < 16`. -/
private theorem sshPolyMac_rem_only (c : PolyMacInit) {data : Slice UInt8}
    (tb : PolyTailBlock data) {pst2 : Poly}
    (hdiv0 : data.toList.length / 16 = 0)
    (hpb : polyBlockNoPad.Post c.pst0 tb.t0 tb.t1 tb.t2 tb.t3 () pst2) :
    PolyAccInv c.pst0 pst2 ((data.toList.length + 15) / 16) (data.toList.map UInt8.toNat) := by
  have hinit_post := c.hinit c.otkWords
  have hfull : PolyAccInv c.pst0 c.pst0 (data.toList.length / 16)
      ((data.toList.map UInt8.toNat).take (data.toList.length / 16 * 16) ++
        Rfc8439.pad16 ((data.toList.map UInt8.toNat).take (data.toList.length / 16 * 16))) := by
    refine ⟨hinit_post.2.1, rfl, rfl, ?_⟩
    simp [hinit_post.2.2.1, hdiv0, Rfc8439.macBlocks]
  exact sshPolyMac_rem_some c tb hfull hpb

/-- Pure helper for the branch with `data.len = 0`. -/
private theorem sshPolyMac_empty (c : PolyMacInit) {data : Slice UInt8}
    (hlen0 : data.toList.length = 0) :
    PolyAccInv c.pst0 c.pst0 ((data.toList.length + 15) / 16) (data.toList.map UInt8.toNat) := by
  have hinit_post := c.hinit c.otkWords
  refine ⟨hinit_post.2.1, rfl, rfl, ?_⟩
  simp [hinit_post.2.2.1, hlen0, Rfc8439.macBlocks]

/- Compute the OpenSSH `chacha20-poly1305@openssh.com` Poly1305 tag over raw `enc_length || ct`
(without RFC 8439 zero-padding or length trailer) using the ChaCha20 block-0 one-time key. -/
set_option mp.autoProve false in
private mp def sshPolyMac (kw : &Arr (Secret UInt64) 8) (nw : &Arr UInt64 3)
    (data : &[UInt8]) (tagOut : &mut Arr (Secret UInt8) 16)
    requires data.len ≤ 4160
    ensures Ct.Words (Ct.nats kw) → Ct.Words (Ct.nats nw) →
      tagOut'.toList.map (fun b => (declassify b).toNat) =
        Rfc8439.mac
          ((Rfc8439.serialize
            (Rfc8439.blockOf (Rfc8439.stateOf (Ct.nats kw) 0 (Ct.nats nw)))).take 32)
          (data.toList.map UInt8.toNat) : Unit := do
  let mut st0 : Arr (Secret UInt64) 16 := .replicate _ 0
  chachaState (&kw) 0 (&nw) (&mut st0)
  let mut otk : Arr (Secret UInt64) 16 := .replicate _ 0
  chachaBlock (&st0) (&mut otk)
  let mut pst : Poly := ⟨.replicate _ 0, .replicate _ 0, .replicate _ 0⟩
  polyInit (&otk) (&mut pst)
  let fullLen := (data.len / 16) * 16
  if fullLen > 0 then
    polyPadded (&mut pst) (&data[0...<fullLen])
  let rem := data.len - fullLen
  if rem > 0 && rem < 16 then
    let mut last : Arr UInt8 16 := .replicate _ 0
    for k in 0...<16 invariant pref _ =>
        ∀ j (hj : j < 16),
          last'[j].toNat =
            if j < pref.length ∧ j < rem ∧ fullLen + j < data.len then
              (data.toList.map UInt8.toNat).getD (fullLen + j) 0
            else 0 do
      if k < rem && fullLen + k < data.len then
        last[k] := data[fullLen + k]
    last[rem] := 1
    let t0 := wordAt (&last[0...<16]) 0
    let t1 := wordAt (&last[0...<16]) 4
    let t2 := wordAt (&last[0...<16]) 8
    let t3 := wordAt (&last[0...<16]) 12
    polyBlockNoPad (&mut pst) t0 t1 t2 t3
  let mut tagWords : Arr (Secret UInt64) 4 := .replicate _ 0
  polyFinish (&pst) (&mut tagWords)
  for w in 0...<4 invariant pref _ =>
      ∀ j (hj : j < 16), j < 4 * pref.length →
        (declassify tagOut'[j]).toNat = (Rfc8439.serialize (Ct.nats tagWords)).getD j 0 do
    let tw := tagWords[w]
    tagOut[4 * w] := lowByte tw
    tagOut[4 * w + 1] := lowByte (tw >>> 8)
    tagOut[4 * w + 2] := lowByte (tw >>> 16)
    tagOut[4 * w + 3] := lowByte (tw >>> 24)

mp prove sshPolyMac by
  mp_vcgen
  all_goals try have := data.bounded
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    simp only [sshPolyMac.Pre, sshPolyMac.Post, chachaState.Pre, chachaBlock.Pre,
      polyInit.Pre, polyPadded.Pre, wordAt.Pre, polyBlockNoPad.Pre, polyFinish.Pre, lowByte.Pre,
      Slice.len, Scalar.toNat_usize, Scalar.bound_usize, Scalar.toNat_u64, Scalar.bound_u64,
      UInt64.reduceToNat, sizeMax, length_range_usize, decide_eq_true_eq, Bool.false_eq_true,
      Nat.sub_zero, Nat.zero_add, and_self, ↓reduceIte] at *
  -- Inner loop `k in 0...<16` building `last`
  mp_case loop_entry.k =>
    try intro j hj
    simp only [List.length_nil, Nat.not_lt_zero, false_and, ↓reduceIte]
    have hz : ∀ (idx : Nat) (hidx : idx < 16),
        (Vector.mk (Array.mk [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
          (by decide) : Vector UInt8 16)[idx].toNat = 0 := by
      intro idx hidx
      match idx with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
      | _ + 16 => omega
    exact hz _ _
  -- Discharge all bounds/overflow obligations before handling loop steps
  mp_case obligation =>
    first
    | trivial
    | omega
    | (exfalso
       omega)
    | (rename_i hx
       (try split at hx) <;> {
         have hxl := congrArg List.length hx
         simp only [Vector.length_toList, List.length_take, List.length_drop, Nat.sub_zero] at hxl
         omega })
  mp_case loop_step.k =>
    obtain ⟨rfl, hplt⟩ := Range.split_usize hsplit
    try intro j hj
    simp only [List.length_append, List.length_singleton]
    first
    | exact lastStep_set _ ⟨by omega, hj, by omega, by omega⟩ hinv
    | exact lastStep_keep _ _ (by omega) hinv
  -- Tag-byte unpacking loop `w in 0...<4`
  mp_case loop_entry.w =>
    try intro j hj hlt
    simp only [List.length_nil, Nat.mul_zero] at *
    omega
  mp_case loop_step.w =>
    obtain ⟨rfl, hplt⟩ := Range.split_usize hsplit
    try intro j hj hlt
    simp only [lowByte.Post, List.length_append, List.length_singleton] at *
    exact tagUnpack_step {
      w := pref.length
      j := j
      tagWords := _
      tagOut := _
      b0 := _
      b1 := _
      b2 := _
      b3 := _
      hw := by omega
      hj := hj
      hlt := ‹_ < 4 * _›
      hb0 := h_lowByte
      hb1 := h_lowByte_2
      hb2 := h_lowByte_3
      hb3 := h_lowByte_4
      hinv := ‹∀ j (hj : j < 16), j < 4 * pref.length → _›
    }
  -- Main postcondition branches (4 combinations of `fullLen > 0` and `rem > 0`)
  mp_case loop_exit.w =>
    intro hkw_w hnw_w
    let ci : PolyMacInit := {
      kw := kw
      nw := nw
      st0_in := _
      st0 := _
      otk_in := _
      otk := _
      pst_in := _
      pst0 := _
      hkw := hkw_w
      hnw := hnw_w
      hst := h_chachaState
      hblk := h_chachaBlock
      hinit := h_polyInit
    }
    by_cases hfull_pos : 0 < data.toList.length / 16 * 16
    · by_cases hrem_pos : 0 < data.toList.length - data.toList.length / 16 * 16
      · first
        | contradiction
        | (exfalso
           omega)
        | (have hsub_full := span_read_zero
             ‹if True ∧ _ then _ = Vector.toList data.toVector else _›
           simp only [Slice.toList_toVector] at hsub_full
           have hfull := sshPolyMac_full_some ci hsub_full ‹polyPadded.Post _ _ () _›
           let tb : PolyTailBlock data := {
             sub0 := _
             sub1 := _
             sub2 := _
             sub3 := _
             last := _
             t0 := _
             t1 := _
             t2 := _
             t3 := _
             hrem_pos := hrem_pos
             hrem_lt := by omega
             hlast := ‹∀ j (hj : j < 16), last'[j].toNat = _›
             ht0 := ‹wordAt.Post _ 0 _›
             ht1 := ‹wordAt.Post _ 4 _›
             ht2 := ‹wordAt.Post _ 8 _›
             ht3 := ‹wordAt.Post _ 12 _›
             hsub0 := by assumption
             hsub1 := by assumption
             hsub2 := by assumption
             hsub3 := by assumption
           }
           have hrem := sshPolyMac_rem_some ci tb hfull ‹polyBlockNoPad.Post _ _ _ _ _ () _›
           exact sshPolyMac_finish ci {
             data := data
             pstFin := _
             tw_in := _
             tagWords := _
             tagOut := _
             hacc := hrem
             hfin := h_polyFinish
             htag := ‹∀ j (hj : j < 16), j < 4 * 4 → _›
           })
      · first
        | contradiction
        | (exfalso
           omega)
        | (have hsub_full := span_read_zero
             ‹if True ∧ _ then _ = Vector.toList data.toVector else _›
           simp only [Slice.toList_toVector] at hsub_full
           have hrem := sshPolyMac_full_only ci ⟨by omega, hsub_full, ‹polyPadded.Post _ _ () _›⟩
           exact sshPolyMac_finish ci {
             data := data
             pstFin := _
             tw_in := _
             tagWords := _
             tagOut := _
             hacc := hrem
             hfin := h_polyFinish
             htag := ‹∀ j (hj : j < 16), j < 4 * 4 → _›
           })
    · by_cases hrem_pos : 0 < data.toList.length - data.toList.length / 16 * 16
      · first
        | contradiction
        | (exfalso
           omega)
        | (let tb : PolyTailBlock data := {
             sub0 := _
             sub1 := _
             sub2 := _
             sub3 := _
             last := _
             t0 := _
             t1 := _
             t2 := _
             t3 := _
             hrem_pos := hrem_pos
             hrem_lt := by omega
             hlast := ‹∀ j (hj : j < 16), last'[j].toNat = _›
             ht0 := ‹wordAt.Post _ 0 _›
             ht1 := ‹wordAt.Post _ 4 _›
             ht2 := ‹wordAt.Post _ 8 _›
             ht3 := ‹wordAt.Post _ 12 _›
             hsub0 := by assumption
             hsub1 := by assumption
             hsub2 := by assumption
             hsub3 := by assumption
           }
           have hrem := sshPolyMac_rem_only ci tb (by omega) ‹polyBlockNoPad.Post _ _ _ _ _ () _›
           exact sshPolyMac_finish ci {
             data := data
             pstFin := _
             tw_in := _
             tagWords := _
             tagOut := _
             hacc := hrem
             hfin := h_polyFinish
             htag := ‹∀ j (hj : j < 16), j < 4 * 4 → _›
           })
      · first
        | contradiction
        | (exfalso
           omega)
        | (have hrem := sshPolyMac_empty ci (data := data) (by omega)
           exact sshPolyMac_finish ci {
             data := data
             pstFin := _
             tw_in := _
             tagWords := _
             tagOut := _
             hacc := hrem
             hfin := h_polyFinish
             htag := ‹∀ j (hj : j < 16), j < 4 * 4 → _›
           })
  all_goals
    first
    | trivial
    | omega
    | (rename_i hx
       (try split at hx) <;> {
         have hxl := congrArg List.length hx
         simp only [Vector.length_toList, List.length_take, List.length_drop, Nat.sub_zero] at hxl
         omega })
    | (exfalso
       simp_all [Scalar.toNat_u64, Scalar.toNat_usize, Scalar.bound_usize, sizeMax]
       omega)

/-- The byte at `64 * blk + r` (`r < 64`) of a ChaCha20 keystream is the `r`-th serialized byte
of block `counter + blk`. -/
private theorem getD_keyStream (kw nw : List Nat) (counter blocks blk r : Nat)
    (h : kw.length = 8 ∧ nw.length = 3 ∧ blk < blocks ∧ r < 64) :
    (Rfc8439.keyStream kw counter nw blocks).getD (64 * blk + r) 0 =
      (Rfc8439.serialize (Rfc8439.blockOf (Rfc8439.stateOf kw (counter + blk) nw))).getD r 0 := by
  have hkw := h.1
  have hnw := h.2.1
  have hblk := h.2.2.1
  have hr := h.2.2.2
  clear h
  induction blocks generalizing counter blk with
  | zero => omega
  | succ blocks ih =>
    simp only [Rfc8439.keyStream]
    have hlen : (Rfc8439.serialize (Rfc8439.blockOf (Rfc8439.stateOf kw counter nw))).length = 64 := by
      simp [hkw, hnw]
    cases blk with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      exact Rfc8439.getD_append_left (by omega)
    | succ blk =>
      rw [Rfc8439.getD_append_right (by omega), hlen,
        show 64 * (blk + 1) + r - 64 = 64 * blk + r by omega,
        ih (counter + 1) blk (by omega), show counter + 1 + blk = counter + (blk + 1) by omega]

/-- Bundled state and hypotheses for XORing one 32-bit ChaCha20 keystream word into `buf`. -/
private structure XorWordCtx where
  /-- Key words for ChaCha20. -/
  kw : Vector UInt64 8
  /-- Nonce words for ChaCha20. -/
  nw : Vector UInt64 3
  /-- Scratch state for `chachaState`. -/
  st_in : Vector UInt64 16
  /-- Output ChaCha20 state at counter `1 + blk`. -/
  st : Vector UInt64 16
  /-- Scratch output for `chachaBlock`. -/
  ks_in : Vector UInt64 16
  /-- Output ChaCha20 keystream block. -/
  ks : Vector UInt64 16
  /-- Buffer snapshot at inner-loop entry. -/
  bufEntry : Vector UInt8 4160
  /-- Buffer snapshot before XORing word `j`. -/
  bufCur : Vector UInt8 4160
  /-- Low byte of `ks[j]`. -/
  b0 : UInt8
  /-- Byte 1 of `ks[j]`. -/
  b1 : UInt8
  /-- Byte 2 of `ks[j]`. -/
  b2 : UInt8
  /-- High byte of `ks[j]`. -/
  b3 : UInt8
  /-- Total message length in bytes. -/
  n : Nat
  /-- Outer 64-byte block index. -/
  blk : Nat
  /-- Inner word index `0..15`. -/
  j : Nat
  /-- Target byte index being checked. -/
  m : Nat
  /-- Message length bound. -/
  hn : n ≤ 4160
  /-- Block index bound. -/
  hblk : blk < 65
  /-- Block starts before `n`. -/
  hbase : blk * 64 < n
  /-- Word index bound. -/
  hj : j < 16
  /-- Target byte index within the buffer. -/
  hm : m < 4160
  /-- Target byte index within the message. -/
  hmn : m < n
  /-- Key words are 32-bit values. -/
  hkw : Ct.Words (Ct.nats kw)
  /-- Nonce words are 32-bit values. -/
  hnw : Ct.Words (Ct.nats nw)
  /-- Postcondition of `chachaState` at counter `1 + blk`. -/
  hst : chachaState.Post kw (1 + UInt64.ofNat blk) nw st_in () st
  /-- Postcondition of `chachaBlock` on `st`. -/
  hblk_post : chachaBlock.Post st ks_in () ks
  /-- Byte 0 of `ks[j]`. -/
  hb0 : b0.toNat = ks[j].toNat % 256
  /-- Byte 1 of `ks[j]`. -/
  hb1 : b1.toNat = (ks[j] >>> 8).toNat % 256
  /-- Byte 2 of `ks[j]`. -/
  hb2 : b2.toNat = (ks[j] >>> 16).toNat % 256
  /-- Byte 3 of `ks[j]`. -/
  hb3 : b3.toNat = (ks[j] >>> 24).toNat % 256
  /-- Inner loop invariant prior to word `j`. -/
  hinv : ∀ x (hx : x < 4160), x < n →
    (declassify bufCur[x]).toNat =
      if blk * 64 ≤ x ∧ x < blk * 64 + 4 * j then
        (declassify bufEntry[x]).toNat ^^^
          (Rfc8439.keyStream (Ct.nats kw) 1 (Ct.nats nw) ((n + 63) / 64)).getD x 0
      else (declassify bufEntry[x]).toNat

/-- Step helper for XORing four consecutive bytes of `buf` with one ChaCha20 keystream word. -/
private theorem xorWord_step (c : XorWordCtx) :
    let off := c.blk * 64 + 4 * c.j
    have hblk := c.hblk
    have hj := c.hj
    have hm := c.hm
    let buf1 := c.bufCur.set off (c.bufCur[off] ^^^ c.b0) (by omega)
    let buf2 := buf1.set (off + 1) (buf1[off + 1] ^^^ c.b1) (by omega)
    let buf3 := buf2.set (off + 2) (buf2[off + 2] ^^^ c.b2) (by omega)
    let buf4 := buf3.set (off + 3) (buf3[off + 3] ^^^ c.b3) (by omega)
    (declassify buf4[c.m]).toNat =
      if c.blk * 64 ≤ c.m ∧ c.m < c.blk * 64 + 4 * (c.j + 1) then
        (declassify c.bufEntry[c.m]).toNat ^^^
          (Rfc8439.keyStream (Ct.nats c.kw) 1 (Ct.nats c.nw) ((c.n + 63) / 64)).getD c.m 0
      else (declassify c.bufEntry[c.m]).toNat := by
  intro off hblk hj hm buf1 buf2 buf3 buf4
  have hbase := c.hbase
  have hmn := c.hmn
  have hws_st : Ct.Words (Ct.nats c.st) := by
    rw [c.hst]
    exact Rfc8439.words_stateOf c.hkw c.hnw _
  have hcnt : (1 + UInt64.ofNat c.blk).toNat = 1 + c.blk := by
    simp [UInt64.toNat_add]
    omega
  have hks : Ct.nats c.ks =
      Rfc8439.blockOf (Rfc8439.stateOf (Ct.nats c.kw) (1 + c.blk) (Ct.nats c.nw)) := by
    rw [c.hblk_post hws_st, c.hst, hcnt]
  have hks_byte : ∀ r, r < 4 →
      (Rfc8439.keyStream (Ct.nats c.kw) 1 (Ct.nats c.nw) ((c.n + 63) / 64)).getD (off + r) 0 =
      c.ks[c.j].toNat / 256 ^ r % 256 := by
    intro r hr
    rw [show off + r = 64 * c.blk + (4 * c.j + r) by omega,
      getD_keyStream (Ct.nats c.kw) (Ct.nats c.nw) 1 ((c.n + 63) / 64) c.blk (4 * c.j + r)
        ⟨by simp [Ct.nats], by simp [Ct.nats], by omega, by omega⟩,
      ← hks, Rfc8439.getD_serialize,
      show (4 * c.j + r) / 4 = c.j by omega, show (4 * c.j + r) % 4 = r by omega]
    simp [Ct.nats, List.getD_eq_getElem?_getD, hj]
  have hinv := c.hinv
  simp only [declassify] at hinv ⊢
  by_cases hm0 : c.m = off
  · have hb := hks_byte 0 (by decide)
    simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one] at hb
    have hi := hinv off (by omega) (by omega)
    rw [ite_eq_right (by omega)] at hi
    simp only [hm0, buf4, buf3, buf2, buf1, Vector.getElem_set, show ¬(off + 3 = off) by omega,
      show ¬(off + 2 = off) by omega, show ¬(off + 1 = off) by omega, ↓reduceIte,
      UInt8.toNat_xor, c.hb0, hi, hb, show c.blk * 64 ≤ off by omega,
      show off < c.blk * 64 + 4 * (c.j + 1) by omega, and_self]
  · by_cases hm1 : c.m = off + 1
    · have hb := hks_byte 1 (by decide)
      simp only [Nat.pow_one] at hb
      have hi := hinv (off + 1) (by omega) (by omega)
      rw [ite_eq_right (by omega)] at hi
      simp only [hm1, buf4, buf3, buf2, buf1, Vector.getElem_set, show ¬(off + 3 = off + 1) by omega,
        show ¬(off + 2 = off + 1) by omega, show ¬(off = off + 1) by omega, ↓reduceIte,
        UInt8.toNat_xor, c.hb1, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
        hi, hb, show c.blk * 64 ≤ off + 1 by omega,
        show off + 1 < c.blk * 64 + 4 * (c.j + 1) by omega, and_self]
      rfl
    · by_cases hm2 : c.m = off + 2
      · have hb := hks_byte 2 (by decide)
        have hi := hinv (off + 2) (by omega) (by omega)
        rw [ite_eq_right (by omega)] at hi
        simp only [hm2, buf4, buf3, buf2, buf1, Vector.getElem_set,
          show ¬(off + 3 = off + 2) by omega, show ¬(off + 1 = off + 2) by omega,
          show ¬(off = off + 2) by omega, ↓reduceIte, UInt8.toNat_xor, c.hb2,
          UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, hi, hb,
          show c.blk * 64 ≤ off + 2 by omega, show off + 2 < c.blk * 64 + 4 * (c.j + 1) by omega,
          and_self]
        rfl
      · by_cases hm3 : c.m = off + 3
        · have hb := hks_byte 3 (by decide)
          have hi := hinv (off + 3) (by omega) (by omega)
          rw [ite_eq_right (by omega)] at hi
          simp only [hm3, buf4, buf3, buf2, buf1, Vector.getElem_set,
            show ¬(off + 2 = off + 3) by omega, show ¬(off + 1 = off + 3) by omega,
            show ¬(off = off + 3) by omega, ↓reduceIte, UInt8.toNat_xor, c.hb3,
            UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, hi, hb,
            show c.blk * 64 ≤ off + 3 by omega,
            show off + 3 < c.blk * 64 + 4 * (c.j + 1) by omega, and_self]
          rfl
        · simp only [buf4, buf3, buf2, buf1, Vector.getElem_set,
            show ¬(off + 3 = c.m) by omega, show ¬(off + 2 = c.m) by omega,
            show ¬(off + 1 = c.m) by omega, show ¬(off = c.m) by omega, ↓reduceIte]
          rw [hinv c.m hm hmn]
          by_cases hlt : c.blk * 64 ≤ c.m ∧ c.m < off
          · simp [show c.blk * 64 ≤ c.m ∧ c.m < c.blk * 64 + 4 * c.j by omega,
              show c.blk * 64 ≤ c.m ∧ c.m < c.blk * 64 + 4 * (c.j + 1) by omega]
          · simp [show ¬(c.blk * 64 ≤ c.m ∧ c.m < c.blk * 64 + 4 * c.j) by omega,
              show ¬(c.blk * 64 ≤ c.m ∧ c.m < c.blk * 64 + 4 * (c.j + 1)) by omega]

/-- Bundled outer and inner loop invariants for joining one completed 64-byte ChaCha20 block. -/
private structure XorBlkCtx where
  /-- Key words for ChaCha20. -/
  kw : Vector UInt64 8
  /-- Nonce words for ChaCha20. -/
  nw : Vector UInt64 3
  /-- Original buffer before the outer loop. -/
  buf : Vector UInt8 4160
  /-- Buffer before block `blk`. -/
  bufMid : Vector UInt8 4160
  /-- Buffer after block `blk`. -/
  bufEnd : Vector UInt8 4160
  /-- Message length in bytes. -/
  n : Nat
  /-- Block index completed by the inner loop. -/
  blk : Nat
  /-- Target byte index being checked. -/
  m : Nat
  /-- Target index within buffer bounds. -/
  hm : m < 4160
  /-- Target index within message length. -/
  hmn : m < n
  /-- Outer loop invariant prior to block `blk`. -/
  houter : ∀ x (hx : x < 4160), x < n →
    (declassify bufMid[x]).toNat =
      if x < 64 * blk then
        (declassify buf[x]).toNat ^^^
          (Rfc8439.keyStream (Ct.nats kw) 1 (Ct.nats nw) ((n + 63) / 64)).getD x 0
      else (declassify buf[x]).toNat
  /-- Inner loop invariant after all 16 words of block `blk`. -/
  hinner : ∀ x (hx : x < 4160), x < n →
    (declassify bufEnd[x]).toNat =
      if blk * 64 ≤ x ∧ x < blk * 64 + 4 * 16 then
        (declassify bufMid[x]).toNat ^^^
          (Rfc8439.keyStream (Ct.nats kw) 1 (Ct.nats nw) ((n + 63) / 64)).getD x 0
      else (declassify bufMid[x]).toNat

/-- Combine the outer block invariant and inner 16-word loop invariant after finishing one block. -/
private theorem xorBlk_combine (c : XorBlkCtx) :
    (declassify (c.bufEnd[c.m]'c.hm)).toNat =
      if c.m < 64 * (c.blk + 1) then
        (declassify (c.buf[c.m]'c.hm)).toNat ^^^
          (Rfc8439.keyStream (Ct.nats c.kw) 1 (Ct.nats c.nw) ((c.n + 63) / 64)).getD c.m 0
      else (declassify (c.buf[c.m]'c.hm)).toNat := by
  rw [c.hinner c.m c.hm c.hmn]
  by_cases hlt : c.m < 64 * c.blk
  · rw [ite_eq_right (by omega), c.houter c.m c.hm c.hmn, ite_eq_left hlt, ite_eq_left (by omega)]
  · by_cases hcur : c.m < 64 * (c.blk + 1)
    · rw [ite_eq_left (by omega), c.houter c.m c.hm c.hmn, ite_eq_right hlt, ite_eq_left hcur]
    · rw [ite_eq_right (by omega), c.houter c.m c.hm c.hmn, ite_eq_right hlt, ite_eq_right hcur]

/- XOR `buf[0...<n]` in place with the ChaCha20 keystream starting at block counter `1`,
refining `Rfc8439.encryptWords` over the first `n` bytes of `buf`. -/
set_option mp.autoProve false in
private mp def sshChaChaXorInPlace (kw : &Arr (Secret UInt64) 8) (nw : &Arr UInt64 3)
    (buf : &mut Arr (Secret UInt8) 4160) (n : usize)
    requires n ≤ 4160
    ensures Ct.Words (Ct.nats kw) → Ct.Words (Ct.nats nw) →
      (buf'.toList.map (fun b => (declassify b).toNat)).take n =
        Rfc8439.encryptWords (Ct.nats kw) 1 (Ct.nats nw)
          ((buf.toList.map (fun b => (declassify b).toNat)).take n) : Unit := do
  for blk in 0...<65 invariant pref _ =>
      Ct.Words (Ct.nats kw) → Ct.Words (Ct.nats nw) →
        ∀ m (hm : m < 4160), m < n →
          (declassify buf'[m]).toNat =
            if m < 64 * pref.length then
              (declassify buf[m]).toNat ^^^
                (Rfc8439.keyStream (Ct.nats kw) 1 (Ct.nats nw) ((n + 63) / 64)).getD m 0
            else (declassify buf[m]).toNat do
    let base := blk * 64
    if base < n then
      let mut st : Arr (Secret UInt64) 16 := .replicate _ 0
      chachaState (&kw) (1 + blk.toUInt64) (&nw) (&mut st)
      let mut ks : Arr (Secret UInt64) 16 := .replicate _ 0
      chachaBlock (&st) (&mut ks)
      for j in 0...<16 invariant pref_j _ =>
          Ct.Words (Ct.nats kw) → Ct.Words (Ct.nats nw) →
            ∀ m (hm : m < 4160), m < n →
              (declassify buf'[m]).toNat =
                if base ≤ m ∧ m < base + 4 * pref_j.length then
                  (declassify buf[m]).toNat ^^^
                    (Rfc8439.keyStream (Ct.nats kw) 1 (Ct.nats nw) ((n + 63) / 64)).getD m 0
                else (declassify buf[m]).toNat do
        let w := ks[j]
        let off := base + 4 * j
        buf[off] := buf[off] ^^^ lowByte w
        buf[off + 1] := buf[off + 1] ^^^ lowByte (w >>> 8)
        buf[off + 2] := buf[off + 2] ^^^ lowByte (w >>> 16)
        buf[off + 3] := buf[off + 3] ^^^ lowByte (w >>> 24)

/-- Close `sshChaChaXorInPlace`'s outer loop exit goal from the finished loop invariant. -/
private theorem sshChaChaXorInPlace_exit {kw : Vector (Secret UInt64) 8}
    {nw : Vector (Secret UInt64) 3} {buf bufOut : Vector UInt8 4160} {n : Nat}
    (hn : n ≤ 4160)
    (hinv : ∀ m (hm : m < 4160), m < n →
      (declassify bufOut[m]).toNat =
        if m < 64 * 65 then
          (declassify buf[m]).toNat ^^^
            (Rfc8439.keyStream (Ct.nats kw) 1 (Ct.nats nw) ((n + 63) / 64)).getD m 0
        else (declassify buf[m]).toNat) :
    (bufOut.toList.map UInt8.toNat).take n =
      Rfc8439.encryptWords (Ct.nats kw) 1 (Ct.nats nw) ((buf.toList.map UInt8.toNat).take n) := by
  have hks_len :
      (Rfc8439.keyStream (Ct.nats kw) 1 (Ct.nats nw) ((n + 63) / 64)).length =
        64 * ((n + 63) / 64) :=
    Rfc8439.length_keyStream 1 _ (by simp [Ct.nats]) (by simp [Ct.nats])
  apply List.ext_getElem
  · rw [Rfc8439.length_encryptWords 1 _ (by simp [Ct.nats]) (by simp [Ct.nats])]
    simp
  · intro m hm1 hm2
    have hmn : m < n := by
      simp only [List.length_take, List.length_map, Vector.length_toList] at hm1
      omega
    have hi := hinv m (by omega) hmn
    rw [ite_eq_left (by omega)] at hi
    dsimp only [declassify] at hi
    simp only [List.getElem_take, List.getElem_map, Vector.getElem_toList, Rfc8439.encryptWords,
      List.getElem_zipWith, List.length_take, List.length_map, Vector.length_toList,
      Nat.min_eq_left hn] at *
    rw [hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

mp prove sshChaChaXorInPlace by
  mp_vcgen
  all_goals
    simp only [sshChaChaXorInPlace.Pre, sshChaChaXorInPlace.Post, chachaState.Pre,
      chachaBlock.Pre, lowByte.Pre, Scalar.toNat_usize, Scalar.bound_usize, Scalar.toNat_u64,
      Scalar.bound_u64, sizeMax, length_range_usize, decide_eq_true_eq] at *
  case loop_entry.blk => simp
  case loop_entry.j =>
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]
    rw [ite_eq_right (by omega)]
  case loop_step.j =>
    obtain ⟨rfl, -⟩ := Range.split_usize ‹({ lo := 0, hi := 65 } : Range usize).toList = _›
    obtain ⟨rfl, -⟩ := Range.split_usize ‹({ lo := 0, hi := 16 } : Range usize).toList = _›
    intro hkw hnw m hm hmn
    simp only [lowByte.Post, List.length_append, List.length_singleton] at *
    exact xorWord_step
      { kw, nw, st_in := _, st := _, ks_in := _, ks := _, bufEntry := _, bufCur := _,
        b0 := _, b1 := _, b2 := _, b3 := _, n, blk := pref.length, j := pref_j.length, m,
        hn := h_pre.1, hblk := by omega, hbase := by omega, hj := by omega, hm, hmn, hkw, hnw,
        hst := h_chachaState, hblk_post := h_chachaBlock,
        hb0 := h_lowByte, hb1 := h_lowByte_2, hb2 := h_lowByte_3, hb3 := h_lowByte_4,
        hinv := hinv hkw hnw }
  case loop_exit.j =>
    obtain ⟨rfl, -⟩ := Range.split_usize ‹({ lo := 0, hi := 65 } : Range usize).toList = _›
    intro hkw hnw m hm hmn
    simp only [List.length_append, List.length_singleton]
    have houter := ‹Ct.Words (Ct.nats kw) → Ct.Words (Ct.nats nw) → ∀ x (hx : x < 4160), x < n →
      (declassify (_ : Vector UInt8 4160)[x]).toNat =
        if x < 64 * pref.length then
          (declassify buf[x]).toNat ^^^
            (Rfc8439.keyStream (Ct.nats kw) 1 (Ct.nats nw) ((n + 63) / 64)).getD x 0
        else (declassify buf[x]).toNat› hkw hnw
    exact xorBlk_combine
      { kw, nw, buf, bufMid := _, bufEnd := _, n, blk := pref.length, m, hm, hmn, houter,
        hinner := hinv hkw hnw }
  mp_case loop_step.blk =>
    obtain ⟨rfl, hplt⟩ := Range.split_usize ‹({ lo := 0, hi := 65 } : Range usize).toList = _›
    first
    | (exfalso
       omega)
    | (intro hkw hnw m hm hmn
       have hi := hinv hkw hnw m hm hmn
       simp only [List.length_append, List.length_singleton]
       rw [hi, ite_eq_left (by omega), ite_eq_left (by omega)])
  case loop_exit.blk =>
    intro hkw hnw
    exact sshChaChaXorInPlace_exit h_pre.1 (hinv hkw hnw)
  all_goals
    try have := Range.split_usize ‹({ lo := 0, hi := 65 } : Range usize).toList = _›
    try have := Range.split_usize ‹({ lo := 0, hi := 16 } : Range usize).toList = _›
    first
    | trivial
    | omega
    | (exfalso
       simp_all [Scalar.toNat_u64, Scalar.toNat_usize, Scalar.bound_usize, Scalar.bound_u64, sizeMax]
       omega)

/- Copy the 16-byte computed Poly1305 tag into `aeadBuf[off...<off + 16]`, leaving all other
bytes of `aeadBuf` unchanged. -/
set_option mp.autoProve false in
private mp def copyTagOut (tagSec : &Arr (Secret UInt8) 16) (off : usize)
    (aeadBuf : &mut Arr UInt8 4160)
    requires off + 16 ≤ 4160
    ensures ∀ j (hj : j < 4160),
      aeadBuf'[j].toNat =
        if off ≤ j ∧ j < off + 16 then
          (tagSec.toList.map (fun b => (declassify b).toNat)).getD (j - off) 0
        else aeadBuf[j].toNat : Unit := do
  for i in 0...<16 invariant pref _ =>
      ∀ j (hj : j < 4160),
        aeadBuf'[j].toNat =
          if off ≤ j ∧ j < off + pref.length then
            (tagSec.toList.map (fun b => (declassify b).toNat)).getD (j - off) 0
          else aeadBuf[j].toNat do
    aeadBuf[off + i] := declassify tagSec[i]

mp prove copyTagOut by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    simp only [copyTagOut.Pre, copyTagOut.Post, Scalar.toNat_usize, Scalar.bound_usize,
      sizeMax, length_range_usize] at *
  case loop_entry.i =>
    simp
    omega
  case loop_step.i =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    intro j hj
    simp only [List.length_append, List.length_singleton]
    rw [Vector.getElem_set]
    split
    · subst_vars
      simp only [show off ≤ off + pref.length by omega,
        show off + pref.length < off + (pref.length + 1) by omega, and_self, ↓reduceIte,
        Nat.add_sub_cancel_left, declassify, List.getD_eq_getElem?_getD, List.getElem?_map]
      rw [List.getElem?_eq_getElem (by simp; omega)]
      simp
    · rw [hinv j hj]
      by_cases h1 : off ≤ j ∧ j < off + pref.length
      · simp [h1.1, h1.2, show j < off + (pref.length + 1) by omega]
      · simp [h1, show ¬(off ≤ j ∧ j < off + (pref.length + 1)) by omega]
  case loop_exit.i =>
    exact hinv
  all_goals omega

/- Compare 16-byte computed `tagSec` against `aeadBuf[off...<off + 16]` in constant time,
returning `true` iff every byte matches. -/
set_option mp.autoProve false in
private mp def ctTagEq (tagSec : &Arr (Secret UInt8) 16) (aeadBuf : &Arr UInt8 4160) (off : usize)
    requires off + 16 ≤ 4160
    ensures result =
      decide (tagSec.toList.map (fun b => (declassify b).toNat) =
        ((aeadBuf.toList.map UInt8.toNat).drop off).take 16) : Bool := do
  let mut diff : Secret UInt64 := 0
  for i in 0...<16 invariant pref _ =>
      diff' = 0 ↔
        ∀ j (hj : j < 16), j < pref.length →
          (declassify tagSec[j]).toNat = aeadBuf[off + j]!.toNat do
    let got : Secret UInt8 := aeadBuf[off + i]
    diff := diff ||| (tagSec[i] ^^^ got).toUInt64
  return tagHolds diff != 0

mp prove ctTagEq by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    simp only [ctTagEq.Pre, ctTagEq.Post, tagHolds.Pre, Scalar.toNat_usize, Scalar.bound_usize,
      sizeMax, length_range_usize] at *
  case loop_entry.i =>
    simp
  case loop_step.i =>
    obtain ⟨rfl, -⟩ := Range.split_usize hsplit
    simp only [List.length_append, List.length_singleton]
    have hor : (diff' ||| (tagSec[pref.length] ^^^ aeadBuf[off + pref.length]).toUInt64 = 0) ↔
        diff' = 0 ∧ (tagSec[pref.length] ^^^ aeadBuf[off + pref.length]).toUInt64 = 0 := by
      simp only [← UInt64.toNat_inj, UInt64.toNat_or, UInt64.toNat_zero, Nat.or_eq_zero_iff]
    rw [hor, hinv]
    have hxor : ((tagSec[pref.length] ^^^ aeadBuf[off + pref.length]).toUInt64 = 0) ↔
        (declassify tagSec[pref.length]).toNat = aeadBuf[off + pref.length]!.toNat := by
      rw [getElem!_pos _ _ (by omega)]
      simp only [← UInt64.toNat_inj, UInt64.toNat_zero, UInt8.toNat_toUInt64, UInt8.toNat_xor,
        declassify]
      constructor
      · intro h
        have := congrArg (· ^^^ aeadBuf[off + pref.length].toNat) h
        simpa [Nat.xor_assoc] using this
      · intro h
        rw [h, Nat.xor_self]
    rw [hxor]
    constructor
    · rintro ⟨hprev, hcur⟩ j hj hlt
      by_cases heq : j = pref.length
      · subst heq
        exact hcur
      · exact hprev j hj (by omega)
    · intro hall
      exact ⟨fun j hj hlt => hall j hj (by omega), hall pref.length (by omega) (by omega)⟩
  case loop_exit.i =>
    have hth := h_tagHolds
    simp only [tagHolds.Post] at hth
    have hiff : (diff' = 0) ↔
        tagSec.toList.map (fun b => (declassify b).toNat) =
          ((aeadBuf.toList.map UInt8.toNat).drop off).take 16 := by
      rw [hinv]
      constructor
      · intro hall
        apply List.ext_getElem (by simp; omega)
        intro j hj1 _
        have hj16 : j < 16 := by simpa using hj1
        have h := hall j hj16 hj16
        rw [getElem!_pos _ _ (by omega)] at h
        simpa [List.getElem_take, List.getElem_drop, List.getElem_map, Vector.getElem_toList] using h
      · intro heq j hj _
        have h := congrArg (·[j]?) heq
        rw [List.getElem?_eq_getElem (by simp; omega),
          List.getElem?_eq_getElem (by simp; omega)] at h
        simp only [Option.some.injEq, List.getElem_map, List.getElem_take, List.getElem_drop,
          Vector.getElem_toList] at h
        rwa [getElem!_pos _ _ (by omega)]
    by_cases h0 : diff' = 0
    · have h0n : diff'.toNat = 0 := by simp [h0]
      rw [if_pos h0n] at hth
      have hr : (r != 0) = true := by
        simp only [bne_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_zero]
        omega
      simp [hr, hiff.mp h0]
    · have h0n : diff'.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp (by simpa using e))
      rw [if_neg h0n] at hth
      have hr : (r != 0) = false := by
        simp only [bne_eq_false_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_zero]
        exact hth
      have hne : ¬(tagSec.toList.map (fun b => (declassify b).toNat) =
          ((aeadBuf.toList.map UInt8.toNat).drop off).take 16) := fun h => h0 (hiff.mpr h)
      simp [hr, hne]
  all_goals omega

/-- Bundled ChaCha20 key and nonce word derivation shared by `sshOpenSshSeal` and `sshOpenSshOpen`. -/
private structure OpenSshKeySetup where
  /-- 32-byte packet-body encryption key `K_2`. -/
  key : Vector UInt8 32
  /-- Packet sequence number. -/
  seq : UInt64
  /-- Scratch array passed to `sshAeadKey`. -/
  kwSec_in : Vector LE4 8
  /-- Little-endian secret key words produced by `sshAeadKey`. -/
  kwSec : Vector LE4 8
  /-- Scratch array passed to `keyWords`. -/
  kw_in : Vector UInt64 8
  /-- 32-bit key words produced by `keyWords`. -/
  kw : Vector UInt64 8
  /-- Scratch array passed to `sshNonceOfBE`. -/
  nonce_in : Vector LE4 3
  /-- Big-endian sequence nonce words produced by `sshNonceOfBE`. -/
  nonce : Vector LE4 3
  /-- Scratch array passed to `nonceWords`. -/
  nw_in : Vector UInt64 3
  /-- 32-bit nonce words produced by `nonceWords`. -/
  nw : Vector UInt64 3
  /-- Postcondition of `sshAeadKey`. -/
  hkey : sshAeadKey.Post key kwSec_in () kwSec
  /-- Postcondition of `keyWords`. -/
  hkw : keyWords.Post kwSec kw_in () kw
  /-- Postcondition of `sshNonceOfBE`. -/
  hnonce : sshNonceOfBE.Post seq nonce_in () nonce
  /-- Postcondition of `nonceWords`. -/
  hnw : nonceWords.Post nonce nw_in () nw

/-- Key words match `Rfc8439.leWords (sshKeyNats key)`. -/
private theorem OpenSshKeySetup.kwEq (ks : OpenSshKeySetup) :
    Ct.nats ks.kw = Rfc8439.leWords (sshKeyNats ks.key) := by
  have h := (Rfc8439.fields_words _ _ ks.hkw).1
  rwa [ks.hkey] at h

/-- Key words satisfy `Ct.Words`. -/
private theorem OpenSshKeySetup.kwWords (ks : OpenSshKeySetup) : Ct.Words (Ct.nats ks.kw) :=
  (Rfc8439.fields_words _ _ ks.hkw).2

/-- Nonce words match `Rfc8439.leWords (sshNonceNatsBE seq)`. -/
private theorem OpenSshKeySetup.nwEq (ks : OpenSshKeySetup) :
    Ct.nats ks.nw = Rfc8439.leWords (sshNonceNatsBE ks.seq.toNat) := by
  have h := (Rfc8439.fields_words _ _ ks.hnw).1
  rwa [ks.hnonce] at h

/-- Nonce words satisfy `Ct.Words`. -/
private theorem OpenSshKeySetup.nwWords (ks : OpenSshKeySetup) : Ct.Words (Ct.nats ks.nw) :=
  (Rfc8439.fields_words _ _ ks.hnw).2

/-- Bundled postconditions for `sshOpenSshSeal`. -/
private structure OpenSshSealCtx where
  /-- Key and nonce setup for the packet. -/
  ks : OpenSshKeySetup
  /-- Plaintext packet body slice. -/
  pt : Slice UInt8
  /-- Slice view of `pt` passed to `widenSlice4160`. -/
  ptSub : Slice UInt8
  /-- Secret plaintext buffer on entry. -/
  ptSec0 : Vector UInt8 4160
  /-- Secret plaintext buffer after `widenSlice4160`. -/
  ptSec1 : Vector UInt8 4160
  /-- Secret ciphertext buffer after `sshChaChaXorInPlace`. -/
  ptSec2 : Vector UInt8 4160
  /-- Output wire buffer on entry (with `enc_length` at `0..<4`). -/
  aeadBuf : Vector UInt8 4160
  /-- Output wire buffer after writing ciphertext into `4..<4+pt.len`. -/
  aeadMid : Vector UInt8 4160
  /-- Output wire buffer after appending the 16-byte tag. -/
  aeadFin : Vector UInt8 4160
  /-- Mutable ciphertext slice before `declassifySlice4160`. -/
  ctSub_in : Slice UInt8
  /-- Written ciphertext vector from `declassifySlice4160`. -/
  ctSub : Vector UInt8 ctSub_in.len
  /-- Slice view passed to `sshPolyMac`. -/
  macSub : Slice UInt8
  /-- Scratch tag buffer passed to `sshPolyMac`. -/
  tag_in : Vector UInt8 16
  /-- Computed 16-byte Poly1305 tag. -/
  tagSec : Vector UInt8 16
  /-- Plaintext length bound. -/
  hpt : pt.toList.length ≤ 4140
  /-- Slice view equality for `ptSub`. -/
  hpt_eq : ptSub.toList = pt.toVector.toList
  /-- Postcondition of `widenSlice4160`. -/
  hwiden : widenSlice4160.Post ptSub ptSec0 () ptSec1
  /-- Postcondition of `sshChaChaXorInPlace`. -/
  hxor : sshChaChaXorInPlace.Post ks.kw ks.nw ptSec1 pt.toList.length () ptSec2
  /-- Postcondition of `declassifySlice4160`. -/
  hdec : declassifySlice4160.Post ptSec2 pt.toList.length ctSub_in () ctSub
  /-- Write-back equation for `aeadMid`. -/
  hwb : aeadMid.toList =
    aeadBuf.toList.take 4 ++ ctSub.toList ++ aeadBuf.toList.drop (4 + pt.toList.length)
  /-- Read-in equation for `ctSub_in`. -/
  hread_ct : ctSub_in.toList = (aeadBuf.toList.drop 4).take pt.toList.length
  /-- Read-in equation for `macSub`. -/
  hread_mac : macSub.toList = aeadMid.toList.take (4 + pt.toList.length)
  /-- Postcondition of `sshPolyMac`. -/
  hmac : sshPolyMac.Post ks.kw ks.nw macSub tag_in () tagSec
  /-- Postcondition of `copyTagOut`. -/
  hcopy : copyTagOut.Post tagSec (4 + pt.toList.length) aeadMid () aeadFin

/-- Widened secret plaintext prefix matches `c.pt`. -/
private theorem OpenSshSealCtx.ptWiden (c : OpenSshSealCtx) :
    (c.ptSec1.toList.map (fun b => (declassify b).toNat)).take c.pt.toList.length =
      c.pt.toList.map UInt8.toNat := by
  have hpt := c.hpt
  have hpt_sub_len : c.ptSub.toList.length = c.pt.toList.length := by
    rw [c.hpt_eq, Slice.toList_toVector]
  apply List.ext_getElem (by
    simp only [List.length_take, List.length_map, Vector.length_toList]
    omega)
  intro i hi1 _
  have hi_pt : i < c.pt.toList.length := by
    simp only [List.length_take, List.length_map, Vector.length_toList] at hi1
    omega
  have hw := c.hwiden i ⟨by
    rw [Slice.len, hpt_sub_len]
    exact hi_pt, by omega⟩
  have hpt_elem : c.ptSub.toList[i]'(by omega) = c.pt.toList[i]'hi_pt := by
    have hg := congrArg (·[i]?) c.hpt_eq
    rw [Slice.toList_toVector, List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem hi_pt] at hg
    exact Option.some.inj hg
  simp only [List.getElem_take, List.getElem_map, Vector.getElem_toList] at hw ⊢
  rw [hw]
  have hsub_v : c.ptSub[i]'(by
      rw [Slice.len, hpt_sub_len]
      exact hi_pt) = c.ptSub.toList[i]'(by omega) := rfl
  rw [hsub_v, hpt_elem]

/-- Length of the ChaCha20-encrypted packet body equals `c.pt.toList.length`. -/
private theorem OpenSshSealCtx.ctLen (c : OpenSshSealCtx) :
    (Rfc8439.encrypt (sshKeyNats c.ks.key) 1 (sshNonceNatsBE c.ks.seq.toNat)
      (c.pt.toList.map UInt8.toNat)).length = c.pt.toList.length := by
  rw [Rfc8439.encrypt, Rfc8439.length_encryptWords 1 _
    (by
      rw [Rfc8439.length_leWords, sshKeyNats]
      simp)
    (by simp [Rfc8439.length_leWords, sshNonceNatsBE]), List.length_map]

/-- Reading byte `i < 4` after overwriting bytes `4..<4+n` of a 4160-byte vector preserves byte `i`. -/
private theorem vec4160_wb_lo {fin orig : Vector UInt8 4160} {mid : List UInt8} {n i : Nat}
    (hwb : fin.toList = orig.toList.take 4 ++ mid ++ orig.toList.drop (4 + n))
    (hi : i < 4) :
    fin.toList[i]'(by
      simp only [Vector.length_toList]
      omega) = orig.toList[i]'(by
      simp only [Vector.length_toList]
      omega) := by
  have hg := congrArg (·[i]?) hwb
  have hlen4 : (orig.toList.take 4).length = 4 := by
    simp only [List.length_take, Vector.length_toList]
    omega
  rw [List.getElem?_eq_getElem (by
      simp only [Vector.length_toList]
      omega), List.append_assoc,
    List.getElem?_append_left (by omega),
    List.getElem?_eq_getElem (by omega)] at hg
  simp only [Option.some.injEq, List.getElem_take] at hg
  exact hg

/-- Reading byte `4 + j` (`j < mid.length`) after overwriting bytes `4..<4+n` returns `mid[j]`. -/
private theorem vec4160_wb_mid {fin orig : Vector UInt8 4160} {mid : List UInt8} {n j : Nat}
    (hwb : fin.toList = orig.toList.take 4 ++ mid ++ orig.toList.drop (4 + n))
    (hj : j < mid.length) (h4j : 4 + j < 4160) :
    fin.toList[4 + j]'(by
      simp only [Vector.length_toList]
      exact h4j) = mid[j]'hj := by
  have hg := congrArg (·[4 + j]?) hwb
  have hlen4 : (orig.toList.take 4).length = 4 := by
    simp only [List.length_take, Vector.length_toList]
    omega
  rw [List.getElem?_eq_getElem (by
      simp only [Vector.length_toList]
      exact h4j), List.append_assoc,
    List.getElem?_append_right (by omega),
    List.getElem?_append_left (by omega),
    List.getElem?_eq_getElem (by omega)] at hg
  simp only [Option.some.injEq, hlen4, Nat.add_sub_cancel_left] at hg
  exact hg

/-- Prefix `aeadMid[0..<4+pt.len]` holds `enc_length || ct`. -/
private theorem OpenSshSealCtx.midPrefix (c : OpenSshSealCtx) :
    (c.aeadMid.toList.map UInt8.toNat).take (4 + c.pt.toList.length) =
      (c.aeadBuf.toList.map UInt8.toNat).take 4 ++
        Rfc8439.encrypt (sshKeyNats c.ks.key) 1 (sshNonceNatsBE c.ks.seq.toNat)
          (c.pt.toList.map UInt8.toNat) := by
  have hpt := c.hpt
  have hct_len := c.ctLen
  have hctSub_len : c.ctSub_in.len = c.pt.toList.length := by
    rw [Slice.len, c.hread_ct]
    simp only [List.length_take, List.length_drop, Vector.length_toList]
    omega
  have hctSub_list_len : c.ctSub.toList.length = c.pt.toList.length := by
    rw [Vector.length_toList, hctSub_len]
  have hxor' := c.hxor c.ks.kwWords c.ks.nwWords
  rw [c.ptWiden, c.ks.kwEq, c.ks.nwEq] at hxor'
  apply List.ext_getElem (by
    simp only [List.length_take, List.length_map, Vector.length_toList, List.length_append, hct_len]
    omega)
  intro i hi1 _
  have hi_lt : i < 4 + c.pt.toList.length := by
    simp only [List.length_take, List.length_map, Vector.length_toList] at hi1
    omega
  simp only [List.getElem_take, List.getElem_map]
  by_cases h4 : i < 4
  · rw [List.getElem_append_left (by
      simp only [List.length_take, List.length_map, Vector.length_toList]
      omega)]
    simp [vec4160_wb_lo c.hwb h4]
  · rw [List.getElem_append_right (by
      simp only [List.length_take, List.length_map, Vector.length_toList]
      omega)]
    have hj : i - 4 < c.pt.toList.length := by omega
    have hmid := vec4160_wb_mid c.hwb (j := i - 4) (by omega) (by omega)
    have h4i : 4 + (i - 4) = i := by omega
    simp only [h4i] at hmid
    rw [hmid]
    have hd := c.hdec (i - 4) ⟨hj, by omega, by
      rw [hctSub_len]
      exact hj⟩
    have hxe := congrArg (·[i - 4]?) hxor'
    rw [List.getElem?_eq_getElem (by
        simp only [List.length_take, List.length_map, Vector.length_toList]
        omega),
      List.getElem?_eq_getElem (by
        rw [← Rfc8439.encrypt, hct_len]
        exact hj)] at hxe
    simp only [Option.some.injEq, List.getElem_take, List.getElem_map, Vector.getElem_toList] at hxe
    simp only [List.length_take, List.length_map, Vector.length_toList,
      Nat.min_eq_left (show 4 ≤ 4160 by decide), Rfc8439.encrypt]
    simpa [Vector.getElem_toList] using hd.trans hxe

/-- Computed `tagSec` equals `openSshPoly1305Spec` over `enc_length || ct`. -/
private theorem OpenSshSealCtx.tagEq (c : OpenSshSealCtx) :
    c.tagSec.toList.map (fun b => (declassify b).toNat) =
      openSshPoly1305Spec (sshKeyNats c.ks.key) c.ks.seq.toNat
        ((c.aeadBuf.toList.map UInt8.toNat).take 4)
        (Rfc8439.encrypt (sshKeyNats c.ks.key) 1 (sshNonceNatsBE c.ks.seq.toNat)
          (c.pt.toList.map UInt8.toNat)) := by
  rw [c.hmac c.ks.kwWords c.ks.nwWords, c.hread_mac, List.map_take, c.midPrefix,
    c.ks.kwEq, c.ks.nwEq]
  rfl

/-- Pure helper proving `sshOpenSshSeal`'s postcondition from its component postconditions. -/
private theorem sshOpenSshSeal_post (c : OpenSshSealCtx) :
    ((c.aeadFin.toList.map UInt8.toNat).drop 4).take (c.pt.toList.length + 16) =
      openSshSealSpec (sshKeyNats c.ks.key) c.ks.seq.toNat
        ((c.aeadBuf.toList.map UInt8.toNat).take 4) (c.pt.toList.map UInt8.toNat) ∧
    (c.aeadFin.toList.map UInt8.toNat).take 4 = (c.aeadBuf.toList.map UInt8.toNat).take 4 := by
  have hpt := c.hpt
  have hct_len := c.ctLen
  have hmid_prefix := c.midPrefix
  have htag_eq := c.tagEq
  have htag_len : (openSshPoly1305Spec (sshKeyNats c.ks.key) c.ks.seq.toNat
      ((c.aeadBuf.toList.map UInt8.toNat).take 4)
      (Rfc8439.encrypt (sshKeyNats c.ks.key) 1 (sshNonceNatsBE c.ks.seq.toNat)
        (c.pt.toList.map UInt8.toNat))).length = 16 := by
    rw [← htag_eq]
    simp
  have hlen4 : ((c.aeadBuf.toList.map UInt8.toNat).take 4).length = 4 := by
    simp only [List.length_take, List.length_map, Vector.length_toList]
    omega
  refine ⟨?_, ?_⟩
  · apply List.ext_getElem (by
      simp only [List.length_take, List.length_drop, List.length_map, Vector.length_toList,
        openSshSealSpec, List.length_append, hct_len, htag_len]
      omega)
    intro i hi1 _
    have hi_lt : i < c.pt.toList.length + 16 := by
      simp only [List.length_take, List.length_drop, List.length_map, Vector.length_toList] at hi1
      omega
    simp only [List.getElem_take, List.getElem_drop, List.getElem_map, Vector.getElem_toList,
      openSshSealSpec]
    rw [c.hcopy (4 + i) (by omega)]
    by_cases hct_i : i < c.pt.toList.length
    · rw [ite_eq_right (by omega), List.getElem_append_left (by omega)]
      have hm := congrArg (·[4 + i]?) hmid_prefix
      rw [List.getElem?_eq_getElem (by
          simp only [List.length_take, List.length_map, Vector.length_toList]
          omega),
        List.getElem?_append_right (by omega),
        List.getElem?_eq_getElem (by omega)] at hm
      simp only [Option.some.injEq, List.getElem_take, List.getElem_map,
        Vector.getElem_toList, hlen4, Nat.add_sub_cancel_left] at hm
      exact hm
    · rw [ite_eq_left (by omega), List.getElem_append_right (by omega),
        show 4 + i - (4 + c.pt.toList.length) = i - c.pt.toList.length by omega, htag_eq,
        List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
      congr 1
      omega
  · apply List.ext_getElem (by simp)
    intro i hi1 _
    have hi4 : i < 4 := by
      simp only [List.length_take, List.length_map, Vector.length_toList] at hi1
      omega
    simp only [List.getElem_take, List.getElem_map, Vector.getElem_toList]
    rw [c.hcopy i (by omega), ite_eq_right (by omega)]
    have hm := congrArg (·[i]?) hmid_prefix
    rw [List.getElem?_eq_getElem (by
        simp only [List.length_take, List.length_map, Vector.length_toList]
        omega),
      List.getElem?_append_left (by omega),
      List.getElem?_eq_getElem (by omega)] at hm
    simp only [Option.some.injEq, List.getElem_take, List.getElem_map,
      Vector.getElem_toList] at hm
    exact hm

/- Seal an OpenSSH `chacha20-poly1305@openssh.com` packet body `pt` into
`aeadBuf[4...<4 + pt.len + 16]` (assuming `aeadBuf[0...<4]` already holds `enc_length`),
refining `openSshSealSpec` and preserving `aeadBuf[0...<4]`. -/
set_option mp.autoProve false in
public mp def sshOpenSshSeal (key : &Arr (Secret UInt8) 32) (seq : UInt64)
    (pt : &[UInt8]) (ptSec : &mut Arr (Secret UInt8) 4160) (aeadBuf : &mut Arr UInt8 4160)
    requires pt.len ≤ 4140
    ensures
      ((aeadBuf'.toList.map UInt8.toNat).drop 4).take (pt.len + 16) =
        openSshSealSpec (sshKeyNats key) seq
          ((aeadBuf.toList.map UInt8.toNat).take 4) (pt.toList.map UInt8.toNat) ∧
      (aeadBuf'.toList.map UInt8.toNat).take 4 = (aeadBuf.toList.map UInt8.toNat).take 4 : Unit := do
  let mut kwSec : Arr (Secret LE4) 8 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩,
    ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  sshAeadKey (&key) (&mut kwSec)
  let mut kw : Arr (Secret UInt64) 8 := .replicate _ 0
  keyWords (&kwSec) (&mut kw)
  let mut nonce : Arr LE4 3 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  sshNonceOfBE seq (&mut nonce)
  let mut nw : Arr UInt64 3 := .replicate _ 0
  nonceWords (&nonce) (&mut nw)
  widenSlice4160 pt (&mut ptSec)
  sshChaChaXorInPlace (&kw) (&nw) (&mut ptSec) pt.len
  declassifySlice4160 (&ptSec) pt.len (&mut aeadBuf[4...<4 + pt.len])
  let mut tagSec : Arr (Secret UInt8) 16 := .replicate _ 0
  sshPolyMac (&kw) (&nw) (&aeadBuf[0...<4 + pt.len]) (&mut tagSec)
  copyTagOut (&tagSec) (4 + pt.len) (&mut aeadBuf)

mp prove sshOpenSshSeal by
  mp_vcgen
  all_goals try have := pt.bounded
  all_goals
    simp only [sshOpenSshSeal.Pre, sshOpenSshSeal.Post, sshAeadKey.Pre, keyWords.Pre,
      sshNonceOfBE.Pre, nonceWords.Pre, widenSlice4160.Pre, sshChaChaXorInPlace.Pre,
      declassifySlice4160.Pre, sshPolyMac.Pre, copyTagOut.Pre,
      Slice.len, Slice.toList_ofVector, Vector.length_toList, Scalar.toNat_usize,
      Scalar.bound_usize, sizeMax, Nat.sub_zero, Nat.zero_add, Nat.add_sub_cancel_left,
      and_self, ↓reduceIte] at *
  all_goals
    try
      first
      | trivial
      | omega
      | (rename_i hx
         (try split at hx) <;> {
           have hxl := congrArg List.length hx
           simp only [Vector.length_toList, List.length_take, List.length_drop, Nat.sub_zero] at hxl
           omega })
  case post =>
    have hwb := span_write_off4_4160
      ‹if 4 = 0 ∧ _ then _ else _ = aeadBuf.toList.take 4 ++ _ ++ _›
    have hread_ct := span_read_off4_4160
      ‹if 4 = 0 ∧ _ then _ = aeadBuf.toList else _›
    have hread_mac := span_read_zero_4160
      ‹if True ∧ _ = 4160 then _ else _›
    simp only [List.drop_zero] at hread_mac
    exact sshOpenSshSeal_post {
      ks := {
        key := key
        seq := seq
        kwSec_in := _
        kwSec := _
        kw_in := _
        kw := _
        nonce_in := _
        nonce := _
        nw_in := _
        nw := _
        hkey := h_sshAeadKey
        hkw := h_keyWords
        hnonce := h_sshNonceOfBE
        hnw := h_nonceWords
      }
      pt := pt
      ptSub := _
      ptSec0 := _
      ptSec1 := _
      ptSec2 := _
      aeadBuf := aeadBuf
      aeadMid := _
      aeadFin := _
      ctSub_in := _
      ctSub := _
      macSub := _
      tag_in := _
      tagSec := _
      hpt := ‹pt.toList.length ≤ 4140›
      hpt_eq := ‹Slice.toList _ = Vector.toList pt.toVector›
      hwiden := h_widenSlice4160
      hxor := h_sshChaChaXorInPlace
      hdec := h_declassifySlice4160
      hwb := hwb
      hread_ct := hread_ct
      hread_mac := hread_mac
      hmac := h_sshPolyMac
      hcopy := h_copyTagOut
    }

/-- Bundled MAC verification state shared by both branches of `sshOpenSshOpen`. -/
private structure OpenSshMacCtx where
  /-- Key and nonce setup for the packet. -/
  ks : OpenSshKeySetup
  /-- Input AEAD wire buffer holding `enc_length || ct || tag`. -/
  aeadBuf : Vector UInt8 4160
  /-- Ciphertext length in bytes. -/
  pktLen : Nat
  /-- Slice view of `enc_length || ct` passed to `sshPolyMac`. -/
  macSub : Slice UInt8
  /-- Scratch tag buffer passed to `sshPolyMac`. -/
  tag_in : Vector UInt8 16
  /-- Computed 16-byte Poly1305 tag. -/
  tagSec : Vector UInt8 16
  /-- Boolean result of `ctTagEq`. -/
  eqRes : Bool
  /-- Read-in equation for `macSub`. -/
  hread_mac : macSub.toList = aeadBuf.toList.take (4 + pktLen)
  /-- Postcondition of `sshPolyMac`. -/
  hmac : sshPolyMac.Post ks.kw ks.nw macSub tag_in () tagSec
  /-- Postcondition of `ctTagEq`. -/
  hct : ctTagEq.Post tagSec aeadBuf (4 + pktLen) eqRes

/-- Computed `tagSec` equals `openSshPoly1305Spec` over `enc_length || ct`. -/
private theorem OpenSshMacCtx.tagEq (c : OpenSshMacCtx) :
    c.tagSec.toList.map (fun b => (declassify b).toNat) =
      openSshPoly1305Spec (sshKeyNats c.ks.key) c.ks.seq.toNat
        ((c.aeadBuf.toList.map UInt8.toNat).take 4)
        (((c.aeadBuf.toList.map UInt8.toNat).drop 4).take c.pktLen) := by
  have hmac' := c.hmac c.ks.kwWords c.ks.nwWords
  have hcat : (c.aeadBuf.toList.map UInt8.toNat).take (4 + c.pktLen) =
      (c.aeadBuf.toList.map UInt8.toNat).take 4 ++
        ((c.aeadBuf.toList.map UInt8.toNat).drop 4).take c.pktLen := by
    rw [List.take_add]
  rw [hmac', c.hread_mac, List.map_take, hcat, c.ks.kwEq, c.ks.nwEq]
  rfl

/-- Pure helper for the tag-mismatch branch of `sshOpenSshOpen`. -/
private theorem sshOpenSshOpen_err (c : OpenSshMacCtx) (hfalse : c.eqRes = false) :
    openSshOpenSpec (sshKeyNats c.ks.key) c.ks.seq.toNat
      ((c.aeadBuf.toList.map UInt8.toNat).take 4)
      (((c.aeadBuf.toList.map UInt8.toNat).drop 4).take c.pktLen)
      (((c.aeadBuf.toList.map UInt8.toNat).drop (4 + c.pktLen)).take 16) = none := by
  have hct := c.hct
  have hne : openSshPoly1305Spec (sshKeyNats c.ks.key) c.ks.seq.toNat
      ((c.aeadBuf.toList.map UInt8.toNat).take 4)
      (((c.aeadBuf.toList.map UInt8.toNat).drop 4).take c.pktLen) ≠
      ((c.aeadBuf.toList.map UInt8.toNat).drop (4 + c.pktLen)).take 16 := by
    simp only [ctTagEq.Post, hfalse] at hct
    rw [← c.tagEq]
    intro heq
    rw [heq] at hct
    simp at hct
  simp [openSshOpenSpec, hne]

/-- Bundled postconditions for the authenticated-decryption branch of `sshOpenSshOpen`. -/
private structure OpenSshOpenOkCtx where
  /-- MAC verification context showing the tag matches. -/
  mac : OpenSshMacCtx
  /-- Slice view of the ciphertext body. -/
  ctSub : Slice UInt8
  /-- Mutable plaintext output slice before `declassifySlice4160`. -/
  outSub_in : Slice UInt8
  /-- Written plaintext vector from `declassifySlice4160`. -/
  outSub : Vector UInt8 outSub_in.len
  /-- Secret plaintext buffer on entry. -/
  ptSec0 : Vector UInt8 4160
  /-- Secret buffer after `widenSlice4160`. -/
  ptSec1 : Vector UInt8 4160
  /-- Secret buffer after `sshChaChaXorInPlace`. -/
  ptSec2 : Vector UInt8 4160
  /-- Output wire buffer on entry. -/
  wireOut : Vector UInt8 4160
  /-- Output wire buffer after writing plaintext into `4..<4+pktLen`. -/
  wireFin : Vector UInt8 4160
  /-- Packet length bound. -/
  hpkt : mac.pktLen ≤ 4140
  /-- Tag comparison returned `true`. -/
  htrue : mac.eqRes = true
  /-- Read-in equation for `ctSub`. -/
  hread_ct : ctSub.toList = (mac.aeadBuf.toList.drop 4).take mac.pktLen
  /-- Postcondition of `widenSlice4160`. -/
  hwiden : widenSlice4160.Post ctSub ptSec0 () ptSec1
  /-- Postcondition of `sshChaChaXorInPlace`. -/
  hxor : sshChaChaXorInPlace.Post mac.ks.kw mac.ks.nw ptSec1 mac.pktLen () ptSec2
  /-- Postcondition of `declassifySlice4160`. -/
  hdec : declassifySlice4160.Post ptSec2 mac.pktLen outSub_in () outSub
  /-- Read-in equation for `outSub_in`. -/
  hread_out : outSub_in.toList = (wireOut.toList.drop 4).take mac.pktLen
  /-- Write-back equation for `wireFin`. -/
  hwb : wireFin.toList =
    wireOut.toList.take 4 ++ outSub.toList ++ wireOut.toList.drop (4 + mac.pktLen)

/-- Widened secret ciphertext prefix matches `aeadBuf[4..<4+pktLen]`. -/
private theorem OpenSshOpenOkCtx.ctWiden (c : OpenSshOpenOkCtx) :
    (c.ptSec1.toList.map (fun b => (declassify b).toNat)).take c.mac.pktLen =
      ((c.mac.aeadBuf.toList.map UInt8.toNat).drop 4).take c.mac.pktLen := by
  have hpkt := c.hpkt
  have hct_sub_len : c.ctSub.toList.length = c.mac.pktLen := by
    rw [c.hread_ct]
    simp only [List.length_take, List.length_drop, Vector.length_toList]
    omega
  apply List.ext_getElem (by
    simp only [List.length_take, List.length_drop, List.length_map, Vector.length_toList]
    omega)
  intro i hi1 _
  have hi_lt : i < c.mac.pktLen := by
    simp only [List.length_take, List.length_map, Vector.length_toList] at hi1
    omega
  have hw := c.hwiden i ⟨by
    rw [Slice.len, hct_sub_len]
    exact hi_lt, by omega⟩
  have hct_elem : c.ctSub.toList[i]'(by omega) =
      ((c.mac.aeadBuf.toList.drop 4).take c.mac.pktLen)[i]'(by
        simp only [List.length_take, List.length_drop, Vector.length_toList]
        omega) := by
    have hg := congrArg (·[i]?) c.hread_ct
    rw [List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by
        simp only [List.length_take, List.length_drop, Vector.length_toList]
        omega)] at hg
    exact Option.some.inj hg
  simp only [List.getElem_take, List.getElem_drop, List.getElem_map, Vector.getElem_toList] at hw ⊢
  rw [hw]
  have hct_vec : c.ctSub[i]'(by
      rw [Slice.len, hct_sub_len]
      exact hi_lt) = c.ctSub.toList[i]'(by omega) := rfl
  rw [hct_vec, hct_elem]
  simp only [List.getElem_take, List.getElem_drop, Vector.getElem_toList]

/-- Pure helper for the authenticated-decryption branch of `sshOpenSshOpen`. -/
private theorem sshOpenSshOpen_ok (c : OpenSshOpenOkCtx) :
    openSshOpenSpec (sshKeyNats c.mac.ks.key) c.mac.ks.seq.toNat
      ((c.mac.aeadBuf.toList.map UInt8.toNat).take 4)
      (((c.mac.aeadBuf.toList.map UInt8.toNat).drop 4).take c.mac.pktLen)
      (((c.mac.aeadBuf.toList.map UInt8.toNat).drop (4 + c.mac.pktLen)).take 16) =
    some (((c.wireFin.toList.map UInt8.toNat).drop 4).take c.mac.pktLen) := by
  have hpkt := c.hpkt
  have hct := c.mac.hct
  have houtSub_len : c.outSub_in.len = c.mac.pktLen := by
    rw [Slice.len, c.hread_out]
    simp only [List.length_take, List.length_drop, Vector.length_toList]
    omega
  have heq_tag : openSshPoly1305Spec (sshKeyNats c.mac.ks.key) c.mac.ks.seq.toNat
      ((c.mac.aeadBuf.toList.map UInt8.toNat).take 4)
      (((c.mac.aeadBuf.toList.map UInt8.toNat).drop 4).take c.mac.pktLen) =
      ((c.mac.aeadBuf.toList.map UInt8.toNat).drop (4 + c.mac.pktLen)).take 16 := by
    simp only [ctTagEq.Post, c.htrue] at hct
    rw [← c.mac.tagEq]
    exact of_decide_eq_true hct.symm
  simp only [openSshOpenSpec, heq_tag, ↓reduceIte]
  congr 1
  have hxor' := c.hxor c.mac.ks.kwWords c.mac.ks.nwWords
  rw [c.ctWiden, c.mac.ks.kwEq, c.mac.ks.nwEq] at hxor'
  have hpt_len : (Rfc8439.encrypt (sshKeyNats c.mac.ks.key) 1 (sshNonceNatsBE c.mac.ks.seq.toNat)
      (((c.mac.aeadBuf.toList.map UInt8.toNat).drop 4).take c.mac.pktLen)).length = c.mac.pktLen := by
    rw [Rfc8439.encrypt, Rfc8439.length_encryptWords 1 _
      (by
        rw [Rfc8439.length_leWords, sshKeyNats]
        simp)
      (by simp [Rfc8439.length_leWords, sshNonceNatsBE])]
    simp
    omega
  have houtSub_list_len : c.outSub.toList.length = c.mac.pktLen := by
    rw [Vector.length_toList, houtSub_len]
  apply List.ext_getElem (by
    simp only [List.length_take, List.length_drop, List.length_map, Vector.length_toList, hpt_len]
    omega)
  intro i hi1 _
  have hi_lt : i < c.mac.pktLen := by omega
  have hxe := congrArg (·[i]?) hxor'
  rw [List.getElem?_eq_getElem (by
      simp only [List.length_take, List.length_map, Vector.length_toList]
      omega),
    List.getElem?_eq_getElem (by
      rw [← Rfc8439.encrypt, hpt_len]
      exact hi_lt)] at hxe
  simp only [Option.some.injEq, List.getElem_take, List.getElem_map, Vector.getElem_toList] at hxe
  have hd := c.hdec i ⟨hi_lt, by omega, by
    rw [houtSub_len]
    exact hi_lt⟩
  have hmid := vec4160_wb_mid c.hwb (j := i) (by omega) (by omega)
  simp only [List.getElem_take, List.getElem_drop, List.getElem_map, Vector.getElem_toList,
    Rfc8439.encrypt] at hxe ⊢
  simp only [Vector.getElem_toList] at hmid
  rw [← hxe, ← hd, hmid]

/- Verify the Poly1305 tag in constant time and open an OpenSSH `chacha20-poly1305@openssh.com`
packet from `aeadBuf[0...<4 + pktLen + 16]` into `wireOut[4...<4 + pktLen]`, refining
`openSshOpenSpec` and leaving `ptSec` and `wireOut` untouched on authentication failure. -/
set_option mp.autoProve false in
public mp def sshOpenSshOpen (key : &Arr (Secret UInt8) 32) (seq : UInt64)
    (aeadBuf : &Arr UInt8 4160) (pktLen : usize)
    (ptSec : &mut Arr (Secret UInt8) 4160) (wireOut : &mut Arr UInt8 4160)
    requires pktLen ≤ 4140
    ensures
      (result = ok () →
        openSshOpenSpec (sshKeyNats key) seq
          ((aeadBuf.toList.map UInt8.toNat).take 4)
          (((aeadBuf.toList.map UInt8.toNat).drop 4).take pktLen)
          (((aeadBuf.toList.map UInt8.toNat).drop (4 + pktLen)).take 16) =
        some (((wireOut'.toList.map UInt8.toNat).drop 4).take pktLen)) ∧
      (result = err () →
        openSshOpenSpec (sshKeyNats key) seq
          ((aeadBuf.toList.map UInt8.toNat).take 4)
          (((aeadBuf.toList.map UInt8.toNat).drop 4).take pktLen)
          (((aeadBuf.toList.map UInt8.toNat).drop (4 + pktLen)).take 16) = none ∧
        ptSec' = ptSec ∧ wireOut' = wireOut) : Result Unit Unit := do
  let mut kwSec : Arr (Secret LE4) 8 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩,
    ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  sshAeadKey (&key) (&mut kwSec)
  let mut kw : Arr (Secret UInt64) 8 := .replicate _ 0
  keyWords (&kwSec) (&mut kw)
  let mut nonce : Arr LE4 3 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  sshNonceOfBE seq (&mut nonce)
  let mut nw : Arr UInt64 3 := .replicate _ 0
  nonceWords (&nonce) (&mut nw)
  let mut tagSec : Arr (Secret UInt8) 16 := .replicate _ 0
  sshPolyMac (&kw) (&nw) (&aeadBuf[0...<4 + pktLen]) (&mut tagSec)
  if !ctTagEq (&tagSec) (&aeadBuf) (4 + pktLen) then
    return err ()
  widenSlice4160 (&aeadBuf[4...<4 + pktLen]) (&mut ptSec)
  sshChaChaXorInPlace (&kw) (&nw) (&mut ptSec) pktLen
  declassifySlice4160 (&ptSec) pktLen (&mut wireOut[4...<4 + pktLen])
  return ok ()

mp prove sshOpenSshOpen by
  mp_vcgen
  all_goals
    simp only [sshOpenSshOpen.Pre, sshOpenSshOpen.Post, sshAeadKey.Pre, keyWords.Pre,
      sshNonceOfBE.Pre, nonceWords.Pre, sshPolyMac.Pre, ctTagEq.Pre, widenSlice4160.Pre,
      sshChaChaXorInPlace.Pre, declassifySlice4160.Pre,
      Slice.len, Slice.toList_ofVector, Vector.length_toList, Scalar.toNat_usize,
      Scalar.bound_usize, sizeMax, Nat.sub_zero, Nat.zero_add, Nat.add_sub_cancel_left,
      and_self, ↓reduceIte] at *
  all_goals
    try
      first
      | trivial
      | omega
      | (rename_i hx
         (try split at hx) <;> {
           have hxl := congrArg List.length hx
           simp only [Vector.length_toList, List.length_take, List.length_drop, Nat.sub_zero] at hxl
           omega })
  case post.then =>
    have hread_mac := span_read_zero_4160 ‹if True ∧ _ = 4160 then _ else _›
    simp only [List.drop_zero] at hread_mac
    simp only [and_true, true_and, true_implies]
    constructor
    · intro h
      cases h
    · exact sshOpenSshOpen_err {
        ks := {
          key := key
          seq := seq
          kwSec_in := _
          kwSec := _
          kw_in := _
          kw := _
          nonce_in := _
          nonce := _
          nw_in := _
          nw := _
          hkey := h_sshAeadKey
          hkw := h_keyWords
          hnonce := h_sshNonceOfBE
          hnw := h_nonceWords
        }
        aeadBuf := aeadBuf
        pktLen := pktLen
        macSub := _
        tag_in := _
        tagSec := _
        eqRes := _
        hread_mac := hread_mac
        hmac := h_sshPolyMac
        hct := h_ctTagEq
      } (by simpa using ‹(!_) = true›)
  case post.else =>
    have hread_mac := span_read_zero_4160 ‹if True ∧ _ = 4160 then _ else _›
    simp only [List.drop_zero] at hread_mac
    have hread_ct := span_read_off4_4160 ‹if 4 = 0 ∧ _ then _ = aeadBuf.toList else _›
    have hread_out := span_read_off4_4160 ‹if 4 = 0 ∧ _ then _ = wireOut.toList else _›
    have hwb := span_write_off4_4160
      ‹if 4 = 0 ∧ _ then _ else _ = wireOut.toList.take 4 ++ _ ++ _›
    simp only [and_true, true_and, true_implies]
    constructor
    · exact sshOpenSshOpen_ok {
        mac := {
          ks := {
            key := key
            seq := seq
            kwSec_in := _
            kwSec := _
            kw_in := _
            kw := _
            nonce_in := _
            nonce := _
            nw_in := _
            nw := _
            hkey := h_sshAeadKey
            hkw := h_keyWords
            hnonce := h_sshNonceOfBE
            hnw := h_nonceWords
          }
          aeadBuf := aeadBuf
          pktLen := pktLen
          macSub := _
          tag_in := _
          tagSec := _
          eqRes := _
          hread_mac := hread_mac
          hmac := h_sshPolyMac
          hct := h_ctTagEq
        }
        ctSub := _
        outSub_in := _
        outSub := _
        ptSec0 := _
        ptSec1 := _
        ptSec2 := _
        wireOut := wireOut
        wireFin := _
        hpkt := h_pre.1
        htrue := by simpa using ‹¬(!_) = true›
        hread_ct := hread_ct
        hwiden := h_widenSlice4160
        hxor := h_sshChaChaXorInPlace
        hdec := h_declassifySlice4160
        hread_out := hread_out
        hwb := hwb
      }
    · intro h
      cases h


end Millipede.Examples.Ssh.Crypto

mp unit
