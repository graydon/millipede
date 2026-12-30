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

/- Advance `cs.sendSeq` without silent wraparound and return the sequence number to use. -/
public mp def CipherState.nextSendSeq (cs : &mut CipherState) requires cs.active = true ensures
    cs'.active = cs.active ∧ cs'.epoch = cs.epoch ∧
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
    cs'.active = cs.active ∧ cs'.epoch = cs.epoch ∧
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

/- Seal `pt` with `aad` under `key` and big-endian `seq` into `out` (`pt.len + 16` bytes),
using `ptSec` as the secret plaintext staging buffer. Exposes `Rfc8439.aeadSeal` from
`Aead.aeadSeal.Post`. -/
set_option mp.autoProve false in
public mp def sshAeadSeal (key : &Arr (Secret UInt8) 32) (seq : UInt64) (aad : &[UInt8])
    (pt : &[UInt8]) (ptSec : &mut Arr (Secret UInt8) 4160) (out : &mut [UInt8]) ensures
    (∀ n, result = ok n → n = pt.len + 16 ∧
      (out'.toList.map UInt8.toNat).take n =
        Rfc8439.aeadSeal (sshKeyNats key) (sshNonceNatsBE seq)
          (aad.toList.map UInt8.toNat) (pt.toList.map UInt8.toNat)) :
    Result Unit usize := do
  if pt.len > 4160 then
    return err ()
  if aad.len > 256 then
    return err ()
  if out.len < pt.len + aeadTagLen then
    return err ()
  let mut kw : Arr (Secret LE4) 8 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩,
    ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  sshAeadKey (&key) (&mut kw)
  let mut nonce : Arr LE4 3 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  sshNonceOfBE seq (&mut nonce)
  widenSlice4160 pt (&mut ptSec)
  match aeadSeal (&kw) (&nonce) aad (&ptSec[0...<pt.len]) out with
  | err _ => return err ()
  | ok n => return ok n

mp prove sshAeadSeal by
  mp_vcgen
  all_goals try have := out.bounded
  all_goals try have := pt.bounded
  all_goals try have := aad.bounded
  all_goals
    simp only [sshAeadSeal.Pre, sshAeadSeal.Post, sshAeadKey.Pre, sshNonceOfBE.Pre,
      widenSlice4160.Pre, aeadSeal.Pre, Slice.len, Slice.toList_ofVector,
      Vector.length_toList, Scalar.toNat_usize, Scalar.bound_usize, sizeMax, decide_eq_true_eq,
      true_and, and_self, ↓reduceIte, Nat.sub_zero] at *
  mp_case obligation =>
    exfalso
    omega
  all_goals
    try
      intro _ hn
      cases hn
  all_goals
    try
      first
      | trivial
      | omega
      | (rename_i hx
         first
         | (have hxl := congrArg List.length hx
            simp only [Vector.length_toList] at hxl
            omega)
         | (split at hx <;> {
             have hxl := congrArg List.length hx
             simp only [Vector.length_toList, List.length_take, List.length_drop, Nat.sub_zero] at hxl
             omega }))
  all_goals
    try
      rename_i hif _
      split at hif <;> {
        have hxl := congrArg List.length hif
        simp only [Vector.length_toList] at hxl
        omega }
  case post.else.else.else.ok.refl =>
    rename_i h_pt_eq h_aad_eq hif _ hx
    have h_aeadSeal := ‹aeadSeal.Post _ _ _ _ _ _ _›
    have h_sshAeadKey := ‹sshAeadKey.Post _ _ _ _›
    have h_sshNonceOfBE := ‹sshNonceOfBE.Post _ _ _ _›
    have h_widenSlice4160 := ‹widenSlice4160.Post _ _ _ _›
    obtain ⟨hnEq, hseal⟩ := h_aeadSeal _ ‹_ = ok _›
    refine ⟨?_, ?_⟩
    · split at hif <;> have hlen := congrArg List.length hif <;>
        simp only [Vector.length_toList, List.length_take, List.length_drop, Nat.sub_zero,
          Slice.len] at hlen hnEq ⊢ <;> omega
    · rw [hx, hseal, h_sshAeadKey, h_sshNonceOfBE]
      congr 1
      · rw [h_aad_eq]
        simp
      · have hx2len := congrArg List.length h_pt_eq
        simp only [Vector.length_toList] at hx2len
        apply List.ext_getElem
        · simp only [List.length_map, Slice.len] at *
          split at hif <;> have hlen2 := congrArg List.length hif <;>
            simp only [Vector.length_toList, List.length_take, List.length_drop, Nat.sub_zero] at hlen2 <;>
            omega
        · intro i hi1 hi2
          simp only [List.getElem_map, List.length_map] at hi1 hi2 ⊢
          have := h_widenSlice4160 i ⟨by simpa [Slice.len, hx2len] using hi2, by omega⟩
          split at hif <;> simp_all [declassify]

/- Open `ct` and 16-byte `tag` with `aad` under `key` and big-endian `seq` into `out`
(`ct.len` bytes), using `ptSec` as the secret plaintext staging buffer. Exposes
`Rfc8439.aeadOpen` from `Aead.aeadOpen.Post`. -/
set_option mp.autoProve false in
public mp def sshAeadOpen (key : &Arr (Secret UInt8) 32) (seq : UInt64) (aad : &[UInt8])
    (ct : &[UInt8]) (tag : &[UInt8]) (ptSec : &mut Arr (Secret UInt8) 4160)
    (out : &mut [UInt8]) ensures
    (∀ n, result = ok n → n = ct.len ∧
      Rfc8439.aeadOpen (sshKeyNats key) (sshNonceNatsBE seq)
        (aad.toList.map UInt8.toNat) (ct.toList.map UInt8.toNat)
        (tag.toList.map UInt8.toNat) = some ((out'.toList.map UInt8.toNat).take n)) ∧
    (result = err () → ct.len > 4160 ∨ aad.len > 256 ∨ tag.len ≠ 16 ∨ out.len < ct.len ∨
      Rfc8439.aeadOpen (sshKeyNats key) (sshNonceNatsBE seq)
        (aad.toList.map UInt8.toNat) (ct.toList.map UInt8.toNat)
        (tag.toList.map UInt8.toNat) = none) :
    Result Unit usize := do
  if ct.len > 4160 then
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
  sshNonceOfBE seq (&mut nonce)
  match aeadOpen (&kw) (&nonce) aad ct tag (&mut ptSec[0...<ct.len]) with
  | err _ => return err ()
  | ok n =>
    declassifySlice4160 (&ptSec) ct.len out
    return ok n

mp prove sshAeadOpen by
  mp_vcgen
  all_goals try have := out.bounded
  all_goals try have := ct.bounded
  all_goals try have := aad.bounded
  all_goals try have := tag.bounded
  all_goals
    simp only [sshAeadOpen.Pre, sshAeadOpen.Post, sshAeadKey.Pre, sshNonceOfBE.Pre,
      declassifySlice4160.Pre, aeadOpen.Pre, Slice.len, Slice.toList_ofVector,
      Vector.length_toList, sizeMax, bne_iff_ne, ne_eq,
      decide_eq_true_eq, true_and, and_self, ↓reduceIte, Nat.sub_zero] at *
  mp_case obligation =>
    exfalso
    omega
  all_goals
    try (
      refine ⟨fun _ hn => ?_, fun _ => ?_⟩
      · cases hn
      · try
          left
          omega
        try
          right
          left
          omega
        try
          right
          right
          left
          omega
        try
          right
          right
          right
          left
          omega)
  all_goals
    try
      first
      | trivial
      | omega
      | (rename_i hx
         first
         | (have hxl := congrArg List.length hx
            simp only [Vector.length_toList] at hxl
            omega)
         | (split at hx <;> {
             have hxl := congrArg List.length hx
             simp only [Vector.length_toList, List.length_take, List.length_drop, Nat.sub_zero] at hxl
             omega }))
  all_goals
    try
      rename_i hif _
      split at hif <;> {
        have hxl := congrArg List.length hif
        simp only [Vector.length_toList] at hxl
        omega }
  case post.else.else.else.else.ok =>
    rename_i h_aad_eq h_ct_eq h_tag_eq _ hif2 h_out_eq hx
    have h_aeadOpen := ‹aeadOpen.Post _ _ _ _ _ _ _ _›
    have h_sshAeadKey := ‹sshAeadKey.Post _ _ _ _›
    have h_sshNonceOfBE := ‹sshNonceOfBE.Post _ _ _ _›
    have h_declassifySlice4160 := ‹declassifySlice4160.Post _ _ _ _ _›
    refine ⟨fun n hn => ?_, fun h => by cases h⟩
    cases hn
    obtain ⟨hnEq, hopen⟩ := h_aeadOpen.1.1 _ ‹_ = ok _›
    have hctlen := congrArg List.length h_ct_eq
    simp only [Vector.length_toList] at hctlen
    have hnout := hnEq.trans (by simpa [Slice.len] using hctlen)
    have houtlen := congrArg List.length h_out_eq
    simp only [Vector.length_toList] at houtlen
    rw [h_sshAeadKey, h_sshNonceOfBE, h_aad_eq, h_ct_eq, h_tag_eq] at hopen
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
      have hdec := h_declassifySlice4160 i ⟨by omega, by omega, by simp only [Slice.len, houtlen]; omega⟩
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
    have h_sshNonceOfBE := ‹sshNonceOfBE.Post _ _ _ _›
    have herr := h_aeadOpen.1.2 ‹_ = err _›
    rw [h_sshAeadKey, h_sshNonceOfBE, h_aad_eq, h_ct_eq, h_tag_eq] at herr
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
private mp def lowByte (x : Secret UInt64) ensures True : Secret UInt8 :=
  (x &&& 255).toUInt8

mp prove lowByte by
  mp_vcgen
  all_goals
    first
    | exact trivial
    | exact toNat_and_255_lt x
    | (exfalso
       have hlt := toNat_and_255_lt x
       simp_all [Scalar.toNat_u64]
       omega)

/- Poly1305 final partial-block accumulation without the `2^128` padding bit (`hibits = 0`),
used when the `0x01` terminator byte has already been placed inside the 16-byte block. -/
private mp def polyBlockNoPad (st : &mut Poly) (t0 t1 t2 t3 : Secret UInt64)
    ensures True : Unit := do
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

/- Compute the OpenSSH `chacha20-poly1305@openssh.com` Poly1305 tag over raw `enc_length || ct`
(without RFC 8439 zero-padding or length trailer) using the ChaCha20 block-0 one-time key. -/
private mp def sshPolyMac (kw : &Arr (Secret UInt64) 8) (nw : &Arr UInt64 3)
    (data : &[UInt8]) (tagOut : &mut Arr (Secret UInt8) 16)
    requires data.len ≤ 4160 ensures True : Unit := do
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
    for k in 0...<16 do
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
  for w in 0...<4 do
    let tw := tagWords[w]
    tagOut[4 * w] := lowByte tw
    tagOut[4 * w + 1] := lowByte (tw >>> 8)
    tagOut[4 * w + 2] := lowByte (tw >>> 16)
    tagOut[4 * w + 3] := lowByte (tw >>> 24)

/- XOR `buf[0...<n]` in place with the ChaCha20 keystream starting at block counter `1`. -/
private mp def sshChaChaXorInPlace (kw : &Arr (Secret UInt64) 8) (nw : &Arr UInt64 3)
    (buf : &mut Arr (Secret UInt8) 4160) (n : usize)
    requires n ≤ 4160 ensures True : Unit := do
  for blk in 0...<65 do
    let base := blk * 64
    if base < n then
      let mut st : Arr (Secret UInt64) 16 := .replicate _ 0
      chachaState (&kw) (1 + blk.toUInt64) (&nw) (&mut st)
      let mut ks : Arr (Secret UInt64) 16 := .replicate _ 0
      chachaBlock (&st) (&mut ks)
      for j in 0...<16 do
        let w := ks[j]
        let off := base + 4 * j
        if off < n then
          buf[off] := buf[off] ^^^ lowByte w
        if off + 1 < n then
          buf[off + 1] := buf[off + 1] ^^^ lowByte (w >>> 8)
        if off + 2 < n then
          buf[off + 2] := buf[off + 2] ^^^ lowByte (w >>> 16)
        if off + 3 < n then
          buf[off + 3] := buf[off + 3] ^^^ lowByte (w >>> 24)

/- Seal an OpenSSH `chacha20-poly1305@openssh.com` packet body `pt` into
`aeadBuf[4...<4 + pt.len + 16]` (assuming `aeadBuf[0...<4]` already holds `enc_length`). -/
public mp def sshOpenSshSeal (key : &Arr (Secret UInt8) 32) (seq : UInt64)
    (pt : &[UInt8]) (ptSec : &mut Arr (Secret UInt8) 4160) (aeadBuf : &mut Arr UInt8 4160)
    requires pt.len ≤ 4140 ensures True : Unit := do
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
  for i in 0...<16 do
    aeadBuf[4 + pt.len + i] := declassify tagSec[i]

/- Verify the Poly1305 tag in constant time and open an OpenSSH `chacha20-poly1305@openssh.com`
packet from `aeadBuf[0...<4 + pktLen + 16]` into `wireOut[4...<4 + pktLen]`. -/
public mp def sshOpenSshOpen (key : &Arr (Secret UInt8) 32) (seq : UInt64)
    (aeadBuf : &Arr UInt8 4160) (pktLen : usize)
    (ptSec : &mut Arr (Secret UInt8) 4160) (wireOut : &mut Arr UInt8 4160)
    requires pktLen ≤ 4140 ensures True : Result Unit Unit := do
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
  let mut diff : Secret UInt64 := 0
  for i in 0...<16 do
    let got : Secret UInt8 := aeadBuf[4 + pktLen + i]
    diff := diff ||| (tagSec[i] ^^^ got).toUInt64
  if tagHolds diff == 0 then
    return err ()
  widenSlice4160 (&aeadBuf[4...<4 + pktLen]) (&mut ptSec)
  sshChaChaXorInPlace (&kw) (&nw) (&mut ptSec) pktLen
  declassifySlice4160 (&ptSec) pktLen (&mut wireOut[4...<4 + pktLen])
  return ok ()


end Millipede.Examples.Ssh.Crypto

mp unit
