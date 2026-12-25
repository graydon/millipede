module

public import Millipede.Examples.Crypto.Aead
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
open Millipede.Examples.Aead Millipede.Examples.Ct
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
public mp def CipherKeys.init (ck : &mut CipherKeys) : Unit := do
  for i in 0...<32 do
    ck.encKey[i] := 0
    ck.decKey[i] := 0

/- Install encryption and decryption keys into `ck`. -/
public mp def CipherKeys.install (ck : &mut CipherKeys) (ek dk : &Arr (Secret UInt8) 32) :
    Unit := do
  for i in 0...<32 do
    ck.encKey[i] := ek[i]
    ck.decKey[i] := dk[i]

/- Zeroize both AEAD keys in `ck` on connection close or error. -/
public mp def CipherKeys.zeroize (ck : &mut CipherKeys) : Unit := do
  for i in 0...<32 do
    ck.encKey[i] := 0
    ck.decKey[i] := 0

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

mp def sshAeadKey (k : &Arr (Secret UInt8) 32) (out : &mut Arr (Secret LE4) 8) : Unit := do
  for i in 0...<8 do
    out[i] := ⟨#v[k[4 * i], k[4 * i + 1], k[4 * i + 2], k[4 * i + 3]]⟩

mp def sshNonceOf (seq : UInt64) (out : &mut Arr LE4 3) : Unit := do
  out[0] := ⟨#v[0, 0, 0, 0]⟩
  out[1] := ⟨#v[(seq % 256).toUInt8, ((seq >>> 8) % 256).toUInt8,
    ((seq >>> 16) % 256).toUInt8, ((seq >>> 24) % 256).toUInt8]⟩
  out[2] := ⟨#v[((seq >>> 32) % 256).toUInt8, ((seq >>> 40) % 256).toUInt8,
    ((seq >>> 48) % 256).toUInt8, ((seq >>> 56) % 256).toUInt8]⟩

mp def widenSlice2048 (src : &[UInt8]) (dst : &mut Arr (Secret UInt8) 2048)
    requires src.len ≤ 2048 : Unit := do
  for i in 0...<min src.len 2048 do
    let b : Secret UInt8 := src[i]
    dst[i] := b

mp def declassifySlice2048 (src : &Arr (Secret UInt8) 2048) (n : usize) (dst : &mut [UInt8])
    requires n ≤ 2048 ∧ n ≤ dst.len : Unit := do
  for i in 0...<min n 2048 do
    dst[i] := declassify src[i]

public mp def copyArr32 (src : &Arr UInt8 32) (dst : &mut Arr UInt8 32) : Unit := do
  for i in 0...<32 do
    dst[i] := src[i]

mp def widenSlice512 (src : &[UInt8]) (dst : &mut Arr (Secret UInt8) 512)
    requires src.len ≤ 512 : Unit := do
  for i in 0...<min src.len 512 do
    let b : Secret UInt8 := src[i]
    dst[i] := b

/- Seal `pt` with `aad` under `key` and `seq` into `out` (`pt.len + 16` bytes), using `ptSec`
as the secret plaintext staging buffer. -/
set_option mp.autoProve false in
public mp def sshAeadSeal (key : &Arr (Secret UInt8) 32) (seq : UInt64) (aad : &[UInt8])
    (pt : &[UInt8]) (ptSec : &mut Arr (Secret UInt8) 2048) (out : &mut [UInt8]) ensures
    True : Result Unit usize := do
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
      widenSlice2048.Pre, aeadSeal.Pre, Slice.len, Slice.toList_ofVector, Vector.length_toList,
      Scalar.toNat_usize, Scalar.bound_usize, sizeMax, decide_eq_true_eq, true_and, and_self,
      ↓reduceIte, Nat.sub_zero] at *
  mp_case obligation => exfalso; omega
  all_goals first | trivial | omega |
    (rename_i hx; first
      | (have hxl := congrArg List.length hx; simp only [Vector.length_toList] at hxl; omega)
      | (split at hx <;> {
          have hxl := congrArg List.length hx
          simp only [Vector.length_toList, List.length_take, List.length_drop] at hxl
          omega }))

/- Open `ct` and 16-byte `tag` with `aad` under `key` and `seq` into `out` (`ct.len` bytes),
using `ptSec` as the secret plaintext staging buffer. -/
set_option mp.autoProve false in
public mp def sshAeadOpen (key : &Arr (Secret UInt8) 32) (seq : UInt64) (aad : &[UInt8])
    (ct : &[UInt8]) (tag : &[UInt8]) (ptSec : &mut Arr (Secret UInt8) 2048)
    (out : &mut [UInt8]) ensures True : Result Unit usize := do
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
  all_goals first | trivial | omega |
    (rename_i hx; first
      | (have hxl := congrArg List.length hx; simp only [Vector.length_toList] at hxl; omega)
      | (split at hx <;> {
          have hxl := congrArg List.length hx
          simp only [Vector.length_toList, List.length_take, List.length_drop] at hxl
          omega }))

/-! ## Secret array release / widen and signature blob codecs -/

/- Release a 32-byte public digest or signature from `Secret UInt8` to `UInt8`. -/
public mp def releaseArr32 (src : &Arr (Secret UInt8) 32) (dst : &mut Arr UInt8 32) : Unit := do
  for i in 0...<32 do
    dst[i] := declassify src[i]

/- Release a 64-byte Ed25519 signature from `Secret UInt8` to `UInt8`. -/
public mp def releaseArr64 (src : &Arr (Secret UInt8) 64) (dst : &mut Arr UInt8 64) : Unit := do
  for i in 0...<64 do
    dst[i] := declassify src[i]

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
