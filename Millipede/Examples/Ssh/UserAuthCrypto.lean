module

public import Millipede.Lib.Crypto.Ed25519
public import Millipede.Examples.Ssh.AeadCipher
public import Millipede.Examples.Ssh.KexAuth
public import Millipede.Examples.Ssh.Keys

/-!
# RFC 4252 §7 Ed25519 `publickey` user authentication (`mp.constantTime true`)

Implements session-bound `SSH_MSG_USERAUTH_REQUEST` signing and verification
under `set_option mp.constantTime true`.
-/

set_option experimental.vcgen true
set_option mp.targets "x86_64-linux"
set_option mp.constantTime true

namespace Millipede.Examples.Ssh.Crypto

open Millipede Millipede.Lib Millipede.Lib.Crypto
open Millipede.Examples.Ssh.KexAuth Millipede.Examples.Ssh.Keys

/-! ## RFC 4252 §7 Ed25519 `publickey` user authentication -/

set_option mp.autoProve false in
mp def buildUserAuthSignData (sessionId : &Arr UInt8 32) (user service pkBlob : &[UInt8])
    (out : &mut Arr UInt8 512) requires
    user.len ≤ 64 ∧ service.len ≤ 64 ∧ pkBlob.len ≤ 128 ensures
    ∀ n, result = ok n → n ≤ 512 : Result Unit usize := do
  let mut w := out.writer
  Codec.writeLengthPrefixed (&mut w) (&sessionId[0...<32])
  Codec.writeU8 (&mut w) msgUserAuthReq
  Codec.writeLengthPrefixed (&mut w) user
  Codec.writeLengthPrefixed (&mut w) service
  Codec.writeLengthPrefixed (&mut w) (&"publickey")
  Codec.writeU8 (&mut w) 1
  Codec.writeLengthPrefixed (&mut w) (&"ssh-ed25519")
  Codec.writeLengthPrefixed (&mut w) pkBlob
  return ok w.pos

mp prove buildUserAuthSignData by
  mp_vcgen
  all_goals try simp only [buildUserAuthSignData.Pre, buildUserAuthSignData.Post,
    Codec.writeLengthPrefixed.Pre, Codec.writeLengthPrefixed.Post, Codec.writeU8.Pre,
    Codec.writeU8.Post, Window.pos, Window.end,
    Slice.len, Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList,
    Nat.sub_zero, Nat.zero_add, and_self, ↓reduceIte] at *
  all_goals try (intro _ hn; cases hn)
  all_goals try omega
  all_goals try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]

mp def widenSlice512 (src : &[UInt8]) (dst : &mut Arr (Secret UInt8) 512)
    requires src.len ≤ 512 : Unit := do
  for i in 0...<min src.len 512 do
    let b : Secret UInt8 := src[i]
    dst[i] := b

/- Build and sign an RFC 4252 §7 `SSH_MSG_USERAUTH_REQUEST` for `"publickey"` using `userSk`. -/
set_option mp.autoProve false in
mp def encodeUserAuthRequest (pkBlob : &Arr UInt8 51) (sigBlob : &Arr UInt8 83)
    (out : &mut Arr UInt8 512) ensures
    ∀ n, result = ok n → 1 ≤ n ∧ n ≤ 512 : Result Unit usize := do
  let mut w := out.writer
  Codec.writeU8 (&mut w) msgUserAuthReq
  Codec.writeLengthPrefixed (&mut w) (&"alice")
  Codec.writeLengthPrefixed (&mut w) (&"ssh-connection")
  Codec.writeLengthPrefixed (&mut w) (&"publickey")
  Codec.writeU8 (&mut w) 1
  Codec.writeLengthPrefixed (&mut w) (&"ssh-ed25519")
  Codec.writeLengthPrefixed (&mut w) (&pkBlob[0...<51])
  Codec.writeLengthPrefixed (&mut w) (&sigBlob[0...<83])
  let len := w.pos
  if len < 1 || len > 512 then
    return err ()
  return ok len

mp prove encodeUserAuthRequest by
  mp_vcgen
  all_goals try simp only [encodeUserAuthRequest.Pre, encodeUserAuthRequest.Post,
    Codec.writeU8.Pre, Codec.writeU8.Post, Codec.writeLengthPrefixed.Pre,
    Codec.writeLengthPrefixed.Post, Slice.len, Slice.toList_ofVector,
    Vector.length_toList, Window.pos, Window.end,
    Nat.zero_add, Nat.sub_zero,
    and_self, ↓reduceIte] at *
  all_goals try (intro _ hn; cases hn)
  all_goals try omega
  all_goals try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]

set_option mp.autoProve false in
public mp def signPubkeyAuthPayload (sessionId : &Arr UInt8 32)
    (userSk : &Arr (Secret UInt8) 32) (userPk : &Arr UInt8 32)
    (signData : &mut Arr UInt8 512) (sdSec : &mut Arr (Secret UInt8) 512)
    (out : &mut Arr UInt8 512)
    ensures ∀ n, result = ok n → 1 ≤ n ∧ n ≤ 512 : Result Unit usize := do
  let mut pkBlob : Arr UInt8 51 := .replicate _ 0
  let mut pbw := pkBlob.writer
  encodeEd25519PubBlobExec (&mut pbw) (&userPk[0...<32])
  let sdLen := try? buildUserAuthSignData (&sessionId) (&"alice") (&"ssh-connection")
    (&pkBlob[0...<51]) (&mut signData)
  if sdLen > 512 then
    return err ()
  widenSlice512 (&signData[0...<sdLen]) (&mut sdSec)
  let mut sigSec : Arr (Secret UInt8) 64 := .replicate _ 0
  Ed25519.edSign (&mut sigSec) (&userSk) (&sdSec[0...<sdLen])
  let mut sigPub : Arr UInt8 64 := .replicate _ 0
  releaseArr64 (&sigSec) (&mut sigPub)
  let mut sigBlob : Arr UInt8 83 := .replicate _ 0
  let mut sbw := sigBlob.writer
  encodeEd25519SigBlob (&mut sbw) (&sigPub[0...<64])
  return encodeUserAuthRequest (&pkBlob) (&sigBlob) (&mut out)

mp prove signPubkeyAuthPayload by
  mp_vcgen
  all_goals try clear h_encodeEd25519PubBlobExec h_buildUserAuthSignData h_widenSlice512 h_edSign h_releaseArr64 h_encodeEd25519SigBlob
  all_goals try simp only [signPubkeyAuthPayload.Pre, signPubkeyAuthPayload.Post,
    encodeEd25519PubBlobExec.Pre, buildUserAuthSignData.Pre, widenSlice512.Pre, Ed25519.edSign.Pre,
    releaseArr64.Pre, encodeEd25519SigBlob.Pre, encodeUserAuthRequest.Pre,
    encodeUserAuthRequest.Post, Slice.len, Slice.toList_ofVector,
    Vector.length_toList, Window.pos, Window.end, Nat.zero_add, Nat.sub_zero,
    decide_eq_true_eq, sizeMax, true_and, and_self, ↓reduceIte] at *
  all_goals try (
    rename_i hx2 hx1
    have hxl1 := congrArg List.length hx1
    have hxl2 := congrArg List.length hx2
    simp only [Vector.length_toList] at hxl1 hxl2)
  all_goals try (
    rename_i hx
    have hxl1 := congrArg List.length hx
    simp only [Vector.length_toList] at hxl1)
  all_goals try have := Window.inside ‹_›
  all_goals try (intro _ hn; cases hn)
  all_goals try exact h_encodeUserAuthRequest _ rfl
  all_goals first
    | trivial
    | omega
    | (have ha : _ := ‹if _ = 512 then _ else _›
       split at ha <;> {
         have hxl := congrArg List.length ha
         simp only [Vector.length_toList, List.length_take, List.length_drop] at hxl
         omega })
    | (rename_i ha hb hc
       (try split at ha) <;> (try split at hb) <;> (try split at hc) <;> {
         try have h1 := congrArg List.length ha
         try have h2 := congrArg List.length hb
         try have h3 := congrArg List.length hc
         simp only [Vector.length_toList, List.length_take, List.length_drop] at *
         try omega })

set_option mp.autoProve false in
mp def decodeAuthKeyAndSig (pkt : &[UInt8]) (blobOff blobLen sigOff sigLen : usize)
    (gotPk : &mut Arr UInt8 32) (sig64 : &mut Arr UInt8 64) requires
    blobOff ≤ pkt.len ∧ blobLen ≤ pkt.len - blobOff ∧
    sigOff ≤ pkt.len ∧ sigLen ≤ pkt.len - sigOff : Bool := do
  let blobSlice := &pkt[blobOff...<blobOff + blobLen]
  let mut br := blobSlice.reader
  match decodeEd25519PubBlobExec (&mut br) (&mut gotPk[0...<32]) with
  | err _ => return false
  | ok _ =>
    let sigSlice := &pkt[sigOff...<sigOff + sigLen]
    match decodeEd25519SigBlob sigSlice (&mut sig64) with
    | err _ => return false
    | ok _ => return true

mp prove decodeAuthKeyAndSig by
  mp_vcgen
  all_goals try clear h_decodeEd25519PubBlobExec h_decodeEd25519SigBlob
  all_goals try have := pkt.bounded
  all_goals try simp only [decodeAuthKeyAndSig.Pre, decodeAuthKeyAndSig.Post,
    decodeEd25519PubBlobExec.Pre, decodeEd25519SigBlob.Pre, Slice.len,
    Slice.toList_ofVector, Vector.length_toList, Nat.sub_zero, Nat.zero_add,
    Scalar.toNat_usize, Scalar.bound_usize, sizeMax,
    ↓reduceIte, and_self] at *
  all_goals try (have := Window.inside ‹Window 0 _›)
  all_goals try (have := Window.inside ‹Window _ _›)
  mp_case obligation => exfalso; omega
  all_goals first
    | trivial
    | omega
    | (rename_i hx _ _
       split at hx <;> {
         have hxl := congrArg List.length hx
         simp only [Vector.length_toList, List.length_take, List.length_drop] at hxl
         try omega })
    | (have hxl := congrArg List.length ‹Slice.toList _ = Vector.toList _›
       simp only [Vector.length_toList] at hxl
       try omega)

set_option mp.autoProve false in
mp def verifyPubkeyAuthStep (sessionId : &Arr UInt8 32) (pkt : &[UInt8])
    (userOff userLen svcOff svcLen blobOff blobLen extraOff extraLen : usize)
    (expectedPk : &Arr UInt8 32) (signData : &mut Arr UInt8 512) : Bool := do
  if blobOff > pkt.len then return false
  if blobLen > pkt.len - blobOff then return false
  if extraOff > pkt.len then return false
  if extraLen > pkt.len - extraOff then return false
  if userOff > pkt.len then return false
  if userLen > pkt.len - userOff then return false
  if svcOff > pkt.len then return false
  if svcLen > pkt.len - svcOff then return false
  let mut gotPk : Arr UInt8 32 := .replicate _ 0
  let mut sig64 : Arr UInt8 64 := .replicate _ 0
  if !decodeAuthKeyAndSig pkt blobOff blobLen extraOff extraLen (&mut gotPk) (&mut sig64) then
    return false
  let blobSlice := &pkt[blobOff...<blobOff + blobLen]
  let userSlice := &pkt[userOff...<userOff + userLen]
  let svcSlice := &pkt[svcOff...<svcOff + svcLen]
  if userSlice.len > 64 then return false
  if svcSlice.len > 64 then return false
  if blobSlice.len > 128 then return false
  match buildUserAuthSignData (&sessionId) userSlice svcSlice blobSlice (&mut signData) with
  | err _ => return false
  | ok sdLen =>
    if sdLen > 512 then return false
    let keyMatched := KexAuth.ctEqBytes (&gotPk[0...<32]) (&expectedPk[0...<32]) != 0
    let sigValid := Ed25519.edVerify (&expectedPk) (&signData[0...<sdLen]) (&sig64) == 1
    return keyMatched && sigValid

mp prove verifyPubkeyAuthStep by
  mp_vcgen
  all_goals try clear h_decodeAuthKeyAndSig h_ctEqBytes h_edVerify
  all_goals try have := pkt.bounded
  all_goals try (have _hp := ‹∀ n, _ = ok n → _› _ ‹_ = ok _›)
  all_goals try simp only [verifyPubkeyAuthStep.Pre, verifyPubkeyAuthStep.Post,
    decodeAuthKeyAndSig.Pre, buildUserAuthSignData.Pre,
    buildUserAuthSignData.Post, KexAuth.ctEqBytes.Pre, Ed25519.edVerify.Pre, Slice.len,
    Nat.sub_zero, Nat.zero_add,
    Scalar.toNat_usize, Scalar.bound_usize, decide_eq_true_eq, sizeMax,
    ↓reduceIte, true_and, and_self] at *
  all_goals try (intro _ hn; cases hn)
  mp_case obligation => exfalso; omega
  all_goals first
    | trivial
    | omega
    | (rename_i ha
       split at ha <;> {
         have hxl := congrArg List.length ha
         simp only [Vector.length_toList, List.length_take, List.length_drop] at hxl
         omega })
    | (rename_i hx _
       have hxl := congrArg List.length hx
       simp only [Vector.length_toList] at hxl
       try omega)
    | (rename_i ha hb hc
       (try split at ha) <;> (try split at hb) <;> (try split at hc) <;> {
         try have h1 := congrArg List.length ha
         try have h2 := congrArg List.length hb
         try have h3 := congrArg List.length hc
         simp only [Vector.length_toList, List.length_take, List.length_drop] at *
         try omega })
    | (rename_i hx
       (try split at hx) <;> {
         try have hxl := congrArg List.length hx
         simp only [Vector.length_toList, List.length_take, List.length_drop] at *
         try omega })

/- Verify an RFC 4252 §7 `SSH_MSG_USERAUTH_REQUEST` against `expectedPk` and `sessionId`. -/
set_option mp.autoProve false in
public mp def verifyPubkeyAuthCrypto (sessionId : &Arr UInt8 32) (pkt : &[UInt8])
    (expectedPk : &Arr UInt8 32) (signData : &mut Arr UInt8 512)
    (authSt : &mut UserAuthState) requires
    Spec.UserAuthWf authSt ∧ 0 < authSt.maxAttempts ensures
    Spec.UserAuthWf authSt' ∧ authSt'.maxAttempts = authSt.maxAttempts ∧
      (result = true → authSt'.phase = .succeeded) : Bool := do
  let mut authed := false
  match parseUserAuthReq pkt with
  | err _ => authed := false
  | ok view =>
    match view.method with
    | .publickey =>
      if view.flag then
        authed := verifyPubkeyAuthStep (&sessionId) pkt
          view.user.off view.user.len view.service.off view.service.len
          view.blob.off view.blob.len view.extra.off view.extra.len
          (&expectedPk) (&mut signData)
      else
        authed := false
    | _ => authed := false
  let phase := stepUserAuth (&mut authSt) .publickey false authed
  match phase with
  | .succeeded => return true
  | _ => return false

mp prove verifyPubkeyAuthCrypto by
  mp_vcgen
  all_goals try clear h_verifyPubkeyAuthStep
  all_goals try have := pkt.bounded
  mp_case pre.Millipede.Examples.Ssh.Crypto.verifyPubkeyAuthStep.parseUserAuthReq_ok.publickey.then =>
    simp only [verifyPubkeyAuthStep.Pre, parseUserAuthReq.Post,
      Spec.UserAuthReqOk, Spec.OkSpan, Spec.SpanOk, ↓reduceIte, true_and, sizeMax] at *
    have _hpar := ‹∀ (v : UserAuthView), _ = ok v → _› _ ‹_ = ok _›
    simp_all
    try omega
  all_goals try simp only [verifyPubkeyAuthCrypto.Pre, verifyPubkeyAuthCrypto.Post,
    parseUserAuthReq.Pre, Spec.UserAuthWf,
    stepUserAuth.Pre, stepUserAuth.Post, sizeMax] at *
  all_goals try rcases h_stepUserAuth with ⟨⟨h_sa1, h_sa2, h_sa3⟩, h_sb1, h_sb2⟩
  all_goals first | trivial | omega | (simp_all; try omega) | (simp_all; try grind)

end Millipede.Examples.Ssh.Crypto

mp unit
