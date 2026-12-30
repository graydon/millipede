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

/-- Pure RFC 4252 §7 signature preimage (`string session_id || byte 50 || string user ||
string service || string "publickey" || byte 1 || string "ssh-ed25519" || string pkBlob`). -/
@[expose]
public def userAuthSignDataSpec (sessionId user service pkBlob : List UInt8) : List UInt8 :=
  Parser.fmtLengthPrefixed sessionId ++
    [msgUserAuthReq] ++
    Parser.fmtLengthPrefixed user ++
    Parser.fmtLengthPrefixed service ++
    Parser.fmtLengthPrefixed (#b"publickey".toList) ++
    [1] ++
    Parser.fmtLengthPrefixed (#b"ssh-ed25519".toList) ++
    Parser.fmtLengthPrefixed pkBlob

set_option mp.autoProve false in
mp def buildUserAuthSignData (sessionId : &Arr UInt8 32) (user service pkBlob : &[UInt8])
    (out : &mut Arr UInt8 512) requires
    user.len ≤ 64 ∧ service.len ≤ 64 ∧ pkBlob.len ≤ 128 ensures
    ∀ n, result = ok n → n ≤ 512 ∧
      out'.toList.take n =
        userAuthSignDataSpec sessionId.toList user.toList service.toList pkBlob.toList :
    Result Unit usize := do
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
  all_goals try
    intro _ hn
    cases hn
  all_goals try omega
  all_goals try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
  · refine ⟨by have := Window.inside ‹Window 0 512›; omega, ?_⟩
    have hw1 := h_writeLengthPrefixed.1.1
    have hw2 := h_writeU8.1.1
    have hw3 := h_writeLengthPrefixed_2.1.1
    have hw4 := h_writeLengthPrefixed_3.1.1
    have hw5 := h_writeLengthPrefixed_4.1.1
    have hw6 := h_writeU8_2.1.1
    have hw7 := h_writeLengthPrefixed_5.1.1
    have hw8 := h_writeLengthPrefixed_6.1.1
    simp only [written, userAuthSignDataSpec, msgUserAuthReq] at *
    simp_all [List.append_assoc]

/- Build and encode an RFC 4252 §7 `SSH_MSG_USERAUTH_REQUEST` for `"publickey"` and `user`. -/
set_option mp.autoProve false in
mp def encodeUserAuthRequest (user : &[UInt8]) (pkBlob : &Arr UInt8 51) (sigBlob : &Arr UInt8 83)
    (out : &mut Arr UInt8 512) requires 1 ≤ user.len ∧ user.len ≤ 64 ensures
    ∀ n, result = ok n → 1 ≤ n ∧ n ≤ 512 : Result Unit usize := do
  let mut w := out.writer
  Codec.writeU8 (&mut w) msgUserAuthReq
  Codec.writeLengthPrefixed (&mut w) user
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
  all_goals try have := user.bounded
  all_goals try simp only [encodeUserAuthRequest.Pre, encodeUserAuthRequest.Post,
    Codec.writeU8.Pre, Codec.writeU8.Post, Codec.writeLengthPrefixed.Pre,
    Codec.writeLengthPrefixed.Post, Slice.len, Slice.toList_ofVector,
    Vector.length_toList, Window.pos, Window.end,
    Nat.zero_add, Nat.sub_zero,
    and_self, ↓reduceIte] at *
  all_goals try
    intro _ hn
    cases hn
  all_goals try omega
  all_goals try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]

/- Sign and encode an RFC 4252 §7 Ed25519 `"publickey"` `SSH_MSG_USERAUTH_REQUEST` for `user`. -/
set_option mp.autoProve false in
public mp def signPubkeyAuthPayloadFor (user : &[UInt8]) (sessionId : &Arr UInt8 32)
    (userSk : &Arr (Secret UInt8) 32) (userPk : &Arr UInt8 32)
    (signData : &mut Arr UInt8 512) (sdSec : &mut Arr (Secret UInt8) 512)
    (out : &mut Arr UInt8 512)
    requires 1 ≤ user.len ∧ user.len ≤ 64
    ensures ∀ n, result = ok n → 1 ≤ n ∧ n ≤ 512 : Result Unit usize := do
  let mut pkBlob : Arr UInt8 51 := .replicate _ 0
  let mut pbw := pkBlob.writer
  encodeEd25519PubBlobExec (&mut pbw) (&userPk[0...<32])
  let sdLen := try? buildUserAuthSignData (&sessionId) user (&"ssh-connection")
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
  return encodeUserAuthRequest user (&pkBlob) (&sigBlob) (&mut out)

mp prove signPubkeyAuthPayloadFor by
  mp_vcgen
  all_goals try clear h_encodeEd25519PubBlobExec h_buildUserAuthSignData h_widenSlice512
  all_goals try clear h_edSign h_releaseArr64 h_encodeEd25519SigBlob
  all_goals try simp only [signPubkeyAuthPayloadFor.Pre, signPubkeyAuthPayloadFor.Post,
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
  all_goals try have := user.bounded
  all_goals try have := Window.inside ‹_›
  all_goals try
    intro _ hn
    cases hn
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

/- Sign and encode an RFC 4252 §7 Ed25519 `"publickey"` `SSH_MSG_USERAUTH_REQUEST` for `"alice"`. -/
public mp def signPubkeyAuthPayload (sessionId : &Arr UInt8 32)
    (userSk : &Arr (Secret UInt8) 32) (userPk : &Arr UInt8 32)
    (signData : &mut Arr UInt8 512) (sdSec : &mut Arr (Secret UInt8) 512)
    (out : &mut Arr UInt8 512)
    ensures ∀ n, result = ok n → 1 ≤ n ∧ n ≤ 512 : Result Unit usize := do
  return signPubkeyAuthPayloadFor (&"alice") (&sessionId) (&userSk) (&userPk)
    (&mut signData) (&mut sdSec) (&mut out)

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
    (expectedPk : &Arr UInt8 32) (signData : &mut Arr UInt8 512)
    ensures result = true →
      userLen ≤ 64 ∧ svcLen ≤ 64 ∧ blobLen ≤ 128 ∧
      (∃ sig64 : List UInt8, sig64.length = 64 ∧
        Ed25519.edVerifySpec expectedPk.toList
          (userAuthSignDataSpec sessionId.toList
            ((pkt.toList.drop userOff).take userLen)
            ((pkt.toList.drop svcOff).take svcLen)
            ((pkt.toList.drop blobOff).take blobLen)) sig64 = true) : Bool := do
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
  all_goals try clear h_decodeAuthKeyAndSig h_ctEqBytes
  all_goals try have := pkt.bounded
  all_goals try (have _hp := (‹∀ n, _ = ok n → _› _ ‹_ = ok _›).1)
  all_goals try simp only [verifyPubkeyAuthStep.Pre, verifyPubkeyAuthStep.Post,
    decodeAuthKeyAndSig.Pre, buildUserAuthSignData.Pre,
    buildUserAuthSignData.Post, KexAuth.ctEqBytes.Pre, Ed25519.edVerify.Pre, Slice.len,
    Nat.sub_zero, Nat.zero_add,
    Scalar.toNat_usize, Scalar.bound_usize, decide_eq_true_eq, sizeMax,
    ↓reduceIte, true_and, and_self] at *
  all_goals try (intro htrue; cases htrue)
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
         try simp only [Vector.length_toList, List.length_take, List.length_drop] at *
         try omega })
    | (rename_i hx
       (try split at hx) <;> {
         try have hxl := congrArg List.length hx
         try simp only [Vector.length_toList, List.length_take, List.length_drop] at *
         try omega })
  · intro htrue
    rename_i hif4 hif3 hif2 _ hifSd
    have hsuf := ‹∀ n, _ = ok n → _› _ ‹_ = ok _›
    have hv := ‹Ed25519.edVerify.Post _ _ _ _›
    have hed := hv.2.mp (congrArg UInt64.toNat (beq_iff_eq.mp htrue))
    split at hifSd <;> (first
      | (rw [hifSd, List.drop_zero, hsuf.2] at hed)
      | (have h512 := hsuf.2
         rw [List.take_of_length_le (by simp [‹_ = 512›])] at h512
         rw [hifSd, h512] at hed))
    all_goals (split at hif4 <;> (first
      | (have hu : Vector.toList pkt.toVector = List.take userLen (List.drop userOff pkt.toList) := by
           simp only [Slice.toList_toVector, ‹userOff = 0 ∧ _›.1, List.drop_zero]
           have hlen := ‹userOff = 0 ∧ _›.2
           simp only [Nat.add_sub_cancel_left] at hlen
           rw [hlen, List.take_length]
         rw [hif4, hu] at hed)
      | (rw [hif4] at hed; try simp only [Slice.toList_toVector, Nat.add_sub_cancel_left] at hed)))
    all_goals (split at hif3 <;> (first
      | (have hs : Vector.toList pkt.toVector = List.take svcLen (List.drop svcOff pkt.toList) := by
           simp only [Slice.toList_toVector, ‹svcOff = 0 ∧ _›.1, List.drop_zero]
           have hlen := ‹svcOff = 0 ∧ _›.2
           simp only [Nat.add_sub_cancel_left] at hlen
           rw [hlen, List.take_length]
         rw [hif3, hs] at hed)
      | (rw [hif3] at hed; try simp only [Slice.toList_toVector, Nat.add_sub_cancel_left] at hed)))
    all_goals (split at hif2 <;> (first
      | (have hb : Vector.toList pkt.toVector = List.take blobLen (List.drop blobOff pkt.toList) := by
           simp only [Slice.toList_toVector, ‹blobOff = 0 ∧ _›.1, List.drop_zero]
           have hlen := ‹blobOff = 0 ∧ _›.2
           simp only [Nat.add_sub_cancel_left] at hlen
           rw [hlen, List.take_length]
         rw [hif2, hb] at hed)
      | (rw [hif2] at hed; try simp only [Slice.toList_toVector, Nat.add_sub_cancel_left] at hed)))
    all_goals refine ⟨by omega, by omega, by omega, _, ?_, hed⟩
    all_goals exact Vector.length_toList

/- Verify an RFC 4252 §7 `SSH_MSG_USERAUTH_REQUEST` against `expectedPk` and `sessionId`. -/
set_option mp.autoProve false in
public mp def verifyPubkeyAuthCrypto (sessionId : &Arr UInt8 32) (pkt : &[UInt8])
    (expectedPk : &Arr UInt8 32) (signData : &mut Arr UInt8 512)
    (authSt : &mut UserAuthState) requires
    Spec.UserAuthWf authSt ∧ 0 < authSt.maxAttempts ensures
    Spec.UserAuthWf authSt' ∧ authSt'.maxAttempts = authSt.maxAttempts ∧
      (result = true → authSt'.phase = .succeeded ∧
        (authSt.phase ≠ .succeeded →
          ∃ (user service pkBlob sig64 : List UInt8),
            user.length ≤ 64 ∧ service.length ≤ 64 ∧ pkBlob.length ≤ 128 ∧ sig64.length = 64 ∧
            Ed25519.edVerifySpec expectedPk.toList
              (userAuthSignDataSpec sessionId.toList user service pkBlob) sig64 = true)) :
    Bool := do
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
  all_goals try rcases h_stepUserAuth with ⟨⟨h_sa1, h_sa2, h_sa3⟩, h_sb1, h_sb2, h_sb3, h_sb4, h_sb5⟩
  all_goals first | trivial | omega | (simp_all; try omega) | (simp_all; try grind)
  · intro hns
    have htrue : ∀ b : Bool, (b = false → authSt.phase = AuthPhase.succeeded) → b = true := by
      intro b hb; cases b <;> simp_all
    have hstep := h_verifyPubkeyAuthStep (htrue _ h_sb5)
    rcases hstep with ⟨hu, hs, hb, sig64, hsigLen, hed⟩
    exact ⟨_, by simp [List.length_take, List.length_drop]; omega,
           _, by simp [List.length_take, List.length_drop]; omega,
           _, by simp [List.length_take, List.length_drop]; omega,
           sig64, hsigLen, hed⟩

/-- RFC 4252 §7 `SSH_MSG_USERAUTH_PK_OK` (60). -/
public abbrev msgUserAuthPkOk : UInt8 :=
  60

/- Encode RFC 4252 §7 `SSH_MSG_USERAUTH_PK_OK` (60) for `ssh-ed25519` and `expectedPk`. -/
set_option mp.autoProve false in
public mp def encodeUserAuthPkOk (expectedPk : &Arr UInt8 32) (out : &mut Arr UInt8 256)
    ensures 1 ≤ result ∧ result ≤ 256 : usize := do
  let mut pkBlob : Arr UInt8 51 := .replicate _ 0
  let mut pbw := pkBlob.writer
  encodeEd25519PubBlobExec (&mut pbw) (&expectedPk[0...<32])
  let mut w := out.writer
  Codec.writeU8 (&mut w) msgUserAuthPkOk
  Codec.writeLengthPrefixed (&mut w) (&"ssh-ed25519")
  Codec.writeLengthPrefixed (&mut w) (&pkBlob[0...<51])
  return w.pos

mp prove encodeUserAuthPkOk by
  mp_vcgen
  all_goals try clear h_encodeEd25519PubBlobExec
  all_goals
    try
      simp only [encodeUserAuthPkOk.Pre, encodeUserAuthPkOk.Post,
        encodeEd25519PubBlobExec.Pre, Codec.writeU8.Pre, Codec.writeU8.Post,
        Codec.writeLengthPrefixed.Pre, Codec.writeLengthPrefixed.Post,
        Slice.len, Slice.toList_ofVector, Vector.length_toList,
        Window.pos, Window.end, Nat.zero_add, Nat.sub_zero,
        sizeMax, and_self, ↓reduceIte] at *
  all_goals
    try
      rename_i hx
      have hxl := congrArg List.length hx
      simp only [Vector.length_toList] at hxl
  all_goals try have := Window.inside ‹_›
  all_goals try omega
  all_goals try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]

/- Check that `service == "ssh-connection"` and `alg == "ssh-ed25519"` in a parsed userauth
request. -/
private mp def checkPubkeyHeader (pkt : &[UInt8])
    (svcOff svcLen algOff algLen : usize)
    requires svcOff + svcLen ≤ pkt.len ∧ algOff + algLen ≤ pkt.len
    ensures True : Bool := do
  if svcLen != 14 || algLen != 11 then
    return false
  if KexAuth.ctEqBytes (&pkt[svcOff...<svcOff + svcLen]) (&"ssh-connection") == 0 then
    return false
  return KexAuth.ctEqBytes (&pkt[algOff...<algOff + algLen]) (&"ssh-ed25519") != 0

/- Verify an unsigned `"publickey"` query by decoding its Ed25519 public key blob and comparing
it in constant time against `expectedPk`. -/
set_option mp.autoProve false in
private mp def verifyPubkeyQueryStep (pkt : &[UInt8]) (blobOff blobLen : usize)
    (expectedPk : &Arr UInt8 32)
    requires blobOff ≤ pkt.len ∧ blobLen ≤ pkt.len - blobOff
    ensures True : Bool := do
  let blobSlice := &pkt[blobOff...<blobOff + blobLen]
  let mut br := blobSlice.reader
  let mut gotPk : Arr UInt8 32 := .replicate _ 0
  match decodeEd25519PubBlobExec (&mut br) (&mut gotPk[0...<32]) with
  | err _ => return false
  | ok _ =>
    return KexAuth.ctEqBytes (&gotPk[0...<32]) (&expectedPk[0...<32]) != 0

mp prove verifyPubkeyQueryStep by
  mp_vcgen
  all_goals try clear h_decodeEd25519PubBlobExec h_ctEqBytes
  all_goals try have := pkt.bounded
  all_goals
    try
      simp only [verifyPubkeyQueryStep.Pre, verifyPubkeyQueryStep.Post,
        decodeEd25519PubBlobExec.Pre, KexAuth.ctEqBytes.Pre, Slice.len,
        Slice.toList_ofVector, Vector.length_toList, Nat.sub_zero, Nat.zero_add,
        Scalar.toNat_usize, Scalar.bound_usize, sizeMax, ↓reduceIte, and_self] at *
  all_goals try have := Window.inside ‹Window 0 _›
  all_goals try have := Window.inside ‹Window _ _›
  all_goals
    try
      have hif := ‹if _ then _ else _›
      split at hif <;> {
        have hxl := congrArg List.length hif
        simp only [Vector.length_toList, List.length_take, List.length_drop] at hxl
        try omega }
  all_goals
    first
    | trivial
    | omega
    | (simp_all [Vector.length_toList, Vector.toList_mk]
       omega)
    | grind

/- Process one RFC 4252 `SSH_MSG_USERAUTH_REQUEST` packet: handles `"none"` rejection,
unsigned `"publickey"` queries (`AuthPhase.pkOk`), signed `"publickey"` Ed25519 verification
(`AuthPhase.succeeded`), and unknown/invalid methods with bounded retry accounting. -/
set_option mp.autoProve false in
public mp def processUserAuthCrypto (sessionId : &Arr UInt8 32) (pkt : &[UInt8])
    (expectedPk : &Arr UInt8 32) (signData : &mut Arr UInt8 512)
    (authSt : &mut UserAuthState) requires
    Spec.UserAuthWf authSt ∧ 0 < authSt.maxAttempts ensures
    Spec.UserAuthWf authSt' ∧ authSt'.maxAttempts = authSt.maxAttempts ∧
      (result ≠ .succeeded → authSt.phase ≠ .succeeded → authSt'.phase ≠ .succeeded) ∧
      (result = .succeeded →
        authSt'.phase = .succeeded ∧
        (authSt.phase ≠ .succeeded →
          ∃ (user service pkBlob sig64 : List UInt8),
            user.length ≤ 64 ∧ service.length ≤ 64 ∧ pkBlob.length ≤ 128 ∧ sig64.length = 64 ∧
            Ed25519.edVerifySpec expectedPk.toList
              (userAuthSignDataSpec sessionId.toList user service pkBlob) sig64 = true)) :
    AuthPhase := do
  match parseUserAuthReq pkt with
  | err _ =>
    return stepUserAuth (&mut authSt) .publickey false false
  | ok view =>
    match view.method with
    | .none =>
      return stepUserAuth (&mut authSt) .none false false
    | .password =>
      return stepUserAuth (&mut authSt) .password false false
    | .publickey =>
      if !checkPubkeyHeader pkt view.service.off view.service.len view.alg.off view.alg.len then
        return stepUserAuth (&mut authSt) .publickey false false
      if !view.flag then
        let matched := verifyPubkeyQueryStep pkt view.blob.off view.blob.len (&expectedPk)
        let p := stepUserAuth (&mut authSt) .publickey false false
        match p with
        | .ready =>
          if matched then
            return .pkOk
          return .ready
        | _ => return p
      let authed := verifyPubkeyAuthStep (&sessionId) pkt
        view.user.off view.user.len view.service.off view.service.len
        view.blob.off view.blob.len view.extra.off view.extra.len
        (&expectedPk) (&mut signData)
      return stepUserAuth (&mut authSt) .publickey false authed

mp prove processUserAuthCrypto by
  mp_vcgen
  all_goals try have := pkt.bounded
  all_goals
    try
      simp only [processUserAuthCrypto.Pre, processUserAuthCrypto.Post,
        parseUserAuthReq.Pre, parseUserAuthReq.Post, checkPubkeyHeader.Pre,
        verifyPubkeyQueryStep.Pre, verifyPubkeyAuthStep.Pre,
        stepUserAuth.Pre, stepUserAuth.Post, Spec.UserAuthReqOk,
        Spec.OkSpan, Spec.SpanOk, Spec.UserAuthWf,
        Slice.len, sizeMax, reduceCtorEq, false_implies, true_and, and_self, ↓reduceIte] at *
  all_goals
    try
      have _hpar := ‹∀ (v : UserAuthView), _ = ok v → _› _ ‹_ = ok _›
      simp only [Spec.UserAuthReqOk, Spec.OkSpan, Spec.SpanOk] at _hpar
  all_goals
    try
      rcases h_stepUserAuth with ⟨⟨_, _, _⟩, _, _, _, _, h_sb5⟩
  all_goals
    first
    | trivial
    | omega
    | (simp_all
       done)
    | (simp_all
       omega)
    | (simp_all
       intro hs hns
       exact False.elim (h_sb5 hns hs))
    | (simp_all
       intro hs hns
       have htrue : ∀ b : Bool, (b = false → authSt.phase = AuthPhase.succeeded) → b = true := by
         intro b hb
         cases b <;> simp_all
       have hstep := h_verifyPubkeyAuthStep (htrue _ (fun hb =>
         Classical.byContradiction fun hne => h_sb5 hb hne hs))
       rcases hstep with ⟨hu, hs', hb, sig64, hsigLen, hed⟩
       exact ⟨_, by
                simp [List.length_take, List.length_drop]
                omega,
              _, by
                simp [List.length_take, List.length_drop]
                omega,
              _, by
                simp [List.length_take, List.length_drop]
                omega,
              sig64, hsigLen, hed⟩)

end Millipede.Examples.Ssh.Crypto

mp unit
