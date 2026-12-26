module

public import Millipede.Examples.Ssh.KexAuth

/-!
# Tests of SSH key exchange and user authentication

Unit and protocol tests for `Millipede.Examples.Ssh.KexAuth`: RFC 4253 / `mlkem768x25519-sha256`
`KEXINIT` parsing and negotiation, exchange hash `H` transcript framing, OpenSSH `ssh-ed25519`
public key and signature blob round trips, KDF expansion, RFC 4252 user-authentication request
decoding and bounded retry state transitions, and constant-time secrecy enforcement.
-/

set_option experimental.vcgen true

namespace Millipede.Tests.SshKexAuth

open Millipede Millipede.Lib Millipede.Examples.Ssh.KexAuth

/-! ## Helper builders for pure wire vectors -/

@[expose]
public def bytesOf (s : String) : List UInt8 :=
  s.toList.map (fun c => UInt8.ofNat c.toNat)

@[expose]
public def natsOf (s : String) : List Nat :=
  (bytesOf s).map UInt8.toNat

@[expose]
public def sshStrBytes (s : String) : List UInt8 :=
  encodeBE 4 (bytesOf s).length ++ bytesOf s

@[expose]
public def makeKexInitBytes (cookie : List UInt8)
    (kex hk encC encS macC macS compC compS langC langS : String) (firstFollows : Bool) :
    List UInt8 :=
  [msgKexInit] ++ cookie ++ sshStrBytes kex ++ sshStrBytes hk ++ sshStrBytes encC ++
    sshStrBytes encS ++
    sshStrBytes macC ++
    sshStrBytes macS ++
    sshStrBytes compC ++
    sshStrBytes compS ++
    sshStrBytes langC ++
    sshStrBytes langS ++
    [if firstFollows then 1 else 0] ++
    [0, 0, 0, 0]

@[expose]
public def makeUserAuthReq (method : String) (user service : String) (tail : List UInt8) :
    List UInt8 :=
  [msgUserAuthReq] ++ sshStrBytes user ++ sshStrBytes service ++ sshStrBytes method ++ tail

/-! ## RFC 4253 KEXINIT negotiation specification tests -/

def clientLists : String × String × String × String × String :=
  ("mlkem768x25519-sha256,curve25519-sha256", "ssh-ed25519,mldsa65",
    "chacha20-poly1305@openssh.com,aes256-gcm@openssh.com,aes256-ctr",
    "hmac-sha2-256-etm@openssh.com,hmac-sha2-256", "none,zlib@openssh.com")

def serverListsFallback : String × String × String × String × String :=
  ("curve25519-sha256", "mldsa65,ssh-ed25519", "aes256-ctr,aes256-gcm@openssh.com", "hmac-sha2-256",
    "zlib@openssh.com,none")

def kexInitViewOf (pkt : List UInt8) (kex hk ec es mc ms cc cs : String) (firstFollows : Bool) :
    KexInitView :=
  let o0 := 17
  let l0 := (bytesOf kex).length
  let o1 := o0 + 4 + l0 + 4
  let l1 := (bytesOf hk).length
  let o2 := o1 + l1 + 4
  let l2 := (bytesOf ec).length
  let o3 := o2 + l2 + 4
  let l3 := (bytesOf es).length
  let o4 := o3 + l3 + 4
  let l4 := (bytesOf mc).length
  let o5 := o4 + l4 + 4
  let l5 := (bytesOf ms).length
  let o6 := o5 + l5 + 4
  let l6 := (bytesOf cc).length
  let o7 := o6 + l6 + 4
  let l7 := (bytesOf cs).length
  let _ := pkt.length
  ⟨⟨o0 + 4, l0⟩, ⟨o1, l1⟩, ⟨o2, l2⟩, ⟨o3, l3⟩,
    ⟨o4, l4⟩, ⟨o5, l5⟩, ⟨o6, l6⟩, ⟨o7, l7⟩, firstFollows⟩

-- RFC 4253 §7.1: client preference selects `mlkem768x25519-sha256`, `ssh-ed25519`,
-- `chacha20-poly1305@openssh.com` with `implicit` MAC, and `none` compression.
example :
    Spec.pickKexSpec (bytesOf "mlkem768x25519-sha256,curve25519-sha256")
        (bytesOf "curve25519-sha256,mlkem768x25519-sha256") =
      some .mlkem768x25519 := by
  decide

example :
    Spec.pickHkSpec (bytesOf "ssh-ed25519,mldsa65") (bytesOf "mldsa65,ssh-ed25519") =
      some .sshEd25519 := by
  decide

example :
    Spec.pickHkSpec (bytesOf "mldsa65,ssh-ed25519") (bytesOf "ssh-ed25519,mldsa65") =
      some .mldsa65 := by
  decide

-- AEAD cipher yields `.implicit` MAC even when MAC lists have no explicit overlap.
example :
    Spec.suites (bytesOf "chacha20-poly1305@openssh.com,aes256-ctr")
        (bytesOf "aes256-ctr,chacha20-poly1305@openssh.com")
        (bytesOf "hmac-sha2-256-etm@openssh.com") (bytesOf "none") (bytesOf "none,zlib@openssh.com")
        (bytesOf "zlib@openssh.com,none") =
      some ⟨.chacha20Poly1305, .implicit, .none⟩ := by
  rfl

-- Fallback to `aes256-ctr` selects `hmac-sha2-256` and `zlib@openssh.com` when client lists them.
example :
    Spec.suites (bytesOf "aes256-ctr") (bytesOf "aes256-gcm@openssh.com,aes256-ctr")
        (bytesOf "hmac-sha2-256-etm@openssh.com,hmac-sha2-256") (bytesOf "hmac-sha2-256")
        (bytesOf "zlib@openssh.com") (bytesOf "none,zlib@openssh.com") =
      some ⟨.aes256Ctr, .hmacSha256, .zlibOpenssh⟩ := by
  rfl

-- Non-AEAD cipher with disjoint MAC lists fails negotiation (`none`).
example :
    Spec.suites (bytesOf "aes256-ctr") (bytesOf "aes256-ctr")
        (bytesOf "hmac-sha2-256-etm@openssh.com") (bytesOf "hmac-sha2-256") (bytesOf "none")
        (bytesOf "none") =
      none := by
  decide

-- Substring trap: `"curve25519-sha256-extra"` is not treated as `"curve25519-sha256"`.
example :
    Spec.hasTokAt (bytesOf "curve25519-sha256-extra,curve25519-sha256") (Spec.kexTok .curve25519)
        0 =
      false := by
  decide

example :
    Spec.hasTokAt (bytesOf "curve25519-sha256-extra,curve25519-sha256") (Spec.kexTok .curve25519)
        24 =
      true := by
  decide

example :
    Spec.pickKexSpec (bytesOf "curve25519-sha256-extra") (bytesOf "curve25519-sha256") = none := by
  decide

-- Full packet `Spec.kex` with `firstFollows = true` verifies `guessOk = true` vs `false`.
def sampleCookie : List UInt8 :=
  List.replicate 16 0x42

def cPktHybrid : List UInt8 :=
  makeKexInitBytes sampleCookie "mlkem768x25519-sha256,curve25519-sha256" "ssh-ed25519,mldsa65"
    "chacha20-poly1305@openssh.com,aes256-ctr" "aes256-gcm@openssh.com"
    "hmac-sha2-256-etm@openssh.com" "hmac-sha2-256" "none,zlib@openssh.com" "none" "" "" true

def sPktHybridMatch : List UInt8 :=
  makeKexInitBytes sampleCookie "mlkem768x25519-sha256,curve25519-sha256" "ssh-ed25519,mldsa65"
    "chacha20-poly1305@openssh.com" "aes256-gcm@openssh.com" "hmac-sha2-256" "hmac-sha2-256" "none"
    "none" "" "" false

def sPktHybridMismatch : List UInt8 :=
  makeKexInitBytes sampleCookie "curve25519-sha256,mlkem768x25519-sha256" "ssh-ed25519,mldsa65"
    "chacha20-poly1305@openssh.com" "aes256-gcm@openssh.com" "hmac-sha2-256" "hmac-sha2-256" "none"
    "none" "" "" false

def cvHybrid : KexInitView :=
  kexInitViewOf cPktHybrid "mlkem768x25519-sha256,curve25519-sha256" "ssh-ed25519,mldsa65"
    "chacha20-poly1305@openssh.com,aes256-ctr" "aes256-gcm@openssh.com"
    "hmac-sha2-256-etm@openssh.com" "hmac-sha2-256" "none,zlib@openssh.com" "none" true

def svHybridMatch : KexInitView :=
  kexInitViewOf sPktHybridMatch "mlkem768x25519-sha256,curve25519-sha256" "ssh-ed25519,mldsa65"
    "chacha20-poly1305@openssh.com" "aes256-gcm@openssh.com" "hmac-sha2-256" "hmac-sha2-256" "none"
    "none" false

example :
    Spec.kex cPktHybrid sPktHybridMatch cvHybrid svHybridMatch =
      some
        ⟨.mlkem768x25519, .sshEd25519, ⟨.chacha20Poly1305, .implicit, .none⟩,
          ⟨.aes256Gcm, .implicit, .none⟩, true⟩ := by
  rfl

example :
    Spec.kex cPktHybrid sPktHybridMismatch cvHybrid svHybridMatch =
      some
        ⟨.mlkem768x25519, .sshEd25519, ⟨.chacha20Poly1305, .implicit, .none⟩,
          ⟨.aes256Gcm, .implicit, .none⟩, false⟩ := by
  rfl

-- Instantiation of determinism and client-first preference theorems.
example :
    Spec.pick2 (bytesOf "mlkem768x25519-sha256,curve25519-sha256")
        (bytesOf "curve25519-sha256,mlkem768x25519-sha256") (Spec.kexTok .mlkem768x25519)
        (Spec.kexTok .curve25519) =
      some true := by
  rw [Spec.pick2_eq_pick3]
  decide

/-! ## Transcript framing, OpenSSH ssh-ed25519 blobs, and KDF specs -/

-- Hybrid `mlkem768x25519-sha256` frames `K` as an SSH string (`u32 || rawK`), preserving high bit.
example :
    Spec.exchangeTranscript .mlkem768x25519 [1] [2] [3] [4] [5] [6] [7] [0x80, 0x01] =
      [0, 0, 0, 1, 1, 0, 0, 0, 1, 2, 0, 0, 0, 1, 3, 0, 0, 0, 1, 4, 0, 0, 0, 1, 5, 0, 0, 0, 1, 6, 0,
        0, 0, 1, 7, 0, 0, 0, 2, 0x80, 0x01] := by
  decide

-- Classic `curve25519-sha256` encodes `K` as `mpint`, prepending `0x00` when MSB is set.
example : Spec.sshMpint [0x80, 0x01] = [0, 0, 0, 3, 0, 0x80, 0x01] := by decide

example : Spec.sshMpint [0, 0, 0x7f, 0x01] = [0, 0, 0, 2, 0x7f, 0x01] := by decide

example : Spec.sshMpint [0, 0, 0] = [0, 0, 0, 0] := by decide

-- Transcript length theorem holds for 64-byte hybrid shared secret (`32 + 32`).
example (vc vs ic is ks qc qs : List Nat) (rawK : List Nat) :
    (Spec.exchangeTranscript .mlkem768x25519 vc vs ic is ks qc qs rawK).length =
      32 + vc.length + vs.length + ic.length + is.length + ks.length + qc.length + qs.length +
        rawK.length :=
  Spec.exchangeTranscript_mlkem_length vc vs ic is ks qc qs rawK

def samplePub32 : List Nat :=
  List.range 32

def sampleSig64 : List Nat :=
  List.range 64

example : Spec.parseEd25519Blob 32 (Spec.encodeEd25519Blob samplePub32) = some samplePub32 :=
  Spec.parseEd25519Blob_encode (by decide)

example : Spec.parseEd25519Blob 64 (Spec.encodeEd25519Blob sampleSig64) = some sampleSig64 :=
  Spec.parseEd25519Blob_encode (by decide)

-- Wrong payload length or corrupted tag in `ssh-ed25519` blob is rejected.
example : Spec.parseEd25519Blob 64 (Spec.encodeEd25519Blob samplePub32) = none := by decide

example : Spec.parseEd25519Blob 32 ((Spec.encodeEd25519Blob samplePub32).set 4 0x78) = none := by
  decide

-- Multi-block key derivation concatenates hash outputs and truncates to `needed` bytes.
example :
    Spec.deriveKey (fun x => [x.length, 0x55]) [1, 2] [3, 4] 65 [9] 4 = [6, 0x55, 6, 0x55] := by
  decide

/-! ## RFC 4252 UserAuth wire rejection and Millipede contract tests -/

example :
    Spec.UserAuthReqOk (makeUserAuthReq "none" "alice" "ssh-connection" [])
      ⟨.none, ⟨5, 5⟩, ⟨14, 14⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, false⟩ := by
  simp only [Spec.UserAuthReqOk, makeUserAuthReq, sshStrBytes, bytesOf, encodeBE, msgUserAuthReq,
    Spec.OkSpan, Spec.SpanOk, Spec.sliceSpan, Spec.methodTok, maxListBytes, maxSecretBytes]
  decide

-- Password request with `change_password = true` is rejected by `Spec.UserAuthReqOk`.
example :
    ¬Spec.UserAuthReqOk
        (makeUserAuthReq "password" "alice" "ssh-connection" ([1] ++ sshStrBytes "pw"))
        ⟨.password, ⟨5, 5⟩, ⟨14, 14⟩, ⟨0, 0⟩, ⟨41, 2⟩, ⟨0, 0⟩, true⟩ := by
  simp only [Spec.UserAuthReqOk, makeUserAuthReq, sshStrBytes, bytesOf, encodeBE, msgUserAuthReq,
    Spec.OkSpan, Spec.SpanOk, Spec.sliceSpan, Spec.methodTok, maxListBytes, maxSecretBytes]
  decide

example : Spec.UserAuthWf ⟨.ready, 0, 2, false⟩ := by
  simp only [Spec.UserAuthWf]
  decide

example : Spec.UserAuthWf ⟨.pkOk, 1, 2, false⟩ := by
  simp only [Spec.UserAuthWf]
  decide

example : Spec.UserAuthWf ⟨.succeeded, 1, 2, true⟩ := by
  simp only [Spec.UserAuthWf]
  decide

example : Spec.UserAuthWf ⟨.failed, 2, 2, false⟩ := by
  simp only [Spec.UserAuthWf]
  decide

example : ¬Spec.UserAuthWf ⟨.ready, 2, 2, false⟩ := by
  simp only [Spec.UserAuthWf]
  decide

-- Safe goals of the exported Millipede protocol entry points.
#check (putU32.safe : putU32.SafeGoal)

#check (putSshStr.safe : putSshStr.SafeGoal)

#check (buildHybridKexTranscript.safe : buildHybridKexTranscript.SafeGoal)

#check (encodeUserAuthPassword.safe : encodeUserAuthPassword.SafeGoal)

#check (ctEqBytes.safe : ctEqBytes.SafeGoal)

#check (releaseAuthMatch.safe : releaseAuthMatch.SafeGoal)

#check (encodeUserAuthFailure.safe : encodeUserAuthFailure.SafeGoal)

#check (encodeUserAuthSuccess.safe : encodeUserAuthSuccess.SafeGoal)

#check (readU32At.safe : readU32At.SafeGoal)

#check (takeSshSpan.safe : takeSshSpan.SafeGoal)

#check (parseEd25519Blob.safe : parseEd25519Blob.SafeGoal)

#check (parseKexInit.safe : parseKexInit.SafeGoal)

#check (negotiateKex.safe : negotiateKex.SafeGoal)

#check (parseUserAuthReq.safe : parseUserAuthReq.SafeGoal)

#check (stepUserAuth.safe : stepUserAuth.SafeGoal)

-- Verified state-machine composition: invariants hold across sequential `stepUserAuth` calls,
-- and terminal `.succeeded` / `.failed` phases stay locked regardless of later inputs.
set_option mp.autoProve false in
mp def userAuthWfStep ensures Spec.UserAuthWf result : UserAuthState := do
  let mut st : UserAuthState := ⟨.ready, 0, 2, false⟩
  let _ := stepUserAuth (&mut st) .none false true
  let _ := stepUserAuth (&mut st) .publickey true true
  let _ := stepUserAuth (&mut st) .password false false
  return st

mp prove userAuthWfStep by
  mp_vcgen
  all_goals try mp_split_hyps
  all_goals
    simp only [userAuthWfStep.Pre, userAuthWfStep.Post, stepUserAuth.Pre, stepUserAuth.Post,
      Spec.UserAuthWf, UInt64.toNat_ofNat] at *
  all_goals try mp_split_hyps
  all_goals try decide
  all_goals try omega
  all_goals try simp_all

set_option mp.autoProve false in
mp def userAuthLockedOk (st : &mut UserAuthState) requires
  Spec.UserAuthWf st ∧ 0 < st.maxAttempts ∧ st.phase = .succeeded ensures
  st' = st ∧ result = .succeeded : AuthPhase := do
  return stepUserAuth (&mut st) .password false false

mp prove userAuthLockedOk by
  mp_vcgen
  all_goals
    simp only [userAuthLockedOk.Pre, userAuthLockedOk.Post, stepUserAuth.Pre,
      stepUserAuth.Post] at *
  all_goals try simp_all

set_option mp.autoProve false in
mp def userAuthLockedFailed (st : &mut UserAuthState)
    requires Spec.UserAuthWf st ∧ 0 < st.maxAttempts ∧ st.phase = .failed
    ensures st' = st ∧ result = .failed : AuthPhase := do
  return stepUserAuth (&mut st) .publickey false true

mp prove userAuthLockedFailed by
  mp_vcgen
  all_goals
    simp only [userAuthLockedFailed.Pre, userAuthLockedFailed.Post, stepUserAuth.Pre,
      stepUserAuth.Post] at *
  all_goals try simp_all

-- Verified constant-time secret comparison and explicit 1-bit release.
set_option mp.autoProve false in
mp def secretPasswordCheck (expected supplied : &[Secret UInt8]) requires
  expected.len ≤ maxListBytes ensures result = (expected.toList = supplied.toList) : Bool := do
  let matchBit := ctEqBytes expected supplied
  return releaseAuthMatch matchBit

mp prove secretPasswordCheck by
  mp_vcgen
  all_goals
    have _ := expected.bounded
    have _ := supplied.bounded
    have _ : sizeMax = 4294967295 := by decide
    simp only [secretPasswordCheck.Pre, secretPasswordCheck.Post, ctEqBytes.Pre, ctEqBytes.Post,
      releaseAuthMatch.Pre, releaseAuthMatch.Post, Slice.len] at *
  all_goals try exact h_pre
  all_goals simp_all

-- Verified `parseKexInit` and `negotiateKex` contracts on packet and view inputs.
set_option mp.autoProve false in
mp def checkParseKexInit (pkt : &[UInt8])
    ensures (result = true → ∃ v, Spec.KexInitOk pkt.len v) : Bool := do
  match parseKexInit pkt with
  | err _ =>
    return false
  | ok _ =>
    return true

mp prove checkParseKexInit by
  mp_vcgen
  all_goals
    have _ := pkt.bounded
    have _ : sizeMax = 4294967295 := by decide
    simp only [checkParseKexInit.Pre, checkParseKexInit.Post, parseKexInit.Pre, parseKexInit.Post,
      Slice.len, ↓reduceIte, and_self] at *
  all_goals try omega
  all_goals try simp_all
  all_goals try exact ⟨_, by assumption⟩

-- Instantiation of KEX negotiation determinism across parsed packet views.
example (cPkt sPkt : List UInt8) (cv sv : KexInitView) (a b : NegotiatedKex)
    (ha : Spec.kex cPkt sPkt cv sv = some a) (hb : Spec.kex cPkt sPkt cv sv = some b) : a = b :=
  Spec.kex_det ha hb

-- Verified `encodeUserAuthSuccess` / `encodeUserAuthFailure` writer dispatch.
set_option mp.autoProve false in
mp def encodeAuthOutcome (cont : &[UInt8]) (accepted : Bool) (w : &mut Writer UInt8) requires
  w.pos + 6 + cont.len ≤ w.end ensures
  w'.written =
    w.written ++
      (if accepted then [52] else [51] ++ Spec.sshStr (cont.toList.map UInt8.toNat) ++ [0]) :
  Unit := do
  if accepted then
    encodeUserAuthSuccess (&mut w)
  else
    encodeUserAuthFailure cont false (&mut w)

mp prove encodeAuthOutcome by
  mp_vcgen
  all_goals
    have _ := cont.bounded
    have _ := w_data.bounded
    have _ : sizeMax = 4294967295 := by decide
    simp only [encodeAuthOutcome.Pre, encodeAuthOutcome.Post, encodeUserAuthSuccess.Pre,
      encodeUserAuthSuccess.Post, encodeUserAuthFailure.Pre, encodeUserAuthFailure.Post, Window.pos,
      Window.end, Slice.len, Slice.toList_toVector, ↓reduceIte, and_self] at *
  all_goals try omega
  all_goals try simp_all
  all_goals try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]

-- Verified `parseUserAuthReq` -> `stepUserAuth` protocol composition.
set_option mp.autoProve false in
mp def stepUserAuthFromReq (pkt : &[UInt8]) (st : &mut UserAuthState) (verified : Bool) requires
  Spec.UserAuthWf st ∧ 0 < st.maxAttempts ensures
  Spec.UserAuthWf st' ∧ st'.maxAttempts = st.maxAttempts : Result Unit AuthPhase := do
  match parseUserAuthReq pkt with
  | err _ =>
    return err ()
  | ok v =>
    return ok (stepUserAuth (&mut st) v.method false verified)

mp prove stepUserAuthFromReq by
  mp_vcgen
  all_goals
    have _ := pkt.bounded
    have _ : sizeMax = 4294967295 := by decide
    simp only [stepUserAuthFromReq.Pre, stepUserAuthFromReq.Post, parseUserAuthReq.Pre,
      parseUserAuthReq.Post, stepUserAuth.Pre, stepUserAuth.Post, ↓reduceIte, and_self] at *
  all_goals try omega
  all_goals try simp_all

-- Verified `parseEd25519Blob` followed by transcript builder checks framing composition.
set_option mp.autoProve false in
mp def frameSignedKexTranscript (vc vs ic is ks qc qs : &[UInt8]) (rawK : &[Secret UInt8])
  (sigBlob : &[UInt8]) (w : &mut Writer (Secret UInt8)) requires
  w.pos + 32 + vc.len + vs.len + ic.len + is.len + ks.len + qc.len + qs.len + rawK.len ≤
    w.end ensures
  (result = true → Spec.SpanOk sigBlob.len ⟨19, 64⟩) : Bool := do
  match parseEd25519Blob sigBlob 64 with
  | err _ =>
    return false
  | ok sp =>
    buildHybridKexTranscript vc vs ic is ks qc qs rawK (&mut w)
    return sp.len == 64

mp prove frameSignedKexTranscript by
  mp_vcgen
  all_goals
    have _ := vc.bounded
    have _ := vs.bounded
    have _ := ic.bounded
    have _ := is.bounded
    have _ := ks.bounded
    have _ := qc.bounded
    have _ := qs.bounded
    have _ := rawK.bounded
    have _ := sigBlob.bounded
    have _ := w_data.bounded
    have _ : sizeMax = 4294967295 := by decide
    simp only [frameSignedKexTranscript.Pre, frameSignedKexTranscript.Post, parseEd25519Blob.Pre,
      parseEd25519Blob.Post, buildHybridKexTranscript.Pre, buildHybridKexTranscript.Post,
      Window.pos, Window.end, Slice.len, Slice.toList_toVector, ↓reduceIte, and_self] at *
  all_goals try omega
  all_goals try simp_all
  all_goals try grind only [Slice.bounded, Window.inside, sizeMax]

/-! ## `strict-kex`, `first_kex_packet_follows`, and canonical `KEXINIT` tests -/

example :
    Spec.negotiateStrictKex
        (bytesOf "mlkem768x25519-sha256,kex-strict-c-v00@openssh.com")
        (bytesOf "mlkem768x25519-sha256,kex-strict-s-v00@openssh.com") = true := by
  decide +kernel

example :
    Spec.negotiateStrictKex
        (bytesOf "mlkem768x25519-sha256")
        (bytesOf "mlkem768x25519-sha256,kex-strict-s-v00@openssh.com") = false := by
  decide +kernel

example :
    Spec.strictKexAllowsPreNewKeys true 2 = false ∧
      Spec.strictKexAllowsPreNewKeys true 4 = false ∧
      Spec.strictKexAllowsPreNewKeys true msgKexInit = true ∧
      Spec.strictKexResetSeq true 42 = 0 ∧
      Spec.firstKexFollowsMisguessSkip true false = true := by
  decide +kernel

private def sampleKexInitSpec : Spec.KexInitSpec :=
  ⟨List.replicate 16 0x11,
    bytesOf "mlkem768x25519-sha256,kex-strict-c-v00@openssh.com",
    bytesOf "ssh-ed25519",
    bytesOf "chacha20-poly1305@openssh.com",
    bytesOf "chacha20-poly1305@openssh.com",
    bytesOf "implicit",
    bytesOf "implicit",
    bytesOf "none",
    bytesOf "none",
    [],
    [],
    true⟩

example : Spec.parseKexInitSpec (Spec.encodeKexInitSpec sampleKexInitSpec) = some sampleKexInitSpec := by
  apply Spec.parseKexInitSpec_encodeKexInitSpec
  constructor <;> decide

example : Spec.parseKexInitSpec (Spec.encodeKexInitSpec sampleKexInitSpec) = some sampleKexInitSpec := by
  apply Spec.parseKexInitSpec_encodeKexInitSpec
  constructor <;> decide

example :
    Spec.parseKexInitSpec (Spec.encodeKexInitSpec sampleKexInitSpec ++ [0]) ≠ some sampleKexInitSpec := by
  intro h
  have h1 : Spec.parseKexInitSpec (Spec.encodeKexInitSpec sampleKexInitSpec) = some sampleKexInitSpec := by
    apply Spec.parseKexInitSpec_encodeKexInitSpec
    constructor <;> decide
  exact List.cons_ne_nil _ _ (Spec.parseKexInitSpec_no_trailing h1 h)

example : Spec.parseKexInitSpec [] = none ∧ Spec.parseKexInitSpec [msgKexInit] = none := by
  decide

/-! ## Negative constant-time secrecy tests (`#guard_msgs`) -/

/--
error: `Millipede.Tests.SshKexAuth.ctBadBranch` is checked in constant-time mode,
but the condition of an `if` has the label `Secrecy.secret`, so its time would depend on a secret
-/
#guard_msgs (whitespace := lax) in
set_option mp.constantTime true in
public mp def ctBadBranch (k : Secret UInt8) : Secret UInt8 := if k == 0 then 1 else 2

/--
error: in `Millipede.Tests.SshKexAuth.ctBadLeak`, the value of the body has the label
`Secrecy.secret`, which does not flow to `Secrecy.public`
-/
#guard_msgs (whitespace := lax) in
public mp def ctBadLeak (k : Secret UInt64) : UInt64 := k

/--
error: `Millipede.Tests.SshKexAuth.ctBadSliceBound` is checked in constant-time mode,
but a bound of a slice has the label `Secrecy.secret`, so its time would depend on a secret
-/
#guard_msgs (whitespace := lax) in
set_option mp.constantTime true in
public mp def ctBadSliceBound (a : &[Secret UInt8]) (n : Secret usize) requires n ≤ a.len :
  Secret UInt64 := do
  let s := &a[0...<n]
  s.len.toUInt64

end Millipede.Tests.SshKexAuth

mp unit
