module

public import Millipede.Examples.Wg.WgNoise
public import Millipede.Lib.Crypto.AeadProof
public import Millipede.Lib.Codec

/-!
# WireGuard's cookies

A responder under load answers a handshake message with a cookie reply instead of doing the work of
the handshake, and asks for the cookie back in the second MAC of the next message, so that only a
sender that can receive at its address makes the responder compute. This module holds the
cryptography of that exchange, in constant-time mode. A cookie is the MAC of the sender's address
under a secret that the responder changes every two minutes, `makeCookie`. A cookie reply carries it
sealed with XChaCha20-Poly1305 under `cookieKey`, the hash of the label `cookie--` and the
responder's public key, with the first MAC of the message it answers as additional data, so only
the sender of that message can open it, which `sealCookie` and `openCookie` do. `mac2Of` computes
the second MAC of a message from a cookie, and `mac1Ok` and `mac2Ok` check the two MACs of a
message received.

XChaCha20-Poly1305 is the AEAD of `Examples/Crypto/Aead.lean` under a key that HChaCha20 derives from the
key and the first 16 bytes of a nonce of 24, with the last 8 bytes of the nonce as the nonce of the
AEAD. `hchacha20` is built from the ChaCha20 state and rounds of `Examples/Crypto/CtA.lean`: the state of
the key, with the nonce's first 16 bytes where the block counter and the nonce go, after its twenty
rounds and without the final sum, gives its first and last four words as the subkey.

Nothing here is proved; the corpus `cookie` of `scripts/test-examples.sh` checks HChaCha20 and
XChaCha20-Poly1305 against the vectors of draft-irtf-cfrg-xchacha-03 and against Python's hashlib
with OpenSSL's ChaCha20-Poly1305, and the MACs against hashlib. `openCookie` releases the cookie it
opens, because the peer keeps it in its root between steps.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib Millipede.Lib.Crypto Millipede.Lib.Crypto.Aead
  Millipede.Lib.Crypto.Blake2s Millipede.Lib.Crypto.Ct

/-! ## XChaCha20-Poly1305 -/

/-- The pure specification of HChaCha20 (`draft-irtf-cfrg-xchacha-03`): the first and last
four words of the ChaCha20 state after 20 rounds (without the final addition), serialized in
little-endian order. -/
@[expose]
public def hchacha20Spec (key : List UInt8) (nonce : List UInt8) : List Nat :=
  let kw := Rfc8439.leWords (key.map UInt8.toNat)
  let c :=
    nonce[0]!.toNat + 256 * nonce[1]!.toNat + 65536 * nonce[2]!.toNat + 16777216 * nonce[3]!.toNat
  let nw := Rfc8439.leWords ((nonce.drop 4).take 12 |>.map UInt8.toNat)
  let st := Nat.repeat Rfc8439.doubleRound 10 (Rfc8439.stateOf kw c nw)
  Rfc8439.serialize [st[0]!, st[1]!, st[2]!, st[3]!, st[12]!, st[13]!, st[14]!, st[15]!]

/-- The 12-byte ChaCha20-Poly1305 nonce derived from a 24-byte XChaCha20 nonce: four zero bytes
followed by the last 8 bytes of `nonce`. -/
@[expose]
public def xaeadNonce (nonce : List UInt8) : List Nat :=
  [0, 0, 0, 0] ++ ((nonce.drop 16).take 8 |>.map UInt8.toNat)

/-- The pure specification of XChaCha20-Poly1305 encryption (`draft-irtf-cfrg-xchacha-03`). -/
@[expose]
public def xaeadSealSpec (key nonce aad pt : List UInt8) : List Nat :=
  Rfc8439.aeadSeal (hchacha20Spec key nonce) (xaeadNonce nonce) (aad.map UInt8.toNat)
    (pt.map UInt8.toNat)

/-- The pure specification of XChaCha20-Poly1305 decryption (`draft-irtf-cfrg-xchacha-03`). -/
@[expose]
public def xaeadOpenSpec (key nonce aad ct tag : List UInt8) : Option (List Nat) :=
  Rfc8439.aeadOpen (hchacha20Spec key nonce) (xaeadNonce nonce) (aad.map UInt8.toNat)
    (ct.map UInt8.toNat) (tag.map UInt8.toNat)

/-- Opening a sealed XChaCha20-Poly1305 ciphertext with the same key, 24-byte nonce, and AAD
recovers the plaintext. Proved by applying `Rfc8439.aeadOpen_aeadSeal` to the 32-byte HChaCha20
subkey and 12-byte derived nonce. -/
public theorem xaeadOpen_xaeadSeal (key nonce aad pt : List UInt8) (hnonce : nonce.length = 24) :
    Rfc8439.aeadOpen (hchacha20Spec key nonce) (xaeadNonce nonce) (aad.map UInt8.toNat)
        ((xaeadSealSpec key nonce aad pt).take pt.length)
        ((xaeadSealSpec key nonce aad pt).drop pt.length) =
      some (pt.map UInt8.toNat) := by
  have hklen : (hchacha20Spec key nonce).length = 32 := by simp [hchacha20Spec]
  have hnlen : (xaeadNonce nonce).length = 12 := by simp [xaeadNonce, hnonce]
  simpa [xaeadSealSpec] using
    Rfc8439.aeadOpen_aeadSeal (hchacha20Spec key nonce) (xaeadNonce nonce) (aad.map UInt8.toNat)
      (pt.map UInt8.toNat) hklen hnlen

-- The subkey of HChaCha20 of the key `key` and the first 16 bytes of `nonce` into `out`.
set_option mp.autoProve false in
public mp def hchacha20 (key : &Arr (Secret UInt8) 32) (nonce : &Arr UInt8 24)
  (out : &mut Arr (Secret UInt8) 32) ensures
  out'.toList.map UInt8.toNat = hchacha20Spec key.toList nonce.toList : Unit := do
  let mut kf : Arr (Secret LE4) 8 :=
    #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩,
      ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  aeadKey (&key) (&mut kf)
  let mut kw : Arr (Secret UInt64) 8 := .replicate _ 0
  keyWords (&kf) (&mut kw)
  let nf : Arr LE4 3 :=
    #v[⟨#v[nonce[4], nonce[5], nonce[6], nonce[7]]⟩, ⟨#v[nonce[8], nonce[9], nonce[10], nonce[11]]⟩,
      ⟨#v[nonce[12], nonce[13], nonce[14], nonce[15]]⟩]
  let mut nw : Arr UInt64 3 := #v[0, 0, 0]
  nonceWords (&nf) (&mut nw)
  let counter :=
    nonce[0].toUInt64 ||| (nonce[1].toUInt64 <<< 8) ||| (nonce[2].toUInt64 <<< 16) |||
      (nonce[3].toUInt64 <<< 24)
  let mut s : Arr (Secret UInt64) 16 := .replicate _ 0
  chachaState (&kw) counter (&nw) (&mut s)
  doubleRounds (&mut s)
  let words : Arr (Secret UInt64) 8 := #v[s[0], s[1], s[2], s[3], s[12], s[13], s[14], s[15]]
  putHash (&words) (&mut out)

-- The key of the AEAD and its nonce of 12 bytes for XChaCha20-Poly1305 under `key` and `nonce`:
-- the subkey of HChaCha20, and four zero bytes followed by the last 8 bytes of `nonce`.
set_option mp.autoProve false in
mp def xParams (key : &Arr (Secret UInt8) 32) (nonce : &Arr UInt8 24) (kf : &mut Arr (Secret LE4) 8)
  (nf : &mut Arr LE4 3) ensures
  Rfc8439.fieldBytes kf' = hchacha20Spec key.toList nonce.toList ∧
    Rfc8439.fieldBytes nf' = xaeadNonce nonce.toList :
  Unit := do
  let mut sub : Arr (Secret UInt8) 32 := .replicate _ 0
  hchacha20 (&key) (&nonce) (&mut sub)
  aeadKey (&sub) (&mut kf)
  nf :=
    #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[nonce[16], nonce[17], nonce[18], nonce[19]]⟩,
      ⟨#v[nonce[20], nonce[21], nonce[22], nonce[23]]⟩]

-- Seal `pt` with the additional data `aad` under `key` and the nonce of 24 bytes `nonce` into the
-- front of `out`, the ciphertext and its tag of 16 bytes: false when `out` has no room or an input
-- is too long.
set_option mp.autoProve false in
public mp def xaeadSeal (key : &Arr (Secret UInt8) 32) (nonce : &Arr UInt8 24) (aad : &[UInt8])
  (pt : &[Secret UInt8]) (out : &mut [UInt8]) ensures
  result = true →
    aad.len ≤ Aead.maxLen ∧
      pt.len ≤ Aead.maxLen ∧
      pt.len + 16 ≤ out.len ∧
      (out'.toList.take (pt.len + 16)).map UInt8.toNat =
        xaeadSealSpec key.toList nonce.toList aad.toList pt.toList :
  Bool := do
  let mut kf : Arr (Secret LE4) 8 :=
    #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩,
      ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  let mut nf : Arr LE4 3 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  if aad.len > Aead.maxLen || pt.len > Aead.maxLen || pt.len + 16 > out.len then
    return false
  xParams (&key) (&nonce) (&mut kf) (&mut nf)
  match aeadSeal (&kf) (&nf) aad pt out with
  | err _ =>
    return false
  | ok _ =>
    return true

-- Open `ct` with the tag `tag` and the additional data `aad` under `key` and the nonce of 24 bytes
-- `nonce` into the front of `out`: false, with `out` as it was, when the tag does not hold or a
-- length is wrong.
set_option mp.autoProve false in
public mp def xaeadOpen (key : &Arr (Secret UInt8) 32) (nonce : &Arr UInt8 24) (aad : &[UInt8])
  (ct : &[UInt8]) (tag : &[UInt8]) (out : &mut [Secret UInt8]) ensures
  (result = true ↔
      aad.len ≤ Aead.maxLen ∧
        ct.len ≤ Aead.maxLen ∧
        tag.len = 16 ∧
        ct.len ≤ out.len ∧
        (xaeadOpenSpec key.toList nonce.toList aad.toList ct.toList tag.toList).isSome) ∧
    (result = false → out'.toList = out.toList) ∧
    (result = true →
      ∃ pt,
        xaeadOpenSpec key.toList nonce.toList aad.toList ct.toList tag.toList = some pt ∧
          (out'.toList.take ct.len).map UInt8.toNat = pt) :
  Bool := do
  let mut kf : Arr (Secret LE4) 8 :=
    #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩,
      ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  let mut nf : Arr LE4 3 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  if aad.len > Aead.maxLen || ct.len > Aead.maxLen || tag.len != 16 || ct.len > out.len then
    return false
  xParams (&key) (&nonce) (&mut kf) (&mut nf)
  match aeadOpen (&kf) (&nf) aad ct tag out with
  | err _ =>
    return false
  | ok _ =>
    return true

/-! ## Cookies -/

/-- The pure specification of `cookieKey`: BLAKE2s of `"cookie--" ++ pub`. -/
@[expose]
public def cookieKeySpec (pub : List UInt8) : List Nat :=
  labelKeySpec ("cookie--".toList.map Char.toNat) pub

/-- The pure specification of `makeCookie`: BLAKE2s-MAC of the sender's IPv4 address and port
under `secret`. -/
@[expose]
public def makeCookieSpec (secret addr : List UInt8) : List Nat :=
  Rfc7693.mac (secret.map UInt8.toNat)
    ([addr[4]!, addr[5]!, addr[6]!, addr[7]!, addr[2]!, addr[3]!].map UInt8.toNat)

/-- The pure specification of `mac2Of`: 16-byte keyed BLAKE2s of `msg` under `cookie`. -/
@[expose]
public def mac2OfSpec (cookie msg : List UInt8) : List Nat :=
  Rfc7693.blake2s (cookie.map UInt8.toNat) (msg.map UInt8.toNat) 16

-- The key that seals the cookies of the peer whose public key is `pub`: the hash of the label
-- `cookie--` and the key.
set_option mp.autoProve false in
public mp def cookieKey (pub : &Arr UInt8 32) (out : &mut Arr UInt8 32) ensures
  out'.toList.map UInt8.toNat = cookieKeySpec pub.toList : Unit := do
  let lbl : Arr UInt8 8 := "cookie--"
  labelKey (&lbl) (&pub) (&mut out)

-- The cookie of the sender whose `sockaddr_in` is `addr` under the responder's changing secret
-- `secret`: the MAC of its IPv4 address followed by its port.
set_option mp.autoProve false in
public mp def makeCookie (secret : &Arr (Secret UInt8) 32) (addr : &Arr UInt8 16)
  (out : &mut Arr (Secret UInt8) 16) ensures
  out'.toList.map UInt8.toNat = makeCookieSpec secret.toList addr.toList : Unit := do
  let msg : Arr UInt8 6 := #v[addr[4], addr[5], addr[6], addr[7], addr[2], addr[3]]
  Blake2s.mac (&secret) (&msg[0...<6]) (&mut out)

-- Seal the cookie `cookie` under the cookie key `key` and the nonce `nonce`, with the first MAC
-- `mac1` of the message it answers as additional data, into `out`: false when it cannot be sealed.
set_option mp.autoProve false in
public mp def sealCookie (key : &Arr UInt8 32) (nonce : &Arr UInt8 24)
  (cookie : &Arr (Secret UInt8) 16) (mac1 : &Arr UInt8 16) (out : &mut Arr UInt8 32) ensures
  result = true →
    out'.toList.map UInt8.toNat = xaeadSealSpec key.toList nonce.toList mac1.toList cookie.toList :
  Bool := do
  return xaeadSeal (&key) (&nonce) (&mac1[0...<16]) (&cookie[0...<16]) (&mut out[0...<32])

-- Open the cookie reply `reply` of 64 bytes under the cookie key `key`, with the first MAC `mac1`
-- of the message it answers as additional data, into `cookie`: false, with `cookie` as it was,
-- when its length is wrong or its tag does not hold. The cookie is released, since the peer keeps
-- it between steps to send its MAC back, and the cookie is opened into a local array, which only a
-- function that releases may lend.
set_option mp.autoProve false in
public mp def openCookie (key : &Arr UInt8 32) (reply : &[UInt8]) (mac1 : &Arr UInt8 16)
  (cookie : &mut Arr UInt8 16) ensures
  (result = true ↔
      reply.len = cookieReplyLen ∧
        (xaeadOpenSpec key.toList (reply.toList.drop 8 |>.take 24) mac1.toList
            (reply.toList.drop 32 |>.take 16) (reply.toList.drop 48 |>.take 16)).isSome) ∧
    (result = false → cookie' = cookie) ∧
    (result = true →
      ∃ pt,
        xaeadOpenSpec key.toList (reply.toList.drop 8 |>.take 24) mac1.toList
              (reply.toList.drop 32 |>.take 16) (reply.toList.drop 48 |>.take 16) =
            some pt ∧
          cookie'.toList.map UInt8.toNat = pt) :
  Bool := do
  if reply.len != cookieReplyLen then
    return false
  let mut nonce : Arr UInt8 24 := .replicate _ 0
  for i in 0...<24
      invariant pref _ => ∀ j (h : j < 24), j < pref.length → nonce'[j] = reply.toList[8 + j]! do
    nonce[i] := reply[8 + i]
  let mut plain : Arr (Secret UInt8) 16 := .replicate _ 0
  if
      !xaeadOpen (&key) (&nonce) (&mac1[0...<16]) (&reply[32...<48]) (&reply[48...<64])
          (&mut plain[0...<16]) then
    return false
  let out := plain
  for i in 0...<16
      invariant pref _ => ∀ j (h : j < 16), j < pref.length → cookie'[j] = out[j] do
    cookie[i] := declassify out[i]
  return true

/-! ## The two MACs of a handshake message -/

-- The second MAC of the message `msg` under the cookie `cookie`: BLAKE2s of `msg` with the cookie
-- of 16 bytes as its key and 16 bytes of output, or zeros when `msg` is too long.
set_option mp.autoProve false in
public mp def mac2Of (cookie : &Arr UInt8 16) (msg : &[UInt8]) (out : &mut Arr UInt8 16) ensures
  msg.len ≤ Blake2s.maxLen → out'.toList.map UInt8.toNat = mac2OfSpec cookie.toList msg.toList :
  Unit := do
  out := .replicate 16 0
  match Blake2s.blake2s (&cookie[0...<16]) msg (&mut out[0...<16]) with
  | err _ =>
    return
  | ok _ =>
    return

-- Secret-keyed variant of `mac2Of` for responder cookie verification.
set_option mp.autoProve false in
public mp def mac2OfSecret (cookie : &Arr (Secret UInt8) 16) (msg : &[UInt8])
  (out : &mut Arr (Secret UInt8) 16) ensures
  msg.len ≤ Blake2s.maxLen → out'.toList.map UInt8.toNat = mac2OfSpec cookie.toList msg.toList :
  Unit := do
  out := .replicate 16 0
  match Blake2s.blake2s (&cookie[0...<16]) msg (&mut out[0...<16]) with
  | err _ =>
    return
  | ok _ =>
    return

-- Whether the 16 bytes of `msg` at `pos` are those of `m`, in constant time.
set_option mp.autoProve false in
mp def sameAt (m : &Arr UInt8 16) (msg : &[UInt8]) (pos : usize) requires pos + 16 ≤ msg.len ensures
  result = (m.toList = (msg.toList.drop pos).take 16) : Bool := do
  let eq := Codec.ctEqMask (&m[0...<16]) (&msg[pos...<pos + 16]) 16
  return eq == 1

-- Whether the first MAC of the handshake message `msg`, the 16 bytes before its last 16, is the
-- one under the key of the public key `pub` of the peer it is sent to.
set_option mp.autoProve false in
public mp def mac1Ok (pub : &Arr UInt8 32) (msg : &[UInt8]) ensures
  result =
    (32 ≤ msg.len ∧
      msg.len ≤ 256 ∧
      mac1Spec pub.toList (msg.toList.take (msg.len - 32)) =
        ((msg.toList.drop (msg.len - 32)).take 16).map UInt8.toNat) :
  Bool := do
  if msg.len < 32 || msg.len > 256 then
    return false
  let mut m : Arr UInt8 16 := .replicate _ 0
  mac1 (&pub) (&msg[0...<msg.len - 32]) (&mut m)
  return sameAt (&m) msg (msg.len - 32)

-- Whether the second MAC of the handshake message `msg`, its last 16 bytes, is the one under the
-- cookie `cookie`.
set_option mp.autoProve false in
public mp def mac2Ok (cookie : &Arr UInt8 16) (msg : &[UInt8]) ensures
  result =
    (32 ≤ msg.len ∧
      msg.len ≤ 256 ∧
      mac2OfSpec cookie.toList (msg.toList.take (msg.len - 16)) =
        ((msg.toList.drop (msg.len - 16)).take 16).map UInt8.toNat) :
  Bool := do
  if msg.len < 32 || msg.len > 256 then
    return false
  let mut m : Arr UInt8 16 := .replicate _ 0
  mac2Of (&cookie) (&msg[0...<msg.len - 16]) (&mut m)
  return sameAt (&m) msg (msg.len - 16)

-- Constant-time verification of `mac2` against a secret responder cookie; releases only the
-- 1-bit equality verdict.
set_option mp.autoProve false in
public mp def mac2OkSecret (cookie : &Arr (Secret UInt8) 16) (msg : &[UInt8]) ensures
  result =
    (32 ≤ msg.len ∧
      msg.len ≤ 256 ∧
      mac2OfSpec cookie.toList (msg.toList.take (msg.len - 16)) =
        ((msg.toList.drop (msg.len - 16)).take 16).map UInt8.toNat) :
  Bool := do
  if msg.len < 32 || msg.len > 256 then
    return false
  let mut m : Arr (Secret UInt8) 16 := .replicate _ 0
  mac2OfSecret (&cookie) (&msg[0...<msg.len - 16]) (&mut m)
  let eq := Codec.ctEqMask (&m[0...<16]) (&msg[msg.len - 16...<msg.len]) 16
  return declassify (eq == 1)

/-! ## Proofs -/

private theorem vector_toList_24 {α : Type} (v : Vector α 24) :
    v.toList =
      [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9], v[10], v[11], v[12], v[13],
        v[14], v[15], v[16], v[17], v[18], v[19], v[20], v[21], v[22], v[23]] := by
  apply List.ext_getElem (by simp)
  intro j hj1 _
  simp at hj1
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 |
    21 | 22 | 23 => rfl
  | _ + 24 => omega

private theorem hchacha_words (s : Vector UInt64 16) (st : List Nat) (hs : Ct.nats s = st) :
    Ct.nats #v[s[0], s[1], s[2], s[3], s[12], s[13], s[14], s[15]] =
      [st[0]!, st[1]!, st[2]!, st[3]!, st[12]!, st[13]!, st[14]!, st[15]!] := by
  subst hs
  have h (j : Nat) (hj : j < 16) : s[j].toNat = (Ct.nats s)[j]! := by
    rw [Ct.toNat_getElem s j hj, Rfc8439.word, List.getD_eq_getElem?_getD, getElem!_def]
    rfl
  simp only [Ct.nats, List.map_cons, List.map_nil, Vector.toList_mk]
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 12 (by omega),
    h 13 (by omega), h 14 (by omega), h 15 (by omega)]
  rfl

mp prove hchacha20 by
  mp_vcgen
  mp_case
    post =>
    simp only [hchacha20.Post, aeadKey.Post, keyWords.Post, nonceWords.Post, chachaState.Post,
      doubleRounds.Post, putHash.Post] at *
    have ⟨hkw_eq, hkw_w⟩ := Rfc8439.fields_words _ _ h_keyWords
    have ⟨hnw_eq, hnw_w⟩ := Rfc8439.fields_words _ _ h_nonceWords
    obtain ⟨_hd_w, hd_eq⟩ :=
      h_doubleRounds
        (by
          rw [h_chachaState]
          exact Rfc8439.words_stateOf hkw_w hnw_w _)
    have hfb_nf :
      Rfc8439.fieldBytes
          #v[⟨#v[nonce[4], nonce[5], nonce[6], nonce[7]]⟩,
            ⟨#v[nonce[8], nonce[9], nonce[10], nonce[11]]⟩,
            ⟨#v[nonce[12], nonce[13], nonce[14], nonce[15]]⟩] =
        List.map UInt8.toNat (List.take 12 (List.drop 4 nonce.toList)) := by
      simp [Rfc8439.fieldBytes, vector_toList_24 nonce]
    have hd_eq' := hd_eq
    rw [h_chachaState, hkw_eq, h_aeadKey, hnw_eq, hfb_nf, u64_lor_le4_val] at hd_eq'
    rw [h_putHash, hchacha20Spec]
    apply congrArg Rfc8439.serialize
    refine (hchacha_words _ _ hd_eq').trans ?_
    have h0 : nonce.toList[0]! = nonce[0] := by simp [getElem!_pos]
    have h1 : nonce.toList[1]! = nonce[1] := by simp [getElem!_pos]
    have h2 : nonce.toList[2]! = nonce[2] := by simp [getElem!_pos]
    have h3 : nonce.toList[3]! = nonce[3] := by simp [getElem!_pos]
    rw [h0, h1, h2, h3]
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    exfalso
    simp only [Scalar.toNat_u64, UInt64.reduceToNat] at *
    omega

mp prove xParams by
  mp_vcgen
  mp_case post =>
    simp only [xParams.Post, hchacha20.Post, aeadKey.Post, xaeadNonce] at *
    refine ⟨by rw [h_aeadKey, h_hchacha20], ?_⟩
    simp [Rfc8439.fieldBytes, vector_toList_24 nonce]
  all_goals try exact True.intro
  all_goals try omega

mp prove xaeadSeal by
  mp_vcgen
  all_goals try exact True.intro
  all_goals
    try (
        have := aad.bounded
        have := pt.bounded
        have := out.bounded
        simp only [sizeMax] at *
        omega)
  all_goals
    simp_all [xaeadSeal.Post, xParams.Post, Aead.aeadSeal.Post, xaeadSealSpec, Slice.len, sizeMax,
      List.map_take]
  all_goals try omega
  all_goals
    rcases h_aeadSeal with ⟨rfl, h_eq⟩
    exact h_eq

mp prove xaeadOpen by
  mp_vcgen
  all_goals try exact True.intro
  all_goals
    try (
        have := aad.bounded
        have := ct.bounded
        have := tag.bounded
        have := out.bounded
        simp only [sizeMax] at *
        omega)
  all_goals simp_all [xaeadOpen.Post, xParams.Post, Aead.aeadOpen.Post, xaeadOpenSpec, Slice.len]
  all_goals try omega
  all_goals
    try (
        refine ⟨⟨by omega, by omega, by omega, by omega⟩, ?_⟩
        refine ⟨_, rfl, ?_⟩
        simp_all [List.map_take]
        done)
  all_goals
    rcases h_aeadOpen.1 with h | h | h | h
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exact h

mp prove cookieKey by
  mp_vcgen
  all_goals try exact True.intro
  all_goals
    simp only [cookieKey.Post, cookieKeySpec, labelKeySpec, labelKey.Post] at *
    rw [h_labelKey]
    congr 2

mp prove makeCookie by
  mp_vcgen
  all_goals try exact True.intro
  all_goals try omega
  all_goals
    try (
        simp only [sizeMax]
        omega)
  all_goals
    try rw [if_pos (by decide)] at *
    simp_all [makeCookie.Post, makeCookieSpec, Blake2s.mac.Pre, Blake2s.mac.Post, Slice.len]

mp prove sealCookie by
  mp_vcgen
  all_goals try exact True.intro
  all_goals
    try (
        simp only [sizeMax]
        omega)
  all_goals
    try rw [if_pos (by decide)] at *
    simp_all [sealCookie.Post, xaeadSeal.Post, xaeadSealSpec, Slice.len, List.take_of_length_le]
  all_goals try omega

/-- Context of a 64-byte cookie reply opening attempt after copying the 24-byte nonce. This mixes
data and proof fields. -/
private structure OpenCookieCtx where
  /-- the responder cookie key -/
  key : Vector UInt8 32
  /-- the handshake MAC1 used as AAD -/
  mac1 : Vector UInt8 16
  /-- the incoming 64-byte cookie reply slice -/
  reply : Slice UInt8
  /-- the 24-byte nonce copied from bytes `[8, 32)` of `reply` -/
  nonce : Vector UInt8 24
  /-- the 16-byte output scratch slice -/
  xOut : Slice UInt8
  /-- the reply has the 64-byte cookie-reply wire length -/
  lenOk : reply.toList.length = cookieReplyLen
  /-- the nonce copy loop filled all 24 bytes from `reply[8..32)` -/
  nonceCopy :
    ∀ (j : Nat) (h : j < 24),
      j < (Range.mk (0 : Nat) 24).toList.length → nonce[j] = reply.toList[8 + j]!
  /-- the output scratch slice has length 16 -/
  outLen : xOut.toList.length = 16

/-- When `xaeadOpen` rejects a 64-byte cookie reply, `openCookie.Post` holds with `result = false`.
Proved by contradicting the `xaeadOpen` iff with the length bounds and `isSome` assumption. -/
private theorem openCookie_fail_step (ctx : OpenCookieCtx) {cookie : Vector UInt8 16} {ok : Bool}
    (hopen :
      ok = true ↔
        ctx.mac1.toList.length ≤ Aead.maxLen ∧
          (List.take (48 - 32) (List.drop 32 ctx.reply.toList)).length ≤ Aead.maxLen ∧
          (List.take (64 - 48) (List.drop 48 ctx.reply.toList)).length = 16 ∧
          (List.take (48 - 32) (List.drop 32 ctx.reply.toList)).length ≤ ctx.xOut.toList.length ∧
          (xaeadOpenSpec ctx.key.toList ctx.nonce.toList ctx.mac1.toList
                (List.take (48 - 32) (List.drop 32 ctx.reply.toList))
                (List.take (64 - 48) (List.drop 48 ctx.reply.toList))).isSome =
            true)
    (hthen : (!ok) = true) : openCookie.Post ctx.key ctx.reply ctx.mac1 cookie false cookie := by
  have hlen := ctx.lenOk
  simp only [cookieReplyLen] at hlen
  have hslen := ctx.outLen
  have hnv : ctx.nonce.toList = List.take 24 (List.drop 8 ctx.reply.toList) :=
    vec_toList_of_copy (by omega) fun j hj =>
      ctx.nonceCopy j hj (by simp [Range.toList, Counter.ofNat, hj])
  rw [hnv] at hopen
  refine
    ⟨⟨fun h => absurd h (by decide), fun ⟨_, hs⟩ => ?_⟩, fun _ => by trivial, fun h =>
      absurd h (by decide)⟩
  have hok :=
    hopen.mpr
      ⟨by simp [Aead.maxLen], by simp [hlen, Aead.maxLen], by simp [hlen], by simp [hlen, hslen], by
        simpa using hs⟩
  simp [hok] at hthen

/-- When `xaeadOpen` accepts a 64-byte cookie reply and the 16-byte plaintext is copied to
`cookie'`, `openCookie.Post` holds with `result = true`. Proved from the decrypted plaintext
equality and `Option.isSome_iff_exists`. -/
private theorem openCookie_ok_step (ctx : OpenCookieCtx) {cookie cookie' : Vector UInt8 16}
    {plain : Vector UInt8 ctx.xOut.len} (hcopy : cookie'.toList = plain.toList)
    (hdec :
      ∃ pt,
        xaeadOpenSpec ctx.key.toList ctx.nonce.toList ctx.mac1.toList
              (List.take (48 - 32) (List.drop 32 ctx.reply.toList))
              (List.take (64 - 48) (List.drop 48 ctx.reply.toList)) =
            some pt ∧
          List.map UInt8.toNat
              (List.take (List.take (48 - 32) (List.drop 32 ctx.reply.toList)).length
                plain.toList) =
            pt) :
    openCookie.Post ctx.key ctx.reply ctx.mac1 cookie true cookie' := by
  have hlen := ctx.lenOk
  simp only [cookieReplyLen] at hlen
  have hslen := ctx.outLen
  have hnv : ctx.nonce.toList = List.take 24 (List.drop 8 ctx.reply.toList) :=
    vec_toList_of_copy (by omega) fun j hj =>
      ctx.nonceCopy j hj (by simp [Range.toList, Counter.ofNat, hj])
  rw [hnv] at hdec
  obtain ⟨pt, hopen, hpt⟩ := hdec
  have hsome :
    (xaeadOpenSpec ctx.key.toList (List.take 24 (List.drop 8 ctx.reply.toList)) ctx.mac1.toList
          (List.take 16 (List.drop 32 ctx.reply.toList))
          (List.take 16 (List.drop 48 ctx.reply.toList))).isSome =
      true := by
    rw [hopen]
    rfl
  have hlen1 : (List.take (48 - 32) (List.drop 32 ctx.reply.toList)).length = 16 := by simp [hlen]
  refine
    ⟨⟨fun _ => ⟨hlen, hsome⟩, fun _ => by trivial⟩, fun h => absurd h (by decide), fun _ =>
      ⟨pt, hopen, ?_⟩⟩
  rw [hcopy]
  rw [hlen1,
    List.take_of_length_le
      (by
        simp [Slice.len] at hslen ⊢
        omega)] at hpt
  exact hpt

/-- Extends a byte-copy loop invariant across one step of `openCookie`. Proved by
`Vector.getElem_set` and `getElem!_pos`. -/
private theorem openCookie_copy_step {n off i : Nat} {v : Vector UInt8 n} {src : Slice UInt8}
    {pref : List Nat} (hi : i = pref.length ∧ i < n ∧ off + i < src.toList.length)
    (hinv : ∀ j (hj : j < n), j < pref.length → v[j] = src.toList[off + j]!) :
    ∀ j (hj : j < n),
      j < (pref ++ [i]).length →
        (v.set i
              (src.toVector[0 + (off + i)]'(by
                  simp only [Nat.zero_add, Slice.len]
                  exact hi.2.2))
              hi.2.1)[j] =
          src.toList[off + j]! := by
  intro j hj hjp
  simp only [List.length_append, List.length_singleton] at hjp
  rw [Vector.getElem_set]
  split
  · subst_vars
    rw [getElem!_pos src.toList (off + j) hi.2.2]
    simp only [Nat.zero_add, ← Slice.toList_toVector, Vector.getElem_toList]
  · exact hinv j hj (by omega)

/-- Closes the wrong-length rejection branch of `openCookie`. Proved by contradicting `hneq`. -/
private theorem openCookie_len_fail {key : Vector UInt8 32} {reply : Slice UInt8}
    {mac1 cookie : Vector UInt8 16} (hneq : reply.toList.length ≠ cookieReplyLen) :
    openCookie.Post key reply mac1 cookie false cookie := by
  simp only [openCookie.Post, Slice.len]
  exact
    ⟨⟨fun h => absurd h (by decide), fun ⟨hlen, _⟩ => absurd hlen hneq⟩, fun _ => trivial, fun h =>
      absurd h (by decide)⟩

/-- Extracts the 16-byte opened cookie list from the loop invariant and slice equality in
`openCookie`. Proved by `Vector.ext`. -/
private theorem openCookie_vec_eq {cookie' : Vector UInt8 16} {x : Slice UInt8}
    {v : Vector UInt8 16} (hinv : ∀ j (hj : j < 16), j < 16 → cookie'[j] = v[j])
    (haout : v.toList = x.toList) : cookie'.toList = x.toList :=
  (congrArg Vector.toList (Vector.ext fun j hj => hinv j hj hj)).trans haout

mp prove openCookie by
  mp_vcgen
  mp_case loop_entry =>
    all_goals try exact fun _ _ hjp => absurd hjp (by simp)
    all_goals simp_all
  mp_case loop_step =>
    obtain ⟨hpref, hi_lt⟩ := range_split_eq hsplit
    all_goals try omega
    all_goals try exact openCookie_copy_step ⟨hpref.symm, hi_lt, by omega⟩ hinv
    all_goals
      subst hpref
      simpa [List.length_append, List.length_singleton] using copy_loop_step hi_lt hinv
  mp_case loop_exit.i.else.then
    loop_exit.i.else.else =>
    simp only [xaeadOpen.Post, Slice.len, Vector.toList_mk, bne_iff_ne, ne_eq, Decidable.not_not,
      Nat.zero_add, Slice.toList_toVector, slice_view_eq, Vector.length_toList, ite_true,
      and_self] at *
    rename_i h_xmac h_xct h_xtag h_xout h_aout
    rw [h_xmac, h_xct, h_xtag] at h_xaeadOpen
    have hout : x.toList.length = 16 := by simp [h_xout]
    all_goals
      try
        exact
          openCookie_fail_step
            ⟨key, mac1, reply, nonce', x, ‹reply.toList.length = cookieReplyLen›, hinv, hout⟩
            h_xaeadOpen.1 h_then
    all_goals
      exact
        openCookie_ok_step
          ⟨key, mac1, reply, nonce', x, ‹reply.toList.length = cookieReplyLen›, ‹_›, hout⟩
          (openCookie_vec_eq (by simpa [Range.toList, Counter.ofNat] using hinv) h_aout)
          (by simpa [Slice.toList_ofVector] using h_xaeadOpen.2.2 (bool_not_bang h_else_2))
  mp_case loop_exit.i.else =>
    all_goals try exact fun _ _ _ => rfl
    all_goals try rw [if_pos (by decide)] at *
    all_goals
      try simp_all [Slice.len, Slice.toList_ofVector, Vector.length_toList, Vector.toList_mk]
    all_goals
      have := reply.bounded
      simp only [sizeMax, bne_iff_ne, ne_eq, Decidable.not_not] at *
      omega
  mp_case post.then => exact openCookie_len_fail (by simpa [Slice.len, bne_iff_ne] using h_then)
  all_goals try exact True.intro
  all_goals try have := reply.bounded
  all_goals
    try
      simp only [Nat.not_lt, bne_iff_ne, ne_eq, Decidable.not_not, Scalar.toNat, Scalar.bound, id,
        sizeMax] at *
  all_goals try omega
  all_goals try exact absurd (range_split_eq (n := 24) hsplit).2 (by omega)
  all_goals exact absurd (range_split_eq (n := 16) hsplit).2 (by omega)

mp prove mac2Of by
  mp_vcgen
  all_goals try exact True.intro
  all_goals
    try (
        have := msg.bounded
        simp only [sizeMax] at *
        omega)
  all_goals
    try rw [if_pos (by decide)] at *
    simp_all [mac2Of.Post, mac2OfSpec, Blake2s.blake2s.Post, Slice.len]
  all_goals
    try (
        intro hlen
        omega)

mp prove mac2OfSecret by
  mp_vcgen
  all_goals try exact True.intro
  all_goals
    try (
        have := msg.bounded
        simp only [sizeMax] at *
        omega)
  all_goals
    try rw [if_pos (by decide)] at *
    simp_all [mac2OfSecret.Post, mac2OfSpec, Blake2s.blake2s.Post, Slice.len]
  all_goals
    try (
        intro hlen
        omega)

mp prove sameAt by
  mp_vcgen
  mp_case obligation =>
    have := msg.bounded
    simp only [sameAt.Pre, Slice.len, Scalar.toNat, Scalar.bound, id, sizeMax] at *
    omega
  mp_case
    post =>
    all_goals
      try (
          have := msg.bounded
          simp only [sizeMax] at *
          omega)
    all_goals
      simp only [sameAt.Post, Codec.ctEqMask.Post, Nat.zero_add, Nat.add_sub_cancel_left, and_self,
        ↓reduceIte] at *
      rw [beq_iff_eq, ← UInt64.toNat_inj]
      simp only [UInt64.toNat_one, h_ctEqMask]
      by_cases hfull : pos = 0 ∧ 16 = msg.toList.length <;> simp_all [List.take_of_length_le]
  all_goals
    simp only [Nat.zero_add, Nat.add_sub_cancel_left, and_self, ↓reduceIte] at *
    by_cases hfull : pos = 0 ∧ 16 = msg.toList.length
    · simp_all [Codec.ctEqMask.Pre, Slice.len]
      omega
    · simp_all [Codec.ctEqMask.Pre, Slice.len]
      omega

mp prove mac1Ok by
  mp_vcgen
  all_goals try exact True.intro
  all_goals
    try (
        have := msg.bounded
        simp only [decide_eq_true_eq, Nat.not_lt, sizeMax] at *
        omega)
  all_goals
    simp only [decide_eq_true_eq, Nat.not_lt, true_and, ↓reduceIte, mac1Ok.Post, mac1.Pre,
      mac1.Post, sameAt.Pre, sameAt.Post, Slice.len, Nat.zero_add, Nat.sub_zero,
      List.drop_zero] at *
    try rw [if_neg (by omega)] at *
    simp_all
  all_goals try omega
  all_goals try rw [← map_toNat_eq_iff, List.map_take, List.map_drop, h_mac1]

mp prove mac2Ok by
  mp_vcgen
  all_goals try exact True.intro
  all_goals
    try (
        have := msg.bounded
        simp only [decide_eq_true_eq, Nat.not_lt, sizeMax] at *
        omega)
  all_goals
    simp only [decide_eq_true_eq, Nat.not_lt, true_and, ↓reduceIte, mac2Ok.Post, mac2Of.Post,
      sameAt.Pre, sameAt.Post, Slice.len, Nat.zero_add, Nat.sub_zero, List.drop_zero] at *
    try rw [if_neg (by omega)] at *
    simp_all
  all_goals try omega
  all_goals try rw [← map_toNat_eq_iff, List.map_take, List.map_drop, h_mac2Of (by omega)]

mp prove mac2OkSecret by
  mp_vcgen
  all_goals try exact True.intro
  all_goals
    try (
        have := msg.bounded
        simp only [decide_eq_true_eq, Nat.not_lt, sizeMax] at *
        omega)
  all_goals
    simp only [decide_eq_true_eq, Nat.not_lt, true_and, ↓reduceIte, mac2OkSecret.Post,
      mac2OfSecret.Post, Codec.ctEqMask.Pre, Codec.ctEqMask.Post, Slice.len, Nat.zero_add,
      Nat.sub_zero, List.drop_zero] at *
    try rw [if_neg (by omega)] at *
    try rw [if_neg (by omega)] at *
    try rw [show msg.toList.length - (msg.toList.length - 16) = 16 by omega] at *
    simp_all
  all_goals try omega
  all_goals
    rw [← UInt64.toNat_inj, UInt64.toNat_one, h_ctEqMask, ite_eq_left_iff]
    simp only [Nat.zero_ne_one, imp_false, Classical.not_not]
    rw [← map_toNat_eq_iff, List.map_take, List.map_drop, h_mac2OfSecret (by omega)]

end Millipede.Examples.Wg

mp unit
