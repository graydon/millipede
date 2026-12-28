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

open Millipede Millipede.Lib Millipede.Lib.Crypto Millipede.Lib.Crypto.Aead Millipede.Lib.Crypto.Blake2s
  Millipede.Lib.Crypto.Ct

/-! ## XChaCha20-Poly1305 -/

/-- The pure specification of HChaCha20 (`draft-irtf-cfrg-xchacha-03`): the first and last
four words of the ChaCha20 state after 20 rounds (without the final addition), serialized in
little-endian order. -/
@[expose] public def hchacha20Spec (key : List UInt8) (nonce : List UInt8) : List Nat :=
  let kw := Rfc8439.leWords (key.map UInt8.toNat)
  let c := nonce[0]!.toNat + 256 * nonce[1]!.toNat + 65536 * nonce[2]!.toNat +
    16777216 * nonce[3]!.toNat
  let nw := Rfc8439.leWords ((nonce.drop 4).take 12 |>.map UInt8.toNat)
  let st := Nat.repeat Rfc8439.doubleRound 10 (Rfc8439.stateOf kw c nw)
  Rfc8439.serialize [st[0]!, st[1]!, st[2]!, st[3]!, st[12]!, st[13]!, st[14]!, st[15]!]

/-- The 12-byte ChaCha20-Poly1305 nonce derived from a 24-byte XChaCha20 nonce: four zero bytes
followed by the last 8 bytes of `nonce`. -/
@[expose] public def xaeadNonce (nonce : List UInt8) : List Nat :=
  [0, 0, 0, 0] ++ ((nonce.drop 16).take 8 |>.map UInt8.toNat)

/-- The pure specification of XChaCha20-Poly1305 encryption (`draft-irtf-cfrg-xchacha-03`). -/
@[expose] public def xaeadSealSpec (key nonce aad pt : List UInt8) : List Nat :=
  Rfc8439.aeadSeal (hchacha20Spec key nonce) (xaeadNonce nonce)
    (aad.map UInt8.toNat) (pt.map UInt8.toNat)

/-- The pure specification of XChaCha20-Poly1305 decryption (`draft-irtf-cfrg-xchacha-03`). -/
@[expose] public def xaeadOpenSpec (key nonce aad ct tag : List UInt8) : Option (List Nat) :=
  Rfc8439.aeadOpen (hchacha20Spec key nonce) (xaeadNonce nonce)
    (aad.map UInt8.toNat) (ct.map UInt8.toNat) (tag.map UInt8.toNat)

private theorem leBytes_length (k n : Nat) : (Rfc8439.leBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [Rfc8439.leBytes, ih]

private theorem serialize_length (ws : List Nat) : (Rfc8439.serialize ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [Rfc8439.serialize] at *; omega

private theorem leBytes_bytes (k n : Nat) : ∀ b ∈ Rfc8439.leBytes k n, b < 256 := by
  induction k generalizing n with
  | zero => simp [Rfc8439.leBytes]
  | succ k ih =>
    intro b hb
    simp only [Rfc8439.leBytes, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact Nat.mod_lt _ (by omega)
    · exact ih _ b hb

private theorem serialize_bytes (ws : List Nat) : ∀ b ∈ Rfc8439.serialize ws, b < 256 := by
  induction ws with
  | nil => simp [Rfc8439.serialize]
  | cons w ws ih =>
    intro b hb
    simp only [Rfc8439.serialize, List.flatMap_cons, List.mem_append] at hb
    rcases hb with hb | hb
    · exact leBytes_bytes 4 w b hb
    · exact ih b hb

/-- Opening a sealed XChaCha20-Poly1305 ciphertext with the same key, 24-byte nonce, and AAD
recovers the plaintext. -/
public theorem xaeadOpen_xaeadSeal (key nonce aad pt : List UInt8)
    (hnonce : nonce.length = 24) :
    let sealed := xaeadSealSpec key nonce aad pt
    Rfc8439.aeadOpen (hchacha20Spec key nonce) (xaeadNonce nonce) (aad.map UInt8.toNat)
      (sealed.take pt.length) (sealed.drop pt.length) = some (pt.map UInt8.toNat) := by
  have hklen : (hchacha20Spec key nonce).length = 32 := by
    simp [hchacha20Spec]
  have hnlen : (xaeadNonce nonce).length = 12 := by
    simp [xaeadNonce, hnonce]
  simpa [xaeadSealSpec] using Rfc8439.aeadOpen_aeadSeal (hchacha20Spec key nonce) (xaeadNonce nonce)
    (aad.map UInt8.toNat) (pt.map UInt8.toNat) hklen hnlen

-- The subkey of HChaCha20 of the key `key` and the first 16 bytes of `nonce` into `out`.
set_option mp.autoProve false in
public mp def hchacha20 (key : &Arr (Secret UInt8) 32) (nonce : &Arr UInt8 24)
    (out : &mut Arr (Secret UInt8) 32)
    ensures out'.toList.map UInt8.toNat = hchacha20Spec key.toList nonce.toList : Unit := do
  let mut kf : Arr (Secret LE4) 8 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩,
    ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  aeadKey (&key) (&mut kf)
  let mut kw : Arr (Secret UInt64) 8 := .replicate _ 0
  keyWords (&kf) (&mut kw)
  let nf : Arr LE4 3 := #v[⟨#v[nonce[4], nonce[5], nonce[6], nonce[7]]⟩,
    ⟨#v[nonce[8], nonce[9], nonce[10], nonce[11]]⟩, ⟨#v[nonce[12], nonce[13], nonce[14], nonce[15]]⟩]
  let mut nw : Arr UInt64 3 := #v[0, 0, 0]
  nonceWords (&nf) (&mut nw)
  let counter := nonce[0].toUInt64 ||| (nonce[1].toUInt64 <<< 8) ||| (nonce[2].toUInt64 <<< 16) |||
    (nonce[3].toUInt64 <<< 24)
  let mut s : Arr (Secret UInt64) 16 := .replicate _ 0
  chachaState (&kw) counter (&nw) (&mut s)
  doubleRounds (&mut s)
  let words : Arr (Secret UInt64) 8 := #v[s[0], s[1], s[2], s[3], s[12], s[13], s[14], s[15]]
  putHash (&words) (&mut out)

-- The key of the AEAD and its nonce of 12 bytes for XChaCha20-Poly1305 under `key` and `nonce`:
-- the subkey of HChaCha20, and four zero bytes followed by the last 8 bytes of `nonce`.
set_option mp.autoProve false in
mp def xParams (key : &Arr (Secret UInt8) 32) (nonce : &Arr UInt8 24)
    (kf : &mut Arr (Secret LE4) 8) (nf : &mut Arr LE4 3)
    ensures Rfc8439.fieldBytes kf' = hchacha20Spec key.toList nonce.toList ∧
      Rfc8439.fieldBytes nf' = xaeadNonce nonce.toList : Unit := do
  let mut sub : Arr (Secret UInt8) 32 := .replicate _ 0
  hchacha20 (&key) (&nonce) (&mut sub)
  aeadKey (&sub) (&mut kf)
  nf := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[nonce[16], nonce[17], nonce[18], nonce[19]]⟩,
    ⟨#v[nonce[20], nonce[21], nonce[22], nonce[23]]⟩]

-- Seal `pt` with the additional data `aad` under `key` and the nonce of 24 bytes `nonce` into the
-- front of `out`, the ciphertext and its tag of 16 bytes: false when `out` has no room or an input
-- is too long.
set_option mp.autoProve false in
public mp def xaeadSeal (key : &Arr (Secret UInt8) 32) (nonce : &Arr UInt8 24) (aad : &[UInt8])
    (pt : &[Secret UInt8]) (out : &mut [UInt8])
    ensures result = true → aad.len ≤ Aead.maxLen ∧ pt.len ≤ Aead.maxLen ∧
        pt.len + 16 ≤ out.len ∧ (out'.toList.take (pt.len + 16)).map UInt8.toNat =
          xaeadSealSpec key.toList nonce.toList aad.toList pt.toList : Bool := do
  let mut kf : Arr (Secret LE4) 8 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩,
    ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  let mut nf : Arr LE4 3 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  if aad.len > Aead.maxLen || pt.len > Aead.maxLen || pt.len + 16 > out.len then
    return false
  xParams (&key) (&nonce) (&mut kf) (&mut nf)
  match aeadSeal (&kf) (&nf) aad pt out with
  | err _ => return false
  | ok _ => return true

-- Open `ct` with the tag `tag` and the additional data `aad` under `key` and the nonce of 24 bytes
-- `nonce` into the front of `out`: false, with `out` as it was, when the tag does not hold or a
-- length is wrong.
set_option mp.autoProve false in
public mp def xaeadOpen (key : &Arr (Secret UInt8) 32) (nonce : &Arr UInt8 24) (aad : &[UInt8])
    (ct : &[UInt8]) (tag : &[UInt8]) (out : &mut [Secret UInt8])
    ensures (result = true ↔ aad.len ≤ Aead.maxLen ∧ ct.len ≤ Aead.maxLen ∧
        tag.len = 16 ∧ ct.len ≤ out.len ∧
        (xaeadOpenSpec key.toList nonce.toList aad.toList ct.toList tag.toList).isSome) ∧
      (result = false → out'.toList = out.toList) ∧
      (result = true → ∃ pt, xaeadOpenSpec key.toList nonce.toList aad.toList ct.toList tag.toList = some pt ∧
        (out'.toList.take ct.len).map UInt8.toNat = pt) : Bool := do
  let mut kf : Arr (Secret LE4) 8 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩,
    ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  let mut nf : Arr LE4 3 := #v[⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩, ⟨#v[0, 0, 0, 0]⟩]
  if aad.len > Aead.maxLen || ct.len > Aead.maxLen || tag.len != 16 || ct.len > out.len then
    return false
  xParams (&key) (&nonce) (&mut kf) (&mut nf)
  match aeadOpen (&kf) (&nf) aad ct tag out with
  | err _ => return false
  | ok _ => return true

/-! ## Cookies -/

/-- The pure specification of `cookieKey`: BLAKE2s of `"cookie--" ++ pub`. -/
@[expose] public def cookieKeySpec (pub : List UInt8) : List Nat :=
  labelKeySpec ("cookie--".toList.map Char.toNat) pub

/-- The pure specification of `makeCookie`: BLAKE2s-MAC of the sender's IPv4 address and port
under `secret`. -/
@[expose] public def makeCookieSpec (secret addr : List UInt8) : List Nat :=
  Rfc7693.mac (secret.map UInt8.toNat)
    ([addr[4]!, addr[5]!, addr[6]!, addr[7]!, addr[2]!, addr[3]!].map UInt8.toNat)

/-- The pure specification of `mac2Of`: 16-byte keyed BLAKE2s of `msg` under `cookie`. -/
@[expose] public def mac2OfSpec (cookie msg : List UInt8) : List Nat :=
  Rfc7693.blake2s (cookie.map UInt8.toNat) (msg.map UInt8.toNat) 16

-- The key that seals the cookies of the peer whose public key is `pub`: the hash of the label
-- `cookie--` and the key.
set_option mp.autoProve false in
public mp def cookieKey (pub : &Arr UInt8 32) (out : &mut Arr UInt8 32)
    ensures out'.toList.map UInt8.toNat = cookieKeySpec pub.toList : Unit := do
  let lbl : Arr UInt8 8 := "cookie--"
  labelKey (&lbl) (&pub) (&mut out)

-- The cookie of the sender whose `sockaddr_in` is `addr` under the responder's changing secret
-- `secret`: the MAC of its IPv4 address followed by its port.
set_option mp.autoProve false in
public mp def makeCookie (secret : &Arr (Secret UInt8) 32) (addr : &Arr UInt8 16)
    (out : &mut Arr (Secret UInt8) 16)
    ensures out'.toList.map UInt8.toNat = makeCookieSpec secret.toList addr.toList : Unit := do
  let msg : Arr UInt8 6 := #v[addr[4], addr[5], addr[6], addr[7], addr[2], addr[3]]
  Blake2s.mac (&secret) (&msg[0...<6]) (&mut out)

-- Seal the cookie `cookie` under the cookie key `key` and the nonce `nonce`, with the first MAC
-- `mac1` of the message it answers as additional data, into `out`: false when it cannot be sealed.
set_option mp.autoProve false in
public mp def sealCookie (key : &Arr UInt8 32) (nonce : &Arr UInt8 24)
    (cookie : &Arr (Secret UInt8) 16) (mac1 : &Arr UInt8 16) (out : &mut Arr UInt8 32)
    ensures result = true → out'.toList.map UInt8.toNat =
      xaeadSealSpec key.toList nonce.toList mac1.toList cookie.toList : Bool := do
  return xaeadSeal (&key) (&nonce) (&mac1[0...<16]) (&cookie[0...<16]) (&mut out[0...<32])

-- Open the cookie reply `reply` of 64 bytes under the cookie key `key`, with the first MAC `mac1`
-- of the message it answers as additional data, into `cookie`: false, with `cookie` as it was,
-- when its length is wrong or its tag does not hold. The cookie is released, since the peer keeps
-- it between steps to send its MAC back, and the cookie is opened into a local array, which only a
-- function that releases may lend.
set_option mp.autoProve false in
public mp def openCookie (key : &Arr UInt8 32) (reply : &[UInt8]) (mac1 : &Arr UInt8 16)
    (cookie : &mut Arr UInt8 16)
    ensures (result = true ↔ reply.len = cookieReplyLen ∧
        (xaeadOpenSpec key.toList (reply.toList.drop 8 |>.take 24) mac1.toList
          (reply.toList.drop 32 |>.take 16) (reply.toList.drop 48 |>.take 16)).isSome) ∧
      (result = false → cookie' = cookie) ∧
      (result = true → ∃ pt,
        xaeadOpenSpec key.toList (reply.toList.drop 8 |>.take 24) mac1.toList
          (reply.toList.drop 32 |>.take 16) (reply.toList.drop 48 |>.take 16) = some pt ∧
        cookie'.toList.map UInt8.toNat = pt) : Bool := do
  if reply.len != cookieReplyLen then
    return false
  let mut nonce : Arr UInt8 24 := .replicate _ 0
  for i in 0...<24 invariant pref _ =>
      ∀ j (h : j < 24), j < pref.length → nonce'[j] = reply[8 + j]! do
    nonce[i] := reply[8 + i]
  let mut plain : Arr (Secret UInt8) 16 := .replicate _ 0
  if !xaeadOpen (&key) (&nonce) (&mac1[0...<16]) (&reply[32...<48]) (&reply[48...<64])
      (&mut plain[0...<16]) then
    return false
  let out := plain
  for i in 0...<16 invariant pref _ =>
      ∀ j (h : j < 16), j < pref.length → cookie'[j] = out[j] do
    cookie[i] := declassify out[i]
  return true

/-! ## The two MACs of a handshake message -/

-- The second MAC of the message `msg` under the cookie `cookie`: BLAKE2s of `msg` with the cookie
-- of 16 bytes as its key and 16 bytes of output, or zeros when `msg` is too long.
set_option mp.autoProve false in
public mp def mac2Of (cookie : &Arr UInt8 16) (msg : &[UInt8]) (out : &mut Arr UInt8 16)
    ensures msg.len ≤ Blake2s.maxLen →
      out'.toList.map UInt8.toNat = mac2OfSpec cookie.toList msg.toList : Unit := do
  out := .replicate 16 0
  match Blake2s.blake2s (&cookie[0...<16]) msg (&mut out[0...<16]) with
  | err _ => return
  | ok _ => return

-- Secret-keyed variant of `mac2Of` for responder cookie verification.
set_option mp.autoProve false in
public mp def mac2OfSecret (cookie : &Arr (Secret UInt8) 16) (msg : &[UInt8])
    (out : &mut Arr (Secret UInt8) 16)
    ensures msg.len ≤ Blake2s.maxLen →
      out'.toList.map UInt8.toNat = mac2OfSpec cookie.toList msg.toList : Unit := do
  out := .replicate 16 0
  match Blake2s.blake2s (&cookie[0...<16]) msg (&mut out[0...<16]) with
  | err _ => return
  | ok _ => return

-- Whether the 16 bytes of `msg` at `pos` are those of `m`, in constant time.
set_option mp.autoProve false in
mp def sameAt (m : &Arr UInt8 16) (msg : &[UInt8]) (pos : usize) requires pos + 16 ≤ msg.len
    ensures result = (m.toList = (msg.toList.drop pos).take 16) : Bool := do
  let eq := Codec.ctEqMask (&m[0...<16]) (&msg[pos...<pos + 16]) 16
  return eq == 1

-- Whether the first MAC of the handshake message `msg`, the 16 bytes before its last 16, is the
-- one under the key of the public key `pub` of the peer it is sent to.
set_option mp.autoProve false in
public mp def mac1Ok (pub : &Arr UInt8 32) (msg : &[UInt8])
    ensures result = (32 ≤ msg.len ∧ msg.len ≤ 256 ∧
      mac1Spec pub.toList (msg.toList.take (msg.len - 32)) =
        ((msg.toList.drop (msg.len - 32)).take 16).map UInt8.toNat) : Bool := do
  if msg.len < 32 || msg.len > 256 then
    return false
  let mut m : Arr UInt8 16 := .replicate _ 0
  mac1 (&pub) (&msg[0...<msg.len - 32]) (&mut m)
  return sameAt (&m) msg (msg.len - 32)

-- Whether the second MAC of the handshake message `msg`, its last 16 bytes, is the one under the
-- cookie `cookie`.
set_option mp.autoProve false in
public mp def mac2Ok (cookie : &Arr UInt8 16) (msg : &[UInt8])
    ensures result = (32 ≤ msg.len ∧ msg.len ≤ 256 ∧
      mac2OfSpec cookie.toList (msg.toList.take (msg.len - 16)) =
        ((msg.toList.drop (msg.len - 16)).take 16).map UInt8.toNat) : Bool := do
  if msg.len < 32 || msg.len > 256 then
    return false
  let mut m : Arr UInt8 16 := .replicate _ 0
  mac2Of (&cookie) (&msg[0...<msg.len - 16]) (&mut m)
  return sameAt (&m) msg (msg.len - 16)

-- Constant-time verification of `mac2` against a secret responder cookie; releases only the
-- 1-bit equality verdict.
set_option mp.autoProve false in
public mp def mac2OkSecret (cookie : &Arr (Secret UInt8) 16) (msg : &[UInt8])
    ensures result = (32 ≤ msg.len ∧ msg.len ≤ 256 ∧
      mac2OfSpec cookie.toList (msg.toList.take (msg.len - 16)) =
        ((msg.toList.drop (msg.len - 16)).take 16).map UInt8.toNat) : Bool := do
  if msg.len < 32 || msg.len > 256 then
    return false
  let mut m : Arr (Secret UInt8) 16 := .replicate _ 0
  mac2OfSecret (&cookie) (&msg[0...<msg.len - 16]) (&mut m)
  let eq := Codec.ctEqMask (&m[0...<16]) (&msg[msg.len - 16...<msg.len]) 16
  return declassify (eq == 1)

/-! ## Proofs -/

private theorem vector_toList_4 {α : Type} (v : Vector α 4) :
    v.toList = [v[0], v[1], v[2], v[3]] := by
  apply List.ext_getElem (by simp)
  intro j hj1 _; simp at hj1
  match j with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega

private theorem vector_toList_12 {α : Type} (v : Vector α 12) :
    v.toList = [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9], v[10], v[11]] := by
  apply List.ext_getElem (by simp)
  intro j hj1 _; simp at hj1
  match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl | _ + 12 => omega

private theorem vector_toList_24 {α : Type} (v : Vector α 24) :
    v.toList = [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9], v[10], v[11],
      v[12], v[13], v[14], v[15], v[16], v[17], v[18], v[19], v[20], v[21], v[22], v[23]] := by
  apply List.ext_getElem (by simp)
  intro j hj1 _; simp at hj1
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11
  | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => rfl
  | _ + 24 => omega

private theorem or_mul_pow2 {x y k : Nat} (hx : x < 2 ^ k) :
    x ||| y * 2 ^ k = x + y * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← Nat.shiftLeft_eq y k, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.shiftLeft_eq y k,
    Nat.add_comm x (y * 2 ^ k), Nat.mul_comm y (2 ^ k),
    Nat.testBit_two_pow_mul_add (b_lt := hx)]
  by_cases hi : i < k
  · simp [hi, show ¬(k ≤ i) by omega]
  · have hx0 : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
      (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hi, hx0, show k ≤ i by omega]

private theorem counter_toNat (a b c d : UInt8) :
    (a.toUInt64 ||| (b.toUInt64 <<< 8) ||| (c.toUInt64 <<< 16) ||| (d.toUInt64 <<< 24)).toNat =
      a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat := by
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, UInt64.reduceToNat]
  have ha : a.toNat < 256 := a.toNat_lt
  have hb : b.toNat < 256 := b.toNat_lt
  have hc : c.toNat < 256 := c.toNat_lt
  have hd : d.toNat < 256 := d.toNat_lt
  simp only [show (8 : Nat) % 64 = 8 by decide, show (16 : Nat) % 64 = 16 by decide,
    show (24 : Nat) % 64 = 24 by decide, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [or_mul_pow2 (k := 8) (by omega), or_mul_pow2 (k := 16) (by omega),
    or_mul_pow2 (k := 24) (by omega)]
  omega

private theorem hchacha_words (s : Vector UInt64 16) (st : List Nat) (hs : Ct.nats s = st) :
    Ct.nats #v[s[0], s[1], s[2], s[3], s[12], s[13], s[14], s[15]] =
      [st[0]!, st[1]!, st[2]!, st[3]!, st[12]!, st[13]!, st[14]!, st[15]!] := by
  subst hs
  have h (j : Nat) (hj : j < 16) : s[j].toNat = (Ct.nats s)[j]! := by
    rw [Ct.toNat_getElem s j hj, Rfc8439.word, List.getD_eq_getElem?_getD, getElem!_def]
    rfl
  simp only [Ct.nats, List.map_cons, List.map_nil, Vector.toList_mk]
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
    h 12 (by omega), h 13 (by omega), h 14 (by omega), h 15 (by omega)]
  rfl

private theorem hchacha_eq (s : Vector UInt64 16) (st₁ st₂ : List Nat)
    (hs : Ct.nats s = st₁) (hst : st₁ = st₂) :
    Ct.nats #v[s[0], s[1], s[2], s[3], s[12], s[13], s[14], s[15]] =
      [st₂[0]!, st₂[1]!, st₂[2]!, st₂[3]!, st₂[12]!, st₂[13]!, st₂[14]!, st₂[15]!] := by
  subst hst; exact hchacha_words s st₁ hs

mp prove hchacha20 by
  mp_vcgen
  mp_case post =>
    simp only [hchacha20.Post, aeadKey.Post, keyWords.Post, nonceWords.Post,
      chachaState.Post, doubleRounds.Post, putHash.Post] at *
    have ⟨hkw_eq, hkw_w⟩ := Rfc8439.fields_words _ _ h_keyWords
    have ⟨hnw_eq, hnw_w⟩ := Rfc8439.fields_words _ _ h_nonceWords
    obtain ⟨_hd_w, hd_eq⟩ := h_doubleRounds (by
      rw [h_chachaState]; exact Rfc8439.words_stateOf hkw_w hnw_w _)
    have hfb_nf : Rfc8439.fieldBytes
        #v[⟨#v[nonce[4], nonce[5], nonce[6], nonce[7]]⟩,
          ⟨#v[nonce[8], nonce[9], nonce[10], nonce[11]]⟩,
          ⟨#v[nonce[12], nonce[13], nonce[14], nonce[15]]⟩] =
        List.map UInt8.toNat (List.take 12 (List.drop 4 nonce.toList)) := by
      simp [Rfc8439.fieldBytes, vector_toList_24 nonce]
    have hd_eq' := hd_eq
    rw [h_chachaState, hkw_eq, h_aeadKey, hnw_eq, hfb_nf, counter_toNat] at hd_eq'
    rw [h_putHash, hchacha20Spec]
    apply congrArg Rfc8439.serialize
    refine (hchacha_words _ _ hd_eq').trans ?_
    have h0 : nonce.toList[0]! = nonce[0] := by simp [getElem!_pos]
    have h1 : nonce.toList[1]! = nonce[1] := by simp [getElem!_pos]
    have h2 : nonce.toList[2]! = nonce[2] := by simp [getElem!_pos]
    have h3 : nonce.toList[3]! = nonce[3] := by simp [getElem!_pos]
    rw [h0, h1, h2, h3]
  all_goals first
    | exact True.intro
    | omega
    | (exfalso; simp only [Scalar.toNat_u64, UInt64.reduceToNat] at *; omega)

mp prove xParams by
  mp_vcgen
  mp_case post =>
    simp only [xParams.Post, hchacha20.Post, aeadKey.Post, xaeadNonce] at *
    refine ⟨by rw [h_aeadKey, h_hchacha20], ?_⟩
    simp [Rfc8439.fieldBytes, vector_toList_24 nonce]
  all_goals first | exact True.intro | omega

mp prove xaeadSeal by
  mp_vcgen
  all_goals first
    | exact True.intro
    | (have := aad.bounded; have := pt.bounded; have := out.bounded;
       simp only [sizeMax] at *; omega)
    | {
        simp_all [xaeadSeal.Post, xParams.Post, Aead.aeadSeal.Post, xaeadSealSpec,
          Slice.len, sizeMax, List.map_take]
        try omega
        try { rcases h_aeadSeal with ⟨rfl, h_eq⟩; exact h_eq }
      }

mp prove xaeadOpen by
  mp_vcgen
  all_goals first
    | exact True.intro
    | (have := aad.bounded; have := ct.bounded; have := tag.bounded; have := out.bounded;
       simp only [sizeMax] at *; omega)
    | {
        simp_all [xaeadOpen.Post, xParams.Post, Aead.aeadOpen.Post, xaeadOpenSpec,
          Slice.len]
        try omega
        try {
          refine ⟨⟨by omega, by omega, by omega, by omega⟩, ?_⟩
          refine ⟨_, rfl, ?_⟩
          simp_all [List.map_take]
        }
        try { rcases h_aeadOpen.1 with h | h | h | h <;> first | (exfalso; omega) | exact h }
      }

mp prove cookieKey by
  mp_vcgen
  all_goals first
    | exact True.intro
    | (simp only [cookieKey.Post, cookieKeySpec, labelKeySpec, labelKey.Post] at *
       rw [h_labelKey]; congr 2)

mp prove makeCookie by
  mp_vcgen
  all_goals first
    | exact True.intro
    | omega
    | (simp only [sizeMax]; omega)
    | {
        try rw [if_pos (by decide)] at *
        simp_all [makeCookie.Post, makeCookieSpec, Blake2s.mac.Pre, Blake2s.mac.Post,
          Slice.len]
      }

private theorem range_split_eq {n : Nat} {pref suff : List Nat} {i : Nat}
    (h : ({ lo := 0, hi := n } : Range Nat).toList = pref ++ i :: suff) :
    pref.length = i ∧ i < n := by
  have hr : ({ lo := 0, hi := n } : Range Nat).toList = List.range n := by
    simp [Range.toList, Counter.ofNat, List.range_eq_range']
  have hi_mem : i ∈ List.range n := by rw [← hr, h]; simp
  have hi_lt : i < n := List.mem_range.mp hi_mem
  have hmem : (List.range n)[pref.length]? = some i := by rw [← hr, h]; simp
  have hlen : pref.length < n := by
    have := congrArg List.length h
    simp [hr] at this
    omega
  rw [List.getElem?_range hlen] at hmem
  injection hmem with h1
  exact ⟨h1, hi_lt⟩

mp prove sealCookie by
  mp_vcgen
  all_goals first
    | exact True.intro
    | (simp only [sizeMax]; omega)
    | {
        try rw [if_pos (by decide)] at *
        simp_all [sealCookie.Post, xaeadSeal.Post, xaeadSealSpec, Slice.len,
          List.take_of_length_le]
        try omega
      }

mp prove openCookie by
  mp_vcgen
  mp_case loop_entry =>
    first
      | (simp_all; done)
      | (intro j hj hjp
         exfalso
         simp only [List.length_nil] at hjp
         omega)
  mp_case loop_step =>
    all_goals first
      | (obtain ⟨_, _hi_lt⟩ := range_split_eq hsplit
         exfalso
         omega)
      | (obtain ⟨hpref, hi_lt⟩ := range_split_eq hsplit
         intro j hj hjp
         simp only [List.length_append, List.length_singleton] at hjp
         rw [Vector.getElem_set]
         split
         · subst_vars
           first
             | rfl
             | (rw [getElem!_pos (h := by omega)]
                simp only [Nat.zero_add]
                rfl)
         · exact hinv j hj (by omega))
  mp_case loop_exit.i.else.then =>
    try rw [if_pos (by decide)] at *
    simp only [xaeadOpen.Post, Slice.len, Vector.toList_mk,
      bne_iff_ne, ne_eq, Decidable.not_not, Nat.zero_add, Slice.toList_toVector] at *
    have hlen : reply.toList.length = 64 := ‹reply.toList.length = 64›
    try rw [if_neg (by omega)] at *
    try rw [if_neg (by omega)] at *
    have hnonce : ∀ (nv : Vector UInt8 24),
        (∀ j (h : j < 24), j < ({ lo := 0, hi := 24 } : Range Nat).toList.length →
          nv[j] = reply[8 + j]!) →
        nv.toList = List.take 24 (List.drop 8 reply.toList) := by
      intro nv hnv
      apply List.ext_getElem
      · simp [hlen]
      · intro j hj1 _hj2
        have hj : j < 24 := by simpa using hj1
        have h := hnv j hj (by simp [Range.toList, Counter.ofNat, hj])
        simp [getElem!_pos, show 8 + j < reply.toList.length by omega] at h
        simpa [List.getElem_take, List.getElem_drop] using h
    have hnv_eq := hnonce _ ‹∀ j (h : j < 24), _›
    rw [hnv_eq] at h_xaeadOpen
    have hm1 : _ = mac1.toList := ‹Slice.toList _ = mac1.toList›
    have hm2 : _ = List.take (48 - 32) (List.drop 32 reply.toList) :=
      ‹Slice.toList _ = List.take (48 - 32) (List.drop 32 reply.toList)›
    have hm3 : _ = List.take (64 - 48) (List.drop 48 reply.toList) :=
      ‹Slice.toList _ = List.take (64 - 48) (List.drop 48 reply.toList)›
    rw [hm1, hm2, hm3] at h_xaeadOpen
    have hnt : ∃ (b : Bool) (s : Slice UInt8), (!b) = true ∧
        (b = true ↔ mac1.toList.length ≤ 16384 ∧
          (List.take (48 - 32) (List.drop 32 reply.toList)).length ≤ 16384 ∧
          (List.take (64 - 48) (List.drop 48 reply.toList)).length = 16 ∧
          (List.take (48 - 32) (List.drop 32 reply.toList)).length ≤ s.toList.length ∧
          (xaeadOpenSpec key.toList (List.take 24 (List.drop 8 reply.toList)) mac1.toList
            (List.take (48 - 32) (List.drop 32 reply.toList))
            (List.take (64 - 48) (List.drop 48 reply.toList))).isSome = true) ∧
        s.toList = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :=
      ⟨_, _, ‹_›, h_xaeadOpen.1, ‹_›⟩
    rcases hnt with ⟨b, s, hb, h1, hs0⟩
    cases b
    · rw [openCookie.Post]
      refine ⟨⟨fun h => absurd h (by decide), fun ⟨_, hs⟩ => ?_⟩,
        fun _ => by first | exact trivial | rfl, fun h => absurd h (by decide)⟩
      have hxlen : s.toList.length = 16 := by rw [hs0]; decide
      have hok : false = true := h1.mpr
        ⟨by simp, by simp [hlen], by simp [hlen], by simp [hlen, hxlen], by simpa using hs⟩
      exact absurd hok (by decide)
    · simp at hb
  mp_case loop_exit.i.else.else =>
    try rw [if_pos (by decide)] at *
    simp only [xaeadOpen.Post, Slice.len, Vector.toList_mk,
      bne_iff_ne, ne_eq, Decidable.not_not, Nat.zero_add, Slice.toList_toVector] at *
    have hlen : reply.toList.length = 64 := ‹reply.toList.length = 64›
    try rw [if_neg (by omega)] at *
    try rw [if_neg (by omega)] at *
    have hnonce : ∀ (nv : Vector UInt8 24),
        (∀ j (h : j < 24), j < ({ lo := 0, hi := 24 } : Range Nat).toList.length →
          nv[j] = reply[8 + j]!) →
        nv.toList = List.take 24 (List.drop 8 reply.toList) := by
      intro nv hnv
      apply List.ext_getElem
      · simp [hlen]
      · intro j hj1 _hj2
        have hj : j < 24 := by simpa using hj1
        have h := hnv j hj (by simp [Range.toList, Counter.ofNat, hj])
        simp [getElem!_pos, show 8 + j < reply.toList.length by omega] at h
        simpa [List.getElem_take, List.getElem_drop] using h
    have hnv_eq := hnonce _ ‹∀ j (h : j < 24), _›
    rw [hnv_eq] at h_xaeadOpen
    have hm1 : _ = mac1.toList := ‹Slice.toList _ = mac1.toList›
    have hm2 : _ = List.take (48 - 32) (List.drop 32 reply.toList) :=
      ‹Slice.toList _ = List.take (48 - 32) (List.drop 32 reply.toList)›
    have hm3 : _ = List.take (64 - 48) (List.drop 48 reply.toList) :=
      ‹Slice.toList _ = List.take (64 - 48) (List.drop 48 reply.toList)›
    rw [hm1, hm2, hm3] at h_xaeadOpen
    have hcookie : ∀ (cv av : Vector UInt8 16),
        (∀ j (h : j < 16), j < ({ lo := 0, hi := 16 } : Range Nat).toList.length →
          cv[j] = av[j]) →
        cv.toList = av.toList := by
      intro cv av hcv
      apply List.ext_getElem
      · simp
      · intro j hj1 _hj2
        have hj : j < 16 := by simpa using hj1
        exact hcv j hj (by simp [Range.toList, Counter.ofNat, hj])
    have hcv_eq := hcookie _ _ ‹∀ j (h : j < 16), _›
    have hnt : ∃ (s : Slice UInt8) (bv : Vector UInt8 s.toList.length) (av : Vector UInt8 16) (b : Bool),
        s.toList = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
        ¬(!b) = true ∧
        (b = true ↔ mac1.toList.length ≤ 16384 ∧
          (List.take (48 - 32) (List.drop 32 reply.toList)).length ≤ 16384 ∧
          (List.take (64 - 48) (List.drop 48 reply.toList)).length = 16 ∧
          (List.take (48 - 32) (List.drop 32 reply.toList)).length ≤ s.toList.length ∧
          (xaeadOpenSpec key.toList (List.take 24 (List.drop 8 reply.toList)) mac1.toList
            (List.take (48 - 32) (List.drop 32 reply.toList))
            (List.take (64 - 48) (List.drop 48 reply.toList))).isSome = true) ∧
        (b = true → ∃ pt,
          xaeadOpenSpec key.toList (List.take 24 (List.drop 8 reply.toList)) mac1.toList
            (List.take (48 - 32) (List.drop 32 reply.toList))
            (List.take (64 - 48) (List.drop 48 reply.toList)) = some pt ∧
          List.map UInt8.toNat (List.take (List.take (48 - 32) (List.drop 32 reply.toList)).length bv.toList) = pt) ∧
        av.toList = (Slice.ofVector bv).toList ∧
        cookie'.toList = av.toList :=
      ⟨_, _, _, _, ‹_›, ‹_›, h_xaeadOpen.1, h_xaeadOpen.2.2, ‹_›, hcv_eq⟩
    rcases hnt with ⟨s, bv, av, b, hs0, hb, h1, h2, hav, hcav⟩
    cases b
    · simp at hb
    · have hsome := (h1.mp rfl).2.2.2.2
      obtain ⟨pt, hdec, hpt⟩ := h2 rfl
      have hlen1 : (List.take (48 - 32) (List.drop 32 reply.toList)).length = 16 := by
        simp [hlen]
      have hslen : s.toList.length = 16 := by rw [hs0]; decide
      have hbvlen : bv.toList.length = 16 := by simpa [hslen] using bv.length_toList
      rw [openCookie.Post]
      refine ⟨⟨fun _ => ⟨hlen, hsome⟩, fun _ => by first | exact trivial | rfl⟩,
        fun h => absurd h (by decide), fun _ => ⟨pt, hdec, ?_⟩⟩
      rw [hcav, hav]
      rw [hlen1, List.take_of_length_le (by omega)] at hpt
      simpa [Slice.toList_ofVector] using hpt
  mp_case loop_exit.i.else =>
    first
      | (simp only [sizeMax]; omega)
      | (have := reply.bounded
         simp only [sizeMax, bne_iff_ne, ne_eq, Decidable.not_not] at *
         omega)
      | (try rw [if_pos (by decide)] at *
         simp only [Slice.len, Slice.toList_ofVector, Vector.length_toList, Vector.toList_mk] at *
         simp_all)
      | exact fun j hj _ => by rfl
  mp_case post.then =>
    simp only [openCookie.Post, Slice.len, bne_iff_ne, ne_eq] at *
    exact ⟨⟨fun h => absurd h (by decide), fun ⟨hlen, _⟩ => absurd hlen ‹_›⟩,
      fun _ => by first | exact trivial | rfl, fun h => absurd h (by decide)⟩
  all_goals first
    | exact True.intro
    | omega
    | (have := reply.bounded; simp only [sizeMax] at *; omega)
    | (exfalso
       try simp only [Nat.not_lt, bne_iff_ne, ne_eq,
         Decidable.not_not, Scalar.toNat, Scalar.bound, id, sizeMax] at *
       first
         | omega
         | (have hlt := (range_split_eq (n := 24) hsplit).2; omega)
         | (have hlt := (range_split_eq (n := 16) hsplit).2; omega))

mp prove mac2Of by
  mp_vcgen
  all_goals first
    | exact True.intro
    | (have := msg.bounded; simp only [sizeMax] at *; omega)
    | {
        try rw [if_pos (by decide)] at *
        simp_all [mac2Of.Post, mac2OfSpec, Blake2s.blake2s.Post, Slice.len]
        try (intro hlen; omega)
      }

mp prove mac2OfSecret by
  mp_vcgen
  all_goals first
    | exact True.intro
    | (have := msg.bounded; simp only [sizeMax] at *; omega)
    | {
        try rw [if_pos (by decide)] at *
        simp_all [mac2OfSecret.Post, mac2OfSpec, Blake2s.blake2s.Post, Slice.len]
        try (intro hlen; omega)
      }

mp prove sameAt by
  mp_vcgen
  mp_case obligation =>
    have := msg.bounded
    simp only [sameAt.Pre, Slice.len, Scalar.toNat, Scalar.bound, id, sizeMax] at *
    omega
  mp_case post =>
    first
    | (have := msg.bounded; simp only [sizeMax] at *; omega)
    | {
        simp only [sameAt.Post, Codec.ctEqMask.Post] at *
        try simp only [Nat.zero_add, Nat.add_sub_cancel_left, and_self, ↓reduceIte] at *
        rw [beq_iff_eq, ← UInt64.toNat_inj]
        simp only [UInt64.toNat_one, h_ctEqMask]
        by_cases hfull : pos = 0 ∧ 16 = msg.toList.length
        · try simp_all [List.take_of_length_le]
        · try simp_all
      }
  all_goals {
    try simp only [Nat.zero_add, Nat.add_sub_cancel_left, and_self, ↓reduceIte] at *
    by_cases hfull : pos = 0 ∧ 16 = msg.toList.length
    · try simp_all [Codec.ctEqMask.Pre, Slice.len]; omega
    · try simp_all [Codec.ctEqMask.Pre, Slice.len]; omega
  }

private theorem map_toNat_eq_iff (a b : List UInt8) :
    a.map UInt8.toNat = b.map UInt8.toNat ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp
  | cons x xs ih => cases b with
    | nil => simp
    | cons y ys => simp [UInt8.toNat_inj, ih]

mp prove mac1Ok by
  mp_vcgen
  all_goals first
    | exact True.intro
    | (have := msg.bounded; simp only [decide_eq_true_eq, Nat.not_lt, sizeMax] at *; omega)
    | {
        simp only [decide_eq_true_eq, Nat.not_lt, true_and, ↓reduceIte, mac1Ok.Post,
          mac1.Pre, mac1.Post, sameAt.Pre, sameAt.Post, Slice.len, Nat.zero_add,
          Nat.sub_zero, List.drop_zero] at *
        try rw [if_neg (by omega)] at *
        simp_all
        try omega
        try rw [← map_toNat_eq_iff, List.map_take, List.map_drop, h_mac1]
      }

mp prove mac2Ok by
  mp_vcgen
  all_goals first
    | exact True.intro
    | (have := msg.bounded; simp only [decide_eq_true_eq, Nat.not_lt, sizeMax] at *; omega)
    | {
        simp only [decide_eq_true_eq, Nat.not_lt, true_and, ↓reduceIte, mac2Ok.Post,
          mac2Of.Post, sameAt.Pre, sameAt.Post, Slice.len, Nat.zero_add,
          Nat.sub_zero, List.drop_zero] at *
        try rw [if_neg (by omega)] at *
        simp_all
        try omega
        try rw [← map_toNat_eq_iff, List.map_take, List.map_drop, h_mac2Of (by omega)]
      }

mp prove mac2OkSecret by
  mp_vcgen
  all_goals first
    | exact True.intro
    | (have := msg.bounded; simp only [decide_eq_true_eq, Nat.not_lt, sizeMax] at *; omega)
    | {
        simp only [decide_eq_true_eq, Nat.not_lt, true_and, ↓reduceIte, mac2OkSecret.Post,
          mac2OfSecret.Post, Codec.ctEqMask.Pre, Codec.ctEqMask.Post, Slice.len,
          Nat.zero_add, Nat.sub_zero, List.drop_zero] at *
        try rw [if_neg (by omega)] at *
        try rw [if_neg (by omega)] at *
        try rw [show msg.toList.length - (msg.toList.length - 16) = 16 by omega] at *
        simp_all
        try omega
        try {
          rw [← UInt64.toNat_inj, UInt64.toNat_one, h_ctEqMask, ite_eq_left_iff]
          simp only [Nat.zero_ne_one, imp_false, Classical.not_not]
          rw [← map_toNat_eq_iff, List.map_take, List.map_drop, h_mac2OfSecret (by omega)]
        }
      }

end Millipede.Examples.Wg

mp unit
