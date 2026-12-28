module

public import Millipede.Lib.Codec

/-!
# Verified SSH key exchange and user authentication

Pure specifications (`Spec`) and verified Millipede implementations for RFC 4253 /
`mlkem768x25519-sha256` `KEXINIT` algorithm negotiation, exchange hash `H` and KDF preimages,
OpenSSH `ssh-ed25519` blobs, and RFC 4252 user authentication with constant-time `Secret` ops.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Ssh.KexAuth

open Millipede Millipede.Lib

public abbrev msgServiceRequest : UInt8 :=
  5

public abbrev msgServiceAccept : UInt8 :=
  6

public abbrev msgKexInit : UInt8 :=
  20

public abbrev msgKexDhInit : UInt8 :=
  30

public abbrev msgKexMin : UInt8 :=
  30

public abbrev msgKexMax : UInt8 :=
  49

public abbrev msgUserAuthReq : UInt8 :=
  50

public abbrev msgUserAuthFailure : UInt8 :=
  51

public abbrev msgUserAuthSuccess : UInt8 :=
  52

public abbrev maxListBytes : Nat :=
  4096

public abbrev maxSecretBytes : Nat :=
  256

/-- Supported SSH key exchange algorithms. -/
public inductive KexAlg where
  | mlkem768x25519
  | curve25519
  deriving DecidableEq, Data

/-- Supported SSH host-key algorithms. -/
public inductive HostKeyAlg where
  | sshEd25519
  | mldsa65
  deriving DecidableEq, Data

/-- Supported SSH symmetric cipher algorithms. -/
public inductive CipherAlg where
  | chacha20Poly1305
  | aes256Gcm
  | aes256Ctr
  deriving DecidableEq, Data

/-- Supported SSH MAC algorithms. -/
public inductive MacAlg where
  | hmacSha256Etm
  | hmacSha256
  | implicit
  deriving DecidableEq, Data

/-- Supported SSH compression algorithms. -/
public inductive CompAlg where
  | none
  | zlibOpenssh
  deriving DecidableEq, Data

/-- Supported RFC 4252 authentication methods. -/
public inductive AuthMethod where
  | none
  | publickey
  | password
  deriving DecidableEq, Data

/-- Authentication state machine phase and step outcome. -/
public inductive AuthPhase where
  | ready
  | pkOk
  | succeeded
  | failed
  deriving DecidableEq, Data

/-- Byte slice `[off, off + len)` inside a packet buffer. This is data. -/
public structure SpanRange where
  /-- start offset -/
  off : usize
  /-- byte length -/
  len : usize
  deriving DecidableEq, Data

/-- Parsed byte spans of an `SSH_MSG_KEXINIT` payload. This is data. -/
public structure KexInitView where
  /-- `kex_algorithms` span -/
  kex : SpanRange
  /-- `server_host_key_algorithms` span -/
  hostKey : SpanRange
  /-- `encryption_algorithms_client_to_server` span -/
  encC2s : SpanRange
  /-- `encryption_algorithms_server_to_client` span -/
  encS2c : SpanRange
  /-- `mac_algorithms_client_to_server` span -/
  macC2s : SpanRange
  /-- `mac_algorithms_server_to_client` span -/
  macS2c : SpanRange
  /-- `compression_algorithms_client_to_server` span -/
  compC2s : SpanRange
  /-- `compression_algorithms_server_to_client` span -/
  compS2c : SpanRange
  /-- `first_kex_packet_follows` flag -/
  firstFollows : Bool
  deriving DecidableEq, Data

/-- Unidirectional cipher, MAC, and compression suite. This is data. -/
public structure DirSuites where
  /-- cipher algorithm -/
  cipher : CipherAlg
  /-- MAC algorithm -/
  mac : MacAlg
  /-- compression algorithm -/
  comp : CompAlg
  deriving DecidableEq, Data

/-- Algorithms selected by RFC 4253 §7.1 first-match negotiation. This is data. -/
public structure NegotiatedKex where
  /-- key exchange algorithm -/
  kex : KexAlg
  /-- server host key algorithm -/
  hostKey : HostKeyAlg
  /-- client-to-server suites -/
  c2s : DirSuites
  /-- server-to-client suites -/
  s2c : DirSuites
  /-- whether optimistic first packet guess matches -/
  guessOk : Bool
  deriving DecidableEq, Data

/-- Parsed wire view of an `SSH_MSG_USERAUTH_REQUEST` packet. This is data. -/
public structure UserAuthView where
  /-- authentication method -/
  method : AuthMethod
  /-- username span -/
  user : SpanRange
  /-- requested service span -/
  service : SpanRange
  /-- public-key algorithm span -/
  alg : SpanRange
  /-- key blob or password span -/
  blob : SpanRange
  /-- optional signature span -/
  extra : SpanRange
  /-- `hasSig` or `changePassword` flag -/
  flag : Bool
  deriving DecidableEq, Data

/-- Server-side state of RFC 4252 user authentication. This is data. -/
public structure UserAuthState where
  /-- current protocol phase -/
  phase : AuthPhase
  /-- failed attempts so far -/
  attempts : UInt64
  /-- maximum allowed attempts -/
  maxAttempts : UInt64
  /-- whether `"none"` authentication is permitted -/
  allowNone : Bool
  deriving DecidableEq, Data

namespace Spec

@[expose]
public def toOpt {ε α : Type} : Result ε α → Option α
  | .ok a => some a
  | .err _ => none

public abbrev SpanOk (bound : Nat) (sp : SpanRange) : Prop :=
  sp.off + sp.len ≤ bound

public abbrev OkSpan (bound : Nat) (sp : SpanRange) : Prop :=
  SpanOk bound sp ∧ sp.len ≤ maxListBytes

@[expose]
public def KexInitOk (bound : Nat) (v : KexInitView) : Prop :=
  OkSpan bound v.kex ∧
    OkSpan bound v.hostKey ∧
    OkSpan bound v.encC2s ∧
    OkSpan bound v.encS2c ∧
    OkSpan bound v.macC2s ∧ OkSpan bound v.macS2c ∧ OkSpan bound v.compC2s ∧ OkSpan bound v.compS2c

@[expose]
public def sliceSpan (buf : List UInt8) (sp : SpanRange) : List UInt8 :=
  (buf.drop sp.off).take sp.len

@[expose]
public def u32 (v : Nat) : List Nat :=
  (Parser.fmtBE 4 v).map UInt8.toNat

@[expose]
public def sshStr (b : List Nat) : List Nat :=
  u32 b.length ++ b

@[expose]
public def stripZeros : List Nat → List Nat
  | 0 :: rest => stripZeros rest
  | bs => bs

@[expose]
public def sshMpint (mag : List Nat) : List Nat :=
  match stripZeros mag with
  | [] => u32 0
  | b :: rest => sshStr (if 128 ≤ b then 0 :: b :: rest else b :: rest)

@[expose]
public def sharedSecretWire : KexAlg → List Nat → List Nat
  | .mlkem768x25519, rawK => sshStr rawK
  | .curve25519, rawK => sshMpint rawK

@[expose]
public def exchangeTranscript (alg : KexAlg) (vc vs ic is ks qc qs rawK : List Nat) : List Nat :=
  sshStr vc ++ sshStr vs ++ sshStr ic ++ sshStr is ++ sshStr ks ++ sshStr qc ++ sshStr qs ++
    sharedSecretWire alg rawK

public theorem exchangeTranscript_mlkem_length (vc vs ic is ks qc qs rawK : List Nat) :
    (exchangeTranscript .mlkem768x25519 vc vs ic is ks qc qs rawK).length =
      32 + vc.length + vs.length + ic.length + is.length + ks.length + qc.length + qs.length +
        rawK.length := by
  simp only [exchangeTranscript, sharedSecretWire, sshStr, u32, Parser.fmtBE, encodeBE,
    List.length_map, List.length_append, List.length_nil, List.length_cons]
  omega

@[expose]
public def ed25519Tag : List Nat :=
  (#b"ssh-ed25519".toList).map UInt8.toNat

@[expose]
public def encodeEd25519Blob (payload : List Nat) : List Nat :=
  sshStr ed25519Tag ++ sshStr payload

@[expose]
public def parseEd25519Blob (expectedLen : Nat) (bs : List Nat) : Option (List Nat) :=
  if
      bs.length == 19 + expectedLen && bs.take 15 == sshStr ed25519Tag &&
        (bs.drop 15).take 4 == u32 expectedLen then
    some (bs.drop 19)
  else none

public theorem parseEd25519Blob_encode {n : Nat} {payload : List Nat} (hp : payload.length = n) :
    parseEd25519Blob n (encodeEd25519Blob payload) = some payload := by
  have h15 : (sshStr ed25519Tag).length = 15 := rfl
  have h4 : (u32 n).length = 4 := by simp [u32, Parser.length_fmtBE]
  have hd : (encodeEd25519Blob payload).drop 15 = u32 n ++ payload := by
    rw [encodeEd25519Blob, List.drop_left' h15, sshStr, hp]
  have hl : (encodeEd25519Blob payload).length = 19 + n := by
    rw [encodeEd25519Blob, List.length_append, h15, sshStr, List.length_append, hp, h4]
    omega
  rw [parseEd25519Blob, hl, encodeEd25519Blob, List.take_left' h15, ← encodeEd25519Blob, hd,
    List.take_left' h4, show (19 : Nat) = 15 + 4 from rfl, ← List.drop_drop, hd, List.drop_left' h4]
  simp

public theorem encodeEd25519Blob_parse {n : Nat} {bs payload : List Nat}
    (h : parseEd25519Blob n bs = some payload) :
    encodeEd25519Blob payload = bs ∧ payload.length = n := by
  simp only [parseEd25519Blob, Bool.and_eq_true, beq_iff_eq] at h
  split at h
  · cases h
    rename_i hc
    have hplen : (bs.drop 19).length = n := by simp [hc.1.1]
    rw [encodeEd25519Blob,
      show sshStr (bs.drop 19) = u32 (bs.drop 19).length ++ bs.drop 19 from rfl, hplen, ← hc.2, ←
      hc.1.2, show (19 : Nat) = 15 + 4 from rfl, ← List.drop_drop, List.take_append_drop,
      List.take_append_drop]
    exact ⟨rfl, rfl⟩
  · cases h

@[expose]
public def deriveKey (hash : List Nat → List Nat) (encK h : List Nat) (tag : Nat)
    (sessionId : List Nat) (needed : Nat) : List Nat :=
  let rec kdfBlocks (acc : List Nat) : Nat → List Nat
    | 0 => acc
    | n + 1 => kdfBlocks (acc ++ hash (encK ++ h ++ acc)) n
  (kdfBlocks (hash (encK ++ h ++ [tag] ++ sessionId)) needed).take needed

@[expose]
public def UserAuthWf (st : UserAuthState) : Prop :=
  st.attempts.toNat ≤ st.maxAttempts.toNat ∧
    (st.phase = .failed → st.attempts = st.maxAttempts) ∧
    ((st.phase = .ready ∨ st.phase = .pkOk) → st.attempts.toNat < st.maxAttempts.toNat)

@[expose]
public def kexTok : KexAlg → List UInt8
  | .mlkem768x25519 => #b"mlkem768x25519-sha256".toList
  | .curve25519 => #b"curve25519-sha256".toList

@[expose]
public def hkTok : HostKeyAlg → List UInt8
  | .sshEd25519 => #b"ssh-ed25519".toList
  | .mldsa65 => #b"mldsa65".toList

@[expose]
public def methodTok : AuthMethod → List UInt8
  | .none => #b"none".toList
  | .publickey => #b"publickey".toList
  | .password => #b"password".toList

@[expose]
public def hasTokAt (xs tok : List UInt8) (pos : Nat) : Bool :=
  (pos == 0 || xs[pos - 1]? == some 44) && decide (pos + tok.length ≤ xs.length) &&
    ((xs.drop pos).take tok.length == tok) &&
    (pos + tok.length == xs.length || xs[pos + tok.length]? == some 44) &&
    decide (0 < tok.length)

@[expose]
public def tokPosAux (xs tok : List UInt8) : Nat → Nat
  | 0 => xs.length
  | k + 1 =>
    let p := tokPosAux xs tok k
    if p < xs.length then p else if hasTokAt xs tok k then k else xs.length

@[expose]
public def tokPos (xs tok : List UInt8) : Nat :=
  tokPosAux xs tok xs.length

public theorem tokPosAux_spec (xs tok : List UInt8) (k : Nat) :
    let p := tokPosAux xs tok k
    p ≤ xs.length ∧
      (p < xs.length → hasTokAt xs tok p = true ∧ ∀ q < p, hasTokAt xs tok q = false) ∧
      (p = xs.length → ∀ q < k, hasTokAt xs tok q = false) := by
  induction k with
  | zero => simp [tokPosAux]
  | succ k ih =>
    rcases ih with ⟨hle, hlt, heq⟩
    simp only [tokPosAux]
    split
    · exact ⟨Nat.le_of_lt ‹_›, fun _ => hlt ‹_›, fun _ => by omega⟩
    · split
      · have hklt : k < xs.length := by
          simp only [hasTokAt, Bool.and_eq_true, decide_eq_true_eq] at *
          omega
        exact ⟨Nat.le_of_lt hklt, fun _ => ⟨‹_›, heq (by omega)⟩, fun _ => by omega⟩
      · refine ⟨Nat.le_refl _, fun _ => by omega, fun _ q hq => ?_⟩
        by_cases hqk : q < k
        · exact heq (by omega) q hqk
        · simp [show q = k by omega, Bool.eq_false_iff.mpr ‹_›]

@[expose]
public def candPos (c s tok : List UInt8) : Nat :=
  if tokPos s tok < s.length then tokPos c tok else c.length

@[expose]
public def pick3 (c s t0 t1 t2 : List UInt8) : Option Nat :=
  let p0 := candPos c s t0
  let p1 := candPos c s t1
  let p2 := candPos c s t2
  if p0 == c.length && p1 == c.length && p2 == c.length then none
  else if p0 ≤ p1 && p0 ≤ p2 then some 0 else if p1 ≤ p2 then some 1 else some 2

public theorem pick3_client_first {c s t0 t1 t2 : List UInt8} {idx : Nat}
    (h : pick3 c s t0 t1 t2 = some idx) :
    let sel := if idx = 0 then t0 else if idx = 1 then t1 else t2
    tokPos c sel < c.length ∧
      tokPos s sel < s.length ∧
      candPos c s sel ≤ candPos c s t0 ∧
      candPos c s sel ≤ candPos c s t1 ∧ candPos c s sel ≤ candPos c s t2 := by
  have hle := fun t => (tokPosAux_spec c t c.length).1
  simp only [pick3, candPos, tokPos] at h ⊢
  repeat
    split at h
    · try cases h
    · skip
  all_goals grind

@[expose]
public def pick2 (c s t0 t1 : List UInt8) : Option Bool :=
  let p0 := candPos c s t0
  let p1 := candPos c s t1
  if p0 == c.length && p1 == c.length then none else some (decide (p0 ≤ p1))

public theorem pick2_eq_pick3 (c s t0 t1 : List UInt8) :
    pick2 c s t0 t1 = (pick3 c s t0 t1 t1).map (· == 0) := by
  simp only [pick2, pick3, Option.map]
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp [h]
  · rename_i h
    have hne :
      ¬(candPos c s t0 == c.length && candPos c s t1 == c.length && candPos c s t1 == c.length) =
          true := by
      simp_all
    simp only [hne]
    by_cases hle : candPos c s t0 ≤ candPos c s t1
    · simp [hle]
    · simp [hle]

@[expose]
public def bothFirst (c s tok : List UInt8) : Bool :=
  0 < c.length && tokPos c tok == 0 && 0 < s.length && tokPos s tok == 0

@[expose]
public def pickKexSpec (c0 s0 : List UInt8) : Option KexAlg := do
  let isMl ← pick2 c0 s0 (kexTok .mlkem768x25519) (kexTok .curve25519)
  pure (if isMl then .mlkem768x25519 else .curve25519)

@[expose]
public def pickHkSpec (c1 s1 : List UInt8) : Option HostKeyAlg := do
  let isEd ← pick2 c1 s1 (hkTok .sshEd25519) (hkTok .mldsa65)
  pure (if isEd then .sshEd25519 else .mldsa65)

@[expose]
public def pickCipherSpec (ce se : List UInt8) : Option CipherAlg := do
  let ci ←
    pick3 ce se (#b"chacha20-poly1305@openssh.com".toList) (#b"aes256-gcm@openssh.com".toList)
        (#b"aes256-ctr".toList)
  pure (if ci == 0 then .chacha20Poly1305 else if ci == 1 then .aes256Gcm else .aes256Ctr)

@[expose]
public def pickMacSpec (cm sm : List UInt8) : CipherAlg → Option MacAlg
  | .aes256Ctr => do
    let isEtm ← pick2 cm sm (#b"hmac-sha2-256-etm@openssh.com".toList) (#b"hmac-sha2-256".toList)
    pure (if isEtm then .hmacSha256Etm else .hmacSha256)
  | _ => pure .implicit

@[expose]
public def suites (ce se cm sm cc sc : List UInt8) : Option DirSuites := do
  let cipher ← pickCipherSpec ce se
  let mac ← pickMacSpec cm sm cipher
  let isNone ← pick2 cc sc (#b"none".toList) (#b"zlib@openssh.com".toList)
  pure ⟨cipher, mac, if isNone then .none else .zlibOpenssh⟩

@[expose]
public def suitesDir (cPkt sPkt : List UInt8) (cv sv : KexInitView) (isC2s : Bool) :
    Option DirSuites :=
  if isC2s then
    suites (sliceSpan cPkt cv.encC2s) (sliceSpan sPkt sv.encC2s) (sliceSpan cPkt cv.macC2s)
      (sliceSpan sPkt sv.macC2s) (sliceSpan cPkt cv.compC2s) (sliceSpan sPkt sv.compC2s)
  else
    suites (sliceSpan cPkt cv.encS2c) (sliceSpan sPkt sv.encS2c) (sliceSpan cPkt cv.macS2c)
      (sliceSpan sPkt sv.macS2c) (sliceSpan cPkt cv.compS2c) (sliceSpan sPkt sv.compS2c)

@[expose]
public def kex (cPkt sPkt : List UInt8) (cv sv : KexInitView) : Option NegotiatedKex := do
  let c0 := sliceSpan cPkt cv.kex
  let s0 := sliceSpan sPkt sv.kex
  let c1 := sliceSpan cPkt cv.hostKey
  let s1 := sliceSpan sPkt sv.hostKey
  let kAlg ← pickKexSpec c0 s0
  let hkAlg ← pickHkSpec c1 s1
  let c2s ← suitesDir cPkt sPkt cv sv true
  let s2c ← suitesDir cPkt sPkt cv sv false
  let guess := !cv.firstFollows || (bothFirst c0 s0 (kexTok kAlg) && bothFirst c1 s1 (hkTok hkAlg))
  pure ⟨kAlg, hkAlg, c2s, s2c, guess⟩

public theorem kex_det {cPkt sPkt : List UInt8} {cv sv : KexInitView} {a b : NegotiatedKex}
    (ha : kex cPkt sPkt cv sv = some a) (hb : kex cPkt sPkt cv sv = some b) : a = b :=
  Option.some.inj (ha.symm.trans hb)

/-! ### Canonical `SSH_MSG_KEXINIT` wire specification (`A3.4`) -/

/-- Pure RFC 4253 §7.1 `SSH_MSG_KEXINIT` packet payload. This is data. -/
public structure KexInitSpec where
  /-- 16-byte random cookie -/
  cookie : List UInt8
  /-- `kex_algorithms` name-list -/
  kexAlgs : List UInt8
  /-- `server_host_key_algorithms` name-list -/
  hostKeyAlgs : List UInt8
  /-- `encryption_algorithms_client_to_server` name-list -/
  encC2s : List UInt8
  /-- `encryption_algorithms_server_to_client` name-list -/
  encS2c : List UInt8
  /-- `mac_algorithms_client_to_server` name-list -/
  macC2s : List UInt8
  /-- `mac_algorithms_server_to_client` name-list -/
  macS2c : List UInt8
  /-- `compression_algorithms_client_to_server` name-list -/
  compC2s : List UInt8
  /-- `compression_algorithms_server_to_client` name-list -/
  compS2c : List UInt8
  /-- `languages_client_to_server` name-list -/
  langC2s : List UInt8
  /-- `languages_server_to_client` name-list -/
  langS2c : List UInt8
  /-- `first_kex_packet_follows` boolean (strict `0` or `1` on wire) -/
  firstFollows : Bool
  deriving DecidableEq, Repr

/-- Well-formedness of a `KexInitSpec`. This is proof-only evidence. -/
public structure KexInitSpec.WellFormed (k : KexInitSpec) : Prop where
  /-- cookie has 16 bytes -/
  cookieLen : k.cookie.length = 16
  /-- `kex_algorithms` fits in 4096 bytes -/
  kexLen : k.kexAlgs.length ≤ 4096
  /-- `server_host_key_algorithms` fits in 4096 bytes -/
  hkLen : k.hostKeyAlgs.length ≤ 4096
  /-- `encryption_algorithms_client_to_server` fits in 4096 bytes -/
  encC2sLen : k.encC2s.length ≤ 4096
  /-- `encryption_algorithms_server_to_client` fits in 4096 bytes -/
  encS2cLen : k.encS2c.length ≤ 4096
  /-- `mac_algorithms_client_to_server` fits in 4096 bytes -/
  macC2sLen : k.macC2s.length ≤ 4096
  /-- `mac_algorithms_server_to_client` fits in 4096 bytes -/
  macS2cLen : k.macS2c.length ≤ 4096
  /-- `compression_algorithms_client_to_server` fits in 4096 bytes -/
  compC2sLen : k.compC2s.length ≤ 4096
  /-- `compression_algorithms_server_to_client` fits in 4096 bytes -/
  compS2cLen : k.compS2c.length ≤ 4096
  /-- `languages_client_to_server` fits in 4096 bytes -/
  langC2sLen : k.langC2s.length ≤ 4096
  /-- `languages_server_to_client` fits in 4096 bytes -/
  langS2cLen : k.langS2c.length ≤ 4096

/-- Encode a `KexInitSpec` in canonical RFC 4253 §7.1 wire format. -/
@[expose]
public def encodeKexInitSpec : Parser.Format KexInitSpec := fun k =>
  [msgKexInit] ++
    k.cookie ++
    Parser.fmtLengthPrefixed k.kexAlgs ++
    Parser.fmtLengthPrefixed k.hostKeyAlgs ++
    Parser.fmtLengthPrefixed k.encC2s ++
    Parser.fmtLengthPrefixed k.encS2c ++
    Parser.fmtLengthPrefixed k.macC2s ++
    Parser.fmtLengthPrefixed k.macS2c ++
    Parser.fmtLengthPrefixed k.compC2s ++
    Parser.fmtLengthPrefixed k.compS2c ++
    Parser.fmtLengthPrefixed k.langC2s ++
    Parser.fmtLengthPrefixed k.langS2c ++
    Parser.fmtU8 (if k.firstFollows then 1 else 0) ++
    Parser.fmtBE 4 0

/-- Canonical parser for `SSH_MSG_KEXINIT` enforcing strict `0`/`1` boolean and `0` reserved. -/
@[expose]
public def kexInitP : Parser.Parser KexInitSpec := do
  let _ ← Parser.tag [msgKexInit]
  let cookie ← Parser.take 16
  let kexAlgs ← Parser.lengthPrefixed 4096
  let hostKeyAlgs ← Parser.lengthPrefixed 4096
  let encC2s ← Parser.lengthPrefixed 4096
  let encS2c ← Parser.lengthPrefixed 4096
  let macC2s ← Parser.lengthPrefixed 4096
  let macS2c ← Parser.lengthPrefixed 4096
  let compC2s ← Parser.lengthPrefixed 4096
  let compS2c ← Parser.lengthPrefixed 4096
  let langC2s ← Parser.lengthPrefixed 4096
  let langS2c ← Parser.lengthPrefixed 4096
  let ffByte ← Parser.u8
  Parser.guardP (ffByte == 0 || ffByte == 1)
  let reserved ← Parser.be4
  Parser.guardP (reserved == 0)
  pure ⟨cookie, kexAlgs, hostKeyAlgs, encC2s, encS2c, macC2s, macS2c, compC2s, compS2c,
    langC2s, langS2c, ffByte == 1⟩

/-- Decode a whole `SSH_MSG_KEXINIT` payload. -/
@[expose]
public def parseKexInitSpec (bs : List UInt8) : Option KexInitSpec :=
  Parser.within bs kexInitP

private theorem bindP_eq_some {α β : Type} {p : Parser.Parser α} {k : α → Parser.Parser β}
    {b r : List UInt8} {v : β} :
    Parser.bindP p k b = some (v, r) ↔ ∃ a r1, p b = some (a, r1) ∧ k a r1 = some (v, r) := by
  simp only [Parser.bindP]
  cases p b with
  | none => simp
  | some val => rcases val with ⟨a, r1⟩; exact ⟨fun h => ⟨a, r1, rfl, h⟩, fun ⟨_, _, h1, h2⟩ => by cases h1; exact h2⟩

private theorem guardP_eq_some {c : Bool} {b r : List UInt8} {u : Unit} :
    Parser.guardP c b = some (u, r) ↔ c = true ∧ r = b := by
  by_cases h : c = true <;> simp [Parser.guardP, h, eq_comm]

private theorem pureP_eq_some {α : Type} {a v : α} {b r : List UInt8} :
    Parser.pureP a b = some (v, r) ↔ a = v ∧ b = r := by simp [Parser.pureP]

private theorem bindP_some {α β : Type} {p : Parser.Parser α} {k : α → Parser.Parser β}
    {b r1 : List UInt8} {a : α} (h : p b = some (a, r1)) :
    Parser.bindP p k b = k a r1 := by
  simp [Parser.bindP, h]

private theorem bindP_guard_true {β : Type} {c : Bool} {k : Unit → Parser.Parser β}
    {b : List UInt8} (hc : c = true) :
    Parser.bindP (Parser.guardP c) k b = k () b := by
  simp [Parser.bindP, Parser.guardP, hc]

/-- `kexInitP` is `Parser.Canonical` with respect to `encodeKexInitSpec`. -/
public theorem canonical_kexInitP : Parser.Canonical kexInitP encodeKexInitSpec := by
  intro bs k tail h
  simp only [kexInitP, Parser.parser_bind, Parser.parser_pure] at h
  rcases bindP_eq_some.mp h with ⟨_, r0, ht, s0⟩
  rcases bindP_eq_some.mp s0 with ⟨cookie, r1, hc, s1⟩
  rcases bindP_eq_some.mp s1 with ⟨kexAlgs, r2, h1, s2⟩
  rcases bindP_eq_some.mp s2 with ⟨hostKeyAlgs, r3, h2, s3⟩
  rcases bindP_eq_some.mp s3 with ⟨encC2s, r4, h3, s4⟩
  rcases bindP_eq_some.mp s4 with ⟨encS2c, r5, h4, s5⟩
  rcases bindP_eq_some.mp s5 with ⟨macC2s, r6, h5, s6⟩
  rcases bindP_eq_some.mp s6 with ⟨macS2c, r7, h6, s7⟩
  rcases bindP_eq_some.mp s7 with ⟨compC2s, r8, h7, s8⟩
  rcases bindP_eq_some.mp s8 with ⟨compS2c, r9, h8, s9⟩
  rcases bindP_eq_some.mp s9 with ⟨langC2s, r10, h9, s10⟩
  rcases bindP_eq_some.mp s10 with ⟨langS2c, r11, h10, s11⟩
  rcases bindP_eq_some.mp s11 with ⟨ffByte, r12, hff, s12⟩
  rcases bindP_eq_some.mp s12 with ⟨_, r12', hg1, s13⟩
  rcases guardP_eq_some.mp hg1 with ⟨hffValid, hr12'⟩
  subst hr12'
  rcases bindP_eq_some.mp s13 with ⟨reserved, r13, hres, s14⟩
  rcases bindP_eq_some.mp s14 with ⟨_, r13', hg2, s15⟩
  rcases guardP_eq_some.mp hg2 with ⟨hres0, hr13'⟩
  subst hr13'
  rcases pureP_eq_some.mp s15 with ⟨rfl, rfl⟩
  have hresEq : reserved = 0 := beq_iff_eq.mp hres0
  have hffEq : ffByte = (if (ffByte == 1) then 1 else 0) := by
    rcases Bool.or_eq_true_iff.mp hffValid with h0 | h1b
    · have hb0 : ffByte = 0 := beq_iff_eq.mp h0; subst hb0; rfl
    · have hb1 : ffByte = 1 := beq_iff_eq.mp h1b; subst hb1; rfl
  rw [Parser.canonical_tag [msgKexInit] bs () r0 ht,
      Parser.canonical_take 16 r0 cookie r1 hc,
      Parser.canonical_lengthPrefixed 4096 r1 kexAlgs r2 h1,
      Parser.canonical_lengthPrefixed 4096 r2 hostKeyAlgs r3 h2,
      Parser.canonical_lengthPrefixed 4096 r3 encC2s r4 h3,
      Parser.canonical_lengthPrefixed 4096 r4 encS2c r5 h4,
      Parser.canonical_lengthPrefixed 4096 r5 macC2s r6 h5,
      Parser.canonical_lengthPrefixed 4096 r6 macS2c r7 h6,
      Parser.canonical_lengthPrefixed 4096 r7 compC2s r8 h7,
      Parser.canonical_lengthPrefixed 4096 r8 compS2c r9 h8,
      Parser.canonical_lengthPrefixed 4096 r9 langC2s r10 h9,
      Parser.canonical_lengthPrefixed 4096 r10 langS2c r11 h10,
      Parser.canonical_u8 r11 ffByte r12' hff,
      Parser.canonical_be4 r12' reserved r13' hres, hresEq, hffEq]
  simp [encodeKexInitSpec, Parser.fmtTag, List.append_assoc]

/-- Every wire input accepted by `parseKexInitSpec` equals `encodeKexInitSpec k`. -/
public theorem parseKexInitSpec_canonical {bs : List UInt8} {k : KexInitSpec}
    (h : parseKexInitSpec bs = some k) : bs = encodeKexInitSpec k :=
  Parser.canonical_within canonical_kexInitP h

/-- `parseKexInitSpec` lifted to a whole-input `Parser` is `Parser.Canonical`. -/
public theorem canonical_parseKexInitSpec :
    Parser.Canonical (fun bs => (parseKexInitSpec bs).map (·, [])) encodeKexInitSpec := by
  intro bs k tail h
  cases hp : parseKexInitSpec bs with
  | none => simp [hp] at h
  | some k' =>
    simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simpa using parseKexInitSpec_canonical hp

/-- Two byte lists that decode to the same `KexInitSpec` are identical. -/
public theorem parseKexInitSpec_unique {b₁ b₂ : List UInt8} {k : KexInitSpec}
    (h₁ : parseKexInitSpec b₁ = some k) (h₂ : parseKexInitSpec b₂ = some k) : b₁ = b₂ :=
  Parser.canonical_unique canonical_parseKexInitSpec (v := k) (by simp [h₁]) (by simp [h₂])

/-- `parseKexInitSpec` rejects trailing bytes appended to a valid `KexInitSpec`. -/
public theorem parseKexInitSpec_no_trailing {b extra : List UInt8} {k : KexInitSpec}
    (h₁ : parseKexInitSpec b = some k) (h₂ : parseKexInitSpec (b ++ extra) = some k) :
    extra = [] :=
  Parser.canonical_no_trailing canonical_parseKexInitSpec (b := b) (v := k)
    (by simp [h₁]) (by simp [h₂])

/-- `parseKexInitSpec` inverts `encodeKexInitSpec` on every well-formed `KexInitSpec`. -/
public theorem parseKexInitSpec_encodeKexInitSpec {k : KexInitSpec} (hwf : k.WellFormed) :
    parseKexInitSpec (encodeKexInitSpec k) = some k := by
  rw [parseKexInitSpec, Parser.within_some]
  simp only [encodeKexInitSpec, kexInitP, Parser.parser_bind, Parser.parser_pure, List.append_assoc]
  rw [show [msgKexInit] = Parser.fmtTag [msgKexInit] () by rfl,
      bindP_some (Parser.tag_append _ _),
      bindP_some (Parser.take_append 16 k.cookie _ hwf.cookieLen),
      bindP_some (Parser.lengthPrefixed_fmt 4096 _ _ hwf.kexLen (by have := hwf.kexLen; omega)),
      bindP_some (Parser.lengthPrefixed_fmt 4096 _ _ hwf.hkLen (by have := hwf.hkLen; omega)),
      bindP_some (Parser.lengthPrefixed_fmt 4096 _ _ hwf.encC2sLen (by have := hwf.encC2sLen; omega)),
      bindP_some (Parser.lengthPrefixed_fmt 4096 _ _ hwf.encS2cLen (by have := hwf.encS2cLen; omega)),
      bindP_some (Parser.lengthPrefixed_fmt 4096 _ _ hwf.macC2sLen (by have := hwf.macC2sLen; omega)),
      bindP_some (Parser.lengthPrefixed_fmt 4096 _ _ hwf.macS2cLen (by have := hwf.macS2cLen; omega)),
      bindP_some (Parser.lengthPrefixed_fmt 4096 _ _ hwf.compC2sLen (by have := hwf.compC2sLen; omega)),
      bindP_some (Parser.lengthPrefixed_fmt 4096 _ _ hwf.compS2cLen (by have := hwf.compS2cLen; omega)),
      bindP_some (Parser.lengthPrefixed_fmt 4096 _ _ hwf.langC2sLen (by have := hwf.langC2sLen; omega)),
      bindP_some (Parser.lengthPrefixed_fmt 4096 _ _ hwf.langS2cLen (by have := hwf.langS2cLen; omega))]
  cases hff : k.firstFollows
  · simp only [Parser.fmtU8, List.singleton_append]
    rw [bindP_some (Parser.u8_cons _ _)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [bindP_guard_true (by decide),
      ← List.append_nil (Parser.fmtBE 4 0),
      bindP_some (Parser.be4_encode 0 (by decide) []),
      bindP_guard_true (by decide)]
    simp [Parser.pureP, ← hff]
  · simp only [Parser.fmtU8, List.singleton_append]
    rw [bindP_some (Parser.u8_cons _ _)]
    simp only [↓reduceIte]
    rw [bindP_guard_true (by decide),
      ← List.append_nil (Parser.fmtBE 4 0),
      bindP_some (Parser.be4_encode 0 (by decide) []),
      bindP_guard_true (by decide)]
    simp [Parser.pureP, ← hff]

/-- `kexInitP` inverts `encodeKexInitSpec` on every well-formed `KexInitSpec` followed by `tail`. -/
public theorem kexInitP_encodeKexInitSpec {k : KexInitSpec} (tail : List UInt8)
    (hwf : k.WellFormed) :
    kexInitP (encodeKexInitSpec k ++ tail) = some (k, tail) := by
  simp only [encodeKexInitSpec, kexInitP, Parser.parser_bind, Parser.parser_pure, List.append_assoc]
  rw [show [msgKexInit] = Parser.fmtTag [msgKexInit] () by rfl,
      bindP_some (Parser.tag_append _ _),
      bindP_some (Parser.take_append 16 k.cookie _ hwf.cookieLen),
      bindP_some (Parser.lengthPrefixed_fmt 4096 _ _ hwf.kexLen (by have := hwf.kexLen; omega)),
      bindP_some (Parser.lengthPrefixed_fmt 4096 _ _ hwf.hkLen (by have := hwf.hkLen; omega)),
      bindP_some (Parser.lengthPrefixed_fmt 4096 _ _ hwf.encC2sLen (by have := hwf.encC2sLen; omega)),
      bindP_some (Parser.lengthPrefixed_fmt 4096 _ _ hwf.encS2cLen (by have := hwf.encS2cLen; omega)),
      bindP_some (Parser.lengthPrefixed_fmt 4096 _ _ hwf.macC2sLen (by have := hwf.macC2sLen; omega)),
      bindP_some (Parser.lengthPrefixed_fmt 4096 _ _ hwf.macS2cLen (by have := hwf.macS2cLen; omega)),
      bindP_some (Parser.lengthPrefixed_fmt 4096 _ _ hwf.compC2sLen (by have := hwf.compC2sLen; omega)),
      bindP_some (Parser.lengthPrefixed_fmt 4096 _ _ hwf.compS2cLen (by have := hwf.compS2cLen; omega)),
      bindP_some (Parser.lengthPrefixed_fmt 4096 _ _ hwf.langC2sLen (by have := hwf.langC2sLen; omega)),
      bindP_some (Parser.lengthPrefixed_fmt 4096 _ _ hwf.langS2cLen (by have := hwf.langS2cLen; omega))]
  cases hff : k.firstFollows
  · simp only [Parser.fmtU8, List.singleton_append]
    rw [bindP_some (Parser.u8_cons _ _)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [bindP_guard_true (by decide),
      bindP_some (Parser.be4_encode 0 (by decide) tail),
      bindP_guard_true (by decide)]
    simp [Parser.pureP, ← hff]
  · simp only [Parser.fmtU8, List.singleton_append]
    rw [bindP_some (Parser.u8_cons _ _)]
    simp only [↓reduceIte]
    rw [bindP_guard_true (by decide),
      bindP_some (Parser.be4_encode 0 (by decide) tail),
      bindP_guard_true (by decide)]
    simp [Parser.pureP, ← hff]

/-- Bundled `WireCodec` for `SSH_MSG_KEXINIT` payloads. -/
public def kexInitCodec : Codec.WireCodec KexInitSpec where
  WellFormed := KexInitSpec.WellFormed
  encode := encodeKexInitSpec
  parse := kexInitP
  canonical := canonical_kexInitP
  roundTrip := fun _ tail hwf => kexInitP_encodeKexInitSpec tail hwf

/-! ### Canonical `SSH_MSG_KEX_HYBRID_REPLY` (31) wire specification -/

/-- Decoded `SSH_MSG_KEX_HYBRID_REPLY` (31) payload `(K_S, Q_S, sigBlob)`. This is proof-only data. -/
public structure KexReplySpec where
  /-- Host public-key blob `K_S`. -/
  ks : List UInt8
  /-- Server ephemeral hybrid key/ciphertext `Q_S`. -/
  qs : List UInt8
  /-- Server Ed25519 signature blob over exchange hash `H`. -/
  sigBlob : List UInt8
  deriving DecidableEq, Repr

/-- Well-formedness of a `KexReplySpec` within packet bounds. -/
@[expose]
public def KexReplySpec.WellFormed (r : KexReplySpec) : Prop :=
  r.ks.length ≤ 4096 ∧ r.qs.length ≤ 4096 ∧ r.sigBlob.length ≤ 4096

/-- Encode a `KexReplySpec` in canonical SSH wire format (`byte 31 || string K_S || string Q_S ||
string sigBlob`). -/
@[expose]
public def encodeKexReplySpec : Parser.Format KexReplySpec := fun r =>
  [(31 : UInt8)] ++
    Parser.fmtLengthPrefixed r.ks ++
    Parser.fmtLengthPrefixed r.qs ++
    Parser.fmtLengthPrefixed r.sigBlob

/-- Canonical parser for `SSH_MSG_KEX_HYBRID_REPLY` (31). -/
@[expose]
public def kexReplyP : Parser.Parser KexReplySpec := do
  let _ ← Parser.tag [(31 : UInt8)]
  let ks ← Parser.lengthPrefixed 4096
  let qs ← Parser.lengthPrefixed 4096
  let sigBlob ← Parser.lengthPrefixed 4096
  Parser.pureP ⟨ks, qs, sigBlob⟩

/-- `kexReplyP` is `Parser.Canonical` with respect to `encodeKexReplySpec`. -/
public theorem canonical_kexReplyP : Parser.Canonical kexReplyP encodeKexReplySpec := by
  intro bs r tail h
  unfold kexReplyP at h
  simp only [Parser.parser_bind] at h
  rcases bindP_eq_some.mp h with ⟨_, _, htag, h1⟩
  rcases bindP_eq_some.mp h1 with ⟨ks, _, hks, h2⟩
  rcases bindP_eq_some.mp h2 with ⟨qs, _, hqs, h3⟩
  rcases bindP_eq_some.mp h3 with ⟨sigBlob, _, hsig, hpure⟩
  simp only [Parser.pureP, Option.some.injEq, Prod.mk.injEq] at hpure
  rcases hpure with ⟨rfl, rfl⟩
  rw [Parser.canonical_tag [(31 : UInt8)] bs () _ htag,
      Parser.canonical_lengthPrefixed 4096 _ ks _ hks,
      Parser.canonical_lengthPrefixed 4096 _ qs _ hqs,
      Parser.canonical_lengthPrefixed 4096 _ sigBlob _ hsig]
  simp [encodeKexReplySpec, Parser.fmtTag, List.append_assoc]

/-- `kexReplyP` inverts `encodeKexReplySpec` on every well-formed `KexReplySpec` followed by
`tail`. -/
public theorem kexReplyP_encodeKexReplySpec {r : KexReplySpec} (tail : List UInt8)
    (hwf : r.WellFormed) :
    kexReplyP (encodeKexReplySpec r ++ tail) = some (r, tail) := by
  simp only [encodeKexReplySpec, kexReplyP, Parser.parser_bind, List.append_assoc]
  rw [show [(31 : UInt8)] = Parser.fmtTag [(31 : UInt8)] () by rfl,
      bindP_some (Parser.tag_append _ _),
      bindP_some (Parser.lengthPrefixed_fmt 4096 _ _ hwf.1 (by have := hwf.1; omega)),
      bindP_some (Parser.lengthPrefixed_fmt 4096 _ _ hwf.2.1 (by have := hwf.2.1; omega)),
      bindP_some (Parser.lengthPrefixed_fmt 4096 _ _ hwf.2.2 (by have := hwf.2.2; omega))]
  simp [Parser.pureP]

/-- Bundled `WireCodec` for `SSH_MSG_KEX_HYBRID_REPLY` (31). -/
public def kexReplyCodec : Codec.WireCodec KexReplySpec where
  WellFormed := KexReplySpec.WellFormed
  encode := encodeKexReplySpec
  parse := kexReplyP
  canonical := canonical_kexReplyP
  roundTrip := fun _ tail hwf => kexReplyP_encodeKexReplySpec tail hwf

/-! ### `strict-kex` negotiation, misguess skip, and no-downgrade (`A3.1`) -/

/-- OpenSSH `strict-kex` client capability token (`kex-strict-c-v00@openssh.com`). -/
@[expose]
public def strictKexClientTok : List UInt8 :=
  #b"kex-strict-c-v00@openssh.com".toList

/-- OpenSSH `strict-kex` server capability token (`kex-strict-s-v00@openssh.com`). -/
@[expose]
public def strictKexServerTok : List UInt8 :=
  #b"kex-strict-s-v00@openssh.com".toList

/-- Check whether the client `kex_algorithms` list advertises `strict-kex`. -/
@[expose]
public def hasStrictKexClient (cKex : List UInt8) : Bool :=
  tokPos cKex strictKexClientTok < cKex.length

/-- Check whether the server `kex_algorithms` list advertises `strict-kex`. -/
@[expose]
public def hasStrictKexServer (sKex : List UInt8) : Bool :=
  tokPos sKex strictKexServerTok < sKex.length

/-- Both endpoints must advertise their respective `strict-kex` pseudo-algorithms. -/
@[expose]
public def negotiateStrictKex (cKex sKex : List UInt8) : Bool :=
  hasStrictKexClient cKex && hasStrictKexServer sKex

/-- Under `strict-kex`, packet sequence numbers reset to `0` at `NEWKEYS`. -/
@[expose]
public def strictKexResetSeq (strict : Bool) (seq : Nat) : Nat :=
  if strict then 0 else seq

/-- Under `strict-kex`, `SSH_MSG_IGNORE` (2), `SSH_MSG_UNIMPLEMENTED` (3), and
`SSH_MSG_DEBUG` (4) are forbidden prior to `NEWKEYS`. -/
@[expose]
public def strictKexAllowsPreNewKeys (strict : Bool) (msgType : UInt8) : Bool :=
  if strict then
    msgType == msgKexInit || msgType == msgKexDhInit || msgType == 31 || msgType == 21
  else true

/-- Under `strict-kex`, `SSH_MSG_IGNORE` (2), `SSH_MSG_UNIMPLEMENTED` (3), and
`SSH_MSG_DEBUG` (4) are rejected before `NEWKEYS`, and sequence numbers reset to `0`. -/
public theorem strictKex_prefix_truncation_rejected (seq : Nat) :
    strictKexAllowsPreNewKeys true 2 = false ∧
      strictKexAllowsPreNewKeys true 3 = false ∧
      strictKexAllowsPreNewKeys true 4 = false ∧
      strictKexResetSeq true seq = 0 := by
  exact ⟨by decide, by decide, by decide, rfl⟩

/-- Whether the receiver must skip one optimistic `KEX` packet due to a `first_kex_packet_follows`
misguess. -/
@[expose]
public def shouldSkipFirstKexPacket (nk : NegotiatedKex) : Bool :=
  !nk.guessOk

/-- Pure predicate for skipping one optimistic KEX packet when `first_kex_packet_follows` is set
and the guessed algorithm does not match. -/
@[expose]
public def firstKexFollowsMisguessSkip (firstFollows guessOk : Bool) : Bool :=
  firstFollows && !guessOk

/-- When `cv.firstFollows = true` and the client's first KEX/hostkey guess does not match both
endpoints' first entries, `kex` sets `shouldSkipFirstKexPacket nk = true`. -/
public theorem kex_firstFollows_skip {cPkt sPkt : List UInt8} {cv sv : KexInitView}
    {nk : NegotiatedKex} (hk : kex cPkt sPkt cv sv = some nk)
    (hf : cv.firstFollows = true)
    (hmis : !(bothFirst (sliceSpan cPkt cv.kex) (sliceSpan sPkt sv.kex) (kexTok nk.kex) &&
      bothFirst (sliceSpan cPkt cv.hostKey) (sliceSpan sPkt sv.hostKey) (hkTok nk.hostKey)) = true) :
    shouldSkipFirstKexPacket nk = true := by
  unfold kex at hk
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hk
  rcases hk with ⟨kAlg, _, hkAlg, _, c2s, _, s2c, _, hnk⟩
  cases hnk
  simp_all [shouldSkipFirstKexPacket]

/-- Policy predicate requiring the strongest post-quantum hybrid KEX, Ed25519 host key, and
ChaCha20-Poly1305 AEAD in both directions. -/
@[expose]
public def requireStrongSuite (nk : NegotiatedKex) : Bool :=
  nk.kex == .mlkem768x25519 &&
    nk.hostKey == .sshEd25519 &&
    nk.c2s.cipher == .chacha20Poly1305 &&
    nk.s2c.cipher == .chacha20Poly1305

/-- Client-preference invariant for `pick2`: the chosen token appears in both lists, and if
the preferred first token `t0` appears in both lists then `isFirst = true`. -/
public theorem pick2_client_first {c s t0 t1 : List UInt8} {isFirst : Bool}
    (h : pick2 c s t0 t1 = some isFirst) :
    let sel := if isFirst then t0 else t1
    tokPos c sel < c.length ∧
      tokPos s sel < s.length ∧
      ((tokPos c t0 < c.length ∧ tokPos s t0 < s.length ∧
        (tokPos c t0 ≤ tokPos c t1 ∨ !(tokPos c t1 < c.length && tokPos s t1 < s.length))) →
          isFirst = true) := by
  have hle0 : tokPos c t0 ≤ c.length := (tokPosAux_spec c t0 c.length).1
  have hle1 : tokPos c t1 ≤ c.length := (tokPosAux_spec c t1 c.length).1
  unfold pick2 candPos at h
  by_cases hs0 : tokPos s t0 < s.length <;> by_cases hs1 : tokPos s t1 < s.length <;>
    simp only [hs0, hs1, ↓reduceIte] at h
  · split at h
    · simp at h
    · rename_i hnot
      simp only [Option.some.injEq] at h
      subst isFirst
      simp only [Bool.and_eq_true, beq_iff_eq, not_and] at hnot
      by_cases h01 : tokPos c t0 ≤ tokPos c t1
      · have hc0 : tokPos c t0 < c.length := by
          by_cases hlt : tokPos c t0 < c.length
          · exact hlt
          · exact absurd (by omega) (hnot (by omega))
        simp [h01, hc0, hs0]
      · have hc1 : tokPos c t1 < c.length := by omega
        simp [h01, hc1, hs1, hs0]
  · split at h
    · simp at h
    · rename_i hnot
      simp only [Option.some.injEq] at h
      subst isFirst
      simp only [Bool.and_eq_true, beq_iff_eq, not_and] at hnot
      have hc0 : tokPos c t0 < c.length := by
        by_cases hlt : tokPos c t0 < c.length
        · exact hlt
        · exact absurd trivial (hnot (by omega))
      have : tokPos c t0 ≤ c.length := by omega
      simp [this, hc0, hs0]
  · split at h
    · simp at h
    · rename_i hnot
      simp only [Option.some.injEq] at h
      subst isFirst
      simp only [Bool.and_eq_true, beq_iff_eq, not_and] at hnot
      have hc1 : tokPos c t1 < c.length := by
        by_cases hlt : tokPos c t1 < c.length
        · exact hlt
        · exact absurd (by omega) (hnot trivial)
      have : ¬(c.length ≤ tokPos c t1) := by omega
      simp [this, hc1, hs1, hs0]
  · simp at h

/-- No-downgrade property for `Spec.kex`: every negotiated algorithm is present in both client and
server lists, and when both sides support `mlkem768x25519-sha256` / `ssh-ed25519`, those
strongest algorithms are selected without downgrade. -/
public theorem negotiatedKex_no_downgrade {cPkt sPkt : List UInt8} {cv sv : KexInitView}
    {nk : NegotiatedKex} (hk : kex cPkt sPkt cv sv = some nk) :
    let c0 := sliceSpan cPkt cv.kex
    let s0 := sliceSpan sPkt sv.kex
    let c1 := sliceSpan cPkt cv.hostKey
    let s1 := sliceSpan sPkt sv.hostKey
    tokPos c0 (kexTok nk.kex) < c0.length ∧
      tokPos s0 (kexTok nk.kex) < s0.length ∧
      tokPos c1 (hkTok nk.hostKey) < c1.length ∧
      tokPos s1 (hkTok nk.hostKey) < s1.length ∧
      ((tokPos c0 (kexTok .mlkem768x25519) < c0.length ∧
        tokPos s0 (kexTok .mlkem768x25519) < s0.length ∧
        (tokPos c0 (kexTok .mlkem768x25519) ≤ tokPos c0 (kexTok .curve25519) ∨
          !(tokPos c0 (kexTok .curve25519) < c0.length &&
            tokPos s0 (kexTok .curve25519) < s0.length))) → nk.kex = .mlkem768x25519) ∧
      ((tokPos c1 (hkTok .sshEd25519) < c1.length ∧
        tokPos s1 (hkTok .sshEd25519) < s1.length ∧
        (tokPos c1 (hkTok .sshEd25519) ≤ tokPos c1 (hkTok .mldsa65) ∨
          !(tokPos c1 (hkTok .mldsa65) < c1.length &&
            tokPos s1 (hkTok .mldsa65) < s1.length))) → nk.hostKey = .sshEd25519) := by
  unfold kex at hk
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hk
  rcases hk with ⟨kAlg, hkAlg, hkHost, hhost, _, _, _, _, rfl⟩
  unfold pickKexSpec at hkAlg
  unfold pickHkSpec at hhost
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hkAlg hhost
  rcases hkAlg with ⟨isMl, hpickKex, rfl⟩
  rcases hhost with ⟨isEd, hpickHk, rfl⟩
  have h1 := pick2_client_first hpickKex
  have h2 := pick2_client_first hpickHk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases isMl <;> exact h1.1
  · cases isMl <;> exact h1.2.1
  · cases isEd <;> exact h2.1
  · cases isEd <;> exact h2.2.1
  · intro hboth; simp [h1.2.2 hboth]
  · intro hboth; simp [h2.2.2 hboth]

/-- `requireStrongSuite nk = true` implies exact suite selection without downgrade. -/
public theorem requireStrongSuite_implies {nk : NegotiatedKex} (h : requireStrongSuite nk = true) :
    nk.kex = .mlkem768x25519 ∧
      nk.hostKey = .sshEd25519 ∧
      nk.c2s.cipher = .chacha20Poly1305 ∧
      nk.s2c.cipher = .chacha20Poly1305 := by
  simp only [requireStrongSuite, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

@[expose]
public def UserAuthReqOk (pkt : List UInt8) (v : UserAuthView) : Prop :=
  pkt[0]? = some msgUserAuthReq ∧
    OkSpan pkt.length v.user ∧
    OkSpan pkt.length v.service ∧
    OkSpan pkt.length v.alg ∧
    OkSpan pkt.length v.blob ∧
    OkSpan pkt.length v.extra ∧
    SpanOk pkt.length ⟨v.service.off + v.service.len + 4, (methodTok v.method).length⟩ ∧
    sliceSpan pkt ⟨v.service.off + v.service.len + 4, (methodTok v.method).length⟩ =
      methodTok v.method ∧
    (v.method = .password → v.flag = false ∧ v.blob.len ≤ maxSecretBytes)

end Spec

theorem getElem_toVector {α : Type} (s : Slice α) (i : Nat) (h : i < s.toList.length) :
    s.toVector[i] = s.toList[i] :=
  rfl

@[local grind =]
theorem range_length (n : Nat) : ({ lo := 0, hi := n } : Range usize).toList.length = n := by
  simp [Range.toList]

private theorem fmtBE4_mask (v : UInt64) :
    encodeBE 4 (v &&& 0xFFFFFFFF).toNat = encodeBE 4 (v.toNat % 2 ^ 32) := by
  rw [UInt64.toNat_and, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem fmtLengthPrefixed_map_toNat (bs : List UInt8) :
    (Parser.fmtLengthPrefixed bs).map UInt8.toNat = Spec.sshStr (bs.map UInt8.toNat) := by
  simp [Parser.fmtLengthPrefixed, Spec.sshStr, Spec.u32, Parser.fmtBE]

private theorem be4_sub_slice {d x : Slice UInt8} {hi₀ lo lo' v : Nat} {w : Window 0 hi₀}
    {w' : Window w.lo w.hi} (hbe : Parser.be4 (Window.rest x w) = some (v, Window.rest x w'))
    (hsub :
      if lo = 0 ∧ lo + 4 - lo = d.toList.length then x.toList = d.toList
      else x.toList = (d.toList.drop lo).take (lo + 4 - lo))
    (hle : lo + 4 ≤ d.toList.length) (hlo : w.lo = 0) (hhi : w.hi = 4) (hlo_eq : lo = lo') :
    v = decodeBE ((d.toList.drop lo').take 4) := by
  subst hlo_eq
  have hlen := Codec.sub_slice_len_eq hsub hle
  have hwr : Window.rest x w = x.toList := by
    simp only [Window.rest, hlo, hhi, List.drop_zero]
    exact List.take_of_length_le (by omega)
  rw [Parser.be4_eq_some, hwr, Codec.slice_sub_eq_take_simp d x lo 4 hle hsub, List.take_take,
    Nat.min_self] at hbe
  exact hbe.2.1.symm

private theorem be4_sub_slice_none {d x : Slice UInt8} {hi₀ lo : Nat} {w : Window 0 hi₀}
    (hnone : Parser.be4 (Window.rest x w) = none)
    (hsub :
      if lo = 0 ∧ lo + 4 - lo = d.toList.length then x.toList = d.toList
      else x.toList = (d.toList.drop lo).take (lo + 4 - lo))
    (hle : lo + 4 ≤ d.toList.length) (hlo : w.lo = 0) (hhi : w.hi = 4) : False := by
  have hlen := Codec.sub_slice_len_eq hsub hle
  have hwr : Window.rest x w = x.toList := by
    simp only [Window.rest, hlo, hhi, List.drop_zero]
    exact List.take_of_length_le (by omega)
  rw [Parser.be4_eq_none, hwr, hlen] at hnone
  omega

private theorem tag_sub_slice {d x : Slice UInt8} {lit : List UInt8} {hi₀ lo lo' : Nat}
    {w : Window 0 hi₀} {w' : Window w.lo w.hi}
    (htag : Parser.tag lit (Window.rest x w) = some ((), Window.rest x w'))
    (hsub :
      if lo = 0 ∧ lo + lit.length - lo = d.toList.length then x.toList = d.toList
      else x.toList = (d.toList.drop lo).take (lo + lit.length - lo))
    (hle : lo + lit.length ≤ d.toList.length) (hlo : w.lo = 0) (hhi : w.hi = lit.length)
    (hlo_eq : lo = lo') : (d.toList.drop lo').take lit.length = lit := by
  subst hlo_eq
  have hlen := Codec.sub_slice_len_eq hsub hle
  have hwr : Window.rest x w = x.toList := by
    simp only [Window.rest, hlo, hhi, List.drop_zero]
    exact List.take_of_length_le (by omega)
  have h1 := ((Parser.tag_eq_some _ _ _).mp htag).1
  have h2 := ((Parser.isPrefixOf_iff_take _ _).mp h1).2
  rw [hwr, Codec.slice_sub_eq_take_simp d x lo lit.length hle hsub, List.take_take,
    Nat.min_self] at h2
  exact h2

private theorem tag_sub_slice_ed25519 {d x : Slice UInt8} {lit : List UInt8} {hi₀ lo : Nat}
    {w : Window 0 hi₀} {w' : Window w.lo w.hi}
    (htag : Parser.tag lit (Window.rest x w) = some ((), Window.rest x w'))
    (hlit : lit = #b"ssh-ed25519".toList)
    (hsub :
      if lo = 0 ∧ lo + 11 - lo = d.toList.length then x.toList = d.toList
      else x.toList = (d.toList.drop lo).take (lo + 11 - lo))
    (hle : lo + 11 ≤ d.toList.length) (hlo : w.lo = 0) (hhi : w.hi = 11) (hlo_eq : lo = 4) :
    (d.toList.drop 4).take 11 = #b"ssh-ed25519".toList := by
  subst hlit
  exact tag_sub_slice htag hsub hle hlo hhi hlo_eq

private theorem u8_sub_slice {d x : Slice UInt8} {hi₀ lo : Nat} {b : UInt8} {w : Window 0 hi₀}
    {w' : Window w.lo w.hi} (hu : Parser.u8 (Window.rest x w) = some (b, Window.rest x w'))
    (hsub :
      if lo = 0 ∧ lo + 1 - lo = d.toList.length then x.toList = d.toList
      else x.toList = (d.toList.drop lo).take (lo + 1 - lo))
    (hlo0 : lo = 0) (hle : 1 ≤ d.toList.length) (hlo : w.lo = 0) (hhi : w.hi = 1) :
    d.toList[0]? = some b := by
  subst hlo0
  have hlen := Codec.sub_slice_len_eq hsub (by omega)
  have hwr : Window.rest x w = x.toList := by
    simp only [Window.rest, hlo, hhi, List.drop_zero]
    exact List.take_of_length_le (by omega)
  rw [Parser.u8_eq_some, hwr, Codec.slice_sub_eq_take_simp d x 0 1 (by omega) hsub,
    List.drop_zero] at hu
  cases hd : d.toList with
  | nil => simp [hd] at hu
  | cons head tail =>
    simp [hd] at hu
    exact congrArg some hu.1

theorem sliceSpan_len (buf : List UInt8) (off len : Nat) (h : off + len ≤ buf.length) :
    (Spec.sliceSpan buf ⟨off, len⟩).length = len := by
  simp only [Spec.sliceSpan, List.length_take, List.length_drop]
  omega

private theorem take_eq_len_of_le {α : Type} {xs rhs : List α} {off len : Nat}
    (h : List.take len (List.drop off xs) = rhs) (hle : off + len ≤ xs.length) :
    len = rhs.length := by
  have hl := congrArg List.length h
  simp only [List.length_take, List.length_drop] at hl
  omega

section WireWriters

set_option mp.constantTime true
variable {ℓ : Secrecy}

-- Write `v` as four big-endian bytes into a writer buffer via `Codec.writeBE4`.
set_option mp.autoProve false in
public mp def putU32 (w : &mut Writer (Labeled ℓ UInt8)) (v : UInt64) requires
  w.pos + 4 ≤ w.end ensures
  w'.written = w.written ++ Spec.u32 (v % 2 ^ 32) ∧ w'.pos = w.pos + 4 ∧ w'.end = w.end : Unit :=
  Codec.writeBE4 (&mut w) (v &&& 0xFFFFFFFF)

mp prove putU32 by
  mp_vcgen
  all_goals try have := w.inside
  all_goals try have := w_data.bounded
  all_goals have := sizeMax_eq
  all_goals
    simp only [putU32.Pre, putU32.Post, Codec.writeBE4.Pre, Codec.writeBE4.Post, Window.pos,
      Window.end, Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector,
      Slice.toList_ofVector, Vector.length_toList, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
      and_self, ↓reduceIte] at *
  all_goals try omega
  all_goals
    try
      rw [UInt64.toNat_and, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      omega
  all_goals
    try
      have := congrArg List.length (by assumption)
      omega
  case post =>
    have hw := h_writeBE4.1.1
    simp_all only [written_map, List.map_append, Spec.u32, Parser.fmtBE, fmtBE4_mask, and_self]

-- Write a length-prefixed SSH string with compatible secrecy label via `Codec.writeLengthPrefixed`.
set_option mp.autoProve false in
public mp def putSshStr (w : &mut Writer (Labeled ℓ UInt8)) (src : &[Labeled ℓ UInt8]) requires
  w.pos + 4 + src.len ≤ w.end ensures
  w'.written = w.written ++ Spec.sshStr (src.toList.map UInt8.toNat) ∧
    w'.pos = w.pos + 4 + src.len ∧ w'.end = w.end :
  Unit := Codec.writeLengthPrefixed (&mut w) src

mp prove putSshStr by
  mp_vcgen
  all_goals try have := w.inside
  all_goals try have := src.bounded
  all_goals have := sizeMax_eq
  all_goals
    simp only [putSshStr.Pre, putSshStr.Post, Codec.writeLengthPrefixed.Pre,
      Codec.writeLengthPrefixed.Post, Window.pos, Window.end, Window.start_lo, Window.start_hi,
      Slice.len, Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList, Nat.sub_zero,
      Nat.add_zero, Nat.zero_add, and_self, ↓reduceIte] at *
  all_goals try omega
  all_goals try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
  all_goals
    mp_split_hyps
    rw [written_map, written_map]
    simp_all only [List.map_append, fmtLengthPrefixed_map_toNat, and_self]

-- Serialize the exchange hash `H` preimage for `mlkem768x25519-sha256` without leaking `rawK`.
set_option mp.autoProve false in
public mp def buildHybridKexTranscript (vc vs ic is ks qc qs : &[UInt8]) (rawK : &[Secret UInt8])
  (w : &mut Writer (Secret UInt8)) requires
  w.pos + 32 + vc.len + vs.len + ic.len + is.len + ks.len + qc.len + qs.len + rawK.len ≤
    w.end ensures
  w'.written =
    w.written ++
      Spec.exchangeTranscript .mlkem768x25519 (vc.toList.map UInt8.toNat)
        (vs.toList.map UInt8.toNat) (ic.toList.map UInt8.toNat) (is.toList.map UInt8.toNat)
        (ks.toList.map UInt8.toNat) (qc.toList.map UInt8.toNat) (qs.toList.map UInt8.toNat)
        (rawK.toList.map UInt8.toNat) :
  Unit := do
  Codec.writeLengthPrefixed (&mut w) vc
  Codec.writeLengthPrefixed (&mut w) vs
  Codec.writeLengthPrefixed (&mut w) ic
  Codec.writeLengthPrefixed (&mut w) is
  Codec.writeLengthPrefixed (&mut w) ks
  Codec.writeLengthPrefixed (&mut w) qc
  Codec.writeLengthPrefixed (&mut w) qs
  Codec.writeLengthPrefixed (&mut w) rawK

mp prove buildHybridKexTranscript by
  mp_vcgen
  all_goals
    simp only [buildHybridKexTranscript.Pre, buildHybridKexTranscript.Post,
      Codec.writeLengthPrefixed.Pre, Codec.writeLengthPrefixed.Post, Window.pos, Window.end,
      Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector, Slice.toList_ofVector,
      Nat.sub_zero, Nat.add_zero, Nat.zero_add, and_self, ↓reduceIte] at *
  all_goals try omega
  all_goals try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
  mp_split_hyps
  rw [written_map, written_map]
  simp_all only [Spec.exchangeTranscript, Spec.sharedSecretWire, List.map_append,
    fmtLengthPrefixed_map_toNat, List.append_assoc, and_self]

-- Encode an `SSH_MSG_USERAUTH_REQUEST` with password secret material.
set_option mp.autoProve false in
public mp def encodeUserAuthPassword (user service : &[UInt8]) (pw : &[Secret UInt8])
  (w : &mut Writer (Secret UInt8)) requires
  w.pos + 26 + user.len + service.len + pw.len ≤ w.end ensures
  w'.written =
    w.written ++
      ([50] ++ Spec.sshStr (user.toList.map UInt8.toNat) ++
        Spec.sshStr (service.toList.map UInt8.toNat) ++
        Spec.sshStr (#b"password".toList.map UInt8.toNat) ++
        [0] ++
        Spec.sshStr (pw.toList.map UInt8.toNat)) :
  Unit := do
  Codec.writeU8 (&mut w) msgUserAuthReq
  Codec.writeLengthPrefixed (&mut w) user
  Codec.writeLengthPrefixed (&mut w) service
  Codec.writeLengthPrefixed (&mut w) (&"password")
  Codec.writeU8 (&mut w) 0
  Codec.writeLengthPrefixed (&mut w) pw

mp prove encodeUserAuthPassword by
  mp_vcgen
  all_goals try have := w.inside
  all_goals try have := w_data.bounded
  all_goals have := sizeMax_eq
  all_goals
    simp only [encodeUserAuthPassword.Pre, encodeUserAuthPassword.Post, Codec.writeU8.Pre,
      Codec.writeU8.Post, Codec.writeLengthPrefixed.Pre, Codec.writeLengthPrefixed.Post, Window.pos,
      Window.end, Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector,
      Slice.toList_ofVector, Vector.length_toList, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
      and_self, ↓reduceIte] at *
  all_goals try omega
  all_goals try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
  mp_split_hyps
  rw [written_map, written_map]
  simp_all only [List.map_append, List.map_cons, List.map_nil, fmtLengthPrefixed_map_toNat,
    UInt8.toNat_ofNat', Nat.reducePow, Vector.toList_mk, List.append_assoc,
    show UInt8.toNat 50 % 256 = 50 from rfl, show UInt8.toNat 0 % 256 = 0 from rfl, and_self]

end WireWriters

section CtOps

set_option mp.constantTime true
variable {ℓ : Secrecy}

-- Constant-time byte-slice equality returning `1` when equal and `0` otherwise.
set_option mp.autoProve false in
public mp def ctEqBytes (a b : &[Labeled ℓ UInt8]) requires a.len ≤ maxListBytes ensures
  result = if a.toList = b.toList then 1 else 0 : Labeled ℓ UInt64 := do
  if a.len != b.len then
    return 0
  return Codec.ctEqMask a b maxListBytes

mp prove ctEqBytes by
  mp_vcgen
  all_goals have := a.bounded
  all_goals have := b.bounded
  all_goals have := sizeMax_eq
  all_goals
    simp only [ctEqBytes.Pre, ctEqBytes.Post, Codec.ctEqMask.Pre, Codec.ctEqMask.Post, Slice.len,
      Slice.toList_toVector, bne_iff_ne, ne_eq, Nat.zero_add, Nat.le_refl, and_self,
      ↓reduceIte] at *
  all_goals try exact ⟨trivial, trivial⟩
  all_goals try exact ⟨trivial, by omega⟩
  case
    pre.Millipede.Lib.Codec.ctEqMask.else =>
    have hlen : a.toList.length = b.toList.length := Classical.not_not.mp h_else
    simp_all only []
    exact ⟨trivial, trivial, by decide⟩
  case post.then =>
    by_cases heq : a.toList = b.toList
    · have := congrArg List.length heq
      simp_all
    · simp [heq]
  case post.else => simp_all only []

end CtOps

-- Explicitly release only the 1-bit constant-time comparison result.
public mp def releaseAuthMatch (m : Secret UInt64) ensures result = (m != 0) : Bool :=
  declassify m != 0

-- Encode an `SSH_MSG_USERAUTH_FAILURE` response frame.
set_option mp.autoProve false in
public mp def encodeUserAuthFailure (cont : &[UInt8]) (partialSuccess : Bool)
  (w : &mut Writer UInt8) requires w.pos + 6 + cont.len ≤ w.end ensures
  w'.written =
    w.written ++
      ([msgUserAuthFailure.toNat] ++ Spec.sshStr (cont.toList.map UInt8.toNat) ++
        [if partialSuccess then 1 else 0]) :
  Unit := do
  Codec.writeU8 (&mut w) msgUserAuthFailure
  Codec.writeLengthPrefixed (&mut w) cont
  Codec.writeU8 (&mut w) (if partialSuccess then 1 else 0)

mp prove encodeUserAuthFailure by
  mp_vcgen
  all_goals try have := w.inside
  all_goals try have := cont.bounded
  all_goals have := sizeMax_eq
  all_goals
    simp only [encodeUserAuthFailure.Pre, encodeUserAuthFailure.Post, Codec.writeU8.Pre,
      Codec.writeU8.Post, Codec.writeLengthPrefixed.Pre, Codec.writeLengthPrefixed.Post, Window.pos,
      Window.end, Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector,
      Slice.toList_ofVector, Vector.length_toList, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
      and_self, ↓reduceIte] at *
  all_goals try omega
  all_goals try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
  all_goals try split
  all_goals mp_split_hyps
  all_goals rw [written_map, written_map]
  all_goals
    simp_all only [List.map_append, List.map_cons, List.map_nil, fmtLengthPrefixed_map_toNat,
      List.append_assoc, and_true]
  all_goals rfl

-- Encode an `SSH_MSG_USERAUTH_SUCCESS` response frame.
public mp def encodeUserAuthSuccess (w : &mut Writer UInt8) requires w.pos + 1 ≤ w.end ensures
  w'.written = w.written ++ [msgUserAuthSuccess.toNat] : Unit :=
  Codec.writeU8 (&mut w) msgUserAuthSuccess

-- Read a big-endian 32-bit unsigned word from `buf` at `off` via `takeReader` and `Codec.readBE4`.
set_option mp.autoProve false in
public mp def readU32At (buf : &[UInt8]) (off : usize) requires off + 4 ≤ buf.len ensures
  result = decodeBE ((buf.toList.drop off).take 4) ∧ result < 2 ^ 32 : UInt64 := do
  let mut r := buf.reader
  r.advance off
  let mut hdr := r.takeReader 4
  match Codec.readBE4 (&mut hdr) with
  | err _ =>
    return 0
  | ok v =>
    return v

mp prove readU32At by
  mp_vcgen
  all_goals have := buf.bounded
  all_goals have := sizeMax_eq
  all_goals
    simp only [readU32At.Pre, readU32At.Post, Codec.readBE4.Pre, Codec.readBE4.Post, Slice.len,
      Slice.toList_toVector, Scalar.toNat_usize, Scalar.bound_usize, Nat.zero_add,
      Nat.sub_zero] at *
  all_goals try omega
  all_goals
    try
      have := Codec.sub_slice_len_eq (d := buf) (by assumption) (by omega)
      omega
  all_goals
    try
      have := Window.inside ‹Window _ _›
      omega
  case post.err =>
    exact
      False.elim
        (be4_sub_slice_none (d := buf) (h_readBE4.1.2 (by assumption)) (by assumption) (by omega)
          (by omega) (by omega))
  case post.ok =>
    obtain ⟨hbe, hlt⟩ := h_readBE4.1.1 _ h_ok
    have hv :=
      be4_sub_slice (d := buf) (lo' := off) hbe (by assumption) (by omega) (by omega) (by omega)
        (by omega)
    exact ⟨hv, hlt⟩

-- Parse one bounded SSH length-prefixed span starting at `off` via `takeReader` / `Codec.readBE4`.
set_option mp.autoProve false in
public mp def takeSshSpan (buf : &[UInt8]) (off maxLen : usize) requires off ≤ buf.len ensures
  ∀ sp,
    result = ok sp →
      Spec.SpanOk buf.len sp ∧
        sp.off = off + 4 ∧ sp.len ≤ maxLen ∧ sp.len = decodeBE ((buf.toList.drop off).take 4) :
  Result Unit SpanRange := do
  let mut r := buf.reader
  r.advance off
  if r.len < 4 then
    return err ()
  let mut hdr := r.takeReader 4
  let n := try? Codec.readBE4 (&mut hdr)
  let rem := r.len
  if n > maxLen.toUInt64 then
    return err ()
  if n > rem.toUInt64 then
    return err ()
  return ok ⟨off + 4, n.toUsize⟩

mp prove takeSshSpan by
  mp_vcgen
  all_goals have := buf.bounded
  all_goals have := sizeMax_eq
  all_goals
    simp only [takeSshSpan.Pre, takeSshSpan.Post, Spec.SpanOk, Codec.readBE4.Pre,
      Codec.readBE4.Post, Slice.len, Slice.toList_toVector, Scalar.toNat_usize, Scalar.bound_usize,
      Nat.zero_add, Nat.sub_zero, Result.ok.injEq, reduceCtorEq, forall_eq', false_implies] at *
  all_goals try exact fun _ => trivial
  all_goals
    try
      have h4 : 4 ≤ _ - _ := Nat.not_lt.mp fun h => h_else (decide_eq_true h)
      skip
  all_goals
    try
      have := Codec.sub_slice_len_eq (d := buf) (by assumption) (by omega)
      omega
  all_goals
    try
      have := Window.inside ‹Window _ _›
      omega
  all_goals try omega
  all_goals
    try
      exfalso
      omega
  case obligation.else.ok.else.else =>
    exfalso
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat'] at h_else_3
    have := Nat.mod_le (buf.toList.length - (off + 4)) (2 ^ 64)
    omega
  case post.else.ok.else.else =>
    obtain ⟨hbe, _hlt⟩ := h_readBE4.1.1 _ h_ok
    have hv :=
      be4_sub_slice (d := buf) (lo' := off) hbe (by assumption) (by omega) (by omega) (by omega)
        (by omega)
    have hm : maxLen % 2 ^ 64 = maxLen := Nat.mod_eq_of_lt (by omega)
    have hrem : (buf.toList.length - (off + 4)) % 2 ^ 64 = buf.toList.length - (off + 4) :=
      Nat.mod_eq_of_lt (by omega)
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat'] at h_else_2 h_else_3
    exact ⟨by omega, trivial, by omega, hv⟩

set_option mp.autoProve false in
private mp def nextSpan (r : &mut Reader UInt8) (off : &mut usize) (maxLen : usize)
  (okFlag : &mut Bool) requires off + r.len = r.end ∧ maxLen ≤ maxListBytes ensures
  off' + r'.len = r'.end ∧
    r'.end = r.end ∧
    (okFlag' →
      okFlag ∧
        Spec.OkSpan r.end result ∧
        result.off = off + 4 ∧ result.off + result.len = off' ∧ result.len ≤ maxLen) :
  SpanRange := do
  if !okFlag then
    return ⟨0, 0⟩
  if r.len < 4 then
    okFlag := false
    return ⟨0, 0⟩
  let spOff := off + 4
  off := spOff
  let mut hdr := r.takeReader 4
  match Codec.readBE4 (&mut hdr) with
  | err _ =>
    okFlag := false
    return ⟨0, 0⟩
  | ok n =>
    let rem := r.len
    if n > maxLen.toUInt64 then
      okFlag := false
      return ⟨0, 0⟩
    if n > rem.toUInt64 then
      okFlag := false
      return ⟨0, 0⟩
    let spLen := n.toUsize
    off := spOff + spLen
    let mut frame := r.takeReader spLen
    if frame.len != spLen then
      okFlag := false
      return ⟨0, 0⟩
    return ⟨spOff, spLen⟩

mp prove nextSpan by
  mp_vcgen
  all_goals try have := r.inside
  all_goals try have := r_data.bounded
  all_goals have := sizeMax_eq
  all_goals
    simp only [nextSpan.Pre, nextSpan.Post, Codec.readBE4.Pre, Codec.readBE4.Post, Spec.OkSpan,
      Spec.SpanOk, maxListBytes, Window.end, Window.len, Window.start_lo, Window.start_hi,
      Slice.len, Scalar.toNat_usize, Scalar.bound_usize, Bool.not_eq_true', Bool.not_eq_false,
      decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat'] at *
  all_goals
    try
      have h4 : 4 ≤ r.hi - r.lo := Nat.not_lt.mp fun h => h_else_2 (decide_eq_true h)
      skip
  all_goals
    try
      simp only [Slice.toList_toVector, Nat.zero_add] at *
      have := Codec.sub_slice_len_eq (by assumption) (by omega)
      omega
  all_goals
    try
      have := Window.inside ‹Window _ _›
      omega
  all_goals
    try
      exfalso
      omega
  all_goals
    repeat any_goals apply And.intro
    all_goals try trivial
    all_goals
      try
        intro h
        cases h
    all_goals try contradiction
    all_goals try omega
    all_goals
      try
        intro _
        repeat any_goals apply And.intro
        all_goals try trivial
        all_goals try contradiction
        all_goals try omega
  case
    post.else.else.ok.else.else.else.right.right.refl =>
    have := Nat.le_trans (Nat.not_lt.mp h_else_3) (Nat.mod_le _ _)
    have := Nat.le_trans (Nat.not_lt.mp h_else_4) (Nat.mod_le _ _)
    exact ⟨rfl, ⟨by omega, by omega⟩, trivial, trivial, by omega⟩

set_option mp.autoProve false in
private mp def eqSpan (buf : &[UInt8]) (off len : usize) (tag : &[UInt8]) requires
  off + len ≤ buf.len ∧ len ≤ maxListBytes ∧ tag.len ≤ maxListBytes ensures
  result = (Spec.sliceSpan buf.toList ⟨off, len⟩ = tag.toList) : Bool :=
  Codec.ctEq (&buf[off...<(off + len)]) tag maxListBytes

mp prove eqSpan by
  mp_vcgen
  all_goals have := buf.bounded
  all_goals have := tag.bounded
  all_goals have := sizeMax_eq
  all_goals
    simp only [eqSpan.Pre, eqSpan.Post, Spec.sliceSpan, Codec.ctEq.Pre, Codec.ctEq.Post, Slice.len,
      Slice.toList_toVector, Scalar.toNat_usize, Nat.add_sub_cancel_left] at *
  all_goals try grind

-- Parse an OpenSSH `ssh-ed25519` public key or signature blob of fixed payload length.
set_option mp.autoProve false in
public mp def parseEd25519Blob (blob : &[UInt8]) (expectedLen : usize) ensures
  ∀ sp,
    result = ok sp →
      Spec.SpanOk blob.len sp ∧
        sp = ⟨19, expectedLen⟩ ∧
        blob.len = 19 + expectedLen ∧
        decodeBE ((blob.toList.drop 0).take 4) = 11 ∧
        Spec.sliceSpan blob.toList ⟨4, 11⟩ = #b"ssh-ed25519".toList ∧
        decodeBE ((blob.toList.drop 15).take 4) = expectedLen :
  Result Unit SpanRange := do
  let mut r := blob.reader
  if r.len < 19 then
    return err ()
  let mut hdr1 := r.takeReader 4
  let tagLen := try? Codec.readBE4 (&mut hdr1)
  if tagLen != 11 then
    return err ()
  let mut tagR := r.takeReader 11
  try? Codec.expectTag (&mut tagR) (&"ssh-ed25519")
  let mut hdr2 := r.takeReader 4
  let payLen := try? Codec.readBE4 (&mut hdr2)
  if payLen != expectedLen.toUInt64 || r.len != expectedLen then
    return err ()
  return ok ⟨19, expectedLen⟩

mp prove parseEd25519Blob by
  mp_vcgen
  all_goals have := blob.bounded
  all_goals have := sizeMax_eq
  all_goals
    simp only [parseEd25519Blob.Pre, parseEd25519Blob.Post, Spec.SpanOk, Spec.sliceSpan,
      Codec.readBE4.Pre, Codec.readBE4.Post, Codec.expectTag.Pre, Codec.expectTag.Post, Slice.len,
      Slice.toList_toVector, Vector.toList_mk, Scalar.toNat_usize, Scalar.bound_usize,
      Result.ok.injEq, reduceCtorEq, bne_iff_ne, ne_eq, Decidable.not_not, Nat.sub_zero,
      Nat.zero_add, forall_eq', false_implies, and_self, ↓reduceIte] at *
  all_goals try exact fun _ => trivial
  all_goals try trivial
  all_goals
    try
      have h19 : 19 ≤ _ - _ := Nat.not_lt.mp fun h => h_else (decide_eq_true h)
      skip
  all_goals
    try
      have := Codec.sub_slice_len_eq (d := blob) (by assumption) (by omega)
      omega
  all_goals
    try
      have := Window.inside ‹Window _ _›
      omega
  all_goals try omega
  all_goals
    try
      exfalso
      omega
  case post.else.ok.else.ok.ok.else =>
    obtain ⟨hbe1, _⟩ := h_readBE4.1.1 _ h_ok
    have hv1 :=
      be4_sub_slice (d := blob) (lo' := 0) hbe1 (by assumption) (by omega) (by omega) (by omega)
        (by omega)
    have ht :=
      tag_sub_slice_ed25519 (d := blob) (h_expectTag.1.1 h_ok_2) (by assumption) (by assumption)
        (by omega) (by omega) (by omega) (by omega)
    obtain ⟨hbe2, _⟩ := h_readBE4_2.1.1 _ h_ok_3
    have hv2 :=
      be4_sub_slice (d := blob) (lo' := 15) hbe2 (by assumption) (by omega) (by omega) (by omega)
        (by omega)
    refine ⟨by omega, trivial, by omega, ?_, ht, ?_⟩
    · simpa [h_else_2] using hv1.symm
    · simpa [h_else_3, Nat.mod_eq_of_lt (by omega : expectedLen < 18446744073709551616)] using
        hv2.symm

-- Check whether comma-delimited `tok` occurs at byte offset `pos` in `haystack`.
set_option mp.autoProve false in
private mp def tokenMatchesAt (haystack tok : &[UInt8]) (pos : usize) requires
  0 < tok.len ∧ tok.len ≤ maxListBytes ∧ haystack.len ≤ maxListBytes ensures
  result = Spec.hasTokAt haystack.toList tok.toList pos : Bool := do
  if tok.len > haystack.len then
    return false
  if pos > haystack.len - tok.len then
    return false
  if pos != 0 then
    if haystack[pos - 1] != 44 then
      return false
  let hi := pos + tok.len
  if hi != haystack.len then
    if haystack[hi] != 44 then
      return false
  return eqSpan haystack pos tok.len tok

mp prove tokenMatchesAt by
  mp_vcgen
  all_goals have := haystack.bounded
  all_goals have := tok.bounded
  all_goals have := sizeMax_eq
  all_goals
    simp only [tokenMatchesAt.Pre, tokenMatchesAt.Post, Spec.hasTokAt, Spec.sliceSpan, eqSpan.Pre,
      eqSpan.Post, getElem_toVector, Slice.len, Scalar.toNat_usize, Scalar.bound_usize, bne_iff_ne,
      decide_eq_true_eq, and_self, ↓reduceIte] at *
  all_goals try omega
  all_goals
    try
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  all_goals try grind (gen := 6) [List.getElem?_eq_getElem]

set_option mp.autoProve false in
private mp def findTokPos (xs tok : &[UInt8]) requires
  xs.len ≤ maxListBytes ∧ 0 < tok.len ∧ tok.len ≤ maxListBytes ensures
  Spec.tokPos xs.toList tok.toList = result : usize := do
  let mut found : usize := xs.len
  let mut pos : usize := 0
  for _ in xs
      invariant pref _ =>
      pos' = pref.length ∧
        pos' ≤ xs.len ∧ Spec.tokPosAux xs.toList tok.toList pref.length = found' do
    if found == xs.len then
      if tokenMatchesAt xs tok pos then
        found := pos
    pos := pos + 1
  return found

mp prove findTokPos by
  mp_vcgen
  all_goals try have := congrArg List.length hsplit
  all_goals have := xs.bounded
  all_goals have := sizeMax_eq
  all_goals
    simp only [findTokPos.Pre, findTokPos.Post, tokenMatchesAt.Pre, tokenMatchesAt.Post,
      Spec.tokPos, range_length, Slice.len, Slice.toList_toVector, Scalar.toNat_usize,
      Scalar.bound_usize, beq_iff_eq, List.length_append, List.length_cons, List.length_nil,
      Nat.zero_add, true_and, and_self, ↓reduceIte] at *
  all_goals
    try (
        have hx := ‹_ = xs.toList›
        simp only [hx] at *)
  all_goals
    try (
        have ht := ‹_ = tok.toList›
        simp only [ht] at *)
  all_goals repeat any_goals apply And.intro
  all_goals try exact h_pre.2.1
  all_goals try exact h_pre.2.2
  all_goals try exact h_pre.1
  all_goals try simp only [Spec.tokPosAux]
  all_goals try omega
  all_goals try exact hinv.2.2.symm
  case
    loop_step._counter.then.then.right.right =>
    have hnot : ¬Spec.tokPosAux xs.toList tok.toList pref.length < xs.toList.length := by omega
    have ht : Spec.hasTokAt xs.toList tok.toList pref.length = true := by simp_all
    simp [hnot, ht, hinv.1]
  case
    loop_step._counter.then.else.right.right =>
    have hnot : ¬Spec.tokPosAux xs.toList tok.toList pref.length < xs.toList.length := by omega
    have hf : Spec.hasTokAt xs.toList tok.toList pref.length = false := by simp_all
    simp [hnot, hf, h_then]
  case
    loop_step._counter.else.right.right =>
    have hle := (Spec.tokPosAux_spec xs.toList tok.toList pref.length).1
    have hlt : Spec.tokPosAux xs.toList tok.toList pref.length < xs.toList.length := by omega
    rw [if_pos hlt, hinv.2.2]

set_option mp.autoProve false in
private mp def tokPosSpan (pkt : &[UInt8]) (sp : &SpanRange) (tok : &[UInt8]) requires
  Spec.OkSpan pkt.len sp ∧ 0 < tok.len ∧ tok.len ≤ maxListBytes ensures
  Spec.tokPos (Spec.sliceSpan pkt.toList sp) tok.toList = result : usize :=
  findTokPos (&pkt[sp.off...<(sp.off + sp.len)]) tok

mp prove tokPosSpan by
  mp_vcgen
  all_goals have := pkt.bounded
  all_goals have := tok.bounded
  all_goals have := sizeMax_eq
  all_goals
    simp only [tokPosSpan.Pre, tokPosSpan.Post, Spec.OkSpan, Spec.SpanOk, Spec.sliceSpan,
      findTokPos.Pre, findTokPos.Post, maxListBytes, Slice.len, Slice.toList_toVector,
      Scalar.toNat_usize, Scalar.bound_usize, Nat.zero_add, Nat.add_sub_cancel_left, and_self,
      ↓reduceIte] at *
  all_goals repeat any_goals apply And.intro
  all_goals try trivial
  all_goals
    try
      by_cases h0 : sp.off = 0 ∧ sp.len = pkt.toList.length
      all_goals
        try
          simp_all only [and_self, and_true, ↓reduceIte, List.drop_zero, List.take_length,
            List.length_take, List.length_drop]
      all_goals try omega
  all_goals try omega

set_option mp.autoProve false in
private mp def parseTwoSpans (r : &mut Reader UInt8) (off : &mut usize) (okFlag : &mut Bool)
  (s1 s2 : &mut SpanRange) requires
  off + r.len = r.end ∧
    s1.off ≤ sizeMax ∧ s1.len ≤ sizeMax ∧ s2.off ≤ sizeMax ∧ s2.len ≤ sizeMax ensures
  off' + r'.len = r'.end ∧
    r'.end = r.end ∧ (okFlag' → okFlag ∧ Spec.OkSpan r.end s1' ∧ Spec.OkSpan r.end s2') :
  Unit := do
  s1 := nextSpan (&mut r) (&mut off) 4096 (&mut okFlag)
  s2 := nextSpan (&mut r) (&mut off) 4096 (&mut okFlag)

mp prove parseTwoSpans by
  mp_vcgen
  all_goals try have := r.inside
  all_goals try have := r_data.bounded
  all_goals have := sizeMax_eq
  all_goals
    simp only [parseTwoSpans.Pre, parseTwoSpans.Post, nextSpan.Pre, nextSpan.Post, Window.end,
      Window.len, Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector, Nat.reducePow,
      and_self, ↓reduceIte] at *
  all_goals try grind only [Window.inside, Slice.bounded, Slice.toList_toVector, sizeMax]
  all_goals
    refine ⟨?_, ?_, fun hb => ?_⟩
    · grind only [Window.inside, Slice.bounded, Slice.toList_toVector, sizeMax]
    · grind only [Window.inside, Slice.bounded, Slice.toList_toVector, sizeMax]
    · have h1 := h_nextSpan_2.2.2 hb
      have _ := h_nextSpan.2.2 h1.1
      grind only [Window.inside, Slice.bounded, Slice.toList_toVector, sizeMax]

-- Parse an RFC 4253 `SSH_MSG_KEXINIT` packet into bounded algorithm-list spans.
set_option mp.autoProve false in
public mp def parseKexInit (pkt : &[UInt8]) ensures ∀ v, result = ok v → Spec.KexInitOk pkt.len v :
  Result Unit KexInitView := do
  let mut r := pkt.reader
  if r.len < 17 then
    return err ()
  let mut b0 := r.takeReader 1
  let msg := try? Codec.readU8 (&mut b0)
  if msg != msgKexInit then
    return err ()
  r.advance 16
  let mut off : usize := 17
  let mut okFlag := true
  let mut kex : SpanRange := ⟨0, 0⟩
  let mut hostKey : SpanRange := ⟨0, 0⟩
  let mut encC2s : SpanRange := ⟨0, 0⟩
  let mut encS2c : SpanRange := ⟨0, 0⟩
  let mut macC2s : SpanRange := ⟨0, 0⟩
  let mut macS2c : SpanRange := ⟨0, 0⟩
  let mut compC2s : SpanRange := ⟨0, 0⟩
  let mut compS2c : SpanRange := ⟨0, 0⟩
  let mut langC2s : SpanRange := ⟨0, 0⟩
  let mut langS2c : SpanRange := ⟨0, 0⟩
  parseTwoSpans (&mut r) (&mut off) (&mut okFlag) (&mut kex) (&mut hostKey)
  parseTwoSpans (&mut r) (&mut off) (&mut okFlag) (&mut encC2s) (&mut encS2c)
  parseTwoSpans (&mut r) (&mut off) (&mut okFlag) (&mut macC2s) (&mut macS2c)
  parseTwoSpans (&mut r) (&mut off) (&mut okFlag) (&mut compC2s) (&mut compS2c)
  parseTwoSpans (&mut r) (&mut off) (&mut okFlag) (&mut langC2s) (&mut langS2c)
  if !okFlag || r.len < 5 then
    return err ()
  let mut bf := r.takeReader 1
  let ff := try? Codec.readU8 (&mut bf)
  return ok ⟨kex, hostKey, encC2s, encS2c, macC2s, macS2c, compC2s, compS2c, ff != 0⟩

mp prove parseKexInit by
  mp_vcgen
  all_goals try have := pkt.bounded
  all_goals have := sizeMax_eq
  all_goals
    simp only [parseKexInit.Pre, parseKexInit.Post, parseTwoSpans.Pre, parseTwoSpans.Post,
      Codec.readU8.Pre, Codec.readU8.Post, Spec.KexInitOk, Window.end, Window.len, Slice.len,
      Slice.toList_toVector, Scalar.toNat_usize, Scalar.bound_usize, bne_iff_ne, ne_eq,
      Bool.not_eq_true, Bool.not_eq_true', Bool.not_eq_false, decide_eq_false_iff_not,
      Result.ok.injEq, reduceCtorEq, forall_eq', false_implies, Nat.zero_add, Nat.sub_zero,
      and_self, ↓reduceIte] at *
  all_goals mp_split_hyps
  all_goals try exact fun _ => trivial
  all_goals try trivial
  all_goals
    try
      have := Codec.sub_slice_len_eq (d := pkt) (by assumption) (by omega)
      omega
  all_goals try grind only [Window.inside, Slice.bounded, Slice.toList_toVector, sizeMax]
  all_goals
    exfalso
    omega

set_option mp.autoProve false in
private mp def candPos (cPkt sPkt : &[UInt8]) (cSp sSp : &SpanRange) (tok : &[UInt8]) requires
  Spec.OkSpan cPkt.len cSp ∧ Spec.OkSpan sPkt.len sSp ∧ 0 < tok.len ∧ tok.len ≤ maxListBytes ensures
  Spec.candPos (Spec.sliceSpan cPkt.toList cSp) (Spec.sliceSpan sPkt.toList sSp) tok.toList =
    result :
  usize := do
  if tokPosSpan sPkt (&sSp) tok < sSp.len then
    return tokPosSpan cPkt (&cSp) tok
  return cSp.len

mp prove candPos by
  mp_vcgen
  all_goals try have := cPkt.bounded
  all_goals try have := sPkt.bounded
  all_goals try have := tok.bounded
  all_goals have := sizeMax_eq
  all_goals
    simp only [candPos.Pre, candPos.Post, tokPosSpan.Pre, tokPosSpan.Post, Spec.candPos,
      Spec.OkSpan, Spec.SpanOk, Spec.sliceSpan, Slice.len, Slice.toList_toVector, List.length_drop,
      List.length_take, decide_eq_true_eq, and_self, ↓reduceIte] at *
  all_goals try simp_all only []
  all_goals repeat any_goals apply And.intro
  all_goals try trivial
  all_goals try omega
  all_goals
    have hcl : min cSp.len (cPkt.toList.length - cSp.off) = cSp.len := by omega
    have hsl : min sSp.len (sPkt.toList.length - sSp.off) = sSp.len := by omega
    simp_all only [↓reduceIte]
  all_goals try exact fun _ => trivial

set_option mp.autoProve false in
private mp def pick3 (cPkt sPkt : &[UInt8]) (cSp sSp : &SpanRange) (t0 t1 t2 : &[UInt8]) requires
  Spec.OkSpan cPkt.len cSp ∧
    Spec.OkSpan sPkt.len sSp ∧
    0 < t0.len ∧
    t0.len ≤ maxListBytes ∧
    0 < t1.len ∧ t1.len ≤ maxListBytes ∧ 0 < t2.len ∧ t2.len ≤ maxListBytes ensures
  Spec.pick3 (Spec.sliceSpan cPkt.toList cSp) (Spec.sliceSpan sPkt.toList sSp) t0.toList t1.toList
      t2.toList =
    Spec.toOpt result :
  Result Unit usize := do
  let p0 := candPos cPkt sPkt (&cSp) (&sSp) t0
  let p1 := candPos cPkt sPkt (&cSp) (&sSp) t1
  let p2 := candPos cPkt sPkt (&cSp) (&sSp) t2
  if p0 == cSp.len && p1 == cSp.len && p2 == cSp.len then
    return err ()
  if p0 ≤ p1 && p0 ≤ p2 then
    return ok 0
  if p1 ≤ p2 then
    return ok 1
  return ok 2

mp prove pick3 by
  mp_vcgen
  all_goals try have := cPkt.bounded
  all_goals try have := sPkt.bounded
  all_goals try have := t0.bounded
  all_goals try have := t1.bounded
  all_goals try have := t2.bounded
  all_goals have := sizeMax_eq
  all_goals
    simp only [pick3.Pre, pick3.Post, candPos.Pre, candPos.Post, Spec.toOpt, Spec.pick3,
      Spec.OkSpan, Spec.SpanOk, Slice.len, Slice.toList_toVector, and_self, ↓reduceIte] at *
  all_goals try simp_all only []
  all_goals repeat any_goals apply And.intro
  all_goals try trivial
  all_goals try omega
  all_goals
    have hcl := sliceSpan_len cPkt.toList cSp.off cSp.len (by omega)
    rw [hcl]
    simp_all only [Bool.not_eq_true, Bool.and_true, Bool.false_and, Bool.and_false,
      decide_eq_true_eq, reduceCtorEq, ↓reduceIte]

set_option mp.autoProve false in
private mp def pick2 (cPkt sPkt : &[UInt8]) (cSp sSp : &SpanRange) (t0 t1 : &[UInt8]) requires
  Spec.OkSpan cPkt.len cSp ∧
    Spec.OkSpan sPkt.len sSp ∧
    0 < t0.len ∧ t0.len ≤ maxListBytes ∧ 0 < t1.len ∧ t1.len ≤ maxListBytes ensures
  Spec.pick2 (Spec.sliceSpan cPkt.toList cSp) (Spec.sliceSpan sPkt.toList sSp) t0.toList t1.toList =
    Spec.toOpt result :
  Result Unit Bool := do
  let idx := try? pick3 cPkt sPkt (&cSp) (&sSp) t0 t1 t1
  return ok (idx == 0)

mp prove pick2 by
  mp_vcgen
  all_goals try have := cPkt.bounded
  all_goals try have := sPkt.bounded
  all_goals try have := t0.bounded
  all_goals try have := t1.bounded
  all_goals have := sizeMax_eq
  all_goals
    simp only [pick2.Pre, pick2.Post, pick3.Pre, pick3.Post, Spec.toOpt, Spec.pick2_eq_pick3,
      Spec.OkSpan, Spec.SpanOk, maxListBytes, Slice.len, Slice.toList_toVector, ↓reduceIte,
      and_self] at *
  all_goals try simp_all only []
  all_goals repeat any_goals apply And.intro
  all_goals try trivial
  all_goals try omega
  all_goals simp_all only [Option.map]

set_option mp.autoProve false in
private mp def isBothFirst (cPkt sPkt : &[UInt8]) (cSp sSp : &SpanRange) (tok : &[UInt8]) requires
  Spec.OkSpan cPkt.len cSp ∧ Spec.OkSpan sPkt.len sSp ∧ 0 < tok.len ∧ tok.len ≤ maxListBytes ensures
  Spec.bothFirst (Spec.sliceSpan cPkt.toList cSp) (Spec.sliceSpan sPkt.toList sSp) tok.toList =
    result :
  Bool :=
  0 < cSp.len && tokPosSpan cPkt (&cSp) tok == 0 && 0 < sSp.len && tokPosSpan sPkt (&sSp) tok == 0

mp prove isBothFirst by
  mp_vcgen
  all_goals try have := cPkt.bounded
  all_goals try have := sPkt.bounded
  all_goals try have := tok.bounded
  all_goals have := sizeMax_eq
  all_goals
    simp only [isBothFirst.Pre, isBothFirst.Post, tokPosSpan.Pre, tokPosSpan.Post, Spec.bothFirst,
      Spec.OkSpan, Spec.SpanOk, Slice.len, Slice.toList_toVector, and_self, ↓reduceIte] at *
  all_goals try simp_all only []
  all_goals try omega
  all_goals
    have hcl := sliceSpan_len cPkt.toList cSp.off cSp.len (by omega)
    have hsl := sliceSpan_len sPkt.toList sSp.off sSp.len (by omega)
    cases cSp
    cases sSp
    simp_all

set_option mp.autoProve false in
private mp def pickKex (cPkt sPkt : &[UInt8]) (cSp sSp : &SpanRange) (bothF : &mut Bool) requires
  Spec.OkSpan cPkt.len cSp ∧ Spec.OkSpan sPkt.len sSp ensures
  Spec.pickKexSpec (Spec.sliceSpan cPkt.toList cSp) (Spec.sliceSpan sPkt.toList sSp) =
      Spec.toOpt result ∧
    (∀ a,
      result = ok a →
        bothF' =
          Spec.bothFirst (Spec.sliceSpan cPkt.toList cSp) (Spec.sliceSpan sPkt.toList sSp)
            (Spec.kexTok a)) :
  Result Unit KexAlg := do
  match pick2 cPkt sPkt (&cSp) (&sSp) (&"mlkem768x25519-sha256") (&"curve25519-sha256") with
  | err _ =>
    bothF := false
    return err ()
  | ok isMl =>
    if isMl then
      bothF := isBothFirst cPkt sPkt (&cSp) (&sSp) (&"mlkem768x25519-sha256")
      return ok KexAlg.mlkem768x25519
    bothF := isBothFirst cPkt sPkt (&cSp) (&sSp) (&"curve25519-sha256")
    return ok KexAlg.curve25519

mp prove pickKex by
  mp_vcgen
  all_goals try have := cPkt.bounded
  all_goals try have := sPkt.bounded
  all_goals have := sizeMax_eq
  all_goals
    simp only [pickKex.Pre, pickKex.Post, pick2.Pre, pick2.Post, isBothFirst.Pre, isBothFirst.Post,
      Spec.pickKexSpec, Spec.toOpt, Spec.OkSpan, Spec.SpanOk, maxListBytes, Slice.len,
      Slice.toList_toVector, Result.ok.injEq, reduceCtorEq, forall_eq', false_implies, and_self,
      ↓reduceIte] at *
  all_goals try simp_all only [Vector.length_toList]
  all_goals repeat any_goals apply And.intro
  all_goals try exact fun _ => trivial
  all_goals try trivial
  all_goals try omega
  all_goals
    simp_all only [Spec.kexTok, Vector.toList_mk, bind, Option.bind, Option.pure_def,
      Bool.false_eq_true, ↓reduceIte]

set_option mp.autoProve false in
private mp def pickHk (cPkt sPkt : &[UInt8]) (cSp sSp : &SpanRange) (bothF : &mut Bool) requires
  Spec.OkSpan cPkt.len cSp ∧ Spec.OkSpan sPkt.len sSp ensures
  Spec.pickHkSpec (Spec.sliceSpan cPkt.toList cSp) (Spec.sliceSpan sPkt.toList sSp) =
      Spec.toOpt result ∧
    (∀ a,
      result = ok a →
        bothF' =
          Spec.bothFirst (Spec.sliceSpan cPkt.toList cSp) (Spec.sliceSpan sPkt.toList sSp)
            (Spec.hkTok a)) :
  Result Unit HostKeyAlg := do
  match pick2 cPkt sPkt (&cSp) (&sSp) (&"ssh-ed25519") (&"mldsa65") with
  | err _ =>
    bothF := false
    return err ()
  | ok isEd =>
    if isEd then
      bothF := isBothFirst cPkt sPkt (&cSp) (&sSp) (&"ssh-ed25519")
      return ok HostKeyAlg.sshEd25519
    bothF := isBothFirst cPkt sPkt (&cSp) (&sSp) (&"mldsa65")
    return ok HostKeyAlg.mldsa65

mp prove pickHk by
  mp_vcgen
  all_goals try have := cPkt.bounded
  all_goals try have := sPkt.bounded
  all_goals have := sizeMax_eq
  all_goals
    simp only [pickHk.Pre, pickHk.Post, pick2.Pre, pick2.Post, isBothFirst.Pre, isBothFirst.Post,
      Spec.pickHkSpec, Spec.toOpt, Spec.OkSpan, Spec.SpanOk, maxListBytes, Slice.len,
      Slice.toList_toVector, Result.ok.injEq, reduceCtorEq, forall_eq', false_implies, and_self,
      ↓reduceIte] at *
  all_goals try simp_all only [Vector.length_toList]
  all_goals repeat any_goals apply And.intro
  all_goals try exact fun _ => trivial
  all_goals try trivial
  all_goals try omega
  all_goals
    simp_all only [Spec.hkTok, Vector.toList_mk, bind, Option.bind, Option.pure_def,
      Bool.false_eq_true, ↓reduceIte]

set_option mp.autoProve false in
private mp def pickCipher (cPkt sPkt : &[UInt8]) (cSp sSp : &SpanRange) requires
  Spec.OkSpan cPkt.len cSp ∧ Spec.OkSpan sPkt.len sSp ensures
  Spec.pickCipherSpec (Spec.sliceSpan cPkt.toList cSp) (Spec.sliceSpan sPkt.toList sSp) =
    Spec.toOpt result :
  Result Unit CipherAlg := do
  let ci := try? (pick3 cPkt sPkt (&cSp) (&sSp) (&"chacha20-poly1305@openssh.com") (&"aes256-gcm@openssh.com")
          (&"aes256-ctr"))
  if ci == 0 then
    return ok CipherAlg.chacha20Poly1305
  else if ci == 1 then
    return ok CipherAlg.aes256Gcm
  else
    return ok CipherAlg.aes256Ctr

mp prove pickCipher by
  mp_vcgen
  all_goals try have := cPkt.bounded
  all_goals try have := sPkt.bounded
  all_goals have := sizeMax_eq
  all_goals
    simp only [pickCipher.Pre, pickCipher.Post, pick3.Pre, pick3.Post, Spec.pickCipherSpec,
      Spec.toOpt, Spec.OkSpan, Spec.SpanOk, maxListBytes, Slice.len, Slice.toList_toVector,
      Bool.not_eq_true, and_self, ↓reduceIte] at *
  all_goals try simp_all only [Vector.length_toList]
  all_goals repeat any_goals apply And.intro
  all_goals try omega
  all_goals
    simp_all only [Vector.toList_mk, bind, Option.bind, Option.pure_def, reduceCtorEq, ↓reduceIte]

set_option mp.autoProve false in
private mp def pickMac (cPkt sPkt : &[UInt8]) (cSp sSp : &SpanRange) (cipher : CipherAlg) requires
  Spec.OkSpan cPkt.len cSp ∧ Spec.OkSpan sPkt.len sSp ensures
  Spec.pickMacSpec (Spec.sliceSpan cPkt.toList cSp) (Spec.sliceSpan sPkt.toList sSp) cipher =
    Spec.toOpt result :
  Result Unit MacAlg := do
  match cipher with
  | .chacha20Poly1305 | .aes256Gcm =>
    return ok MacAlg.implicit
  | .aes256Ctr =>
    let isEtm := try? pick2 cPkt sPkt (&cSp) (&sSp) (&"hmac-sha2-256-etm@openssh.com") (&"hmac-sha2-256")
    return ok (if isEtm then MacAlg.hmacSha256Etm else MacAlg.hmacSha256)

mp prove pickMac by
  mp_vcgen
  all_goals try have := cPkt.bounded
  all_goals try have := sPkt.bounded
  all_goals have := sizeMax_eq
  all_goals
    simp only [pickMac.Pre, pickMac.Post, pick2.Pre, pick2.Post, Spec.pickMacSpec, Spec.toOpt,
      Spec.OkSpan, Spec.SpanOk, maxListBytes, Slice.len, Slice.toList_toVector, and_self,
      ↓reduceIte] at *
  all_goals try simp_all only [Vector.length_toList]
  all_goals repeat any_goals apply And.intro
  all_goals try omega
  all_goals
    simp_all only [Vector.toList_mk, bind, Option.bind, Option.pure_def, reduceCtorEq, ↓reduceIte]

set_option mp.autoProve false in
private mp def pickDir (cPkt sPkt : &[UInt8])
  (cEnc cMac cComp sEnc sMac sComp : &SpanRange) requires
  Spec.OkSpan cPkt.len cEnc ∧
    Spec.OkSpan cPkt.len cMac ∧
    Spec.OkSpan cPkt.len cComp ∧
    Spec.OkSpan sPkt.len sEnc ∧ Spec.OkSpan sPkt.len sMac ∧ Spec.OkSpan sPkt.len sComp ensures
  Spec.suites (Spec.sliceSpan cPkt.toList cEnc) (Spec.sliceSpan sPkt.toList sEnc)
      (Spec.sliceSpan cPkt.toList cMac) (Spec.sliceSpan sPkt.toList sMac)
      (Spec.sliceSpan cPkt.toList cComp) (Spec.sliceSpan sPkt.toList sComp) =
    Spec.toOpt result :
  Result Unit DirSuites := do
  let cipher := try? pickCipher cPkt sPkt (&cEnc) (&sEnc)
  let mac := try? pickMac cPkt sPkt (&cMac) (&sMac) cipher
  let isNone := try? pick2 cPkt sPkt (&cComp) (&sComp) (&"none") (&"zlib@openssh.com")
  return ok ⟨cipher, mac, if isNone then .none else .zlibOpenssh⟩

mp prove pickDir by
  mp_vcgen
  all_goals try have := cPkt.bounded
  all_goals try have := sPkt.bounded
  all_goals have := sizeMax_eq
  all_goals
    simp only [pickDir.Pre, pickDir.Post, Spec.suites, Spec.toOpt, pickCipher.Pre, pickCipher.Post,
      pickMac.Pre, pickMac.Post, pick2.Pre, pick2.Post, Spec.OkSpan, Spec.SpanOk, maxListBytes,
      Slice.len, Slice.toList_toVector, and_self, ↓reduceIte] at *
  all_goals try simp_all only [Vector.length_toList]
  all_goals repeat any_goals apply And.intro
  all_goals try omega
  all_goals
    simp_all only [Vector.toList_mk, bind, Option.bind, Option.pure_def, reduceCtorEq, ↓reduceIte]

set_option mp.autoProve false in
private mp def mkGuess (ff gK gH : Bool) ensures result = (!ff || (gK && gH)) : Bool :=
  !ff || (gK && gH)

mp prove mkGuess by
  mp_vcgen
  all_goals simp_all [mkGuess.Pre, mkGuess.Post]

-- Negotiate key exchange, host key, bidirectional suites, and optimistic guess validity.
set_option mp.autoProve false in
public mp def negotiateKex (cPkt sPkt : &[UInt8]) (cv sv : &KexInitView) requires
  Spec.KexInitOk cPkt.len cv ∧ Spec.KexInitOk sPkt.len sv ensures
  Spec.kex cPkt.toList sPkt.toList cv sv = Spec.toOpt result : Result Unit NegotiatedKex := do
  let mut gK := false
  let kAlg := try? pickKex cPkt sPkt (&cv.kex) (&sv.kex) (&mut gK)
  let mut gH := false
  let hkAlg := try? pickHk cPkt sPkt (&cv.hostKey) (&sv.hostKey) (&mut gH)
  let c2s := try? (pickDir cPkt sPkt (&cv.encC2s) (&cv.macC2s) (&cv.compC2s) (&sv.encC2s) (&sv.macC2s)
          (&sv.compC2s))
  let s2c := try? (pickDir cPkt sPkt (&cv.encS2c) (&cv.macS2c) (&cv.compS2c) (&sv.encS2c) (&sv.macS2c)
          (&sv.compS2c))
  let gOk := mkGuess cv.firstFollows gK gH
  return ok ⟨kAlg, hkAlg, c2s, s2c, gOk⟩

mp prove negotiateKex by
  mp_vcgen
  all_goals try have := cPkt.bounded
  all_goals try have := sPkt.bounded
  all_goals have := sizeMax_eq
  all_goals
    simp only [negotiateKex.Pre, negotiateKex.Post, pickKex.Pre, pickKex.Post, pickHk.Pre,
      pickHk.Post, pickDir.Pre, pickDir.Post, mkGuess.Pre, mkGuess.Post, Spec.KexInitOk,
      Spec.OkSpan, Spec.SpanOk, Spec.toOpt, Slice.len, Slice.toList_toVector, and_self,
      ↓reduceIte] at *
  all_goals try simp_all only []
  all_goals repeat any_goals apply And.intro
  all_goals try trivial
  all_goals try omega
  all_goals
    simp_all only [Spec.kex, Spec.suitesDir, Result.ok.injEq, reduceCtorEq, forall_eq',
      false_implies, bind, Option.bind, Option.pure_def, ↓reduceIte]

set_option mp.autoProve false in
private mp def parsePubkeyTail (r : &mut Reader UInt8) (off : &mut usize)
  (user service : &SpanRange) (hasSig : Bool) requires
  off + r.len = r.end ∧ Spec.OkSpan r.end user ∧ Spec.OkSpan r.end service ensures
  ∀ v,
    result = ok v →
      v.method = .publickey ∧
        v.user = user ∧
        v.service = service ∧
        Spec.OkSpan r.end v.alg ∧
        Spec.OkSpan r.end v.blob ∧ Spec.OkSpan r.end v.extra ∧ v.flag = hasSig :
  Result Unit UserAuthView := do
  let mut okFlag := true
  let alg := nextSpan (&mut r) (&mut off) 4096 (&mut okFlag)
  let blob := nextSpan (&mut r) (&mut off) 4096 (&mut okFlag)
  let mut sig : SpanRange := ⟨0, 0⟩
  if hasSig then
    sig := nextSpan (&mut r) (&mut off) 4096 (&mut okFlag)
  if !okFlag || r.len != 0 then
    return err ()
  return ok ⟨.publickey, user, service, alg, blob, sig, hasSig⟩

mp prove parsePubkeyTail by
  mp_vcgen
  all_goals try have := r.inside
  all_goals try have := r_data.bounded
  all_goals have := sizeMax_eq
  all_goals
    simp only [parsePubkeyTail.Pre, parsePubkeyTail.Post, nextSpan.Pre, nextSpan.Post, Spec.OkSpan,
      Spec.SpanOk, maxListBytes, Window.end, Window.len, Window.start_lo, Window.start_hi,
      Slice.len, Slice.toList_toVector, Scalar.toNat_usize, Nat.reducePow, bne_iff_ne, ne_eq,
      Bool.not_eq_true, Bool.not_eq_true', Bool.not_eq_false, Result.ok.injEq, reduceCtorEq,
      forall_eq', false_implies, and_self, ↓reduceIte] at *
  all_goals try exact fun _ => trivial
  all_goals try trivial
  all_goals try grind only [Window.inside, Slice.bounded, Slice.toList_toVector, sizeMax]
  all_goals
    repeat any_goals apply And.intro
    all_goals try trivial
    all_goals try simp_all only [true_implies]
    all_goals try omega

set_option mp.autoProve false in
private mp def parsePasswordTail (r : &mut Reader UInt8) (off : &mut usize)
  (user service : &SpanRange) (changePw : Bool) requires
  off + r.len = r.end ∧ Spec.OkSpan r.end user ∧ Spec.OkSpan r.end service ensures
  ∀ v,
    result = ok v →
      v.method = .password ∧
        v.user = user ∧
        v.service = service ∧
        Spec.OkSpan r.end v.alg ∧
        Spec.OkSpan r.end v.blob ∧
        Spec.OkSpan r.end v.extra ∧ v.flag = false ∧ v.blob.len ≤ maxSecretBytes :
  Result Unit UserAuthView := do
  if changePw then
    return err ()
  let mut okFlag := true
  let pw := nextSpan (&mut r) (&mut off) 256 (&mut okFlag)
  if !okFlag || r.len != 0 then
    return err ()
  return ok ⟨.password, user, service, ⟨0, 0⟩, pw, ⟨0, 0⟩, false⟩

mp prove parsePasswordTail by
  mp_vcgen
  all_goals try have := r.inside
  all_goals try have := r_data.bounded
  all_goals have := sizeMax_eq
  all_goals
    simp only [parsePasswordTail.Pre, parsePasswordTail.Post, nextSpan.Pre, nextSpan.Post,
      Spec.OkSpan, Spec.SpanOk, maxListBytes, Window.end, Window.len, Window.start_lo,
      Window.start_hi, Slice.len, Slice.toList_toVector, Scalar.toNat_usize, Nat.reducePow,
      bne_iff_ne, ne_eq, Bool.not_eq_true, Bool.not_eq_true', Bool.not_eq_false, Result.ok.injEq,
      reduceCtorEq, forall_eq', false_implies, and_self, ↓reduceIte] at *
  all_goals try exact fun _ => trivial
  all_goals try trivial
  all_goals try grind only [Window.inside, Slice.bounded, Slice.toList_toVector, sizeMax]
  all_goals
    repeat any_goals apply And.intro
    all_goals try trivial
    all_goals try simp_all only [true_implies]
    all_goals try omega

-- Parse an RFC 4252 `SSH_MSG_USERAUTH_REQUEST` packet into bounded spans.
set_option mp.autoProve false in
public mp def parseUserAuthReq (pkt : &[UInt8]) ensures
  ∀ v, result = ok v → Spec.UserAuthReqOk pkt.toList v : Result Unit UserAuthView := do
  let mut r := pkt.reader
  if r.len < 1 then
    return err ()
  let mut b0 := r.takeReader 1
  let msg := try? Codec.readU8 (&mut b0)
  if msg != msgUserAuthReq then
    return err ()
  let mut off : usize := 1
  let mut okFlag := true
  let user := nextSpan (&mut r) (&mut off) 4096 (&mut okFlag)
  let service := nextSpan (&mut r) (&mut off) 4096 (&mut okFlag)
  let meth := nextSpan (&mut r) (&mut off) 4096 (&mut okFlag)
  if !okFlag then
    return err ()
  if eqSpan pkt meth.off meth.len (&"none") then
    if r.len != 0 then
      return err ()
    return ok ⟨.none, user, service, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, false⟩
  if r.len < 1 then
    return err ()
  let mut bf := r.takeReader 1
  let flagByte := try? Codec.readU8 (&mut bf)
  let b := flagByte != 0
  off := off + 1
  if eqSpan pkt meth.off meth.len (&"publickey") then
    return parsePubkeyTail (&mut r) (&mut off) (&user) (&service) b
  if eqSpan pkt meth.off meth.len (&"password") then
    return parsePasswordTail (&mut r) (&mut off) (&user) (&service) b
  return err ()

mp prove parseUserAuthReq by
  mp_vcgen
  all_goals have := pkt.bounded
  all_goals have := sizeMax_eq
  all_goals
    simp only [parseUserAuthReq.Pre, parseUserAuthReq.Post, Spec.UserAuthReqOk, Spec.OkSpan,
      Spec.SpanOk, Spec.sliceSpan, Spec.methodTok, nextSpan.Pre, nextSpan.Post, eqSpan.Pre,
      eqSpan.Post, parsePubkeyTail.Pre, parsePubkeyTail.Post, parsePasswordTail.Pre,
      parsePasswordTail.Post, Codec.readU8.Pre, Codec.readU8.Post, msgUserAuthReq, maxListBytes,
      maxSecretBytes, Window.end, Window.len, Slice.len, Slice.toList_toVector, Vector.toList_mk,
      Scalar.toNat_usize, Scalar.bound_usize, Result.ok.injEq, reduceCtorEq, bne_iff_ne, ne_eq,
      Decidable.not_not, Bool.not_eq_true, Bool.not_eq_true', Bool.not_eq_false, decide_eq_true_eq,
      eq_iff_iff, Nat.reducePow, Nat.zero_add, Nat.sub_zero, forall_eq', false_implies, and_self,
      ↓reduceIte] at *
  all_goals mp_split_hyps
  all_goals try exact fun _ => trivial
  all_goals try trivial
  all_goals
    try
      have := Codec.sub_slice_len_eq (d := pkt) (by assumption) (by omega)
      omega
  all_goals
    try
      grind only [Window.inside, Slice.bounded, Slice.toList_toVector, sizeMax, List.length_cons,
        List.length_nil]
  all_goals
    try
      intro v hv
      first
      | have htail := h_parsePubkeyTail v hv
      | have htail := h_parsePasswordTail v hv
      simp only [htail.1] at *
      mp_split_hyps
      have h0 : pkt.toList[0]? = some 50 := by
        simp only [h_ok, h_else_2, Result.ok.injEq, forall_eq'] at *
        exact
          u8_sub_slice (d := pkt) ‹Parser.u8 _ = some (50, _)› (by assumption) (by assumption)
            (by omega) (by omega) (by omega)
      have htok := ‹r = true ↔ _›.mp h_then
      have hml :=
        take_eq_len_of_le htok
          (by grind only [Window.inside, Slice.bounded, Slice.toList_toVector, sizeMax])
      focus
        repeat any_goals apply And.intro
        all_goals try exact h0
        all_goals
          grind only [Window.inside, Slice.bounded, Slice.toList_toVector, sizeMax,
            List.length_cons, List.length_nil]
  all_goals
    have h0 : pkt.toList[0]? = some 50 := by
      simp only [h_ok, h_else_2, Result.ok.injEq, forall_eq'] at *
      exact
        u8_sub_slice (d := pkt) ‹Parser.u8 _ = some (50, _)› (by assumption) (by assumption)
          (by omega) (by omega) (by omega)
    have htok := ‹r = true ↔ _›.mp h_then
    have hml :=
      take_eq_len_of_le htok
        (by grind only [Window.inside, Slice.bounded, Slice.toList_toVector, sizeMax])
    grind only [Window.inside, Slice.bounded, Slice.toList_toVector, sizeMax, List.length_cons,
      List.length_nil]

-- Advance RFC 4252 user-authentication state with bounded failure retries.
set_option mp.autoProve false in
public mp def stepUserAuth (st : &mut UserAuthState) (method : AuthMethod)
  (isPkQuery verified : Bool) requires Spec.UserAuthWf st ∧ 0 < st.maxAttempts ensures
  Spec.UserAuthWf st' ∧
    st'.maxAttempts = st.maxAttempts ∧
    (st.phase = .succeeded → st' = st ∧ result = .succeeded) ∧
    (st.phase = .failed → st' = st ∧ result = .failed) ∧
    result = st'.phase ∧
    (verified = false ∧ st.phase ≠ .succeeded → result ≠ .succeeded) :
  AuthPhase := do
  match st.phase with
  | .succeeded =>
    return .succeeded
  | .failed =>
    return .failed
  | .ready | .pkOk =>
    let mut ok := verified
    let mut isPk := false
    match method with
    | .none =>
      ok := st.allowNone && verified
    | .publickey =>
      isPk := true
    | .password =>
      ok := verified
    if ok then
      if isPk && isPkQuery then
        st.phase := .pkOk
        return .pkOk
      st.phase := .succeeded
      return .succeeded
    st.attempts := st.attempts + 1
    if st.attempts == st.maxAttempts then
      st.phase := .failed
      return .failed
    st.phase := .ready
    return .ready

mp prove stepUserAuth by
  mp_vcgen
  all_goals try have := st.maxAttempts.toNat_lt
  all_goals try rcases st with ⟨phase, attempts, maxAttempts, allowNone⟩
  all_goals
    simp only [stepUserAuth.Pre, stepUserAuth.Post, Spec.UserAuthWf, beq_iff_eq, Bool.not_eq_true,
      ← UInt64.toNat_inj, UInt64.toNat_add, UInt64.toNat_ofNat, Scalar.toNat_u64, Scalar.bound_u64,
      Nat.reducePow, reduceCtorEq, false_implies, true_implies, true_or, or_true, or_self,
      and_self] at *
  all_goals try subst phase
  all_goals
    simp only [reduceCtorEq, false_implies, true_implies, true_or, or_true, or_self, and_self] at *
  all_goals mp_split_hyps
  all_goals repeat any_goals apply And.intro
  all_goals try exact fun _ => trivial
  all_goals try exact fun ⟨_, h⟩ => absurd rfl h
  all_goals try exact fun _ => by simp_all
  all_goals try trivial
  all_goals try omega

end Millipede.Examples.Ssh.KexAuth

mp unit
