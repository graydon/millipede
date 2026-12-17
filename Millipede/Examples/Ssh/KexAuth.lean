module

public import Millipede.Lib.Bytes
public import Millipede.Lib.Writer

/-!
# Verified SSH key exchange and user authentication

Pure specifications (`Spec`) and verified Millipede implementations for RFC 4253 /
`mlkem768x25519-sha256` `KEXINIT` algorithm negotiation, exchange hash `H` and KDF preimages,
OpenSSH `ssh-ed25519` blobs, and RFC 4252 user authentication with constant-time `Secret` ops.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Ssh.KexAuth

open Millipede Millipede.Lib

public abbrev msgKexInit : UInt8 := 20
public abbrev msgUserAuthReq : UInt8 := 50
public abbrev msgUserAuthFailure : UInt8 := 51
public abbrev msgUserAuthSuccess : UInt8 := 52
public abbrev maxListBytes : Nat := 4096
public abbrev maxSecretBytes : Nat := 256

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

@[expose] public def toOpt {ε α : Type} : Result ε α → Option α
  | .ok a => some a
  | .err _ => none

public abbrev SpanOk (bound : Nat) (sp : SpanRange) : Prop :=
  sp.off + sp.len ≤ bound

public abbrev OkSpan (bound : Nat) (sp : SpanRange) : Prop :=
  SpanOk bound sp ∧ sp.len ≤ maxListBytes

@[expose] public def KexInitOk (bound : Nat) (v : KexInitView) : Prop :=
  OkSpan bound v.kex ∧ OkSpan bound v.hostKey ∧ OkSpan bound v.encC2s ∧
  OkSpan bound v.encS2c ∧ OkSpan bound v.macC2s ∧ OkSpan bound v.macS2c ∧
  OkSpan bound v.compC2s ∧ OkSpan bound v.compS2c

@[expose] public def sliceSpan (buf : List UInt8) (sp : SpanRange) : List UInt8 :=
  (buf.drop sp.off).take sp.len

@[expose] public def u32 (v : Nat) : List Nat :=
  (encodeBE 4 v).map UInt8.toNat

@[expose] public def sshStr (b : List Nat) : List Nat :=
  u32 b.length ++ b

@[expose] public def stripZeros : List Nat → List Nat
  | 0 :: rest => stripZeros rest
  | bs => bs

@[expose] public def sshMpint (mag : List Nat) : List Nat :=
  match stripZeros mag with
  | [] => u32 0
  | b :: rest => sshStr (if 128 ≤ b then 0 :: b :: rest else b :: rest)

@[expose] public def sharedSecretWire : KexAlg → List Nat → List Nat
  | .mlkem768x25519, rawK => sshStr rawK
  | .curve25519, rawK => sshMpint rawK

@[expose] public def exchangeTranscript (alg : KexAlg)
    (vc vs ic is ks qc qs rawK : List Nat) : List Nat :=
  sshStr vc ++ sshStr vs ++ sshStr ic ++ sshStr is ++ sshStr ks ++
    sshStr qc ++ sshStr qs ++ sharedSecretWire alg rawK

public theorem exchangeTranscript_mlkem_length (vc vs ic is ks qc qs rawK : List Nat) :
    (exchangeTranscript .mlkem768x25519 vc vs ic is ks qc qs rawK).length =
      32 + vc.length + vs.length + ic.length + is.length +
        ks.length + qc.length + qs.length + rawK.length := by
  simp only [exchangeTranscript, sharedSecretWire, sshStr, u32, encodeBE, List.length_map,
    List.length_append, List.length_nil, List.length_cons]
  omega

@[expose] public def ed25519Tag : List Nat := (#b"ssh-ed25519".toList).map UInt8.toNat

@[expose] public def encodeEd25519Blob (payload : List Nat) : List Nat :=
  sshStr ed25519Tag ++ sshStr payload

@[expose] public def parseEd25519Blob (expectedLen : Nat) (bs : List Nat) : Option (List Nat) :=
  if bs.length == 19 + expectedLen && bs.take 15 == sshStr ed25519Tag &&
      (bs.drop 15).take 4 == u32 expectedLen then
    some (bs.drop 19)
  else
    none

public theorem parseEd25519Blob_encode {n : Nat} {payload : List Nat} (hp : payload.length = n) :
    parseEd25519Blob n (encodeEd25519Blob payload) = some payload := by
  have h15 : (sshStr ed25519Tag).length = 15 := rfl
  have h4 : (u32 n).length = 4 := by simp [u32, encodeBE]
  have hd : (encodeEd25519Blob payload).drop 15 = u32 n ++ payload := by
    rw [encodeEd25519Blob, List.drop_left' h15, sshStr, hp]
  have hl : (encodeEd25519Blob payload).length = 19 + n := by
    rw [encodeEd25519Blob, List.length_append, h15, sshStr, List.length_append, hp, h4]
    omega
  rw [parseEd25519Blob, hl, encodeEd25519Blob, List.take_left' h15, ← encodeEd25519Blob, hd,
    List.take_left' h4, show (19 : Nat) = 15 + 4 from rfl, ← List.drop_drop, hd,
    List.drop_left' h4]
  simp

public theorem encodeEd25519Blob_parse {n : Nat} {bs payload : List Nat}
    (h : parseEd25519Blob n bs = some payload) :
    encodeEd25519Blob payload = bs ∧ payload.length = n := by
  simp only [parseEd25519Blob, Bool.and_eq_true, beq_iff_eq] at h
  split at h
  · cases h
    rename_i hc
    have hplen : (bs.drop 19).length = n := by simp [hc.1.1]
    rw [encodeEd25519Blob, show sshStr (bs.drop 19) = u32 (bs.drop 19).length ++ bs.drop 19
      from rfl, hplen, ← hc.2, ← hc.1.2, show (19 : Nat) = 15 + 4 from rfl,
      ← List.drop_drop, List.take_append_drop, List.take_append_drop]
    exact ⟨rfl, rfl⟩
  · cases h

@[expose] public def deriveKey (hash : List Nat → List Nat) (encK h : List Nat)
    (tag : Nat) (sessionId : List Nat) (needed : Nat) : List Nat :=
  let rec kdfBlocks (acc : List Nat) : Nat → List Nat
    | 0 => acc
    | n + 1 => kdfBlocks (acc ++ hash (encK ++ h ++ acc)) n
  (kdfBlocks (hash (encK ++ h ++ [tag] ++ sessionId)) needed).take needed

@[expose] public def UserAuthWf (st : UserAuthState) : Prop :=
  st.attempts.toNat ≤ st.maxAttempts.toNat ∧
    (st.phase = .failed → st.attempts = st.maxAttempts) ∧
    ((st.phase = .ready ∨ st.phase = .pkOk) → st.attempts.toNat < st.maxAttempts.toNat)

@[expose] public def kexTok : KexAlg → List UInt8
  | .mlkem768x25519 => #b"mlkem768x25519-sha256".toList
  | .curve25519 => #b"curve25519-sha256".toList

@[expose] public def hkTok : HostKeyAlg → List UInt8
  | .sshEd25519 => #b"ssh-ed25519".toList
  | .mldsa65 => #b"mldsa65".toList

@[expose] public def methodTok : AuthMethod → List UInt8
  | .none => #b"none".toList
  | .publickey => #b"publickey".toList
  | .password => #b"password".toList

@[expose] public def hasTokAt (xs tok : List UInt8) (pos : Nat) : Bool :=
  (pos == 0 || xs[pos - 1]? == some 44) && decide (pos + tok.length ≤ xs.length) &&
  ((xs.drop pos).take tok.length == tok) &&
  (pos + tok.length == xs.length || xs[pos + tok.length]? == some 44) && decide (0 < tok.length)

@[expose] public def tokPosAux (xs tok : List UInt8) : Nat → Nat
  | 0 => xs.length
  | k + 1 =>
    let p := tokPosAux xs tok k
    if p < xs.length then p else if hasTokAt xs tok k then k else xs.length

@[expose] public def tokPos (xs tok : List UInt8) : Nat :=
  tokPosAux xs tok xs.length

public theorem tokPosAux_spec (xs tok : List UInt8) (k : Nat) :
    let p := tokPosAux xs tok k
    p ≤ xs.length ∧ (p < xs.length →
      hasTokAt xs tok p = true ∧ ∀ q < p, hasTokAt xs tok q = false) ∧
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

@[expose] public def candPos (c s tok : List UInt8) : Nat :=
  if tokPos s tok < s.length then tokPos c tok else c.length

@[expose] public def pick3 (c s t0 t1 t2 : List UInt8) : Option Nat :=
  let p0 := candPos c s t0
  let p1 := candPos c s t1
  let p2 := candPos c s t2
  if p0 == c.length && p1 == c.length && p2 == c.length then none
  else if p0 ≤ p1 && p0 ≤ p2 then some 0
  else if p1 ≤ p2 then some 1
  else some 2

public theorem pick3_client_first {c s t0 t1 t2 : List UInt8} {idx : Nat}
    (h : pick3 c s t0 t1 t2 = some idx) :
    let sel := if idx = 0 then t0 else if idx = 1 then t1 else t2
    tokPos c sel < c.length ∧ tokPos s sel < s.length ∧
      candPos c s sel ≤ candPos c s t0 ∧ candPos c s sel ≤ candPos c s t1 ∧
      candPos c s sel ≤ candPos c s t2 := by
  have hle := fun t => (tokPosAux_spec c t c.length).1
  simp only [pick3, candPos, tokPos] at h ⊢
  repeat
    split at h
    · try cases h
    · skip
  all_goals grind

@[expose] public def pick2 (c s t0 t1 : List UInt8) : Option Bool :=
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
    have hne : ¬(candPos c s t0 == c.length && candPos c s t1 == c.length &&
        candPos c s t1 == c.length) = true := by
      simp_all
    simp only [hne]
    by_cases hle : candPos c s t0 ≤ candPos c s t1
    · simp [hle]
    · simp [hle]

@[expose] public def bothFirst (c s tok : List UInt8) : Bool :=
  0 < c.length && tokPos c tok == 0 && 0 < s.length && tokPos s tok == 0

@[expose] public def pickKexSpec (c0 s0 : List UInt8) : Option KexAlg := do
  let isMl ← pick2 c0 s0 (kexTok .mlkem768x25519) (kexTok .curve25519)
  pure (if isMl then .mlkem768x25519 else .curve25519)

@[expose] public def pickHkSpec (c1 s1 : List UInt8) : Option HostKeyAlg := do
  let isEd ← pick2 c1 s1 (hkTok .sshEd25519) (hkTok .mldsa65)
  pure (if isEd then .sshEd25519 else .mldsa65)

@[expose] public def pickCipherSpec (ce se : List UInt8) : Option CipherAlg := do
  let ci ← pick3 ce se (#b"chacha20-poly1305@openssh.com".toList)
    (#b"aes256-gcm@openssh.com".toList) (#b"aes256-ctr".toList)
  pure (if ci == 0 then .chacha20Poly1305
    else if ci == 1 then .aes256Gcm else .aes256Ctr)

@[expose] public def pickMacSpec (cm sm : List UInt8) : CipherAlg → Option MacAlg
  | .aes256Ctr => do
    let isEtm ← pick2 cm sm (#b"hmac-sha2-256-etm@openssh.com".toList)
      (#b"hmac-sha2-256".toList)
    pure (if isEtm then .hmacSha256Etm else .hmacSha256)
  | _ => pure .implicit

@[expose] public def suites (ce se cm sm cc sc : List UInt8) : Option DirSuites := do
  let cipher ← pickCipherSpec ce se
  let mac ← pickMacSpec cm sm cipher
  let isNone ← pick2 cc sc (#b"none".toList) (#b"zlib@openssh.com".toList)
  pure ⟨cipher, mac, if isNone then .none else .zlibOpenssh⟩

@[expose] public def suitesDir (cPkt sPkt : List UInt8) (cv sv : KexInitView) (isC2s : Bool) :
    Option DirSuites :=
  if isC2s then
    suites (sliceSpan cPkt cv.encC2s) (sliceSpan sPkt sv.encC2s)
      (sliceSpan cPkt cv.macC2s) (sliceSpan sPkt sv.macC2s)
      (sliceSpan cPkt cv.compC2s) (sliceSpan sPkt sv.compC2s)
  else
    suites (sliceSpan cPkt cv.encS2c) (sliceSpan sPkt sv.encS2c)
      (sliceSpan cPkt cv.macS2c) (sliceSpan sPkt sv.macS2c)
      (sliceSpan cPkt cv.compS2c) (sliceSpan sPkt sv.compS2c)

@[expose] public def kex (cPkt sPkt : List UInt8) (cv sv : KexInitView) : Option NegotiatedKex := do
  let c0 := sliceSpan cPkt cv.kex
  let s0 := sliceSpan sPkt sv.kex
  let c1 := sliceSpan cPkt cv.hostKey
  let s1 := sliceSpan sPkt sv.hostKey
  let kAlg ← pickKexSpec c0 s0
  let hkAlg ← pickHkSpec c1 s1
  let c2s ← suitesDir cPkt sPkt cv sv true
  let s2c ← suitesDir cPkt sPkt cv sv false
  let guess := !cv.firstFollows ||
    (bothFirst c0 s0 (kexTok kAlg) && bothFirst c1 s1 (hkTok hkAlg))
  pure ⟨kAlg, hkAlg, c2s, s2c, guess⟩

public theorem kex_det {cPkt sPkt : List UInt8} {cv sv : KexInitView} {a b : NegotiatedKex}
    (ha : kex cPkt sPkt cv sv = some a) (hb : kex cPkt sPkt cv sv = some b) : a = b :=
  Option.some.inj (ha.symm.trans hb)

@[expose] public def UserAuthReqOk (pkt : List UInt8) (v : UserAuthView) : Prop :=
  pkt[0]? = some msgUserAuthReq ∧
  OkSpan pkt.length v.user ∧ OkSpan pkt.length v.service ∧
  OkSpan pkt.length v.alg ∧ OkSpan pkt.length v.blob ∧ OkSpan pkt.length v.extra ∧
  SpanOk pkt.length ⟨v.service.off + v.service.len + 4, (methodTok v.method).length⟩ ∧
  sliceSpan pkt ⟨v.service.off + v.service.len + 4, (methodTok v.method).length⟩ =
    methodTok v.method ∧
  (v.method = .password → v.flag = false ∧ v.blob.len ≤ maxSecretBytes)

end Spec

theorem getElem_toVector {α : Type} (s : Slice α) (i : Nat) (h : i < s.toList.length) :
    s.toVector[i] = s.toList[i] := rfl

@[local grind =]
theorem range_length (n : Nat) : ({ lo := 0, hi := n } : Range usize).toList.length = n := by
  simp [Range.toList]

theorem encodeBE_mod4 (v : Nat) : encodeBE 4 (v % 4294967296) = encodeBE 4 v := by
  simp only [encodeBE, List.nil_append, List.cons_append, List.cons.injEq, and_true,
    ← UInt8.toNat_inj, UInt8.toNat_ofNat']
  omega

theorem toNat_isZero_byte (x : UInt8) :
    ((1 : UInt64) - ((x.toUInt64 + 255) >>> 8)).toNat = if x = 0 then 1 else 0 := by
  by_cases hx : x = 0
  · subst hx
    decide
  · have hx0 : 0 < x.toNat := Nat.pos_of_ne_zero fun h => hx (UInt8.toNat_inj.mp h)
    have hxlt := x.toNat_lt
    have hs1 : ((x.toUInt64 + 255) >>> 8) = 1 := UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_shiftRight, UInt64.toNat_add, Nat.shiftRight_eq_div_pow]
      simp
      omega)
    simp [hx, hs1]

theorem take4_drop_eq {α : Type} (l : List α) (i : Nat) (h : i + 4 ≤ l.length) :
    (l.drop i).take 4 =
      [l[i]'(by omega), l[i + 1]'(by omega), l[i + 2]'(by omega), l[i + 3]'(by omega)] := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  simp [List.take]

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
variable {ℓ : Secrecy}

-- Write `v` as four big-endian bytes into a writer buffer.
set_option mp.autoProve false in
public mp def putU32 (w : &mut Writer (Labeled ℓ UInt8)) (v : UInt64)
    requires w.pos + 4 ≤ w.end
    ensures w'.written = w.written ++ Spec.u32 (v % 2 ^ 32) ∧ w'.pos = w.pos + 4 ∧
      w'.end = w.end : Unit := do
  w.put (v >>> 24 &&& 255).toUInt8
  w.put (v >>> 16 &&& 255).toUInt8
  w.put (v >>> 8 &&& 255).toUInt8
  w.put (v &&& 255).toUInt8
mp prove putU32 by
  mp_vcgen
  all_goals try have := w.inside
  all_goals simp_all [putU32.Pre, putU32.Post, Window.pos, Window.end, Window.start_lo,
    Window.start_hi, Scalar.toNat, UInt64.toNat_and, UInt64.toNat_shiftRight, and_255_lt,
    written_put, Spec.u32, encodeBE_mod4, encodeBE_four]
  all_goals try omega

set_option mp.autoProve false in
private mp def putBytes (w : &mut Writer (Labeled ℓ UInt8)) (src : &[Labeled ℓ UInt8])
    requires w.pos + src.len ≤ w.end
    ensures w'.written = w.written ++ src.toList.map UInt8.toNat ∧
      w'.pos = w.pos + src.len ∧ w'.end = w.end : Unit := do
  let mut idx : usize := 0
  for _ in src
      invariant pref _ => idx' = pref.length ∧ idx' ≤ src.len ∧
        w'.lo = w.lo + pref.length ∧ w'.hi = w.hi ∧
        w'.written = w.written ++ (src.toList.take pref.length).map UInt8.toNat do
    w.put src[idx]
    idx := idx + 1
mp prove putBytes by
  mp_vcgen
  all_goals try have := Range.split_usize hsplit
  all_goals try have := w.inside
  all_goals try have := src.bounded
  all_goals have := sizeMax_eq
  all_goals simp only [putBytes.Pre, putBytes.Post, range_length, Slice.len,
    Slice.toList_toVector, getElem_toVector, Window.pos, Window.end, Window.start_lo,
    Window.start_hi, Scalar.toNat_usize, Scalar.bound_usize, List.take_zero, List.map_nil,
    List.append_nil, List.length_append, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.add_zero, true_and, and_true, and_self] at *
  all_goals repeat any_goals apply And.intro
  all_goals try omega
  · have hx : x.lo = w'.lo + 1 := by omega
    rw [hx, List.take_succ_eq_append_getElem (by omega), List.map_append,
      List.map_cons, List.map_nil, written_put, hinv.2.2.2.2]
    simp only [hinv.1, List.append_assoc]
  · rw [List.take_of_length_le (Nat.le_refl _)] at hinv
    exact hinv.2.2.2.2

-- Write a length-prefixed SSH string with compatible secrecy label.
set_option mp.autoProve false in
public mp def putSshStr (w : &mut Writer (Labeled ℓ UInt8)) (src : &[Labeled ℓ UInt8])
    requires w.pos + 4 + src.len ≤ w.end
    ensures w'.written = w.written ++ Spec.sshStr (src.toList.map UInt8.toNat) ∧
      w'.pos = w.pos + 4 + src.len ∧ w'.end = w.end : Unit := do
  putU32 (&mut w) src.len.toUInt64
  putBytes (&mut w) src
mp prove putSshStr by
  mp_vcgen
  all_goals try have := w.inside
  all_goals try have := src.bounded
  all_goals have := sizeMax_eq
  all_goals simp only [putSshStr.Pre, putSshStr.Post, putU32.Pre, putU32.Post, putBytes.Pre,
    putBytes.Post, Spec.sshStr, Window.pos, Window.end, Window.start_lo, Window.start_hi,
    Slice.len, Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList,
    UInt64.toNat_ofNat', Nat.reducePow, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
    List.length_map, and_self, ↓reduceIte] at *
  all_goals try omega
  all_goals try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]

-- Serialize the exchange hash `H` preimage for `mlkem768x25519-sha256` without leaking `rawK`.
set_option mp.autoProve false in
public mp def buildHybridKexTranscript (vc vs ic is ks qc qs : &[UInt8]) (rawK : &[Secret UInt8])
    (w : &mut Writer (Secret UInt8))
    requires w.pos + 32 + vc.len + vs.len + ic.len + is.len + ks.len + qc.len + qs.len +
      rawK.len ≤ w.end
    ensures w'.written = w.written ++ Spec.exchangeTranscript .mlkem768x25519
      (vc.toList.map UInt8.toNat) (vs.toList.map UInt8.toNat) (ic.toList.map UInt8.toNat)
      (is.toList.map UInt8.toNat) (ks.toList.map UInt8.toNat) (qc.toList.map UInt8.toNat)
      (qs.toList.map UInt8.toNat) (rawK.toList.map UInt8.toNat) : Unit := do
  putSshStr (&mut w) vc
  putSshStr (&mut w) vs
  putSshStr (&mut w) ic
  putSshStr (&mut w) is
  putSshStr (&mut w) ks
  putSshStr (&mut w) qc
  putSshStr (&mut w) qs
  putSshStr (&mut w) rawK
mp prove buildHybridKexTranscript by
  mp_vcgen
  all_goals simp only [buildHybridKexTranscript.Pre, buildHybridKexTranscript.Post,
    putSshStr.Pre, putSshStr.Post, Window.pos, Window.end, Window.start_lo, Window.start_hi,
    Slice.len, Slice.toList_toVector, Slice.toList_ofVector, Nat.sub_zero, Nat.add_zero,
    Nat.zero_add, and_self, ↓reduceIte] at *
  all_goals try omega
  all_goals try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
  mp_split_hyps
  simp_all only [Spec.exchangeTranscript, Spec.sharedSecretWire, List.append_assoc, and_self]

-- Encode an `SSH_MSG_USERAUTH_REQUEST` with password secret material.
set_option mp.autoProve false in
public mp def encodeUserAuthPassword (user service : &[UInt8]) (pw : &[Secret UInt8])
    (w : &mut Writer (Secret UInt8))
    requires w.pos + 26 + user.len + service.len + pw.len ≤ w.end
    ensures w'.written = w.written ++ ([50] ++ Spec.sshStr (user.toList.map UInt8.toNat) ++
      Spec.sshStr (service.toList.map UInt8.toNat) ++
      Spec.sshStr (#b"password".toList.map UInt8.toNat) ++ [0] ++
      Spec.sshStr (pw.toList.map UInt8.toNat)) : Unit := do
  w.put msgUserAuthReq
  putSshStr (&mut w) user
  putSshStr (&mut w) service
  putSshStr (&mut w) (&"password")
  w.put 0
  putSshStr (&mut w) pw
mp prove encodeUserAuthPassword by
  mp_vcgen
  all_goals try have := w.inside
  all_goals try have := w_data.bounded
  all_goals have := sizeMax_eq
  all_goals simp only [encodeUserAuthPassword.Pre, encodeUserAuthPassword.Post, putSshStr.Pre,
    putSshStr.Post, Window.pos, Window.end, Window.start_lo, Window.start_hi, Slice.len,
    Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList, Scalar.toNat_usize,
    Scalar.bound_usize, Nat.sub_zero, Nat.add_zero, Nat.zero_add, and_self, ↓reduceIte] at *
  all_goals try omega
  all_goals try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
  mp_split_hyps
  simp_all only [Spec.sshStr, written_put, Slice.toList_toVector, UInt8.toNat_ofNat,
    List.append_assoc, and_self]

end WireWriters

section CtOps
set_option mp.constantTime true
variable {ℓ : Secrecy}

-- Constant-time byte-slice equality returning `1` when equal and `0` otherwise.
set_option mp.autoProve false in
public mp def ctEqBytes (a b : &[Labeled ℓ UInt8])
    requires a.len ≤ maxListBytes
    ensures result = if a.toList = b.toList then 1 else 0 : Labeled ℓ UInt64 := do
  if a.len != b.len then
    return 0
  let mut acc : Labeled ℓ UInt8 := 0
  for i in (0 : usize)...<min a.len maxListBytes
      invariant pref _ => (acc' = 0 ↔ a.toList.take pref.length = b.toList.take pref.length) do
    acc := acc ||| (a[i] ^^^ b[i])
  return (1 : UInt64) -% ((acc.toUInt64 +% 255) >>> 8)
mp prove ctEqBytes by
  have hx : ∀ u v : UInt8, (u ||| v = 0) ↔ (u = 0 ∧ v = 0) := fun u v => by
    simp only [← UInt8.toNat_inj, UInt8.toNat_or, UInt8.toNat_zero, Nat.or_eq_zero_iff]
  have hxor : ∀ u v : UInt8, (u ^^^ v = 0) ↔ u = v := fun u v =>
    ⟨fun h => by
      simpa [UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero] using congrArg (· ^^^ v) h,
     fun h => by
      subst h
      simp [UInt8.xor_self]⟩
  mp_vcgen
  all_goals try have := Range.split_usize hsplit
  all_goals try simp only [ctEqBytes.Pre, ctEqBytes.Post, range_length, getElem_toVector,
    Slice.len, Scalar.toNat_u64, List.length_append, List.length_cons, List.length_nil,
    Nat.zero_add, toNat_isZero_byte] at *
  all_goals try omega
  · by_cases heq : a.toList = b.toList
    · have := congrArg List.length heq
      simp_all
    · simp [heq]
  all_goals grind [List.take_succ_eq_append_getElem, List.take_of_length_le, List.append_inj]

end CtOps

-- Explicitly release only the 1-bit constant-time comparison result.
public mp def releaseAuthMatch (m : Secret UInt64)
    ensures result = (m != 0) : Bool :=
  declassify m != 0

-- Encode an `SSH_MSG_USERAUTH_FAILURE` response frame.
set_option mp.autoProve false in
public mp def encodeUserAuthFailure (cont : &[UInt8]) (partialSuccess : Bool)
    (w : &mut Writer UInt8)
    requires w.pos + 6 + cont.len ≤ w.end
    ensures w'.written = w.written ++ ([msgUserAuthFailure.toNat] ++
      Spec.sshStr (cont.toList.map UInt8.toNat) ++ [if partialSuccess then 1 else 0]) : Unit := do
  w.put msgUserAuthFailure
  putSshStr (&mut w) cont
  w.put (if partialSuccess then 1 else 0)
mp prove encodeUserAuthFailure by
  mp_vcgen
  all_goals try have := w.inside
  all_goals try have := cont.bounded
  all_goals have := sizeMax_eq
  all_goals simp only [encodeUserAuthFailure.Pre, encodeUserAuthFailure.Post, putSshStr.Pre,
    putSshStr.Post, Window.pos, Window.end, Window.start_lo, Window.start_hi, Slice.len,
    Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList, Scalar.toNat_usize,
    Scalar.bound_usize, Nat.sub_zero, Nat.add_zero, Nat.zero_add, and_self, ↓reduceIte] at *
  all_goals try omega
  all_goals try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
  all_goals try split
  all_goals mp_split_hyps
  all_goals simp_all [written_put, List.append_assoc]

-- Encode an `SSH_MSG_USERAUTH_SUCCESS` response frame.
public mp def encodeUserAuthSuccess (w : &mut Writer UInt8)
    requires w.pos + 1 ≤ w.end
    ensures w'.written = w.written ++ [msgUserAuthSuccess.toNat] : Unit :=
  w.put msgUserAuthSuccess

-- Read a big-endian 32-bit unsigned word from `buf` at `off`.
set_option mp.autoProve false in
public mp def readU32At (buf : &[UInt8]) (off : usize)
    requires off + 4 ≤ buf.len
    ensures result = decodeBE ((buf.toList.drop off).take 4) ∧ result < 2 ^ 32 : UInt64 :=
  BE4.get ⟨#v[buf[off], buf[off + 1], buf[off + 2], buf[off + 3]]⟩
mp prove readU32At by
  mp_vcgen
  all_goals have := buf.bounded
  all_goals have := sizeMax_eq
  all_goals simp_all [readU32At.Pre, readU32At.Post, BE4.get.Pre, BE4.get.Post, Slice.len,
    getElem_toVector, take4_drop_eq, Scalar.toNat_usize, Scalar.bound_usize]
  all_goals try omega

-- Parse one bounded SSH length-prefixed span starting at `off`.
set_option mp.autoProve false in
public mp def takeSshSpan (buf : &[UInt8]) (off maxLen : usize)
    requires off ≤ buf.len
    ensures ∀ sp, result = ok sp → Spec.SpanOk buf.len sp ∧ sp.off = off + 4 ∧
      sp.len ≤ maxLen ∧ sp.len = decodeBE ((buf.toList.drop off).take 4) :
    Result Unit SpanRange := do
  if buf.len - off < 4 then
    return err ()
  let n := readU32At buf off
  if n > maxLen.toUInt64 || n > (buf.len - off - 4).toUInt64 then
    return err ()
  return ok ⟨off + 4, n.toUsize⟩
mp prove takeSshSpan by
  mp_vcgen
  all_goals have := buf.bounded
  all_goals have := sizeMax_eq
  all_goals simp_all [takeSshSpan.Pre, takeSshSpan.Post, Spec.SpanOk, readU32At.Pre,
    readU32At.Post, Slice.len, Scalar.toNat_usize, Scalar.bound_usize,
    UInt64.le_iff_toNat_le, UInt64.toNat_ofNat']
  all_goals try omega

set_option mp.autoProve false in
private mp def nextSpan (pkt : &[UInt8]) (off : &mut usize) (maxLen : usize) (okFlag : &mut Bool)
    requires off ≤ pkt.len ∧ maxLen ≤ maxListBytes
    ensures off' ≤ pkt.len ∧
      (okFlag' → okFlag ∧ Spec.OkSpan pkt.len result ∧ result.off = off + 4 ∧
        result.off + result.len = off' ∧ result.len ≤ maxLen) : SpanRange := do
  if !okFlag then
    return ⟨0, 0⟩
  match takeSshSpan pkt off maxLen with
  | err _ =>
    okFlag := false
    return ⟨0, 0⟩
  | ok sp =>
    off := sp.off + sp.len
    return sp
mp prove nextSpan by
  mp_vcgen
  all_goals try have := pkt.bounded
  all_goals have := sizeMax_eq
  all_goals simp only [nextSpan.Pre, nextSpan.Post, takeSshSpan.Pre, takeSshSpan.Post,
    Spec.OkSpan, Spec.SpanOk, maxListBytes, Slice.len, Slice.toList_toVector,
    Scalar.toNat_usize, Scalar.bound_usize, Nat.reducePow, Bool.not_eq_true',
    Bool.not_eq_false, and_self, ↓reduceIte] at *
  all_goals try simp_all only [Result.ok.injEq, forall_eq', reduceCtorEq, false_implies,
    true_implies]
  all_goals try trivial
  all_goals try omega
  all_goals
    try intro _
    repeat any_goals apply And.intro
    all_goals try trivial
    all_goals try omega

set_option mp.autoProve false in
private mp def eqSpan (buf : &[UInt8]) (off len : usize) (tag : &[UInt8])
    requires off + len ≤ buf.len ∧ len ≤ maxListBytes
    ensures result = (Spec.sliceSpan buf.toList ⟨off, len⟩ = tag.toList) : Bool :=
  ctEqBytes (&buf[off...<(off + len)]) tag == 1
mp prove eqSpan by
  mp_vcgen
  all_goals have := buf.bounded
  all_goals have := tag.bounded
  all_goals have := sizeMax_eq
  all_goals simp only [eqSpan.Pre, eqSpan.Post, Spec.sliceSpan, ctEqBytes.Pre, ctEqBytes.Post,
    Slice.len, Slice.toList_toVector, Scalar.toNat_usize, Nat.add_sub_cancel_left,
    beq_iff_eq] at *
  all_goals try grind

-- Parse an OpenSSH `ssh-ed25519` public key or signature blob of fixed payload length.
set_option mp.autoProve false in
public mp def parseEd25519Blob (blob : &[UInt8]) (expectedLen : usize)
    ensures ∀ sp, result = ok sp → Spec.SpanOk blob.len sp ∧ sp = ⟨19, expectedLen⟩ ∧
      blob.len = 19 + expectedLen ∧ decodeBE ((blob.toList.drop 0).take 4) = 11 ∧
      Spec.sliceSpan blob.toList ⟨4, 11⟩ = #b"ssh-ed25519".toList ∧
      decodeBE ((blob.toList.drop 15).take 4) = expectedLen : Result Unit SpanRange := do
  if blob.len < 19 then
    return err ()
  if blob.len - 19 != expectedLen then
    return err ()
  if readU32At blob 0 != 11 then
    return err ()
  if !eqSpan blob 4 11 (&"ssh-ed25519") then
    return err ()
  if readU32At blob 15 != expectedLen.toUInt64 then
    return err ()
  return ok ⟨19, expectedLen⟩
mp prove parseEd25519Blob by
  mp_vcgen
  all_goals have := blob.bounded
  all_goals have := sizeMax_eq
  all_goals simp_all only [parseEd25519Blob.Pre, parseEd25519Blob.Post, Spec.SpanOk,
    Spec.sliceSpan, readU32At.Pre, readU32At.Post, eqSpan.Pre, eqSpan.Post, Slice.len,
    Slice.toList_toVector, Vector.toList_mk, Scalar.toNat_usize, UInt64.toNat_ofNat,
    UInt64.toNat_ofNat', Nat.reducePow, Result.ok.injEq, reduceCtorEq, bne_iff_ne, ne_eq,
    Decidable.not_not, Bool.not_eq_true', Bool.not_eq_false, decide_eq_true_eq,
    Nat.sub_zero, Nat.zero_add, forall_eq', false_implies, and_self, ↓reduceIte]
  all_goals try exact fun _ => trivial
  all_goals try trivial
  all_goals repeat any_goals apply And.intro
  all_goals try trivial
  all_goals try omega

-- Check whether comma-delimited `tok` occurs at byte offset `pos` in `haystack`.
set_option mp.autoProve false in
private mp def tokenMatchesAt (haystack tok : &[UInt8]) (pos : usize)
    requires 0 < tok.len ∧ tok.len ≤ maxListBytes ∧ haystack.len ≤ maxListBytes
    ensures result = Spec.hasTokAt haystack.toList tok.toList pos : Bool := do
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
  all_goals simp only [tokenMatchesAt.Pre, tokenMatchesAt.Post, Spec.hasTokAt, Spec.sliceSpan,
    eqSpan.Pre, eqSpan.Post, getElem_toVector, Slice.len, Scalar.toNat_usize, Scalar.bound_usize,
    bne_iff_ne, decide_eq_true_eq, and_self, ↓reduceIte] at *
  all_goals try omega
  all_goals try
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  all_goals try grind (gen := 6) [List.getElem?_eq_getElem]

set_option mp.autoProve false in
private mp def findTokPos (xs tok : &[UInt8])
    requires xs.len ≤ maxListBytes ∧ 0 < tok.len ∧ tok.len ≤ maxListBytes
    ensures Spec.tokPos xs.toList tok.toList = result : usize := do
  let mut found : usize := xs.len
  let mut pos : usize := 0
  for _ in xs
      invariant pref _ => pos' = pref.length ∧ pos' ≤ xs.len ∧
        Spec.tokPosAux xs.toList tok.toList pref.length = found' do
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
  all_goals simp only [findTokPos.Pre, findTokPos.Post, tokenMatchesAt.Pre, tokenMatchesAt.Post,
    Spec.tokPos, range_length, Slice.len, Slice.toList_toVector, Scalar.toNat_usize,
    Scalar.bound_usize, beq_iff_eq, List.length_append, List.length_cons, List.length_nil,
    Nat.zero_add, true_and, and_self, ↓reduceIte] at *
  all_goals try
    (have hx := ‹_ = xs.toList›
     simp only [hx] at *)
  all_goals try
    (have ht := ‹_ = tok.toList›
     simp only [ht] at *)
  all_goals repeat any_goals apply And.intro
  all_goals try exact h_pre.2.1
  all_goals try exact h_pre.2.2
  all_goals try exact h_pre.1
  all_goals try simp only [Spec.tokPosAux]
  all_goals try omega
  all_goals try exact hinv.2.2.symm
  case loop_step._counter.then.then.right.right =>
    have hnot : ¬ Spec.tokPosAux xs.toList tok.toList pref.length < xs.toList.length := by omega
    have ht : Spec.hasTokAt xs.toList tok.toList pref.length = true := by simp_all
    simp [hnot, ht, hinv.1]
  case loop_step._counter.then.else.right.right =>
    have hnot : ¬ Spec.tokPosAux xs.toList tok.toList pref.length < xs.toList.length := by omega
    have hf : Spec.hasTokAt xs.toList tok.toList pref.length = false := by simp_all
    simp [hnot, hf, h_then]
  case loop_step._counter.else.right.right =>
    have hle := (Spec.tokPosAux_spec xs.toList tok.toList pref.length).1
    have hlt : Spec.tokPosAux xs.toList tok.toList pref.length < xs.toList.length := by omega
    rw [if_pos hlt, hinv.2.2]

set_option mp.autoProve false in
private mp def tokPosSpan (pkt : &[UInt8]) (sp : &SpanRange) (tok : &[UInt8])
    requires Spec.OkSpan pkt.len sp ∧ 0 < tok.len ∧ tok.len ≤ maxListBytes
    ensures Spec.tokPos (Spec.sliceSpan pkt.toList sp) tok.toList = result : usize :=
  findTokPos (&pkt[sp.off...<(sp.off + sp.len)]) tok
mp prove tokPosSpan by
  mp_vcgen
  all_goals have := pkt.bounded
  all_goals have := tok.bounded
  all_goals have := sizeMax_eq
  all_goals simp only [tokPosSpan.Pre, tokPosSpan.Post, Spec.OkSpan, Spec.SpanOk, Spec.sliceSpan,
    findTokPos.Pre, findTokPos.Post, maxListBytes, Slice.len, Slice.toList_toVector,
    Scalar.toNat_usize, Scalar.bound_usize, Nat.zero_add, Nat.add_sub_cancel_left,
    and_self, ↓reduceIte] at *
  all_goals repeat any_goals apply And.intro
  all_goals try trivial
  all_goals try
    by_cases h0 : sp.off = 0 ∧ sp.len = pkt.toList.length
    all_goals try simp_all only [and_self, and_true, ↓reduceIte, List.drop_zero, List.take_length,
      List.length_take, List.length_drop]
    all_goals try omega
  all_goals try omega

-- Parse an RFC 4253 `SSH_MSG_KEXINIT` packet into bounded algorithm-list spans.
set_option mp.autoProve false in
public mp def parseKexInit (pkt : &[UInt8])
    ensures ∀ v, result = ok v → Spec.KexInitOk pkt.len v :
    Result Unit KexInitView := do
  if pkt.len < 17 then
    return err ()
  if pkt[0] != msgKexInit then
    return err ()
  let mut off : usize := 17
  let mut okFlag := true
  let kex := nextSpan pkt (&mut off) 4096 (&mut okFlag)
  let hk := nextSpan pkt (&mut off) 4096 (&mut okFlag)
  let ec := nextSpan pkt (&mut off) 4096 (&mut okFlag)
  let es := nextSpan pkt (&mut off) 4096 (&mut okFlag)
  let mc := nextSpan pkt (&mut off) 4096 (&mut okFlag)
  let ms := nextSpan pkt (&mut off) 4096 (&mut okFlag)
  let cc := nextSpan pkt (&mut off) 4096 (&mut okFlag)
  let cs := nextSpan pkt (&mut off) 4096 (&mut okFlag)
  let _ := nextSpan pkt (&mut off) 4096 (&mut okFlag)
  let _ := nextSpan pkt (&mut off) 4096 (&mut okFlag)
  if !okFlag || pkt.len - off < 5 then
    return err ()
  return ok ⟨kex, hk, ec, es, mc, ms, cc, cs, pkt[off] != 0⟩
mp prove parseKexInit by
  mp_vcgen
  all_goals try have := pkt.bounded
  all_goals have := sizeMax_eq
  all_goals simp only [parseKexInit.Pre, parseKexInit.Post, nextSpan.Pre, nextSpan.Post,
    Spec.KexInitOk, Slice.len, Slice.toList_toVector, Scalar.toNat_usize, Nat.reducePow,
    bne_iff_ne, ne_eq, Bool.not_eq_true, Bool.not_eq_true', Bool.not_eq_false,
    decide_eq_false_iff_not, Result.ok.injEq, reduceCtorEq, forall_eq', false_implies,
    and_self, ↓reduceIte] at *
  all_goals try simp_all only [true_implies]
  all_goals try exact fun _ => trivial
  all_goals try trivial
  all_goals repeat any_goals apply And.intro
  all_goals try trivial
  all_goals try omega

set_option mp.autoProve false in
private mp def candPos (cPkt sPkt : &[UInt8]) (cSp sSp : &SpanRange) (tok : &[UInt8])
    requires Spec.OkSpan cPkt.len cSp ∧ Spec.OkSpan sPkt.len sSp ∧
      0 < tok.len ∧ tok.len ≤ maxListBytes
    ensures Spec.candPos (Spec.sliceSpan cPkt.toList cSp)
      (Spec.sliceSpan sPkt.toList sSp) tok.toList = result : usize := do
  if tokPosSpan sPkt (&sSp) tok < sSp.len then
    return tokPosSpan cPkt (&cSp) tok
  return cSp.len
mp prove candPos by
  mp_vcgen
  all_goals try have := cPkt.bounded
  all_goals try have := sPkt.bounded
  all_goals try have := tok.bounded
  all_goals have := sizeMax_eq
  all_goals simp only [candPos.Pre, candPos.Post, tokPosSpan.Pre, tokPosSpan.Post, Spec.candPos,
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
private mp def pick3 (cPkt sPkt : &[UInt8]) (cSp sSp : &SpanRange) (t0 t1 t2 : &[UInt8])
    requires Spec.OkSpan cPkt.len cSp ∧ Spec.OkSpan sPkt.len sSp ∧
      0 < t0.len ∧ t0.len ≤ maxListBytes ∧ 0 < t1.len ∧ t1.len ≤ maxListBytes ∧
      0 < t2.len ∧ t2.len ≤ maxListBytes
    ensures Spec.pick3 (Spec.sliceSpan cPkt.toList cSp) (Spec.sliceSpan sPkt.toList sSp)
      t0.toList t1.toList t2.toList = Spec.toOpt result : Result Unit usize := do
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
  all_goals simp only [pick3.Pre, pick3.Post, candPos.Pre, candPos.Post, Spec.toOpt, Spec.pick3,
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
private mp def pick2 (cPkt sPkt : &[UInt8]) (cSp sSp : &SpanRange) (t0 t1 : &[UInt8])
    requires Spec.OkSpan cPkt.len cSp ∧ Spec.OkSpan sPkt.len sSp ∧
      0 < t0.len ∧ t0.len ≤ maxListBytes ∧ 0 < t1.len ∧ t1.len ≤ maxListBytes
    ensures Spec.pick2 (Spec.sliceSpan cPkt.toList cSp) (Spec.sliceSpan sPkt.toList sSp)
      t0.toList t1.toList = Spec.toOpt result : Result Unit Bool := do
  match pick3 cPkt sPkt (&cSp) (&sSp) t0 t1 t1 with
  | err _ => return err ()
  | ok idx => return ok (idx == 0)
mp prove pick2 by
  mp_vcgen
  all_goals try have := cPkt.bounded
  all_goals try have := sPkt.bounded
  all_goals try have := t0.bounded
  all_goals try have := t1.bounded
  all_goals have := sizeMax_eq
  all_goals simp only [pick2.Pre, pick2.Post, pick3.Pre, pick3.Post, Spec.toOpt,
    Spec.pick2_eq_pick3, Spec.OkSpan, Spec.SpanOk, maxListBytes, Slice.len,
    Slice.toList_toVector, ↓reduceIte, and_self] at *
  all_goals try simp_all only []
  all_goals repeat any_goals apply And.intro
  all_goals try trivial
  all_goals try omega
  all_goals simp_all only [Option.map]

set_option mp.autoProve false in
private mp def isBothFirst (cPkt sPkt : &[UInt8]) (cSp sSp : &SpanRange) (tok : &[UInt8])
    requires Spec.OkSpan cPkt.len cSp ∧ Spec.OkSpan sPkt.len sSp ∧
      0 < tok.len ∧ tok.len ≤ maxListBytes
    ensures Spec.bothFirst (Spec.sliceSpan cPkt.toList cSp)
      (Spec.sliceSpan sPkt.toList sSp) tok.toList = result : Bool :=
  0 < cSp.len && tokPosSpan cPkt (&cSp) tok == 0 && 0 < sSp.len &&
    tokPosSpan sPkt (&sSp) tok == 0
mp prove isBothFirst by
  mp_vcgen
  all_goals try have := cPkt.bounded
  all_goals try have := sPkt.bounded
  all_goals try have := tok.bounded
  all_goals have := sizeMax_eq
  all_goals simp only [isBothFirst.Pre, isBothFirst.Post, tokPosSpan.Pre, tokPosSpan.Post,
    Spec.bothFirst, Spec.OkSpan, Spec.SpanOk, Slice.len, Slice.toList_toVector,
    and_self, ↓reduceIte] at *
  all_goals try simp_all only []
  all_goals try omega
  all_goals
    have hcl := sliceSpan_len cPkt.toList cSp.off cSp.len (by omega)
    have hsl := sliceSpan_len sPkt.toList sSp.off sSp.len (by omega)
    cases cSp
    cases sSp
    simp_all

set_option mp.autoProve false in
private mp def pickKex (cPkt sPkt : &[UInt8]) (cSp sSp : &SpanRange) (bothF : &mut Bool)
    requires Spec.OkSpan cPkt.len cSp ∧ Spec.OkSpan sPkt.len sSp
    ensures Spec.pickKexSpec (Spec.sliceSpan cPkt.toList cSp) (Spec.sliceSpan sPkt.toList sSp) =
        Spec.toOpt result ∧
      (∀ a, result = ok a → bothF' = Spec.bothFirst (Spec.sliceSpan cPkt.toList cSp)
        (Spec.sliceSpan sPkt.toList sSp) (Spec.kexTok a)) : Result Unit KexAlg := do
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
  all_goals simp only [pickKex.Pre, pickKex.Post, pick2.Pre, pick2.Post, isBothFirst.Pre,
    isBothFirst.Post, Spec.pickKexSpec, Spec.toOpt, Spec.OkSpan, Spec.SpanOk, maxListBytes,
    Slice.len, Slice.toList_toVector, Result.ok.injEq, reduceCtorEq, forall_eq', false_implies,
    and_self, ↓reduceIte] at *
  all_goals try simp_all only [Vector.length_toList]
  all_goals repeat any_goals apply And.intro
  all_goals try exact fun _ => trivial
  all_goals try trivial
  all_goals try omega
  all_goals simp_all only [Spec.kexTok, Vector.toList_mk, bind, Option.bind, Option.pure_def,
    Bool.false_eq_true, ↓reduceIte]

set_option mp.autoProve false in
private mp def pickHk (cPkt sPkt : &[UInt8]) (cSp sSp : &SpanRange) (bothF : &mut Bool)
    requires Spec.OkSpan cPkt.len cSp ∧ Spec.OkSpan sPkt.len sSp
    ensures Spec.pickHkSpec (Spec.sliceSpan cPkt.toList cSp) (Spec.sliceSpan sPkt.toList sSp) =
        Spec.toOpt result ∧
      (∀ a, result = ok a → bothF' = Spec.bothFirst (Spec.sliceSpan cPkt.toList cSp)
        (Spec.sliceSpan sPkt.toList sSp) (Spec.hkTok a)) : Result Unit HostKeyAlg := do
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
  all_goals simp only [pickHk.Pre, pickHk.Post, pick2.Pre, pick2.Post, isBothFirst.Pre,
    isBothFirst.Post, Spec.pickHkSpec, Spec.toOpt, Spec.OkSpan, Spec.SpanOk, maxListBytes,
    Slice.len, Slice.toList_toVector, Result.ok.injEq, reduceCtorEq, forall_eq', false_implies,
    and_self, ↓reduceIte] at *
  all_goals try simp_all only [Vector.length_toList]
  all_goals repeat any_goals apply And.intro
  all_goals try exact fun _ => trivial
  all_goals try trivial
  all_goals try omega
  all_goals simp_all only [Spec.hkTok, Vector.toList_mk, bind, Option.bind, Option.pure_def,
    Bool.false_eq_true, ↓reduceIte]

set_option mp.autoProve false in
private mp def pickCipher (cPkt sPkt : &[UInt8]) (cSp sSp : &SpanRange)
    requires Spec.OkSpan cPkt.len cSp ∧ Spec.OkSpan sPkt.len sSp
    ensures Spec.pickCipherSpec (Spec.sliceSpan cPkt.toList cSp) (Spec.sliceSpan sPkt.toList sSp) =
      Spec.toOpt result : Result Unit CipherAlg := do
  match pick3 cPkt sPkt (&cSp) (&sSp)
      (&"chacha20-poly1305@openssh.com") (&"aes256-gcm@openssh.com") (&"aes256-ctr") with
  | err _ => return err ()
  | ok ci =>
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
  all_goals simp only [pickCipher.Pre, pickCipher.Post, pick3.Pre, pick3.Post, Spec.pickCipherSpec,
    Spec.toOpt, Spec.OkSpan, Spec.SpanOk, maxListBytes, Slice.len, Slice.toList_toVector,
    Bool.not_eq_true, and_self, ↓reduceIte] at *
  all_goals try simp_all only [Vector.length_toList]
  all_goals repeat any_goals apply And.intro
  all_goals try omega
  all_goals simp_all only [Vector.toList_mk, bind, Option.bind, Option.pure_def, reduceCtorEq,
    ↓reduceIte]

set_option mp.autoProve false in
private mp def pickMac (cPkt sPkt : &[UInt8]) (cSp sSp : &SpanRange) (cipher : CipherAlg)
    requires Spec.OkSpan cPkt.len cSp ∧ Spec.OkSpan sPkt.len sSp
    ensures Spec.pickMacSpec (Spec.sliceSpan cPkt.toList cSp) (Spec.sliceSpan sPkt.toList sSp)
      cipher = Spec.toOpt result : Result Unit MacAlg := do
  match cipher with
  | .chacha20Poly1305 | .aes256Gcm => return ok MacAlg.implicit
  | .aes256Ctr =>
    match pick2 cPkt sPkt (&cSp) (&sSp) (&"hmac-sha2-256-etm@openssh.com") (&"hmac-sha2-256") with
    | err _ => return err ()
    | ok isEtm => return ok (if isEtm then MacAlg.hmacSha256Etm else MacAlg.hmacSha256)
mp prove pickMac by
  mp_vcgen
  all_goals try have := cPkt.bounded
  all_goals try have := sPkt.bounded
  all_goals have := sizeMax_eq
  all_goals simp only [pickMac.Pre, pickMac.Post, pick2.Pre, pick2.Post, Spec.pickMacSpec,
    Spec.toOpt, Spec.OkSpan, Spec.SpanOk, maxListBytes, Slice.len, Slice.toList_toVector,
    and_self, ↓reduceIte] at *
  all_goals try simp_all only [Vector.length_toList]
  all_goals repeat any_goals apply And.intro
  all_goals try omega
  all_goals simp_all only [Vector.toList_mk, bind, Option.bind, Option.pure_def, reduceCtorEq,
    ↓reduceIte]

set_option mp.autoProve false in
private mp def pickDir (cPkt sPkt : &[UInt8])
    (cEnc cMac cComp sEnc sMac sComp : &SpanRange)
    requires Spec.OkSpan cPkt.len cEnc ∧ Spec.OkSpan cPkt.len cMac ∧
      Spec.OkSpan cPkt.len cComp ∧ Spec.OkSpan sPkt.len sEnc ∧
      Spec.OkSpan sPkt.len sMac ∧ Spec.OkSpan sPkt.len sComp
    ensures Spec.suites (Spec.sliceSpan cPkt.toList cEnc) (Spec.sliceSpan sPkt.toList sEnc)
      (Spec.sliceSpan cPkt.toList cMac) (Spec.sliceSpan sPkt.toList sMac)
      (Spec.sliceSpan cPkt.toList cComp) (Spec.sliceSpan sPkt.toList sComp) = Spec.toOpt result :
    Result Unit DirSuites := do
  match pickCipher cPkt sPkt (&cEnc) (&sEnc) with
  | err _ => return err ()
  | ok cipher =>
    match pickMac cPkt sPkt (&cMac) (&sMac) cipher with
    | err _ => return err ()
    | ok mac =>
      match pick2 cPkt sPkt (&cComp) (&sComp) (&"none") (&"zlib@openssh.com") with
      | err _ => return err ()
      | ok isNone => return ok ⟨cipher, mac, if isNone then .none else .zlibOpenssh⟩
mp prove pickDir by
  mp_vcgen
  all_goals try have := cPkt.bounded
  all_goals try have := sPkt.bounded
  all_goals have := sizeMax_eq
  all_goals simp only [pickDir.Pre, pickDir.Post, Spec.suites, Spec.toOpt, pickCipher.Pre,
    pickCipher.Post, pickMac.Pre, pickMac.Post, pick2.Pre, pick2.Post, Spec.OkSpan, Spec.SpanOk,
    maxListBytes, Slice.len, Slice.toList_toVector, and_self, ↓reduceIte] at *
  all_goals try simp_all only [Vector.length_toList]
  all_goals repeat any_goals apply And.intro
  all_goals try omega
  all_goals simp_all only [Vector.toList_mk, bind, Option.bind, Option.pure_def, reduceCtorEq,
    ↓reduceIte]

set_option mp.autoProve false in
private mp def mkGuess (ff gK gH : Bool)
    ensures result = (!ff || (gK && gH)) : Bool :=
  !ff || (gK && gH)
mp prove mkGuess by
  mp_vcgen
  all_goals simp_all [mkGuess.Pre, mkGuess.Post]

-- Negotiate key exchange, host key, bidirectional suites, and optimistic guess validity.
set_option mp.autoProve false in
public mp def negotiateKex (cPkt sPkt : &[UInt8]) (cv sv : &KexInitView)
    requires Spec.KexInitOk cPkt.len cv ∧ Spec.KexInitOk sPkt.len sv
    ensures Spec.kex cPkt.toList sPkt.toList cv sv = Spec.toOpt result :
    Result Unit NegotiatedKex := do
  let mut gK := false
  match pickKex cPkt sPkt (&cv.kex) (&sv.kex) (&mut gK) with
  | err _ => return err ()
  | ok kAlg =>
    let mut gH := false
    match pickHk cPkt sPkt (&cv.hostKey) (&sv.hostKey) (&mut gH) with
    | err _ => return err ()
    | ok hkAlg =>
      match pickDir cPkt sPkt (&cv.encC2s) (&cv.macC2s) (&cv.compC2s) (&sv.encC2s)
          (&sv.macC2s) (&sv.compC2s) with
      | err _ => return err ()
      | ok c2s =>
        match pickDir cPkt sPkt (&cv.encS2c) (&cv.macS2c) (&cv.compS2c) (&sv.encS2c)
            (&sv.macS2c) (&sv.compS2c) with
        | err _ => return err ()
        | ok s2c =>
          let gOk := mkGuess cv.firstFollows gK gH
          return ok ⟨kAlg, hkAlg, c2s, s2c, gOk⟩
mp prove negotiateKex by
  mp_vcgen
  all_goals try have := cPkt.bounded
  all_goals try have := sPkt.bounded
  all_goals have := sizeMax_eq
  all_goals simp only [negotiateKex.Pre, negotiateKex.Post, pickKex.Pre, pickKex.Post,
    pickHk.Pre, pickHk.Post, pickDir.Pre, pickDir.Post, mkGuess.Pre, mkGuess.Post,
    Spec.KexInitOk, Spec.OkSpan, Spec.SpanOk, Spec.toOpt, Slice.len, Slice.toList_toVector,
    and_self, ↓reduceIte] at *
  all_goals try simp_all only []
  all_goals repeat any_goals apply And.intro
  all_goals try trivial
  all_goals try omega
  all_goals simp_all only [Spec.kex, Spec.suitesDir, Result.ok.injEq, reduceCtorEq, forall_eq',
    false_implies, bind, Option.bind, Option.pure_def, ↓reduceIte]

-- Parse an RFC 4252 `SSH_MSG_USERAUTH_REQUEST` packet into bounded spans.
set_option mp.autoProve false in
public mp def parseUserAuthReq (pkt : &[UInt8])
    ensures ∀ v, result = ok v → Spec.UserAuthReqOk pkt.toList v :
    Result Unit UserAuthView := do
  if pkt.len < 1 then
    return err ()
  if pkt[0] != msgUserAuthReq then
    return err ()
  let mut off : usize := 1
  let mut okFlag := true
  let user := nextSpan pkt (&mut off) 4096 (&mut okFlag)
  let service := nextSpan pkt (&mut off) 4096 (&mut okFlag)
  let meth := nextSpan pkt (&mut off) 4096 (&mut okFlag)
  if !okFlag then
    return err ()
  if eqSpan pkt meth.off meth.len (&"none") then
    if off != pkt.len then
      return err ()
    return ok ⟨.none, user, service, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, false⟩
  if off >= pkt.len then
    return err ()
  let b := pkt[off] != 0
  off := off + 1
  if eqSpan pkt meth.off meth.len (&"publickey") then
    let alg := nextSpan pkt (&mut off) 4096 (&mut okFlag)
    let blob := nextSpan pkt (&mut off) 4096 (&mut okFlag)
    let mut sig : SpanRange := ⟨0, 0⟩
    if b then
      sig := nextSpan pkt (&mut off) 4096 (&mut okFlag)
    if !okFlag || off != pkt.len then
      return err ()
    return ok ⟨.publickey, user, service, alg, blob, sig, b⟩
  if eqSpan pkt meth.off meth.len (&"password") then
    if b then
      return err ()
    let pw := nextSpan pkt (&mut off) 256 (&mut okFlag)
    if !okFlag || off != pkt.len then
      return err ()
    return ok ⟨.password, user, service, ⟨0, 0⟩, pw, ⟨0, 0⟩, false⟩
  return err ()
mp prove parseUserAuthReq by
  mp_vcgen
  all_goals have := pkt.bounded
  all_goals have := sizeMax_eq
  all_goals simp only [parseUserAuthReq.Pre, parseUserAuthReq.Post, Spec.UserAuthReqOk,
    Spec.OkSpan, Spec.SpanOk, Spec.sliceSpan, Spec.methodTok, nextSpan.Pre, nextSpan.Post,
    eqSpan.Pre, eqSpan.Post, msgUserAuthReq, maxListBytes, maxSecretBytes, Slice.len,
    Slice.toList_toVector, Vector.toList_mk, getElem_toVector, Scalar.toNat_usize,
    Scalar.bound_usize, Result.ok.injEq, reduceCtorEq, bne_iff_ne, ne_eq, Decidable.not_not,
    Bool.not_eq_true, Bool.not_eq_true', Bool.not_eq_false, decide_eq_true_eq,
    eq_iff_iff, Nat.reducePow, Nat.zero_add, forall_eq', false_implies,
    and_self, ↓reduceIte] at *
  all_goals try simp_all only [true_implies]
  all_goals try exact fun _ => trivial
  all_goals try trivial
  all_goals try omega
  all_goals
    repeat any_goals apply And.intro
    all_goals try trivial
    all_goals try exact fun _ => ⟨trivial, by omega⟩
    all_goals try
      rw [List.getElem?_eq_getElem (by omega)]
      exact congrArg some (by assumption)
    all_goals try omega
  all_goals mp_split_hyps
  all_goals try
    have hml := take_eq_len_of_le ‹List.take _ (List.drop _ _) = _› (by omega)
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at *
    simp_all only
  all_goals try omega

-- Advance RFC 4252 user-authentication state with bounded failure retries.
set_option mp.autoProve false in
public mp def stepUserAuth (st : &mut UserAuthState) (method : AuthMethod)
    (isPkQuery verified : Bool)
    requires Spec.UserAuthWf st ∧ 0 < st.maxAttempts
    ensures Spec.UserAuthWf st' ∧ st'.maxAttempts = st.maxAttempts ∧
      (st.phase = .succeeded → st' = st ∧ result = .succeeded) ∧
      (st.phase = .failed → st' = st ∧ result = .failed) ∧
      result = st'.phase : AuthPhase := do
  match st.phase with
  | .succeeded => return .succeeded
  | .failed => return .failed
  | .ready | .pkOk =>
    let mut ok := verified
    let mut isPk := false
    match method with
    | .none => ok := st.allowNone && verified
    | .publickey => isPk := true
    | .password => ok := verified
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
  all_goals simp only [stepUserAuth.Pre, stepUserAuth.Post, Spec.UserAuthWf,
    beq_iff_eq, Bool.not_eq_true, ← UInt64.toNat_inj,
    UInt64.toNat_add, UInt64.toNat_ofNat, Scalar.toNat_u64,
    Scalar.bound_u64, Nat.reducePow, reduceCtorEq, false_implies,
    true_implies, true_or, or_true, or_self, and_self] at *
  all_goals try subst phase
  all_goals simp only [reduceCtorEq, false_implies, true_implies, true_or, or_true,
    or_self, and_self] at *
  all_goals mp_split_hyps
  all_goals repeat any_goals apply And.intro
  all_goals try exact fun _ => trivial
  all_goals try trivial
  all_goals try omega

end Millipede.Examples.Ssh.KexAuth

mp unit
