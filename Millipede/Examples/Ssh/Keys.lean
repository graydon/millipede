module

public import Millipede.Lib.Parser
public import Millipede.Lib.Codec
public import Millipede.Examples.Ssh.Base64

/-!
# OpenSSH key formats and constant-time Ed25519 private key blocks

Specifies and implements verified codecs for `ssh-ed25519` public-key wire blobs (RFC 8709 §4),
`authorized_keys` lines (`sshd(8)`), `openssh-key-v1\0` binary envelopes, and unencrypted or
decrypted Ed25519 private key blocks.

The pure specifications compose `Millipede.Lib.Parser` combinators with
`Millipede.Examples.Ssh.Base64`. Headline pure theorems are `decodeEd25519PubBlob_encode`,
`decodeAuthLine_encodeAuthLine`, `decodeOpenSshEnvelope_encode`, `decodeEd25519PrivBlock_encode`,
and `decodeOpenSshUnencryptedEd25519_encode`. The executable codecs use `Millipede.Lib.Codec`
(`stripLineEnd`, `findByte`, `takeReader`, `readerEq`, `expectTag`, `readBE4`,
`readLengthPrefixed`, `copyToSlice`, `writeU8`, `writeBE4`, `writeBytes`, `writeLengthPrefixed`,
and `ctEqMask`). The private-key comparison and encoding routines are checked in constant-time mode
(`set_option mp.constantTime true`).
-/

set_option experimental.vcgen true
set_option mp.autoProve false

namespace Millipede.Examples.Ssh.Keys

open Millipede Millipede.Lib Millipede.Lib.Parser Millipede.Lib.Codec
open Millipede.Examples.Ssh

/-! ## Protocol constants and cipher vocabulary -/

/-- Byte length of an Ed25519 public key. -/
public abbrev ed25519PubKeyLen : Nat :=
  32

/-- Byte length of an OpenSSH Ed25519 private key (`seed || pubkey`). -/
public abbrev ed25519PrivKeyLen : Nat :=
  64

/-- Byte length of an `ssh-ed25519` public-key wire blob. -/
public abbrev ed25519PubBlobLen : Nat :=
  51

/-- Base64 character count of a 51-byte `ssh-ed25519` public-key wire blob. -/
public abbrev ed25519PubB64Len : Nat :=
  68

/-- Byte length of the `openssh-key-v1\0` magic header. -/
public abbrev openSshMagicLen : Nat :=
  15

/-- Byte length of the paired `(checkint1, checkint2)` header in a private key block. -/
public abbrev openSshCheckintsBytes : Nat :=
  8

/-- Minimum block alignment in bytes for an OpenSSH private key section. -/
public abbrev openSshMinBlockSize : Nat :=
  8

/-- Block alignment in bytes for AES-based OpenSSH ciphers. -/
public abbrev openSshAesBlockSize : Nat :=
  16

/-- Byte length of an OpenSSH AEAD authentication tag. -/
public abbrev openSshAeadTagLen : Nat :=
  16

/-- Maximum byte length of an OpenSSH cipher name. -/
public abbrev maxCipherNameLen : Nat :=
  64

/-- Maximum byte length of an OpenSSH KDF name. -/
public abbrev maxKdfNameLen : Nat :=
  32

/-- Maximum byte length of OpenSSH KDF options. -/
public abbrev maxKdfOptsLen : Nat :=
  64

/-- Maximum byte length of a `bcrypt` KDF salt. -/
public abbrev maxBcryptSaltLen : Nat :=
  32

/-- Maximum byte length of an OpenSSH public-key blob field. -/
public abbrev maxPubBlobLen : Nat :=
  256

/-- Maximum byte length of an OpenSSH private section. -/
public abbrev maxPrivSectionLen : Nat :=
  512

/-- Maximum byte length of an `openssh-key-v1\0` binary key envelope. -/
public abbrev maxKeyEnvelopeLen : Nat :=
  1024

/-- Maximum byte length of an `authorized_keys` options field. -/
public abbrev maxAuthOptionsLen : Nat :=
  256

/-- Maximum byte length of an `authorized_keys` or private-key comment. -/
public abbrev maxAuthCommentLen : Nat :=
  128

/-- Maximum byte length of an `authorized_keys` line. -/
public abbrev maxAuthLineLen : Nat :=
  512

/-- Wire algorithm name bytes for `"ssh-ed25519"`. -/
@[expose]
public def ed25519AlgBytes : List UInt8 :=
  (#b"ssh-ed25519").toList

/-- Magic header bytes for `"openssh-key-v1\0"`. -/
@[expose]
public def openSshMagicBytes : List UInt8 :=
  (#b"openssh-key-v1").toList ++ [0]

/-- Wire bytes for `"none"`. -/
@[expose]
public def noneBytes : List UInt8 :=
  (#b"none").toList

/-- Wire bytes for `"bcrypt"`. -/
@[expose]
public def bcryptBytes : List UInt8 :=
  (#b"bcrypt").toList

/-- Supported ciphers of an `openssh-key-v1` envelope. This is data. -/
public inductive OpenSshCipher where
  /-- `"none"`, unencrypted private section with 8-byte block alignment -/
  | none
  /-- `"aes128-ctr"` -/
  | aes128Ctr
  /-- `"aes192-ctr"` -/
  | aes192Ctr
  /-- `"aes256-ctr"` -/
  | aes256Ctr
  /-- `"aes128-cbc"` -/
  | aes128Cbc
  /-- `"aes192-cbc"` -/
  | aes192Cbc
  /-- `"aes256-cbc"` -/
  | aes256Cbc
  /-- `"aes128-gcm@openssh.com"` -/
  | aes128Gcm
  /-- `"aes256-gcm@openssh.com"` -/
  | aes256Gcm
  /-- `"chacha20-poly1305@openssh.com"` -/
  | chacha20Poly1305
  deriving Data, DecidableEq, Repr

/-- Canonical OpenSSH wire name bytes for `c`. -/
@[expose]
public def OpenSshCipher.nameBytes : OpenSshCipher → List UInt8
  | .none => (#b"none").toList
  | .aes128Ctr => (#b"aes128-ctr").toList
  | .aes192Ctr => (#b"aes192-ctr").toList
  | .aes256Ctr => (#b"aes256-ctr").toList
  | .aes128Cbc => (#b"aes128-cbc").toList
  | .aes192Cbc => (#b"aes192-cbc").toList
  | .aes256Cbc => (#b"aes256-cbc").toList
  | .aes128Gcm => (#b"aes128-gcm@openssh.com").toList
  | .aes256Gcm => (#b"aes256-gcm@openssh.com").toList
  | .chacha20Poly1305 => (#b"chacha20-poly1305@openssh.com").toList

/-- Block size in bytes required for the private section under `c`. -/
@[expose]
public def OpenSshCipher.blockSize : OpenSshCipher → Nat
  | .none | .chacha20Poly1305 => openSshMinBlockSize
  | _ => openSshAesBlockSize

/-- Authentication tag length in bytes appended after the private section under `c`. -/
@[expose]
public def OpenSshCipher.authLen : OpenSshCipher → Nat
  | .aes128Gcm | .aes256Gcm | .chacha20Poly1305 => openSshAeadTagLen
  | _ => 0

/-- Decode a cipher name byte list into `OpenSshCipher`. -/
@[expose]
public def OpenSshCipher.ofBytes (bs : List UInt8) : Option OpenSshCipher :=
  if bs = OpenSshCipher.none.nameBytes then some .none
  else if bs = OpenSshCipher.aes128Ctr.nameBytes then some .aes128Ctr
  else if bs = OpenSshCipher.aes192Ctr.nameBytes then some .aes192Ctr
  else if bs = OpenSshCipher.aes256Ctr.nameBytes then some .aes256Ctr
  else if bs = OpenSshCipher.aes128Cbc.nameBytes then some .aes128Cbc
  else if bs = OpenSshCipher.aes192Cbc.nameBytes then some .aes192Cbc
  else if bs = OpenSshCipher.aes256Cbc.nameBytes then some .aes256Cbc
  else if bs = OpenSshCipher.aes128Gcm.nameBytes then some .aes128Gcm
  else if bs = OpenSshCipher.aes256Gcm.nameBytes then some .aes256Gcm
  else if bs = OpenSshCipher.chacha20Poly1305.nameBytes then some .chacha20Poly1305
  else Option.none

/-- Every supported cipher name fits within `maxCipherNameLen`. -/
public theorem OpenSshCipher.nameBytes_length (c : OpenSshCipher) :
    c.nameBytes.length ≤ maxCipherNameLen := by
  cases c <;> decide

/-- Decoding a cipher's canonical name bytes recovers the cipher. -/
public theorem OpenSshCipher.ofBytes_nameBytes (c : OpenSshCipher) :
    OpenSshCipher.ofBytes c.nameBytes = some c := by
  cases c <;> decide

/-- KDF tag stored in `OpenSshEnvelopeData`. This is data. -/
public inductive OpenSshKdfKind where
  /-- `"none"` -/
  | none
  /-- `"bcrypt"` -/
  | bcrypt
  deriving Data, DecidableEq, Repr

/-! ## Pure `ssh-ed25519` public-key wire blob specification -/

/-- Encode a 32-byte Ed25519 public key as a 51-byte SSH wire blob (RFC 8709 §4). -/
@[expose]
public def encodeEd25519PubBlob (pk : List UInt8) : List UInt8 :=
  fmtLengthPrefixed ed25519AlgBytes ++ fmtLengthPrefixed pk

/-- Parser for a 51-byte `ssh-ed25519` public-key wire blob. -/
@[expose]
public def ed25519PubBlobP : Parser (List UInt8) := do
  let alg ← lengthPrefixed maxCipherNameLen
  guardP (alg == ed25519AlgBytes)
  let pk ← lengthPrefixed ed25519PubKeyLen
  guardP (decide (pk.length = ed25519PubKeyLen))
  pure pk

/-- Decode a 51-byte `ssh-ed25519` public-key wire blob to its 32-byte public key. -/
@[expose]
public def decodeEd25519PubBlob (blob : List UInt8) : Option (List UInt8) :=
  within blob ed25519PubBlobP

/-- Parser for a `uint32`-prefixed `ssh-ed25519` public-key wire blob field. -/
@[expose]
public def ed25519PubBlobFieldP : Parser (List UInt8) := do
  let blob ← lengthPrefixed maxPubBlobLen
  match decodeEd25519PubBlob blob with
  | some pk => pure pk
  | none => failure

/-- `encodeEd25519PubBlob pk` has length 51 when `pk` has 32 bytes. -/
public theorem length_encodeEd25519PubBlob {pk : List UInt8} (h : pk.length = ed25519PubKeyLen) :
    (encodeEd25519PubBlob pk).length = ed25519PubBlobLen := by
  have halg : ed25519AlgBytes.length = 11 := by decide
  simp only [encodeEd25519PubBlob, List.length_append, length_fmtLengthPrefixed, halg, h]
  decide

/-- `decodeEd25519PubBlob` inverts `encodeEd25519PubBlob` on every 32-byte key. -/
public theorem decodeEd25519PubBlob_encode (pk : List UInt8) (h : pk.length = ed25519PubKeyLen) :
    decodeEd25519PubBlob (encodeEd25519PubBlob pk) = some pk := by
  rw [decodeEd25519PubBlob, within_some]
  have halg : ed25519AlgBytes.length ≤ maxCipherNameLen := by decide
  have halgLt : ed25519AlgBytes.length < 2 ^ 32 := by decide
  have hpkLt : pk.length < 2 ^ 32 := by
    unfold ed25519PubKeyLen at h
    omega
  simp only [encodeEd25519PubBlob, ed25519PubBlobP, parser_bind, parser_pure,
    bindP, seqRightP]
  rw [lengthPrefixed_fmt maxCipherNameLen ed25519AlgBytes _ halg halgLt]
  simp only [beq_self_eq_true, guardP_true, pureP_eq]
  rw [show fmtLengthPrefixed pk = fmtLengthPrefixed pk ++ [] by simp,
    lengthPrefixed_fmt ed25519PubKeyLen pk [] (by omega) hpkLt]
  simp [h, guardP]

/-! ## Pure `authorized_keys` line specification -/

/-- Parsed `authorized_keys` entry for `ssh-ed25519`. This is data. -/
public structure AuthKeyEntry where
  /-- optional comma-separated options field before the key type -/
  options : Option (List UInt8)
  /-- 32-byte Ed25519 public key -/
  pubKey : List UInt8
  /-- optional trailing comment free of CR and LF -/
  comment : List UInt8
  deriving DecidableEq, Repr

/-- Whether `b` is horizontal ASCII whitespace (`' '` or `'\t'`). -/
@[expose]
public def isHorizSpace (b : UInt8) : Bool :=
  b = ' ' || b = '\t'

/-- Skip leading horizontal whitespace (`' '` or `'\t'`). -/
@[expose]
public def skipSpaces : List UInt8 → List UInt8
  | [] => []
  | b :: rest => if isHorizSpace b then skipSpaces rest else b :: rest

/-- Strip at most one trailing `\n` or `\r\n` from a line buffer. -/
@[expose]
public def stripTrailingEol (bs : List UInt8) : List UInt8 :=
  let noLf :=
    match bs.reverse with
    | b :: rev => if b == '\n' then rev else b :: rev
    | [] => []
  let noCr :=
    match noLf with
    | b :: rev => if b == '\r' then rev else b :: rev
    | [] => []
  noCr.reverse

/-- Scan a quote-aware `authorized_keys` token, failing on unclosed quotes or embedded CR/LF. -/
@[expose]
public def scanTokenAux (inQuotes escaped : Bool) (acc : List UInt8) :
    List UInt8 → Option (List UInt8 × List UInt8)
  | [] => if inQuotes then none else some (acc.reverse, [])
  | b :: rest =>
    if b == '\r' || b == '\n' then none
    else if inQuotes then
      if escaped then scanTokenAux true false (b :: acc) rest
      else if b == '\\' then scanTokenAux true true (b :: acc) rest
      else if b == '"' then scanTokenAux false false (b :: acc) rest
      else scanTokenAux true false (b :: acc) rest
    else if isHorizSpace b then
      some (acc.reverse, b :: rest)
    else if b == '"' then
      scanTokenAux true false (b :: acc) rest
    else
      scanTokenAux false false (b :: acc) rest

/-- Scan a non-empty quote-aware token at the front of `bs`. -/
@[expose]
public def scanToken : Parser (List UInt8) := fun bs => do
  let (tok, rest) ← scanTokenAux false false [] bs
  if tok.isEmpty then none else some (tok, rest)

/-- Validity predicate for an `authorized_keys` options token. -/
@[expose]
public def ValidAuthOptions (opts : List UInt8) : Prop :=
  1 ≤ opts.length ∧ opts.length ≤ maxAuthOptionsLen ∧
    opts ≠ ed25519AlgBytes ∧ opts.head? ≠ some '#' ∧
    (∀ b, opts.head? = some b → isHorizSpace b = false) ∧
    scanToken (opts ++ [(' ' : UInt8)]) = some (opts, [(' ' : UInt8)])

/-- Well-formedness of an `AuthKeyEntry` per `sshd(8)`. This is proof-only evidence. -/
public structure AuthKeyEntry.WellFormed (e : AuthKeyEntry) : Prop where
  /-- public key has 32 bytes -/
  pubLen : e.pubKey.length = ed25519PubKeyLen
  /-- any options field is valid and quote-balanced -/
  optsValid : ∀ opts, e.options = some opts → ValidAuthOptions opts
  /-- comment fits within `maxAuthCommentLen` -/
  commentLen : e.comment.length ≤ maxAuthCommentLen
  /-- comment contains no `\r` or `\n` -/
  commentNoEol : ∀ b ∈ e.comment, b ≠ '\r' ∧ b ≠ '\n'
  /-- non-empty comment does not start with horizontal whitespace -/
  commentNoLeadSpace : ∀ b, e.comment.head? = some b → isHorizSpace b = false

/-- Encode an `AuthKeyEntry` as an `authorized_keys` line without trailing newline. -/
@[expose]
public def encodeAuthLine : Format AuthKeyEntry := fun e =>
  let optPart :=
    match e.options with
    | some opts => opts ++ [(' ' : UInt8)]
    | none => []
  let keyPart := ed25519AlgBytes ++ [(' ' : UInt8)] ++ Base64.encode (encodeEd25519PubBlob e.pubKey)
  let cmtPart := if e.comment.isEmpty then [] else [(' ' : UInt8)] ++ e.comment
  optPart ++ keyPart ++ cmtPart

/-- Parse the Base64 key blob and optional trailing comment after the algorithm token. -/
@[expose]
public def decodeAuthKeyAndComment (opts? : Option (List UInt8)) (afterAlg : List UInt8) :
    Option AuthKeyEntry :=
  match afterAlg with
  | [] => none
  | b :: _ =>
    if !isHorizSpace b then none
    else do
      let (b64Tok, afterB64) ← scanToken (skipSpaces afterAlg)
      if b64Tok.length ≠ ed25519PubB64Len then none
      else do
        let blob ← Base64.decode b64Tok
        let pk ← decodeEd25519PubBlob blob
        let cmt := skipSpaces afterB64
        if cmt.length > maxAuthCommentLen then none
        else if cmt.any (fun c => c == '\r' || c == '\n') then none
        else some ⟨opts?, pk, cmt⟩

/-- Decode an `authorized_keys` line containing an `ssh-ed25519` public key. -/
@[expose]
public def decodeAuthLine (line : List UInt8) : Option AuthKeyEntry :=
  if line.length > maxAuthLineLen then none
  else
    let trimmed := skipSpaces (stripTrailingEol line)
    match trimmed with
    | [] => none
    | '#' :: _ => none
    | _ => do
      let (tok1, after1) ← scanToken trimmed
      if tok1 = ed25519AlgBytes then
        decodeAuthKeyAndComment none after1
      else if tok1.length > maxAuthOptionsLen then none
      else
        match after1 with
        | [] => none
        | b :: _ =>
          if !isHorizSpace b then none
          else do
            let (algTok, afterAlg) ← scanToken (skipSpaces after1)
            if algTok ≠ ed25519AlgBytes then none
            else decodeAuthKeyAndComment (some tok1) afterAlg

private theorem scanTokenAux_extend_space (inQ esc : Bool) (acc xs out rest : List UInt8)
    (h : scanTokenAux inQ esc acc (xs ++ [(' ' : UInt8)]) = some (out, [(' ' : UInt8)])) :
    (∀ b ∈ xs, b ≠ '\r' ∧ b ≠ '\n') ∧
      scanTokenAux inQ esc acc (xs ++ (' ' : UInt8) :: rest) =
        some (out, (' ' : UInt8) :: rest) := by
  induction xs generalizing inQ esc acc with
  | nil =>
    cases inQ
    · simp only [List.nil_append, scanTokenAux, isHorizSpace] at h ⊢
      cases h
      exact ⟨by simp, rfl⟩
    · simp only [List.nil_append, scanTokenAux] at h
      by_cases hesc : esc
      · simp [hesc] at h
      · simp [hesc] at h
  | cons x xs ih =>
    simp only [List.cons_append, scanTokenAux] at h ⊢
    by_cases he : x = '\r' ∨ x = '\n'
    · rcases he with rfl | rfl <;> simp at h
    · have h13 : x ≠ '\r' := fun hx => he (Or.inl hx)
      have h10 : x ≠ '\n' := fun hx => he (Or.inr hx)
      have hcond : ((x == '\r') || (x == '\n')) = false := by
        have h13' : x ≠ 13 := by simpa [show UInt8.ofNat '\r'.toNat = 13 by decide] using h13
        have h10' : x ≠ 10 := by simpa [show UInt8.ofNat '\n'.toNat = 10 by decide] using h10
        exact Bool.or_eq_false_iff.mpr ⟨beq_false_of_ne h13', beq_false_of_ne h10'⟩
      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases inQ
      · by_cases hsp : isHorizSpace x = true
        · simp only [hsp, ↓reduceIte] at h
          have hlen := congrArg (Option.map (fun p : List UInt8 × List UInt8 => p.2.length)) h
          simp at hlen
        · have hsp' : isHorizSpace x = false := Bool.eq_false_iff.mpr hsp
          simp only [hsp', Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hq : x = '"'
          · have hq' : (x == '"') = true := beq_iff_eq.mpr hq
            simp only [hq', ↓reduceIte] at h ⊢
            have ⟨hxs, hrec⟩ := ih true false (x :: acc) h
            exact ⟨fun b hb =>
              (List.mem_cons.mp hb).elim (fun e => e ▸ ⟨h13, h10⟩) (hxs b), hrec⟩
          · have hq' : (x == '"') = false := beq_false_of_ne hq
            simp only [hq', Bool.false_eq_true, ↓reduceIte] at h ⊢
            have ⟨hxs, hrec⟩ := ih false false (x :: acc) h
            exact ⟨fun b hb =>
              (List.mem_cons.mp hb).elim (fun e => e ▸ ⟨h13, h10⟩) (hxs b), hrec⟩
      · by_cases hesc : esc = true
        · simp only [hesc, ↓reduceIte] at h ⊢
          have ⟨hxs, hrec⟩ := ih true false (x :: acc) h
          exact ⟨fun b hb =>
            (List.mem_cons.mp hb).elim (fun e => e ▸ ⟨h13, h10⟩) (hxs b), hrec⟩
        · simp only [hesc, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hbs : x = '\\'
          · have hbs' : (x == '\\') = true := beq_iff_eq.mpr hbs
            simp only [hbs', ↓reduceIte] at h ⊢
            have ⟨hxs, hrec⟩ := ih true true (x :: acc) h
            exact ⟨fun b hb =>
              (List.mem_cons.mp hb).elim (fun e => e ▸ ⟨h13, h10⟩) (hxs b), hrec⟩
          · have hbs' : (x == '\\') = false := beq_false_of_ne hbs
            simp only [hbs', Bool.false_eq_true, ↓reduceIte] at h ⊢
            by_cases hq : x = '"'
            · have hq' : (x == '"') = true := beq_iff_eq.mpr hq
              simp only [hq', ↓reduceIte] at h ⊢
              have ⟨hxs, hrec⟩ := ih false false (x :: acc) h
              exact ⟨fun b hb =>
                (List.mem_cons.mp hb).elim (fun e => e ▸ ⟨h13, h10⟩) (hxs b),
                hrec⟩
            · have hq' : (x == '"') = false := beq_false_of_ne hq
              simp only [hq', Bool.false_eq_true, ↓reduceIte] at h ⊢
              have ⟨hxs, hrec⟩ := ih true false (x :: acc) h
              exact ⟨fun b hb =>
                (List.mem_cons.mp hb).elim (fun e => e ▸ ⟨h13, h10⟩) (hxs b),
                hrec⟩

private theorem scanToken_options_extend {opts rest : List UInt8} (hv : ValidAuthOptions opts) :
    (∀ b ∈ opts, b ≠ '\r' ∧ b ≠ '\n') ∧
      scanToken (opts ++ (' ' : UInt8) :: rest) = some (opts, (' ' : UInt8) :: rest) := by
  have hsc := hv.2.2.2.2.2
  simp only [scanToken, Option.bind_eq_bind, Option.bind_eq_some_iff] at hsc
  rcases hsc with ⟨⟨tok, r⟩, hp, hres⟩
  split at hres
  · cases hres
  · injection hres with hpair
    have htok : tok = opts := congrArg Prod.fst hpair
    have hr : r = [(' ' : UInt8)] := congrArg Prod.snd hpair
    subst hr
    rw [htok] at hp
    have ⟨hno, hext⟩ := scanTokenAux_extend_space false false [] opts opts rest hp
    have hne : opts.isEmpty = false := by
      cases h : opts with
      | nil =>
        have := hv.1
        simp [h] at this
      | cons _ _ => rfl
    have hsp32 : (32 : UInt8) = UInt8.ofNat ' '.toNat := by decide
    refine ⟨hno, ?_⟩
    simp only [scanToken, hext, Option.bind_eq_bind, Option.bind_some, hne,
      Bool.false_eq_true, ↓reduceIte]

private theorem scanTokenAux_plain (acc xs rest : List UInt8)
    (hxs : ∀ b ∈ xs, b ≠ '\r' ∧ b ≠ '\n' ∧ b ≠ '"' ∧ isHorizSpace b = false)
    (hrest : rest = [] ∨ ∃ b tl, rest = b :: tl ∧ isHorizSpace b = true) :
    scanTokenAux false false acc (xs ++ rest) = some (acc.reverse ++ xs, rest) := by
  induction xs generalizing acc with
  | nil =>
    rcases hrest with rfl | ⟨b, tl, rfl, hsp⟩
    · simp [scanTokenAux]
    · have hcr : b ≠ 13 := by
        intro h
        subst h
        simp [isHorizSpace] at hsp
      have hlf : b ≠ 10 := by
        intro h
        subst h
        simp [isHorizSpace] at hsp
      have hcond : ((b == '\r') || (b == '\n')) = false :=
        Bool.or_eq_false_iff.mpr ⟨beq_false_of_ne hcr, beq_false_of_ne hlf⟩
      have hcond' : ((b == UInt8.ofNat '\r'.toNat) || (b == UInt8.ofNat '\n'.toNat)) = false := by
        simpa [show UInt8.ofNat '\r'.toNat = 13 by decide,
          show UInt8.ofNat '\n'.toNat = 10 by decide] using hcond
      simp only [List.nil_append, List.append_nil, scanTokenAux, hcond', Bool.false_eq_true,
        ↓reduceIte, hsp]
  | cons x xs ih =>
    have hx := hxs x (by simp)
    simp only [List.cons_append, scanTokenAux, beq_false_of_ne hx.1, beq_false_of_ne hx.2.1,
      beq_false_of_ne hx.2.2.1, hx.2.2.2, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [ih (x :: acc) (fun b hb => hxs b (by simp [hb]))]
    simp

private theorem stripTrailingEol_of_no_eol (bs : List UInt8)
    (h : ∀ b ∈ bs, b ≠ '\r' ∧ b ≠ '\n') : stripTrailingEol bs = bs := by
  unfold stripTrailingEol
  cases hrev : bs.reverse with
  | nil =>
    have : bs = [] := List.reverse_eq_nil_iff.mp hrev
    simp [this]
  | cons b rev =>
    have hb : b ∈ bs := by
      rw [← List.mem_reverse, hrev]
      simp
    have hne := h b hb
    have hcr : b ≠ 13 := by simpa [show UInt8.ofNat '\r'.toNat = 13 by decide] using hne.1
    have hlf : b ≠ 10 := by simpa [show UInt8.ofNat '\n'.toNat = 10 by decide] using hne.2
    have hrev' : rev.reverse ++ [b] = bs := by
      have := congrArg List.reverse hrev
      simpa [List.reverse_append] using this.symm
    simp [beq_false_of_ne hlf, beq_false_of_ne hcr, hrev']

private theorem skipSpaces_of_not_space (bs : List UInt8)
    (h : ∀ b, bs.head? = some b → isHorizSpace b = false) : skipSpaces bs = bs := by
  cases bs with
  | nil => rfl
  | cons b _ => simp [skipSpaces, h b rfl]

/-- Every well-formed `AuthKeyEntry` encodes within `maxAuthLineLen`. -/
public theorem length_encodeAuthLine {e : AuthKeyEntry} (hwf : e.WellFormed) :
    (encodeAuthLine e).length ≤ maxAuthLineLen := by
  have hb64 : (Base64.encode (encodeEd25519PubBlob e.pubKey)).length = ed25519PubB64Len := by
    rw [Base64.length_encode, length_encodeEd25519PubBlob hwf.pubLen]
    decide
  have halg : ed25519AlgBytes.length = 11 := by decide
  have hopt :
      (match e.options with | some opts => opts ++ [(' ' : UInt8)] | none => []).length ≤
        maxAuthOptionsLen + 1 := by
    cases ho : e.options with
    | none => simp [maxAuthOptionsLen]
    | some opts =>
      have hv := (hwf.optsValid opts ho).2.1
      simp only [List.length_append, List.length_singleton]
      omega
  have hcmt :
      (if e.comment.isEmpty then [] else [(' ' : UInt8)] ++ e.comment).length ≤
        1 + maxAuthCommentLen := by
    split
    · simp [maxAuthCommentLen]
    · simp only [List.length_append, List.length_singleton]
      have := hwf.commentLen
      omega
  simp only [encodeAuthLine, List.length_append, List.length_singleton]
  rw [halg, hb64]
  unfold maxAuthLineLen maxAuthOptionsLen maxAuthCommentLen ed25519PubB64Len at *
  omega

/-- `decodeAuthLine` inverts `encodeAuthLine` on every well-formed `AuthKeyEntry`. -/
public theorem decodeAuthLine_encodeAuthLine {e : AuthKeyEntry} (hwf : e.WellFormed) :
    decodeAuthLine (encodeAuthLine e) = some e := by
  have hlineLen := length_encodeAuthLine hwf
  have hb64Len : (Base64.encode (encodeEd25519PubBlob e.pubKey)).length = ed25519PubB64Len := by
    rw [Base64.length_encode, length_encodeEd25519PubBlob hwf.pubLen]
    decide
  have hb64Safe :
      ∀ b ∈ Base64.encode (encodeEd25519PubBlob e.pubKey),
        b ≠ '\r' ∧ b ≠ '\n' ∧ b ≠ '"' ∧ isHorizSpace b = false := by
    intro b hb
    have hs := Base64.encode_safe (encodeEd25519PubBlob e.pubKey) b hb
    refine ⟨hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2, ?_⟩
    have hne32 : b ≠ 32 := by simpa [show UInt8.ofNat ' '.toNat = 32 by decide] using hs.1
    have hne9 : b ≠ 9 := by simpa [show UInt8.ofNat '\t'.toNat = 9 by decide] using hs.2.1
    simp [isHorizSpace, hne32, hne9]
  have halgSafe :
      ∀ b ∈ ed25519AlgBytes,
        b ≠ '\r' ∧ b ≠ '\n' ∧ b ≠ '"' ∧ isHorizSpace b = false := by
    decide
  have hnoEol : ∀ b ∈ encodeAuthLine e, b ≠ '\r' ∧ b ≠ '\n' := by
    intro b hb
    simp only [encodeAuthLine, List.mem_append, List.mem_singleton] at hb
    rcases hb with (h1 | ((h2 | rfl) | h3)) | h4
    · cases ho : e.options with
      | none => simp [ho] at h1
      | some opts =>
        simp only [ho, List.mem_append, List.mem_singleton] at h1
        rcases h1 with hm | rfl
        · exact (scanToken_options_extend (rest := []) (hwf.optsValid opts ho)).1 b hm
        · decide
    · exact ⟨(halgSafe b h2).1, (halgSafe b h2).2.1⟩
    · decide
    · exact ⟨(hb64Safe b h3).1, (hb64Safe b h3).2.1⟩
    · split at h4
      · simp at h4
      · simp only [List.mem_append, List.mem_singleton] at h4
        rcases h4 with rfl | hm
        · decide
        · exact hwf.commentNoEol b hm
  have hcmtDec :
      ∀ opts?,
        decodeAuthKeyAndComment opts?
            ((' ' : UInt8) :: (Base64.encode (encodeEd25519PubBlob e.pubKey) ++
              if e.comment.isEmpty then [] else [(' ' : UInt8)] ++ e.comment)) =
          some ⟨opts?, e.pubKey, e.comment⟩ := by
    intro opts?
    have hsp : isHorizSpace (' ' : UInt8) = true := by decide
    have hskip :
        skipSpaces ((' ' : UInt8) :: (Base64.encode (encodeEd25519PubBlob e.pubKey) ++
            if e.comment.isEmpty then [] else [(' ' : UInt8)] ++ e.comment)) =
          Base64.encode (encodeEd25519PubBlob e.pubKey) ++
            if e.comment.isEmpty then [] else [(' ' : UInt8)] ++ e.comment := by
      have hhead : ∀ b, (Base64.encode (encodeEd25519PubBlob e.pubKey)).head? = some b →
          isHorizSpace b = false := fun b hb => (hb64Safe b (List.mem_of_head? hb)).2.2.2
      simp only [skipSpaces, hsp, ↓reduceIte]
      apply skipSpaces_of_not_space
      intro b hb
      cases hb64 : Base64.encode (encodeEd25519PubBlob e.pubKey) with
      | nil => rw [hb64] at hb64Len; simp [ed25519PubB64Len] at hb64Len
      | cons x xs =>
        rw [hb64] at hb
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hb
        subst hb
        exact hhead x (by simp [hb64])
    have hb64Scan :
        scanToken
            (Base64.encode (encodeEd25519PubBlob e.pubKey) ++
              if e.comment.isEmpty then [] else [(' ' : UInt8)] ++ e.comment) =
          some (Base64.encode (encodeEd25519PubBlob e.pubKey),
            if e.comment.isEmpty then [] else [(' ' : UInt8)] ++ e.comment) := by
      have hne : (Base64.encode (encodeEd25519PubBlob e.pubKey)).isEmpty = false := by
        cases h : Base64.encode (encodeEd25519PubBlob e.pubKey) with
        | nil => rw [h] at hb64Len; simp [ed25519PubB64Len] at hb64Len
        | cons _ _ => rfl
      have hrest :
          (if e.comment.isEmpty then [] else [(' ' : UInt8)] ++ e.comment) = [] ∨
            ∃ b tl, (if e.comment.isEmpty then [] else [(' ' : UInt8)] ++ e.comment) = b :: tl ∧
              isHorizSpace b = true := by
        split
        · exact Or.inl rfl
        · exact Or.inr ⟨(' ' : UInt8), e.comment, rfl, by decide⟩
      simp only [scanToken, scanTokenAux_plain [] _ _ hb64Safe hrest, Option.bind_eq_bind,
        Option.bind_some, List.reverse_nil, List.nil_append]
      simpa using hne
    have hcmtEq :
        skipSpaces (if e.comment.isEmpty then [] else [(' ' : UInt8)] ++ e.comment) =
          e.comment := by
      cases hc : e.comment with
      | nil => simp [skipSpaces]
      | cons x xs =>
        have hx := hwf.commentNoLeadSpace x (by simp [hc])
        have h32 : isHorizSpace 32 = true := by decide
        simp [skipSpaces, hx, h32]
    have hnoCmtEol : e.comment.any (fun c => c == '\r' || c == '\n') = false := by
      rw [Bool.eq_false_iff]
      intro hany
      obtain ⟨c, hc, hbad⟩ := List.any_eq_true.mp hany
      have hne := hwf.commentNoEol c hc
      have h13 : c ≠ 13 := by simpa [show UInt8.ofNat '\r'.toNat = 13 by decide] using hne.1
      have h10 : c ≠ 10 := by simpa [show UInt8.ofNat '\n'.toNat = 10 by decide] using hne.2
      simp [beq_false_of_ne h13, beq_false_of_ne h10] at hbad
    simp only [decodeAuthKeyAndComment, hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hskip, hb64Scan]
    simp only [Option.bind_eq_bind, Option.bind_some, hb64Len, ne_eq, not_true_eq_false,
      Bool.false_eq_true, ↓reduceIte, Base64.decode_encode,
      decodeEd25519PubBlob_encode e.pubKey hwf.pubLen, hcmtEq, hnoCmtEol,
      show ¬e.comment.length > maxAuthCommentLen by have := hwf.commentLen; omega]
  have hnotGt : ¬(encodeAuthLine e).length > maxAuthLineLen := by omega
  rw [decodeAuthLine, ite_eq_right hnotGt, stripTrailingEol_of_no_eol _ hnoEol]
  cases ho : e.options with
  | none =>
    have hlead : ∀ b, ed25519AlgBytes.head? = some b → isHorizSpace b = false := by decide
    have hskip : skipSpaces (encodeAuthLine e) = encodeAuthLine e := by
      apply skipSpaces_of_not_space
      intro b hb
      simp only [encodeAuthLine, ho, List.nil_append, List.append_assoc] at hb
      exact hlead b (by
        have halg : ed25519AlgBytes = ('s' : UInt8) :: (#b"sh-ed25519").toList := by decide
        rw [halg] at hb ⊢
        simpa using hb)
    have hne : ed25519AlgBytes.isEmpty = false := by decide
    have hscan :
        scanToken
            (ed25519AlgBytes ++
              (' ' : UInt8) :: (Base64.encode (encodeEd25519PubBlob e.pubKey) ++
                if e.comment.isEmpty then [] else [(' ' : UInt8)] ++ e.comment)) =
          some (ed25519AlgBytes,
            (' ' : UInt8) :: (Base64.encode (encodeEd25519PubBlob e.pubKey) ++
              if e.comment.isEmpty then [] else [(' ' : UInt8)] ++ e.comment)) := by
      simp only [scanToken,
        scanTokenAux_plain [] _ _ halgSafe (Or.inr ⟨(' ' : UInt8), _, rfl, by decide⟩),
        Option.bind_eq_bind, Option.bind_some, List.reverse_nil, List.nil_append]
      simp [ed25519AlgBytes]
    rw [hskip]
    cases e with
    | mk opt pk cmt =>
      simp only at ho
      subst ho
      simp only [encodeAuthLine, List.nil_append, List.append_assoc, List.singleton_append]
      have hnon :
          ed25519AlgBytes ++
              (' ' : UInt8) :: (Base64.encode (encodeEd25519PubBlob pk) ++
                if cmt.isEmpty then [] else [(' ' : UInt8)] ++ cmt) ≠ [] := by
        simp [ed25519AlgBytes]
      have hnotHash :
          ∀ tl,
            ed25519AlgBytes ++
                (' ' : UInt8) :: (Base64.encode (encodeEd25519PubBlob pk) ++
                  if cmt.isEmpty then [] else [(' ' : UInt8)] ++ cmt) ≠ ('#' : UInt8) :: tl := by
        intro tl h
        have : (ed25519AlgBytes.head?) = some ('#' : UInt8) := by
          cases halg : ed25519AlgBytes with
          | nil => simp [ed25519AlgBytes] at halg
          | cons x xs => rw [halg] at h; cases h; rfl
        have hfalse : ed25519AlgBytes.head? ≠ some ('#' : UInt8) := by decide
        exact hfalse this
      split
      · rename_i heq
        exact False.elim (hnon heq)
      · rename_i tl heq
        exact False.elim (hnotHash tl heq)
      · simp only [List.cons_append, List.nil_append] at *
        simp only [Option.bind_eq_bind]
        rw [hscan]
        simp only [Option.bind_some, ↓reduceIte]
        exact hcmtDec none
  | some opts =>
    have hv := hwf.optsValid opts ho
    have hlead : skipSpaces (encodeAuthLine e) = encodeAuthLine e := by
      apply skipSpaces_of_not_space
      intro b hb
      simp only [encodeAuthLine, ho, List.append_assoc] at hb
      cases hopts : opts with
      | nil => have := hv.1; simp [hopts] at this
      | cons x xs =>
        rw [hopts] at hb
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hb
        subst hb
        exact hv.2.2.2.2.1 x (by simp [hopts])
    have hsc := (scanToken_options_extend
      (rest := ed25519AlgBytes ++
        (' ' : UInt8) :: (Base64.encode (encodeEd25519PubBlob e.pubKey) ++
          if e.comment.isEmpty then [] else [(' ' : UInt8)] ++ e.comment)) hv).2
    have halgScan :
        scanToken
            (ed25519AlgBytes ++
              (' ' : UInt8) :: (Base64.encode (encodeEd25519PubBlob e.pubKey) ++
                if e.comment.isEmpty then [] else [(' ' : UInt8)] ++ e.comment)) =
          some (ed25519AlgBytes,
            (' ' : UInt8) :: (Base64.encode (encodeEd25519PubBlob e.pubKey) ++
              if e.comment.isEmpty then [] else [(' ' : UInt8)] ++ e.comment)) := by
      have hne : ed25519AlgBytes.isEmpty = false := by decide
      simp only [scanToken,
        scanTokenAux_plain [] _ _ halgSafe (Or.inr ⟨(' ' : UInt8), _, rfl, by decide⟩),
        Option.bind_eq_bind, Option.bind_some, List.reverse_nil, List.nil_append]
      simp [ed25519AlgBytes]
    rw [hlead]
    cases e with
    | mk opt pk cmt =>
      simp only at ho
      subst ho
      simp only [encodeAuthLine, List.append_assoc, List.singleton_append]
      split
      · cases hopts : opts with
        | nil => have := hv.1; simp [hopts] at this
        | cons _ _ => simp [hopts] at *
      · rename_i tl heq
        cases hopts : opts with
        | nil => have := hv.1; simp [hopts] at this
        | cons x xs =>
          rw [hopts] at heq
          cases heq
          exact False.elim (hv.2.2.2.1 (by simp [hopts]))
      · simp only [Option.bind_eq_bind, List.cons_append, List.nil_append,
          List.append_assoc] at hsc halgScan ⊢
        rw [hsc]
        simp only [Option.bind_some, hv.2.2.1, ↓reduceIte,
          show ¬opts.length > maxAuthOptionsLen by have := hv.2.1; omega,
          show isHorizSpace (' ' : UInt8) = true by decide, Bool.not_true, Bool.false_eq_true,
          skipSpaces]
        rw [skipSpaces_of_not_space _ (fun b hb => by
          have halg : ed25519AlgBytes = ('s' : UInt8) :: (#b"sh-ed25519").toList := by decide
          rw [halg] at hb
          simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hb
          subst hb
          decide)]
        rw [halgScan]
        simp only [Option.bind_some, ne_eq, not_true_eq_false, ↓reduceIte]
        exact hcmtDec (some opts)

/-! ## Pure `openssh-key-v1\0` envelope and Ed25519 private key block specification -/

/-- KDF specification inside an `openssh-key-v1` envelope. This is data. -/
public inductive OpenSshKdf where
  /-- `"none"`, empty KDF options -/
  | none
  /-- `"bcrypt"`, salt bytes and iteration rounds -/
  | bcrypt (salt : List UInt8) (rounds : UInt32)
  deriving DecidableEq, Repr

/-- Format `OpenSshKdf` as `string kdfname ++ string kdfoptions`. -/
@[expose]
public def encodeKdf : Format OpenSshKdf
  | .none => fmtLengthPrefixed noneBytes ++ fmtLengthPrefixed []
  | .bcrypt salt rounds =>
    fmtLengthPrefixed bcryptBytes ++
      fmtLengthPrefixed (fmtLengthPrefixed salt ++ fmtBE 4 rounds.toNat)

/-- Parser for `string kdfname ++ string kdfoptions`. -/
@[expose]
public def kdfP : Parser OpenSshKdf := do
  let kdfName ← lengthPrefixed maxKdfNameLen
  let kdfOpts ← lengthPrefixed maxKdfOptsLen
  if kdfName = noneBytes then
    if kdfOpts = [] then pure .none else failure
  else if kdfName = bcryptBytes then
    match within kdfOpts do
        let salt ← lengthPrefixed maxBcryptSaltLen
        let rounds ← u32BE
        guardP (decide (1 ≤ salt.length ∧ 0 < rounds.toNat))
        pure (OpenSshKdf.bcrypt salt rounds) with
    | some k => pure k
    | none => failure
  else failure

/-- Parsed `openssh-key-v1\0` binary key envelope. This is data. -/
public structure OpenSshEnvelope where
  /-- private section cipher -/
  cipher : OpenSshCipher
  /-- key derivation function and parameters -/
  kdf : OpenSshKdf
  /-- 32-byte Ed25519 public key -/
  pubKey : List UInt8
  /-- raw encrypted or unencrypted private key section bytes -/
  privSection : List UInt8
  /-- trailing AEAD authentication tag when `cipher.authLen > 0` -/
  authTag : List UInt8
  deriving DecidableEq, Repr

/-- Well-formedness of an `OpenSshEnvelope`. This is proof-only evidence. -/
public structure OpenSshEnvelope.WellFormed (env : OpenSshEnvelope) : Prop where
  /-- unencrypted cipher pairs strictly with `"none"` KDF and vice versa -/
  cipherKdfPair : env.cipher = .none ↔ env.kdf = .none
  /-- bcrypt KDF parameters have bounded non-empty salt and positive rounds -/
  kdfValid : ∀ salt rounds, env.kdf = .bcrypt salt rounds →
    1 ≤ salt.length ∧ salt.length ≤ maxBcryptSaltLen ∧ 0 < rounds.toNat
  /-- public key has 32 bytes -/
  pubLen : env.pubKey.length = ed25519PubKeyLen
  /-- private section fits bounds and aligns to `cipher.blockSize` -/
  privBounds : openSshCheckintsBytes ≤ env.privSection.length ∧
    env.privSection.length ≤ maxPrivSectionLen ∧
    env.privSection.length % env.cipher.blockSize = 0
  /-- authentication tag length matches the cipher -/
  tagLen : env.authTag.length = env.cipher.authLen

/-- Check cipher/KDF pairing consistency. -/
@[expose]
public def cipherKdfOk (c : OpenSshCipher) (k : OpenSshKdf) : Bool :=
  match c, k with
  | .none, .none => true
  | .none, .bcrypt _ _ => false
  | _, .none => false
  | _, .bcrypt _ _ => true

/-- Format an `OpenSshEnvelope` as an `openssh-key-v1\0` wire payload. -/
@[expose]
public def encodeOpenSshEnvelope : Format OpenSshEnvelope := fun env =>
  openSshMagicBytes ++
    fmtLengthPrefixed env.cipher.nameBytes ++
    encodeKdf env.kdf ++
    fmtBE 4 1 ++
    fmtLengthPrefixed (encodeEd25519PubBlob env.pubKey) ++
    fmtLengthPrefixed env.privSection ++
    env.authTag

/-- Parser for an `openssh-key-v1\0` binary key envelope. -/
@[expose]
public def openSshEnvelopeP : Parser OpenSshEnvelope := do
  let _ ← tag openSshMagicBytes
  let cipherStr ← lengthPrefixed maxCipherNameLen
  let cipher ←
    match OpenSshCipher.ofBytes cipherStr with
    | none => failure
    | some cipher => pure cipher
  let kdf ← kdfP
  guardP (cipherKdfOk cipher kdf)
  let nkeys ← be4
  guardP (nkeys == 1)
  let pubKey ← ed25519PubBlobFieldP
  let privSection ← lengthPrefixed maxPrivSectionLen
  guardP (decide (openSshCheckintsBytes ≤ privSection.length ∧
    privSection.length % cipher.blockSize = 0))
  let authTag ← take cipher.authLen
  pure ⟨cipher, kdf, pubKey, privSection, authTag⟩

/-- Decode an `openssh-key-v1\0` binary key envelope bounded by `maxKeyEnvelopeLen`. -/
@[expose]
public def decodeOpenSshEnvelope (raw : List UInt8) : Option OpenSshEnvelope :=
  if raw.length ≤ maxKeyEnvelopeLen then within raw openSshEnvelopeP else none

/-- `kdfP` inverts `encodeKdf` for valid KDF configurations. -/
public theorem kdfP_encodeKdf {k : OpenSshKdf} (tail : List UInt8)
    (hk : ∀ salt rounds, k = .bcrypt salt rounds →
      1 ≤ salt.length ∧ salt.length ≤ maxBcryptSaltLen ∧ 0 < rounds.toNat) :
    kdfP (encodeKdf k ++ tail) = some (k, tail) := by
  cases k with
  | none =>
    simp only [encodeKdf, kdfP, parser_bind, parser_pure, parser_failure, bindP, List.append_assoc]
    rw [lengthPrefixed_fmt maxKdfNameLen noneBytes _ (by decide) (by decide)]
    dsimp only
    rw [lengthPrefixed_fmt maxKdfOptsLen [] tail (by decide) (by decide)]
    simp [pureP]
  | bcrypt salt rounds =>
    have ⟨hpos, hmax, hrounds⟩ := hk salt rounds rfl
    have hoptsLen : (fmtLengthPrefixed salt ++ fmtBE 4 rounds.toNat).length ≤ maxKdfOptsLen := by
      simp only [List.length_append, length_fmtLengthPrefixed, length_fmtBE]
      unfold maxBcryptSaltLen maxKdfOptsLen at *
      omega
    have hoptsLt : (fmtLengthPrefixed salt ++ fmtBE 4 rounds.toNat).length < 2 ^ 32 := by
      unfold maxKdfOptsLen at hoptsLen
      omega
    simp only [encodeKdf, kdfP, parser_bind, parser_pure, parser_seqRight, parser_failure, bindP,
      List.append_assoc]
    rw [lengthPrefixed_fmt maxKdfNameLen bcryptBytes _ (by decide) (by decide)]
    dsimp only
    rw [lengthPrefixed_fmt maxKdfOptsLen _ tail hoptsLen hoptsLt]
    dsimp only
    have hinner :
        within (fmtLengthPrefixed salt ++ fmtBE 4 rounds.toNat)
            (do
              let s ← lengthPrefixed maxBcryptSaltLen
              let r ← u32BE
              guardP (decide (1 ≤ s.length ∧ 0 < r.toNat))
              pure (OpenSshKdf.bcrypt s r)) =
          some (.bcrypt salt rounds) := by
      rw [within_some]
      simp only [parser_bind, parser_seqRight, parser_pure, bindP, seqRightP]
      rw [lengthPrefixed_fmt maxBcryptSaltLen salt _ hmax (by
        unfold maxBcryptSaltLen at hmax; omega)]
      dsimp only
      rw [show fmtBE 4 rounds.toNat = fmtBE 4 rounds.toNat ++ [] by simp,
        u32BE_encode rounds []]
      simp [hpos, hrounds, guardP, pureP]
    simp only [parser_bind, parser_pure] at hinner
    simp only [show bcryptBytes ≠ noneBytes by decide, ↓reduceIte, hinner, pureP]

/-- Every well-formed `OpenSshEnvelope` encodes within `maxKeyEnvelopeLen`. -/
public theorem length_encodeOpenSshEnvelope {env : OpenSshEnvelope} (hwf : env.WellFormed) :
    (encodeOpenSshEnvelope env).length ≤ maxKeyEnvelopeLen := by
  have hmagic : openSshMagicBytes.length = 15 := by decide
  have hciph := env.cipher.nameBytes_length
  have hpub := length_encodeEd25519PubBlob hwf.pubLen
  have htag : env.authTag.length ≤ 16 := by
    rw [hwf.tagLen]
    cases env.cipher <;> decide
  have hkdf : (encodeKdf env.kdf).length ≤ 80 := by
    cases hk : env.kdf with
    | none => decide
    | bcrypt salt rounds =>
      have := (hwf.kdfValid salt rounds hk).2.1
      simp only [encodeKdf, List.length_append, length_fmtLengthPrefixed, length_fmtBE]
      have : bcryptBytes.length = 6 := by decide
      rw [this]
      unfold maxBcryptSaltLen at *
      omega
  simp only [encodeOpenSshEnvelope, List.length_append, hmagic, length_fmtLengthPrefixed,
    length_fmtBE, hpub]
  have := hwf.privBounds.2.1
  unfold maxCipherNameLen maxPrivSectionLen ed25519PubBlobLen maxKeyEnvelopeLen at *
  omega

/-- `decodeOpenSshEnvelope` inverts `encodeOpenSshEnvelope` on every well-formed envelope. -/
public theorem decodeOpenSshEnvelope_encode {env : OpenSshEnvelope} (hwf : env.WellFormed) :
    decodeOpenSshEnvelope (encodeOpenSshEnvelope env) = some env := by
  have hlen := length_encodeOpenSshEnvelope hwf
  rw [decodeOpenSshEnvelope, ite_eq_left hlen, within_some]
  have hciphLen := env.cipher.nameBytes_length
  have hciphLt : env.cipher.nameBytes.length < 2 ^ 32 := by
    unfold maxCipherNameLen at hciphLen
    omega
  have hpair : cipherKdfOk env.cipher env.kdf = true := by
    cases hc : env.cipher <;> cases hk : env.kdf
    · rfl
    · exact absurd ((hwf.cipherKdfPair.mp hc).symm.trans hk) (by intro h; cases h)
    all_goals
      try (exact absurd (hwf.cipherKdfPair.mpr hk) (by rw [hc]; intro h; cases h))
      try rfl
  have hpubLen := length_encodeEd25519PubBlob hwf.pubLen
  have hprivLen := hwf.privBounds.2.1
  simp only [encodeOpenSshEnvelope, openSshEnvelopeP, parser_bind, parser_seqRight, parser_pure,
    parser_failure, bindP, seqRightP, List.append_assoc]
  rw [tag_append openSshMagicBytes]
  dsimp only
  rw [lengthPrefixed_fmt maxCipherNameLen env.cipher.nameBytes _ hciphLen hciphLt]
  dsimp only
  simp only [OpenSshCipher.ofBytes_nameBytes, bindP, pureP]
  rw [kdfP_encodeKdf _ hwf.kdfValid]
  simp only [seqRightP, hpair, guardP_true, pureP_eq, bindP]
  rw [be4_encode 1 (by decide)]
  simp only [beq_self_eq_true, guardP_true]
  have hpubField :
      ed25519PubBlobFieldP
          (fmtLengthPrefixed (encodeEd25519PubBlob env.pubKey) ++
            (fmtLengthPrefixed env.privSection ++ env.authTag)) =
        some (env.pubKey, fmtLengthPrefixed env.privSection ++ env.authTag) := by
    simp only [ed25519PubBlobFieldP, parser_bind, parser_pure, parser_failure, bindP]
    rw [lengthPrefixed_fmt maxPubBlobLen _ _ (by rw [hpubLen]; decide) (by rw [hpubLen]; decide)]
    simp [decodeEd25519PubBlob_encode env.pubKey hwf.pubLen, pureP]
  rw [hpubField]
  dsimp only
  rw [lengthPrefixed_fmt maxPrivSectionLen env.privSection env.authTag hprivLen (by
    unfold maxPrivSectionLen at hprivLen; omega)]
  simp only [hwf.privBounds.1, hwf.privBounds.2.2, and_self, decide_true, guardP_true]
  rw [show env.authTag = env.authTag ++ [] by simp,
    take_append env.cipher.authLen env.authTag [] hwf.tagLen]

private theorem bindP_eq_some {α β : Type} {p : Parser α} {k : α → Parser β} {b r : List UInt8}
    {v : β} : bindP p k b = some (v, r) ↔ ∃ a r1, p b = some (a, r1) ∧ k a r1 = some (v, r) := by
  simp only [bindP]
  cases p b with
  | none => simp
  | some val => rcases val with ⟨a, r1⟩; exact ⟨fun h => ⟨a, r1, rfl, h⟩, fun ⟨_, _, h1, h2⟩ => by cases h1; exact h2⟩

private theorem guardP_eq_some {c : Bool} {b r : List UInt8} {u : Unit} :
    guardP c b = some (u, r) ↔ c = true ∧ r = b := by
  by_cases h : c = true <;> simp [guardP, h, eq_comm]

private theorem pureP_eq_some {α : Type} {a v : α} {b r : List UInt8} :
    pureP a b = some (v, r) ↔ a = v ∧ b = r := by simp [pureP]

private theorem OpenSshCipher.ofBytes_eq_some {bs : List UInt8} {c : OpenSshCipher}
    (h : OpenSshCipher.ofBytes bs = some c) : bs = c.nameBytes := by
  unfold OpenSshCipher.ofBytes at h
  repeat (split at h <;> try (simp only [Option.some.injEq] at h; subst h; assumption))
  simp at h

/-- `ed25519PubBlobP` is `Parser.Canonical` with respect to `encodeEd25519PubBlob`. -/
public theorem canonical_ed25519PubBlobP :
    Parser.Canonical ed25519PubBlobP encodeEd25519PubBlob := by
  intro bs pk tail h
  simp only [ed25519PubBlobP, parser_bind, parser_pure] at h
  rcases bindP_eq_some.mp h with ⟨alg, r1, halg, h1⟩
  rcases bindP_eq_some.mp h1 with ⟨_, r1', hguard1, h2⟩
  rcases guardP_eq_some.mp hguard1 with ⟨halgEq, hr1'⟩
  subst hr1'
  rcases bindP_eq_some.mp h2 with ⟨pk', r2, hpk, h3⟩
  rcases bindP_eq_some.mp h3 with ⟨_, r2', hguard2, h4⟩
  rcases guardP_eq_some.mp hguard2 with ⟨_, hr2'⟩
  subst hr2'
  rcases pureP_eq_some.mp h4 with ⟨rfl, rfl⟩
  rw [canonical_lengthPrefixed maxCipherNameLen bs alg r1' halg,
      canonical_lengthPrefixed ed25519PubKeyLen r1' pk' r2' hpk, beq_iff_eq.mp halgEq]
  simp [encodeEd25519PubBlob, List.append_assoc]

/-- `ed25519PubBlobFieldP` is `Parser.Canonical` with respect to
`fmtLengthPrefixed ∘ encodeEd25519PubBlob`. -/
public theorem canonical_ed25519PubBlobFieldP :
    Parser.Canonical ed25519PubBlobFieldP (fun pk => fmtLengthPrefixed (encodeEd25519PubBlob pk)) := by
  intro bs pk tail h
  simp only [ed25519PubBlobFieldP, parser_bind, parser_pure, parser_failure] at h
  rcases bindP_eq_some.mp h with ⟨blob, r1, hblob, h1⟩
  cases hdec : decodeEd25519PubBlob blob with
  | none => simp [hdec, failP] at h1
  | some pk' =>
    simp only [hdec] at h1
    rcases pureP_eq_some.mp h1 with ⟨rfl, rfl⟩
    rw [canonical_lengthPrefixed maxPubBlobLen bs blob r1 hblob,
        canonical_within canonical_ed25519PubBlobP hdec]

/-- `kdfP` is `Parser.Canonical` with respect to `encodeKdf`. -/
public theorem canonical_kdfP : Parser.Canonical kdfP encodeKdf := by
  intro bs k tail h
  simp only [kdfP, parser_bind, parser_pure, parser_failure] at h
  rcases bindP_eq_some.mp h with ⟨kdfName, r1, hname, h1⟩
  rcases bindP_eq_some.mp h1 with ⟨kdfOpts, r2, hopts, h2⟩
  have hbs := canonical_lengthPrefixed maxKdfNameLen bs kdfName r1 hname
  have hr1 := canonical_lengthPrefixed maxKdfOptsLen r1 kdfOpts r2 hopts
  split at h2
  · rename_i hnone
    split at h2
    · rename_i heq
      rcases pureP_eq_some.mp h2 with ⟨rfl, rfl⟩
      rw [hbs, hr1, hnone, heq]
      simp [encodeKdf, List.append_assoc]
    · simp [failP] at h2
  · split at h2
    · rename_i hbcrypt
      cases hwin : within kdfOpts (do
          let salt ← lengthPrefixed maxBcryptSaltLen
          let rounds ← u32BE
          guardP (decide (1 ≤ salt.length ∧ 0 < rounds.toNat))
          pure (OpenSshKdf.bcrypt salt rounds)) with
      | none =>
        simp only [parser_bind, parser_pure] at hwin
        rw [hwin] at h2
        simp [failP] at h2
      | some k' =>
        simp only [parser_bind, parser_pure] at hwin
        rw [hwin] at h2
        dsimp only at h2
        rcases pureP_eq_some.mp h2 with ⟨rfl, rfl⟩
        have hcanInner : Parser.Canonical (do
            let salt ← lengthPrefixed maxBcryptSaltLen
            let rounds ← u32BE
            guardP (decide (1 ≤ salt.length ∧ 0 < rounds.toNat))
            pure (OpenSshKdf.bcrypt salt rounds))
            (fun | .bcrypt salt rounds => fmtLengthPrefixed salt ++ fmtBE 4 rounds.toNat
                 | .none => []) := by
          intro b v t hb
          simp only [parser_bind, parser_pure] at hb
          rcases bindP_eq_some.mp hb with ⟨salt, rs, hs, hb1⟩
          rcases bindP_eq_some.mp hb1 with ⟨rounds, rr, hr, hb2⟩
          rcases bindP_eq_some.mp hb2 with ⟨_, rr', hg, hb3⟩
          rcases guardP_eq_some.mp hg with ⟨_, hrr'⟩
          subst hrr'
          rcases pureP_eq_some.mp hb3 with ⟨rfl, rfl⟩
          rw [canonical_lengthPrefixed maxBcryptSaltLen b salt rs hs,
              canonical_u32BE rs rounds rr' hr]
          simp [List.append_assoc]
        have hoptsEq := canonical_within hcanInner hwin
        rw [hbs, hr1, hbcrypt, hoptsEq]
        cases k' with
        | none =>
          exfalso
          simp only [within_some, parser_bind, parser_pure] at hwin
          rcases bindP_eq_some.mp hwin with ⟨_, _, _, h_⟩
          rcases bindP_eq_some.mp h_ with ⟨_, _, _, h__⟩
          rcases bindP_eq_some.mp h__ with ⟨_, _, _, h___⟩
          exact absurd (pureP_eq_some.mp h___).1 (by simp)
        | bcrypt _ _ => simp [encodeKdf]
    · simp [failP] at h2

/-- `openSshEnvelopeP` is `Parser.Canonical` with respect to `encodeOpenSshEnvelope`. -/
public theorem canonical_openSshEnvelopeP :
    Parser.Canonical openSshEnvelopeP encodeOpenSshEnvelope := by
  intro bs env tail h
  simp only [openSshEnvelopeP, parser_bind, parser_pure, parser_failure] at h
  rcases bindP_eq_some.mp h with ⟨_, r0, htag, h1⟩
  rcases bindP_eq_some.mp h1 with ⟨cipherStr, r1, hcstr, h2⟩
  cases hof' : OpenSshCipher.ofBytes cipherStr with
  | none => simp [hof', failP, bindP] at h2
  | some c =>
    simp only [hof', pureP, bindP] at h2
    rcases bindP_eq_some.mp h2 with ⟨kdf, r2, hkdf, h4⟩
    rcases bindP_eq_some.mp h4 with ⟨_, r2', hg1, h5⟩
    rcases guardP_eq_some.mp hg1 with ⟨_, hr2'⟩
    subst hr2'
    rcases bindP_eq_some.mp h5 with ⟨nkeys, r3, hnkeys, h6⟩
    rcases bindP_eq_some.mp h6 with ⟨_, r3', hg2, h7⟩
    rcases guardP_eq_some.mp hg2 with ⟨hn1, hr3'⟩
    subst hr3'
    rcases bindP_eq_some.mp h7 with ⟨pubKey, r4, hpub, h8⟩
    rcases bindP_eq_some.mp h8 with ⟨privSection, r5, hpriv, h9⟩
    rcases bindP_eq_some.mp h9 with ⟨_, r5', hg3, h10⟩
    rcases guardP_eq_some.mp hg3 with ⟨_, hr5'⟩
    subst hr5'
    rcases bindP_eq_some.mp h10 with ⟨authTag, r6, hat, h11⟩
    rcases pureP_eq_some.mp h11 with ⟨rfl, rfl⟩
    have hn1' : nkeys = 1 := beq_iff_eq.mp hn1
    rw [canonical_tag openSshMagicBytes bs () r0 htag,
        canonical_lengthPrefixed maxCipherNameLen r0 cipherStr r1 hcstr,
        OpenSshCipher.ofBytes_eq_some hof',
        canonical_kdfP r1 kdf r2' hkdf,
        canonical_be4 r2' nkeys r3' hnkeys, hn1',
        canonical_ed25519PubBlobFieldP r3' pubKey r4 hpub,
        canonical_lengthPrefixed maxPrivSectionLen r4 privSection r5' hpriv,
        canonical_take c.authLen r5' authTag r6 hat]
    simp [encodeOpenSshEnvelope, fmtTag, List.append_assoc]

/-- Every wire input accepted by `decodeOpenSshEnvelope` equals `encodeOpenSshEnvelope env`. -/
public theorem decodeOpenSshEnvelope_canonical {raw : List UInt8} {env : OpenSshEnvelope}
    (h : decodeOpenSshEnvelope raw = some env) : raw = encodeOpenSshEnvelope env := by
  unfold decodeOpenSshEnvelope at h
  split at h
  · exact canonical_within canonical_openSshEnvelopeP h
  · simp at h

/-- `decodeOpenSshEnvelope` lifted to a whole-input `Parser` is `Parser.Canonical` with respect
to `encodeOpenSshEnvelope`. -/
public theorem canonical_decodeOpenSshEnvelope :
    Parser.Canonical (fun bs => (decodeOpenSshEnvelope bs).map (·, [])) encodeOpenSshEnvelope := by
  intro bs env tail h
  cases hdec : decodeOpenSshEnvelope bs with
  | none => simp [hdec] at h
  | some env' =>
    simp only [hdec, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simpa using decodeOpenSshEnvelope_canonical hdec

/-- Two byte lists that decode to the same `OpenSshEnvelope` are identical. -/
public theorem decodeOpenSshEnvelope_unique {b₁ b₂ : List UInt8} {env : OpenSshEnvelope}
    (h₁ : decodeOpenSshEnvelope b₁ = some env) (h₂ : decodeOpenSshEnvelope b₂ = some env) :
    b₁ = b₂ :=
  canonical_unique canonical_decodeOpenSshEnvelope (v := env) (by simp [h₁]) (by simp [h₂])

/-- `decodeOpenSshEnvelope` rejects any non-empty trailing bytes appended to a valid envelope. -/
public theorem decodeOpenSshEnvelope_no_trailing {b extra : List UInt8} {env : OpenSshEnvelope}
    (h₁ : decodeOpenSshEnvelope b = some env)
    (h₂ : decodeOpenSshEnvelope (b ++ extra) = some env) : extra = [] :=
  canonical_no_trailing canonical_decodeOpenSshEnvelope (b := b) (v := env)
    (by simp [h₁]) (by simp [h₂])

/-- Unencrypted or decrypted `ssh-ed25519` private key block. This is data. -/
public structure Ed25519PrivBlock where
  /-- 32-bit checkint repeated twice at the start of the private block -/
  checkint : UInt32
  /-- 32-byte Ed25519 public key -/
  pubKey : List UInt8
  /-- 64-byte OpenSSH Ed25519 secret key (`seed || pubkey`) -/
  secretKey : List UInt8
  /-- key comment bytes -/
  comment : List UInt8
  deriving DecidableEq, Repr

/-- Well-formedness of an `Ed25519PrivBlock`. This is proof-only evidence. -/
public structure Ed25519PrivBlock.WellFormed (b : Ed25519PrivBlock) : Prop where
  /-- public key has 32 bytes -/
  pubLen : b.pubKey.length = ed25519PubKeyLen
  /-- secret key has 64 bytes -/
  secLen : b.secretKey.length = ed25519PrivKeyLen
  /-- upper 32 bytes of `secretKey` match `pubKey` -/
  secPubMatch : b.secretKey.drop ed25519PubKeyLen = b.pubKey
  /-- comment fits within `maxAuthCommentLen` -/
  commentLen : b.comment.length ≤ maxAuthCommentLen

/-- Number of deterministic padding bytes needed to align `contentLen` to `blockSize`. -/
@[expose]
public def padCount (blockSize contentLen : Nat) : Nat :=
  (blockSize - contentLen % blockSize) % blockSize

/-- Deterministic OpenSSH private-section padding `[1, 2, ..., padLen]`. -/
@[expose]
public def openSshPadding (padLen : Nat) : List UInt8 :=
  (List.range padLen).map fun i => UInt8.ofNat (i + 1)

/-- Encode an `Ed25519PrivBlock` with repeated `checkint` and sequential alignment padding. -/
@[expose]
public def encodeEd25519PrivBlock (blockSize : Nat) (b : Ed25519PrivBlock) : List UInt8 :=
  let body :=
    fmtBE 4 b.checkint.toNat ++ fmtBE 4 b.checkint.toNat ++
      fmtLengthPrefixed ed25519AlgBytes ++ fmtLengthPrefixed b.pubKey ++
      fmtLengthPrefixed b.secretKey ++ fmtLengthPrefixed b.comment
  body ++ openSshPadding (padCount blockSize body.length)

/-- Decode a decrypted or unencrypted `ssh-ed25519` private key block. -/
@[expose]
public def decodeEd25519PrivBlock (blockSize : Nat) (expectedPub raw : List UInt8) :
    Option Ed25519PrivBlock :=
  if (blockSize ≠ openSshMinBlockSize ∧ blockSize ≠ openSshAesBlockSize) ∨
      raw.length > maxPrivSectionLen ∨ raw.length % blockSize ≠ 0 ∨
      expectedPub.length ≠ ed25519PubKeyLen then
    none
  else
    within raw do
      let c1 ← u32BE
      let c2 ← u32BE
      guardP (c1 == c2)
      let alg ← lengthPrefixed maxCipherNameLen
      guardP (alg == ed25519AlgBytes)
      let pk ← lengthPrefixed ed25519PubKeyLen
      guardP (pk == expectedPub)
      let sk ← lengthPrefixed ed25519PrivKeyLen
      guardP (decide (sk.length = ed25519PrivKeyLen ∧ sk.drop ed25519PubKeyLen = expectedPub))
      let cmt ← lengthPrefixed maxAuthCommentLen
      let pad ← rest
      guardP (decide (pad.length < blockSize ∧ pad = openSshPadding pad.length))
      pure ⟨c1, pk, sk, cmt⟩

/-- Encode an unencrypted `openssh-key-v1\0` `ssh-ed25519` key file. -/
@[expose]
public def encodeOpenSshUnencryptedEd25519 (b : Ed25519PrivBlock) : List UInt8 :=
  encodeOpenSshEnvelope
    ⟨.none, .none, b.pubKey, encodeEd25519PrivBlock openSshMinBlockSize b, []⟩

/-- Decode an unencrypted `openssh-key-v1\0` `ssh-ed25519` key file. -/
@[expose]
public def decodeOpenSshUnencryptedEd25519 (raw : List UInt8) : Option Ed25519PrivBlock := do
  let env ← decodeOpenSshEnvelope raw
  if env.cipher ≠ .none ∨ env.kdf ≠ .none then none
  else decodeEd25519PrivBlock openSshMinBlockSize env.pubKey env.privSection

/-- `padCount` aligns `contentLen` to `blockSize` with strictly fewer than `blockSize` bytes. -/
public theorem padCount_spec (blockSize contentLen : Nat) (hb : 0 < blockSize) :
    (contentLen + padCount blockSize contentLen) % blockSize = 0 ∧
      padCount blockSize contentLen < blockSize := by
  have hmod : contentLen % blockSize < blockSize := Nat.mod_lt _ hb
  refine ⟨?_, Nat.mod_lt _ hb⟩
  unfold padCount
  by_cases hz : contentLen % blockSize = 0
  · simp [hz]
  · have hlt : blockSize - contentLen % blockSize < blockSize := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.add_mod, Nat.mod_eq_of_lt hlt]
    rw [show contentLen % blockSize + (blockSize - contentLen % blockSize) = blockSize by omega,
      Nat.mod_self]

/-- Length and alignment bounds for `encodeEd25519PrivBlock`. -/
public theorem encodeEd25519PrivBlock_bounds {blockSize : Nat} {b : Ed25519PrivBlock}
    (hwf : b.WellFormed)
    (hb : blockSize = openSshMinBlockSize ∨ blockSize = openSshAesBlockSize) :
    openSshCheckintsBytes ≤ (encodeEd25519PrivBlock blockSize b).length ∧
      (encodeEd25519PrivBlock blockSize b).length ≤ maxPrivSectionLen ∧
      (encodeEd25519PrivBlock blockSize b).length % blockSize = 0 := by
  have hbPos : 0 < blockSize := by rcases hb with rfl | rfl <;> decide
  have hbLe : blockSize ≤ 16 := by rcases hb with rfl | rfl <;> decide
  let body :=
    fmtBE 4 b.checkint.toNat ++ fmtBE 4 b.checkint.toNat ++
      fmtLengthPrefixed ed25519AlgBytes ++ fmtLengthPrefixed b.pubKey ++
      fmtLengthPrefixed b.secretKey ++ fmtLengthPrefixed b.comment
  have hpad := padCount_spec blockSize body.length hbPos
  have halg : ed25519AlgBytes.length = 11 := by decide
  have hbodyLen : body.length = 131 + b.comment.length := by
    simp only [body, List.length_append, length_fmtBE, length_fmtLengthPrefixed, halg,
      hwf.pubLen, hwf.secLen]
    unfold ed25519PubKeyLen ed25519PrivKeyLen
    omega
  have hpadLen : (openSshPadding (padCount blockSize body.length)).length =
      padCount blockSize body.length := by
    simp [openSshPadding]
  change openSshCheckintsBytes ≤
    (body ++ openSshPadding (padCount blockSize body.length)).length ∧
    (body ++ openSshPadding (padCount blockSize body.length)).length ≤ maxPrivSectionLen ∧
    (body ++ openSshPadding (padCount blockSize body.length)).length % blockSize = 0
  rw [List.length_append, hpadLen]
  have := hwf.commentLen
  unfold openSshCheckintsBytes maxPrivSectionLen maxAuthCommentLen at *
  exact ⟨by omega, by omega, hpad.1⟩

/-- `decodeEd25519PrivBlock` inverts `encodeEd25519PrivBlock` on every well-formed block. -/
public theorem decodeEd25519PrivBlock_encode {blockSize : Nat} {b : Ed25519PrivBlock}
    (hwf : b.WellFormed)
    (hb : blockSize = openSshMinBlockSize ∨ blockSize = openSshAesBlockSize) :
    decodeEd25519PrivBlock blockSize b.pubKey (encodeEd25519PrivBlock blockSize b) = some b := by
  have hbPos : 0 < blockSize := by rcases hb with rfl | rfl <;> decide
  have hbounds := encodeEd25519PrivBlock_bounds hwf hb
  have hbNe : ¬(blockSize ≠ openSshMinBlockSize ∧ blockSize ≠ openSshAesBlockSize) := by
    rcases hb with rfl | rfl <;> simp
  have hpad := padCount_spec blockSize
    (fmtBE 4 b.checkint.toNat ++ fmtBE 4 b.checkint.toNat ++
      fmtLengthPrefixed ed25519AlgBytes ++ fmtLengthPrefixed b.pubKey ++
      fmtLengthPrefixed b.secretKey ++ fmtLengthPrefixed b.comment).length hbPos
  have hpadLen :
      (openSshPadding (padCount blockSize
        (fmtBE 4 b.checkint.toNat ++ fmtBE 4 b.checkint.toNat ++
          fmtLengthPrefixed ed25519AlgBytes ++ fmtLengthPrefixed b.pubKey ++
          fmtLengthPrefixed b.secretKey ++ fmtLengthPrefixed b.comment).length)).length =
        padCount blockSize
          (fmtBE 4 b.checkint.toNat ++ fmtBE 4 b.checkint.toNat ++
            fmtLengthPrefixed ed25519AlgBytes ++ fmtLengthPrefixed b.pubKey ++
            fmtLengthPrefixed b.secretKey ++ fmtLengthPrefixed b.comment).length := by
    simp [openSshPadding]
  unfold decodeEd25519PrivBlock
  rw [ite_eq_right (by
    simp only [hbNe, hbounds.2.2, hwf.pubLen, ne_eq, not_true_eq_false,
      false_or, or_false]
    omega)]
  rw [within_some]
  simp only [encodeEd25519PrivBlock, parser_bind, parser_seqRight, parser_pure, bindP, seqRightP,
    List.append_assoc]
  rw [u32BE_encode b.checkint]
  dsimp only
  rw [u32BE_encode b.checkint]
  simp only [beq_self_eq_true, guardP_true, pureP_eq]
  rw [lengthPrefixed_fmt maxCipherNameLen ed25519AlgBytes _ (by decide) (by decide)]
  simp only [beq_self_eq_true, guardP_true]
  rw [lengthPrefixed_fmt ed25519PubKeyLen b.pubKey _ (Nat.le_of_eq hwf.pubLen) (by
    rw [hwf.pubLen]; decide)]
  simp only [beq_self_eq_true, guardP_true]
  rw [lengthPrefixed_fmt ed25519PrivKeyLen b.secretKey _ (Nat.le_of_eq hwf.secLen) (by
    rw [hwf.secLen]; decide)]
  simp only [hwf.secLen, hwf.secPubMatch, and_self, decide_true, guardP_true]
  rw [lengthPrefixed_fmt maxAuthCommentLen b.comment _ hwf.commentLen (by
    have := hwf.commentLen; unfold maxAuthCommentLen at this; omega)]
  have hlen_p :
      (openSshPadding (padCount blockSize
        (fmtBE 4 b.checkint.toNat ++
          (fmtBE 4 b.checkint.toNat ++
            (fmtLengthPrefixed ed25519AlgBytes ++
              (fmtLengthPrefixed b.pubKey ++
                (fmtLengthPrefixed b.secretKey ++ fmtLengthPrefixed b.comment))))).length)).length =
      padCount blockSize
        (fmtBE 4 b.checkint.toNat ++
          (fmtBE 4 b.checkint.toNat ++
            (fmtLengthPrefixed ed25519AlgBytes ++
              (fmtLengthPrefixed b.pubKey ++
                (fmtLengthPrefixed b.secretKey ++ fmtLengthPrefixed b.comment))))).length := by
    simpa only [List.append_assoc] using hpadLen
  have hlt_p :
      padCount blockSize
        (fmtBE 4 b.checkint.toNat ++
          (fmtBE 4 b.checkint.toNat ++
            (fmtLengthPrefixed ed25519AlgBytes ++
              (fmtLengthPrefixed b.pubKey ++
                (fmtLengthPrefixed b.secretKey ++ fmtLengthPrefixed b.comment))))).length <
      blockSize := by
    simpa only [List.append_assoc] using hpad.2
  dsimp only [Millipede.Lib.Parser.rest]
  rw [hlen_p, decide_eq_true ⟨hlt_p, rfl⟩]
  rfl

/-- `decodeOpenSshUnencryptedEd25519` inverts `encodeOpenSshUnencryptedEd25519`. -/
public theorem decodeOpenSshUnencryptedEd25519_encode {b : Ed25519PrivBlock}
    (hwf : b.WellFormed) :
    decodeOpenSshUnencryptedEd25519 (encodeOpenSshUnencryptedEd25519 b) = some b := by
  have hb := encodeEd25519PrivBlock_bounds hwf (Or.inl rfl)
  have henv :
      (⟨.none, .none, b.pubKey, encodeEd25519PrivBlock openSshMinBlockSize b, []⟩ :
        OpenSshEnvelope).WellFormed :=
    { cipherKdfPair := ⟨fun _ => rfl, fun _ => rfl⟩
      kdfValid := fun _ _ h => by cases h
      pubLen := hwf.pubLen
      privBounds := hb
      tagLen := rfl }
  simp only [decodeOpenSshUnencryptedEd25519, encodeOpenSshUnencryptedEd25519,
    decodeOpenSshEnvelope_encode henv, Option.bind_eq_bind, Option.bind_some, ne_eq,
    not_true_eq_false, or_self, ↓reduceIte]
  exact decodeEd25519PrivBlock_encode hwf (Or.inl rfl)

/-! ## Executable codecs on `Reader`, `Writer`, and `Codec` -/

private theorem slice_le_max {α : Type} (s : Slice α) :
    s.toList.length ≤ s.toList.length ∧ s.toList.length ≤ 4294967295 := by
  have hb := s.bounded
  simp only [sizeMax_eq] at hb
  exact ⟨Nat.le_refl _, hb⟩

private theorem slice_bounds_self {α : Type} (s : Slice α) :
    0 + s.toList.length ≤ s.toList.length ∧ s.toList.length ≤ 4294967295 := by
  have hb := s.bounded
  simp only [sizeMax_eq] at hb
  exact ⟨by omega, hb⟩

private theorem slice_bounds_zero_self {α : Type} (s : Slice α) :
    0 + 0 + (s.toList.length - 0) ≤ s.toList.length ∧ s.toList.length ≤ 4294967295 := by
  have hb := s.bounded
  simp only [sizeMax_eq] at hb
  exact ⟨by omega, hb⟩

private theorem slice_len_eq {α : Type} {a b : Slice α} (h : a.toList = b.toList) :
    b.toList.length ≤ b.toList.length ∧ a.toList.length = b.toList.length :=
  ⟨Nat.le_refl _, congrArg List.length h⟩

private theorem slice_ofVector_bounds {α : Type} {a b : Slice α} (v : Vector α a.toList.length)
    (h : a.toList = b.toList) :
    0 + 0 + (b.toList.length - 0) ≤ b.toList.length ∧
      (Slice.ofVector v).toList.length = b.toList.length - 0 := by
  have hl := congrArg List.length h
  simp only [Slice.toList_ofVector, Vector.length_toList]
  exact ⟨by omega, by omega⟩

private theorem window_bounds_eq {α : Type} {a b : Slice α}
    (w : Window 0 a.toList.length) (h : b.toList = a.toList) :
    0 ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ b.toList.length ∧
      b.toList.length ≤ 4294967295 := by
  have hw := w.inside
  simp only [sizeMax_eq] at hw
  have hl := congrArg List.length h
  exact ⟨hw.1, hw.2.1, by omega, by omega⟩

private theorem window_sub_bounds_eq {α : Type} {a b : Slice α}
    (r : Window 0 a.toList.length) (w : Window r.lo r.hi) (h : b.toList = a.toList) :
    0 ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ b.toList.length ∧
      b.toList.length ≤ 4294967295 := by
  have hr := r.inside
  have hw := w.inside
  simp only [sizeMax_eq] at hr
  have hl := congrArg List.length h
  exact ⟨by omega, hw.2.1, by omega, by omega⟩

private theorem window_sub_bounds {α : Type} {a : Slice α} (r : Window 0 a.toList.length)
    (w : Window r.lo r.hi) :
    r.lo ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ r.hi ∧ r.hi ≤ 4294967295 := by
  have hr := r.inside
  have hw := w.inside
  simp only [sizeMax_eq] at hr
  exact ⟨hw.1, hw.2.1, hw.2.2.1, by omega⟩

private theorem window_vec_bounds {α : Type} {s x : Slice α} (w : Window 0 s.toList.length)
    (v : Vector α s.toList.length) (h : x.toList = v.toList) :
    0 ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ x.toList.length ∧
      x.toList.length ≤ 4294967295 := by
  have hw := w.inside
  simp only [sizeMax_eq] at hw
  have hl : x.toList.length = s.toList.length := by rw [h, Vector.length_toList]
  exact ⟨hw.1, hw.2.1, by omega, by omega⟩

private theorem window_sub_vec_bounds {α : Type} {s x : Slice α}
    (r : Window 0 s.toList.length) (w : Window r.lo r.hi)
    (v : Vector α s.toList.length) (h : x.toList = v.toList) :
    0 ≤ w.lo ∧ w.lo ≤ w.hi ∧ w.hi ≤ x.toList.length ∧
      x.toList.length ≤ 4294967295 := by
  have hr := r.inside
  have hw := w.inside
  simp only [sizeMax_eq] at hr
  have hl : x.toList.length = s.toList.length := by rw [h, Vector.length_toList]
  exact ⟨by omega, hw.2.1, by omega, by omega⟩

private theorem take_reader_bounds {α : Type} {s x : Slice α} {lo hi n : Nat}
    (r : Window 0 s.toList.length) (w : Window r.lo r.hi) (hn : n ≤ w.hi - w.lo)
    (ht :
      if w.lo = 0 ∧ w.lo + n - w.lo = s.toList.length then x.toList = s.toList
      else x.toList = (s.toList.drop w.lo).take (w.lo + n - w.lo))
    (hlo : lo = 0) (hhi : hi = w.lo + n - w.lo) :
    0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ x.toList.length ∧ x.toList.length ≤ 4294967295 := by
  have hr := r.inside
  have hw := w.inside
  simp only [sizeMax_eq] at hr
  by_cases hc : w.lo = 0 ∧ w.lo + n - w.lo = s.toList.length
  · rw [ite_eq_left hc] at ht
    rw [ht]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · rw [ite_eq_right hc] at ht
    rw [ht, List.length_take, List.length_drop]
    exact ⟨by omega, by omega, by omega, by omega⟩

private theorem take_reader_rest {α : Type} {s x : Slice α} {n : Nat}
    {wlo whi slo shi rlo rhi : Nat}
    (ht :
      if wlo = 0 ∧ wlo + n - wlo = s.toList.length then x.toList = s.toList
      else x.toList = (s.toList.drop wlo).take (wlo + n - wlo))
    (hsub : slo = 0 ∧ shi = wlo + n - wlo)
    (hrem : rlo = wlo + n ∧ rhi = whi)
    (hn : n ≤ whi - wlo) :
    (x.toList.drop slo).take (shi - slo) = ((s.toList.drop wlo).take (whi - wlo)).take n ∧
      (s.toList.drop rlo).take (rhi - rlo) = ((s.toList.drop wlo).take (whi - wlo)).drop n := by
  have htake : x.toList = (s.toList.drop wlo).take n := by
    by_cases hc : wlo = 0 ∧ wlo + n - wlo = s.toList.length
    · rw [ite_eq_left hc] at ht
      simp [ht, hc.1, show n = s.toList.length by omega]
    · rw [ite_eq_right hc] at ht
      simpa using ht
  constructor
  · rw [htake, hsub.1, hsub.2, List.drop_zero, List.take_take, List.take_take]
    simp [Nat.min_eq_left hn]
  · rw [hrem.1, hrem.2, List.drop_take, List.drop_drop]
    simp [Nat.sub_sub]

private theorem lp_err_none {maxLen outLen : Nat} {bs : List UInt8}
    (hle : maxLen ≤ outLen)
    (h :
      lengthPrefixed maxLen bs = none ∨
        ∃ payload tail,
          lengthPrefixed maxLen bs = some (payload, tail) ∧ outLen < payload.length) :
    lengthPrefixed maxLen bs = none := by
  rcases h with hnone | ⟨payload, tail, hsome, hgt⟩
  · exact hnone
  · obtain ⟨n, _, _, hm, _, rfl, _⟩ := (lengthPrefixed_eq_some _ _ _ _).mp hsome
    rw [List.length_take] at hgt
    omega

-- Encode a 32-byte Ed25519 public key into its 51-byte SSH wire blob.
public mp def encodeEd25519PubBlobExec (w : &mut Writer UInt8) (pk : &[UInt8]) requires
    pk.len = ed25519PubKeyLen ∧ w.pos + ed25519PubBlobLen ≤ w.end ensures
    w'.bytes = w.bytes ++ encodeEd25519PubBlob pk.toList ∧
      w'.pos = w.pos + ed25519PubBlobLen ∧ w'.end = w.end : Unit := do
  writeLengthPrefixed (&mut w) (&"ssh-ed25519")
  writeLengthPrefixed (&mut w) pk

mp prove encodeEd25519PubBlobExec by
  mp_vcgen
  all_goals
    try have := w.inside
    try have := w_data.bounded
    simp_all only [encodeEd25519PubBlobExec.Pre, encodeEd25519PubBlobExec.Post,
      writeLengthPrefixed.Pre, writeLengthPrefixed.Post, Window.pos, Window.end,
      Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector,
      Slice.toList_ofVector, Vector.length_toList, Nat.zero_add, Nat.add_zero, Nat.sub_zero,
      and_self, true_and, ↓reduceIte, sizeMax_eq]
  all_goals
    try
      have _h_lit : (#b"ssh-ed25519").toList.length = 11 := by decide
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
  case post =>
    have _h_lit : (#b"ssh-ed25519").toList.length = 11 := by decide
    repeat' constructor
    · have h1 := h_writeLengthPrefixed.1
      have h2 := h_writeLengthPrefixed_2.1
      rw [← h2.2.1, h2.1, ← h1.2.1, h1.1]
      simp [encodeEd25519PubBlob, ed25519AlgBytes, List.append_assoc]
    all_goals first | trivial | omega

-- Decode a 51-byte `ssh-ed25519` public-key wire blob using `readBE4`, `takeReader`, `readerEq`,
-- and `copyToSlice`.
public mp def decodeEd25519PubBlobExec (r : &mut Reader UInt8) (pkOut : &mut [UInt8])
    requires ed25519PubKeyLen ≤ pkOut.len ensures
    (result = ok () →
        decodeEd25519PubBlob r.bytes = some (pkOut'.toList.take ed25519PubKeyLen) ∧
          r'.bytes = []) ∧
      (result = err () → decodeEd25519PubBlob r.bytes = none) : Result Unit Unit := do
  let algLen64 := try? readBE4 (&mut r)
  if algLen64 != 11 then
    return err ()
  if r.len < 11 then
    return err ()
  let mut algR := r.takeReader 11
  if !readerEq (&mut algR) (&"ssh-ed25519") then
    return err ()
  let pkLen64 := try? readBE4 (&mut r)
  if pkLen64 != ed25519PubKeyLen.toUInt64 then
    return err ()
  if r.len != ed25519PubKeyLen then
    return err ()
  let _ := try? copyToSlice (&mut r) (&mut pkOut)
  return ok ()

private theorem win_sub_of_eq_pair {a b c d : Nat} (u : Window a b) (h1 : a = c ∧ b = d)
    (hd : d ≤ 4294967295) :
    c ≤ u.lo ∧ u.lo ≤ u.hi ∧ u.hi ≤ d ∧ d ≤ 4294967295 := by
  have := u.inside
  exact ⟨by omega, by omega, by omega, hd⟩

private theorem win_sub_of_bounds {a b c d : Nat} (u : Window a b)
    (ha : c ≤ a) (hb : b ≤ d) (hd : d ≤ 4294967295) :
    c ≤ u.lo ∧ u.lo ≤ u.hi ∧ u.hi ≤ d ∧ d ≤ 4294967295 := by
  have := u.inside
  exact ⟨by omega, by omega, by omega, hd⟩

private theorem win_sub_of_win {a b e f : Nat} (u : Window a b) (v : Window e f)
    (h1 : a = v.lo ∧ b = v.hi) :
    e ≤ u.lo ∧ u.lo ≤ u.hi ∧ u.hi ≤ f ∧ f ≤ 4294967295 := by
  have := u.inside
  have := v.inside
  simp only [sizeMax_eq] at *
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem take_len_eq {α : Type} {xs ys : List α} {lo n : Nat}
    (h : if lo = 0 ∧ lo + n - lo = ys.length then xs = ys
         else xs = (ys.drop lo).take (lo + n - lo))
    (hle : lo + n ≤ ys.length) : xs.length = n := by
  by_cases hc : lo = 0 ∧ lo + n - lo = ys.length
  · rw [ite_eq_left hc] at h
    rw [h]
    omega
  · rw [ite_eq_right hc] at h
    rw [h, List.length_take, List.length_drop]
    omega

mp prove decodeEd25519PubBlobExec by
  mp_vcgen
  all_goals
    simp only [decodeEd25519PubBlobExec.Pre, decodeEd25519PubBlobExec.Post, readBE4.Pre,
      readBE4.Post, readerEq.Pre, readerEq.Post, copyToSlice.Pre, copyToSlice.Post,
      Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector,
      Slice.toList_ofVector, Vector.length_toList, Window.rest_length_of_slice,
      Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self, ↓reduceIte, sizeMax_eq,
      decide_eq_true_eq, bne_iff_ne] at *
  case obligation.ok.else =>
    exfalso
    have := w.inside
    simp only [Scalar.toNat, id_eq] at *
    omega
  mp_case obligation.ok.else.else =>
    exfalso
    have hbd : Scalar.bound Nat = 4294967296 := by decide
    have hsm : sizeMax = 4294967295 := sizeMax_eq
    have hw := w.inside
    have hr := r.inside
    have _hmax := slice_le_max r_data
    simp only [Scalar.toNat, id_eq, hbd, hsm] at *
    omega
  all_goals
    try (
      show Lean.Order.bot PUnit.unit
      exfalso
      omega)
  all_goals
    try
      first
      | exact trivial
      | exact ⟨Nat.le_refl _, by decide⟩
      | exact slice_le_max _
      | exact slice_bounds_self _
      | exact slice_bounds_zero_self _
      | exact slice_len_eq (by assumption)
      | exact slice_ofVector_bounds _ (by assumption)
      | exact window_bounds_eq _ (by assumption)
      | exact window_sub_bounds_eq _ _ (by assumption)
      | exact window_sub_bounds _ _
      | (have := r.inside
         have := slice_le_max r_data
         simp only [sizeMax_eq] at *
         exact win_sub_of_eq_pair _ (by assumption) (by omega))
      | (have := r.inside
         have := slice_le_max r_data
         try have := w.inside
         simp only [sizeMax_eq] at *
         exact win_sub_of_bounds _ (by omega) (by omega) (by omega))
      | (have := w.inside
         have := r.inside
         have := slice_le_max r_data
         simp only [sizeMax_eq] at *
         exact ⟨by omega, by omega, by omega, by omega⟩)
      | (have := w.inside
         have := r.inside
         have := slice_le_max r_data
         simp only [sizeMax_eq] at *
         exact ⟨by omega, by omega⟩)
      | (have := w.inside
         have := r.inside
         have := slice_le_max r_data
         have htl := take_len_eq (by assumption) (by omega)
         simp only [sizeMax_eq] at *
         refine ⟨Nat.zero_le _, by omega, by omega, by omega⟩)
      | (exact win_sub_of_win (e := r.lo) (f := r.hi) _ _ (by assumption))
      | (refine Nat.le_of_not_gt (fun _ => ?_)
         omega)
  case post.err =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    rw [decodeEd25519PubBlob, within]
    have hnone := (lengthPrefixed_eq_none maxCipherNameLen _).mpr
      (Or.inl ((be4_eq_none _).mp (h_readBE4.1.2 h_err)))
    simp only [Window.rest] at hnone ⊢
    mp_split_hyps
    simp_all only [ed25519PubBlobP, parser_bind, parser_seqRight, parser_pure, bindP]
  case post.ok.then =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    obtain ⟨hbe, _⟩ := h_readBE4.1.1 _ h_ok
    rw [decodeEd25519PubBlob]
    cases h : ed25519PubBlobP (Window.rest r_data r) with
    | none => simp [within, h]
    | some p =>
      simp only [ed25519PubBlobP, parser_bind, parser_seqRight, parser_pure, bindP, seqRightP] at h
      cases hlp : lengthPrefixed maxCipherNameLen (Window.rest r_data r) with
      | none => simp [hlp] at h
      | some q =>
        rw [hlp] at h
        obtain ⟨n, _, hbe', _, _, hq, _⟩ := (lengthPrefixed_eq_some _ _ _ _).mp hlp
        simp only [Window.rest] at hbe hbe'
        have h11 : n ≠ 11 := by
          have hbe_eq :
              ∀ {s : Slice UInt8} {a b c d : Nat} {u : Window a b} {v : Window c d}
                {m1 m2 : Nat} {t1 t2 : List UInt8},
                s.toList = r_data.toList → u.lo = v.lo ∧ u.hi = v.hi →
                be4 (List.take (v.hi - v.lo) (List.drop v.lo r_data.toList)) = some (m1, t1) →
                be4 (List.take (u.hi - u.lo) (List.drop u.lo s.toList)) = some (m2, t2) →
                m1 = m2 := fun hs ⟨hl, hh⟩ h1 h2 => by
            rw [hs, hl, hh, h1] at h2
            exact congrArg Prod.fst (Option.some.inj h2)
          have hn_eq := hbe_eq (by assumption) (by assumption) hbe' hbe
          intro h0
          rw [h0] at hn_eq
          exact h_then (UInt64.toNat_inj.mp hn_eq.symm)
        rcases q with ⟨q1, q2⟩
        dsimp only at hq
        rw [hq] at h
        have hlen_q : ∀ {xs : List UInt8},
            xs = ed25519AlgBytes → xs.length = 11 := fun he => by rw [he]; decide
        by_cases heq : (q1 == ed25519AlgBytes) = true
        · have hl := hlen_q (beq_iff_eq.mp heq)
          rw [hq, List.length_take] at hl
          omega
        · rw [hq] at heq
          simp [heq, guardP] at h
  case post.ok.else.then =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    obtain ⟨hbe, _⟩ := h_readBE4.1.1 _ h_ok
    have h11 : _ = 11 :=
      (congrArg UInt64.toNat (Classical.not_not.mp h_else)).trans (by decide)
    simp only [Window.rest] at hbe ⊢
    mp_split_hyps
    have hnone := (lengthPrefixed_eq_none maxCipherNameLen _).mpr (Or.inr
      ⟨11, _, by rw [h11] at hbe; exact hbe, Or.inr (by
        simp only [List.length_take, List.length_drop]; omega)⟩)
    simp_all only [decodeEd25519PubBlob, within, ed25519PubBlobP, parser_bind, parser_seqRight,
      parser_pure, bindP]
  case post.ok.else.else.then =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    obtain ⟨hbe, _⟩ := h_readBE4.1.1 _ h_ok
    have h11 : _ = 11 :=
      (congrArg UInt64.toNat (Classical.not_not.mp h_else)).trans (by decide)
    obtain ⟨htk, hrem⟩ :=
      take_reader_rest (s := r_data) (n := 11) (by assumption) (by assumption) (by assumption)
        (by omega)
    have hbe_rd : ∀ {s : Slice UInt8} {u : Window 0 s.toList.length} {v : Window u.lo u.hi}
        {w1 : Window r.lo r.hi} {k : UInt64},
        be4 (Window.rest s u) = some (k.toNat, Window.rest s v) →
        k.toNat = 11 → s.toList = r_data.toList → u.lo = r.lo ∧ u.hi = r.hi →
        w1.lo = v.lo ∧ w1.hi = v.hi →
        be4 (Window.rest r_data r) = some (11, Window.rest r_data w1) := by
      intro s u v w1 k h hk hs ⟨hlu, hhu⟩ ⟨hl, hh⟩
      simp only [Window.rest, hs, hlu, hhu, hl, hh, hk] at h ⊢
      exact h
    have hbe11 := hbe_rd hbe h11 (by assumption) (by assumption) (by assumption)
    have hlp : lengthPrefixed maxCipherNameLen _ = some (_, _) :=
      (lengthPrefixed_eq_some _ _ _ _).mpr
        ⟨11, _, hbe11, by decide,
          by have := congrArg List.length (by assumption : _ = r_data.toList)
             simp only [List.length_take, List.length_drop]; omega,
          htk, hrem⟩
    have hne : ∀ {s : Slice UInt8} {u : Window 0 s.toList.length}
        {v : Window 0 r_data.toList.length} {lit : Slice UInt8} {b : Bool},
        b = decide (Window.rest s u = lit.toList) → (!b) = true →
        u.lo = v.lo ∧ u.hi = v.hi → lit.toList = ed25519AlgBytes →
        List.take (v.hi - v.lo) (List.drop v.lo s.toList) ≠ ed25519AlgBytes := by
      intro s u v lit b hb hnt ⟨hl, hh⟩ hlit
      simp only [Window.rest, hl, hh, hlit] at hb
      rw [Bool.not_eq_true', hb] at hnt
      exact of_decide_eq_false hnt
    have halg_ne := hne h_readerEq.1 h_then (by assumption) (by assumption)
    simp only [Window.rest] at hlp halg_ne ⊢
    simp [decodeEd25519PubBlob, within, ed25519PubBlobP, parser_bind, parser_seqRight, parser_pure,
      bindP, seqRightP, guardP, hlp,
      halg_ne]
  case post.ok.else.else.else.err =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    obtain ⟨hbe, _⟩ := h_readBE4.1.1 _ h_ok
    have h11 : _ = 11 :=
      (congrArg UInt64.toNat (Classical.not_not.mp h_else)).trans (by decide)
    obtain ⟨htk, hrem⟩ :=
      take_reader_rest (s := r_data) (n := 11) (by assumption) (by assumption) (by assumption)
        (by omega)
    have hbe_rd : ∀ {s : Slice UInt8} {u : Window 0 s.toList.length} {v : Window u.lo u.hi}
        {w1 : Window r.lo r.hi} {k : UInt64},
        be4 (Window.rest s u) = some (k.toNat, Window.rest s v) →
        k.toNat = 11 → s.toList = r_data.toList → u.lo = r.lo ∧ u.hi = r.hi →
        w1.lo = v.lo ∧ w1.hi = v.hi →
        be4 (Window.rest r_data r) = some (11, Window.rest r_data w1) := by
      intro s u v w1 k h hk hs ⟨hlu, hhu⟩ ⟨hl, hh⟩
      simp only [Window.rest, hs, hlu, hhu, hl, hh, hk] at h ⊢
      exact h
    have hbe11 := hbe_rd hbe h11 (by assumption) (by assumption) (by assumption)
    have hlp : lengthPrefixed maxCipherNameLen _ = some (_, _) :=
      (lengthPrefixed_eq_some _ _ _ _).mpr
        ⟨11, _, hbe11, by decide,
          by have := congrArg List.length (by assumption : _ = r_data.toList)
             simp only [List.length_take, List.length_drop]; omega,
          htk, hrem⟩
    have heq_alg : ∀ {s : Slice UInt8} {u : Window 0 s.toList.length}
        {v : Window 0 r_data.toList.length} {lit : Slice UInt8} {b : Bool},
        b = decide (Window.rest s u = lit.toList) → ¬(!b) = true →
        u.lo = v.lo ∧ u.hi = v.hi → lit.toList = ed25519AlgBytes →
        List.take (v.hi - v.lo) (List.drop v.lo s.toList) = ed25519AlgBytes := by
      intro s u v lit b hb hnt ⟨hl, hh⟩ hlit
      simp only [Window.rest, hl, hh, hlit] at hb
      cases b with
      | false => exact absurd rfl hnt
      | true => exact of_decide_eq_true hb.symm
    have hbe_none_eq : ∀ {s : Slice UInt8} {lo1 hi1 lo2 hi2 : Nat}
        {u : Window lo1 hi1} {v : Window lo2 hi2},
        be4 (Window.rest s u) = none →
        s.toList = r_data.toList → u.lo = v.lo ∧ u.hi = v.hi →
        be4 (Window.rest r_data v) = none := by
      intro s lo1 hi1 lo2 hi2 u v h hs ⟨hl, hh⟩
      simp only [Window.rest, hs, hl, hh] at h ⊢
      exact h
    have halg_eq := heq_alg h_readerEq.1 (by assumption) (by assumption) (by assumption)
    have hbe2_none := hbe_none_eq (h_readBE4_2.1.2 h_err) (by assumption) (by assumption)
    have hnone := (lengthPrefixed_eq_none 32 _).mpr (Or.inl ((be4_eq_none _).mp hbe2_none))
    simp [decodeEd25519PubBlob, within, ed25519PubBlobP, ed25519PubKeyLen, parser_bind,
      parser_seqRight, parser_pure, bindP, seqRightP,
      guardP, hlp, halg_eq, hnone]
  case post.ok.else.else.else.ok.then =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    obtain ⟨hbe, _⟩ := h_readBE4.1.1 _ h_ok
    obtain ⟨hbe2, _⟩ := h_readBE4_2.1.1 _ h_ok_2
    have h11 : _ = 11 :=
      (congrArg UInt64.toNat (Classical.not_not.mp h_else)).trans (by decide)
    obtain ⟨htk, hrem⟩ :=
      take_reader_rest (s := r_data) (n := 11) (by assumption) (by assumption) (by assumption)
        (by omega)
    have hbe_rd : ∀ {s : Slice UInt8} {u : Window 0 s.toList.length} {v : Window u.lo u.hi}
        {w1 : Window r.lo r.hi} {k : UInt64},
        be4 (Window.rest s u) = some (k.toNat, Window.rest s v) →
        k.toNat = 11 → s.toList = r_data.toList → u.lo = r.lo ∧ u.hi = r.hi →
        w1.lo = v.lo ∧ w1.hi = v.hi →
        be4 (Window.rest r_data r) = some (11, Window.rest r_data w1) := by
      intro s u v w1 k h hk hs ⟨hlu, hhu⟩ ⟨hl, hh⟩
      simp only [Window.rest, hs, hlu, hhu, hl, hh, hk] at h ⊢
      exact h
    have hbe11 := hbe_rd hbe h11 (by assumption) (by assumption) (by assumption)
    have hlp : lengthPrefixed maxCipherNameLen _ = some (_, _) :=
      (lengthPrefixed_eq_some _ _ _ _).mpr
        ⟨11, _, hbe11, by decide,
          by have := congrArg List.length (by assumption : _ = r_data.toList)
             simp only [List.length_take, List.length_drop]; omega,
          htk, hrem⟩
    have heq_alg : ∀ {s : Slice UInt8} {u : Window 0 s.toList.length}
        {v : Window 0 r_data.toList.length} {lit : Slice UInt8} {b : Bool},
        b = decide (Window.rest s u = lit.toList) → ¬(!b) = true →
        u.lo = v.lo ∧ u.hi = v.hi → lit.toList = ed25519AlgBytes →
        List.take (v.hi - v.lo) (List.drop v.lo s.toList) = ed25519AlgBytes := by
      intro s u v lit b hb hnt ⟨hl, hh⟩ hlit
      simp only [Window.rest, hl, hh, hlit] at hb
      cases b with
      | false => exact absurd rfl hnt
      | true => exact of_decide_eq_true hb.symm
    have halg_eq := heq_alg h_readerEq.1 (by assumption) (by assumption) (by assumption)
    rw [decodeEd25519PubBlob]
    cases h : ed25519PubBlobP (Window.rest r_data r) with
    | none => simp [within, h]
    | some p =>
      simp only [ed25519PubBlobP, ed25519PubKeyLen, parser_bind, parser_seqRight, parser_pure, bindP,
      seqRightP, hlp, halg_eq,
        beq_self_eq_true, guardP_true, pureP_eq] at h
      cases hlp2 : lengthPrefixed 32 _ with
      | none =>
        rw [hlp2] at h
        cases h
      | some q =>
        rw [hlp2] at h
        obtain ⟨n, _, hbe2', hm, hl, hq, _⟩ := (lengthPrefixed_eq_some _ _ _ _).mp hlp2
        have hbe2_eq : ∀ {s : Slice UInt8} {lo1 hi1 lo2 hi2 lo3 hi3 lo4 hi4 : Nat}
            {u : Window lo1 hi1} {v : Window lo2 hi2}
            {w0 : Window lo3 hi3} {w1 : Window lo4 hi4} {k : UInt64},
            be4 (Window.rest s u) = some (k.toNat, Window.rest s v) →
            s.toList = r_data.toList → u.lo = w0.lo ∧ u.hi = w0.hi →
            v.lo = w1.lo ∧ v.hi = w1.hi →
            be4 (Window.rest r_data w0) = some (k.toNat, Window.rest r_data w1) := by
          intro s lo1 hi1 lo2 hi2 lo3 hi3 lo4 hi4 u v w0 w1 k h0 hs ⟨hl1, hh1⟩ ⟨hl2, hh2⟩
          simp only [Window.rest, hs, hl1, hh1, hl2, hh2] at h0 ⊢
          exact h0
        have hbe2r := hbe2_eq hbe2 (by assumption) (by assumption) (w1 := _)
          ⟨rfl, rfl⟩
        rw [hbe2r] at hbe2'
        injection hbe2' with hpair
        have hn : n = _ := (congrArg Prod.fst hpair).symm
        rcases q with ⟨q1, q2⟩
        dsimp only at hq
        by_cases h32 : q1.length = 32
        · rw [hq, List.length_take] at h32
          have hne32 : n ≠ 32 := by
            rw [hn]
            intro h0
            exact h_then (UInt64.toNat_inj.mp h0)
          omega
        · rw [hq, List.length_take] at h32
          rw [hq] at h
          simp only [guardP, List.length_take, decide_eq_true_eq, h32, ↓reduceIte] at h
          cases h
  case post.ok.else.else.else.ok.else.then =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    obtain ⟨hbe, _⟩ := h_readBE4.1.1 _ h_ok
    obtain ⟨hbe2, _⟩ := h_readBE4_2.1.1 _ h_ok_2
    have h11 : _ = 11 :=
      (congrArg UInt64.toNat (Classical.not_not.mp h_else)).trans (by decide)
    have h32 : _ = 32 :=
      (congrArg UInt64.toNat (Classical.not_not.mp h_else_4)).trans (by decide)
    obtain ⟨htk, hrem⟩ :=
      take_reader_rest (s := r_data) (n := 11) (by assumption) (by assumption) (by assumption)
        (by omega)
    have hbe_rd : ∀ {s : Slice UInt8} {u : Window 0 s.toList.length} {v : Window u.lo u.hi}
        {w1 : Window r.lo r.hi} {k : UInt64},
        be4 (Window.rest s u) = some (k.toNat, Window.rest s v) →
        k.toNat = 11 → s.toList = r_data.toList → u.lo = r.lo ∧ u.hi = r.hi →
        w1.lo = v.lo ∧ w1.hi = v.hi →
        be4 (Window.rest r_data r) = some (11, Window.rest r_data w1) := by
      intro s u v w1 k h hk hs ⟨hlu, hhu⟩ ⟨hl, hh⟩
      simp only [Window.rest, hs, hlu, hhu, hl, hh, hk] at h ⊢
      exact h
    have hbe11 := hbe_rd hbe h11 (by assumption) (by assumption) (by assumption)
    have hlp : lengthPrefixed maxCipherNameLen _ = some (_, _) :=
      (lengthPrefixed_eq_some _ _ _ _).mpr
        ⟨11, _, hbe11, by decide,
          by have := congrArg List.length (by assumption : _ = r_data.toList)
             simp only [List.length_take, List.length_drop]; omega,
          htk, hrem⟩
    have heq_alg : ∀ {s : Slice UInt8} {u : Window 0 s.toList.length}
        {v : Window 0 r_data.toList.length} {lit : Slice UInt8} {b : Bool},
        b = decide (Window.rest s u = lit.toList) → ¬(!b) = true →
        u.lo = v.lo ∧ u.hi = v.hi → lit.toList = ed25519AlgBytes →
        List.take (v.hi - v.lo) (List.drop v.lo s.toList) = ed25519AlgBytes := by
      intro s u v lit b hb hnt ⟨hl, hh⟩ hlit
      simp only [Window.rest, hl, hh, hlit] at hb
      cases b with
      | false => exact absurd rfl hnt
      | true => exact of_decide_eq_true hb.symm
    have halg_eq := heq_alg h_readerEq.1 (by assumption) (by assumption) (by assumption)
    rw [decodeEd25519PubBlob, within]
    cases h : ed25519PubBlobP (Window.rest r_data r) with
    | none => rfl
    | some p =>
      simp only [ed25519PubBlobP, ed25519PubKeyLen, parser_bind, parser_seqRight, parser_pure, bindP,
      seqRightP, hlp, halg_eq,
        beq_self_eq_true, guardP_true, pureP_eq] at h
      cases hlp2 : lengthPrefixed 32 _ with
      | none =>
        rw [hlp2] at h
        cases h
      | some q =>
        rw [hlp2] at h
        obtain ⟨n, _, hbe2', _, hl, hq, htl⟩ := (lengthPrefixed_eq_some _ _ _ _).mp hlp2
        have hbe2_eq : ∀ {s : Slice UInt8} {lo1 hi1 lo2 hi2 lo3 hi3 lo4 hi4 : Nat}
            {u : Window lo1 hi1} {v : Window lo2 hi2}
            {w0 : Window lo3 hi3} {w1 : Window lo4 hi4} {k : UInt64},
            be4 (Window.rest s u) = some (k.toNat, Window.rest s v) →
            s.toList = r_data.toList → u.lo = w0.lo ∧ u.hi = w0.hi →
            v.lo = w1.lo ∧ v.hi = w1.hi →
            be4 (Window.rest r_data w0) = some (k.toNat, Window.rest r_data w1) := by
          intro s lo1 hi1 lo2 hi2 lo3 hi3 lo4 hi4 u v w0 w1 k h0 hs ⟨hl1, hh1⟩ ⟨hl2, hh2⟩
          simp only [Window.rest, hs, hl1, hh1, hl2, hh2] at h0 ⊢
          exact h0
        have hbe2r := hbe2_eq hbe2 (by assumption) (by assumption) (w1 := _)
          ⟨rfl, rfl⟩
        rw [hbe2r] at hbe2'
        injection hbe2' with hpair
        have hn : n = 32 := by
          have := congrArg Prod.fst hpair
          omega
        subst hn
        rcases q with ⟨q1, q2⟩
        dsimp only at hq
        rw [hq] at h
        dsimp only at h
        simp only [List.length_take, Nat.min_eq_left hl, decide_true, guardP_true,
          Option.some.injEq] at h
        have hp2 : p.2 = q2 := by rw [← h]
        have hweq := (congrArg Prod.snd hpair).symm
        dsimp only at hweq
        have hp2_ne : p.2 ≠ [] := by
          intro hnil
          rw [hp2] at hnil
          have := congrArg List.length htl
          rw [hweq] at hl this
          simp only [hnil, List.length_nil, List.length_drop, Window.rest, List.length_take]
            at hl this
          have := r.inside
          have := w.inside
          omega
        rcases p with ⟨p1, p2⟩
        cases p2 with
        | nil => exact absurd rfl hp2_ne
        | cons _ _ => rfl
  case post.ok.else.else.else.ok.else.else.err =>
    have hcp := h_copyToSlice.1.2 h_err
    have hlen_pk : _ = pkOut.toList.length :=
      congrArg List.length (by assumption : _ = pkOut.toList)
    omega
  case post.ok.else.else.else.ok.else.else.ok =>
    obtain ⟨hbe, _⟩ := h_readBE4.1.1 _ h_ok
    obtain ⟨hbe2, _⟩ := h_readBE4_2.1.1 _ h_ok_2
    obtain ⟨hn_cp, _hle_cp, htake_cp, hrem_cp⟩ := h_copyToSlice.1.1 _ h_ok_3
    have h11 : _ = 11 :=
      (congrArg UInt64.toNat (Classical.not_not.mp h_else)).trans (by decide)
    have h32 : _ = 32 :=
      (congrArg UInt64.toNat (Classical.not_not.mp h_else_4)).trans (by decide)
    obtain ⟨htk, hrem⟩ :=
      take_reader_rest (s := r_data) (n := 11) (by assumption) (by assumption) (by assumption)
        (by omega)
    have hbe_rd : ∀ {s : Slice UInt8} {u : Window 0 s.toList.length} {v : Window u.lo u.hi}
        {w1 : Window r.lo r.hi} {k : UInt64},
        be4 (Window.rest s u) = some (k.toNat, Window.rest s v) →
        k.toNat = 11 → s.toList = r_data.toList → u.lo = r.lo ∧ u.hi = r.hi →
        w1.lo = v.lo ∧ w1.hi = v.hi →
        be4 (Window.rest r_data r) = some (11, Window.rest r_data w1) := by
      intro s u v w1 k h hk hs ⟨hlu, hhu⟩ ⟨hl, hh⟩
      simp only [Window.rest, hs, hlu, hhu, hl, hh, hk] at h ⊢
      exact h
    have hbe11 := hbe_rd hbe h11 (by assumption) (by assumption) (by assumption)
    have hlp : lengthPrefixed maxCipherNameLen _ = some (_, _) :=
      (lengthPrefixed_eq_some _ _ _ _).mpr
        ⟨11, _, hbe11, by decide,
          by have := congrArg List.length (by assumption : _ = r_data.toList)
             simp only [List.length_take, List.length_drop]; omega,
          htk, hrem⟩
    have hlp2_of : ∀ {s1 s2 s3 s4 : Slice UInt8}
        {a1 b1 a2 b2 a3 b3 a5 b5 a6 b6 : Nat}
        {u : Window a1 b1} {v : Window a2 b2}
        {w0 : Window a3 b3} {w1 : Window r.lo r.hi}
        {w2 : Window a5 b5} {w3 : Window a6 b6}
        {k : UInt64} {n : Nat} {bv : Vector UInt8 s4.toList.length}
        {ov : Vector UInt8 s3.toList.length},
        be4 (Window.rest s1 u) = some (k.toNat, Window.rest s1 v) →
        k.toNat = 32 → s1.toList = r_data.toList →
        s2.toList = r_data.toList →
        u.lo = w0.lo ∧ u.hi = w0.hi →
        w1.lo = v.lo ∧ w1.hi = v.hi →
        w2.lo = w1.lo ∧ w2.hi = w1.hi →
        ¬w1.hi - w1.lo ≠ 32 →
        n = w2.hi - w2.lo →
        List.take n bv.toList = Window.rest s2 w2 →
        ov.toList = bv.toList →
        Window.rest s2 w3 = [] →
        lengthPrefixed 32 (Window.rest r_data w0) = some (ov.toList.take 32, []) ∧
          (ov.toList.take 32).length = 32 := by
      intro s1 s2 s3 s4 a1 b1 a2 b2 a3 b3 a5 b5 a6 b6 u v w0 w1 w2 w3 k n bv ov
        hb hk hs1 hs2 ⟨hu1, hu2⟩ ⟨hv1, hv2⟩ ⟨hw1, hw2⟩ h32n hn htk ho _
      have _hw1_len : w1.hi - w1.lo = 32 := Classical.not_not.mp h32n
      have hn32 : n = 32 := by omega
      have hbr : be4 (Window.rest r_data w0) = some (32, Window.rest r_data w1) := by
        simp only [Window.rest, hs1, hu1, hu2, hv1, hv2, hk] at hb ⊢
        exact hb
      have hrest_eq : Window.rest s2 w2 = Window.rest r_data w1 := by
        simp only [Window.rest, hs2, hw1, hw2]
      have hrl : (Window.rest r_data w1).length = 32 := by
        have := w1.inside
        have := r.inside
        simp only [Window.rest, List.length_take, List.length_drop]
        omega
      have htk' : ov.toList.take 32 = (Window.rest r_data w1).take 32 := by
        rw [ho, ← hn32, htk, hrest_eq, List.take_of_length_le (by omega)]
      refine ⟨(lengthPrefixed_eq_some _ _ _ _).mpr
        ⟨32, _, hbr, Nat.le_refl _, by omega, htk',
          (List.drop_eq_nil_of_le (by omega : (Window.rest r_data w1).length ≤ 32)).symm⟩, ?_⟩
      rw [htk', List.length_take]
      omega
    obtain ⟨hlp2, htk32⟩ := hlp2_of hbe2 h32 (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption)
      hn_cp htake_cp (by assumption) hrem_cp
    have hrem_out : ∀ {s : Slice UInt8} {a1 b1 a2 b2 : Nat} {u : Window a1 b1} {v : Window a2 b2},
        Window.rest s u = [] → s.toList = r_data.toList → v.lo = u.lo ∧ v.hi = u.hi →
        Window.rest r_data v = [] := by
      intro s a1 b1 a2 b2 u v h hs ⟨hl, hh⟩
      simp only [Window.rest, hs, hl, hh] at h ⊢
      exact h
    refine ⟨fun _ => ⟨?_, hrem_out hrem_cp (by assumption) (by assumption)⟩,
      fun h => by cases h⟩
    rw [decodeEd25519PubBlob, within_some]
    have heq_alg : ∀ {s : Slice UInt8} {u : Window 0 s.toList.length}
        {v : Window 0 r_data.toList.length} {lit : Slice UInt8} {b : Bool},
        b = decide (Window.rest s u = lit.toList) → ¬(!b) = true →
        u.lo = v.lo ∧ u.hi = v.hi → lit.toList = ed25519AlgBytes →
        List.take (v.hi - v.lo) (List.drop v.lo s.toList) = ed25519AlgBytes := by
      intro s u v lit b hb hnt ⟨hl, hh⟩ hlit
      simp only [Window.rest, hl, hh, hlit] at hb
      cases b with
      | false => exact absurd rfl hnt
      | true => exact of_decide_eq_true hb.symm
    have halg_eq := heq_alg h_readerEq.1 (by assumption) (by assumption) (by assumption)
    simp only [ed25519PubBlobP, ed25519PubKeyLen, parser_bind, parser_seqRight, parser_pure, bindP,
      seqRightP, hlp, halg_eq,
      beq_self_eq_true, guardP_true, pureP_eq, hlp2, htk32, decide_true]

-- Encode a simple `ssh-ed25519 <base64>` `authorized_keys` line using `Base64.encodeBase64`.
public mp def encodeAuthLineSimpleExec (w : &mut Writer UInt8) (pk : &[UInt8]) requires
    pk.len = ed25519PubKeyLen ∧ w.pos + 80 ≤ w.end ensures
    w'.bytes = w.bytes ++ encodeAuthLine ⟨none, pk.toList, []⟩ ∧
      w'.pos = w.pos + 80 ∧ w'.end = w.end : Unit := do
  let mut blobBuf : Arr UInt8 51 := .replicate _ 0
  let mut bw := blobBuf.writer
  encodeEd25519PubBlobExec (&mut bw) pk
  let mut br := blobBuf.reader
  writeBytes (&mut w) (&"ssh-ed25519")
  writeU8 (&mut w) ' '
  Base64.encodeBase64 (&mut br) (&mut w)

mp prove encodeAuthLineSimpleExec by
  mp_vcgen
  all_goals
    simp only [encodeAuthLineSimpleExec.Pre, encodeAuthLineSimpleExec.Post,
      encodeEd25519PubBlobExec.Pre, encodeEd25519PubBlobExec.Post, writeBytes.Pre, writeBytes.Post,
      writeU8.Pre, writeU8.Post, Base64.encodeBase64.Pre, Base64.encodeBase64.Post,
      Window.pos, Window.end, Window.len, Window.start_lo, Window.start_hi, Slice.len,
      Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList,
      Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self,
      ↓reduceIte, sizeMax_eq] at *
  all_goals
    try simp_all only [Vector.length_toList, and_self, true_and]
  all_goals
    try
      first
      | exact trivial
      | decide
      | exact Nat.le_refl _
      | (have hw_bd : w_data.toList.length ≤ 4294967295 := w_data.bounded
         have hwin : ∀ {a b : Nat} (u : Window a b),
           a ≤ u.lo ∧ u.lo ≤ u.hi ∧ u.hi ≤ b :=
           fun u => ⟨u.inside.1, u.inside.2.1, u.inside.2.2.1⟩
         try have := hwin (by assumption : Window 0 51)
         try have := hwin (by assumption : Window 0 w_data.toList.length)
         try have := hwin (by assumption : Window w_data.toList.length w_data.toList.length)
         try have := congrArg List.length (by assumption : _ = w_data.toList)
         try have := congrArg List.length (by assumption : _ = pk.toList)
         first
         | exact ⟨by omega, by omega, by omega, by omega⟩
         | exact ⟨Nat.le_refl _, by omega⟩
         | omega)
      | exact ⟨Nat.zero_le _, (Window.inside _).2.1,
          Nat.le_trans (Window.inside _).2.2.1 (by omega), by decide⟩
  case post =>
    have hblob := h_encodeEd25519PubBlobExec.1.1
    rw [h_encodeEd25519PubBlobExec.1.2.1] at hblob
    have hsp : [UInt8.ofNat (UInt8.toNat 32)] = [32] := rfl
    rw [← h_encodeBase64.1.2.1, h_encodeBase64.1.1,
      ← h_writeU8.1.2.1, h_writeU8.1.1,
      ← h_writeBytes.1.2.1, h_writeBytes.1.1]
    simp_all only [Window.rest, written, List.drop_zero, List.take_zero, List.nil_append,
      Nat.zero_add, Nat.sub_zero, encodeAuthLine, ed25519AlgBytes, List.append_assoc,
      List.append_nil, Vector.toList_mk, List.isEmpty_nil, ↓reduceIte, and_self,
      show UInt8.ofNat ' '.toNat = 32 from by decide]

private theorem takeLine_eq_stripTrailingEol {maxLen : Nat} {bs trimmed : List UInt8}
    (h : takeLine maxLen bs = some (trimmed, [])) :
    bs.length ≤ maxLen ∧ trimmed = stripTrailingEol bs := by
  simp only [takeLine] at h
  split at h
  · rename_i hlen
    refine ⟨hlen, ?_⟩
    split at h
    · rename_i hlf
      cases hbr : bs.reverse with
      | nil =>
        have : bs = [] := by
          have := congrArg List.reverse hbr
          simpa using this
        subst this
        simp at hlf
      | cons last rev =>
        have hinit : bs = rev.reverse ++ [last] := by
          have := congrArg List.reverse hbr
          simpa using this
        generalize rev.reverse = init at hinit
        subst hinit
        have hlast : last = 0x0a := by
          have := hlf.2
          simp at this
          exact this
        subst hlast
        split at h
        · rename_i hcr
          cases h
          cases hrev : init.reverse with
          | nil =>
            simp at hrev
            subst hrev
            simp at hcr
          | cons x xs =>
            have hinit_eq : init = xs.reverse ++ [x] := by
              have := congrArg List.reverse hrev
              simpa using this
            have hx : x = 0x0d := by
              have := hcr.2
              rw [hinit_eq] at this
              simp only [List.append_assoc, List.singleton_append, List.length_append,
                List.length_cons, List.length_nil] at this
              have hidx : xs.reverse.length + 2 - 2 = xs.reverse.length := by omega
              rw [hidx, List.getElem?_append_right (Nat.le_refl _)] at this
              simpa using this
            subst hx
            rw [hinit_eq]
            simp [stripTrailingEol, List.reverse_append, show (0x0a : UInt8) = '\n' by decide,
              show (0x0d : UInt8) = '\r' by decide]
        · rename_i hnocr
          cases h
          cases hrev : init.reverse with
          | nil =>
            have hi : init = [] := by
              have := congrArg List.reverse hrev
              simpa using this
            subst hi
            simp [stripTrailingEol, show (0x0a : UInt8) = '\n' by decide]
          | cons x xs =>
            have hinit_eq : init = xs.reverse ++ [x] := by
              have := congrArg List.reverse hrev
              simpa using this
            have hne_cr : x ≠ 0x0d := by
              intro hx
              apply hnocr
              refine ⟨by rw [hinit_eq]; simp, ?_⟩
              rw [hinit_eq, hx]
              simp only [List.append_assoc, List.singleton_append, List.length_append,
                List.length_cons, List.length_nil]
              have hidx : xs.reverse.length + 2 - 2 = xs.reverse.length := by omega
              rw [hidx, List.getElem?_append_right (Nat.le_refl _)]
              simp
            rw [hinit_eq]
            simp [stripTrailingEol, List.reverse_append, hne_cr,
              show (0x0a : UInt8) = '\n' by decide, show (0x0d : UInt8) = '\r' by decide]
            have : (xs.reverse ++ [x, 10]).take (xs.length + 1) =
                ((xs.reverse ++ [x]) ++ [10]).take (xs.reverse ++ [x]).length := by
              simp
            rw [this, List.take_left]
    · cases h
  · cases h

private theorem b64Val_safe {c : UInt8} {v : Nat} (h : Base64.b64Val c = some v) :
    c ≠ ' ' ∧ c ≠ '\t' ∧ c ≠ '"' ∧ c ≠ '\\' ∧ c ≠ '\r' ∧ c ≠ '\n' := by
  have hv := Base64.b64Val_lt h
  have : ∀ x : UInt8, Base64.b64Val x ≠ none →
      x ≠ ' ' ∧ x ≠ '\t' ∧ x ≠ '"' ∧ x ≠ '\\' ∧ x ≠ '\r' ∧ x ≠ '\n' := by
    intro x hx
    have hcases : x = ' ' ∨ x = '\t' ∨ x = '"' ∨ x = '\\' ∨ x = '\r' ∨ x = '\n' ∨
        (x ≠ ' ' ∧ x ≠ '\t' ∧ x ≠ '"' ∧ x ≠ '\\' ∧ x ≠ '\r' ∧ x ≠ '\n') := by
      by_cases h1 : x = ' '
      · exact Or.inl h1
      · by_cases h2 : x = '\t'
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : x = '"'
          · exact Or.inr (Or.inr (Or.inl h3))
          · by_cases h4 : x = '\\'
            · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
            · by_cases h5 : x = '\r'
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
              · by_cases h6 : x = '\n'
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr
                    (Or.inr (Or.inr ⟨h1, h2, h3, h4, h5, h6⟩)))))
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | ok
    · exact absurd (by decide : Base64.b64Val ' ' = none) hx
    · exact absurd (by decide : Base64.b64Val '\t' = none) hx
    · exact absurd (by decide : Base64.b64Val '"' = none) hx
    · exact absurd (by decide : Base64.b64Val '\\' = none) hx
    · exact absurd (by decide : Base64.b64Val '\r' = none) hx
    · exact absurd (by decide : Base64.b64Val '\n' = none) hx
    · exact ok
  exact this c (by simp [h])

private theorem decode_safe {cs bs : List UInt8} (h : Base64.decode cs = some bs) :
    ∀ c ∈ cs,
      c ≠ ' ' ∧ c ≠ '\t' ∧ c ≠ '"' ∧ c ≠ '\\' ∧ c ≠ '\r' ∧ c ≠ '\n' := by
  have hpad : Base64.padByte ≠ ' ' ∧ Base64.padByte ≠ '\t' ∧ Base64.padByte ≠ '"' ∧
      Base64.padByte ≠ '\\' ∧ Base64.padByte ≠ '\r' ∧ Base64.padByte ≠ '\n' := by decide
  match cs with
  | [] =>
    intro c hc
    cases hc
  | [c0, c1, c2, c3] =>
    simp only [Base64.decode, Base64.decodeFinalQuad] at h
    split at h
    · rename_i h01
      have ⟨hc2, hc3⟩ : c2 = Base64.padByte ∧ c3 = Base64.padByte := by
        simpa [Bool.and_eq_true, beq_iff_eq] using h01
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨u0, hu0, u1, hu1, _⟩ := h
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact b64Val_safe hu0
      · exact b64Val_safe hu1
      · rw [hc2]
        exact hpad
      · rw [hc3]
        exact hpad
    · split at h
      · rename_i h1
        have hc3 : c3 = Base64.padByte := by
          simpa [beq_iff_eq] using h1
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨u0, hu0, u1, hu1, u2, hu2, _⟩ := h
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl
        · exact b64Val_safe hu0
        · exact b64Val_safe hu1
        · exact b64Val_safe hu2
        · rw [hc3]
          exact hpad
      · simp only [Base64.decodeQuad, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨u0, hu0, u1, hu1, u2, hu2, u3, hu3, _⟩ := h
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl
        · exact b64Val_safe hu0
        · exact b64Val_safe hu1
        · exact b64Val_safe hu2
        · exact b64Val_safe hu3
  | c0 :: c1 :: c2 :: c3 :: d :: rest =>
    simp only [Base64.decode, Base64.decodeQuad, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, ⟨u0, hu0, u1, hu1, u2, hu2, u3, hu3, _⟩, _, htl, _⟩ := h
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | rfl | hmem
    · exact b64Val_safe hu0
    · exact b64Val_safe hu1
    · exact b64Val_safe hu2
    · exact b64Val_safe hu3
    · exact decode_safe htl c (by simp [hmem])
  | [_] | [_, _] | [_, _, _] => simp [Base64.decode] at h

private theorem not_any_cr_lf_of_findByte {xs : List UInt8}
    (h1 : (xs.takeWhile (· != ('\n' : UInt8))).length = xs.length)
    (h2 : (xs.takeWhile (· != ('\r' : UInt8))).length = xs.length) :
    xs.any (fun c => c == '\r' || c == '\n') = false := by
  have hall : ∀ (b : UInt8) (ys : List UInt8),
      (ys.takeWhile (· != b)).length = ys.length → ∀ c ∈ ys, c ≠ b := by
    intro b ys
    induction ys with
    | nil =>
      intro _ c hc
      cases hc
    | cons x ys ih =>
      intro h
      rw [List.takeWhile_cons] at h
      split at h
      · rename_i hx
        have hne : x ≠ b := bne_iff_ne.mp hx
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        have ht := ih h
        intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hmem
        · exact hne
        · exact ht c hmem
      · simp at h
  have hn := hall '\n' xs h1
  have hr := hall '\r' xs h2
  rw [List.any_eq_false]
  intro c hc
  simp only [Bool.or_eq_true, beq_iff_eq, not_or]
  exact ⟨hr c hc, hn c hc⟩

private theorem decodeAuthLine_of_ed25519_parts {line trimmed b64 blob pk cmt : List UInt8}
    (hlen : line.length ≤ maxAuthLineLen)
    (htrim : trimmed = stripTrailingEol line)
    (heq : trimmed = ed25519AlgBytes ++ (' ' : UInt8) :: (b64 ++
      if cmt.isEmpty then [] else (' ' : UInt8) :: cmt))
    (hb64Len : b64.length = ed25519PubB64Len)
    (hb64Dec : Base64.decode b64 = some blob)
    (hblobDec : decodeEd25519PubBlob blob = some pk)
    (hcmtLen : cmt.length ≤ maxAuthCommentLen)
    (hcmtNoSp : ∀ b, cmt.head? = some b → isHorizSpace b = false)
    (hcmtNoEol : cmt.any (fun c => c == '\r' || c == '\n') = false) :
    decodeAuthLine line = some ⟨none, pk, cmt⟩ := by
  have halgSafe : ∀ b ∈ ed25519AlgBytes, b ≠ '\r' ∧ b ≠ '\n' ∧ b ≠ '"' ∧
      isHorizSpace b = false := by decide
  have hb64Safe : ∀ b ∈ b64,
      b ≠ '\r' ∧ b ≠ '\n' ∧ b ≠ '"' ∧ isHorizSpace b = false := by
    intro b hb
    have ⟨h1, h2, h3, _, h5, h6⟩ := decode_safe hb64Dec b hb
    exact ⟨h5, h6, h3, by
      simp only [isHorizSpace, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨h1, h2⟩⟩
  have halgNe : ed25519AlgBytes.isEmpty = false := by decide
  have hb64Ne : b64.isEmpty = false := by
    cases b64 with
    | nil => simp [ed25519PubB64Len] at hb64Len
    | cons _ _ => rfl
  have hlead : skipSpaces trimmed = trimmed := by
    rw [heq]
    apply skipSpaces_of_not_space
    intro b hb
    have halg : ed25519AlgBytes = ('s' : UInt8) :: (#b"sh-ed25519").toList := by decide
    rw [halg] at hb
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hb
    subst hb
    decide
  have hscan1 : scanToken trimmed =
      some (ed25519AlgBytes, (' ' : UInt8) :: (b64 ++
        if cmt.isEmpty then [] else (' ' : UInt8) :: cmt)) := by
    rw [heq]
    simp only [scanToken,
      scanTokenAux_plain [] ed25519AlgBytes _ halgSafe (Or.inr ⟨' ', _, rfl, by decide⟩),
      Option.bind_eq_bind, Option.bind_some, List.reverse_nil, List.nil_append, halgNe]
    rfl
  have hscan2 : scanToken (b64 ++ if cmt.isEmpty then [] else (' ' : UInt8) :: cmt) =
      some (b64, if cmt.isEmpty then [] else (' ' : UInt8) :: cmt) := by
    have hrest : (if cmt.isEmpty then [] else (' ' : UInt8) :: cmt) = [] ∨
        ∃ b tl, (if cmt.isEmpty then [] else (' ' : UInt8) :: cmt) = b :: tl ∧
          isHorizSpace b = true := by
      cases hc : cmt.isEmpty
      · exact Or.inr ⟨' ', cmt, by simp, by decide⟩
      · exact Or.inl (by simp)
    simp only [scanToken, scanTokenAux_plain [] b64 _ hb64Safe hrest,
      Option.bind_eq_bind, Option.bind_some, List.reverse_nil, List.nil_append, hb64Ne]
    rfl
  rw [decodeAuthLine, ite_eq_right (by omega), ← htrim, hlead]
  have htrim_head : ∃ tl, trimmed = ('s' : UInt8) :: tl := by
    rw [heq]
    have halg : ed25519AlgBytes = ('s' : UInt8) :: (#b"sh-ed25519").toList := by decide
    rw [halg]
    exact ⟨_, rfl⟩
  obtain ⟨tl, htl⟩ := htrim_head
  rw [htl] at hscan1 ⊢
  change (scanToken (('s' : UInt8) :: tl) >>= fun x =>
    if x.1 = ed25519AlgBytes then decodeAuthKeyAndComment none x.2
    else _) = _
  rw [hscan1]
  simp only [Option.bind_eq_bind, Option.bind_some, ↓reduceIte, decodeAuthKeyAndComment,
    show isHorizSpace (' ' : UInt8) = true by decide, Bool.not_true, Bool.false_eq_true,
    skipSpaces]
  have hb64_head : skipSpaces (b64 ++ if cmt.isEmpty then [] else (' ' : UInt8) :: cmt) =
      b64 ++ if cmt.isEmpty then [] else (' ' : UInt8) :: cmt := by
    apply skipSpaces_of_not_space
    intro b hb
    cases hb64 : b64 with
    | nil => simp [hb64, ed25519PubB64Len] at hb64Len
    | cons x xs =>
      rw [hb64] at hb
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hb
      subst hb
      exact (hb64Safe x (by simp [hb64])).2.2.2
  rw [hb64_head, hscan2]
  simp only [Option.bind_some, hb64Len, ne_eq, not_true_eq_false, ↓reduceIte, hb64Dec, hblobDec]
  have hcmt_skip : skipSpaces (if cmt.isEmpty then [] else (' ' : UInt8) :: cmt) = cmt := by
    cases hc : cmt.isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte, skipSpaces,
        show isHorizSpace (' ' : UInt8) = true by decide]
      exact skipSpaces_of_not_space cmt hcmtNoSp
    · simp only [↓reduceIte, skipSpaces]
      exact (List.isEmpty_iff.mp hc).symm
  rw [hcmt_skip]
  simp only [show ¬cmt.length > maxAuthCommentLen by omega, ↓reduceIte, hcmtNoEol,
    Bool.false_eq_true]

private theorem window_bounds_gen {a b : Nat} (u : Window a b) :
    a ≤ u.lo ∧ u.lo ≤ u.hi ∧ u.hi ≤ b :=
  ⟨u.inside.1, u.inside.2.1, u.inside.2.2.1⟩

private theorem take_reader_bounds_gen {α : Type} {s x : Slice α} {lo hi n : Nat}
    (r : Window 0 s.toList.length) (w : Window r.lo r.hi) (hn : n ≤ w.hi - w.lo)
    (ht :
      if w.lo = 0 ∧ w.lo + n - w.lo = s.toList.length then x.toList = s.toList
      else x.toList = (s.toList.drop w.lo).take (w.lo + n - w.lo))
    (hlo : lo = 0) (hhi : hi = w.lo + n - w.lo) :
    0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ x.toList.length ∧ x.toList.length ≤ 4294967295 :=
  take_reader_bounds r w hn ht hlo hhi

private mp def validateAuthComment (r : &mut Reader UInt8) ensures
    (result = ok () →
        r.bytes.length ≤ maxAuthCommentLen ∧
          (∀ b, r.bytes.head? = some b → isHorizSpace b = false) ∧
          r.bytes.any (fun c => c == '\r' || c == '\n') = false ∧ r'.bytes = r.bytes) ∧
      (result = err () → True) : Result Unit Unit := do
  if r.len > maxAuthCommentLen then
    return err ()
  if r.len > 0 then
    if r[0] == ' ' || r[0] == '\t' then
      return err ()
  if findByte (&mut r) '\n' < r.len then
    return err ()
  if findByte (&mut r) '\r' < r.len then
    return err ()
  return ok ()

mp prove validateAuthComment by
  mp_vcgen
  all_goals
    simp only [validateAuthComment.Pre, validateAuthComment.Post, findByte.Pre, findByte.Post,
      Window.len, Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector,
      Window.rest_length_of_slice, Nat.zero_add, Nat.add_zero, and_self, ↓reduceIte,
      sizeMax_eq, decide_eq_true_eq, beq_iff_eq] at *
  all_goals
    try
      have h_err_close : ∀ {p : Prop}, ((err () : Result Unit Unit) = ok () → p) ∧
          ((err () : Result Unit Unit) = err () → True) :=
        ⟨(fun h => nomatch h), (fun _ => trivial)⟩
      have h_err_post : ∀ {p : Prop}, ((err () : Result Unit Unit) = ok () → p) ∧
          (True → True) :=
        ⟨(fun h => nomatch h), (fun _ => trivial)⟩
      first
      | exact trivial
      | exact h_err_close
      | exact h_err_post
      | exact h_err_close.1
      | exact slice_le_max _
      | exact window_bounds_eq _ (by assumption)
      | exact window_sub_bounds _ _
      | exact r.inside.2.1
      | omega
  all_goals
    try
      have h_b : ∀ {a b : Nat} (u : Window a b), a ≤ u.lo ∧ u.lo ≤ u.hi ∧ u.hi ≤ b :=
        fun u => ⟨u.inside.1, u.inside.2.1, u.inside.2.2.1⟩
      try (have := h_b (by assumption : Window 0 r_data.toList.length))
      try (have := h_b (by assumption : Window r.lo r.hi))
      have hlen : ∀ {s : Slice UInt8}, s.toList = r_data.toList →
          s.toList.length = r_data.toList.length := fun h => congrArg List.length h
      try have := hlen (by assumption : _ = r_data.toList)
      first
      | exact window_bounds_eq _ (by assumption)
      | (have _h0 : r.lo ≤ r.hi ∧ r.hi ≤ r_data.toList.length :=
           ⟨r.inside.2.1, r.inside.2.2.1⟩
         exact ⟨by omega, by omega, by omega, by omega⟩)
  all_goals
    try (exfalso; exact (by assumption : ¬True) trivial)
  mp_case obligation =>
    exfalso
    have h1 := slice_le_max r_data
    have h2 := r.inside
    have hbd : Scalar.bound Nat = 4294967296 := by decide
    have hsm : sizeMax = 4294967295 := sizeMax_eq
    have hnat : ∀ x : Nat, Scalar.toNat x = x := fun _ => rfl
    have h_in : ∀ {a b : Nat} (u : Window a b), a ≤ u.lo ∧ u.lo ≤ u.hi ∧ u.hi ≤ b :=
      fun u => ⟨u.inside.1, u.inside.2.1, u.inside.2.2.1⟩
    have h_s : ∀ {a b : Nat} {v : Window a b} {u : Window v.lo v.hi},
        u = v.start → u.lo = v.lo ∧ u.hi = v.hi ∧ v.lo ≤ v.hi :=
      fun {_ _ v _} h => by subst h; exact ⟨rfl, rfl, v.inside.2.1⟩
    have h_not_le : ∀ {a b : Nat} (u : Window a b),
        ¬Scalar.toNat u.lo ≤ Scalar.toNat u.hi → False :=
      fun u h => h u.inside.2.1
    first
    | exact h_not_le _ (by assumption)
    | exact absurd (of_decide_eq_true (by assumption)) (by assumption)
    | (try have := h_s h_findByte.2.2
       try have := h_s h_findByte_2.2.2
       try have := h_in (by assumption : Window 0 _)
       try have := h_in (by assumption : Window r.lo r.hi)
       try rw [hsm] at h1
       try rw [hsm] at h2
       try omega)
  all_goals
    try
      have h_m := slice_le_max r_data
      have h_in_all : ∀ {a b : Nat} (u : Window a b),
        a ≤ u.lo ∧ u.lo ≤ u.hi ∧ u.hi ≤ b :=
        fun u => ⟨u.inside.1, u.inside.2.1, u.inside.2.2.1⟩
      have h0 := r.inside
      have hlen_s : ∀ {s : Slice UInt8}, s.toList = r_data.toList →
          s.toList.length = r_data.toList.length := fun h => congrArg List.length h
      try have := hlen_s (by assumption : _ = r_data.toList)
      try have := h_in_all (by assumption : Window r.lo r.hi)
      try (have h_s1 : ∀ {a b : Nat} {v : Window a b} {u : Window v.lo v.hi},
               u = v.start → u.lo = v.lo ∧ u.hi = v.hi ∧ v.lo ≤ v.hi :=
             fun {_ _ v _} h => by subst h; exact ⟨rfl, rfl, v.inside.2.1⟩
           have := h_s1 h_findByte.2.2)
      try (have h_s2 : ∀ {a b : Nat} {v : Window a b} {u : Window v.lo v.hi},
               u = v.start → u.lo = v.lo ∧ u.hi = v.hi ∧ v.lo ≤ v.hi :=
             fun {_ _ v _} h => by subst h; exact ⟨rfl, rfl, v.inside.2.1⟩
           have := h_s2 h_findByte_2.2.2)
      exact ⟨by omega, by omega, by omega, by omega⟩
  all_goals
    have hrest_eq : ∀ {s : Slice UInt8} {a b c d : Nat} {u : Window a b} {v : Window c d},
        s.toList = r_data.toList → u.lo = v.lo ∧ u.hi = v.hi →
        Window.rest s u = Window.rest r_data v := fun hs ⟨hl, hh⟩ => by
      simp only [Window.rest, hs, hl, hh]
    have hle128 : r.hi - r.lo ≤ 128 := by
      first
      | omega
      | exact Nat.not_lt.mp (fun h => h_else (decide_eq_true h))
    have hnoEol : (Window.rest r_data r).any (fun c => c == '\r' || c == '\n') = false := by
      have hf1 := h_findByte.2.1
      have hf1_le := h_findByte.1
      have hf2 := h_findByte_2.2.1
      have hf2_le := h_findByte_2.1
      have hb1 := h_findByte.2.2
      have hb2 := h_findByte_2.2.2
      have h10 : UInt8.ofNat (UInt8.toNat 10) = UInt8.ofNat '\n'.toNat := by decide
      have h13 : UInt8.ofNat (UInt8.toNat 13) = UInt8.ofNat '\r'.toNat := by decide
      rw [hrest_eq (by assumption) (by assumption)] at hf1
      rw [hrest_eq (by assumption) (by assumption)] at hf2
      rw [h10] at hf1
      rw [h13] at hf2
      have hlen : (Window.rest r_data r).length = r.hi - r.lo :=
        Window.rest_length_of_slice r_data r
      have h_s : ∀ {a b : Nat} {v : Window a b} {u : Window v.lo v.hi},
          u = v.start → u.lo = v.lo ∧ u.hi = v.hi :=
        fun {_ _ _ _} h => by subst h; exact ⟨rfl, rfl⟩
      have := h_s hb1
      have := h_s hb2
      have h1 : ((Window.rest r_data r).takeWhile (· != ('\n' : UInt8))).length =
          (Window.rest r_data r).length := by
        rw [← hf1, hlen]
        omega
      have h2 : ((Window.rest r_data r).takeWhile (· != ('\r' : UInt8))).length =
          (Window.rest r_data r).length := by
        have h_w_eq : ∀ {a b c d : Nat} {u : Window a b} {v : Window c d},
            u.lo = v.lo ∧ u.hi = v.hi → Window.rest r_data u = Window.rest r_data v :=
          fun ⟨hl, hh⟩ => by rw [Window.rest, Window.rest, hl, hh]
        repeat rw [h_w_eq (by assumption)] at hf2
        rw [← hf2, hlen]
        omega
      exact not_any_cr_lf_of_findByte h1 h2
    refine ⟨(fun _ => ⟨hle128, ?_, hnoEol, ?_⟩), (fun _ => trivial)⟩
    · intro b hb
      cases hrl : Window.rest r_data r with
      | nil => simp [hrl] at hb
      | cons hd tl =>
        rw [hrl] at hb
        simp only [List.head?_cons, Option.some.injEq] at hb
        subst hb
        have hpos : 0 < r.hi - r.lo := by
          have := Window.rest_length_of_slice r_data r
          rw [hrl] at this
          simp only [List.length_cons] at this
          omega
        have := r.inside
        have hidx : r.lo < r_data.toList.length := by omega
        have _hvl : r_data.toVector.toList.length = r_data.toList.length := rfl
        have hidx_v : r.lo < r_data.len := by
          simp only [Slice.len]
          have := Vector.length_toList (xs := r_data.toVector)
          omega
        have hhd : r_data.toVector[r.lo]'hidx_v = hd := by
          simp only [Window.rest] at hrl
          have h1 := congrArg List.head? hrl
          rw [List.head?_take, if_neg (by omega), List.head?_drop,
            List.getElem?_eq_getElem hidx] at h1
          simp only [List.head?_cons, Option.some.injEq] at h1
          exact h1
        first
        | omega
        | (exfalso
           have _h0 : 0 < r.hi - r.lo := hpos
           have h0' : r.hi - r.lo ≤ 0 := Nat.not_lt.mp (fun h => h_else_2 (decide_eq_true h))
           omega)
        | (have hne_sp : hd ≠ ' ' := by
             intro heq
             rw [← hhd] at heq
             exact (by assumption : ¬r_data.toVector[r.lo] = 32) (by simpa using heq)
           have hne_tab : hd ≠ '\t' := by
             intro heq
             rw [← hhd] at heq
             exact (by assumption : ¬r_data.toVector[r.lo] = 9) (by simpa using heq)
           simp only [isHorizSpace, Bool.or_eq_false_iff, decide_eq_false_iff_not]
           exact ⟨hne_sp, hne_tab⟩)
    · have hb1 := h_findByte.2.2
      have hb2 := h_findByte_2.2.2
      have h_eq : ∀ {a b : Nat} {v : Window a b} {u : Window v.lo v.hi},
          u = v.start → u.lo = v.lo ∧ u.hi = v.hi := fun h => ⟨by simp [h], by simp [h]⟩
      have := h_eq hb1
      have := h_eq hb2
      have hlo : ∀ {a b : Nat} {u : Window a b}, u.lo = r.lo → u.hi = r.hi →
          Window.rest r_data u = Window.rest r_data r := fun hl hh => by
        simp only [Window.rest, hl, hh]
      exact hlo (by omega) (by omega)

-- Decode the `"ssh-ed25519 <base64>"` tail of an `authorized_keys` line using `findByte`,
-- `takeReader`, `readerEq`, `Base64.decodeBase64`, and `decodeEd25519PubBlobExec`.
private theorem takeWhile_ne_eq_split {xs : List UInt8} {b : UInt8} {n : Nat}
    (hlen : (xs.takeWhile (fun x => x != b)).length = n) (hlt : n < xs.length) :
    xs = xs.take n ++ b :: xs.drop (n + 1) := by
  induction xs generalizing n with
  | nil => simp at hlt
  | cons x xs ih =>
    by_cases hx : x = b
    · subst hx
      have hn : n = 0 := by simpa [List.takeWhile] using hlen.symm
      subst hn
      rfl
    · have hne : (x != b) = true := by simp [hx]
      simp only [List.takeWhile, hne, List.length_cons] at hlen
      cases n with
      | zero => simp at hlen
      | succ m =>
        have hstep := ih (n := m) (by omega) (by simpa using hlt)
        simpa [List.take_succ_cons, List.drop_succ_cons] using congrArg (x :: ·) hstep

private theorem window_rest_advance_one {s : Slice UInt8} {a b c d : Nat}
    {u : Window a b} {v : Window c d}
    (hlo : v.lo = u.lo + 1) (hhi : v.hi = u.hi) (hlt : u.lo < u.hi)
    (hidx : u.lo < s.toList.length) :
    Window.rest s u = s.toList[u.lo] :: Window.rest s v := by
  simp only [Window.rest, hlo, hhi]
  rw [List.drop_eq_getElem_cons hidx]
  have hsub : u.hi - u.lo = (u.hi - (u.lo + 1)) + 1 := by omega
  rw [hsub, List.take_succ_cons]

private theorem window_slice_eq_take {s x : Slice UInt8} {n a b c d : Nat}
    {w' : Window a b} {u : Window c d}
    (ht :
      if w'.lo = 0 ∧ w'.lo + n - w'.lo = s.toList.length then x.toList = s.toList
      else x.toList = List.take (w'.lo + n - w'.lo) (List.drop w'.lo s.toList))
    (hsub : u.lo = 0 ∧ u.hi = w'.lo + n - w'.lo)
    (hn : n ≤ w'.hi - w'.lo) (hb : w'.hi ≤ s.toList.length) :
    Window.rest x u = List.take n (Window.rest s w') := by
  have hw := w'.inside
  have htake : x.toList = List.take n (Window.rest s w') := by
    simp only [Window.rest, List.take_take]
    by_cases hc : w'.lo = 0 ∧ w'.lo + n - w'.lo = s.toList.length
    · rw [ite_eq_left hc] at ht
      simp [ht, hc.1, show w'.hi = s.toList.length by omega,
        show n = s.toList.length by omega]
    · rw [ite_eq_right hc] at ht
      simp [ht, show min n (w'.hi - w'.lo) = n by omega,
        show w'.lo + n - w'.lo = n by omega]
  have hlen : x.toList.length = n := by
    rw [htake, List.length_take, Window.rest, List.length_take, List.length_drop]
    omega
  simp only [Window.rest, hsub.1, hsub.2, List.drop_zero, show w'.lo + n - w'.lo = n by omega]
  rw [List.take_of_length_le (by omega), htake]

private theorem window_rest_eq_pair {s1 s2 : Slice UInt8} {a b c d : Nat}
    {u : Window a b} {v : Window c d}
    (hs : s1.toList = s2.toList) (hl : u.lo = v.lo ∧ u.hi = v.hi) :
    Window.rest s1 u = Window.rest s2 v := by
  simp only [Window.rest, hs, hl.1, hl.2]

private theorem rw_takeLine_rest {s1 s2 : Slice UInt8} {a b c d e f g h : Nat}
    {u : Window a b} {v : Window c d} {u' : Window e f} {v' : Window g h}
    (ht : takeLine 512 (Window.rest s1 u) = some (Window.rest s1 v, []))
    (hs : s1.toList = s2.toList)
    (hu : u.lo = u'.lo ∧ u.hi = u'.hi) (hv : v'.lo = v.lo ∧ v'.hi = v.hi) :
    takeLine 512 (Window.rest s2 u') = some (Window.rest s2 v', []) := by
  simpa only [Window.rest, hs, hu.1, hu.2, hv.1, hv.2] using ht

private theorem rw_findByte_rest {s1 s2 : Slice UInt8} {a b c d n : Nat}
    {u : Window a b} {u' : Window c d}
    (hf : n = (List.takeWhile (fun x => x != UInt8.ofNat (UInt8.toNat 32))
        (Window.rest s1 u)).length)
    (hs : s1.toList = s2.toList) (hu : u.lo = u'.lo ∧ u.hi = u'.hi) :
    n = (List.takeWhile (fun x => x != (32 : UInt8)) (Window.rest s2 u')).length := by
  simpa only [Window.rest, hs, hu.1, hu.2,
    show UInt8.ofNat (UInt8.toNat 32) = (32 : UInt8) by decide] using hf

private theorem rw_readerEq_rest {s1 s2 s3 : Slice UInt8} {a b c d n e f : Nat}
    {u : Window a b} {v : Window c d} {w' : Window e f}
    (hdec : decide (Window.rest s1 u = s2.toList) = true)
    (hu : u.lo = v.lo ∧ u.hi = v.hi)
    (ht :
      if w'.lo = 0 ∧ w'.lo + n - w'.lo = s3.toList.length then s1.toList = s3.toList
      else s1.toList = List.take (w'.lo + n - w'.lo) (List.drop w'.lo s3.toList))
    (hsub : v.lo = 0 ∧ v.hi = w'.lo + n - w'.lo)
    (hn : n ≤ w'.hi - w'.lo) (hb : w'.hi ≤ s3.toList.length) :
    List.take n (Window.rest s3 w') = s2.toList := by
  have heq : Window.rest s1 u = Window.rest s1 v := window_rest_eq_pair rfl hu
  have h1 : Window.rest s1 v = s2.toList := by
    rw [← heq]; exact of_decide_eq_true hdec
  rw [← h1]
  exact (window_slice_eq_take ht hsub hn hb).symm

private theorem rw_b64_rest {s1 s2 : Slice UInt8} {a b c d n e f : Nat}
    {u : Window a b} {v : Window c d} {w' : Window e f} {out : List UInt8}
    (hdec : Base64.decode (Window.rest s1 u) = some out)
    (hu : u.lo = v.lo ∧ u.hi = v.hi)
    (ht :
      if w'.lo = 0 ∧ w'.lo + n - w'.lo = s2.toList.length then s1.toList = s2.toList
      else s1.toList = List.take (w'.lo + n - w'.lo) (List.drop w'.lo s2.toList))
    (hsub : v.lo = 0 ∧ v.hi = w'.lo + n - w'.lo)
    (hn : n ≤ w'.hi - w'.lo) (hb : w'.hi ≤ s2.toList.length) :
    Base64.decode (List.take n (Window.rest s2 w')) = some out := by
  have heq : Window.rest s1 u = Window.rest s1 v := window_rest_eq_pair rfl hu
  rw [heq, window_slice_eq_take ht hsub hn hb] at hdec
  exact hdec

private theorem rw_blob_out {m : Nat} {s1 s2 : Slice UInt8} {v1 : Vector UInt8 51}
    {v2 : Vector UInt8 m} {a b c d : Nat}
    {u : Window a b} {v : Window c d} {out pk : List UInt8}
    (hdec : decodeEd25519PubBlob (Window.rest s1 u) = some pk)
    (hs : s1.toList = v1.toList) (hv : v1.toList = v2.toList)
    (hwb : written v2.toList 51 = written s2.toList 0 ++ out)
    (hlo : u.lo = v.lo ∧ u.hi = v.hi) (hv0 : v.lo = 0 ∧ v.hi = 51) :
    decodeEd25519PubBlob out = some pk := by
  have hv_len : v2.toList.length = 51 := by rw [← hv]; simp only [Vector.length_toList]
  have h1 : written v2.toList 51 = v2.toList := by
    simp only [written]
    exact List.take_of_length_le (by omega)
  have h0 : written s2.toList 0 = [] := by simp only [written, List.take_zero]
  have hout : v2.toList = out := by
    rw [h1, h0, List.nil_append] at hwb
    exact hwb
  have hs_out : s1.toList = out := hs.trans (hv.trans hout)
  have hlen_out : out.length = 51 := by rw [← hout, hv_len]
  have hrest : Window.rest s1 u = out := by
    simp only [Window.rest, hlo.1, hlo.2, hv0.1, hv0.2, List.drop_zero, hs_out, Nat.sub_zero]
    exact List.take_of_length_le (by omega)
  rwa [hrest] at hdec

private theorem rw_cmt_rest {s1 s2 : Slice UInt8} {a b c d e f g h : Nat}
    {u : Window a b} {v : Window c d} {u' : Window e f} {v' : Window g h}
    (hrem : Window.rest s1 v = Window.rest s1 u)
    (hs : s1.toList = s2.toList)
    (hu : u.lo = u'.lo ∧ u.hi = u'.hi) (hv : v'.lo = v.lo ∧ v'.hi = v.hi) :
    Window.rest s2 v' = Window.rest s2 u' := by
  simpa only [Window.rest, hs, hu.1, hu.2, hv.1, hv.2] using hrem

private theorem decodeAuthEd25519_ok_parts
    {r_data s_tl s_fb1 s_alg s_lit s_fb2 s_b64 s_bw s_blob : Slice UInt8}
    {bv_out : Vector UInt8 s_bw.toList.length} {bv_blob : Vector UInt8 51}
    {pkOut : Slice UInt8} {pkVec : Vector UInt8 pkOut.toList.length}
    {pkTmp : Slice UInt8} {pkTmpVec : Vector UInt8 pkTmp.toList.length}
    {r : Window 0 r_data.toList.length}
    {w_tl0 : Window 0 s_tl.toList.length} {b_tl : Window w_tl0.lo w_tl0.hi}
    {w_line : Window r.lo r.hi}
    {w_fb1 : Window 0 s_fb1.toList.length} {b_fb1 : Window w_fb1.lo w_fb1.hi}
    {w_pre11 : Window r.lo r.hi}
    {w_sub11 : Window 0 r_data.toList.length} {w_rem11 : Window r.lo r.hi}
    {w_alg : Window 0 s_alg.toList.length} {eqFlag : Bool}
    {w_after11 : Window r.lo r.hi}
    {w_fb2 : Window 0 s_fb2.toList.length} {b_fb2 : Window w_fb2.lo w_fb2.hi}
    {w_pre68 : Window r.lo r.hi}
    {w_sub68 : Window 0 r_data.toList.length} {w_rem68 : Window r.lo r.hi}
    {w_b64 : Window 0 s_b64.toList.length}
    {w_bwInit : Window 0 51} {w_bw0 : Window 0 s_bw.toList.length} {b_bw : Window w_bw0.lo w_bw0.hi}
    {w_bwRes : Window 0 51}
    {w_blob0 : Window 0 51} {w_blob : Window 0 s_blob.toList.length}
    {sp1 : Nat} {out : List UInt8}
    (htl : takeLine 512 (Window.rest s_tl w_tl0) = some (Window.rest s_tl b_tl, []))
    (hlen80 : ¬w_line.hi - w_line.lo < 80)
    (hfb1_len : sp1 = (List.takeWhile (fun x => x != UInt8.ofNat (UInt8.toNat 32))
        (Window.rest s_fb1 w_fb1)).length)
    (hfb1_s : b_fb1 = w_fb1.start)
    (hsp1 : ¬sp1 ≠ 11)
    (heq_alg : eqFlag = decide (Window.rest s_alg w_alg = s_lit.toList))
    (heq_true : ¬(!eqFlag) = true)
    (hs_lit : s_lit.toList = ed25519AlgBytes)
    (hfb2_s : b_fb2 = w_fb2.start)
    (hdec_b64 : Base64.decode (Window.rest s_b64 w_b64) = some out)
    (hwb : written bv_out.toList b_bw.lo = written s_bw.toList w_bw0.lo ++ out)
    (hbw_lo : b_bw.lo = w_bw0.lo + out.length)
    (h51 : ¬w_bwRes.lo ≠ 51)
    (hdec_blob : decodeEd25519PubBlob (Window.rest s_blob w_blob) =
        some (List.take 32 pkTmpVec.toList))
    (hs_tl : s_tl.toList = r_data.toList)
    (hw_tl0 : w_tl0.lo = r.lo ∧ w_tl0.hi = r.hi)
    (hw_line : w_line.lo = b_tl.lo ∧ w_line.hi = b_tl.hi)
    (hs_fb1 : s_fb1.toList = r_data.toList)
    (hw_fb1 : w_fb1.lo = w_line.lo ∧ w_fb1.hi = w_line.hi)
    (hw_pre11 : w_pre11.lo = b_fb1.lo ∧ w_pre11.hi = b_fb1.hi)
    (ht1 : @ite Prop (w_pre11.lo = 0 ∧ w_pre11.lo + 11 - w_pre11.lo = r_data.toList.length)
        instDecidableAnd (s_alg.toList = r_data.toList)
        (s_alg.toList =
          List.take (w_pre11.lo + 11 - w_pre11.lo) (List.drop w_pre11.lo r_data.toList)))
    (hw_sub11 : w_sub11.lo = 0 ∧ w_sub11.hi = w_pre11.lo + 11 - w_pre11.lo)
    (hw_rem11 : w_rem11.lo = w_pre11.lo + 11 ∧ w_rem11.hi = w_pre11.hi)
    (hw_alg : w_alg.lo = w_sub11.lo ∧ w_alg.hi = w_sub11.hi)
    (hw_after11 : w_after11.lo = w_rem11.lo + 1 ∧ w_after11.hi = w_rem11.hi)
    (hw_fb2 : w_fb2.lo = w_after11.lo ∧ w_fb2.hi = w_after11.hi)
    (hw_pre68 : w_pre68.lo = b_fb2.lo ∧ w_pre68.hi = b_fb2.hi)
    (ht2 : @ite Prop (w_pre68.lo = 0 ∧ w_pre68.lo + 68 - w_pre68.lo = r_data.toList.length)
        instDecidableAnd (s_b64.toList = r_data.toList)
        (s_b64.toList =
          List.take (w_pre68.lo + 68 - w_pre68.lo) (List.drop w_pre68.lo r_data.toList)))
    (hw_sub68 : w_sub68.lo = 0 ∧ w_sub68.hi = w_pre68.lo + 68 - w_pre68.lo)
    (hw_rem68 : w_rem68.lo = w_pre68.lo + 68 ∧ w_rem68.hi = w_pre68.hi)
    (hw_b64 : w_b64.lo = w_sub68.lo ∧ w_b64.hi = w_sub68.hi)
    (hw_bw0 : w_bw0.lo = w_bwInit.lo ∧ w_bw0.hi = w_bwInit.hi)
    (hw_bwInit : w_bwInit.lo = 0 ∧ w_bwInit.hi = 51)
    (hw_bwRes : w_bwRes.lo = b_bw.lo ∧ w_bwRes.hi = b_bw.hi)
    (hblob_eq1 : s_blob.toList = bv_blob.toList)
    (hblob_eq2 : bv_blob.toList = bv_out.toList)
    (hw_blob : w_blob.lo = w_blob0.lo ∧ w_blob.hi = w_blob0.hi)
    (hw_blob0 : w_blob0.lo = 0 ∧ w_blob0.hi = 51)
    (hpk_eq : pkVec.toList = pkTmpVec.toList)
    (_hp11 : w_pre11.lo ≤ w_pre11.lo + 11 ∧ w_pre11.lo + 11 ≤ r_data.toList.length)
    (hp68 : w_pre68.lo ≤ w_pre68.lo + 68 ∧ w_pre68.lo + 68 ≤ r_data.toList.length) :
    ∃ b64,
      (Window.rest r_data r).length ≤ maxAuthLineLen ∧
        Window.rest r_data w_line = stripTrailingEol (Window.rest r_data r) ∧
        Window.rest r_data w_line =
          ed25519AlgBytes ++ (' ' : UInt8) :: (b64 ++ Window.rest r_data w_rem68) ∧
        b64.length = ed25519PubB64Len ∧
        Base64.decode b64 = some out ∧
        decodeEd25519PubBlob out = some (List.take ed25519PubKeyLen pkVec.toList) := by
  have hfb1 : b_fb1.lo = w_fb1.lo ∧ b_fb1.hi = w_fb1.hi := by
    subst hfb1_s; exact ⟨rfl, rfl⟩
  have hfb2 : b_fb2.lo = w_fb2.lo ∧ b_fb2.hi = w_fb2.hi := by
    subst hfb2_s; exact ⟨rfl, rfl⟩
  have htl' := rw_takeLine_rest htl hs_tl hw_tl0 hw_line
  obtain ⟨hline_len, htrim⟩ := takeLine_eq_stripTrailingEol htl'
  have hr_in := r.inside
  have hwl_in := w_line.inside
  have hsp1_val : sp1 = 11 := Classical.not_not.mp hsp1
  have hsp1_eq := rw_findByte_rest hfb1_len hs_fb1 hw_fb1
  have hline_len_eq : (Window.rest r_data w_line).length = w_line.hi - w_line.lo := by
    simp only [Window.rest, List.length_take, List.length_drop]; omega
  have hsplit1 :
      Window.rest r_data w_line =
        (Window.rest r_data w_line).take 11 ++
          (32 : UInt8) :: (Window.rest r_data w_line).drop 12 :=
    takeWhile_ne_eq_split (by rw [← hsp1_eq, hsp1_val]) (by omega)
  have heq_dec : decide (Window.rest s_alg w_alg = s_lit.toList) = true := by
    rw [← heq_alg]
    cases eqFlag with
    | false => exact absurd rfl heq_true
    | true => rfl
  have halg_pre : List.take 11 (Window.rest r_data w_pre11) = ed25519AlgBytes := by
    have h := rw_readerEq_rest (s3 := r_data) heq_dec hw_alg ht1 hw_sub11 (by omega) (by omega)
    rwa [hs_lit] at h
  have hpre11_eq : Window.rest r_data w_pre11 = Window.rest r_data w_line :=
    window_rest_eq_pair rfl ⟨by omega, by omega⟩
  have hdrop12 : (Window.rest r_data w_line).drop 12 = Window.rest r_data w_pre68 := by
    simp only [Window.rest, List.drop_take, List.drop_drop]
    rw [show w_line.lo + 12 = w_pre68.lo by omega,
      show w_line.hi - w_line.lo - 12 = w_pre68.hi - w_pre68.lo by omega]
  have htr68 := take_reader_rest (s := r_data) ht2 hw_sub68 hw_rem68 (by omega)
  have hdec_b64' := rw_b64_rest (s2 := r_data) hdec_b64 hw_b64 ht2 hw_sub68 (by omega) (by omega)
  have hbw51 : b_bw.lo = 51 := by
    have := Classical.not_not.mp h51; omega
  have hwb51 : written bv_out.toList 51 = written s_bw.toList 0 ++ out := by
    simpa only [hbw51, hw_bw0.1, hw_bwInit.1] using hwb
  have hdec_blob' := rw_blob_out hdec_blob hblob_eq1 hblob_eq2 hwb51 hw_blob hw_blob0
  refine ⟨List.take 68 (Window.rest r_data w_pre68), by simpa [maxAuthLineLen] using hline_len,
    htrim, ?_, ?_, hdec_b64', ?_⟩
  · have hsp : (32 : UInt8) = (' ' : UInt8) := by decide
    have hrest_split :
        Window.rest r_data w_pre68 =
          List.take 68 (Window.rest r_data w_pre68) ++ Window.rest r_data w_rem68 := by
      have hdrop : List.drop 68 (Window.rest r_data w_pre68) = Window.rest r_data w_rem68 := by
        simpa only [Window.rest] using htr68.2.symm
      rw [← hdrop]
      exact (List.take_append_drop 68 (Window.rest r_data w_pre68)).symm
    rw [hsplit1, ← hpre11_eq, halg_pre, hpre11_eq, hdrop12, hsp]
    exact congrArg (ed25519AlgBytes ++ (' ' : UInt8) :: ·) hrest_split
  · simp only [List.length_take, Window.rest, List.length_drop, ed25519PubB64Len]; omega
  · simpa [ed25519PubKeyLen, hpk_eq] using hdec_blob'

public mp def decodeAuthEd25519LineExec (r : &mut Reader UInt8) (pkOut : &mut [UInt8])
    requires ed25519PubKeyLen ≤ pkOut.len ensures
    (result = ok () →
        ∃ cmt,
          decodeAuthLine r.bytes = some ⟨none, pkOut'.toList.take ed25519PubKeyLen, cmt⟩ ∧
            r'.bytes = cmt) ∧
      (result = err () → True) : Result Unit Unit := do
  try? stripLineEnd (&mut r) maxAuthLineLen
  if r.len < 80 then
    return err ()
  let sp1 := findByte (&mut r) ' '
  if sp1 != 11 then
    return err ()
  let mut algR := r.takeReader 11
  if !readerEq (&mut algR) (&"ssh-ed25519") then
    return err ()
  r.advance 1
  let sp2 := findByte (&mut r) ' '
  if sp2 != ed25519PubB64Len then
    return err ()
  let mut b64R := r.takeReader ed25519PubB64Len
  let mut blobBuf : Arr UInt8 51 := .replicate _ 0
  let mut bw := blobBuf.writer
  try? Base64.decodeBase64 (&mut b64R) (&mut bw)
  if bw.pos != ed25519PubBlobLen then
    return err ()
  let mut br := blobBuf.reader
  try? decodeEd25519PubBlobExec (&mut br) (&mut pkOut)
  if r.len > 0 then
    if r[0] != ' ' then
      return err ()
    r.advance 1
    if r.len == 0 then
      return err ()
  try? validateAuthComment (&mut r)
  return ok ()

mp prove decodeAuthEd25519LineExec by
  mp_vcgen
  all_goals
    simp only [decodeAuthEd25519LineExec.Pre, decodeAuthEd25519LineExec.Post, stripLineEnd.Pre,
      stripLineEnd.Post, findByte.Pre, findByte.Post, readerEq.Pre, readerEq.Post,
      Base64.decodeBase64.Pre, Base64.decodeBase64.Post, decodeEd25519PubBlobExec.Pre,
      decodeEd25519PubBlobExec.Post, validateAuthComment.Pre, validateAuthComment.Post,
      Window.pos, Window.end, Window.len, Window.start_lo, Window.start_hi, Slice.len,
      Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList, Nat.zero_add,
      Nat.add_zero, Nat.sub_zero, and_self, ↓reduceIte, sizeMax_eq,
      decide_eq_true_eq, beq_iff_eq, bne_iff_ne, Scalar.toNat, Scalar.bound, id_eq] at *
  all_goals
    try
      have h_err_close : ∀ {p : Prop}, ((err () : Result Unit Unit) = ok () → p) ∧
          ((err () : Result Unit Unit) = err () → True) :=
        ⟨(fun h => nomatch h), (fun _ => trivial)⟩
      have h_err_post : ∀ {p : Prop}, ((err () : Result Unit Unit) = ok () → p) ∧
          (True → True) :=
        ⟨(fun h => nomatch h), (fun _ => trivial)⟩
      first
      | exact trivial
      | exact h_err_close
      | exact h_err_post
      | exact fun _ => trivial
      | exact Nat.le_refl _
      | exact slice_le_max _
      | exact slice_bounds_self _
      | exact slice_bounds_zero_self _
      | exact slice_len_eq (by assumption)
      | exact slice_ofVector_bounds _ (by assumption)
      | exact window_bounds_eq _ (by assumption)
      | exact window_sub_bounds_eq _ _ (by assumption)
      | exact window_sub_bounds _ _
  mp_case obligation =>
    exfalso
    have h_not_le : ∀ {a b : Nat} (u : Window a b), ¬u.lo ≤ u.hi → False :=
      fun u h => h u.inside.2.1
    have h_in : ∀ {a b : Nat} (u : Window a b), a ≤ u.lo ∧ u.lo ≤ u.hi ∧ u.hi ≤ b :=
      fun u => ⟨u.inside.1, u.inside.2.1, u.inside.2.2.1⟩
    have h_s : ∀ {a b : Nat} {v : Window a b} {u : Window v.lo v.hi},
        u = v.start → u.lo = v.lo ∧ u.hi = v.hi ∧ v.lo ≤ v.hi :=
      fun {_ _ v _} h => by subst h; exact ⟨rfl, rfl, v.inside.2.1⟩
    have h1 := slice_le_max r_data
    have h2 := r.inside
    first
    | exact h_not_le _ (by assumption)
    | (try have hfb1 := h_s h_findByte.2.2
       try have hfb2 := h_s h_findByte_2.2.2
       try have _hin1 := h_in (by assumption : Window 0 r_data.toList.length)
       try have hin2 := h_in (by assumption : Window r.lo r.hi)
       try have _hin3 := h_in (by assumption : Window _ _)
       omega)
  mp_case pre =>
    have h_in : ∀ {a b : Nat} (u : Window a b), a ≤ u.lo ∧ u.lo ≤ u.hi ∧ u.hi ≤ b :=
      fun u => ⟨u.inside.1, u.inside.2.1, u.inside.2.2.1⟩
    have h_s : ∀ {a b : Nat} {v : Window a b} {u : Window v.lo v.hi},
        u = v.start → u.lo = v.lo ∧ u.hi = v.hi ∧ v.lo ≤ v.hi :=
      fun {_ _ v _} h => by subst h; exact ⟨rfl, rfl, v.inside.2.1⟩
    have hlen_s : ∀ {s1 s2 : List UInt8}, s1 = s2 → s1.length = s2.length :=
      fun h => congrArg List.length h
    have _h1 := slice_le_max r_data
    have _h2 := r.inside
    try have hfb1 := h_s h_findByte.2.2
    try have hfb2 := h_s h_findByte_2.2.2
    try have _hin1 := h_in (by assumption : Window 0 r_data.toList.length)
    try have hin2 := h_in (by assumption : Window r.lo r.hi)
    try have _hlr := hlen_s (by assumption : _ = r_data.toList)
    try have hlp := hlen_s (by assumption : _ = pkOut.toList)
    first
    | (refine ⟨by omega, by omega, by omega, by omega⟩)
    | (have _hvec := congrArg List.length (by assumption : _ = (#b"ssh-ed25519").toList)
       have : (#b"ssh-ed25519").toList.length = 11 := by decide
       omega)
    | omega
  case post.ok.else.else.else.else.ok.else.ok.then.else.else.ok =>
    refine ⟨fun _ => ?_, fun _ => trivial⟩
    have hs_lit_eq : ∀ {s : Slice UInt8},
        s.toList =
          (#v[115, 115, 104, 45, 101, 100, 50, 53, 53, 49, 57] : Vector UInt8 11).toList →
        s.toList = ed25519AlgBytes :=
      fun h => by simpa [ed25519AlgBytes] using h
    have hs_lit := hs_lit_eq (by assumption)
    obtain ⟨out, hb64_raw, hwb_raw, hbw_lo, _, _⟩ := h_decodeBase64.1.1 h_ok_2
    obtain ⟨b64, hline_len, htrim, hsplit, hb64_len, hdec_b64, hdec_blob⟩ :=
      by
        apply decodeAuthEd25519_ok_parts
        · exact h_stripLineEnd.1.1 h_ok
        · exact h_else
        · exact h_findByte.2.1
        · exact h_findByte.2.2
        · exact h_else_2
        · exact h_readerEq.1
        · exact h_else_3
        · exact hs_lit
        · exact h_findByte_2.2.2
        · exact hb64_raw
        · exact hwb_raw
        · exact hbw_lo
        · exact h_else_5
        · exact (h_decodeEd25519PubBlobExec.1 h_ok_3).1
        all_goals assumption
    obtain ⟨hcmt_len, hcmt_nosp, hcmt_noeol, hcmt_rem_raw⟩ := h_validateAuthComment.1 h_ok_4
    have hfinish : ∀ {s_c : Slice UInt8} {a b c d e f g h i j k l : Nat}
        {u : Window a b} {v : Window c d} {wl : Window e f}
        {w_c : Window g h} {b_c : Window i j} {w_f : Window k l},
        (Window.rest s_c w_c).length ≤ 128 →
        (∀ x, (Window.rest s_c w_c).head? = some x → isHorizSpace x = false) →
        (Window.rest s_c w_c).any (fun c => c == '\r' || c == '\n') = false →
        Window.rest s_c b_c = Window.rest s_c w_c →
        s_c.toList = r_data.toList →
        w_c.lo = v.lo ∧ w_c.hi = v.hi →
        w_f.lo = b_c.lo ∧ w_f.hi = b_c.hi →
        v.lo = u.lo + 1 ∧ v.hi = u.hi →
        u.lo ≤ u.hi ∧ u.hi ≤ r_data.toList.length →
        0 < u.hi - u.lo →
        ¬v.hi - v.lo = 0 →
        (hidx : u.lo < r_data.toList.length) →
        r_data.toVector[u.lo]'(by simpa [Slice.len] using hidx) = (32 : UInt8) →
        Window.rest r_data wl = stripTrailingEol (Window.rest r_data r) →
        Window.rest r_data wl =
          ed25519AlgBytes ++ (' ' : UInt8) :: (b64 ++ Window.rest r_data u) →
        decodeAuthLine (Window.rest r_data r) =
          some ⟨none, List.take ed25519PubKeyLen _, Window.rest r_data v⟩ ∧
          Window.rest r_data w_f = Window.rest r_data v :=
      fun {s_c _ _ _ _ _ _ _ _ _ _ _ _ u v wl w_c b_c w_f}
          hl hn he hr hs hwc hwf ⟨hv1, hv2⟩ ⟨_, hui⟩ hpos hne hidx h32 htr_wl hsp => by
        have hceq : Window.rest s_c w_c = Window.rest r_data v := window_rest_eq_pair hs hwc
        rw [hceq] at hl hn he
        have hrem : Window.rest r_data w_f = Window.rest r_data v :=
          rw_cmt_rest hr hs hwc hwf
        have hstep := window_rest_advance_one (s := r_data) hv1 hv2 (by omega) hidx
        have h32' : r_data.toList[u.lo]'hidx = (32 : UInt8) := by
          have hvec := Slice.toList_toVector r_data
          have hlen_v : u.lo < r_data.toVector.toList.length := by rw [hvec]; exact hidx
          have hopt := congrArg (fun l => l[u.lo]?) hvec
          rw [List.getElem?_eq_getElem hlen_v, List.getElem?_eq_getElem hidx] at hopt
          exact (Option.some.inj hopt).symm.trans h32
        have hsp_c : (32 : UInt8) = (' ' : UInt8) := by decide
        rw [h32', hsp_c] at hstep
        have hv_pos : 0 < (Window.rest r_data v).length := by
          simp only [Window.rest, List.length_take, List.length_drop]; omega
        have hv_ne : (Window.rest r_data v).isEmpty = false := by
          cases hlst : Window.rest r_data v with
          | nil => simp [hlst] at hv_pos
          | cons _ _ => rfl
        have hfull :
            Window.rest r_data wl =
              ed25519AlgBytes ++ (' ' : UInt8) ::
                (b64 ++ if (Window.rest r_data v).isEmpty then []
                        else (' ' : UInt8) :: Window.rest r_data v) := by
          simp only [hv_ne, Bool.false_eq_true, ↓reduceIte, ← hstep, hsp]
        exact ⟨decodeAuthLine_of_ed25519_parts hline_len htr_wl hfull hb64_len hdec_b64
          hdec_blob (by simpa [maxAuthCommentLen] using hl) hn he, hrem⟩
    obtain ⟨h1, h2⟩ := hfinish hcmt_len hcmt_nosp hcmt_noeol hcmt_rem_raw (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) h_then h_else_7
      (by omega) (by simpa using h_else_6) htrim hsplit
    exact ⟨_, h1, h2⟩
  case post.ok.else.else.else.else.ok.else.ok.else.ok =>
    refine ⟨fun _ => ?_, fun _ => trivial⟩
    have hs_lit_eq : ∀ {s : Slice UInt8},
        s.toList =
          (#v[115, 115, 104, 45, 101, 100, 50, 53, 53, 49, 57] : Vector UInt8 11).toList →
        s.toList = ed25519AlgBytes :=
      fun h => by simpa [ed25519AlgBytes] using h
    have hs_lit := hs_lit_eq (by assumption)
    obtain ⟨out, hb64_raw, hwb_raw, hbw_lo, _, _⟩ := h_decodeBase64.1.1 h_ok_2
    obtain ⟨b64, hline_len, htrim, hsplit, hb64_len, hdec_b64, hdec_blob⟩ :=
      by
        apply decodeAuthEd25519_ok_parts
        · exact h_stripLineEnd.1.1 h_ok
        · exact h_else
        · exact h_findByte.2.1
        · exact h_findByte.2.2
        · exact h_else_2
        · exact h_readerEq.1
        · exact h_else_3
        · exact hs_lit
        · exact h_findByte_2.2.2
        · exact hb64_raw
        · exact hwb_raw
        · exact hbw_lo
        · exact h_else_5
        · exact (h_decodeEd25519PubBlobExec.1 h_ok_3).1
        all_goals assumption
    obtain ⟨_, _, _, hcmt_rem_raw⟩ := h_validateAuthComment.1 h_ok_4
    have hfinish : ∀ {s_c : Slice UInt8} {a b c d e f g h i j : Nat}
        {u : Window a b} {wl : Window c d} {w_c : Window e f} {b_c : Window g h} {w_f : Window i j},
        Window.rest s_c b_c = Window.rest s_c w_c →
        s_c.toList = r_data.toList →
        w_c.lo = u.lo ∧ w_c.hi = u.hi →
        w_f.lo = b_c.lo ∧ w_f.hi = b_c.hi →
        ¬0 < u.hi - u.lo →
        Window.rest r_data wl = stripTrailingEol (Window.rest r_data r) →
        Window.rest r_data wl =
          ed25519AlgBytes ++ (' ' : UInt8) :: (b64 ++ Window.rest r_data u) →
        decodeAuthLine (Window.rest r_data r) =
          some ⟨none, List.take ed25519PubKeyLen _, []⟩ ∧
          Window.rest r_data w_f = [] :=
      fun {s_c _ _ _ _ _ _ _ _ _ _ u wl w_c b_c w_f} hr hs hwc hwf hle htr_wl hsp => by
        have hrem : Window.rest r_data w_f = Window.rest r_data u := rw_cmt_rest hr hs hwc hwf
        have hnil : Window.rest r_data u = [] :=
          Window.rest_empty r_data u (by have := u.inside; omega)
        rw [hnil] at hsp
        exact ⟨decodeAuthLine_of_ed25519_parts hline_len htr_wl (by simpa using hsp)
          hb64_len hdec_b64 hdec_blob (by simp) (by simp) (by simp), hrem.trans hnil⟩
    exact ⟨[], hfinish hcmt_rem_raw (by assumption) (by assumption) (by assumption) h_else_6
      htrim hsplit⟩
  mp_case post =>
    have h_lo_hi : ∀ {a b : Nat} (u : Window a b), u.lo ≤ u.hi := fun u => u.inside.2.1
    have h_hi_b : ∀ {a b : Nat} (u : Window a b), u.hi ≤ b := fun u => u.inside.2.2.1
    have h_a_lo : ∀ {a b : Nat} (u : Window a b), a ≤ u.lo := fun u => u.inside.1
    have h_rm := (slice_le_max r_data).2
    have h_s : ∀ {a b : Nat} {v : Window a b} {u : Window v.lo v.hi},
        u = v.start → u.lo = v.lo ∧ u.hi = v.hi ∧ v.lo ≤ v.hi :=
      fun {_ _ v _} h => by subst h; exact ⟨rfl, rfl, v.inside.2.1⟩
    repeat' apply And.intro
    all_goals
      first
      | exact h_rm
      | exact (slice_le_max _).2
      | exact Nat.zero_le _
      | exact Nat.le_refl _
      | decide
      | exact h_lo_hi _
      | exact h_hi_b _
      | (have h1 := h_a_lo (by assumption : Window r.lo r.hi)
         have h2 := h_a_lo (by assumption : Window _ _)
         omega)
      | (have h1 := h_hi_b (by assumption : Window r.lo r.hi)
         have h2 := h_hi_b (by assumption : Window _ _)
         omega)
      | (have h_r := r.inside
         try have hfb1 := h_s h_findByte.2.2
         try have hfb2 := h_s h_findByte_2.2.2
         have _h_p := (by assumption : _ ∧ _ ≤ r_data.toList.length)
         omega)
      | (have h_v : ∀ {s : Slice UInt8} {n : Nat} {v : Vector UInt8 n},
             s.toList = v.toList → s.toList.length = n :=
           fun h => by rw [h, Vector.length_toList]
         exact h_v (by assumption))
      | (have h_l := congrArg List.length (by assumption : _ = pkOut.toList)
         exact h_l)
      | (have h_r := r.inside
         have _h_u := (by assumption : Window 0 r_data.toList.length).inside
         have h_b := (by assumption : Window _ _).inside
         have h_l := slice_len_eq (by assumption : _ = r_data.toList)
         omega)
      | (have h_c : ∀ {a b c d e f n : Nat} {w' : Window a b} {u : Window c d} {v : Window e f}
             (z : Window v.lo v.hi),
             v.lo = u.lo ∧ v.hi = u.hi → u.lo = 0 ∧ u.hi = w'.lo + n - w'.lo →
             w'.lo ≤ w'.lo + n ∧ w'.lo + n ≤ r_data.toList.length →
               z.hi ≤ r_data.toList.length :=
           fun z ⟨_, _h2⟩ ⟨_, _h3⟩ ⟨_, _h4⟩ => by
             have h1 := z.inside.2.2.1
             omega
         apply h_c
         all_goals assumption)
      | (have h_hi_vec : ∀ {s : Slice UInt8} {n : Nat} {v : Vector UInt8 n}
             (u : Window 0 n), s.toList = v.toList → u.hi ≤ s.toList.length :=
           fun u h => by
             have := u.inside.2.2.1
             rw [h, Vector.length_toList]
             exact this
         apply h_hi_vec
         assumption)
      | (have h_tr_hi : ∀ {s x : Slice UInt8} {n a b c d : Nat}
           {w' : Window a b} {u : Window c d},
             (@ite Prop (w'.lo = 0 ∧ w'.lo + n - w'.lo = s.toList.length) instDecidableAnd
               (x.toList = s.toList)
               (x.toList = List.take (w'.lo + n - w'.lo) (List.drop w'.lo s.toList))) →
             u.lo = 0 ∧ u.hi = w'.lo + n - w'.lo →
             w'.lo ≤ w'.lo + n ∧ w'.lo + n ≤ s.toList.length →
             u.hi ≤ x.toList.length :=
           fun {s x n _ _ _ _ w' u} ht ⟨_, hu⟩ ⟨_, hw⟩ => by
             by_cases hc : w'.lo = 0 ∧ w'.lo + n - w'.lo = s.toList.length
             · have hxs : x.toList = s.toList := by
                 rw [show @ite Prop _ instDecidableAnd _ _ = (x.toList = s.toList)
                   from ite_eq_left hc] at ht
                 exact ht
               have := congrArg List.length hxs; omega
             · have hxt : x.toList = List.take (w'.lo + n - w'.lo) (List.drop w'.lo s.toList) := by
                 rw [show @ite Prop _ instDecidableAnd _ _ =
                     (x.toList = List.take (w'.lo + n - w'.lo) (List.drop w'.lo s.toList))
                   from ite_eq_right hc] at ht
                 exact ht
               have := congrArg List.length hxt
               simp only [List.length_take, List.length_drop] at this; omega
         apply h_tr_hi
         all_goals assumption)

/-! ## OpenSSH envelope and constant-time Ed25519 private key block -/

/-- Decoded `openssh-key-v1\0` envelope metadata. This is data. -/
public structure OpenSshEnvelopeData where
  /-- private section cipher -/
  cipher : OpenSshCipher
  /-- KDF tag (`none` or `bcrypt`) -/
  kdfKind : OpenSshKdfKind
  /-- `bcrypt` salt length in bytes (`0` when `kdfKind = .none`) -/
  saltLen : usize
  /-- `bcrypt` iteration rounds (`0` when `kdfKind = .none`) -/
  rounds : UInt32
  /-- private section byte length -/
  privLen : usize
  /-- trailing AEAD tag byte length -/
  tagLen : usize
  deriving Data, DecidableEq, Repr

/-- Convert `OpenSshEnvelopeData` and caller slice contents to `OpenSshEnvelope`. -/
@[expose]
public def OpenSshEnvelopeData.toSpec (d : OpenSshEnvelopeData)
    (salt pk priv tag : List UInt8) : OpenSshEnvelope :=
  let kdf :=
    match d.kdfKind with
    | .none => .none
    | .bcrypt => .bcrypt salt d.rounds
  ⟨d.cipher, kdf, pk, priv, tag⟩

/-- Decoded KDF metadata returned by `decodeKdfExec`. This is data. -/
public structure KdfData where
  /-- KDF tag (`none` or `bcrypt`) -/
  kind : OpenSshKdfKind
  /-- `bcrypt` salt length in bytes (`0` for `none`) -/
  saltLen : usize
  /-- `bcrypt` iteration rounds (`0` for `none`) -/
  rounds : UInt32
  deriving Data, DecidableEq, Repr

/-- Convert `KdfData` and caller salt slice contents to `OpenSshKdf`. -/
@[expose]
public def KdfData.toSpec (kd : KdfData) (salt : List UInt8) : OpenSshKdf :=
  match kd.kind with
  | .none => .none
  | .bcrypt => .bcrypt salt kd.rounds

private theorem kdf_err_close {α : Type} {p : Prop} :
    (∀ x : α, (err () : Result Unit α) = ok x → p) ∧
      ((err () : Result Unit α) = err () → True) :=
  ⟨(fun _ h => nomatch h), (fun _ => trivial)⟩

private theorem kdf_rest_eq {α : Type} {target s : Slice α} {a b c d : Nat}
    {u : Window a b} {v : Window c d} (hs : s.toList = target.toList)
    (hl : u.lo = v.lo ∧ u.hi = v.hi) : Window.rest s u = Window.rest target v := by
  simp only [Window.rest, hs, hl.1, hl.2]

private theorem kdf_rhs_eq {α β : Type} {target : Slice β}
    {f : List β → Option (α × List β)} {a : List β} {s : Slice β} {x : α}
    {l1 h1 l2 h2 : Nat} {u : Window l1 h1} {v : Window l2 h2}
    (hf : f a = some (x, Window.rest s u)) (hs : s.toList = target.toList)
    (hl : v.lo = u.lo ∧ v.hi = u.hi) : f a = some (x, Window.rest target v) := by
  simpa only [Window.rest, hs, hl.1, hl.2] using hf

private theorem kdf_pow32 : UInt64.toNat (2 ^ 32) = 4294967296 := by decide

private theorem kdf_rest_len {r_data : Slice UInt8} {r : Window 0 r_data.toList.length}
    {a : Nat} (u : Window a r.hi) : (Window.rest r_data u).length = u.hi - u.lo := by
  have := u.inside
  have := r.inside
  simp only [Window.rest, List.length_take, List.length_drop, sizeMax_eq] at *
  omega

private theorem kdf_tr_hi {s x : Slice UInt8} {n a b c d : Nat} {w' : Window a b} {u : Window c d}
    (ht :
      @ite Prop (w'.lo = 0 ∧ w'.lo + n - w'.lo = s.toList.length) instDecidableAnd
        (x.toList = s.toList)
        (x.toList = List.take (w'.lo + n - w'.lo) (List.drop w'.lo s.toList)))
    (_hsub : u.lo = 0 ∧ u.hi = w'.lo + n - w'.lo)
    (hw : w'.lo ≤ w'.lo + n ∧ w'.lo + n ≤ s.toList.length) :
    u.hi ≤ x.toList.length := by
  by_cases hc : w'.lo = 0 ∧ w'.lo + n - w'.lo = s.toList.length
  · have hxs : x.toList = s.toList := by
      rw [show @ite Prop _ instDecidableAnd _ _ = (x.toList = s.toList) from ite_eq_left hc] at ht
      exact ht
    have := congrArg List.length hxs
    omega
  · have hxt : x.toList = List.take (w'.lo + n - w'.lo) (List.drop w'.lo s.toList) := by
      rw [show @ite Prop _ instDecidableAnd _ _ =
          (x.toList = List.take (w'.lo + n - w'.lo) (List.drop w'.lo s.toList))
        from ite_eq_right hc] at ht
      exact ht
    have := congrArg List.length hxt
    simp only [List.length_take, List.length_drop] at this
    omega

private theorem kdf_tr_hi2 {s x : Slice UInt8} {n a b c d e f : Nat}
    {w' : Window a b} {vm : Window c d} {u : Window e f}
    (ht :
      @ite Prop (w'.lo = 0 ∧ w'.lo + n - w'.lo = s.toList.length) instDecidableAnd
        (x.toList = s.toList)
        (x.toList = List.take (w'.lo + n - w'.lo) (List.drop w'.lo s.toList)))
    (hm : u.lo = vm.lo ∧ u.hi = vm.hi)
    (hsub : vm.lo = 0 ∧ vm.hi = w'.lo + n - w'.lo)
    (hw : w'.lo ≤ w'.lo + n ∧ w'.lo + n ≤ s.toList.length) :
    u.hi ≤ x.toList.length := by
  by_cases hc : w'.lo = 0 ∧ w'.lo + n - w'.lo = s.toList.length
  · have hxs : x.toList = s.toList := by
      rw [show @ite Prop _ instDecidableAnd _ _ = (x.toList = s.toList) from ite_eq_left hc] at ht
      exact ht
    have := congrArg List.length hxs
    omega
  · have hxt : x.toList = List.take (w'.lo + n - w'.lo) (List.drop w'.lo s.toList) := by
      rw [show @ite Prop _ instDecidableAnd _ _ =
          (x.toList = List.take (w'.lo + n - w'.lo) (List.drop w'.lo s.toList))
        from ite_eq_right hc] at ht
      exact ht
    have := congrArg List.length hxt
    simp only [List.length_take, List.length_drop] at this
    omega

private theorem kdf_tr_hi_len {s x : Slice UInt8} {n a b c d e f : Nat}
    {w' : Window a b} {vm : Window c d} {u : Window e f}
    (h1 : u.lo = vm.lo ∧ u.hi = vm.hi)
    (hsub : vm.lo = 0 ∧ vm.hi = w'.lo + n - w'.lo)
    (hw : w'.lo ≤ w'.lo + n ∧ w'.lo + n ≤ s.toList.length)
    (hx : x.toList = s.toList) : u.hi ≤ x.toList.length := by
  have := congrArg List.length hx
  omega

private theorem kdf_tr_hi_start_eq {s x : Slice UInt8} {n a b c d e f g h : Nat}
    {w' : Window a b} {vm : Window c d} {v1 : Window e f} {b1 : Window v1.lo v1.hi}
    {u : Window g h} {P : Prop}
    (h2 : u.lo = b1.lo ∧ u.hi = b1.hi)
    (hs : P ∧ b1 = v1.start)
    (h1 : v1.lo = vm.lo ∧ v1.hi = vm.hi)
    (hsub : vm.lo = 0 ∧ vm.hi = w'.lo + n - w'.lo)
    (hw : w'.lo ≤ w'.lo + n ∧ w'.lo + n ≤ s.toList.length)
    (hx : x.toList = s.toList) :
    u.hi ≤ x.toList.length := by
  have hs' := hs.2
  subst hs'
  have := congrArg List.length hx
  simp only [Window.start_hi] at h2
  omega

private theorem kdf_tr_hi_start {s x : Slice UInt8} {n a b c d e f g h : Nat}
    {w' : Window a b} {vm : Window c d} {v1 : Window e f} {b1 : Window v1.lo v1.hi}
    {u : Window g h} {P : Prop}
    (h2 : u.lo = b1.lo ∧ u.hi = b1.hi)
    (hs : P ∧ b1 = v1.start)
    (h1 : v1.lo = vm.lo ∧ v1.hi = vm.hi)
    (hsub : vm.lo = 0 ∧ vm.hi = w'.lo + n - w'.lo)
    (hw : w'.lo ≤ w'.lo + n ∧ w'.lo + n ≤ s.toList.length)
    (ht :
      @ite Prop (w'.lo = 0 ∧ w'.lo + n - w'.lo = s.toList.length) instDecidableAnd
        (x.toList = s.toList)
        (x.toList = List.take (w'.lo + n - w'.lo) (List.drop w'.lo s.toList))) :
    u.hi ≤ x.toList.length := by
  have hs' := hs.2
  subst hs'
  exact kdf_tr_hi2 ht ⟨by simp [h2.1, h1.1], by simp [h2.2, h1.2]⟩ hsub hw

private theorem kdf_take_len_eq {s x : Slice UInt8} {n a b : Nat} {w' : Window a b}
    (ht :
      @ite Prop (w'.lo = 0 ∧ w'.lo + n - w'.lo = s.toList.length) instDecidableAnd
        (x.toList = s.toList)
        (x.toList = List.take (w'.lo + n - w'.lo) (List.drop w'.lo s.toList)))
    (hw : w'.lo ≤ w'.lo + n ∧ w'.lo + n ≤ s.toList.length) :
    x.toList.length = n := by
  by_cases hc : w'.lo = 0 ∧ w'.lo + n - w'.lo = s.toList.length
  · rw [show @ite Prop _ instDecidableAnd _ _ = (x.toList = s.toList) from ite_eq_left hc] at ht
    have := congrArg List.length ht
    omega
  · rw [show @ite Prop _ instDecidableAnd _ _ =
        (x.toList = List.take (w'.lo + n - w'.lo) (List.drop w'.lo s.toList))
      from ite_eq_right hc] at ht
    have := congrArg List.length ht
    simp only [List.length_take, List.length_drop] at this
    omega

private theorem kdf_vm_le_take {s x : Slice UInt8} {n a b c d : Nat}
    {w' : Window a b} {vm : Window c d}
    (h2 : vm.lo = 0 ∧ vm.hi = w'.lo + n - w'.lo)
    (ht :
      @ite Prop (w'.lo = 0 ∧ w'.lo + n - w'.lo = s.toList.length) instDecidableAnd
        (x.toList = s.toList)
        (x.toList = List.take (w'.lo + n - w'.lo) (List.drop w'.lo s.toList)))
    (hw : w'.lo ≤ w'.lo + n ∧ w'.lo + n ≤ s.toList.length) :
    vm.hi ≤ x.toList.length := by
  have := kdf_take_len_eq ht hw
  omega

private theorem kdf_vm_le_take_start {s x : Slice UInt8} {n a b c d e f g h : Nat}
    {w' : Window a b} {vm : Window c d} {v1 : Window e f} {b1 : Window v1.lo v1.hi}
    {u : Window g h} {P : Prop}
    (h2 : u.lo = b1.lo ∧ u.hi = b1.hi)
    (hs : P ∧ b1 = v1.start)
    (h1 : v1.lo = vm.lo ∧ v1.hi = vm.hi)
    (hsub : vm.lo = 0 ∧ vm.hi = w'.lo + n - w'.lo)
    (ht :
      @ite Prop (w'.lo = 0 ∧ w'.lo + n - w'.lo = s.toList.length) instDecidableAnd
        (x.toList = s.toList)
        (x.toList = List.take (w'.lo + n - w'.lo) (List.drop w'.lo s.toList)))
    (hw : w'.lo ≤ w'.lo + n ∧ w'.lo + n ≤ s.toList.length) :
    u.hi ≤ x.toList.length := by
  have hs' := hs.2
  subst hs'
  simp only [Window.start_hi] at h2
  have := kdf_take_len_eq ht hw
  omega

private theorem kdf_hi_le_by_win {a b m : Nat} (z : Window a b) (h : b ≤ m) : z.hi ≤ m :=
  Nat.le_trans z.inside.2.2.1 h

private theorem kdf_ofVec_len {α : Type} {s t : Slice α} {v : Vector α s.toList.length}
    (h : s.toList = t.toList) : (Slice.ofVector v).len = t.toList.length := by
  simp only [Slice.len, Slice.toList_ofVector, Vector.length_toList, h]

private theorem kdf_sub_le_take {s x : Slice UInt8} {n a b : Nat} {w' : Window a b}
    (ht :
      @ite Prop (w'.lo = 0 ∧ w'.lo + n - w'.lo = s.toList.length) instDecidableAnd
        (x.toList = s.toList)
        (x.toList = List.take (w'.lo + n - w'.lo) (List.drop w'.lo s.toList)))
    (hw : w'.lo ≤ w'.lo + n ∧ w'.lo + n ≤ s.toList.length) :
    w'.lo + n - w'.lo ≤ x.toList.length := by
  have := kdf_take_len_eq ht hw
  omega

private theorem kdf_hi_le_data2 {s : Slice UInt8} {n a b c d e f : Nat}
    {w' : Window a b} {vm : Window c d} {v : Window e f} (z : Window v.lo v.hi)
    (h1 : v.lo = vm.lo ∧ v.hi = vm.hi)
    (h2 : vm.lo = 0 ∧ vm.hi = w'.lo + n - w'.lo)
    (hw : w'.lo ≤ w'.lo + n ∧ w'.lo + n ≤ s.toList.length) :
    z.hi ≤ s.toList.length := by
  have := z.inside.2.2.1
  omega

private theorem kdf_hi_le_take {s x : Slice UInt8} {n a b c d e f : Nat}
    {w' : Window a b} {vm : Window c d} {v : Window e f} (z : Window v.lo v.hi)
    (h1 : v.lo = vm.lo ∧ v.hi = vm.hi)
    (h2 : vm.lo = 0 ∧ vm.hi = w'.lo + n - w'.lo)
    (hw : w'.lo ≤ w'.lo + n ∧ w'.lo + n ≤ s.toList.length)
    (ht :
      @ite Prop (w'.lo = 0 ∧ w'.lo + n - w'.lo = s.toList.length) instDecidableAnd
        (x.toList = s.toList)
        (x.toList = List.take (w'.lo + n - w'.lo) (List.drop w'.lo s.toList))) :
    z.hi ≤ x.toList.length := by
  have := z.inside.2.2.1
  have := kdf_take_len_eq ht hw
  omega

private theorem kdf_hi_le_data3 {s : Slice UInt8} {n a b c d e f g h : Nat}
    {w' : Window a b} {vm : Window c d} {v1 : Window e f} {v2 : Window g h}
    (z : Window v2.lo v2.hi)
    (h0 : v2.lo = v1.lo ∧ v2.hi = v1.hi)
    (h1 : v1.lo = vm.lo ∧ v1.hi = vm.hi)
    (h2 : vm.lo = 0 ∧ vm.hi = w'.lo + n - w'.lo)
    (hw : w'.lo ≤ w'.lo + n ∧ w'.lo + n ≤ s.toList.length) :
    z.hi ≤ s.toList.length := by
  have := z.inside.2.2.1
  omega

private theorem kdf_hi_le_take2 {s x : Slice UInt8} {n a b c d e f g h : Nat}
    {w' : Window a b} {vm : Window c d} {v : Window e f} {u : Window g h}
    (z : Window v.lo v.hi)
    (h0 : u.lo = z.lo ∧ u.hi = z.hi)
    (h1 : v.lo = vm.lo ∧ v.hi = vm.hi)
    (h2 : vm.lo = 0 ∧ vm.hi = w'.lo + n - w'.lo)
    (hw : w'.lo ≤ w'.lo + n ∧ w'.lo + n ≤ s.toList.length)
    (ht :
      @ite Prop (w'.lo = 0 ∧ w'.lo + n - w'.lo = s.toList.length) instDecidableAnd
        (x.toList = s.toList)
        (x.toList = List.take (w'.lo + n - w'.lo) (List.drop w'.lo s.toList))) :
    u.hi ≤ x.toList.length :=
  h0.2 ▸ kdf_hi_le_take z h1 h2 hw ht

private theorem kdf_sub_hi {r_data : Slice UInt8} {a b c d e f n : Nat}
    {w' : Window a b} {u : Window c d} {v : Window e f} (z : Window v.lo v.hi)
    (hv : v.lo = u.lo ∧ v.hi = u.hi) (hu : u.lo = 0 ∧ u.hi = w'.lo + n - w'.lo)
    (hw : w'.lo ≤ w'.lo + n ∧ w'.lo + n ≤ r_data.toList.length) :
    z.hi ≤ r_data.toList.length := by
  have := z.inside.2.2.1
  omega

private theorem vec_len_eq {α : Type} {s : Slice α} {n : Nat} {v : Vector α n}
    (h : s.toList = v.toList) : s.toList.length = n := by
  rw [h, Vector.length_toList]

private theorem win_sub_lo {a b : Nat} (u : Window a b) : a ≤ u.lo := u.inside.1
private theorem win_sub_mid {a b : Nat} (u : Window a b) : u.lo ≤ u.hi := u.inside.2.1
private theorem kdf_take_ok {r_data : Slice UInt8} {r : Window 0 r_data.toList.length}
    {a b n : Nat} {u : Window a b} (v : Window r.lo r.hi)
    (hv : u.lo = v.lo ∧ u.hi = v.hi) (hle : ¬v.hi - v.lo < n) :
    u.lo ≤ u.lo + n ∧ u.lo + n ≤ r_data.toList.length := by
  have := v.inside
  have := r.inside
  omega

private theorem kdf_not_overflow {r_data : Slice UInt8} {r : Window 0 r_data.toList.length}
    {a b n : Nat} {u : Window a b} (v : Window r.lo r.hi)
    (hv : u.lo = v.lo ∧ u.hi = v.hi) (hle : ¬v.hi - v.lo < n)
    (hneg : ¬u.lo + n < 4294967295 + 1) : False := by
  have := v.inside
  have := r.inside
  have := (slice_le_max r_data).2
  omega

private theorem kdf_not_overflow_self {r_data : Slice UInt8} {r : Window 0 r_data.toList.length}
    {n : Nat} (v : Window r.lo r.hi) (hle : ¬v.hi - v.lo < n)
    (hneg : ¬v.lo + n < 4294967295 + 1) : False := by
  have := v.inside
  have := r.inside
  have := (slice_le_max r_data).2
  omega

private theorem kdf_not_take_ok_self {r_data : Slice UInt8} {r : Window 0 r_data.toList.length}
    {n : Nat} (v : Window r.lo r.hi) (hle : ¬v.hi - v.lo < n)
    (hneg : ¬(v.lo ≤ v.lo + n ∧ v.lo + n ≤ r_data.toList.length)) : False := by
  have := v.inside
  have := r.inside
  exact hneg ⟨by omega, by omega⟩

private theorem kdf_not_take_ok {r_data : Slice UInt8} {r : Window 0 r_data.toList.length}
    {a b n : Nat} {u : Window a b} (v : Window r.lo r.hi)
    (hv : u.lo = v.lo ∧ u.hi = v.hi) (hle : ¬v.hi - v.lo < n)
    (hneg : ¬(u.lo ≤ u.lo + n ∧ u.lo + n ≤ r_data.toList.length)) : False :=
  hneg (kdf_take_ok v hv hle)

private theorem kdf_be4_lt {P : UInt64 → Prop} {Q R : Prop} {v : UInt64} {r : Result PUnit UInt64}
    (h : ((∀ w, r = ok w → P w ∧ w < 2 ^ 32) ∧ Q) ∧ R)
    (hok : r = ok v) : v.toNat < 4294967296 := by
  have hlt := (h.1.1 v hok).2
  rwa [UInt64.lt_iff_toNat_lt, kdf_pow32] at hlt

private theorem kdf_lo_le2 {a b c d e f : Nat}
    {u : Window a b} {vm : Window c d} {v : Window e f}
    (z : Window v.lo v.hi) (h1 : v.lo = vm.lo ∧ v.hi = vm.hi)
    (h2 : vm.lo = u.lo ∧ vm.hi = u.hi) : u.lo ≤ z.lo :=
  h2.1 ▸ h1.1 ▸ z.inside.1

private theorem kdf_hi_le2 {a b c d e f : Nat}
    {u : Window a b} {vm : Window c d} {v : Window e f}
    (z : Window v.lo v.hi) (h1 : v.lo = vm.lo ∧ v.hi = vm.hi)
    (h2 : vm.lo = u.lo ∧ vm.hi = u.hi) : z.hi ≤ u.hi :=
  h2.2 ▸ h1.2 ▸ z.inside.2.2.1

private theorem kdf_lo_le_r {r_data : Slice UInt8} {r : Window 0 r_data.toList.length}
    {c d : Nat} {v : Window c d} (vm : Window r.lo r.hi)
    (z : Window v.lo v.hi) (h : v.lo = vm.lo ∧ v.hi = vm.hi) : r.lo ≤ z.lo :=
  Nat.le_trans vm.inside.1 (h.1 ▸ z.inside.1)

private theorem kdf_hi_le_r {r_data : Slice UInt8} {r : Window 0 r_data.toList.length}
    {c d : Nat} {v : Window c d} (vm : Window r.lo r.hi)
    (z : Window v.lo v.hi) (h : v.lo = vm.lo ∧ v.hi = vm.hi) : z.hi ≤ r.hi :=
  Nat.le_trans (h.2 ▸ z.inside.2.2.1) vm.inside.2.2.1

private theorem kdf_hi_le_data {r_data : Slice UInt8} {r : Window 0 r_data.toList.length}
    {c d : Nat} {v : Window c d} (vm : Window r.lo r.hi)
    (z : Window v.lo v.hi) (h : v.lo = vm.lo ∧ v.hi = vm.hi) : z.hi ≤ r_data.toList.length :=
  Nat.le_trans (kdf_hi_le_r vm z h) r.inside.2.2.1

private theorem kdf_hi_le_len_r {r_data : Slice UInt8} {r : Window 0 r_data.toList.length}
    {a b : Nat} (u : Window a b) (vm : Window r.lo r.hi) (h : u.lo = vm.lo ∧ u.hi = vm.hi) :
    u.hi ≤ r_data.toList.length :=
  Nat.le_trans (h.2 ▸ vm.inside.2.2.1) r.inside.2.2.1

private theorem kdf_lo_le {a b c d : Nat} {u : Window a b} {v : Window c d}
    (z : Window v.lo v.hi) (h : v.lo = u.lo ∧ v.hi = u.hi) : u.lo ≤ z.lo :=
  h.1 ▸ z.inside.1

private theorem kdf_hi_le {a b c d : Nat} {u : Window a b} {v : Window c d}
    (z : Window v.lo v.hi) (h : v.lo = u.lo ∧ v.hi = u.hi) : z.hi ≤ u.hi :=
  h.2 ▸ z.inside.2.2.1

private theorem kdf_add_sub_le {a n len : Nat} (h : a ≤ a + n ∧ a + n ≤ len) :
    a + (a + n - a) ≤ len := by
  omega

private theorem kdf_sub_le_len {a n len : Nat} (h : a ≤ a + n ∧ a + n ≤ len) :
    a + n - a ≤ len :=
  Nat.le_trans (Nat.sub_le _ _) h.2

private theorem kdf_lo_le_add {r_data : Slice UInt8} {r : Window 0 r_data.toList.length}
    {n : Nat} (u : Window r.lo r.hi) : r.lo ≤ u.lo + n :=
  Nat.le_trans u.inside.1 (Nat.le_add_right _ _)

private theorem kdf_add_le_hi {r_data : Slice UInt8} {r : Window 0 r_data.toList.length}
    {n : Nat} (u : Window r.lo r.hi) (h : ¬u.hi - u.lo < n) : u.lo + n ≤ u.hi := by
  have := u.inside
  omega

private theorem kdf_win_hi {r_data : Slice UInt8} {r : Window 0 r_data.toList.length}
    (u : Window r.lo r.hi) : u.hi ≤ r_data.toList.length :=
  Nat.le_trans u.inside.2.2.1 r.inside.2.2.1

private theorem kdf_eq_none_lp {bs tail : List UInt8} {s1 s2 : Slice UInt8}
    {a b c d : Nat} {u : Window a b} {v : Window c d}
    (hlp : lengthPrefixed maxKdfNameLen bs = some (Window.rest s1 u, tail))
    (hu : v.lo = u.lo ∧ v.hi = u.hi)
    (hname : Window.rest s1 v = s2.toList)
    (hlit : s2.toList = (#b"none").toList) :
    lengthPrefixed maxKdfNameLen bs = some (noneBytes, tail) := by
  have h : Window.rest s1 u = noneBytes := by
    rw [show Window.rest s1 u = Window.rest s1 v by simp only [Window.rest, hu.1, hu.2]]
    exact hname.trans hlit
  rwa [h] at hlp

private theorem kdf_eq_bcrypt_lp {bs tail : List UInt8} {r_data s1 s1' s2 : Slice UInt8}
    {a b c d e f g h i j n : Nat}
    {u0 : Window a b} {u : Window c d} {v1 : Window e f} {b1 : Window v1.lo v1.hi}
    {v2 : Window g h} {v3 : Window i j}
    (hlp : lengthPrefixed maxKdfNameLen bs = some (Window.rest s1 u, tail))
    (_hu : u.lo = 0 ∧ u.hi = u0.lo + n - u0.lo)
    (ht1 :
      @ite Prop (u0.lo = 0 ∧ u0.lo + n - u0.lo = r_data.toList.length) instDecidableAnd
        (s1.toList = r_data.toList)
        (s1.toList = List.take (u0.lo + n - u0.lo) (List.drop u0.lo r_data.toList)))
    (ht2 :
      @ite Prop (u0.lo = 0 ∧ u0.lo + n - u0.lo = r_data.toList.length) instDecidableAnd
        (s1'.toList = r_data.toList)
        (s1'.toList = List.take (u0.lo + n - u0.lo) (List.drop u0.lo r_data.toList)))
    (h1 : v1.lo = u.lo ∧ v1.hi = u.hi)
    (hs1 : b1 = v1.start)
    (h2 : v2.lo = b1.lo ∧ v2.hi = b1.hi)
    (h3 : v3.lo = v2.lo ∧ v3.hi = v2.hi)
    (hname : Window.rest s1' v3 = s2.toList)
    (hlit : s2.toList = (#b"bcrypt").toList) :
    lengthPrefixed maxKdfNameLen bs = some (bcryptBytes, tail) := by
  have hs_eq : s1.toList = s1'.toList := by
    by_cases hc : u0.lo = 0 ∧ u0.lo + n - u0.lo = r_data.toList.length
    · rw [show @ite Prop _ instDecidableAnd _ _ = (s1.toList = r_data.toList)
        from ite_eq_left hc] at ht1
      rw [show @ite Prop _ instDecidableAnd _ _ = (s1'.toList = r_data.toList)
        from ite_eq_left hc] at ht2
      exact ht1.trans ht2.symm
    · rw [show @ite Prop _ instDecidableAnd _ _ = _ from ite_eq_right hc] at ht1 ht2
      exact ht1.trans ht2.symm
  subst hs1
  have h : Window.rest s1 u = bcryptBytes := by
    rw [show Window.rest s1 u = Window.rest s1' v3 by
      simp only [Window.rest, Window.start_lo, Window.start_hi, hs_eq, h3.1, h3.2,
        h2.1, h2.2, h1.1, h1.2]]
    exact hname.trans hlit
  rwa [h] at hlp

private theorem kdf_slice_eq_ite {r_data s1 s2 : Slice UInt8} {a b n : Nat} {u0 : Window a b}
    (ht1 :
      @ite Prop (u0.lo = 0 ∧ u0.lo + n - u0.lo = r_data.toList.length) instDecidableAnd
        (s1.toList = r_data.toList)
        (s1.toList = List.take (u0.lo + n - u0.lo) (List.drop u0.lo r_data.toList)))
    (ht2 :
      @ite Prop (u0.lo = 0 ∧ u0.lo + n - u0.lo = r_data.toList.length) instDecidableAnd
        (s2.toList = r_data.toList)
        (s2.toList = List.take (u0.lo + n - u0.lo) (List.drop u0.lo r_data.toList))) :
    s1.toList = s2.toList := by
  by_cases hc : u0.lo = 0 ∧ u0.lo + n - u0.lo = r_data.toList.length
  · rw [show @ite Prop _ instDecidableAnd _ _ = (s1.toList = r_data.toList)
      from ite_eq_left hc] at ht1
    rw [show @ite Prop _ instDecidableAnd _ _ = (s2.toList = r_data.toList)
      from ite_eq_left hc] at ht2
    exact ht1.trans ht2.symm
  · rw [show @ite Prop _ instDecidableAnd _ _ = _ from ite_eq_right hc] at ht1 ht2
    exact ht1.trans ht2.symm

private theorem kdf_be4_eq_nil {s1 s2 : Slice UInt8} {a b c d e f g h : Nat}
    {u1 : Window a b} {um : Window g h} {u2 : Window c d}
    {b2 : Window u2.lo u2.hi} {v : Window e f} {z : UInt64}
    (hbe : be4 (Window.rest s2 u2) = some (z.toNat, Window.rest s2 b2))
    (hs : s1.toList = s2.toList)
    (hu1 : um.lo = u1.lo ∧ um.hi = u1.hi)
    (hu2 : u2.lo = um.lo ∧ u2.hi = um.hi)
    (hv : v.lo = b2.lo ∧ v.hi = b2.hi) (hzero : ¬v.hi - v.lo ≠ 0) :
    be4 (Window.rest s1 u1) = some (z.toNat, []) := by
  have hnil : v.hi = v.lo := by have := v.inside; omega
  have h : Window.rest s2 b2 = [] := by simp [Window.rest, show b2.hi = b2.lo by omega]
  rw [h] at hbe
  simpa only [Window.rest, hs, hu2.1, hu2.2, hu1.1, hu1.2] using hbe

private theorem kdf_lp_rw {maxLen : Nat} {s1 s2 : Slice UInt8} {a b c d : Nat}
    {u1 : Window a b} {u2 : Window c d} {salt tail : List UInt8}
    (hlp : lengthPrefixed maxLen (Window.rest s2 u2) = some (salt, tail))
    (hs : s1.toList = s2.toList) (hu : u2.lo = u1.lo ∧ u2.hi = u1.hi) :
    lengthPrefixed maxLen (Window.rest s1 u1) = some (salt, tail) := by
  simpa only [Window.rest, hs, hu.1, hu.2] using hlp

private theorem kdf_eq_lit {s1 s2 : Slice UInt8} {a b : Nat} {u : Window a b}
    {f : Bool} {P : Prop} (hr : f = decide (Window.rest s1 u = s2.toList) ∧ P)
    (ht : f = true) : Window.rest s1 u = s2.toList :=
  of_decide_eq_true (hr.1.symm.trans ht)

private theorem kdf_salt_len {s t : Slice UInt8} (h : s.toList = t.toList) :
    s.len = t.toList.length := by
  simp only [Slice.len, h]

private theorem win_sub_hi {a b : Nat} (u : Window a b) : u.hi ≤ b := u.inside.2.2.1

private theorem win_start_eq {a b : Nat} {v : Window a b} {u : Window v.lo v.hi}
    (h : u = v.start) : u.lo = v.lo ∧ u.hi = v.hi ∧ v.lo ≤ v.hi := by
  subst h
  exact ⟨rfl, rfl, v.inside.2.1⟩

private theorem window_rest_nil {α : Type} {s : Slice α} {a b : Nat} {u : Window a b}
    (h : u.hi = u.lo) : Window.rest s u = [] := by
  simp [Window.rest, h]

private theorem kdf_advance_drop {r_data : Slice UInt8} {a b c d : Nat}
    {u : Window a b} {v : Window c d} {n : Nat}
    (hv : v.lo = u.lo + n ∧ v.hi = u.hi) (_hsub : u.lo + n ≤ u.hi) :
    Window.rest r_data v = List.drop n (Window.rest r_data u) := by
  simp only [Window.rest, hv.1, hv.2, List.drop_take, List.drop_drop]
  congr 1
  omega

private theorem kdf_step_lp {maxLen : Nat} {r_data s_be s_sub : Slice UInt8}
    {a b c d e f g h i j : Nat}
    {u : Window a b} {u_be : Window c d} {b_be : Window u_be.lo u_be.hi}
    {u' : Window e f} {v_sub : Window g h} {z : Window i j} {n : UInt64}
    (hbe : be4 (Window.rest s_be u_be) = some (n.toNat, Window.rest s_be b_be))
    (hs_be : s_be.toList = r_data.toList)
    (hu_be : u_be.lo = u.lo ∧ u_be.hi = u.hi)
    (hu' : u'.lo = b_be.lo ∧ u'.hi = b_be.hi)
    (hmax : ¬maxLen < n.toNat)
    (hlen : ¬u'.hi - u'.lo < n.toNat)
    (hhi : u'.hi ≤ r_data.toList.length)
    (ht :
      @ite Prop (u'.lo = 0 ∧ u'.lo + n.toNat - u'.lo = r_data.toList.length) instDecidableAnd
        (s_sub.toList = r_data.toList)
        (s_sub.toList = List.take (u'.lo + n.toNat - u'.lo) (List.drop u'.lo r_data.toList)))
    (hv : v_sub.lo = 0 ∧ v_sub.hi = u'.lo + n.toNat - u'.lo)
    (hz : z.lo = u'.lo + n.toNat ∧ z.hi = u'.hi) :
    lengthPrefixed maxLen (Window.rest r_data u) =
      some (Window.rest s_sub v_sub, Window.rest r_data z) := by
  have hu'_in := u'.inside
  have hbe' : be4 (Window.rest r_data u) = some (n.toNat, Window.rest r_data u') := by
    simpa only [Window.rest, hs_be, hu_be.1, hu_be.2, hu'.1, hu'.2] using hbe
  have hn_le : n.toNat ≤ u'.hi - u'.lo := by omega
  have htake : Window.rest s_sub v_sub = List.take n.toNat (Window.rest r_data u') := by
    have ht' :
        if u'.lo = 0 ∧ u'.lo + n.toNat - u'.lo = r_data.toList.length
        then s_sub.toList = r_data.toList
        else s_sub.toList =
          List.take (u'.lo + n.toNat - u'.lo) (List.drop u'.lo r_data.toList) := by
      exact ht
    exact window_slice_eq_take ht' hv hn_le hhi
  have hdrop : Window.rest r_data z = List.drop n.toNat (Window.rest r_data u') :=
    kdf_advance_drop hz (by omega)
  have hrlen : (Window.rest r_data u').length = u'.hi - u'.lo := by
    simp only [Window.rest, List.length_take, List.length_drop]
    omega
  rw [lengthPrefixed_eq_some]
  exact ⟨n.toNat, Window.rest r_data u', hbe', by omega, by omega, htake, hdrop⟩

private theorem kdf_lp_zero {maxLen : Nat} {r_data s_be : Slice UInt8}
    {a b c d e f : Nat} {u : Window a b} {u_be : Window c d}
    {b_be : Window u_be.lo u_be.hi} {v : Window e f} {z : UInt64}
    (hbe : be4 (Window.rest s_be u_be) = some (z.toNat, Window.rest s_be b_be))
    (hz : ¬z ≠ 0)
    (hs_be : s_be.toList = r_data.toList)
    (hu_be : u_be.lo = u.lo ∧ u_be.hi = u.hi)
    (hv : v.lo = b_be.lo ∧ v.hi = b_be.hi) :
    lengthPrefixed maxLen (Window.rest r_data u) = some ([], Window.rest r_data v) := by
  have hz0 : z = 0 := Classical.not_not.mp hz
  subst hz0
  have hbe' : be4 (Window.rest r_data u) = some (0, Window.rest r_data v) := by
    simpa only [Window.rest, hs_be, hu_be.1, hu_be.2, hv.1, hv.2, UInt64.toNat_zero] using hbe
  rw [lengthPrefixed_eq_some]
  exact ⟨0, Window.rest r_data v, hbe', Nat.zero_le _, Nat.zero_le _, rfl, rfl⟩

private theorem kdf_none_close {bs mid tail : List UInt8}
    (h1 : lengthPrefixed maxKdfNameLen bs = some (noneBytes, mid))
    (h2 : lengthPrefixed maxKdfOptsLen mid = some ([], tail)) :
    kdfP bs = some (.none, tail) := by
  simp only [kdfP, parser_bind, parser_pure, parser_failure, bindP, h1, h2, ↓reduceIte, pureP]

private theorem kdf_bcrypt_close {bs mid tail opts salt afterSalt : List UInt8}
    {rounds : UInt64}
    (h1 : lengthPrefixed maxKdfNameLen bs = some (bcryptBytes, mid))
    (h2 : lengthPrefixed maxKdfOptsLen mid = some (opts, tail))
    (h3 : lengthPrefixed maxBcryptSaltLen opts = some (salt, afterSalt))
    (h4 : be4 afterSalt = some (rounds.toNat, []))
    (hsalt : 1 ≤ salt.length) (hrounds : 0 < rounds.toNat) :
    kdfP bs = some (.bcrypt salt rounds.toUInt32, tail) := by
  have hne : bcryptBytes ≠ noneBytes := by decide
  have hu32 : UInt32.ofNat rounds.toNat = rounds.toUInt32 := rfl
  have hrt : (UInt32.ofNat rounds.toNat).toNat = rounds.toNat := by
    have hlt := be4_lt h4
    simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  simp only [kdfP, parser_bind, parser_seqRight, parser_pure, parser_failure, bindP, h1, h2, hne,
    ↓reduceIte]
  have hwin : within opts
      (do
        let s ← lengthPrefixed maxBcryptSaltLen
        let r ← u32BE
        guardP (decide (1 ≤ s.length ∧ 0 < r.toNat))
        pure (OpenSshKdf.bcrypt s r)) =
      some (OpenSshKdf.bcrypt salt rounds.toUInt32) := by
    rw [within_some]
    have hrt' : rounds.toUInt32.toNat = rounds.toNat := by
      have hlt := be4_lt h4
      change (UInt32.ofNat rounds.toNat).toNat = rounds.toNat
      simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt]
    simp only [parser_bind, parser_pure, bindP, h3, u32BE, mapP, h4, guardP, hu32, hrt', hsalt,
      hrounds, and_self, decide_true, ↓reduceIte, pureP]
  simp only [parser_bind, parser_pure] at hwin
  simp only [hwin, pureP]


private theorem env_magic_tag {bs mid tail : List UInt8}
    (ht : tag (#b"openssh-key-v1").toList bs = some ((), mid))
    (hu : u8 mid = some (0, tail)) :
    tag openSshMagicBytes bs = some ((), tail) := by
  cases mid with
  | nil => simp [u8] at hu
  | cons b rest =>
    simp only [u8, Option.some.injEq, Prod.mk.injEq] at hu
    rcases hu with ⟨rfl, rfl⟩
    rw [tag_eq_some] at ht
    obtain ⟨sfx, hsfx⟩ := List.isPrefixOf_iff_prefix.mp ht.1
    have hdrop : sfx = 0 :: rest := by
      have := ht.2
      rw [← hsfx, List.drop_left] at this
      exact this.symm
    rw [← hsfx, hdrop]
    simpa only [openSshMagicBytes, List.append_assoc, List.singleton_append] using
      tag_append openSshMagicBytes rest

private theorem env_pubBlobField {bs blob tail pk : List UInt8}
    (hlp : lengthPrefixed maxPubBlobLen bs = some (blob, tail))
    (hdec : decodeEd25519PubBlob blob = some pk) :
    ed25519PubBlobFieldP bs = some (pk, tail) := by
  simp only [ed25519PubBlobFieldP, parser_bind, parser_pure, parser_failure, bindP, hlp, hdec,
    pureP]

private mp def cipherBlockSizeExec (c : OpenSshCipher) ensures result = c.blockSize : usize :=
  match c with
  | .none => openSshMinBlockSize
  | .chacha20Poly1305 => openSshMinBlockSize
  | .aes128Ctr => openSshAesBlockSize
  | .aes192Ctr => openSshAesBlockSize
  | .aes256Ctr => openSshAesBlockSize
  | .aes128Cbc => openSshAesBlockSize
  | .aes192Cbc => openSshAesBlockSize
  | .aes256Cbc => openSshAesBlockSize
  | .aes128Gcm => openSshAesBlockSize
  | .aes256Gcm => openSshAesBlockSize

mp prove cipherBlockSizeExec by
  mp_vcgen
  all_goals
    cases c <;> simp_all [cipherBlockSizeExec.Post, OpenSshCipher.blockSize,
      openSshMinBlockSize, openSshAesBlockSize]

private mp def cipherAuthLenExec (c : OpenSshCipher) ensures result = c.authLen : usize :=
  match c with
  | .aes128Gcm => openSshAeadTagLen
  | .aes256Gcm => openSshAeadTagLen
  | .chacha20Poly1305 => openSshAeadTagLen
  | _ => 0

mp prove cipherAuthLenExec by
  mp_vcgen
  all_goals
    cases c <;> simp_all [cipherAuthLenExec.Post, OpenSshCipher.authLen, openSshAeadTagLen]

private mp def cipherKdfOkExec (c : OpenSshCipher) (k : OpenSshKdfKind) ensures
    result =
      match c, k with
      | .none, .none => true
      | .none, .bcrypt => false
      | _, .none => false
      | _, .bcrypt => true : Bool :=
  match c with
  | .none =>
    match k with
    | .none => true
    | .bcrypt => false
  | _ =>
    match k with
    | .none => false
    | .bcrypt => true

mp prove cipherKdfOkExec by
  mp_vcgen
  all_goals
    cases c <;> cases k <;> simp_all [cipherKdfOkExec.Post]

private theorem c_len_ok {r_data : Slice UInt8} :
    r_data.toList.length ≤ r_data.toList.length ∧ r_data.toList.length ≤ 4294967295 :=
  ⟨Nat.le_refl _, (slice_le_max r_data).2⟩

private theorem c_r_ok {r_data : Slice UInt8} (r : Window 0 r_data.toList.length) :
    r.lo ≤ r.lo ∧ r.lo ≤ r.hi ∧ r.hi ≤ r.hi ∧ r.hi ≤ 4294967295 :=
  ⟨Nat.le_refl _, r.inside.2.1, Nat.le_refl _,
    Nat.le_trans r.inside.2.2.1 (slice_le_max r_data).2⟩

private theorem c_bounds {r_data : Slice UInt8} (r : Window 0 r_data.toList.length) :
    0 ≤ r.lo ∧ r.lo ≤ r.hi ∧ r.hi ≤ r_data.toList.length ∧
      r_data.toList.length ≤ 4294967295 :=
  ⟨r.inside.1, r.inside.2.1, r.inside.2.2.1, (slice_le_max r_data).2⟩

private theorem c_ok {bs : List UInt8} {c0 : OpenSshCipher}
    (h : OpenSshCipher.ofBytes bs = some c0) :
    (∀ c, (ok c0 : Result Unit OpenSshCipher) = ok c →
        OpenSshCipher.ofBytes bs = some c ∧ True) ∧
      ((ok c0 : Result Unit OpenSshCipher) = err () → True) :=
  ⟨fun c hc => by injection hc with hc'; subst hc'; exact ⟨h, trivial⟩, fun h => nomatch h⟩

private theorem c_err {bs : List UInt8} :
    (∀ c, (err () : Result Unit OpenSshCipher) = ok c →
        OpenSshCipher.ofBytes bs = some c ∧ True) ∧
      (True → True) :=
  ⟨(fun _ h => nomatch h), (fun _ => trivial)⟩

private mp def classifyCipherExec (r : &mut Reader UInt8) ensures
    (∀ c, result = ok c → OpenSshCipher.ofBytes r.bytes = some c ∧ r'.bytes = r.bytes) ∧
      (result = err () → True) : Result Unit OpenSshCipher := do
  if readerEq (&mut r) (&"none") then
    return ok .none
  if readerEq (&mut r) (&"aes128-ctr") then
    return ok .aes128Ctr
  if readerEq (&mut r) (&"aes192-ctr") then
    return ok .aes192Ctr
  if readerEq (&mut r) (&"aes256-ctr") then
    return ok .aes256Ctr
  if readerEq (&mut r) (&"aes128-cbc") then
    return ok .aes128Cbc
  if readerEq (&mut r) (&"aes192-cbc") then
    return ok .aes192Cbc
  if readerEq (&mut r) (&"aes256-cbc") then
    return ok .aes256Cbc
  if readerEq (&mut r) (&"aes128-gcm@openssh.com") then
    return ok .aes128Gcm
  if readerEq (&mut r) (&"aes256-gcm@openssh.com") then
    return ok .aes256Gcm
  if readerEq (&mut r) (&"chacha20-poly1305@openssh.com") then
    return ok .chacha20Poly1305
  return err ()

mp prove classifyCipherExec by
  mp_vcgen
  all_goals
    simp_all only [classifyCipherExec.Pre, classifyCipherExec.Post, readerEq.Pre, readerEq.Post,
      Window.start_lo, Window.start_hi, Window.rest, Slice.len, Slice.toList_toVector,
      Vector.toList_mk, Nat.sub_zero, Nat.zero_add, sizeMax_eq,
      and_self, true_and, ↓reduceIte]
  mp_case obligation =>
    exfalso
    omega
  all_goals
    first
    | exact trivial
    | exact Nat.le_refl _
    | decide
    | exact c_len_ok
    | exact c_r_ok r
    | exact c_bounds r
    | exact c_err
    | (apply c_ok
       · have h_match : ∀ {xs : List UInt8} {P : Prop},
             true = decide (List.take (r.hi - r.lo) (List.drop r.lo r_data.toList) = xs) ∧ P →
             List.take (r.hi - r.lo) (List.drop r.lo r_data.toList) = xs :=
           fun hd => of_decide_eq_true hd.1.symm
         have h_hit := h_match (by assumption)
         simp only [OpenSshCipher.ofBytes, OpenSshCipher.nameBytes,
           Vector.toList_mk, h_hit]
         decide
       )

private mp def writeCipherNameExec (w : &mut Writer UInt8) (c : OpenSshCipher) requires
    w.pos + 4 + maxCipherNameLen ≤ w.end ensures
    w'.bytes = w.bytes ++ fmtLengthPrefixed c.nameBytes ∧
      w.pos ≤ w'.pos ∧ w'.pos ≤ w.pos + 68 ∧ w'.end = w.end : Unit := do
  match c with
  | .none => Codec.writeLengthPrefixed (&mut w) (&"none")
  | .aes128Ctr => Codec.writeLengthPrefixed (&mut w) (&"aes128-ctr")
  | .aes192Ctr => Codec.writeLengthPrefixed (&mut w) (&"aes192-ctr")
  | .aes256Ctr => Codec.writeLengthPrefixed (&mut w) (&"aes256-ctr")
  | .aes128Cbc => Codec.writeLengthPrefixed (&mut w) (&"aes128-cbc")
  | .aes192Cbc => Codec.writeLengthPrefixed (&mut w) (&"aes192-cbc")
  | .aes256Cbc => Codec.writeLengthPrefixed (&mut w) (&"aes256-cbc")
  | .aes128Gcm => Codec.writeLengthPrefixed (&mut w) (&"aes128-gcm@openssh.com")
  | .aes256Gcm => Codec.writeLengthPrefixed (&mut w) (&"aes256-gcm@openssh.com")
  | .chacha20Poly1305 => Codec.writeLengthPrefixed (&mut w) (&"chacha20-poly1305@openssh.com")

mp prove writeCipherNameExec by
  mp_vcgen
  all_goals
    try have := w.inside
    try have := w_data.bounded
    simp_all only [writeCipherNameExec.Pre, writeCipherNameExec.Post, writeLengthPrefixed.Pre,
      writeLengthPrefixed.Post, Window.pos, Window.end, Window.start_lo, Window.start_hi,
      Slice.len, Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList,
      Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self, true_and, sizeMax_eq,
      ↓reduceIte, OpenSshCipher.nameBytes, Vector.toList_mk]
  mp_case obligation =>
    exfalso
    omega
  all_goals
    first
    | exact trivial
    | exact Nat.le_refl _
    | decide
    | exact (slice_le_max _).2
    | exact (window_vec_bounds _ _ (by assumption)).2.2.1
    | exact window_vec_bounds _ _ (by assumption)
    | exact window_sub_bounds _ _
    | (simp only [List.length_cons, List.length_nil] at *
       repeat' apply And.intro
       all_goals
         first
         | exact trivial
         | exact Nat.zero_le _
         | (rw [← h_writeLengthPrefixed.1.2.1]; exact h_writeLengthPrefixed.1.1)
         | omega)

private mp def encodeKdfExec (w : &mut Writer UInt8) (kind : OpenSshKdfKind) (salt : &[UInt8])
    (rounds : UInt32) requires
    salt.len ≤ maxBcryptSaltLen ∧
      w.pos + 4 + maxKdfNameLen + 4 + maxKdfOptsLen ≤ w.end ensures
    w'.bytes =
        w.bytes ++
          encodeKdf
            (match kind with
              | .none => .none
              | .bcrypt => .bcrypt salt.toList (UInt32.ofNat rounds)) ∧
      w.pos ≤ w'.pos ∧ w'.pos ≤ w.pos + 54 ∧ w'.end = w.end : Unit := do
  match kind with
  | .none =>
    Codec.writeLengthPrefixed (&mut w) (&"none")
    Codec.writeBE4 (&mut w) 0
  | .bcrypt =>
    Codec.writeLengthPrefixed (&mut w) (&"bcrypt")
    let optsLen : UInt64 := (salt.len + 8).toUInt64
    Codec.writeBE4 (&mut w) optsLen
    Codec.writeLengthPrefixed (&mut w) salt
    Codec.writeBE4 (&mut w) rounds.toUInt64

mp prove encodeKdfExec by
  mp_vcgen
  all_goals
    simp_all only [encodeKdfExec.Pre, encodeKdfExec.Post, writeLengthPrefixed.Pre,
      writeLengthPrefixed.Post, writeBE4.Pre, writeBE4.Post, Window.pos, Window.end,
      Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector, Slice.toList_ofVector,
      Vector.length_toList, Vector.toList_mk, List.length_cons, List.length_nil,
      Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self, true_and, sizeMax_eq,
      Scalar.toNat, id_eq, ↓reduceIte, encodeKdf, fmtLengthPrefixed, noneBytes, bcryptBytes,
      List.append_assoc, UInt64.toNat_ofNat', UInt32.toNat_ofNat', Scalar.bound]
  mp_case obligation =>
    exfalso
    omega
  mp_case post.none =>
    try
      rw [← h_writeBE4.1.2.1, h_writeBE4.1.1,
        ← h_writeLengthPrefixed.1.2.1, h_writeLengthPrefixed.1.1]
      simp only [List.append_assoc, List.append_nil, UInt64.toNat_zero, true_and, and_true]
      rw [h_writeBE4.1.2.1]
      have hbd : ∀ a : Nat,
          a ≤ a + 4 + (1 + 1 + 1 + 1) + 4 ∧ a + 4 + (1 + 1 + 1 + 1) + 4 ≤ a + 54 :=
        fun a => by omega
      exact hbd _
  mp_case post.bcrypt =>
    try
      have _ := (by assumption : Window 0 w_data.toList.length).inside
      have hlt : rounds.toNat < 2 ^ 32 := rounds.toBitVec.isLt
      have hrt : rounds.toUInt64.toNat = rounds.toNat := by simp
      have hmod : (salt.toList.length + 8) % 2 ^ 64 = salt.toList.length + 8 :=
        Nat.mod_eq_of_lt (by omega)
      have hslen : (fmtBE 4 salt.toList.length ++ (salt.toList ++ fmtBE 4 rounds.toNat)).length =
          salt.toList.length + 8 := by
        simp only [List.length_append, length_fmtBE]
        omega
      rw [← h_writeBE4_2.1.2.1, h_writeBE4_2.1.1,
        ← h_writeLengthPrefixed_2.1.2.1, h_writeLengthPrefixed_2.1.1,
        ← h_writeBE4.1.2.1, h_writeBE4.1.1,
        ← h_writeLengthPrefixed.1.2.1, h_writeLengthPrefixed.1.1]
      simp only [List.append_assoc, Nat.mod_eq_of_lt hlt, hrt, hmod, hslen, true_and, and_true]
      rw [h_writeBE4_2.1.2.1]
      have hs := h_pre.1
      have hbd : ∀ a b : Nat, b ≤ 32 →
          a ≤ a + 4 + (1 + 1 + 1 + 1 + 1 + 1) + 4 + 4 + b + 4 ∧
            a + 4 + (1 + 1 + 1 + 1 + 1 + 1) + 4 + 4 + b + 4 ≤ a + 54 :=
        fun a b hb => by omega
      exact hbd _ _ hs
  all_goals
    first
    | exact trivial
    | decide
    | exact Nat.le_refl _
    | exact (slice_le_max _).2
    | (have h1 := (by assumption : Window 0 w_data.toList.length).inside
       have h2 := (slice_le_max w_data).2
       simp only [sizeMax_eq] at h1
       try
         have hlt : rounds.toNat < 2 ^ 32 := rounds.toBitVec.isLt
         have hrt : rounds.toUInt64.toNat = rounds.toNat := by simp
         simp only [hrt]
       try
         have hmod : (salt.toList.length + 8) % 2 ^ 64 = salt.toList.length + 8 :=
           Nat.mod_eq_of_lt (by omega)
         simp only [hmod]
       first
       | exact trivial
       | (repeat' apply And.intro
          all_goals first | exact trivial | exact Nat.zero_le _ | decide | omega)
       | omega)

private mp def encodeOpenSshEnvelopeHeaderExec (w : &mut Writer UInt8) (cipher : OpenSshCipher)
    (kind : OpenSshKdfKind) (salt : &[UInt8]) (rounds : UInt32) requires
    salt.len ≤ maxBcryptSaltLen ∧ w.pos + 256 ≤ w.end ensures
    w'.bytes =
        w.bytes ++ openSshMagicBytes ++ fmtLengthPrefixed cipher.nameBytes ++
          encodeKdf
            (match kind with
              | .none => .none
              | .bcrypt => .bcrypt salt.toList (UInt32.ofNat rounds)) ∧
      w.pos ≤ w'.pos ∧ w'.pos ≤ w.pos + 137 ∧ w'.end = w.end : Unit := do
  Codec.writeBytes (&mut w) (&"openssh-key-v1")
  Codec.writeU8 (&mut w) 0
  writeCipherNameExec (&mut w) cipher
  encodeKdfExec (&mut w) kind salt rounds

mp prove encodeOpenSshEnvelopeHeaderExec by
  mp_vcgen
  all_goals
    simp_all only [encodeOpenSshEnvelopeHeaderExec.Pre, encodeOpenSshEnvelopeHeaderExec.Post,
      writeBytes.Pre, writeBytes.Post, writeU8.Pre, writeU8.Post, writeCipherNameExec.Pre,
      writeCipherNameExec.Post, encodeKdfExec.Pre, encodeKdfExec.Post, Window.pos, Window.end,
      Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector, Slice.toList_ofVector,
      Vector.length_toList, Vector.toList_mk, List.length_cons, List.length_nil,
      Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self, ↓reduceIte, sizeMax_eq]
  mp_case obligation =>
    exfalso
    omega
  all_goals
    first
    | exact trivial
    | decide
    | exact Nat.le_refl _
    | exact (slice_le_max _).2
    | (rw [← h_writeU8.1.2.1, h_writeU8.1.1, ← h_writeBytes.1.2.1, h_writeBytes.1.1]
       simp only [openSshMagicBytes, Vector.toList_mk, List.append_assoc, UInt8.ofNat_toNat]
       repeat' apply And.intro
       all_goals first | exact trivial | omega)
    | (have _h_wi := ‹Window 0 w_data.toList.length›.inside
       have _h_wmax := (slice_le_max w_data).2
       repeat' apply And.intro
       all_goals
         first
         | exact trivial
         | exact Nat.zero_le _
         | decide
         | omega
         | (rw [← h_writeU8.1.2.1, h_writeU8.1.1, ← h_writeBytes.1.2.1, h_writeBytes.1.1]
            simp only [openSshMagicBytes, Vector.toList_mk, List.append_assoc, UInt8.ofNat_toNat]))

private mp def encodeOpenSshEnvelopePubExec (w : &mut Writer UInt8) (pk : &[UInt8]) requires
    pk.len = ed25519PubKeyLen ∧ w.pos + 4 + 4 + ed25519PubBlobLen ≤ w.end ensures
    w'.bytes = w.bytes ++ fmtBE 4 1 ++ fmtLengthPrefixed (encodeEd25519PubBlob pk.toList) ∧
      w'.pos = w.pos + 59 ∧ w'.end = w.end : Unit := do
  Codec.writeBE4 (&mut w) 1
  Codec.writeBE4 (&mut w) ed25519PubBlobLen
  encodeEd25519PubBlobExec (&mut w) pk

mp prove encodeOpenSshEnvelopePubExec by
  mp_vcgen
  all_goals
    simp_all only [encodeOpenSshEnvelopePubExec.Pre, encodeOpenSshEnvelopePubExec.Post,
      writeBE4.Pre, writeBE4.Post, encodeEd25519PubBlobExec.Pre, encodeEd25519PubBlobExec.Post,
      Window.pos, Window.end, Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector,
      Slice.toList_ofVector, Vector.length_toList, Nat.zero_add, Nat.add_zero, Nat.sub_zero,
      and_self, ↓reduceIte, sizeMax_eq]
  all_goals
    first
    | exact trivial
    | decide
    | exact Nat.le_refl _
    | exact (slice_le_max _).2
    | (have _h_wi := ‹Window 0 w_data.toList.length›.inside
       have _h_wmax := (slice_le_max w_data).2
       repeat' apply And.intro
       all_goals
         first
         | exact trivial
         | exact Nat.zero_le _
         | decide
         | omega
         | (have hpk_len : (encodeEd25519PubBlob pk.toList).length = 51 :=
              length_encodeEd25519PubBlob (by dsimp only [ed25519PubKeyLen]; omega)
            rw [← h_encodeEd25519PubBlobExec.1.2.1, h_encodeEd25519PubBlobExec.1.1,
              ← h_writeBE4_2.1.2.1, h_writeBE4_2.1.1,
              ← h_writeBE4.1.2.1, h_writeBE4.1.1]
            simp only [fmtLengthPrefixed, hpk_len, List.append_assoc]
            rfl))

public mp def encodeOpenSshEnvelopeExec (w : &mut Writer UInt8) (cipher : OpenSshCipher)
    (kind : OpenSshKdfKind) (salt pk priv tag : &[UInt8]) (rounds : UInt32) requires
    salt.len ≤ maxBcryptSaltLen ∧ pk.len = ed25519PubKeyLen ∧
      priv.len ≤ maxPrivSectionLen ∧
      tag.len ≤ openSshAeadTagLen ∧ w.pos + maxKeyEnvelopeLen ≤ w.end ensures
    w'.bytes =
        w.bytes ++
          encodeOpenSshEnvelope
            ⟨cipher,
              (match kind with
                | .none => .none
                | .bcrypt => .bcrypt salt.toList (UInt32.ofNat rounds)),
              pk.toList, priv.toList, tag.toList⟩ ∧
      w'.end = w.end : Unit := do
  encodeOpenSshEnvelopeHeaderExec (&mut w) cipher kind salt rounds
  encodeOpenSshEnvelopePubExec (&mut w) pk
  Codec.writeLengthPrefixed (&mut w) priv
  Codec.writeBytes (&mut w) tag

mp prove encodeOpenSshEnvelopeExec by
  mp_vcgen
  all_goals
    simp_all only [encodeOpenSshEnvelopeExec.Pre, encodeOpenSshEnvelopeExec.Post,
      encodeOpenSshEnvelopeHeaderExec.Pre, encodeOpenSshEnvelopeHeaderExec.Post,
      encodeOpenSshEnvelopePubExec.Pre, encodeOpenSshEnvelopePubExec.Post,
      writeLengthPrefixed.Pre, writeLengthPrefixed.Post, writeBytes.Pre, writeBytes.Post,
      Window.pos, Window.end, Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector,
      Slice.toList_ofVector, Vector.length_toList, Nat.zero_add, Nat.add_zero,
      Nat.sub_zero, and_self, ↓reduceIte, sizeMax_eq]
  mp_case obligation =>
    exfalso
    omega
  all_goals
    first
    | exact trivial
    | decide
    | exact Nat.le_refl _
    | exact (slice_le_max _).2
    | (have _h_wi := ‹Window 0 w_data.toList.length›.inside
       have _h_wmax := (slice_le_max w_data).2
       repeat' apply And.intro
       all_goals
         first
         | exact trivial
         | exact Nat.zero_le _
         | decide
         | omega
         | (rw [← h_writeBytes.1.2.1, h_writeBytes.1.1,
              ← h_writeLengthPrefixed.1.2.1, h_writeLengthPrefixed.1.1,
              ← h_encodeOpenSshEnvelopePubExec.1.2.1, h_encodeOpenSshEnvelopePubExec.1.1]
            simp only [encodeOpenSshEnvelope, fmtLengthPrefixed, List.append_assoc]))

private mp def decodeKdfExec (r : &mut Reader UInt8) (saltOut : &mut [UInt8]) requires
    maxBcryptSaltLen ≤ saltOut.len ensures
    (∀ kd, result = ok kd →
        kdfP r.bytes = some (kd.toSpec (saltOut'.toList.take kd.saltLen), r'.bytes) ∧
          kd.saltLen ≤ maxBcryptSaltLen) ∧
      (result = err () → True) : Result Unit KdfData := do
  let nameLen64 := try? readBE4 (&mut r)
  let nameLen : usize := nameLen64.toUsize
  if nameLen > maxKdfNameLen then
    return err ()
  if r.len < nameLen then
    return err ()
  let mut nameR := r.takeReader nameLen
  if readerEq (&mut nameR) (&"none") then
    let optsLen := try? readBE4 (&mut r)
    if optsLen != 0 then
      return err ()
    return ok ⟨.none, 0, 0⟩
  if readerEq (&mut nameR) (&"bcrypt") then
    let optsLen64 := try? readBE4 (&mut r)
    let optsLen : usize := optsLen64.toUsize
    if optsLen > maxKdfOptsLen then
      return err ()
    if r.len < optsLen then
      return err ()
    let mut optsR := r.takeReader optsLen
    let saltLen := try? readLengthPrefixed (&mut optsR) maxBcryptSaltLen (&mut saltOut)
    if saltLen == 0 then
      return err ()
    let rounds64 := try? readBE4 (&mut optsR)
    if rounds64 == 0 then
      return err ()
    if optsR.len != 0 then
      return err ()
    return ok ⟨.bcrypt, saltLen, rounds64.toUInt32⟩
  return err ()

mp prove decodeKdfExec by
  mp_vcgen
  all_goals
    simp only [decodeKdfExec.Pre, decodeKdfExec.Post, readBE4.Pre, readBE4.Post,
      readerEq.Pre, readerEq.Post, readLengthPrefixed.Pre, readLengthPrefixed.Post,
      Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector,
      Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self, ↓reduceIte, sizeMax_eq,
      decide_eq_true_eq, beq_iff_eq, bne_iff_ne, Scalar.toNat, Scalar.bound, id_eq] at *
  all_goals
    try
      first
      | exact kdf_salt_len (by assumption)
      | exact trivial
      | exact kdf_err_close
      | exact slice_le_max _
      | exact slice_bounds_self _
      | exact slice_bounds_zero_self _
      | exact slice_len_eq (by assumption)
      | exact slice_ofVector_bounds _ (by assumption)
      | exact window_bounds_eq _ (by assumption)
      | exact window_sub_bounds_eq _ _ (by assumption)
      | exact window_sub_bounds _ _
      | decide
      | exact kdf_salt_len (by assumption)
  mp_case obligation =>
    exfalso
    first
    | exact (by assumption : ¬Window.lo _ ≤ Window.hi _) (win_sub_mid _)
    | exact False.elim (kdf_not_take_ok _ (by assumption) (by assumption) (by assumption))
    | exact kdf_not_take_ok_self (by assumption) (by assumption) (by assumption)
    | exact kdf_not_overflow _ (by assumption) (by assumption) (by assumption)
    | exact kdf_not_overflow_self (by assumption) (by assumption) (by assumption)
    | (have := kdf_be4_lt (by assumption) (by assumption); omega)
  case post.ok.else.else.then.ok.else =>
    refine And.intro (fun kd hkd => ?_) (fun h => nomatch h)
    injection hkd with hkd'
    subst hkd'
    refine And.intro ?_ (by decide)
    have hbe1 := (h_readBE4.1.1 _ (by assumption)).1
    have hbe2 := (h_readBE4_2.1.1 _ (by assumption)).1
    have hlp1 := by
      apply kdf_step_lp (maxLen := maxKdfNameLen) hbe1
      all_goals first | assumption | exact kdf_win_hi _
    have hname := kdf_eq_lit h_readerEq h_then
    have hlp2 := by
      apply kdf_lp_zero (maxLen := maxKdfOptsLen) hbe2
      all_goals assumption
    exact kdf_none_close (kdf_eq_none_lp hlp1 (by assumption) hname (by assumption)) hlp2
  case post.ok.else.else.else.then.ok.else.else.ok.else.ok.else.else =>
    refine And.intro (fun kd hkd => ?_) (fun h => nomatch h)
    injection hkd with hkd'
    subst hkd'
    have hbe1 := (h_readBE4.1.1 _ (by assumption)).1
    have hbe2 := (h_readBE4_2.1.1 _ (by assumption)).1
    have hbe3 := (h_readBE4_3.1.1 _ (by assumption)).1
    have hlp_s := (h_readLengthPrefixed.1.1 _ (by assumption)).1
    have hsalt_max := (h_readLengthPrefixed.1.1 _ (by assumption)).2.1
    refine And.intro ?_ hsalt_max
    have hlp1 := by
      apply kdf_step_lp (maxLen := maxKdfNameLen) hbe1
      all_goals first | assumption | exact kdf_win_hi _
    have hlp2 := by
      apply kdf_step_lp (maxLen := maxKdfOptsLen) hbe2
      all_goals first | assumption | exact kdf_win_hi _
    have hname := kdf_eq_lit h_readerEq_2 h_then
    have hlp_s' :=
      kdf_lp_rw hlp_s (kdf_slice_eq_ite (by assumption) (by assumption)) (by assumption)
    have ha : ∀ {n m : Nat} {v : Vector UInt8 m}, a.toList = v.toList →
        List.take n a.toList = List.take n v.toList := fun h => by rw [h]
    dsimp only [KdfData.toSpec]
    rw [ha (by assumption)]
    apply kdf_bcrypt_close (by
      apply kdf_eq_bcrypt_lp hlp1 (by assumption) (by assumption) (by assumption)
        (by assumption) h_readerEq.2 (by assumption) (by assumption) hname
        (by assumption)) hlp2 hlp_s'
    · exact kdf_be4_eq_nil hbe3 (kdf_slice_eq_ite (by assumption) (by assumption))
        (by assumption) (by assumption) (by assumption) (by assumption)
    · exact (by
        have hpos : ∀ {n : Nat} {ys : List UInt8}, ¬n = 0 → n ≤ ys.length →
            1 ≤ (ys.take n).length := fun hn hle => by rw [List.length_take]; omega
        exact hpos (by assumption) (by
          rw [Vector.length_toList]
          exact (h_readLengthPrefixed.1.1 _ (by assumption)).2.2))
    · exact (by
        have hpos : ∀ {z : UInt64}, ¬z = 0 → 0 < z.toNat := fun hz =>
          Nat.pos_of_ne_zero fun h0 => hz (UInt64.toNat_inj.mp (by simpa using h0))
        exact hpos (by assumption))
  mp_case post =>
    repeat' apply And.intro
    all_goals
      try
        first
        | exact kdf_err_close.1
        | exact (fun _h : (err () : Result Unit KdfData) = err () => trivial)
        | exact (fun h : (ok _ : Result Unit KdfData) = err () => nomatch h)
        | exact (fun _ => trivial)
        | exact kdf_salt_len (by assumption)
        | exact (slice_le_max r_data).2
        | exact (slice_le_max _).2
        | exact Nat.zero_le _
        | exact Nat.le_refl _
        | decide
        | exact rfl
        | exact win_sub_lo _
        | exact win_sub_mid _
        | exact win_sub_hi _
        | exact kdf_lo_le _ (by assumption)
        | exact kdf_hi_le _ (by assumption)
        | exact kdf_lo_le2 _ (by assumption) (by assumption)
        | exact kdf_hi_le2 _ (by assumption) (by assumption)
        | exact kdf_lo_le_r _ _ (by assumption)
        | exact kdf_hi_le_r _ _ (by assumption)
        | exact kdf_hi_le_data _ _ (by assumption)
        | exact kdf_hi_le_len_r _ _ (by assumption)
        | exact Nat.le_trans r.inside.2.2.1 (slice_le_max r_data).2
        | exact Nat.le_trans (kdf_win_hi _) (slice_le_max r_data).2
        | exact Nat.le_trans (kdf_hi_le_data _ _ (by assumption)) (slice_le_max r_data).2
        | exact Nat.le_trans (kdf_hi_le_len_r _ _ (by assumption)) (slice_le_max r_data).2
        | exact kdf_add_sub_le (by assumption)
        | exact kdf_sub_le_len (by assumption)
        | exact kdf_lo_le_add _
        | exact kdf_add_le_hi _ (by assumption)
        | exact Nat.le_trans (kdf_sub_le_len (by assumption)) (slice_le_max r_data).2
        | exact Nat.le_trans (kdf_add_le_hi _ (by assumption)) (kdf_win_hi _)
  all_goals
    first
    | exact fun _ h => nomatch h
    | (apply kdf_ofVec_len; assumption)
    | (apply kdf_sub_le_len; assumption)
    | (apply kdf_sub_le_take <;> assumption)
    | (apply kdf_hi_le_data2 <;> assumption)
    | (apply kdf_hi_le_take <;> assumption)
    | (apply kdf_hi_le_data3 <;> assumption)
    | (apply kdf_hi_le_take2 <;> assumption)
    | (simp_all only [Window.start_lo, Window.start_hi]
       first
       | (apply kdf_sub_le_take <;> assumption)
       | exact kdf_sub_le_len (by assumption)
       | (repeat' apply kdf_hi_le_by_win
          have hlen := kdf_take_len_eq (by assumption) (by assumption)
          omega))

private theorem env_ok_close {raw r2 r3 r4 r5 r6 r7 : List UInt8}
    {cipher : OpenSshCipher} {cBytes : List UInt8} {kdf : OpenSshKdf}
    {pk priv tagBytes : List UInt8}
    (hlen : raw.length ≤ maxKeyEnvelopeLen)
    (htag : tag openSshMagicBytes raw = some ((), r2))
    (hc_lp : lengthPrefixed maxCipherNameLen r2 = some (cBytes, r3))
    (hc_of : OpenSshCipher.ofBytes cBytes = some cipher)
    (hkdf : kdfP r3 = some (kdf, r4))
    (hck : cipherKdfOk cipher kdf = true)
    (hnk : be4 r4 = some (1, r5))
    (hpk : ed25519PubBlobFieldP r5 = some (pk, r6))
    (hpriv : lengthPrefixed maxPrivSectionLen r6 = some (priv, r7))
    (hpmin : openSshCheckintsBytes ≤ priv.length)
    (hpmod : priv.length % cipher.blockSize = 0)
    (htake : take cipher.authLen r7 = some (tagBytes, [])) :
    decodeOpenSshEnvelope raw = some ⟨cipher, kdf, pk, priv, tagBytes⟩ := by
  simp only [decodeOpenSshEnvelope, hlen, ↓reduceIte]
  rw [within_some]
  simp only [openSshEnvelopeP, parser_bind, parser_seqRight, parser_pure, parser_failure,
    seqRightP, bindP, htag, hc_lp, hc_of, hkdf, guardP, hck,
    hnk, beq_self_eq_true, hpk, hpriv, hpmin, hpmod, and_self, decide_true, ↓reduceIte,
    htake, pureP]

private theorem env_cipherKdfOk_eq {c : OpenSshCipher} {kd : KdfData} {salt : List UInt8}
    (h : (match c, kd.kind with
      | .none, .none => true | .none, .bcrypt => false
      | _, .none => false | _, .bcrypt => true) = true) :
    cipherKdfOk c (kd.toSpec salt) = true := by
  cases c <;> cases hk : kd.kind <;> simp_all [cipherKdfOk, KdfData.toSpec]

private theorem env_tag_take {bs out : List UInt8} {n len : Nat}
    (hl : n = bs.length) (heq : len = bs.length) (hdrop : out.take n = bs) :
    take len bs = some (out.take n, []) := by
  subst hl heq
  simp only [take, Nat.le_refl, ↓reduceIte, List.take_length, List.drop_length, hdrop]

private theorem env_priv_len_eq {n m : Nat} {v : Vector UInt8 m} (h : n ≤ m) :
    (v.toList.take n).length = n := by
  rw [List.length_take, Vector.length_toList]
  omega

private theorem env_auth_le {c : OpenSshCipher} : c.authLen ≤ openSshAeadTagLen := by
  cases c <;> decide

private theorem env_len_ge32 {s t : Slice UInt8} (h1 : 32 ≤ t.toList.length)
    (h2 : s.toList = t.toList) : 32 ≤ s.toList.length := by
  have := congrArg List.length h2
  omega

private theorem env_r_hi_max {s : Slice UInt8} {a b : Nat} {u : Window 0 s.toList.length}
    (v : Window u.lo u.hi) {w : Window a b} (h : w.lo = v.lo ∧ w.hi = v.hi) :
    w.hi ≤ 4294967295 := by
  have := v.inside.2.2.1
  have := u.inside.2.2.1
  have := (slice_le_max s).2
  omega

private theorem env_magic_tag_rw {r_data s1 s2 : Slice UInt8} {a b c d e f g h : Nat}
    {r : Window 0 r_data.toList.length} {u1 : Window a b} {b1 : Window u1.lo u1.hi}
    {u1' : Window c d} {u2 : Window e f} {b2 : Window u2.lo u2.hi} {v : Window g h}
    {nul : UInt8}
    (ht : tag (#b"openssh-key-v1").toList (Window.rest s1 u1) = some ((), Window.rest s1 b1))
    (hs1 : s1.toList = r_data.toList) (hu1 : u1.lo = r.lo ∧ u1.hi = r.hi)
    (hu1' : u1'.lo = b1.lo ∧ u1'.hi = b1.hi)
    (hu : u8 (Window.rest s2 u2) = some (nul, Window.rest s2 b2))
    (hs2 : s2.toList = r_data.toList) (hu2 : u2.lo = u1'.lo ∧ u2.hi = u1'.hi)
    (hv : v.lo = b2.lo ∧ v.hi = b2.hi) (hnul : ¬nul ≠ 0) :
    tag openSshMagicBytes (Window.rest r_data r) = some ((), Window.rest r_data v) := by
  have hn0 : nul = 0 := Classical.not_not.mp hnul
  subst hn0
  have ht' : tag (#b"openssh-key-v1").toList (Window.rest r_data r) =
      some ((), Window.rest r_data u1') := by
    simpa only [Window.rest, hs1, hu1.1, hu1.2, hu1'.1, hu1'.2] using ht
  have hu' : u8 (Window.rest r_data u1') = some (0, Window.rest r_data v) := by
    simpa only [Window.rest, hs2, hu2.1, hu2.2, hv.1, hv.2] using hu
  exact env_magic_tag ht' hu'

private theorem env_rest_rw {s1 s2 : Slice UInt8} {a b c d : Nat}
    {u1 : Window a b} {u2 : Window c d} (hs : s1.toList = s2.toList)
    (hu : u1.lo = u2.lo ∧ u1.hi = u2.hi) : Window.rest s1 u1 = Window.rest s2 u2 := by
  simp only [Window.rest, hs, hu.1, hu.2]

private theorem env_be4_one_rw {r_data s : Slice UInt8} {a b c d e f : Nat}
    {u : Window a b} {u_be : Window c d} {b_be : Window u_be.lo u_be.hi} {v : Window e f}
    {z : UInt64} (hbe : be4 (Window.rest s u_be) = some (z.toNat, Window.rest s b_be))
    (hs : s.toList = r_data.toList) (hu : u_be.lo = u.lo ∧ u_be.hi = u.hi)
    (hv : v.lo = b_be.lo ∧ v.hi = b_be.hi) (h1 : ¬z ≠ 1) :
    be4 (Window.rest r_data u) = some (1, Window.rest r_data v) := by
  have hz : z = 1 := Classical.not_not.mp h1
  subst hz
  simpa only [Window.rest, hs, hu.1, hu.2, hv.1, hv.2, UInt64.toNat_one] using hbe

private theorem env_kdf_rw {r_data s : Slice UInt8} {a b c d e f : Nat}
    {u : Window a b} {u_k : Window c d} {b_k : Window u_k.lo u_k.hi} {v : Window e f}
    {k : OpenSshKdf}
    (hk : kdfP (Window.rest s u_k) = some (k, Window.rest s b_k))
    (hs : s.toList = r_data.toList) (hu : u_k.lo = u.lo ∧ u_k.hi = u.hi)
    (hv : v.lo = b_k.lo ∧ v.hi = b_k.hi) :
    kdfP (Window.rest r_data u) = some (k, Window.rest r_data v) := by
  simpa only [Window.rest, hs, hu.1, hu.2, hv.1, hv.2] using hk

private theorem env_lp_out_rw {maxLen : Nat} {r_data s : Slice UInt8} {a b c d e f : Nat}
    {u : Window a b} {u_l : Window c d} {b_l : Window u_l.lo u_l.hi} {v : Window e f}
    {payload : List UInt8}
    (hlp : lengthPrefixed maxLen (Window.rest s u_l) = some (payload, Window.rest s b_l))
    (hs : s.toList = r_data.toList) (hu : u_l.lo = u.lo ∧ u_l.hi = u.hi)
    (hv : v.lo = b_l.lo ∧ v.hi = b_l.hi) :
    lengthPrefixed maxLen (Window.rest r_data u) = some (payload, Window.rest r_data v) := by
  simpa only [Window.rest, hs, hu.1, hu.2, hv.1, hv.2] using hlp

private theorem env_take_eq {s1 s2 : Slice UInt8} {a b c d e f : Nat}
    {u : Window a b} {b_c : Window u.lo u.hi} {v : Window c d}
    {w_end : Window e f} {n len : Nat} {out : List UInt8}
    (hs : s1.toList = s2.toList)
    (hcopy : n = (Window.rest s1 u).length ∧ out.take n = Window.rest s1 u)
    (hempty : Window.rest s1 b_c = [])
    (h1 : len = n) (h2 : w_end.lo = b_c.lo ∧ w_end.hi = b_c.hi)
    (hv : u.lo = v.lo ∧ u.hi = v.hi) :
    take len (Window.rest s2 v) = some (out.take n, []) ∧ Window.rest s2 w_end = [] := by
  have hrest : Window.rest s1 u = Window.rest s2 v := env_rest_rw hs hv
  have hend : Window.rest s2 w_end = [] := by
    rw [env_rest_rw hs.symm h2, hempty]
  exact ⟨env_tag_take (hrest ▸ hcopy.1)
    (h1.trans (hrest ▸ hcopy.1)) (hrest ▸ hcopy.2), hend⟩

public mp def decodeOpenSshEnvelopeExec (r : &mut Reader UInt8)
    (saltOut pkOut privOut tagOut : &mut [UInt8]) requires
    maxBcryptSaltLen ≤ saltOut.len ∧ ed25519PubKeyLen ≤ pkOut.len ∧
      maxPrivSectionLen ≤ privOut.len ∧ openSshAeadTagLen ≤ tagOut.len ensures
    (∀ d, result = ok d →
        decodeOpenSshEnvelope r.bytes =
          some (d.toSpec (saltOut'.toList.take d.saltLen)
            (pkOut'.toList.take ed25519PubKeyLen)
            (privOut'.toList.take d.privLen)
            (tagOut'.toList.take d.tagLen)) ∧
          d.saltLen ≤ maxBcryptSaltLen ∧ d.privLen ≤ maxPrivSectionLen ∧
          d.tagLen ≤ openSshAeadTagLen ∧ r'.bytes = []) ∧
      (result = err () → True) : Result Unit OpenSshEnvelopeData := do
  if r.len > maxKeyEnvelopeLen then
    return err ()
  try? expectTag (&mut r) (&"openssh-key-v1")
  let nul := try? readU8 (&mut r)
  if nul != 0 then
    return err ()
  let cLen64 := try? readBE4 (&mut r)
  let cLen : usize := cLen64.toUsize
  if cLen > maxCipherNameLen then
    return err ()
  if r.len < cLen then
    return err ()
  let mut cR := r.takeReader cLen
  let cipher := try? classifyCipherExec (&mut cR)
  let kd := try? decodeKdfExec (&mut r) (&mut saltOut)
  if !cipherKdfOkExec cipher kd.kind then
    return err ()
  let nkeys := try? readBE4 (&mut r)
  if nkeys != 1 then
    return err ()
  let blobLen64 := try? readBE4 (&mut r)
  let blobLen : usize := blobLen64.toUsize
  if blobLen > maxPubBlobLen then
    return err ()
  if r.len < blobLen then
    return err ()
  let mut blobR := r.takeReader blobLen
  try? decodeEd25519PubBlobExec (&mut blobR) (&mut pkOut)
  let privLen := try? readLengthPrefixed (&mut r) maxPrivSectionLen (&mut privOut)
  let bs := cipherBlockSizeExec cipher
  if privLen < openSshCheckintsBytes || privLen % bs != 0 then
    return err ()
  let needTag := cipherAuthLenExec cipher
  if r.len != needTag then
    return err ()
  let tagLen := try? copyToSlice (&mut r) (&mut tagOut)
  return ok ⟨cipher, kd.kind, kd.saltLen, kd.rounds, privLen, tagLen⟩

private theorem neg_true (h : ¬True) : False := h trivial

private theorem neg_self_bounds {n : Nat} (h : ¬(0 ≤ n ∧ n ≤ n)) : False :=
  h ⟨Nat.zero_le _, Nat.le_refl _⟩

private theorem neg_win_mid {a b : Nat} {w : Window a b} (h : ¬w.lo ≤ w.hi) : False :=
  h (win_sub_mid w)

private theorem neg_be4_max {P : UInt64 → Prop} {Q R : Prop} {v : UInt64}
    {r : Result PUnit UInt64}
    (hneg : ¬v.toNat ≤ 4294967295)
    (h : ((∀ w, r = ok w → P w ∧ w < 2 ^ 32) ∧ Q) ∧ R)
    (hok : r = ok v) : False :=
  hneg (Nat.le_of_lt_succ (kdf_be4_lt h hok))

private theorem cipher_blockSize_ne_zero {c : OpenSshCipher} {r : Nat}
    (hz : ¬¬r = 0) (hr : r = c.blockSize) : False := by
  have hpos : c.blockSize ≠ 0 := by
    cases c <;> simp [OpenSshCipher.blockSize, openSshMinBlockSize, openSshAesBlockSize]
  exact hz (hr.symm ▸ hpos)

private theorem env_raw_len_le {r_data : Slice UInt8} {r : Window 0 r_data.toList.length}
    (h : ¬decide (1024 < r.hi - r.lo) = true) :
    (Window.rest r_data r).length ≤ maxKeyEnvelopeLen := by
  simp only [Window.rest, List.length_take, List.length_drop, maxKeyEnvelopeLen]
  exact Nat.le_trans (Nat.min_le_left _ _)
    (Nat.le_of_not_gt (by simpa [decide_eq_true_eq] using h))

private theorem env_lp_list {maxLen : Nat} {d xs : List UInt8} {lo hi n : Nat}
    (hbe : be4 xs = some (n, List.take (hi - lo) (List.drop lo d)))
    (hmax : ¬maxLen < n) (hn : ¬hi - lo < n) (hhi : hi ≤ d.length) :
    lengthPrefixed maxLen xs =
      some (List.take n (List.drop lo d), List.take (hi - (lo + n)) (List.drop (lo + n) d)) := by
  have h1 : n ≤ hi - lo := Nat.le_of_not_gt hn
  have h2 : n ≤ min (hi - lo) (d.length - lo) := by omega
  have htake : take n (List.take (hi - lo) (List.drop lo d)) =
      some (List.take n (List.drop lo d), List.take (hi - (lo + n)) (List.drop (lo + n) d)) := by
    simp only [take, List.length_take, List.length_drop, h2, ↓reduceIte,
      List.take_take, Nat.min_eq_left h1, List.drop_take, List.drop_drop,
      show hi - lo - n = hi - (lo + n) by omega]
  have hle : decide (n ≤ maxLen) = true := decide_eq_true (Nat.le_of_not_gt hmax)
  have hwithin :
      within (List.take n (List.drop lo d)) rest = some (List.take n (List.drop lo d)) :=
    (within_some _ _ _).mpr rfl
  unfold lengthPrefixed framed
  dsimp only [bindP, seqRightP, guardP, pureP]
  rw [hbe]
  simp only [hle, ↓reduceIte, htake, hwithin]

private theorem env_hi_le_data {s d : Slice UInt8} (hs : s.toList = d.toList) :
    s.toList.length ≤ d.toList.length := by
  rw [hs]
  exact Nat.le_refl _

private theorem env_slice_take {d x : List UInt8} {lo n : Nat}
    (h : if lo = 0 ∧ lo + n - lo = d.length then x = d
         else x = List.take (lo + n - lo) (List.drop lo d)) :
    List.take (lo + n - lo - 0) (List.drop 0 x) = List.take n (List.drop lo d) := by
  have hsub : lo + n - lo = n := by omega
  simp only [Nat.sub_zero, List.drop_zero, hsub] at h ⊢
  by_cases hc : lo = 0 ∧ n = d.length
  · simp only [hc] at h
    rw [h, hc.1, List.drop_zero, hc.2, List.take_length]
  · simp only [hc, ↓reduceIte] at h
    rw [h, List.take_take, Nat.min_self]

private theorem env_cc_rw {d x : List UInt8} {lo n : Nat} {c : OpenSshCipher}
    (hp : OpenSshCipher.ofBytes (List.take (lo + n - lo - 0) (List.drop 0 x)) = some c)
    (h : if lo = 0 ∧ lo + n - lo = d.length then x = d
         else x = List.take (lo + n - lo) (List.drop lo d)) :
    OpenSshCipher.ofBytes (List.take n (List.drop lo d)) = some c := by
  rwa [env_slice_take h] at hp

private theorem env_pk_rw {d x pk : List UInt8} {lo n : Nat}
    (hp : decodeEd25519PubBlob (List.take (lo + n - lo - 0) (List.drop 0 x)) = some pk)
    (h : if lo = 0 ∧ lo + n - lo = d.length then x = d
         else x = List.take (lo + n - lo) (List.drop lo d)) :
    decodeEd25519PubBlob (List.take n (List.drop lo d)) = some pk := by
  rwa [env_slice_take h] at hp

private theorem env_lo_add_le_data {a b : Nat} {u : Window a b} {n : Nat} {s d : Slice UInt8}
    {w : Window 0 s.toList.length} (h : u.hi - u.lo = n) (hb : b ≤ w.hi)
    (hs : s.toList = d.toList) : u.lo + n ≤ d.toList.length := by
  have hu := u.inside
  have hw := w.inside
  have hl : s.toList.length = d.toList.length := congrArg List.length hs
  omega

private theorem env_not_bnot {b : Bool} (h : ¬(!b) = true) : b = true := by
  cases b <;> simp_all

private theorem env_priv_len {xs : List UInt8} {n : Nat} (h : n ≤ xs.length) :
    (xs.take n).length = n := by
  rw [List.length_take, Nat.min_eq_left h]

private theorem env_take_end {d : List UInt8} {lo n : Nat} (h : lo + n ≤ d.length) :
    take n (List.take n (List.drop lo d)) = some (List.take n (List.drop lo d), []) := by
  have hlen : (List.take n (List.drop lo d)).length = n := by
    rw [List.length_take, List.length_drop]
    omega
  simp only [take, hlen, Nat.le_refl, ↓reduceIte, List.take_take, Nat.min_self,
    List.drop_take, Nat.sub_self, List.take_zero]

private theorem env_ge_of_eq {n : Nat} {a b : Slice UInt8}
    (h2 : n ≤ b.toList.length) (h1 : a.toList = b.toList) : n ≤ a.toList.length := by
  rw [h1]
  exact h2

private theorem env_hi_le_max {a b : Nat} {z : Window a b} (h : b ≤ 4294967295) :
    z.hi ≤ 4294967295 :=
  Nat.le_trans z.inside.2.2.1 h

private theorem env_sub_hi_le {a b lo hi c : Nat} {d : List UInt8} {x : Slice UInt8}
    {z : Window a b} (hz : z.lo = 0 ∧ z.hi = lo + c - lo) (hc : ¬hi - lo < c)
    (hbound : lo ≤ lo + c ∧ lo + c ≤ d.length)
    (hx : if lo = 0 ∧ lo + c - lo = d.length then x.toList = d
          else x.toList = List.take (lo + c - lo) (List.drop lo d)) :
    z.hi ≤ x.toList.length := by
  rw [hz.2]
  split at hx
  · rw [hx]
    omega
  · rw [hx, List.length_take, List.length_drop]
    omega

mp prove decodeOpenSshEnvelopeExec by
  mp_vcgen
  all_goals
    simp only [decodeOpenSshEnvelopeExec.Pre, decodeOpenSshEnvelopeExec.Post, expectTag.Pre,
      expectTag.Post, readU8.Pre, readU8.Post, readBE4.Pre, readBE4.Post,
      classifyCipherExec.Pre, classifyCipherExec.Post, decodeKdfExec.Pre, decodeKdfExec.Post,
      cipherKdfOkExec.Pre, cipherKdfOkExec.Post, decodeEd25519PubBlobExec.Pre,
      decodeEd25519PubBlobExec.Post, readLengthPrefixed.Pre, readLengthPrefixed.Post,
      cipherBlockSizeExec.Pre, cipherBlockSizeExec.Post, cipherAuthLenExec.Pre,
      cipherAuthLenExec.Post, copyToSlice.Pre, copyToSlice.Post, Window.start_lo, Window.start_hi,
      Slice.len, Slice.toList_toVector, Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self,
      ↓reduceIte, sizeMax_eq, decide_eq_true_eq, bne_iff_ne,
      Scalar.toNat, Scalar.bound, id_eq] at *
  all_goals
    try
      first
      | exact kdf_salt_len (by assumption)
      | exact trivial
      | exact kdf_err_close
      | exact slice_le_max _
      | exact slice_bounds_self _
      | exact slice_bounds_zero_self _
      | exact slice_len_eq (by assumption)
      | exact slice_ofVector_bounds _ (by assumption)
      | exact window_bounds_eq _ (by assumption)
      | exact window_sub_bounds_eq _ _ (by assumption)
      | exact window_sub_bounds _ _
      | decide
  mp_case obligation =>
    exfalso
    first
    | (apply neg_true; assumption)
    | (apply neg_self_bounds; assumption)
    | (apply neg_win_mid; assumption)
    | (apply kdf_not_take_ok <;> assumption)
    | (apply kdf_not_take_ok_self <;> assumption)
    | (apply kdf_not_overflow <;> assumption)
    | (apply kdf_not_overflow_self <;> assumption)
    | (apply neg_be4_max <;> assumption)
    | (apply cipher_blockSize_ne_zero <;> assumption)
  case post.else.ok.ok.else.ok.else.else.ok.ok.else.ok.else.ok.else.else.ok.ok.then.else.else.ok =>
    exact And.intro (fun _ _ => absurd trivial (by assumption)) (fun h => nomatch h)
  case post.else.ok.ok.else.ok.else.else.ok.ok.else.ok.else.ok.else.else.ok.ok.else.else.else.ok =>
    refine And.intro (fun d hd => ?_) (fun h => nomatch h)
    injection hd with hd'
    subst hd'
    have hraw_len := env_raw_len_le (r_data := r_data) h_else
    simp_all only [Vector.toList_mk, Slice.toList_ofVector, OpenSshEnvelopeData.toSpec,
      and_self, true_and]
    have h_et := h_expectTag.1.1 trivial
    have h_u8 := h_readU8.1.1 _ rfl
    have h_b1 := (h_readBE4.1.1 _ rfl).1
    have h_cc := (h_classifyCipherExec.1 _ rfl).1
    have h_kd := h_decodeKdfExec.1 _ rfl
    have h_b2 := (h_readBE4_2.1.1 _ rfl).1
    have h_b3 := (h_readBE4_3.1.1 _ rfl).1
    have h_pk := (h_decodeEd25519PubBlobExec.1 trivial).1
    have h_pr := h_readLengthPrefixed.1.1 _ rfl
    have h_cp := h_copyToSlice.1.1 _ rfl
    have h_nul : _ = (0 : UInt8) := Classical.not_not.mp h_else_2
    have h_nkeys : _ = (1 : UInt64) := Classical.not_not.mp h_else_6
    have h_mod : _ % _ = 0 := Classical.not_not.mp h_else_10
    have h_auth : _ = _ := Classical.not_not.mp h_else_11
    have h_kd1 := h_kd.1
    have h_kd2 := h_kd.2
    have h_pr1 := h_pr.1
    have h_pr2 := h_pr.2.1
    have h_pr3 := h_pr.2.2
    have h_cp1 := h_cp.1
    have h_cp4 := h_cp.2.2.2
    clear h_expectTag h_readU8 h_readBE4 h_classifyCipherExec h_decodeKdfExec
      h_readBE4_2 h_readBE4_3 h_decodeEd25519PubBlobExec h_readLengthPrefixed h_copyToSlice
      h_kd h_pr h_cp
    simp_all only [Window.rest, UInt64.toNat_one, and_true]
    have htag := env_magic_tag h_et h_u8
    have h_c_lp := env_lp_list h_b1 h_else_3 h_else_4 (by
      exact Nat.le_trans (kdf_win_hi _) (by apply env_hi_le_data; assumption))
    have h_cc' := by
      apply env_cc_rw (d := r_data.toList) h_cc
      assumption
    have h_bl_lp := env_lp_list h_b3 h_else_7 h_else_8 (by
      exact Nat.le_trans (kdf_win_hi _) (by apply env_hi_le_data; assumption))
    have h_pk' := by
      apply env_pk_rw (d := r_data.toList) h_pk
      assumption
    have hpk_field := env_pubBlobField h_bl_lp h_pk'
    have h_env := env_ok_close hraw_len htag h_c_lp h_cc' h_kd1
      (env_cipherKdfOk_eq (env_not_bnot h_else_5))
      h_b2 hpk_field h_pr1
      (by
        rw [env_priv_len (by
          rw [Vector.length_toList]
          apply Nat.le_trans h_pr3
          apply Nat.le_of_eq
          apply congrArg List.length
          symm
          assumption)]
        dsimp only [openSshCheckintsBytes]
        omega)
      (by
        rw [env_priv_len (by
          rw [Vector.length_toList]
          apply Nat.le_trans h_pr3
          apply Nat.le_of_eq
          apply congrArg List.length
          symm
          assumption)]
        exact h_mod)
      (env_take_end (env_lo_add_le_data h_auth (Nat.le_refl _) (by assumption)))
    refine ⟨h_env, Nat.le_trans (List.length_take_le _ _) env_auth_le⟩
  mp_case pre =>
    first
    | exact env_ge_of_eq h_pre.1 (by assumption)
    | exact env_ge_of_eq h_pre.2.1 (by assumption)
    | exact env_ge_of_eq h_pre.2.2.1 (by assumption)
    | exact env_ge_of_eq h_pre.2.2.2 (by assumption)
  mp_case post =>
    repeat' apply And.intro
    all_goals
      try
        first
        | exact env_ge_of_eq h_pre.1 (by assumption)
        | exact env_ge_of_eq h_pre.2.1 (by assumption)
        | exact env_ge_of_eq h_pre.2.2.1 (by assumption)
        | exact env_ge_of_eq h_pre.2.2.2 (by assumption)
        | (apply env_sub_hi_le <;> assumption)
        | exact kdf_err_close.1
        | exact fun _ h => nomatch h
        | exact (fun _ : (err () : Result Unit OpenSshEnvelopeData) = err () => trivial)
        | exact (fun h : (ok _ : Result Unit OpenSshEnvelopeData) = err () => nomatch h)
        | exact (fun _ => trivial)
        | exact trivial
        | exact Nat.zero_le _
        | exact Nat.le_refl _
        | exact rfl
        | decide
        | exact (slice_le_max r_data).2
        | exact (slice_le_max _).2
        | (apply kdf_salt_len; assumption)
        | (apply kdf_ofVec_len; assumption)
        | (apply env_hi_le_max; exact (slice_le_max r_data).2)
        | (apply env_hi_le_max; apply env_hi_le_data; assumption)
        | (apply env_hi_le_max; apply kdf_hi_le_by_win; exact (slice_le_max r_data).2)
        | exact win_sub_lo _
        | exact win_sub_mid _
        | exact win_sub_hi _
        | (apply kdf_lo_le; assumption)
        | (apply kdf_hi_le; assumption)
        | (apply kdf_lo_le2 <;> assumption)
        | (apply kdf_hi_le2 <;> assumption)
        | (apply kdf_lo_le_r <;> assumption)
        | (apply kdf_hi_le_r <;> assumption)
        | (apply kdf_hi_le_data <;> assumption)
        | (apply kdf_hi_le_len_r <;> assumption)
        | (apply kdf_add_sub_le; assumption)
        | (apply kdf_sub_le_len; assumption)
        | (apply kdf_sub_le_take <;> assumption)
        | (apply kdf_hi_le_data2 <;> assumption)
        | (apply kdf_hi_le_take <;> assumption)
        | (apply kdf_hi_le_data3 <;> assumption)
        | (apply kdf_hi_le_take2 <;> assumption)
        | exact kdf_lo_le_add _
        | (apply kdf_add_le_hi; assumption)
        | (apply Nat.le_trans (kdf_sub_le_len (by assumption)) (slice_le_max r_data).2)
        | (apply Nat.le_trans (kdf_add_le_hi _ (by assumption)) (kdf_win_hi _))
        | (repeat' apply kdf_hi_le_by_win
           first
           | exact Nat.le_refl _
           | exact (slice_le_max r_data).2
           | (apply env_hi_le_data; assumption)
           | (have hlen := kdf_take_len_eq (by assumption) (by assumption)
              omega))

section ConstantTime

set_option mp.constantTime true

-- Secrecy label shared by constant-time helpers.
variable {ℓ : Secrecy}

-- Compare two 4-byte `checkint` slices in constant time, returning `1` iff equal and `0` otherwise.
public mp def ctEqCheckints (c1 c2 : &[Labeled ℓ UInt8]) requires
    c1.len = 4 ∧ c2.len = 4 ensures
    result = if c1.toList = c2.toList then 1 else 0 : Labeled ℓ UInt64 :=
  Codec.ctEqMask c1 c2 4

mp prove ctEqCheckints by
  mp_vcgen
  all_goals
    simp_all only [ctEqCheckints.Pre, ctEqCheckints.Post, ctEqMask.Pre, ctEqMask.Post,
      Slice.len, Slice.toList_toVector, ↓reduceIte, sizeMax_eq,
      and_self]
  all_goals try omega
  all_goals exact (slice_le_max _).2

-- Compare two 64-byte Ed25519 secret keys in constant time, returning `1` iff equal.
public mp def ctEqEd25519Secret (s1 s2 : &[Labeled ℓ UInt8]) requires
    s1.len = ed25519PrivKeyLen ∧ s2.len = ed25519PrivKeyLen ensures
    result = if s1.toList = s2.toList then 1 else 0 : Labeled ℓ UInt64 :=
  Codec.ctEqMask s1 s2 ed25519PrivKeyLen

mp prove ctEqEd25519Secret by
  mp_vcgen
  all_goals
    simp_all only [ctEqEd25519Secret.Pre, ctEqEd25519Secret.Post, ctEqMask.Pre, ctEqMask.Post,
      Slice.len, Slice.toList_toVector, ↓reduceIte, sizeMax_eq,
      and_self]
  all_goals try omega
  all_goals exact (slice_le_max _).2

-- Verify in constant time that bytes `32..64` of `sk` match the 32-byte public key `pk`.
public mp def ctCheckEd25519PubSuffix (sk pk : &[Labeled ℓ UInt8]) requires
    sk.len = ed25519PrivKeyLen ∧ pk.len = ed25519PubKeyLen ensures
    result = if sk.toList.drop ed25519PubKeyLen = pk.toList then 1 else 0 : Labeled ℓ UInt64 :=
  Codec.ctEqMask (&sk[ed25519PubKeyLen...<ed25519PrivKeyLen]) pk ed25519PubKeyLen

mp prove ctCheckEd25519PubSuffix by
  mp_vcgen
  all_goals
    simp_all only [ctCheckEd25519PubSuffix.Pre, ctCheckEd25519PubSuffix.Post, ctEqMask.Pre,
      ctEqMask.Post, Slice.len, Slice.toList_toVector, Nat.zero_add, sizeMax_eq, and_self,
      true_and, ↓reduceIte, false_and, List.length_take,
      show (32 = 0) = False by decide]
  all_goals try omega
  all_goals
    first
    | exact (slice_le_max _).2
    | (have hd : List.take 32 (List.drop 32 sk.toList) = List.drop 32 sk.toList :=
         List.take_of_length_le (by simp; omega)
       simp_all only)

-- Write OpenSSH sequential padding bytes `1, 2, ..., padLen` in constant time over a
-- fixed 16-iteration loop bound (public `padLen`).
private mp def writeOpenSshPaddingCT (w : &mut Writer (Labeled ℓ UInt8)) (padLen : usize)
    requires padLen < openSshAesBlockSize ∧ w.pos + openSshAesBlockSize ≤ w.end ensures
    w'.bytes = w.bytes ++ openSshPadding padLen ∧
      w'.pos = w.pos + padLen ∧ w'.end = w.end : Unit := do
  for i in 0...<openSshAesBlockSize
      invariant pref _ =>
      w'.end = w.end ∧ w'.pos = w.pos + min pref.length padLen ∧
        w'.bytes = w.bytes ++ openSshPadding (min pref.length padLen) do
    if i < padLen then
      let padByte : Labeled ℓ UInt8 := (i + 1).toUInt8
      Codec.writeU8 (&mut w) padByte

mp prove writeOpenSshPaddingCT by
  mp_vcgen
  all_goals
    try have hsp := Range.split_usize hsplit
  all_goals
    try have := w.inside
    try have := w_data.bounded
    simp only [writeOpenSshPaddingCT.Pre, writeOpenSshPaddingCT.Post, writeU8.Pre, writeU8.Post,
      Window.pos, Window.end, Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector,
      Slice.toList_ofVector, Vector.length_toList, List.length_append, List.length_singleton,
      Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self, true_and, ↓reduceIte,
      sizeMax_eq, Scalar.toNat, id_eq] at *
  all_goals
    try rw [show Scalar.bound Nat = 4294967296 from by decide] at *
  all_goals
    try
      first
      | exact trivial
      | decide
      | exact Nat.le_refl _
      | exact (slice_le_max _).2
      | exact slice_len_vec _ (by assumption)
      | exact window_sub_bounds _ _
      | exact (window_vec_bounds _ _ (by assumption)).2.2.1
      | exact window_vec_bounds _ _ (by assumption)
      | exact window_sub_vec_bounds _ _ _ (by assumption)
      | (have hlen_x : ∀ {a : Slice (Labeled ℓ UInt8)} {n : Nat}
             (v : Vector (Labeled ℓ UInt8) n),
             a.toList = v.toList → a.toList.length = n :=
           fun _ h => by rw [h, Vector.length_toList]
         try have := hlen_x _ (by assumption)
         have := w.inside; have := w_data.bounded; omega)
      | (refine ⟨Nat.le_refl _, ?_⟩; simp_all only [Vector.length_toList])
      | (have := w.inside; have := w_data.bounded; omega)
      | omega
  case loop_entry =>
    repeat' constructor
    all_goals first | rfl | simp [openSshPadding]
  case loop_step.i.then =>
    obtain ⟨hwe, hwp, hwb⟩ := hinv
    have hpref : pref.length < padLen := by
      simp only [decide_eq_true_eq] at h_then
      omega
    have hm1 : min pref.length padLen = pref.length := Nat.min_eq_left (Nat.le_of_lt hpref)
    have hm2 : min (pref.length + 1) padLen = pref.length + 1 := Nat.min_eq_left hpref
    rw [hm1] at hwp hwb
    have hstep_hi : _ := h_writeU8.1.2.2
    have _hstep_lo : _ := h_writeU8.1.2.1
    repeat' constructor
    · mp_split_hyps; omega
    · rw [hm2]; omega
    · mp_split_hyps
      simp_all only [openSshPadding, List.range_succ, List.map_append, List.append_assoc,
        List.map_singleton, UInt8.toNat_ofNat']
      rw [Nat.mod_eq_of_lt (by omega : pref.length + 1 < 2 ^ 8)]
  case loop_step.i.else =>
    obtain ⟨hwe, hwp, hwb⟩ := hinv
    have hge : padLen ≤ pref.length := by
      simp only [decide_eq_true_eq, Nat.not_lt] at h_else
      omega
    have hm1 : min pref.length padLen = padLen := Nat.min_eq_right hge
    have hm2 : min (pref.length + 1) padLen = padLen := Nat.min_eq_right (by omega)
    repeat' constructor
    · exact hwe
    · rw [hm2, ← hm1]; exact hwp
    · rw [hm2, ← hm1]; exact hwb
  case loop_exit.i =>
    obtain ⟨hwe, hwp, hwb⟩ := hinv
    have h16 : ({ lo := 0, hi := 16 } : Range Nat).toList.length = 16 := by decide
    rw [h16, Nat.min_eq_right (by omega)] at hwp hwb
    repeat' constructor
    all_goals first | exact hwb | exact hwp | exact hwe

-- Encode an `ssh-ed25519` private key block into a secrecy-polymorphic writer using
-- `Codec.writeBE4`, `Codec.writeLengthPrefixed`, and `writeOpenSshPaddingCT` in constant time.
public mp def encodeEd25519PrivBlockCT (w : &mut Writer (Labeled ℓ UInt8))
    (checkint : Labeled ℓ UInt64) (alg pk sk comment : &[Labeled ℓ UInt8]) (blockSize : usize)
    requires
    checkint < 2 ^ 32 ∧
      alg.toList = ed25519AlgBytes ∧
      pk.len = ed25519PubKeyLen ∧
      sk.len = ed25519PrivKeyLen ∧
      comment.len ≤ maxAuthCommentLen ∧
      (blockSize = openSshMinBlockSize ∨ blockSize = openSshAesBlockSize) ∧
      w.pos + maxPrivSectionLen ≤ w.end ensures
    w'.bytes =
        w.bytes ++
          encodeEd25519PrivBlock blockSize
            ⟨checkint.toUInt32, pk.toList, sk.toList, comment.toList⟩ ∧
      w'.end = w.end : Unit := do
  Codec.writeBE4 (&mut w) checkint
  Codec.writeBE4 (&mut w) checkint
  Codec.writeLengthPrefixed (&mut w) alg
  Codec.writeLengthPrefixed (&mut w) pk
  Codec.writeLengthPrefixed (&mut w) sk
  Codec.writeLengthPrefixed (&mut w) comment
  let contentLen := 131 + comment.len
  let padLen := (blockSize - contentLen % blockSize) % blockSize
  writeOpenSshPaddingCT (&mut w) padLen

mp prove encodeEd25519PrivBlockCT by
  mp_vcgen
  all_goals
    try have := w.inside
    try have := w_data.bounded
    simp only [encodeEd25519PrivBlockCT.Pre, encodeEd25519PrivBlockCT.Post, writeBE4.Pre,
      writeBE4.Post, writeLengthPrefixed.Pre, writeLengthPrefixed.Post,
      writeOpenSshPaddingCT.Pre, writeOpenSshPaddingCT.Post, Window.pos, Window.end,
      Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector, Slice.toList_ofVector,
      Vector.length_toList, Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self,
      ↓reduceIte, sizeMax_eq, Scalar.toNat, id_eq] at *
  all_goals
    try rw [show Scalar.bound Nat = 4294967296 from by decide] at *
  all_goals
    try rcases h_pre with ⟨h_ci, h_alg, h_pk, h_sk, h_cmt, h_bs, h_cap⟩
    try
      first
      | exact trivial
      | decide
      | exact Nat.le_refl _
      | exact (slice_le_max _).2
      | exact (window_vec_bounds _ _ (by assumption)).2.2.1
      | exact window_vec_bounds _ _ (by assumption)
      | exact window_sub_vec_bounds _ _ _ (by assumption)
      | exact window_sub_bounds _ _
      | (have hlen_w := congrArg List.length (by assumption : _ = w_data.toList)
         have := w.inside; have := w_data.bounded
         exact ⟨Nat.zero_le _, by omega, by omega, by omega⟩)
      | (refine ⟨Nat.le_refl _, ?_⟩
         try clear h_writeBE4
         try clear h_writeBE4_2
         try clear h_writeLengthPrefixed
         try clear h_writeLengthPrefixed_2
         try clear h_writeLengthPrefixed_3
         try clear h_writeLengthPrefixed_4
         try clear h_writeOpenSshPaddingCT
         try clear h_pre
         simp_all only [Vector.length_toList])
      | (refine ⟨?_, (Window.inside _).2.1, ?_, ?_⟩
         all_goals first
           | omega
           | (rw [← sizeMax_eq]; exact (Window.inside _).2.2.2))
      | (have : ed25519AlgBytes.length = 11 := by decide
         try have := h_writeBE4.1.2.1
         try have := h_writeBE4_2.1.2.1
         try have := h_writeLengthPrefixed.1.2.1
         try have := h_writeLengthPrefixed_2.1.2.1
         try have := h_writeLengthPrefixed_3.1.2.1
         try have := h_writeLengthPrefixed_4.1.2.1
         try have := congrArg List.length (by assumption : _ = alg.toList)
         try have := congrArg List.length (by assumption : alg.toList = ed25519AlgBytes)
         try have := congrArg List.length (by assumption : _ = pk.toList)
         try have := congrArg List.length (by assumption : _ = sk.toList)
         try have := congrArg List.length (by assumption : _ = comment.toList)
         rcases h_bs with rfl | rfl <;> omega)
      | (exfalso
         have := Nat.mod_lt (131 + comment.toList.length) (by omega : 0 < blockSize)
         omega)
      | (exfalso; omega)
      | omega
  all_goals
    try (
      have h11 : ed25519AlgBytes.length = 11 := by decide
      omega)
  case post =>
    have hci : checkint.toUInt32.toNat = checkint.toNat := by
      rw [UInt64.toNat_toUInt32]
      exact Nat.mod_eq_of_lt h_ci
    have halg : ed25519AlgBytes.length = 11 := by decide
    have hbodyLen :
        (fmtBE 4 checkint.toNat ++ fmtBE 4 checkint.toNat ++
          fmtLengthPrefixed ed25519AlgBytes ++ fmtLengthPrefixed pk.toList ++
          fmtLengthPrefixed sk.toList ++ fmtLengthPrefixed comment.toList).length =
          131 + comment.toList.length := by
      simp only [List.length_append, length_fmtBE, length_fmtLengthPrefixed, halg, h_pk, h_sk]
      omega
    have hci2 : checkint.toNat.toUInt32.toNat = checkint.toNat := by
      simp only [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h_ci]
    simp only [List.append_assoc] at hbodyLen
    simp_all only [encodeEd25519PrivBlock, padCount, List.append_assoc]
    rw [← h_writeOpenSshPaddingCT.1.2.1, h_writeOpenSshPaddingCT.1.1,
      ← h_writeLengthPrefixed_4.1.2.1, h_writeLengthPrefixed_4.1.1,
      ← h_writeLengthPrefixed_3.1.2.1, h_writeLengthPrefixed_3.1.1,
      ← h_writeLengthPrefixed_2.1.2.1, h_writeLengthPrefixed_2.1.1,
      ← h_writeLengthPrefixed.1.2.1, h_writeLengthPrefixed.1.1,
      ← h_writeBE4_2.1.2.1, h_writeBE4_2.1.1,
      ← h_writeBE4.1.2.1, h_writeBE4.1.1]
    simp_all only [List.append_assoc, and_self]

end ConstantTime

end Millipede.Examples.Ssh.Keys

mp unit
