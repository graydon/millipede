module

public import Millipede.Lib.Parser
public import Millipede.Lib.Codec
public import Millipede.Examples.Ssh.Base64
public import Millipede.Examples.Ssh.WireCodec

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
open Millipede.Examples.Ssh Millipede.Examples.Ssh.WireCodec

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
  simp only [encodeEd25519PubBlob, ed25519PubBlobP, parser_bind, parser_pure, bindP]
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

private theorem forall_cons_ne_eol {x : UInt8} {xs : List UInt8} (h13 : x ≠ '\r')
    (h10 : x ≠ '\n') (hxs : ∀ b ∈ xs, b ≠ '\r' ∧ b ≠ '\n') :
    ∀ b ∈ x :: xs, b ≠ '\r' ∧ b ≠ '\n' := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨h13, h10⟩
  · exact hxs b hb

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
      by_cases hesc : esc <;> simp [hesc] at h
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
          · simp only [beq_iff_eq.mpr hq, ↓reduceIte] at h ⊢
            have ⟨hxs, hrec⟩ := ih true false (x :: acc) h
            exact ⟨forall_cons_ne_eol h13 h10 hxs, hrec⟩
          · simp only [beq_false_of_ne hq, Bool.false_eq_true, ↓reduceIte] at h ⊢
            have ⟨hxs, hrec⟩ := ih false false (x :: acc) h
            exact ⟨forall_cons_ne_eol h13 h10 hxs, hrec⟩
      · by_cases hesc : esc = true
        · simp only [hesc, ↓reduceIte] at h ⊢
          have ⟨hxs, hrec⟩ := ih true false (x :: acc) h
          exact ⟨forall_cons_ne_eol h13 h10 hxs, hrec⟩
        · simp only [hesc, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hbs : x = '\\'
          · simp only [beq_iff_eq.mpr hbs, ↓reduceIte] at h ⊢
            have ⟨hxs, hrec⟩ := ih true true (x :: acc) h
            exact ⟨forall_cons_ne_eol h13 h10 hxs, hrec⟩
          · simp only [beq_false_of_ne hbs, Bool.false_eq_true, ↓reduceIte] at h ⊢
            by_cases hq : x = '"'
            · simp only [beq_iff_eq.mpr hq, ↓reduceIte] at h ⊢
              have ⟨hxs, hrec⟩ := ih false false (x :: acc) h
              exact ⟨forall_cons_ne_eol h13 h10 hxs, hrec⟩
            · simp only [beq_false_of_ne hq, Bool.false_eq_true, ↓reduceIte] at h ⊢
              have ⟨hxs, hrec⟩ := ih true false (x :: acc) h
              exact ⟨forall_cons_ne_eol h13 h10 hxs, hrec⟩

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

/-- Base64-encoded Ed25519 wire blob bytes are safe `authorized_keys` token characters. -/
private theorem auth_b64_safe {pk : List UInt8} :
    ∀ b ∈ Base64.encode (encodeEd25519PubBlob pk),
      b ≠ '\r' ∧ b ≠ '\n' ∧ b ≠ '"' ∧ isHorizSpace b = false := by
  intro b hb
  have hs := Base64.encode_safe (encodeEd25519PubBlob pk) b hb
  have hne32 : b ≠ 32 := by simpa [show UInt8.ofNat ' '.toNat = 32 by decide] using hs.1
  have hne9 : b ≠ 9 := by simpa [show UInt8.ofNat '\t'.toNat = 9 by decide] using hs.2.1
  exact ⟨hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2, by simp [isHorizSpace, hne32, hne9]⟩

/-- Every well-formed `AuthKeyEntry` encodes without CR or LF bytes. -/
private theorem encodeAuthLine_no_eol {e : AuthKeyEntry} (hwf : e.WellFormed) :
    ∀ b ∈ encodeAuthLine e, b ≠ '\r' ∧ b ≠ '\n' := by
  have halgSafe : ∀ b ∈ ed25519AlgBytes, b ≠ '\r' ∧ b ≠ '\n' := by decide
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
  · exact halgSafe b h2
  · decide
  · exact ⟨(auth_b64_safe b h3).1, (auth_b64_safe b h3).2.1⟩
  · split at h4
    · simp at h4
    · simp only [List.mem_append, List.mem_singleton] at h4
      rcases h4 with rfl | hm
      · decide
      · exact hwf.commentNoEol b hm

/-- A well-formed `AuthKeyEntry` comment contains neither CR nor LF. -/
private theorem auth_comment_no_eol {e : AuthKeyEntry} (hwf : e.WellFormed) :
    e.comment.any (fun c => c == '\r' || c == '\n') = false := by
  rw [Bool.eq_false_iff]
  intro hany
  obtain ⟨c, hc, hbad⟩ := List.any_eq_true.mp hany
  have hne := hwf.commentNoEol c hc
  have h13 : c ≠ 13 := by simpa [show UInt8.ofNat '\r'.toNat = 13 by decide] using hne.1
  have h10 : c ≠ 10 := by simpa [show UInt8.ofNat '\n'.toNat = 10 by decide] using hne.2
  simp [beq_false_of_ne h13, beq_false_of_ne h10] at hbad

/-- `skipSpaces` drops the single leading space before the base64 key field in `encodeAuthLine`. -/
private theorem skipSpaces_auth_b64 (pubKey tail : List UInt8) (hlen : pubKey.length = ed25519PubKeyLen) :
    skipSpaces ((' ' : UInt8) :: (Base64.encode (encodeEd25519PubBlob pubKey) ++ tail)) =
      Base64.encode (encodeEd25519PubBlob pubKey) ++ tail := by
  have hb64Len : (Base64.encode (encodeEd25519PubBlob pubKey)).length = ed25519PubB64Len := by
    rw [Base64.length_encode, length_encodeEd25519PubBlob hlen]
    decide
  simp only [skipSpaces, show isHorizSpace (' ' : UInt8) = true by decide, ↓reduceIte]
  apply skipSpaces_of_not_space
  intro b hb
  cases hb64 : Base64.encode (encodeEd25519PubBlob pubKey) with
  | nil =>
    rw [hb64] at hb64Len
    simp [ed25519PubB64Len] at hb64Len
  | cons x xs =>
    rw [hb64] at hb
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hb
    subst hb
    have hmem : x ∈ Base64.encode (encodeEd25519PubBlob pubKey) := by
      rw [hb64]
      exact List.mem_cons_self
    exact (auth_b64_safe x hmem).2.2.2

/-- `decodeAuthKeyAndComment` inverts the `' ' :: base64 ++ comment` suffix of `encodeAuthLine`. -/
private theorem decodeAuthKeyAndComment_encode {e : AuthKeyEntry} (hwf : e.WellFormed)
    (opts? : Option (List UInt8)) :
    decodeAuthKeyAndComment opts?
        ((' ' : UInt8) :: (Base64.encode (encodeEd25519PubBlob e.pubKey) ++
          if e.comment.isEmpty then [] else [(' ' : UInt8)] ++ e.comment)) =
      some ⟨opts?, e.pubKey, e.comment⟩ := by
  have hb64Len : (Base64.encode (encodeEd25519PubBlob e.pubKey)).length = ed25519PubB64Len := by
    rw [Base64.length_encode, length_encodeEd25519PubBlob hwf.pubLen]
    decide
  have hsp : isHorizSpace (' ' : UInt8) = true := by decide
  have hb64Ne : (Base64.encode (encodeEd25519PubBlob e.pubKey)).isEmpty = false := by
    cases h : Base64.encode (encodeEd25519PubBlob e.pubKey) with
    | nil =>
      rw [h] at hb64Len
      simp [ed25519PubB64Len] at hb64Len
    | cons _ _ => rfl
  have hrest :
      (if e.comment.isEmpty then [] else [(' ' : UInt8)] ++ e.comment) = [] ∨
        ∃ b tl, (if e.comment.isEmpty then [] else [(' ' : UInt8)] ++ e.comment) = b :: tl ∧
          isHorizSpace b = true := by
    split
    · exact Or.inl rfl
    · exact Or.inr ⟨(' ' : UInt8), e.comment, rfl, hsp⟩
  have hb64Scan :
      scanToken (Base64.encode (encodeEd25519PubBlob e.pubKey) ++
          if e.comment.isEmpty then [] else [(' ' : UInt8)] ++ e.comment) =
        some (Base64.encode (encodeEd25519PubBlob e.pubKey),
          if e.comment.isEmpty then [] else [(' ' : UInt8)] ++ e.comment) := by
    simp only [scanToken, scanTokenAux_plain [] _ _ auth_b64_safe hrest, Option.bind_eq_bind,
      Option.bind_some, List.reverse_nil, List.nil_append, hb64Ne, Bool.false_eq_true, ↓reduceIte]
  have hcmtEq : skipSpaces (if e.comment.isEmpty then [] else [(' ' : UInt8)] ++ e.comment) =
      e.comment := by
    cases hc : e.comment with
    | nil => simp [skipSpaces]
    | cons x xs =>
      have hx := hwf.commentNoLeadSpace x (by simp [hc])
      have h32 : isHorizSpace 32 = true := by decide
      simp [skipSpaces, hx, h32]
  have hclen : ¬e.comment.length > maxAuthCommentLen := by
    have := hwf.commentLen
    omega
  simp only [decodeAuthKeyAndComment, hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [skipSpaces_auth_b64 e.pubKey _ hwf.pubLen, hb64Scan]
  simp only [Option.bind_eq_bind, Option.bind_some, hb64Len, ne_eq, not_true_eq_false,
    Bool.false_eq_true, ↓reduceIte, Base64.decode_encode,
    decodeEd25519PubBlob_encode e.pubKey hwf.pubLen, hcmtEq, auth_comment_no_eol hwf, hclen]

/-- `scanToken` splits `"ssh-ed25519"` off any space-separated suffix. -/
private theorem scanToken_ed25519 (tail : List UInt8) :
    scanToken (ed25519AlgBytes ++ (' ' : UInt8) :: tail) =
      some (ed25519AlgBytes, (' ' : UInt8) :: tail) := by
  have halgSafe : ∀ b ∈ ed25519AlgBytes, b ≠ '\r' ∧ b ≠ '\n' ∧ b ≠ '"' ∧ isHorizSpace b = false := by
    decide
  simp only [scanToken,
    scanTokenAux_plain [] _ _ halgSafe (Or.inr ⟨(' ' : UInt8), tail, rfl, by decide⟩),
    Option.bind_eq_bind, Option.bind_some, List.reverse_nil, List.nil_append]
  simp [ed25519AlgBytes]

/-- `skipSpaces` leaves `"ssh-ed25519 ++ tail"` unchanged. -/
private theorem skipSpaces_ed25519 (tail : List UInt8) :
    skipSpaces (ed25519AlgBytes ++ tail) = ed25519AlgBytes ++ tail := by
  apply skipSpaces_of_not_space
  intro b hb
  have halg : ed25519AlgBytes = ('s' : UInt8) :: (#b"sh-ed25519").toList := by decide
  rw [halg] at hb
  simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hb
  subst hb
  decide

/-- `decodeAuthLine` inverts `encodeAuthLine` when `e.options = none`. -/
private theorem decodeAuthLine_encodeAuthLine_none {e : AuthKeyEntry} (hwf : e.WellFormed)
    (ho : e.options = none) : decodeAuthLine (encodeAuthLine e) = some e := by
  have hlineLen := length_encodeAuthLine hwf
  simp only [decodeAuthLine, show ¬(encodeAuthLine e).length > maxAuthLineLen by omega, ↓reduceIte,
    stripTrailingEol_of_no_eol _ (encodeAuthLine_no_eol hwf)]
  cases e with
  | mk opt pk cmt =>
    simp only at ho
    subst ho
    simp only [encodeAuthLine, List.nil_append, List.append_assoc, List.singleton_append,
      skipSpaces_ed25519]
    split
    · rename_i heq
      simp [ed25519AlgBytes] at heq
    · rename_i tl heq
      have hhd := congrArg List.head? heq
      rw [show ed25519AlgBytes = (115 : UInt8) :: (#b"sh-ed25519").toList by decide] at hhd
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhd
      exact absurd hhd (by decide)
    · simp only [List.cons_append, Option.bind_eq_bind] at *
      rw [scanToken_ed25519]
      simp only [Option.bind_some, ↓reduceIte]
      exact decodeAuthKeyAndComment_encode hwf none

/-- `decodeAuthLine` inverts `encodeAuthLine` on every well-formed `AuthKeyEntry`. -/
public theorem decodeAuthLine_encodeAuthLine {e : AuthKeyEntry} (hwf : e.WellFormed) :
    decodeAuthLine (encodeAuthLine e) = some e := by
  cases ho : e.options with
  | none => exact decodeAuthLine_encodeAuthLine_none hwf ho
  | some opts =>
    have hlineLen := length_encodeAuthLine hwf
    simp only [decodeAuthLine, show ¬(encodeAuthLine e).length > maxAuthLineLen by omega,
      ↓reduceIte, stripTrailingEol_of_no_eol _ (encodeAuthLine_no_eol hwf)]
    have hv := hwf.optsValid opts ho
    have hlead : skipSpaces (encodeAuthLine e) = encodeAuthLine e := by
      apply skipSpaces_of_not_space
      intro b hb
      simp only [encodeAuthLine, ho, List.append_assoc] at hb
      cases hopts : opts with
      | nil =>
        have := hv.1
        simp [hopts] at this
      | cons x xs =>
        rw [hopts] at hb
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hb
        subst hb
        exact hv.2.2.2.2.1 x (by simp [hopts])
    have hsc := (scanToken_options_extend
      (rest := ed25519AlgBytes ++
        (' ' : UInt8) :: (Base64.encode (encodeEd25519PubBlob e.pubKey) ++
          if e.comment.isEmpty then [] else [(' ' : UInt8)] ++ e.comment)) hv).2
    rw [hlead]
    cases e with
    | mk opt pk cmt =>
      simp only at ho
      subst ho
      simp only [encodeAuthLine, List.append_assoc, List.singleton_append]
      split
      · cases hopts : opts with
        | nil =>
          have := hv.1
          simp [hopts] at this
        | cons _ _ => simp [hopts] at *
      · rename_i tl heq
        cases hopts : opts with
        | nil =>
          have := hv.1
          simp [hopts] at this
        | cons x xs =>
          rw [hopts] at heq
          cases heq
          exact False.elim (hv.2.2.2.1 (by simp [hopts]))
      · have hoptMax : ¬opts.length > maxAuthOptionsLen := by
          have := hv.2.1
          omega
        simp only [Option.bind_eq_bind, List.cons_append, List.nil_append, List.append_assoc]
          at hsc ⊢
        rw [hsc]
        simp only [Option.bind_some, hv.2.2.1, ↓reduceIte, hoptMax,
          show isHorizSpace (' ' : UInt8) = true by decide, Bool.not_true, Bool.false_eq_true,
          skipSpaces, skipSpaces_ed25519, scanToken_ed25519, ne_eq, not_true_eq_false]
        exact decodeAuthKeyAndComment_encode hwf (some opts)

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
    simp only [encodeKdf, kdfP, parser_bind, parser_pure, parser_failure, bindP, List.append_assoc]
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
      simp only [parser_bind, parser_pure, bindP]
      have hmaxLt : salt.length < 2 ^ 32 := by
        unfold maxBcryptSaltLen at hmax
        omega
      rw [lengthPrefixed_fmt maxBcryptSaltLen salt _ hmax hmaxLt]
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
    · exact absurd ((hwf.cipherKdfPair.mp hc).symm.trans hk) (by
        intro h
        cases h)
    all_goals
      try (exact absurd (hwf.cipherKdfPair.mpr hk) (by
        rw [hc]
        intro h
        cases h))
      try rfl
  have hpubLen := length_encodeEd25519PubBlob hwf.pubLen
  have hprivLen := hwf.privBounds.2.1
  simp only [encodeOpenSshEnvelope, openSshEnvelopeP, parser_bind, parser_pure,
    parser_failure, bindP, List.append_assoc]
  rw [tag_append openSshMagicBytes]
  dsimp only
  rw [lengthPrefixed_fmt maxCipherNameLen env.cipher.nameBytes _ hciphLen hciphLt]
  dsimp only
  simp only [OpenSshCipher.ofBytes_nameBytes, bindP, pureP]
  rw [kdfP_encodeKdf _ hwf.kdfValid]
  simp only [hpair, guardP_true]
  rw [be4_encode 1 (by decide)]
  simp only [beq_self_eq_true, guardP_true]
  have hpubField :
      ed25519PubBlobFieldP
          (fmtLengthPrefixed (encodeEd25519PubBlob env.pubKey) ++
            (fmtLengthPrefixed env.privSection ++ env.authTag)) =
        some (env.pubKey, fmtLengthPrefixed env.privSection ++ env.authTag) := by
    have hpubMax : (encodeEd25519PubBlob env.pubKey).length ≤ maxPubBlobLen := by
      rw [hpubLen]
      decide
    have hpubLt : (encodeEd25519PubBlob env.pubKey).length < 2 ^ 32 := by
      rw [hpubLen]
      decide
    simp only [ed25519PubBlobFieldP, parser_bind, parser_pure, parser_failure, bindP]
    rw [lengthPrefixed_fmt maxPubBlobLen _ _ hpubMax hpubLt]
    simp [decodeEd25519PubBlob_encode env.pubKey hwf.pubLen, pureP]
  rw [hpubField]
  dsimp only
  have hprivLt : env.privSection.length < 2 ^ 32 := by
    unfold maxPrivSectionLen at hprivLen
    omega
  rw [lengthPrefixed_fmt maxPrivSectionLen env.privSection env.authTag hprivLen hprivLt]
  simp only [hwf.privBounds.1, hwf.privBounds.2.2, and_self, decide_true, guardP_true]
  rw [show env.authTag = env.authTag ++ [] by simp,
    take_append env.cipher.authLen env.authTag [] hwf.tagLen]

private theorem OpenSshCipher.ofBytes_eq_some {bs : List UInt8} {c : OpenSshCipher}
    (h : OpenSshCipher.ofBytes bs = some c) : bs = c.nameBytes := by
  unfold OpenSshCipher.ofBytes at h
  repeat
    split at h <;>
      try
        simp only [Option.some.injEq] at h
        subst h
        assumption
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
          simp only [within_some] at hwin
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
  let body :=
    fmtBE 4 b.checkint.toNat ++ fmtBE 4 b.checkint.toNat ++
      fmtLengthPrefixed ed25519AlgBytes ++ fmtLengthPrefixed b.pubKey ++
      fmtLengthPrefixed b.secretKey ++ fmtLengthPrefixed b.comment
  have hpad := padCount_spec blockSize body.length hbPos
  have hpadLen : (openSshPadding (padCount blockSize body.length)).length =
      padCount blockSize body.length := by simp [openSshPadding]
  have hpkLt : b.pubKey.length < 2 ^ 32 := by
    rw [hwf.pubLen]
    decide
  have hskLt : b.secretKey.length < 2 ^ 32 := by
    rw [hwf.secLen]
    decide
  have hcmtLt : b.comment.length < 2 ^ 32 := by
    have := hwf.commentLen
    unfold maxAuthCommentLen at this
    omega
  unfold decodeEd25519PrivBlock
  rw [ite_eq_right (by
    simp only [hbNe, hbounds.2.2, hwf.pubLen, ne_eq, not_true_eq_false, false_or, or_false]
    omega)]
  rw [within_some]
  simp only [encodeEd25519PrivBlock, parser_bind, parser_pure, bindP, List.append_assoc]
  rw [u32BE_encode b.checkint]
  dsimp only
  rw [u32BE_encode b.checkint]
  simp only [beq_self_eq_true, guardP_true, pureP_eq]
  rw [lengthPrefixed_fmt maxCipherNameLen ed25519AlgBytes _ (by decide) (by decide)]
  simp only [beq_self_eq_true, guardP_true]
  rw [lengthPrefixed_fmt ed25519PubKeyLen b.pubKey _ (Nat.le_of_eq hwf.pubLen) hpkLt]
  simp only [beq_self_eq_true, guardP_true]
  rw [lengthPrefixed_fmt ed25519PrivKeyLen b.secretKey _ (Nat.le_of_eq hwf.secLen) hskLt]
  simp only [hwf.secLen, hwf.secPubMatch, and_self, decide_true, guardP_true]
  rw [lengthPrefixed_fmt maxAuthCommentLen b.comment _ hwf.commentLen hcmtLt]
  dsimp only [Millipede.Lib.Parser.rest]
  simp only [← List.append_assoc]
  rw [hpadLen, decide_eq_true ⟨hpad.2, rfl⟩]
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
      | exact (window_vec_bounds _ _ (by assumption)).hiLe
      | exact (fun hb : WindowBounds _ _ _ _ => ⟨hb.loLe, hb.leHi, hb.hiLe, hb.hiMax⟩)
          (window_vec_bounds _ _ (by assumption))
      | exact (fun hb : WindowBounds _ _ _ _ => ⟨hb.loLe, hb.leHi, hb.hiLe, hb.hiMax⟩)
          (window_sub_vec_bounds _ _ _ (by assumption))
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

/-- Build `lengthPrefixed maxCipherNameLen` for the 11-byte algorithm tag in
`decodeEd25519PubBlobExec`. -/
private theorem ed25519_alg_lp {rData s1 s2 : Slice UInt8} {r : Window 0 rData.toList.length}
    {w1 : Window r.lo r.hi} {ulo uhi vlo vhi slo shi rlo rhi : Nat} {k : UInt64}
    (h : (be4 ((s1.toList.drop ulo).take (uhi - ulo)) =
        some (k.toNat, (s1.toList.drop vlo).take (vhi - vlo)) ∧
        ¬k ≠ 11 ∧ s1.toList = rData.toList ∧ (ulo = r.lo ∧ uhi = r.hi) ∧
        (w1.lo = vlo ∧ w1.hi = vhi)) ∧
      ((if w1.lo = 0 ∧ w1.lo + 11 - w1.lo = rData.toList.length then s2.toList = rData.toList
        else s2.toList = (rData.toList.drop w1.lo).take (w1.lo + 11 - w1.lo)) ∧
        (slo = 0 ∧ shi = w1.lo + 11 - w1.lo) ∧ (rlo = w1.lo + 11 ∧ rhi = w1.hi) ∧
        ¬w1.hi - w1.lo < 11)) :
    lengthPrefixed maxCipherNameLen (Window.rest rData r) =
      some ((s2.toList.drop slo).take (shi - slo), (rData.toList.drop rlo).take (rhi - rlo)) := by
  rcases h with ⟨⟨hbe, hk, hs1, hu, hv⟩, ⟨ht, hsub, hrem, hle⟩⟩
  have h11 : k.toNat = 11 := (congrArg UInt64.toNat (Classical.not_not.mp hk)).trans (by decide)
  have hbe11 := be4_rest_transport hbe ⟨h11, hs1, hu.1, hu.2, hv.1, hv.2⟩
  have htr := take_reader_rest_raw ht ⟨hsub.1, hsub.2, hrem.1, hrem.2, by omega⟩
  have hw := w1.inside
  have hr := r.inside
  exact (lengthPrefixed_eq_some maxCipherNameLen _ _ _).mpr
    ⟨11, _, hbe11, by decide, by
      simp only [List.length_take, List.length_drop]
      omega, htr.1, htr.2⟩

/-- `decodeEd25519PubBlob` fails whenever the leading `be4` length is not `11`. -/
private theorem ed25519_none_of_alg_len_ne {bs tail : List UInt8} {k : UInt64}
    (hbe : be4 bs = some (k.toNat, tail)) (hne : k ≠ 11) :
    decodeEd25519PubBlob bs = none := by
  rw [decodeEd25519PubBlob]
  cases h : ed25519PubBlobP bs with
  | none => simp [within, h]
  | some p =>
    simp only [ed25519PubBlobP, parser_bind, parser_pure, bindP] at h
    cases hlp : lengthPrefixed maxCipherNameLen bs with
    | none => simp [hlp] at h
    | some q =>
      rw [hlp] at h
      rcases (lengthPrefixed_eq_some maxCipherNameLen bs q.1 q.2).mp hlp with
        ⟨n, _, hbe', _, _, hq, _⟩
      rw [hbe] at hbe'
      have hn : n = k.toNat := (congrArg Prod.fst (Option.some.inj hbe')).symm
      have hn11 : n ≠ 11 := fun h0 => hne (UInt64.toNat_inj.mp (hn.symm.trans h0))
      by_cases heq : (q.1 == ed25519AlgBytes) = true
      · have hl : q.1.length = 11 := by
          rw [beq_iff_eq.mp heq]
          decide
        rw [hq, List.length_take] at hl
        omega
      · simp [heq, guardP] at h

/-- `decodeEd25519PubBlob` fails after a valid `"ssh-ed25519"` header if the key-length `be4`
disagrees with `32` or the remainder length disagrees with `32`. -/
private theorem ed25519_none_of_pk_bad {bs rest tail : List UInt8} {k : UInt64}
    (hlp : lengthPrefixed maxCipherNameLen bs = some (ed25519AlgBytes, rest))
    (hbe2 : be4 rest = some (k.toNat, tail))
    (hbad : k ≠ 32 ∨ (k = 32 ∧ tail.length ≠ 32)) :
    decodeEd25519PubBlob bs = none := by
  rw [decodeEd25519PubBlob, within]
  cases h : ed25519PubBlobP bs with
  | none => rfl
  | some p =>
    simp only [ed25519PubBlobP, ed25519PubKeyLen, parser_bind, parser_pure, bindP, hlp,
      beq_self_eq_true, guardP_true, pureP_eq] at h
    cases hlp2 : lengthPrefixed 32 rest with
    | none => simp [hlp2] at h
    | some q =>
      rw [hlp2] at h
      rcases (lengthPrefixed_eq_some 32 rest q.1 q.2).mp hlp2 with ⟨n, t2, hbe2', _, hl, hq, htl⟩
      rw [hbe2] at hbe2'
      have hp := Option.some.inj hbe2'
      have hn : n = k.toNat := (congrArg Prod.fst hp).symm
      have ht2 : t2 = tail := (congrArg Prod.snd hp).symm
      subst ht2
      rcases hbad with hne32 | ⟨hk32, htl_ne⟩
      · by_cases h32 : q.1.length = 32
        · rw [hq, List.length_take] at h32
          have : n ≠ 32 := fun h0 => hne32 (UInt64.toNat_inj.mp (hn.symm.trans h0))
          omega
        · simp [guardP, h32] at h
      · have hn32 : n = 32 := hn.trans (by simp [hk32])
        subst hn32
        simp only [hq, List.length_take, Nat.min_eq_left hl, decide_true, guardP_true,
          Option.some.injEq] at h
        have hp2 : p.2 = q.2 := by rw [← h]
        have hdrop := congrArg List.length htl
        simp only [List.length_drop] at hdrop
        rcases p with ⟨p1, p2⟩
        cases p2 with
        | nil =>
          rw [← hp2] at hdrop
          simp at hdrop
          omega
        | cons _ _ => rfl

/-- Close the success branch of `decodeEd25519PubBlobExec` from `alg` `lengthPrefixed`,
`pkLen = 32`, and `copyToSlice` postconditions. -/
private theorem ed25519_ok_of_parts {bs rest tail pk : List UInt8}
    (hlp : lengthPrefixed maxCipherNameLen bs = some (ed25519AlgBytes, rest))
    (hbe2 : be4 rest = some (32, tail))
    (hcopy : tail.length = 32 ∧ pk = tail) :
    decodeEd25519PubBlob bs = some pk := by
  have hlp2 : lengthPrefixed 32 rest = some (pk, []) :=
    (lengthPrefixed_eq_some 32 rest pk []).mpr
      ⟨32, tail, hbe2, Nat.le_refl _, by omega,
        by rw [hcopy.2, List.take_of_length_le (by omega)],
        (List.drop_eq_nil_of_le (by omega : tail.length ≤ 32)).symm⟩
  rw [decodeEd25519PubBlob, within_some]
  simp only [ed25519PubBlobP, ed25519PubKeyLen, parser_bind, parser_pure, bindP, hlp,
    beq_self_eq_true, guardP_true, pureP_eq, hlp2, hcopy.2, hcopy.1, decide_true]

/-- Header and algorithm-tag witnesses for `ed25519_ok_close`. -/
private structure Ed25519OkHead (rData s1 : Slice UInt8) (r : Window 0 rData.toList.length)
    (w1 : Window r.lo r.hi) (u0l u0h u1l u1h u2l u2h k : Nat) : Prop where
  /-- Algorithm length-prefixed field matched `"ssh-ed25519"`. -/
  hlp : lengthPrefixed maxCipherNameLen (Window.rest rData r) =
    some (ed25519AlgBytes, (rData.toList.drop u0l).take (u0h - u0l))
  /-- Key length prefix decoded to `k`. -/
  hbe2 : be4 ((s1.toList.drop u1l).take (u1h - u1l)) =
    some (k, (s1.toList.drop u2l).take (u2h - u2l))
  /-- Decoded key length equals 32. -/
  hk32 : k = 32
  /-- Slice `s1` aliases `rData`. -/
  hs1 : s1.toList = rData.toList
  /-- Input window for `be4` matches `u0`. -/
  hu1 : u1l = u0l ∧ u1h = u0h
  /-- Output window `w1` matches `u2`. -/
  hw1 : w1.lo = u2l ∧ w1.hi = u2h

/-- Key-copy witnesses for `ed25519_ok_close`. -/
private structure Ed25519OkCopy (rData s2 : Slice UInt8) (r : Window 0 rData.toList.length)
    (w1 w : Window r.lo r.hi) (u3l u3h a8l a8h n : Nat) (bv ov : List UInt8) : Prop where
  /-- Remaining window length equals 32. -/
  hw32 : ¬w1.hi - w1.lo ≠ 32
  /-- Slice `s2` aliases `rData`. -/
  hs2 : s2.toList = rData.toList
  /-- Copy source window matches `w1`. -/
  hu3 : u3l = w1.lo ∧ u3h = w1.hi
  /-- Copied byte count equals window width. -/
  hn : n = u3h - u3l
  /-- Destination prefix equals copied source slice. -/
  htk : bv.take n = (s2.toList.drop u3l).take (u3h - u3l)
  /-- Output slice equals `bv`. -/
  hov : ov = bv
  /-- Final window `w` matches `a8`. -/
  hw : w.lo = a8l ∧ w.hi = a8h
  /-- Remaining slice after copy is empty. -/
  hrem : (s2.toList.drop a8l).take (a8h - a8l) = []

/-- Close the success postcondition of `decodeEd25519PubBlobExec` from raw copy/window outputs. -/
private theorem ed25519_ok_close {rData s1 s2 : Slice UInt8}
    {r : Window 0 rData.toList.length} {w1 w : Window r.lo r.hi}
    {u0l u0h u1l u1h u2l u2h u3l u3h a8l a8h n k : Nat} {bv ov : List UInt8}
    (h : Ed25519OkHead rData s1 r w1 u0l u0h u1l u1h u2l u2h k ∧
      Ed25519OkCopy rData s2 r w1 w u3l u3h a8l a8h n bv ov) :
    decodeEd25519PubBlob (Window.rest rData r) = some (ov.take 32) ∧
      Window.rest rData w = [] := by
  obtain ⟨hh, hc⟩ := h
  have hbe2' := be4_rest_transport hh.hbe2
    ⟨hh.hk32, hh.hs1, hh.hu1.1, hh.hu1.2, hh.hw1.1, hh.hw1.2⟩
  have := hc.hw32
  have hlen32 : ((rData.toList.drop w1.lo).take (w1.hi - w1.lo)).length = 32 := by
    have := w1.inside
    have := r.inside
    simp only [List.length_take, List.length_drop]
    omega
  have hn32 : n = 32 := by
    have := hc.hn
    have := hc.hu3
    omega
  have hpk : ov.take 32 = (rData.toList.drop w1.lo).take (w1.hi - w1.lo) := by
    rw [hc.hov, ← hn32, hc.htk, hc.hs2, hc.hu3.1, hc.hu3.2]
  exact ⟨ed25519_ok_of_parts hh.hlp hbe2' ⟨hlen32, hpk⟩, by
    simpa only [Window.rest, hc.hs2, hc.hw.1, hc.hw.2] using hc.hrem⟩

/-- Rewrite the 11-byte `"ssh-ed25519"` slice literal to `ed25519AlgBytes`. -/
private theorem lit_eq_ed25519 {s : Slice UInt8} (h : s.toList = (#b"ssh-ed25519").toList) :
    s.toList = ed25519AlgBytes := by
  simpa [ed25519AlgBytes] using h

mp prove decodeEd25519PubBlobExec by
  mp_vcgen
  all_goals try have := r_data.bounded
  all_goals try have := pkOut.bounded
  all_goals try have := r.inside
  all_goals
    simp only [decodeEd25519PubBlobExec.Pre, decodeEd25519PubBlobExec.Post, readBE4.Pre,
      readBE4.Post, readerEq.Pre, readerEq.Post, copyToSlice.Pre, copyToSlice.Post,
      Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector,
      Slice.toList_ofVector, Vector.length_toList, Window.rest_length_of_slice,
      Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self, ↓reduceIte, sizeMax_eq,
      decide_eq_true_eq, bne_iff_ne, Scalar.toNat, Scalar.bound, id_eq] at *
  all_goals try (
    show Lean.Order.bot PUnit.unit
    exfalso
    grind only [Window.inside, Slice.bounded, sizeMax_eq])
  all_goals try grind only [Window.inside, Slice.bounded, Vector.length_toList, sizeMax_eq,
    = List.length_take, = List.length_drop]
  all_goals try (
    have := take_len_eq (by assumption) (by grind only [Window.inside, Slice.bounded, sizeMax_eq])
    grind only [Window.inside, Slice.bounded, Vector.length_toList, sizeMax_eq])
  case post.err =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    have hnone := (lengthPrefixed_eq_none maxCipherNameLen _).mpr
      (Or.inl ((be4_eq_none _).mp ((parser_rest_transport (p := be4)
        ⟨by assumption, And.left (by assumption), And.right (by assumption)⟩).symm.trans
        (h_readBE4.1.2 h_err))))
    simp [decodeEd25519PubBlob, within, ed25519PubBlobP, parser_bind, bindP, Window.rest, hnone]
  case post.ok.then =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    exact ed25519_none_of_alg_len_ne
      ((parser_rest_transport (p := be4)
        ⟨by assumption, And.left (by assumption), And.right (by assumption)⟩).symm.trans
        (h_readBE4.1.1 _ h_ok).1)
      h_then
  case post.ok.else.then =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    have h11 : _ = 11 := (congrArg UInt64.toNat (Classical.not_not.mp h_else)).trans (by decide)
    have hbe := be4_rest_transport (h_readBE4.1.1 _ h_ok).1
      ⟨h11, by assumption, And.left (by assumption), And.right (by assumption),
        And.left (by assumption), And.right (by assumption)⟩
    have hnone := (lengthPrefixed_eq_none maxCipherNameLen _).mpr
      (Or.inr ⟨11, _, hbe, Or.inr (by
        simp only [List.length_take, List.length_drop]
        omega)⟩)
    simp [decodeEd25519PubBlob, within, ed25519PubBlobP, parser_bind, bindP, Window.rest, hnone]
  case post.ok.else.else.then =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    have hlp := ed25519_alg_lp (r := r)
      ⟨⟨(h_readBE4.1.1 _ h_ok).1, h_else, by assumption, by assumption, by assumption⟩,
        ⟨by assumption, by assumption, by assumption, h_else_2⟩⟩
    have hne := readerEq_rest_ne
      ⟨h_readerEq.1, And.left (by assumption), And.right (by assumption),
        lit_eq_ed25519 (by assumption)⟩ h_then
    simp [decodeEd25519PubBlob, within, ed25519PubBlobP, parser_bind, parser_pure, bindP,
      guardP, hlp, hne]
  case post.ok.else.else.else.err =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    have hlp := ed25519_alg_lp (r := r)
      ⟨⟨(h_readBE4.1.1 _ h_ok).1, h_else, by assumption, by assumption, by assumption⟩,
        ⟨by assumption, by assumption, by assumption, h_else_2⟩⟩
    have heq := readerEq_rest_eq
      ⟨h_readerEq.1, And.left (by assumption), And.right (by assumption),
        lit_eq_ed25519 (by assumption)⟩ h_else_3
    have hnone := (lengthPrefixed_eq_none 32 _).mpr
      (Or.inl ((be4_eq_none _).mp ((parser_rest_transport (p := be4)
        ⟨by assumption, And.left (by assumption), And.right (by assumption)⟩).symm.trans
        (h_readBE4_2.1.2 h_err))))
    simp [decodeEd25519PubBlob, within, ed25519PubBlobP, ed25519PubKeyLen, parser_bind,
      parser_pure, bindP, guardP, hlp, heq, hnone]
  case post.ok.else.else.else.ok.then =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    have hlp := ed25519_alg_lp (r := r)
      ⟨⟨(h_readBE4.1.1 _ h_ok).1, h_else, by assumption, by assumption, by assumption⟩,
        ⟨by assumption, by assumption, by assumption, h_else_2⟩⟩
    rw [readerEq_rest_eq ⟨h_readerEq.1, And.left (by assumption), And.right (by assumption),
      lit_eq_ed25519 (by assumption)⟩ h_else_3] at hlp
    exact ed25519_none_of_pk_bad hlp
      ((parser_rest_transport (p := be4)
        ⟨by assumption, And.left (by assumption), And.right (by assumption)⟩).symm.trans
        (h_readBE4_2.1.1 _ h_ok_2).1)
      (Or.inl h_then)
  case post.ok.else.else.else.ok.else.then =>
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    have hlp := ed25519_alg_lp (r := r)
      ⟨⟨(h_readBE4.1.1 _ h_ok).1, h_else, by assumption, by assumption, by assumption⟩,
        ⟨by assumption, by assumption, by assumption, h_else_2⟩⟩
    rw [readerEq_rest_eq ⟨h_readerEq.1, And.left (by assumption), And.right (by assumption),
      lit_eq_ed25519 (by assumption)⟩ h_else_3] at hlp
    have hbe2 := be4_rest_transport (h_readBE4_2.1.1 _ h_ok_2).1
      ⟨rfl, by assumption, And.left (by assumption), And.right (by assumption),
        And.left (by assumption), And.right (by assumption)⟩
    exact ed25519_none_of_pk_bad hlp hbe2 (Or.inr ⟨Classical.not_not.mp h_else_4, by
      have := w.inside
      have := r.inside
      simp only [List.length_take, List.length_drop]
      omega⟩)
  case post.ok.else.else.else.ok.else.else.ok =>
    have hlp := ed25519_alg_lp (r := r)
      ⟨⟨(h_readBE4.1.1 _ h_ok).1, h_else, by assumption, by assumption, by assumption⟩,
        ⟨by assumption, by assumption, by assumption, h_else_2⟩⟩
    rw [readerEq_rest_eq ⟨h_readerEq.1, And.left (by assumption), And.right (by assumption),
      lit_eq_ed25519 (by assumption)⟩ h_else_3] at hlp
    rcases h_copyToSlice.1.1 _ h_ok_3 with ⟨hn_cp, _, htake_cp, hrem_cp⟩
    have h32 : _ = 32 := (congrArg UInt64.toNat (Classical.not_not.mp h_else_4)).trans (by decide)
    exact ⟨fun _ => ed25519_ok_close (r := r) (w := w)
      ⟨⟨hlp, (h_readBE4_2.1.1 _ h_ok_2).1, h32, by assumption, by assumption, by assumption⟩,
        ⟨h_else_5, by assumption, by assumption, hn_cp, htake_cp, by assumption, by assumption,
          hrem_cp⟩⟩,
      fun h => nomatch h⟩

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
      Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self, ↓reduceIte, sizeMax_eq] at *
  all_goals try simp_all only [Vector.length_toList, and_self, true_and]
  all_goals try first
    | exact trivial | decide | exact Nat.le_refl _
    | (fail_if_success show written _ _ = _ ∧ _
       fail_if_success show (written _ _ = _ ∧ _) ∧ _
       grind (splits := 0) only [Window.inside, Slice.bounded, Vector.length_toList, sizeMax_eq])
  case post =>
    have hblob := h_encodeEd25519PubBlobExec.1.1
    rw [h_encodeEd25519PubBlobExec.1.2.1] at hblob
    rw [← h_encodeBase64.1.2.1, h_encodeBase64.1.1,
      ← h_writeU8.1.2.1, h_writeU8.1.1, ← h_writeBytes.1.2.1, h_writeBytes.1.1]
    simp_all only [Window.rest, written, List.drop_zero, List.take_zero, List.nil_append,
      Nat.zero_add, Nat.sub_zero, encodeAuthLine, ed25519AlgBytes, List.append_assoc,
      List.append_nil, Vector.toList_mk, List.isEmpty_nil, ↓reduceIte, and_self,
      UInt8.ofNat_toNat, show UInt8.ofNat ' '.toNat = 32 from by decide]

private theorem stripTrailingEol_append_lf (init : List UInt8) :
    (2 ≤ (init ++ [0x0a]).length ∧ (init ++ [0x0a])[(init ++ [0x0a]).length - 2]? = some 0x0d →
      (init ++ [0x0a]).take ((init ++ [0x0a]).length - 2) = stripTrailingEol (init ++ [0x0a])) ∧
    (¬(2 ≤ (init ++ [0x0a]).length ∧ (init ++ [0x0a])[(init ++ [0x0a]).length - 2]? = some 0x0d) →
      (init ++ [0x0a]).take ((init ++ [0x0a]).length - 1) = stripTrailingEol (init ++ [0x0a])) := by
  constructor
  · intro hcr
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
        have hget := hcr.2
        rw [hinit_eq] at hget
        simp only [List.append_assoc, List.singleton_append, List.length_append,
          List.length_cons, List.length_nil] at hget
        have hidx : xs.reverse.length + 2 - 2 = xs.reverse.length := by omega
        rw [hidx, List.getElem?_append_right (Nat.le_refl _)] at hget
        simpa using hget
      subst hx
      rw [hinit_eq]
      simp [stripTrailingEol, List.reverse_append, show (0x0a : UInt8) = '\n' by decide,
        show (0x0d : UInt8) = '\r' by decide]
  · intro hnocr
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
        refine ⟨?_, ?_⟩
        · rw [hinit_eq]
          simp
        · rw [hinit_eq, hx]
          simp only [List.append_assoc, List.singleton_append, List.length_append,
            List.length_cons, List.length_nil]
          have hidx : xs.reverse.length + 2 - 2 = xs.reverse.length := by omega
          rw [hidx, List.getElem?_append_right (Nat.le_refl _)]
          simp
      rw [hinit_eq]
      simp [stripTrailingEol, List.reverse_append, hne_cr,
        show (0x0a : UInt8) = '\n' by decide, show (0x0d : UInt8) = '\r' by decide]
      have htk : (xs.reverse ++ [x, 10]).take (xs.length + 1) =
          ((xs.reverse ++ [x]) ++ [10]).take (xs.reverse ++ [x]).length := by
        simp
      rw [htk, List.take_left]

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
        have hbs : bs = [] := by
          have := congrArg List.reverse hbr
          simpa using this
        subst hbs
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
          exact (stripTrailingEol_append_lf init).1 hcr
        · rename_i hnocr
          cases h
          exact (stripTrailingEol_append_lf init).2 hnocr
    · cases h
  · cases h

private theorem b64Val_safe {c : UInt8} {v : Nat} (h : Base64.b64Val c = some v) :
    c ≠ ' ' ∧ c ≠ '\t' ∧ c ≠ '"' ∧ c ≠ '\\' ∧ c ≠ '\r' ∧ c ≠ '\n' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro hc
    subst hc
    have h1 := congrArg Option.isSome h
    simp only [Option.isSome_some] at h1
    exact absurd h1 (by decide)

private theorem decodeQuad_safe {c0 c1 c2 c3 : UInt8} {bs : List UInt8}
    (h : Base64.decodeQuad c0 c1 c2 c3 = some bs) :
    ∀ c ∈ [c0, c1, c2, c3],
      c ≠ ' ' ∧ c ≠ '\t' ∧ c ≠ '"' ∧ c ≠ '\\' ∧ c ≠ '\r' ∧ c ≠ '\n' := by
  simp only [Base64.decodeQuad] at h
  cases hu0 : Base64.b64Val c0 <;> simp [hu0] at h
  cases hu1 : Base64.b64Val c1 <;> simp [hu1] at h
  cases hu2 : Base64.b64Val c2 <;> simp [hu2] at h
  cases hu3 : Base64.b64Val c3 <;> simp [hu3] at h
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact b64Val_safe hu0
  · exact b64Val_safe hu1
  · exact b64Val_safe hu2
  · exact b64Val_safe hu3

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
      cases hu0 : Base64.b64Val c0 <;> simp [hu0] at h
      cases hu1 : Base64.b64Val c1 <;> simp [hu1] at h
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
        cases hu0 : Base64.b64Val c0 <;> simp [hu0] at h
        cases hu1 : Base64.b64Val c1 <;> simp [hu1] at h
        cases hu2 : Base64.b64Val c2 <;> simp [hu2] at h
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl
        · exact b64Val_safe hu0
        · exact b64Val_safe hu1
        · exact b64Val_safe hu2
        · rw [hc3]
          exact hpad
      · exact decodeQuad_safe h
  | c0 :: c1 :: c2 :: c3 :: d :: rest =>
    simp only [Base64.decode] at h
    cases hq : Base64.decodeQuad c0 c1 c2 c3 <;> simp [hq] at h
    cases htl : Base64.decode (d :: rest) <;> simp [htl] at h
    have hqs := decodeQuad_safe hq
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | rfl | hmem
    · exact hqs c (by simp)
    · exact hqs c (by simp)
    · exact hqs c (by simp)
    · exact hqs c (by simp)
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

/-- Parsed parts of an optionless `ssh-ed25519` `authorized_keys` line. This is proof-only
evidence. -/
private structure Ed25519LineParts (line trimmed b64 blob pk cmt : List UInt8) : Prop where
  /-- Line length fits within `maxAuthLineLen`. -/
  hlen : line.length ≤ maxAuthLineLen
  /-- `trimmed` is `stripTrailingEol line`. -/
  htrim : trimmed = stripTrailingEol line
  /-- `trimmed` splits into algorithm, space, Base64 key, and optional comment. -/
  heq : trimmed = ed25519AlgBytes ++ (' ' : UInt8) :: (b64 ++
    if cmt.isEmpty then [] else (' ' : UInt8) :: cmt)
  /-- Base64 token has exact Ed25519 public-blob length. -/
  hb64Len : b64.length = ed25519PubB64Len
  /-- Base64 token decodes to `blob`. -/
  hb64Dec : Base64.decode b64 = some blob
  /-- Public-key blob decodes to `pk`. -/
  hblobDec : decodeEd25519PubBlob blob = some pk
  /-- Comment fits within `maxAuthCommentLen`. -/
  hcmtLen : cmt.length ≤ maxAuthCommentLen
  /-- Comment does not start with horizontal whitespace. -/
  hcmtNoSp : ∀ b, cmt.head? = some b → isHorizSpace b = false
  /-- Comment contains no CR or LF bytes. -/
  hcmtNoEol : cmt.any (fun c => c == '\r' || c == '\n') = false

private theorem scanToken_ed25519_b64 {b64 blob cmt : List UInt8}
    (hb64Len : b64.length = ed25519PubB64Len) (hb64Dec : Base64.decode b64 = some blob) :
    let tail := if cmt.isEmpty then [] else (' ' : UInt8) :: cmt
    skipSpaces (b64 ++ tail) = b64 ++ tail ∧ scanToken (b64 ++ tail) = some (b64, tail) := by
  have hb64Safe : ∀ b ∈ b64,
      b ≠ '\r' ∧ b ≠ '\n' ∧ b ≠ '"' ∧ isHorizSpace b = false := by
    intro b hb
    have hds := decode_safe hb64Dec b hb
    refine ⟨hds.2.2.2.2.1, hds.2.2.2.2.2, hds.2.2.1, ?_⟩
    simp only [isHorizSpace, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨hds.1, hds.2.1⟩
  have hb64Ne : b64.isEmpty = false := by
    cases b64 with
    | nil => simp [ed25519PubB64Len] at hb64Len
    | cons _ _ => rfl
  constructor
  · apply skipSpaces_of_not_space
    intro b hb
    cases hb64 : b64 with
    | nil => simp [hb64, ed25519PubB64Len] at hb64Len
    | cons x xs =>
      rw [hb64] at hb
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hb
      subst hb
      exact (hb64Safe x (by simp [hb64])).2.2.2
  · have hrest : (if cmt.isEmpty then [] else (' ' : UInt8) :: cmt) = [] ∨
        ∃ b tl, (if cmt.isEmpty then [] else (' ' : UInt8) :: cmt) = b :: tl ∧
          isHorizSpace b = true := by
      cases hc : cmt.isEmpty
      · exact Or.inr ⟨' ', cmt, by simp, by decide⟩
      · exact Or.inl (by simp)
    simp only [scanToken, scanTokenAux_plain [] b64 _ hb64Safe hrest,
      Option.bind_eq_bind, Option.bind_some, List.reverse_nil, List.nil_append, hb64Ne]
    rfl

private theorem decodeAuthLine_of_ed25519_parts {line trimmed b64 blob pk cmt : List UInt8}
    (hp : Ed25519LineParts line trimmed b64 blob pk cmt) :
    decodeAuthLine line = some ⟨none, pk, cmt⟩ := by
  have halgSafe : ∀ b ∈ ed25519AlgBytes, b ≠ '\r' ∧ b ≠ '\n' ∧ b ≠ '"' ∧
      isHorizSpace b = false := by decide
  have halgNe : ed25519AlgBytes.isEmpty = false := by decide
  have halg : ed25519AlgBytes = ('s' : UInt8) :: (#b"sh-ed25519").toList := by decide
  have hlead : skipSpaces trimmed = trimmed := by
    rw [hp.heq]
    apply skipSpaces_of_not_space
    intro b hb
    rw [halg] at hb
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hb
    subst hb
    decide
  have hscan1 : scanToken trimmed =
      some (ed25519AlgBytes, (' ' : UInt8) :: (b64 ++
        if cmt.isEmpty then [] else (' ' : UInt8) :: cmt)) := by
    rw [hp.heq]
    simp only [scanToken,
      scanTokenAux_plain [] ed25519AlgBytes _ halgSafe (Or.inr ⟨' ', _, rfl, by decide⟩),
      Option.bind_eq_bind, Option.bind_some, List.reverse_nil, List.nil_append, halgNe]
    rfl
  obtain ⟨hb64_head, hscan2⟩ := scanToken_ed25519_b64 (cmt := cmt) hp.hb64Len hp.hb64Dec
  have hlen := hp.hlen
  have hcmtLen := hp.hcmtLen
  rw [decodeAuthLine, ite_eq_right (by omega), ← hp.htrim, hlead]
  have ⟨tl, htl⟩ : ∃ tl, trimmed = ('s' : UInt8) :: tl := by
    rw [hp.heq, halg]
    exact ⟨_, rfl⟩
  rw [htl] at hscan1 ⊢
  change (scanToken (('s' : UInt8) :: tl) >>= fun x =>
    if x.1 = ed25519AlgBytes then decodeAuthKeyAndComment none x.2
    else _) = _
  rw [hscan1]
  simp only [Option.bind_eq_bind, Option.bind_some, ↓reduceIte, decodeAuthKeyAndComment,
    show isHorizSpace (' ' : UInt8) = true by decide, Bool.not_true, Bool.false_eq_true,
    skipSpaces]
  rw [hb64_head, hscan2]
  simp only [Option.bind_some, hp.hb64Len, ne_eq, not_true_eq_false, ↓reduceIte, hp.hb64Dec,
    hp.hblobDec]
  have hcmt_skip : skipSpaces (if cmt.isEmpty then [] else (' ' : UInt8) :: cmt) = cmt := by
    cases hc : cmt.isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte, skipSpaces,
        show isHorizSpace (' ' : UInt8) = true by decide]
      exact skipSpaces_of_not_space cmt hp.hcmtNoSp
    · simp only [↓reduceIte, skipSpaces]
      exact (List.isEmpty_iff.mp hc).symm
  rw [hcmt_skip]
  simp only [show ¬cmt.length > maxAuthCommentLen by omega, ↓reduceIte, hp.hcmtNoEol,
    Bool.false_eq_true]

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

/-- Close `head?` non-horizontal-space check for `validateAuthComment`. -/
private theorem validateComment_head_nonspace {rData : Slice UInt8} {r : Window 0 rData.toList.length}
    (hne : 0 < r.hi - r.lo →
      ∀ h : r.lo < rData.len, rData.toVector[r.lo]'h ≠ 32 ∧ rData.toVector[r.lo]'h ≠ 9) :
    ∀ b, (Window.rest rData r).head? = some b → isHorizSpace b = false := by
  intro b hb
  cases hrl : Window.rest rData r with
  | nil => simp [hrl] at hb
  | cons hd tl =>
    rw [hrl] at hb
    simp only [List.head?_cons, Option.some.injEq] at hb
    subst hb
    have hpos : 0 < r.hi - r.lo := by
      have := Window.rest_length_of_slice rData r
      rw [hrl] at this
      simp only [List.length_cons] at this
      omega
    have := r.inside
    have hidx : r.lo < rData.toList.length := by omega
    have hidxV : r.lo < rData.len := by simpa [Slice.len] using hidx
    have hhd : rData.toVector[r.lo]'hidxV = hd := by
      simp only [Window.rest] at hrl
      have h1 := congrArg List.head? hrl
      rw [List.head?_take, ite_eq_right (by omega), List.head?_drop, List.getElem?_eq_getElem hidx] at h1
      simp only [List.head?_cons, Option.some.injEq] at h1
      exact h1
    have ⟨h32, h9⟩ := hne hpos hidxV
    simp only [isHorizSpace, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨fun heq => h32 (hhd.trans (by simpa using heq)),
      fun heq => h9 (hhd.trans (by simpa using heq))⟩

mp prove validateAuthComment by
  mp_vcgen
  all_goals try have := r_data.bounded
  all_goals try have := r.inside
  all_goals
    simp only [validateAuthComment.Pre, validateAuthComment.Post, findByte.Pre, findByte.Post,
      Window.len, Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector,
      Window.rest_length_of_slice, Nat.zero_add, Nat.add_zero, and_self, ↓reduceIte,
      sizeMax_eq, decide_eq_true_eq, beq_iff_eq, Scalar.toNat, Scalar.bound, id_eq] at *
  all_goals try exact trivial
  all_goals try (
    have := h_findByte.2.2
    simp only [this, Window.start_lo, Window.start_hi] at *)
  all_goals try (
    have := h_findByte_2.2.2
    simp only [this, Window.start_lo, Window.start_hi] at *)
  all_goals try (
    show Lean.Order.bot PUnit.unit
    exfalso
    grind only [Window.inside, Slice.bounded, sizeMax_eq])
  all_goals try grind only [Window.inside, Slice.bounded, Vector.length_toList, sizeMax_eq]
  all_goals try exact ⟨(fun h => by contradiction), (fun _ => trivial)⟩
  all_goals
    have h10 : UInt8.ofNat (UInt8.toNat 10) = ('\n' : UInt8) := by decide
    have h13 : UInt8.ofNat (UInt8.toNat 13) = ('\r' : UInt8) := by decide
    have hnoEol : (Window.rest r_data r).any (fun c => c == '\r' || c == '\n') = false := by
      have hf1 := h_findByte.2.1
      have hf2 := h_findByte_2.2.1
      have hlen : (Window.rest r_data r).length = r.hi - r.lo := Window.rest_length_of_slice r_data r
      simp only [Window.rest] at hf1 hf2 hlen
      exact not_any_cr_lf_of_findByte
        (by
          simp only [Window.rest]
          grind only [])
        (by
          simp only [Window.rest]
          grind only [])
    refine ⟨fun _ => ⟨by grind, ?_, hnoEol, ?_⟩, fun _ => trivial⟩
    · exact validateComment_head_nonspace (fun hpos h => by grind)
    · simp only [Window.rest]
      grind only []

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

/-- Endpoint conditions for advancing a window by one byte. This is proof-only evidence. -/
private structure AdvanceOneCond {a b c d : Nat} (s : Slice UInt8) (u : Window a b)
    (v : Window c d) : Prop where
  /-- Next window starts at `u.lo + 1`. -/
  loEq : v.lo = u.lo + 1
  /-- Next window preserves `u.hi`. -/
  hiEq : v.hi = u.hi
  /-- Current window is non-empty. -/
  ltHi : u.lo < u.hi
  /-- Lower endpoint is in bounds of `s`. -/
  inBounds : u.lo < s.toList.length

private theorem window_rest_advance_one {s : Slice UInt8} {a b c d : Nat}
    {u : Window a b} {v : Window c d} (hc : AdvanceOneCond s u v) :
    Window.rest s u = s.toList[u.lo]'(hc.inBounds) :: Window.rest s v := by
  simp only [Window.rest, hc.loEq, hc.hiEq]
  rw [List.drop_eq_getElem_cons hc.inBounds]
  have hlt := hc.ltHi
  have hsub : u.hi - u.lo = (u.hi - (u.lo + 1)) + 1 := by omega
  rw [hsub, List.take_succ_cons]

/-- Sub-slice and window conditions for `window_slice_eq_take`. This is proof-only evidence. -/
private structure SliceTakeEqCond {a b c d : Nat} (s x : Slice UInt8) (n : Nat)
    (w' : Window a b) (u : Window c d) : Prop where
  /-- Sub-slice equation produced by `takeReader`. -/
  ht :
    if w'.lo = 0 ∧ w'.lo + n - w'.lo = s.toList.length then x.toList = s.toList
    else x.toList = List.take (w'.lo + n - w'.lo) (List.drop w'.lo s.toList)
  /-- Sub-window starts at 0. -/
  subLo : u.lo = 0
  /-- Sub-window ends at `w'.lo + n - w'.lo`. -/
  subHi : u.hi = w'.lo + n - w'.lo
  /-- Requested prefix length fits inside `w'`. -/
  nLe : n ≤ w'.hi - w'.lo
  /-- Upper endpoint fits inside `s`. -/
  hiLe : w'.hi ≤ s.toList.length

private theorem window_slice_eq_take {s x : Slice UInt8} {n a b c d : Nat}
    {w' : Window a b} {u : Window c d} (hc : SliceTakeEqCond s x n w' u) :
    Window.rest x u = List.take n (Window.rest s w') := by
  have hw := w'.inside
  have ht := hc.ht
  have hn := hc.nLe
  have hb := hc.hiLe
  have htake : x.toList = List.take n (Window.rest s w') := by
    simp only [Window.rest, List.take_take]
    by_cases hfull : w'.lo = 0 ∧ w'.lo + n - w'.lo = s.toList.length
    · rw [ite_eq_left hfull] at ht
      simp [ht, hfull.1, show w'.hi = s.toList.length by omega,
        show n = s.toList.length by omega]
    · rw [ite_eq_right hfull] at ht
      simp [ht, show min n (w'.hi - w'.lo) = n by omega,
        show w'.lo + n - w'.lo = n by omega]
  have hlen : x.toList.length = n := by
    rw [htake, List.length_take, Window.rest, List.length_take, List.length_drop]
    omega
  simp only [Window.rest, hc.subLo, hc.subHi, List.drop_zero, show w'.lo + n - w'.lo = n by omega]
  rw [List.take_of_length_le (by omega), htake]

private theorem window_rest_eq_pair {s1 s2 : Slice UInt8} {a b c d : Nat}
    {u : Window a b} {v : Window c d}
    (hs : s1.toList = s2.toList) (hl : u.lo = v.lo ∧ u.hi = v.hi) :
    Window.rest s1 u = Window.rest s2 v := by
  simp only [Window.rest, hs, hl.1, hl.2]

private theorem window_rest_eq_pair_symm {s1 s2 : Slice UInt8} {a b c d : Nat}
    {w1 : Window a b} {w2 : Window c d} (hs : s2.toList = s1.toList)
    (hw : w1.lo = w2.lo ∧ w1.hi = w2.hi) : Window.rest s2 w2 = Window.rest s1 w1 := by
  simp only [Window.rest, hs, hw.1, hw.2]

private theorem rw_takeLine_rest {a b c d : List UInt8}
    (ht : takeLine 512 a = some (b, [])) (ha : a = c) (hb : b = d) :
    takeLine 512 c = some (d, []) := by
  subst ha hb
  exact ht

private theorem rw_findByte_rest {a b : List UInt8} {n : Nat}
    (hf : n = (List.takeWhile (fun x => x != UInt8.ofNat (UInt8.toNat 32)) a).length)
    (heq : a = b) :
    n = (List.takeWhile (fun x => x != (32 : UInt8)) b).length := by
  simpa only [heq, show UInt8.ofNat (UInt8.toNat 32) = (32 : UInt8) by decide] using hf

private theorem rw_readerEq_rest {xs ys target : List UInt8}
    (hdec : decide (xs = target) = true) (heq : xs = ys) : ys = target := by
  rw [← heq]
  exact of_decide_eq_true hdec

private theorem rw_b64_rest {xs ys out : List UInt8}
    (hdec : Base64.decode xs = some out) (heq : xs = ys) : Base64.decode ys = some out := by
  rwa [heq] at hdec

private theorem rw_blob_out {s1 : Slice UInt8} {lo a b c d : Nat}
    {u : Window a b} {v : Window c d} {init out pk l1 l2 : List UInt8}
    (h : decodeEd25519PubBlob (Window.rest s1 u) = some pk ∧
      (s1.toList = l1 ∧ l1 = l2 ∧ l1.length = 51) ∧
      (written l2 51 = written init lo ++ out ∧ lo = 0) ∧
      (u.lo = v.lo ∧ u.hi = v.hi) ∧ (v.lo = 0 ∧ v.hi = 51)) :
    decodeEd25519PubBlob out = some pk := by
  rcases h with ⟨hdec, hbuf, htail⟩
  rcases htail with ⟨hwb, hlo, hv0⟩
  have hl2 : l2.length = 51 := by
    rw [← hbuf.2.1]
    exact hbuf.2.2
  have h1 : written l2 51 = l2 := by
    simp only [written]
    exact List.take_of_length_le (by omega)
  have h0 : written init lo = [] := by
    rw [hwb.2]
    simp only [written, List.take_zero]
  have hout : l2 = out := by
    have hw := hwb.1
    rw [h1, h0, List.nil_append] at hw
    exact hw
  have hs_out : s1.toList = out := hbuf.1.trans (hbuf.2.1.trans hout)
  have hlen_out : out.length = 51 := by
    rw [← hout]
    exact hl2
  have hrest : Window.rest s1 u = out := by
    simp only [Window.rest, hlo.1, hlo.2, hv0.1, hv0.2, List.drop_zero, hs_out, Nat.sub_zero]
    exact List.take_of_length_le (by omega)
  rwa [hrest] at hdec

private theorem rw_cmt_rest {a b c d : List UInt8}
    (hrem : b = a) (ha : a = c) (hb : b = d) : d = c := by
  rw [← hb, ← ha]
  exact hrem

/-- Parsed components of an `ssh-ed25519` `authorized_keys` line before comment handling. -/
private structure AuthEd25519Body (raw trimmed rem b64 pk : List UInt8) : Prop where
  /-- Raw line length is within `maxAuthLineLen`. -/
  hline : raw.length ≤ maxAuthLineLen
  /-- Trimmed slice equals `stripTrailingEol raw`. -/
  htrim : trimmed = stripTrailingEol raw
  /-- Trimmed slice splits as `"ssh-ed25519 " ++ b64 ++ rem`. -/
  hsplit : trimmed = ed25519AlgBytes ++ (' ' : UInt8) :: (b64 ++ rem)
  /-- Base64 key token has length `ed25519PubB64Len`. -/
  hb64Len : b64.length = ed25519PubB64Len
  /-- Base64-decoded blob parses to the Ed25519 public key `pk`. -/
  hblob : ∃ blob, Base64.decode b64 = some blob ∧ decodeEd25519PubBlob blob = some pk

/-- Validated non-empty `authorized_keys` comment predicates. -/
private structure AuthCommentOk (cmt : List UInt8) : Prop where
  /-- Comment length fits within `maxAuthCommentLen`. -/
  hlen : cmt.length ≤ maxAuthCommentLen
  /-- Comment does not begin with horizontal whitespace. -/
  hnosp : ∀ x, cmt.head? = some x → isHorizSpace x = false
  /-- Comment contains no CR or LF bytes. -/
  hnoeol : cmt.any (fun c => c == '\r' || c == '\n') = false
  /-- Comment is non-empty. -/
  hne : 0 < cmt.length

/-- Split `"ssh-ed25519 "` off a trimmed line once `findByte ' '` returned 11 and `take 11` matched. -/
private theorem auth_split_ed25519 {line rest : List UInt8}
    (h1 : (line.takeWhile (fun x => x != (32 : UInt8))).length = 11 ∧ 12 ≤ line.length)
    (h2 : line.take 11 = ed25519AlgBytes ∧ line.drop 12 = rest) :
    line = ed25519AlgBytes ++ (' ' : UInt8) :: rest := by
  have hsp : (32 : UInt8) = (' ' : UInt8) := by decide
  have hs := takeWhile_ne_eq_split h1.1 (by omega)
  rw [h2.1, h2.2, hsp] at hs
  exact hs

/-- Split `"ssh-ed25519 "` and the 68-byte base64 key token off a trimmed `authorized_keys` line. -/
private theorem auth_body_of_parts {trimmed mid rem : List UInt8}
    (h1 : (trimmed.takeWhile (fun x => x != (32 : UInt8))).length = 11 ∧ 12 ≤ trimmed.length)
    (h2 : trimmed.take 11 = ed25519AlgBytes ∧ trimmed.drop 12 = mid)
    (h3 : rem = mid.drop 68) :
    trimmed = ed25519AlgBytes ++ (' ' : UInt8) :: (mid.take 68 ++ rem) := by
  rw [auth_split_ed25519 h1 h2, h3, List.take_append_drop]

/-- Close the non-empty-comment success branch of `decodeAuthEd25519LineExec`. -/
private theorem auth_finish_cmt {raw trimmed rem cmt b64 pk : List UInt8}
    (hb : AuthEd25519Body raw trimmed rem b64 pk)
    (hrem : rem = (' ' : UInt8) :: cmt) (hc : AuthCommentOk cmt) :
    decodeAuthLine raw = some ⟨none, pk, cmt⟩ := by
  have hne : cmt.isEmpty = false := by
    cases cmt with
    | nil =>
      have := hc.hne
      simp at this
    | cons _ _ => rfl
  have hfull : trimmed = ed25519AlgBytes ++ (' ' : UInt8) ::
      (b64 ++ if cmt.isEmpty then [] else (' ' : UInt8) :: cmt) := by
    simp only [hne, Bool.false_eq_true, ↓reduceIte, ← hrem, hb.hsplit]
  obtain ⟨blob, hdb, hdp⟩ := hb.hblob
  exact decodeAuthLine_of_ed25519_parts ⟨hb.hline, hb.htrim, hfull, hb.hb64Len, hdb, hdp,
    hc.hlen, hc.hnosp, hc.hnoeol⟩

/-- Transport a validated comment postcondition from `validateAuthComment` to `AuthCommentOk`. -/
private theorem auth_cmt_ok_of_vc {s1 s2 : Slice UInt8} {a b c d : Nat}
    {u : Window a b} {v : Window c d}
    (hvc : (Window.rest s1 u).length ≤ 128 ∧
      (∀ x, (Window.rest s1 u).head? = some x → isHorizSpace x = false) ∧
      (Window.rest s1 u).any (fun c => c == UInt8.ofNat '\r'.toNat || c == UInt8.ofNat '\n'.toNat) =
        false)
    (heq : (s1.toList = s2.toList ∧ u.lo = v.lo ∧ u.hi = v.hi) ∧
      0 < v.hi - v.lo ∧ v.hi ≤ s2.toList.length) :
    AuthCommentOk (Window.rest s2 v) := by
  have hrw : Window.rest s1 u = Window.rest s2 v :=
    window_rest_eq_pair heq.1.1 ⟨heq.1.2.1, heq.1.2.2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hrw]
    exact hvc.1
  · rw [← hrw]
    exact hvc.2.1
  · rw [← hrw]
    exact hvc.2.2
  · simp only [Window.rest, List.length_take, List.length_drop]
    omega

/-- Close the empty-comment success branch of `decodeAuthEd25519LineExec`. -/
private theorem auth_finish_nocmt {raw trimmed rem b64 pk : List UInt8}
    (hb : AuthEd25519Body raw trimmed rem b64 pk) (hrem : rem = []) :
    decodeAuthLine raw = some ⟨none, pk, []⟩ := by
  subst hrem
  obtain ⟨blob, hdb, hdp⟩ := hb.hblob
  exact decodeAuthLine_of_ed25519_parts ⟨hb.hline, hb.htrim, by simpa using hb.hsplit,
    hb.hb64Len, hdb, hdp, by simp, by simp, by simp⟩

/-- Extract the leading space byte from a `Window` equality witness. -/
private theorem auth_rem_cons_space {s : Slice UInt8} {a b c d : Nat}
    {u : Window a b} {v : Window c d}
    (huv : (v.lo = u.lo + 1 ∧ v.hi = u.hi) ∧ (0 < u.hi - u.lo ∧ u.hi ≤ s.toList.length))
    (h32 : ∀ h : u.lo < s.toList.length,
      s.toVector[u.lo]'(by simpa [Slice.len] using h) = (32 : UInt8)) :
    Window.rest s u = (' ' : UInt8) :: Window.rest s v := by
  have hidx : u.lo < s.toList.length := by
    have := u.inside
    omega
  have hstep := window_rest_advance_one (s := s) ⟨huv.1.1, huv.1.2, by omega, hidx⟩
  have hvec := Slice.toList_toVector s
  have hlenV : u.lo < s.toVector.toList.length := by
    rw [hvec]
    exact hidx
  have hopt := congrArg (fun l => l[u.lo]?) hvec
  rw [List.getElem?_eq_getElem hlenV, List.getElem?_eq_getElem hidx] at hopt
  have hbyte : s.toList[u.lo]'hidx = (' ' : UInt8) :=
    (Option.some.inj hopt).symm.trans ((h32 hidx).trans (by decide))
  rwa [hbyte] at hstep

/-- Extract `decide p = true` from `b = decide p` and `¬(!b) = true`. -/
private theorem readerEq_eq_true {b : Bool} {p : Prop} [Decidable p]
    (h1 : b = decide p) (h2 : ¬(!b) = true) : decide p = true := by
  cases b <;> simp_all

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

/-- Offset equations for `take_reader_rest_win`, ordering `shiEq` before `sloEq` so the
sub-reader window is pinned by its unique upper bound first. This is proof-only evidence. -/
private structure TakeWinOffsets (n wlo whi slo shi rlo rhi : Nat) : Prop where
  /-- Sub-reader upper bound matches `wlo + n - wlo`. -/
  shiEq : shi = wlo + n - wlo
  /-- Sub-reader starts at `0`. -/
  sloEq : slo = 0
  /-- Remainder starts at `wlo + n`. -/
  rloEq : rlo = wlo + n
  /-- Remainder preserves `whi`. -/
  rhiEq : rhi = whi
  /-- Requested prefix fits in the window. -/
  nLe : n ≤ whi - wlo

/-- Window-indexed wrapper for `take_reader_rest_raw` fixing `w`, `sub`, and `rem` endpoints. -/
private theorem take_reader_rest_win {s x : Slice UInt8} {n alo ahi blo bhi : Nat}
    {w rem : Window alo ahi} {sub : Window blo bhi}
    (ht : if w.lo = 0 ∧ w.lo + n - w.lo = s.toList.length then x.toList = s.toList
      else x.toList = (s.toList.drop w.lo).take (w.lo + n - w.lo))
    (hoff : TakeWinOffsets n w.lo w.hi sub.lo sub.hi rem.lo rem.hi) :
    (x.toList.drop sub.lo).take (sub.hi - sub.lo) =
      ((s.toList.drop w.lo).take (w.hi - w.lo)).take n ∧
    (s.toList.drop rem.lo).take (rem.hi - rem.lo) =
      ((s.toList.drop w.lo).take (w.hi - w.lo)).drop n :=
  take_reader_rest_raw ht ⟨hoff.sloEq, hoff.shiEq, hoff.rloEq, hoff.rhiEq, hoff.nLe⟩

mp prove decodeAuthEd25519LineExec by
  mp_vcgen
  all_goals try have := r_data.bounded
  all_goals try have := pkOut.bounded
  all_goals try have := r.inside
  all_goals
    simp only [decodeAuthEd25519LineExec.Pre, decodeAuthEd25519LineExec.Post, stripLineEnd.Pre,
      stripLineEnd.Post, findByte.Pre, findByte.Post, readerEq.Pre, readerEq.Post,
      Base64.decodeBase64.Pre, Base64.decodeBase64.Post, decodeEd25519PubBlobExec.Pre,
      decodeEd25519PubBlobExec.Post, validateAuthComment.Pre, validateAuthComment.Post,
      Window.pos, Window.end, Window.len, Window.start_lo, Window.start_hi, Slice.len,
      Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList, Nat.zero_add,
      Nat.add_zero, Nat.sub_zero, and_self, ↓reduceIte, sizeMax_eq,
      decide_eq_true_eq, beq_iff_eq, bne_iff_ne, Scalar.toNat, Scalar.bound, id_eq] at *
  all_goals try exact trivial
  all_goals try (
    have hfb1_lo : _ = _ := congrArg Window.lo h_findByte.2.2
    have hfb1_hi : _ = _ := congrArg Window.hi h_findByte.2.2
    simp only [Window.start_lo, Window.start_hi] at hfb1_lo hfb1_hi)
  all_goals try (
    have hfb2_lo : _ = _ := congrArg Window.lo h_findByte_2.2.2
    have hfb2_hi : _ = _ := congrArg Window.hi h_findByte_2.2.2
    simp only [Window.start_lo, Window.start_hi] at hfb2_lo hfb2_hi)
  all_goals try (
    have hreq_lo : _ = _ := congrArg Window.lo h_readerEq.2
    have hreq_hi : _ = _ := congrArg Window.hi h_readerEq.2
    simp only [Window.start_lo, Window.start_hi] at hreq_lo hreq_hi)
  all_goals try (
    show Lean.Order.bot PUnit.unit
    exfalso
    grind only [Window.inside, Slice.bounded, sizeMax_eq])
  all_goals try exact ⟨(fun h => by contradiction), (fun _ => trivial)⟩
  all_goals try grind only [Window.inside, Slice.bounded, Vector.length_toList, sizeMax_eq,
    = List.length_take, = List.length_drop]
  all_goals try (
    have := take_len_eq (by assumption) (by grind only [Window.inside, Slice.bounded, sizeMax_eq])
    grind only [Window.inside, Slice.bounded, Vector.length_toList, sizeMax_eq])
  all_goals
    refine ⟨fun _ => ?_, fun _ => trivial⟩
    obtain ⟨out, hb64Raw, hwbRaw, hbwLo, _, _⟩ := h_decodeBase64.1.1 h_ok_2
    have htl' := rw_takeLine_rest (h_stripLineEnd.1.1 h_ok)
      (window_rest_eq_pair (by assumption) (by assumption))
      (window_rest_eq_pair_symm (by assumption) (by assumption))
    obtain ⟨hlineLen, htrim⟩ := takeLine_eq_stripTrailingEol htl'
    have hsp1_eq := rw_findByte_rest h_findByte.2.1
      (window_rest_eq_pair (by assumption) (by assumption))
    have hdec_alg := readerEq_eq_true h_readerEq.1 h_else_3
    have halg_pre := (rw_readerEq_rest hdec_alg
      ((window_rest_eq_pair rfl (by assumption)).trans
        (window_slice_eq_take (s := r_data)
          ⟨by assumption, And.left (by assumption), And.right (by assumption),
            by grind only [Window.inside], by grind only [Window.inside]⟩))).trans
      (lit_eq_ed25519 (by assumption))
    have htr68 := take_reader_rest_win (s := r_data) (n := 68) (by assumption)
      ⟨And.right (by assumption), And.left (by assumption),
        And.left (by assumption), And.right (by assumption), by grind only [Window.inside]⟩
    have hdec_b64 := rw_b64_rest hb64Raw
      ((window_rest_eq_pair rfl (by assumption)).trans
        (window_slice_eq_take (s := r_data)
          ⟨by assumption, And.left (by assumption), And.right (by assumption),
            by grind only [Window.inside], by grind only [Window.inside]⟩))
    have hdec_blob := (rw_blob_out
      ⟨(h_decodeEd25519PubBlobExec.1 h_ok_3).1,
        ⟨by assumption, by assumption, Vector.length_toList⟩,
        ⟨by
          have hb2_51 : _ = 51 := hbwLo.trans (by omega)
          simpa only [hb2_51] using hwbRaw, by omega⟩,
        by assumption, by assumption⟩).trans
      (congrArg (fun l => some (List.take 32 l)) (by assumption : a.toList = _).symm)
    have htw11 := hsp1_eq.symm.trans (Classical.not_not.mp h_else_2)
    have hsplit_body := auth_body_of_parts
      ⟨htw11, by
        simp only [Window.rest, List.length_take, List.length_drop]
        exact Nat.le_min.mpr ⟨by grind only [Window.inside], by grind only [Window.inside]⟩⟩
      ⟨(congrArg (List.take 11)
          (window_rest_eq_pair rfl ⟨by grind only, by grind only⟩)).trans halg_pre,
        by
          simp only [Window.rest, List.drop_take, List.drop_drop]
          congr 1
          · grind only [Window.inside]
          · congr 1
            grind only [Window.inside]⟩
      htr68.2
    have hbody := AuthEd25519Body.mk (by simpa [maxAuthLineLen] using hlineLen) htrim
      hsplit_body
      (by
        simp only [List.length_take, Window.rest, List.length_drop, ed25519PubB64Len]
        exact Nat.min_eq_left
          (Nat.le_min.mpr ⟨by grind only [Window.inside], by grind only [Window.inside]⟩))
      ⟨out, hdec_b64, by simpa [ed25519PubKeyLen] using hdec_blob⟩
    have hvc := h_validateAuthComment.1 h_ok_4
  case post.ok.else.else.else.else.ok.else.ok.then.else.else.ok =>
    have hrem_cmt := rw_cmt_rest hvc.2.2.2
      (window_rest_eq_pair (by assumption) (by assumption))
      (window_rest_eq_pair_symm (by assumption) (by assumption))
    have hcons := auth_rem_cons_space (s := r_data)
      ⟨by assumption, h_then, by grind only [Window.inside]⟩
      (fun _ => by simpa using h_else_6)
    exact ⟨_, auth_finish_cmt hbody hcons
      (auth_cmt_ok_of_vc ⟨hvc.1, hvc.2.1, hvc.2.2.1⟩
        ⟨⟨by assumption, by grind only, by grind only⟩,
          by grind only [Window.inside], by grind only [Window.inside]⟩),
      hrem_cmt⟩
  case post.ok.else.else.else.else.ok.else.ok.else.ok =>
    have hrem_cmt := rw_cmt_rest hvc.2.2.2
      (window_rest_eq_pair (by assumption) (by assumption))
      (window_rest_eq_pair_symm (by assumption) (by assumption))
    have hrem_nil := hrem_cmt.trans (Window.rest_empty r_data _ (by grind only [Window.inside]))
    exact ⟨[], auth_finish_nocmt hbody (hrem_cmt.symm.trans hrem_nil), hrem_nil⟩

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

private theorem kdf_pow32 : UInt64.toNat (2 ^ 32) = 4294967296 := by decide

private theorem kdf_win_hi {r_data : Slice UInt8} {r : Window 0 r_data.toList.length}
    (u : Window r.lo r.hi) : u.hi ≤ r_data.toList.length :=
  Nat.le_trans u.inside.2.2.1 r.inside.2.2.1

private theorem kdf_eq_lp {bs xs ys tail : List UInt8}
    (hlp : lengthPrefixed maxKdfNameLen bs = some (xs, tail)) (heq : xs = ys) :
    lengthPrefixed maxKdfNameLen bs = some (ys, tail) := by
  rwa [heq] at hlp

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

private theorem kdf_be4_eq_nil {xs ys rem : List UInt8} {z : UInt64}
    (hbe : be4 ys = some (z.toNat, rem)) (heq : xs = ys) (hrem : rem = []) :
    be4 xs = some (z.toNat, []) := by
  rw [heq, hbe, hrem]

private theorem kdf_lp_rw {maxLen : Nat} {xs ys salt tail : List UInt8}
    (hlp : lengthPrefixed maxLen ys = some (salt, tail)) (heq : xs = ys) :
    lengthPrefixed maxLen xs = some (salt, tail) := by
  rwa [← heq] at hlp

private theorem kdf_eq_lit {s1 s2 : Slice UInt8} {a b : Nat} {u : Window a b} {f : Bool}
    (hr : f = decide (Window.rest s1 u = s2.toList)) (ht : f = true) :
    Window.rest s1 u = s2.toList :=
  of_decide_eq_true (hr.symm.trans ht)

private theorem kdf_advance_drop {r_data : Slice UInt8} {a b c d n : Nat}
    {u : Window a b} {v : Window c d} (hv : v.lo = u.lo + n ∧ v.hi = u.hi) :
    Window.rest r_data v = List.drop n (Window.rest r_data u) := by
  simp only [Window.rest, hv.1, hv.2, List.drop_take, List.drop_drop]
  congr 1
  omega

/-- Slices, windows, and length value for one `lengthPrefixed` step in `decodeKdfExec`. This is
proof-only data. -/
private structure KdfStepCtx where
  /-- Backing input slice. -/
  r_data : Slice UInt8
  /-- Reborrowed slice passed to `readBE4`. -/
  s_be : Slice UInt8
  /-- Sub-slice returned by `takeReader`. -/
  s_sub : Slice UInt8
  /-- Lower bound of `u`. -/
  a : Nat
  /-- Upper bound of `u`. -/
  b : Nat
  /-- Lower bound of `u_be`. -/
  c : Nat
  /-- Upper bound of `u_be`. -/
  d : Nat
  /-- Lower bound of `u'`. -/
  e : Nat
  /-- Upper bound of `u'`. -/
  f : Nat
  /-- Lower bound of `v_sub`. -/
  g : Nat
  /-- Upper bound of `v_sub`. -/
  h : Nat
  /-- Lower bound of `z`. -/
  i : Nat
  /-- Upper bound of `z`. -/
  j : Nat
  /-- Input window before `readBE4`. -/
  u : Window a b
  /-- Reborrowed window passed to `readBE4`. -/
  u_be : Window c d
  /-- Post-`readBE4` window returned by `readBE4`. -/
  b_be : Window u_be.lo u_be.hi
  /-- Remainder window after `readBE4`. -/
  u' : Window e f
  /-- Sub-reader window inside `s_sub`. -/
  v_sub : Window g h
  /-- Remainder window after `takeReader`. -/
  z : Window i j
  /-- Decoded 64-bit length prefix. -/
  n : UInt64

/-- Endpoint equality between two `Window` values. This is proof-only evidence. -/
private structure WinBoundsEq {a b c d : Nat} (w1 : Window a b) (w2 : Window c d) : Prop where
  /-- Lower endpoints agree. -/
  loEq : w1.lo = w2.lo
  /-- Upper endpoints agree. -/
  hiEq : w1.hi = w2.hi

private theorem WinBoundsEq.of_and {a b c d : Nat} {w1 : Window a b} {w2 : Window c d}
    (h : w1.lo = w2.lo ∧ w1.hi = w2.hi) : WinBoundsEq w1 w2 :=
  ⟨h.1, h.2⟩

/-- Target offset and length equality for a `Window`. This is proof-only evidence. -/
private structure WinSpanEq {a b : Nat} (w : Window a b) (lo hi : Nat) : Prop where
  /-- Lower endpoint matches `lo`. -/
  loEq : w.lo = lo
  /-- Upper endpoint matches `hi`. -/
  hiEq : w.hi = hi

private theorem WinSpanEq.of_and {a b lo hi : Nat} {w : Window a b}
    (h : w.lo = lo ∧ w.hi = hi) : WinSpanEq w lo hi :=
  ⟨h.1, h.2⟩

/-- Bounds and sub-reader witnesses for one `lengthPrefixed` step in `decodeKdfExec`. This is
proof-only evidence. -/
private structure KdfStepCond (maxLen : Nat) (c : KdfStepCtx) : Prop where
  /-- Outer `be4` read on `c.s_be` from `c.u_be` to `c.b_be`. -/
  hbe : be4 (Window.rest c.s_be c.u_be) = some (c.n.toNat, Window.rest c.s_be c.b_be)
  /-- Backing slice equality for `c.s_be`. -/
  hs_be : c.s_be.toList = c.r_data.toList
  /-- Reborrowed window `u_be` matches `u`. -/
  hu_be : WinBoundsEq c.u_be c.u
  /-- Remainder window `u'` matches `b_be`. -/
  hu' : WinBoundsEq c.u' c.b_be
  /-- Decoded length fits within `maxLen`. -/
  hmax : ¬maxLen < c.n.toNat
  /-- Decoded length fits within `c.u'`. -/
  hlen : ¬c.u'.hi - c.u'.lo < c.n.toNat
  /-- Upper endpoint of `c.u'` fits inside `c.r_data`. -/
  hhi : c.u'.hi ≤ c.r_data.toList.length
  /-- `takeReader` sub-slice equation for `c.s_sub`. -/
  ht :
    if c.u'.lo = 0 ∧ c.u'.lo + c.n.toNat - c.u'.lo = c.r_data.toList.length then
      c.s_sub.toList = c.r_data.toList
    else c.s_sub.toList = List.take (c.u'.lo + c.n.toNat - c.u'.lo) (List.drop c.u'.lo c.r_data.toList)
  /-- Sub-window bounds from `takeReader`. -/
  hv : WinSpanEq c.v_sub 0 (c.u'.lo + c.n.toNat - c.u'.lo)
  /-- Remainder window bounds from `takeReader`. -/
  hz : WinSpanEq c.z (c.u'.lo + c.n.toNat) c.u'.hi

private theorem kdf_step_lp {maxLen : Nat} {c : KdfStepCtx} (hc : KdfStepCond maxLen c) :
    lengthPrefixed maxLen (Window.rest c.r_data c.u) =
      some (Window.rest c.s_sub c.v_sub, Window.rest c.r_data c.z) := by
  have hu'_in := c.u'.inside
  have hbe' : be4 (Window.rest c.r_data c.u) = some (c.n.toNat, Window.rest c.r_data c.u') := by
    simpa only [Window.rest, hc.hs_be, hc.hu_be.loEq, hc.hu_be.hiEq, hc.hu'.loEq, hc.hu'.hiEq] using
      hc.hbe
  have hmax := hc.hmax
  have hlen := hc.hlen
  have hhi := hc.hhi
  have hn_le : c.n.toNat ≤ c.u'.hi - c.u'.lo := by omega
  have htake : Window.rest c.s_sub c.v_sub = List.take c.n.toNat (Window.rest c.r_data c.u') :=
    window_slice_eq_take ⟨hc.ht, hc.hv.loEq, hc.hv.hiEq, hn_le, hhi⟩
  have hdrop : Window.rest c.r_data c.z = List.drop c.n.toNat (Window.rest c.r_data c.u') :=
    kdf_advance_drop ⟨hc.hz.loEq, hc.hz.hiEq⟩
  have hrlen : (Window.rest c.r_data c.u').length = c.u'.hi - c.u'.lo := by
    simp only [Window.rest, List.length_take, List.length_drop]
    omega
  rw [lengthPrefixed_eq_some]
  exact ⟨c.n.toNat, Window.rest c.r_data c.u', hbe', by omega, by omega, htake, hdrop⟩

/-- Slices and windows for a zero-length `lengthPrefixed` step in `decodeKdfExec`. This is
proof-only data. -/
private structure KdfZeroCtx where
  /-- Backing input slice. -/
  r_data : Slice UInt8
  /-- Reborrowed slice passed to `readBE4`. -/
  s_be : Slice UInt8
  /-- Lower bound of `u`. -/
  a : Nat
  /-- Upper bound of `u`. -/
  b : Nat
  /-- Lower bound of `u_be`. -/
  c : Nat
  /-- Upper bound of `u_be`. -/
  d : Nat
  /-- Lower bound of `v`. -/
  e : Nat
  /-- Upper bound of `v`. -/
  f : Nat
  /-- Input window before `readBE4`. -/
  u : Window a b
  /-- Reborrowed window passed to `readBE4`. -/
  u_be : Window c d
  /-- Post-`readBE4` window. -/
  b_be : Window u_be.lo u_be.hi
  /-- Remainder window after `readBE4`. -/
  v : Window e f
  /-- Decoded zero length. -/
  z : UInt64

/-- Proof witnesses for `kdf_lp_zero`. This is proof-only evidence. -/
private structure KdfZeroCond (c : KdfZeroCtx) : Prop where
  /-- Outer `be4` read on `c.s_be`. -/
  hbe : be4 (Window.rest c.s_be c.u_be) = some (c.z.toNat, Window.rest c.s_be c.b_be)
  /-- Decoded length is zero. -/
  hz : ¬c.z ≠ 0
  /-- Backing slice equality. -/
  hs_be : c.s_be.toList = c.r_data.toList
  /-- Input window alignment. -/
  hu_be : WinBoundsEq c.u_be c.u
  /-- Output window alignment. -/
  hv : WinBoundsEq c.v c.b_be

private theorem kdf_lp_zero {maxLen : Nat} {c : KdfZeroCtx} (hc : KdfZeroCond c) :
    lengthPrefixed maxLen (Window.rest c.r_data c.u) = some ([], Window.rest c.r_data c.v) := by
  have hz0 : c.z = 0 := Classical.not_not.mp hc.hz
  have hbe' : be4 (Window.rest c.r_data c.u) = some (0, Window.rest c.r_data c.v) := by
    simpa only [Window.rest, hc.hs_be, hc.hu_be.loEq, hc.hu_be.hiEq, hc.hv.loEq, hc.hv.hiEq, hz0,
      UInt64.toNat_zero] using hc.hbe
  rw [lengthPrefixed_eq_some]
  exact ⟨0, Window.rest c.r_data c.v, hbe', Nat.zero_le _, Nat.zero_le _, rfl, rfl⟩

/-- Slice and window witnesses identifying a KDF name reader as `"none"`. This is a mix of data
and proof-only evidence. -/
private structure KdfNoneNameEq {a1 b1 : Nat} (s1 : Slice UInt8) (w1 : Window a1 b1) where
  /-- Literal slice containing `"none"`. -/
  sLit : Slice UInt8
  /-- Lower bound of `w2`. -/
  c : Nat
  /-- Upper bound of `w2`. -/
  d : Nat
  /-- Reborrowed window passed to `readerEq`. -/
  w2 : Window c d
  /-- Reborrowed window matches `w1`. -/
  hw : WinBoundsEq w2 w1
  /-- `readerEq` matched `sLit`. -/
  hname : Window.rest s1 w2 = sLit.toList
  /-- Literal slice equals `noneBytes`. -/
  hlit : sLit.toList = noneBytes

private theorem kdf_eq_none_lp {bs tail : List UInt8} {a1 b1 : Nat} {s1 : Slice UInt8}
    {w1 : Window a1 b1}
    (hlp : lengthPrefixed maxKdfNameLen bs = some (Window.rest s1 w1, tail))
    (heq : KdfNoneNameEq s1 w1) :
    lengthPrefixed maxKdfNameLen bs = some (noneBytes, tail) := by
  have h1 : Window.rest s1 w1 = noneBytes :=
    (window_rest_eq_pair_symm rfl ⟨heq.hw.loEq, heq.hw.hiEq⟩).trans (heq.hname.trans heq.hlit)
  rwa [h1] at hlp

/-- Slice and window witnesses identifying a KDF name reader as `"bcrypt"` after a failed `"none"`
check. This is a mix of data and proof-only evidence. -/
private structure KdfBcryptNameEq {a1 b1 : Nat} (s1 : Slice UInt8) (w1 : Window a1 b1) where
  /-- Reborrowed slice passed to the second `readerEq`. -/
  s2 : Slice UInt8
  /-- Literal slice containing `"bcrypt"`. -/
  sLit : Slice UInt8
  /-- Lower bound of `w2`. -/
  a2 : Nat
  /-- Upper bound of `w2`. -/
  b2 : Nat
  /-- Lower bound of `w3'`. -/
  a3 : Nat
  /-- Upper bound of `w3'`. -/
  b3 : Nat
  /-- Lower bound of `w4`. -/
  a4 : Nat
  /-- Upper bound of `w4`. -/
  b4 : Nat
  /-- First `readerEq` window. -/
  w2 : Window a2 b2
  /-- Window returned after first `readerEq`. -/
  w3 : Window w2.lo w2.hi
  /-- Restored local window after first `readerEq`. -/
  w3' : Window a3 b3
  /-- Second `readerEq` window. -/
  w4 : Window a4 b4
  /-- Second slice has the same bytes as the first. -/
  hs : s1.toList = s2.toList
  /-- First `readerEq` window matched `w1`. -/
  hw2 : WinBoundsEq w2 w1
  /-- First `readerEq` restored `w3` to `w2.start`. -/
  hstart : w3 = w2.start
  /-- Restored local window matched `w3`. -/
  hw3' : WinBoundsEq w3' w3
  /-- Second `readerEq` window matched `w3'`. -/
  hw4 : WinBoundsEq w4 w3'
  /-- Second `readerEq` matched `sLit`. -/
  hmatch : Window.rest s2 w4 = sLit.toList
  /-- Literal slice equals `bcryptBytes`. -/
  hlit : sLit.toList = bcryptBytes

private theorem kdf_eq_bcrypt_lp {bs tail : List UInt8} {a1 b1 : Nat} {s1 : Slice UInt8}
    {w1 : Window a1 b1}
    (hlp : lengthPrefixed maxKdfNameLen bs = some (Window.rest s1 w1, tail))
    (heq : KdfBcryptNameEq s1 w1) :
    lengthPrefixed maxKdfNameLen bs = some (bcryptBytes, tail) := by
  have h1 : Window.rest s1 w1 = Window.rest heq.s2 heq.w4 := by
    simp only [Window.rest, heq.hs, heq.hw4.loEq, heq.hw4.hiEq, heq.hw3'.loEq, heq.hw3'.hiEq,
      heq.hstart, Window.start_lo, Window.start_hi, heq.hw2.loEq, heq.hw2.hiEq]
  rw [h1, heq.hmatch, heq.hlit] at hlp
  exact hlp

/-- Slices and windows for a final `readBE4` step that consumes all remaining bytes. This is
proof-only data. -/
private structure KdfBe4NilCtx where
  /-- Slice passed to `readBE4`. -/
  s1 : Slice UInt8
  /-- Slice backing the prior `readLengthPrefixed` remainder. -/
  s2 : Slice UInt8
  /-- Lower bound of `w1`. -/
  a : Nat
  /-- Upper bound of `w1`. -/
  b : Nat
  /-- Lower bound of `wMid`. -/
  cm : Nat
  /-- Upper bound of `wMid`. -/
  dm : Nat
  /-- Lower bound of `w0`. -/
  c : Nat
  /-- Upper bound of `w0`. -/
  d : Nat
  /-- Lower bound of `wEnd`. -/
  e : Nat
  /-- Upper bound of `wEnd`. -/
  f : Nat
  /-- Input window passed to `readBE4`. -/
  w1 : Window a b
  /-- Post-`readBE4` window. -/
  b1 : Window w1.lo w1.hi
  /-- Intermediate local window between `readLengthPrefixed` and `readBE4`. -/
  wMid : Window cm dm
  /-- Remainder window from `readLengthPrefixed`. -/
  w0 : Window c d
  /-- Reborrowed window checked for zero remaining bytes. -/
  wEnd : Window e f
  /-- Decoded 64-bit round count. -/
  z : UInt64

/-- Proof witnesses for `kdf_be4_eq_nil_win`. This is proof-only evidence. -/
private structure KdfBe4NilCond (c : KdfBe4NilCtx) : Prop where
  /-- `be4` parse result on `c.s1` / `c.w1`. -/
  hbe : be4 (Window.rest c.s1 c.w1) = some (c.z.toNat, Window.rest c.s1 c.b1)
  /-- Backing slices agree. -/
  hs : c.s2.toList = c.s1.toList
  /-- Input window alignment to intermediate window. -/
  hw1 : WinBoundsEq c.w1 c.wMid
  /-- Intermediate window alignment to remainder window. -/
  hw0 : WinBoundsEq c.wMid c.w0
  /-- Post-read window alignment. -/
  hb : WinBoundsEq c.wEnd c.b1
  /-- Zero bytes remain in `c.wEnd`. -/
  hnil : ¬c.wEnd.hi - c.wEnd.lo ≠ 0

private theorem kdf_be4_eq_nil_win {c : KdfBe4NilCtx} (hc : KdfBe4NilCond c) :
    be4 (Window.rest c.s2 c.w0) = some (c.z.toNat, []) := by
  have h1 : Window.rest c.s2 c.w0 = Window.rest c.s1 c.w1 := by
    simp only [Window.rest, hc.hs, hc.hw1.loEq, hc.hw1.hiEq, hc.hw0.loEq, hc.hw0.hiEq]
  have h0 : c.wEnd.hi - c.wEnd.lo = 0 := Classical.not_not.mp hc.hnil
  have hbi : c.b1.hi - c.b1.lo = 0 := by
    have := hc.hb.loEq
    have := hc.hb.hiEq
    omega
  have hrem : Window.rest c.s1 c.b1 = [] := by
    simp only [Window.rest, hbi, List.take_zero]
  rw [h1, hc.hbe, hrem]

private theorem kdf_none_close {bs mid tail : List UInt8}
    (h1 : lengthPrefixed maxKdfNameLen bs = some (noneBytes, mid))
    (h2 : lengthPrefixed maxKdfOptsLen mid = some ([], tail)) :
    kdfP bs = some (.none, tail) := by
  simp only [kdfP, parser_bind, parser_pure, parser_failure, bindP, h1, h2, ↓reduceIte, pureP]

/-- Parsed components of a `bcrypt` KDF section for `kdf_bcrypt_close`. -/
private structure KdfBcryptParts (bs mid tail opts salt afterSalt : List UInt8)
    (rounds : UInt64) : Prop where
  /-- KDF name decoded to `"bcrypt"`. -/
  h1 : lengthPrefixed maxKdfNameLen bs = some (bcryptBytes, mid)
  /-- KDF options decoded to `opts`. -/
  h2 : lengthPrefixed maxKdfOptsLen mid = some (opts, tail)
  /-- Salt decoded from `opts`. -/
  h3 : lengthPrefixed maxBcryptSaltLen opts = some (salt, afterSalt)
  /-- Round count decoded from the remainder of `opts`. -/
  h4 : be4 afterSalt = some (rounds.toNat, [])
  /-- Salt is non-empty. -/
  hsalt : 1 ≤ salt.length
  /-- Round count is positive. -/
  hrounds : 0 < rounds.toNat

private theorem kdf_bcrypt_close {bs mid tail opts salt afterSalt : List UInt8}
    {rounds : UInt64} (h : KdfBcryptParts bs mid tail opts salt afterSalt rounds) :
    kdfP bs = some (.bcrypt salt rounds.toUInt32, tail) := by
  have hne : bcryptBytes ≠ noneBytes := by decide
  have hu32 : UInt32.ofNat rounds.toNat = rounds.toUInt32 := rfl
  simp only [kdfP, parser_bind, parser_pure, parser_failure, bindP, h.h1, h.h2, hne, ↓reduceIte]
  have hwin : within opts
      (do
        let s ← lengthPrefixed maxBcryptSaltLen
        let r ← u32BE
        guardP (decide (1 ≤ s.length ∧ 0 < r.toNat))
        pure (OpenSshKdf.bcrypt s r)) =
      some (OpenSshKdf.bcrypt salt rounds.toUInt32) := by
    rw [within_some]
    have hrt' : rounds.toUInt32.toNat = rounds.toNat := by
      have hlt := be4_lt h.h4
      change (UInt32.ofNat rounds.toNat).toNat = rounds.toNat
      simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt]
    simp only [parser_bind, parser_pure, bindP, h.h3, u32BE, mapP, h.h4, guardP, hu32, hrt',
      h.hsalt, h.hrounds, and_self, decide_true, ↓reduceIte, pureP]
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
      ((ok c0 : Result Unit OpenSshCipher) = err () → True) := by
  refine ⟨fun c hc => ?_, fun h => nomatch h⟩
  injection hc with hc'
  subst hc'
  exact ⟨h, trivial⟩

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
  all_goals try have := w.inside
  all_goals try have := w_data.bounded
  all_goals
    simp_all only [writeCipherNameExec.Pre, writeCipherNameExec.Post, writeLengthPrefixed.Pre,
      writeLengthPrefixed.Post, Window.pos, Window.end, Window.start_lo, Window.start_hi,
      Slice.len, Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList,
      Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self, true_and, sizeMax_eq,
      ↓reduceIte, OpenSshCipher.nameBytes, Vector.toList_mk]
  all_goals try first
    | exact trivial | decide | exact Nat.le_refl _
    | (exfalso
       omega)
    | (simp only [List.length_cons, List.length_nil] at *
       first
       | omega
       | (rw [← h_writeLengthPrefixed.1.2.1]
          exact h_writeLengthPrefixed.1.1)
       | grind (splits := 0) only [Window.inside, Slice.bounded, Vector.length_toList, sizeMax_eq])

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
      rw [← h_writeBE4_2.1.2.1, h_writeBE4_2.1.1, ← h_writeLengthPrefixed_2.1.2.1,
        h_writeLengthPrefixed_2.1.1, ← h_writeBE4.1.2.1, h_writeBE4.1.1,
        ← h_writeLengthPrefixed.1.2.1, h_writeLengthPrefixed.1.1]
      simp only [List.append_assoc, Nat.mod_eq_of_lt hlt, hrt, hmod, hslen, true_and, and_true]
      rw [h_writeBE4_2.1.2.1]
      have hs := h_pre.1
      have hbd : ∀ a b : Nat, b ≤ 32 →
          a ≤ a + 4 + (1 + 1 + 1 + 1 + 1 + 1) + 4 + 4 + b + 4 ∧
            a + 4 + (1 + 1 + 1 + 1 + 1 + 1) + 4 + 4 + b + 4 ≤ a + 54 :=
        fun a b hb => by omega
      exact hbd _ _ hs
  all_goals first
    | exact trivial | decide | exact Nat.le_refl _ | exact (slice_le_max _).2
    | (have h1 := (by assumption : Window 0 w_data.toList.length).inside
       have h2 := (slice_le_max w_data).2
       simp only [sizeMax_eq] at h1
       try (
         have hlt : rounds.toNat < 2 ^ 32 := rounds.toBitVec.isLt
         have hrt : rounds.toUInt64.toNat = rounds.toNat := by simp
         simp only [hrt])
       try (
         have hmod : (salt.toList.length + 8) % 2 ^ 64 = salt.toList.length + 8 :=
           Nat.mod_eq_of_lt (by omega)
         simp only [hmod])
       repeat' apply And.intro
       all_goals first | exact trivial | exact Nat.zero_le _ | decide | omega)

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
  all_goals try first
    | exact trivial | decide | exact Nat.le_refl _
    | (exfalso
       omega)
    | (fail_if_success show written _ _ = _ ∧ _
       fail_if_success show (written _ _ = _ ∧ _) ∧ _
       grind (splits := 0) only [Window.inside, Slice.bounded, Vector.length_toList, sizeMax_eq])
  all_goals
    try (
      rw [← h_writeU8.1.2.1, h_writeU8.1.1, ← h_writeBytes.1.2.1, h_writeBytes.1.1]
      simp only [openSshMagicBytes, Vector.toList_mk, List.append_assoc, UInt8.ofNat_toNat])
    repeat' apply And.intro
    all_goals first | rfl | exact trivial | omega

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
  all_goals try first
    | exact trivial | decide | exact Nat.le_refl _
    | (fail_if_success show written _ _ = _ ∧ _
       fail_if_success show (written _ _ = _ ∧ _) ∧ _
       grind (splits := 0) only [Window.inside, Slice.bounded, Vector.length_toList, sizeMax_eq])
  all_goals
    have hpk_len : (encodeEd25519PubBlob pk.toList).length = 51 :=
      length_encodeEd25519PubBlob (by
        dsimp only [ed25519PubKeyLen]
        omega)
    try (
      rw [← h_encodeEd25519PubBlobExec.1.2.1, h_encodeEd25519PubBlobExec.1.1,
        ← h_writeBE4_2.1.2.1, h_writeBE4_2.1.1, ← h_writeBE4.1.2.1, h_writeBE4.1.1]
      simp only [fmtLengthPrefixed, hpk_len, List.append_assoc])
    repeat' apply And.intro
    all_goals first | rfl | exact trivial | omega

/-- Bounded input slice lengths for `encodeOpenSshEnvelopeExec`. -/
public abbrev OpenSshEnvelopeInputsOk (salt pk priv tag : Slice UInt8) : Prop :=
  salt.len ≤ maxBcryptSaltLen ∧ pk.len = ed25519PubKeyLen ∧
    priv.len ≤ maxPrivSectionLen ∧ tag.len ≤ openSshAeadTagLen

public mp def encodeOpenSshEnvelopeExec (w : &mut Writer UInt8) (cipher : OpenSshCipher)
    (kind : OpenSshKdfKind) (salt pk priv tag : &[UInt8]) (rounds : UInt32) requires
    OpenSshEnvelopeInputsOk salt pk priv tag ∧ w.pos + maxKeyEnvelopeLen ≤ w.end ensures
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
      OpenSshEnvelopeInputsOk,
      encodeOpenSshEnvelopeHeaderExec.Pre, encodeOpenSshEnvelopeHeaderExec.Post,
      encodeOpenSshEnvelopePubExec.Pre, encodeOpenSshEnvelopePubExec.Post,
      writeLengthPrefixed.Pre, writeLengthPrefixed.Post, writeBytes.Pre, writeBytes.Post,
      Window.pos, Window.end, Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector,
      Slice.toList_ofVector, Vector.length_toList, Nat.zero_add, Nat.add_zero,
      Nat.sub_zero, and_self, ↓reduceIte, sizeMax_eq]
  all_goals try first
    | exact trivial | decide | exact Nat.le_refl _
    | (exfalso
       omega)
    | (fail_if_success show written _ _ = _ ∧ _
       fail_if_success show (written _ _ = _ ∧ _) ∧ _
       grind (splits := 0) only [Window.inside, Slice.bounded, Vector.length_toList, sizeMax_eq])
  all_goals
    try (
      rw [← h_writeBytes.1.2.1, h_writeBytes.1.1, ← h_writeLengthPrefixed.1.2.1,
        h_writeLengthPrefixed.1.1, ← h_encodeOpenSshEnvelopePubExec.1.2.1,
        h_encodeOpenSshEnvelopePubExec.1.1]
      simp only [encodeOpenSshEnvelope, fmtLengthPrefixed, List.append_assoc])
    repeat' apply And.intro
    all_goals first | rfl | exact trivial | omega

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
  all_goals try have := r_data.bounded
  all_goals try have := saltOut.bounded
  all_goals try have := r.inside
  all_goals
    simp only [decodeKdfExec.Pre, decodeKdfExec.Post, readBE4.Pre, readBE4.Post,
      readerEq.Pre, readerEq.Post, readLengthPrefixed.Pre, readLengthPrefixed.Post,
      Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector,
      Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self, ↓reduceIte, sizeMax_eq,
      decide_eq_true_eq, beq_iff_eq, bne_iff_ne, Scalar.toNat, Scalar.bound, id_eq] at *
  all_goals try exact trivial
  all_goals try exact ⟨fun _ h => by contradiction, fun _ => trivial⟩
  all_goals try (
    show Lean.Order.bot PUnit.unit
    exfalso
    grind only [Window.inside, Slice.bounded, sizeMax_eq])
  all_goals try (
    have hlt := (h_readBE4.1.1 _ h_ok).2
    rw [UInt64.lt_iff_toNat_lt, kdf_pow32] at hlt
    exfalso
    omega)
  all_goals try (
    have hlt := (h_readBE4_2.1.1 _ h_ok_2).2
    rw [UInt64.lt_iff_toNat_lt, kdf_pow32] at hlt
    exfalso
    omega)
  all_goals try (
    have hlt := (h_readBE4_3.1.1 _ h_ok_4).2
    rw [UInt64.lt_iff_toNat_lt, kdf_pow32] at hlt
    exfalso
    omega)
  all_goals try (
    have := h_readerEq.2
    simp only [this, Window.start_lo, Window.start_hi])
  all_goals try (
    have := h_readerEq_2.2
    simp only [this, Window.start_lo, Window.start_hi])
  all_goals try grind only [Window.inside, Slice.bounded, Vector.length_toList, sizeMax_eq,
    = Slice.toList_ofVector, = List.length_take, = List.length_drop]
  all_goals try (
    have := take_len_eq (by assumption) (by grind only [Window.inside, Slice.bounded, sizeMax_eq])
    grind only [Window.inside, Slice.bounded, Vector.length_toList, sizeMax_eq, = Slice.toList_ofVector])
  case post.ok.else.else.then.ok.else =>
    refine And.intro (fun kd hkd => ?_) (fun h => nomatch h)
    injection hkd with hkd'
    subst hkd'
    refine And.intro ?_ (by decide)
    have hbe1 := (h_readBE4.1.1 _ (by assumption)).1
    have hbe2 := (h_readBE4_2.1.1 _ (by assumption)).1
    have hlp1 := kdf_step_lp (maxLen := maxKdfNameLen)
      (c := ⟨r_data, _, _, _, _, _, _, _, _, _, _, _, _, r, _, _, _, _, _, _⟩)
      ⟨hbe1, by assumption, WinBoundsEq.of_and (by assumption), WinBoundsEq.of_and (by assumption),
        by assumption, by assumption, kdf_win_hi _, by assumption,
        WinSpanEq.of_and (by assumption), WinSpanEq.of_and (by assumption)⟩
    have hname := kdf_eq_lit h_readerEq.1 h_then
    have hlp2 := kdf_lp_zero (maxLen := maxKdfOptsLen)
      (c := ⟨r_data, _, _, _, _, _, _, _, _, _, _, _, _⟩)
      ⟨hbe2, by assumption, by assumption, WinBoundsEq.of_and (by assumption),
        WinBoundsEq.of_and (by assumption)⟩
    exact kdf_none_close
      (kdf_eq_none_lp hlp1 ⟨_, _, _, _, WinBoundsEq.of_and (by assumption), hname, by assumption⟩)
      hlp2
  case post.ok.else.else.else.then.ok.else.else.ok.else.ok.else.else =>
    refine And.intro (fun kd hkd => ?_) (fun h => nomatch h)
    injection hkd with hkd'
    subst hkd'
    have hbe1 := (h_readBE4.1.1 _ (by assumption)).1
    have hbe2 := (h_readBE4_2.1.1 _ (by assumption)).1
    have hbe3 := (h_readBE4_3.1.1 _ (by assumption)).1
    have hlpS := (h_readLengthPrefixed.1.1 _ (by assumption)).1
    refine And.intro ?_ (h_readLengthPrefixed.1.1 _ (by assumption)).2.1
    have hlp1 := kdf_step_lp (maxLen := maxKdfNameLen)
      (c := ⟨r_data, _, _, _, _, _, _, _, _, _, _, _, _, r, _, _, _, _, _, _⟩)
      ⟨hbe1, by assumption, WinBoundsEq.of_and (by assumption), WinBoundsEq.of_and (by assumption),
        by assumption, by assumption, kdf_win_hi _, by assumption,
        WinSpanEq.of_and (by assumption), WinSpanEq.of_and (by assumption)⟩
    have hlp2 := kdf_step_lp (maxLen := maxKdfOptsLen)
      (c := ⟨r_data, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩)
      ⟨hbe2, by assumption, WinBoundsEq.of_and (by assumption), WinBoundsEq.of_and (by assumption),
        by assumption, by assumption, kdf_win_hi _, by assumption,
        WinSpanEq.of_and (by assumption), WinSpanEq.of_and (by assumption)⟩
    have hlpS' := kdf_lp_rw hlpS
      (window_rest_eq_pair_symm (kdf_slice_eq_ite (by assumption) (by assumption)) (by assumption))
    have hlp1' := kdf_eq_bcrypt_lp hlp1
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, kdf_slice_eq_ite (by assumption) (by assumption),
        WinBoundsEq.of_and (by assumption), h_readerEq.2, WinBoundsEq.of_and (by assumption),
        WinBoundsEq.of_and (by assumption), kdf_eq_lit h_readerEq_2.1 h_then, by assumption⟩
    dsimp only [KdfData.toSpec]
    rw [show List.take _ a.toList = List.take _ _ from congrArg (List.take _) (by assumption)]
    apply kdf_bcrypt_close ⟨hlp1', hlp2, hlpS',
      kdf_be4_eq_nil_win (c := ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩)
        ⟨hbe3, kdf_slice_eq_ite (by assumption) (by assumption),
          WinBoundsEq.of_and (by assumption), WinBoundsEq.of_and (by assumption),
          WinBoundsEq.of_and (by assumption), by assumption⟩,
      by
        rw [List.length_take, Vector.length_toList]
        have := (h_readLengthPrefixed.1.1 _ (by assumption)).2.2
        omega,
      Nat.pos_of_ne_zero fun h0 =>
        (by assumption : ¬_ = (0 : UInt64)) (UInt64.toNat_inj.mp (by simpa using h0))⟩

/-- Parsed sections of an `openssh-key-v1` envelope for `env_ok_close`. -/
private structure EnvOkParts (raw r2 r3 r4 r5 r6 r7 : List UInt8) (cipher : OpenSshCipher)
    (cBytes : List UInt8) (kdf : OpenSshKdf) (pk priv tagBytes : List UInt8) : Prop where
  /-- Envelope byte length fits within `maxKeyEnvelopeLen`. -/
  hlen : raw.length ≤ maxKeyEnvelopeLen
  /-- Magic header `"openssh-key-v1\0"` matched. -/
  htag : tag openSshMagicBytes raw = some ((), r2)
  /-- Cipher name string decoded. -/
  hc_lp : lengthPrefixed maxCipherNameLen r2 = some (cBytes, r3)
  /-- Cipher name classified to `cipher`. -/
  hc_of : OpenSshCipher.ofBytes cBytes = some cipher
  /-- KDF section decoded. -/
  hkdf : kdfP r3 = some (kdf, r4)
  /-- Cipher and KDF pairing is valid. -/
  hck : cipherKdfOk cipher kdf = true
  /-- Number of keys is 1. -/
  hnk : be4 r4 = some (1, r5)
  /-- Public key blob field decoded to `pk`. -/
  hpk : ed25519PubBlobFieldP r5 = some (pk, r6)
  /-- Private section length-prefixed field decoded. -/
  hpriv : lengthPrefixed maxPrivSectionLen r6 = some (priv, r7)
  /-- Private section has at least `openSshCheckintsBytes` bytes. -/
  hpmin : openSshCheckintsBytes ≤ priv.length
  /-- Private section length is a multiple of the cipher block size. -/
  hpmod : priv.length % cipher.blockSize = 0
  /-- Trailing authentication tag bytes consumed the remainder. -/
  htake : take cipher.authLen r7 = some (tagBytes, [])

private theorem env_ok_close {raw r2 r3 r4 r5 r6 r7 cBytes pk priv tagBytes : List UInt8}
    {cipher : OpenSshCipher} {kdf : OpenSshKdf}
    (h : EnvOkParts raw r2 r3 r4 r5 r6 r7 cipher cBytes kdf pk priv tagBytes) :
    decodeOpenSshEnvelope raw = some ⟨cipher, kdf, pk, priv, tagBytes⟩ := by
  simp only [decodeOpenSshEnvelope, h.hlen, ↓reduceIte]
  rw [within_some]
  simp only [openSshEnvelopeP, parser_bind, parser_pure, parser_failure,
    bindP, h.htag, h.hc_lp, h.hc_of, h.hkdf, guardP, h.hck,
    h.hnk, beq_self_eq_true, h.hpk, h.hpriv, h.hpmin, h.hpmod, and_self, decide_true, ↓reduceIte,
    h.htake, pureP]

private theorem env_cipherKdfOk_eq {c : OpenSshCipher} {kd : KdfData} {salt : List UInt8}
    (h : (match c, kd.kind with
      | .none, .none => true | .none, .bcrypt => false
      | _, .none => false | _, .bcrypt => true) = true) :
    cipherKdfOk c (kd.toSpec salt) = true := by
  cases c <;> cases hk : kd.kind <;> simp_all [cipherKdfOk, KdfData.toSpec]

private theorem env_auth_le {c : OpenSshCipher} : c.authLen ≤ openSshAeadTagLen := by
  cases c <;> decide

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

private theorem cipher_blockSize_ne_zero {c : OpenSshCipher} {r : Nat}
    (hz : ¬¬r = 0) (hr : r = c.blockSize) : False := by
  have hpos : c.blockSize ≠ 0 := by
    cases c <;> simp [OpenSshCipher.blockSize, openSshMinBlockSize, openSshAesBlockSize]
  rw [hr] at hz
  exact hz hpos

private theorem env_raw_len_le {r_data : Slice UInt8} {r : Window 0 r_data.toList.length}
    (h : ¬decide (1024 < r.hi - r.lo) = true) :
    (Window.rest r_data r).length ≤ maxKeyEnvelopeLen := by
  simp only [Window.rest, List.length_take, List.length_drop, maxKeyEnvelopeLen]
  exact Nat.le_trans (Nat.min_le_left _ _)
    (Nat.le_of_not_gt (by simpa [decide_eq_true_eq] using h))

private theorem env_lp_list {maxLen lo hi n : Nat} {d xs : List UInt8}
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

private theorem env_lo_add_le_data {a n : Nat} {s d : Slice UInt8}
    {w : Window 0 s.toList.length} {u : Window a w.hi}
    (h : u.hi - u.lo = n) (hs : s.toList = d.toList) :
    u.lo + n ≤ d.toList.length := by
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

/-- Close window-bounds goals for a `takeReader` sub-slice directly from the goal's `z` and `x`. -/
private theorem take_sub_bounds {s x : Slice UInt8} {a b c d n : Nat}
    {w : Window a b} {z : Window c d}
    (h : (z.lo = 0 ∧ z.hi = w.lo + n - w.lo) ∧ (w.lo ≤ w.lo + n ∧ w.lo + n ≤ s.toList.length))
    (ht : if w.lo = 0 ∧ w.lo + n - w.lo = s.toList.length then x.toList = s.toList
      else x.toList = List.take (w.lo + n - w.lo) (List.drop w.lo s.toList)) :
    0 ≤ z.lo ∧ z.lo ≤ z.hi ∧ z.hi ≤ x.toList.length ∧ x.toList.length ≤ 4294967295 := by
  have hx := take_len_eq ht h.2.2
  have hs := s.bounded
  rw [sizeMax_eq] at hs
  omega

mp prove decodeOpenSshEnvelopeExec by
  mp_vcgen
  all_goals try have := r_data.bounded
  all_goals try have := saltOut.bounded
  all_goals try have := pkOut.bounded
  all_goals try have := privOut.bounded
  all_goals try have := tagOut.bounded
  all_goals try have := r.inside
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
  all_goals try first
    | exact trivial
    | exact ⟨fun _ h => by contradiction, fun _ => trivial⟩
    | exact slice_le_max _
    | exact slice_bounds_self _
    | exact slice_bounds_zero_self _
    | exact slice_len_eq (by assumption)
    | exact slice_ofVector_bounds _ (by assumption)
    | exact (fun hb : WindowBounds _ _ _ _ => ⟨hb.loLe, hb.leHi, hb.hiLe, hb.hiMax⟩)
        (window_bounds_eq _ (by assumption))
    | exact (fun hb : WindowBounds _ _ _ _ => ⟨hb.loLe, hb.leHi, hb.hiLe, hb.hiMax⟩)
        (window_sub_bounds_eq _ _ (by assumption))
    | exact window_sub_bounds _ _
    | exact Nat.le_refl _
    | decide
  mp_case obligation =>
    exfalso
    try (
      have hlt := (h_readBE4.1.1 _ h_ok_3).2
      rw [UInt64.lt_iff_toNat_lt, kdf_pow32] at hlt
      omega)
    try (
      have hlt := (h_readBE4_2.1.1 _ h_ok_6).2
      rw [UInt64.lt_iff_toNat_lt, kdf_pow32] at hlt
      omega)
    try (
      have hlt := (h_readBE4_3.1.1 _ h_ok_7).2
      rw [UInt64.lt_iff_toNat_lt, kdf_pow32] at hlt
      omega)
    first
    | done
    | (apply cipher_blockSize_ne_zero <;> assumption)
    | grind (splits := 0) only [Window.inside, Slice.bounded, sizeMax_eq]
  all_goals try (
    fail_if_success show (∀ _, _) ∧ _
    grind (splits := 0) only [Window.inside, Slice.bounded, Vector.length_toList, sizeMax_eq,
      = Slice.toList_ofVector, = List.length_take, = List.length_drop])
  all_goals try exact take_sub_bounds ⟨by assumption, by assumption⟩ (by assumption)
  all_goals try (
    fail_if_success show (∀ _, _) ∧ _
    grind only [Window.inside, Slice.bounded, Vector.length_toList, sizeMax_eq,
      = Slice.toList_ofVector, = List.length_take, = List.length_drop])
  case post.else.ok.ok.else.ok.else.else.ok.ok.else.ok.else.ok.else.else.ok.ok.else.else.else.ok =>
    refine And.intro (fun d hd => ?_) (fun h => nomatch h)
    injection hd with hd'
    subst hd'
    have hrawLen := env_raw_len_le (r_data := r_data) h_else
    simp_all only [Vector.toList_mk, Slice.toList_ofVector, OpenSshEnvelopeData.toSpec,
      and_self, true_and]
    have hEt := h_expectTag.1.1 trivial
    have hU8 := h_readU8.1.1 _ rfl
    have hB1 := (h_readBE4.1.1 _ rfl).1
    have hCc := (h_classifyCipherExec.1 _ rfl).1
    have ⟨hKd1, _⟩ := h_decodeKdfExec.1 _ rfl
    have hB2 := (h_readBE4_2.1.1 _ rfl).1
    have hB3 := (h_readBE4_3.1.1 _ rfl).1
    have hPk := (h_decodeEd25519PubBlobExec.1 trivial).1
    have ⟨hPr1, _, hPr3⟩ := h_readLengthPrefixed.1.1 _ rfl
    have ⟨hCp1, _, _, hCp4⟩ := h_copyToSlice.1.1 _ rfl
    have hNul : _ = (0 : UInt8) := Classical.not_not.mp h_else_2
    have hNkeys : _ = (1 : UInt64) := Classical.not_not.mp h_else_6
    have hMod : _ % _ = 0 := Classical.not_not.mp h_else_10
    have hAuth : _ = _ := Classical.not_not.mp h_else_11
    clear h_expectTag h_readU8 h_readBE4 h_classifyCipherExec h_decodeKdfExec
      h_readBE4_2 h_readBE4_3 h_decodeEd25519PubBlobExec h_readLengthPrefixed h_copyToSlice
    simp_all only [Window.rest, UInt64.toNat_one, and_true]
    have hCLp := env_lp_list hB1 h_else_3 h_else_4 (by grind only [Window.inside])
    have hBlLp := env_lp_list hB3 h_else_7 h_else_8 (by grind only [Window.inside])
    have hEnv := env_ok_close ⟨hrawLen, env_magic_tag hEt hU8, hCLp,
      by
        apply env_cc_rw (d := r_data.toList) hCc
        assumption,
      hKd1, env_cipherKdfOk_eq (env_not_bnot h_else_5), hB2,
      env_pubBlobField hBlLp (by
        apply env_pk_rw (d := r_data.toList) hPk
        assumption),
      hPr1,
      by
        rw [env_priv_len (by
          rw [Vector.length_toList]
          exact Nat.le_trans hPr3 (Nat.le_of_eq (congrArg List.length (by
            symm
            assumption))))]
        dsimp only [openSshCheckintsBytes]
        omega,
      by
        rw [env_priv_len (by
          rw [Vector.length_toList]
          exact Nat.le_trans hPr3 (Nat.le_of_eq (congrArg List.length (by
            symm
            assumption))))]
        exact hMod,
      env_take_end (env_lo_add_le_data hAuth (by assumption))⟩
    exact ⟨hEnv, Nat.le_trans (List.length_take_le _ _) env_auth_le⟩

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
  all_goals try have hsp := Range.split_usize hsplit
  all_goals
    simp only [writeOpenSshPaddingCT.Pre, writeOpenSshPaddingCT.Post, writeU8.Pre, writeU8.Post,
      Window.pos, Window.end, Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector,
      Slice.toList_ofVector, Vector.length_toList, List.length_append, List.length_singleton,
      Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self, true_and, ↓reduceIte,
      sizeMax_eq, Scalar.toNat, id_eq] at *
  all_goals try rw [show Scalar.bound Nat = 4294967296 from by decide] at *
  all_goals try first
    | exact trivial | decide | exact Nat.le_refl _ | omega
    | (fail_if_success show _ = _ ∧ _ = _ ∧ _
       fail_if_success show (_ = _ ∧ _ = _ ∧ _) ∧ _
       grind (splits := 0) only [Window.inside, Slice.bounded, Vector.length_toList, sizeMax_eq])
  case loop_entry =>
    repeat' constructor
    all_goals first | rfl | simp [openSshPadding]
  case loop_step.i.then =>
    obtain ⟨hwe, hwp, hwb⟩ := hinv
    have hpref : pref.length < padLen := by
      simp only [decide_eq_true_eq] at h_then
      omega
    rw [Nat.min_eq_left (Nat.le_of_lt hpref)] at hwp hwb
    rw [Nat.min_eq_left hpref]
    refine ⟨by omega, by omega, ?_⟩
    mp_split_hyps
    simp_all only [openSshPadding, List.range_succ, List.map_append, List.append_assoc,
      List.map_singleton, UInt8.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega : pref.length + 1 < 2 ^ 8)]
  case loop_step.i.else =>
    obtain ⟨hwe, hwp, hwb⟩ := hinv
    have hge : padLen ≤ pref.length := by
      simp only [decide_eq_true_eq, Nat.not_lt] at h_else
      omega
    rw [Nat.min_eq_right hge] at hwp hwb
    rw [Nat.min_eq_right (by omega)]
    exact ⟨hwe, hwp, hwb⟩
  case loop_exit.i =>
    obtain ⟨hwe, hwp, hwb⟩ := hinv
    have h16 : ({ lo := 0, hi := 16 } : Range Nat).toList.length = 16 := by decide
    rw [h16, Nat.min_eq_right (by omega)] at hwp hwb
    exact ⟨⟨hwb, hwp, hwe⟩, hwe⟩

/-- Validated key-field inputs for `encodeEd25519PrivBlockCT`. -/
public abbrev Ed25519PrivBlockInputsOk (checkint : Nat)
    (alg pk sk comment : Slice UInt8) : Prop :=
  checkint < 2 ^ 32 ∧
    alg.toList = ed25519AlgBytes ∧
    pk.len = ed25519PubKeyLen ∧ sk.len = ed25519PrivKeyLen ∧ comment.len ≤ maxAuthCommentLen

-- Encode an `ssh-ed25519` private key block into a secrecy-polymorphic writer using
-- `Codec.writeBE4`, `Codec.writeLengthPrefixed`, and `writeOpenSshPaddingCT` in constant time.
public mp def encodeEd25519PrivBlockCT (w : &mut Writer (Labeled ℓ UInt8))
    (checkint : Labeled ℓ UInt64) (alg pk sk comment : &[Labeled ℓ UInt8]) (blockSize : usize)
    requires
    Ed25519PrivBlockInputsOk checkint alg pk sk comment ∧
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
    simp only [encodeEd25519PrivBlockCT.Pre, encodeEd25519PrivBlockCT.Post,
      Ed25519PrivBlockInputsOk, ed25519PubKeyLen, ed25519PrivKeyLen, maxAuthCommentLen,
      maxPrivSectionLen, openSshMinBlockSize, openSshAesBlockSize, writeBE4.Pre,
      writeBE4.Post, writeLengthPrefixed.Pre, writeLengthPrefixed.Post,
      writeOpenSshPaddingCT.Pre, writeOpenSshPaddingCT.Post, Window.pos, Window.end,
      Window.start_lo, Window.start_hi, Slice.len, Slice.toList_toVector, Slice.toList_ofVector,
      Vector.length_toList, Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self,
      ↓reduceIte, sizeMax_eq, Scalar.toNat, id_eq] at *
  all_goals try rw [show Scalar.bound Nat = 4294967296 from by decide] at *
  all_goals try rcases h_pre with ⟨⟨h_ci, h_alg, h_pk, h_sk, h_cmt⟩, h_bs, h_cap⟩
  all_goals try have h11 : ed25519AlgBytes.length = 11 := by decide
  all_goals try first
    | exact trivial | decide | exact Nat.le_refl _ | omega
    | (exfalso
       have := Nat.mod_lt (131 + comment.toList.length) (by omega : 0 < blockSize)
       rcases h_bs with rfl | rfl <;> omega)
    | (fail_if_success show (written _ _ = _ ∧ _) ∧ _
       fail_if_success show written _ _ = _ ∧ _
       rcases h_bs with rfl | rfl <;>
         grind (splits := 0) only [Window.inside, Slice.bounded, Vector.length_toList, sizeMax_eq,
           = List.length_append])
  case post =>
    have hci : checkint.toUInt32.toNat = checkint.toNat := by
      rw [UInt64.toNat_toUInt32]
      exact Nat.mod_eq_of_lt h_ci
    have hbodyLen :
        (fmtBE 4 checkint.toNat ++ fmtBE 4 checkint.toNat ++
          fmtLengthPrefixed ed25519AlgBytes ++ fmtLengthPrefixed pk.toList ++
          fmtLengthPrefixed sk.toList ++ fmtLengthPrefixed comment.toList).length =
          131 + comment.toList.length := by
      simp only [List.length_append, length_fmtBE, length_fmtLengthPrefixed, h11, h_pk, h_sk]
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
