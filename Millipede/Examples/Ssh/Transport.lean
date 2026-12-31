module

public import Millipede.Lib.Codec

/-!
# SSH transport and binary packet protocol (RFC 4253)

Specifies and implements the RFC 4253 SSH-2.0 version banner codec, binary packet wire codec,
transport protocol state machine, `uint32`/`string` wire helpers, and constant-time MAC/AEAD
tag verification using `Millipede.Lib.Parser` and `Millipede.Lib.Codec`.
-/

set_option experimental.vcgen true

namespace Millipede.Lib.Ssh

open Millipede Millipede.Lib

/-! ## Protocol constants and data types -/

/-- Maximum byte length of an SSH identification string including its line ending. -/
public abbrev bannerMaxLen : Nat :=
  255

/-- Byte length of the `"SSH-2.0-"` protocol prefix. -/
public abbrev bannerPrefixLen : Nat :=
  8

/-- Maximum banner body length after `"SSH-2.0-"` so `\r\n` fits within `bannerMaxLen`. -/
public abbrev bannerBodyMax : Nat :=
  245

/-- Maximum banner body length when parsing an LF-terminated line within `bannerMaxLen`. -/
public abbrev bannerLineBodyMax : Nat :=
  246

/-- Byte length of `"SSH-2.0-"` plus the `\r\n` terminator. -/
public abbrev bannerFrameOverhead : Nat :=
  10

/-- Minimum wire block alignment in bytes for SSH binary packets. -/
public abbrev packetBlockSize : Nat :=
  8

/-- Minimum random padding byte length in an SSH binary packet. -/
public abbrev minPaddingLen : Nat :=
  4

/-- Maximum padding length returned by `minPadFor` (`minPaddingLen + packetBlockSize - 1`). -/
public abbrev maxMinPaddingLen : Nat :=
  11

/-- Maximum random padding byte length in an SSH binary packet. -/
public abbrev maxPaddingLen : Nat :=
  255

/-- Minimum `packet_length` field so total wire length is at least `minPacketLen`. -/
public abbrev minPacketBodyLen : Nat :=
  12

/-- Minimum wire length of an un-MAC'd SSH binary packet. -/
public abbrev minPacketLen : Nat :=
  16

/-- Minimum uncompressed payload capacity required by RFC 4253 §6.1. -/
public abbrev maxPayloadLen : Nat :=
  32768

/-- Maximum wire length of an SSH binary packet. -/
public abbrev maxPacketLen : Nat :=
  35000

/-- Maximum MAC or AEAD tag length in bytes supported by `ctEq`. -/
public abbrev maxTagLen : Nat :=
  64

/-- `SSH_MSG_IGNORE` (2). -/
public abbrev sshMsgIgnore : UInt8 :=
  2

/-- `SSH_MSG_UNIMPLEMENTED` (3). -/
public abbrev sshMsgUnimplemented : UInt8 :=
  3

/-- `SSH_MSG_DEBUG` (4). -/
public abbrev sshMsgDebug : UInt8 :=
  4

/-- `SSH_MSG_SERVICE_REQUEST` (5). -/
public abbrev sshMsgServiceRequest : UInt8 :=
  5

/-- `SSH_MSG_SERVICE_ACCEPT` (6). -/
public abbrev sshMsgServiceAccept : UInt8 :=
  6

/-- `SSH_MSG_KEXINIT` (20). -/
public abbrev msgKexInit : UInt8 :=
  20

/-- `SSH_MSG_NEWKEYS` (21). -/
public abbrev msgNewKeys : UInt8 :=
  21

/-- Lowest key-exchange method-specific message type (30). -/
public abbrev sshMsgKexMethodMin : UInt8 :=
  30

/-- Highest key-exchange method-specific message type (49). -/
public abbrev sshMsgKexMethodMax : UInt8 :=
  49

/-- `SSH_MSG_USERAUTH_REQUEST` (50). -/
public abbrev sshMsgUserauthRequest : UInt8 :=
  50

/-- `SSH_MSG_USERAUTH_FAILURE` (51). -/
public abbrev sshMsgUserauthFailure : UInt8 :=
  51

/-- `SSH_MSG_USERAUTH_SUCCESS` (52). -/
public abbrev msgUserauthSuccess : UInt8 :=
  52

/-- `SSH_MSG_USERAUTH_BANNER` (53). -/
public abbrev sshMsgUserauthBanner : UInt8 :=
  53

/-- Lowest user-authentication method-specific message type (60). -/
public abbrev sshMsgUserauthMethodMin : UInt8 :=
  60

/-- Highest user-authentication method-specific message type (79). -/
public abbrev sshMsgUserauthMethodMax : UInt8 :=
  79

/-- Lowest SSH connection protocol message type (80). -/
public abbrev sshMsgConnectionMin : UInt8 :=
  80

/-- Highest SSH connection protocol message type (127). -/
public abbrev sshMsgConnectionMax : UInt8 :=
  127

/-- Phase of the SSH-2.0 transport state machine. This is data and proof-only vocabulary. -/
public inductive TransportState where
  | init
  | bannerSent
  | kexInit
  | kexExchange
  | newKeys
  | userAuth
  | connected
  deriving @[expose]DecidableEq, Repr, Data

/-- An event driving the transport state machine. This is proof-only data. -/
public inductive TransportEvent where
  | banner
  | packet (msgType : UInt8)
  deriving @[expose]DecidableEq, Repr

/-- Mathematical model of an SSH-2.0 identification string. This is proof-only data. -/
public structure BannerSpec where
  /-- Software version token following `"SSH-2.0-"`. -/
  software : List UInt8
  /-- Optional space-separated comments field before CR/LF. -/
  comments : Option (List UInt8)
  deriving @[expose]DecidableEq, Repr

/-- Mathematical model of an un-MAC'd SSH binary packet. This is proof-only data. -/
public structure PacketSpec where
  /-- Binary packet payload bytes. -/
  payload : List UInt8
  /-- Random padding bytes (4..255). -/
  padding : List UInt8
  deriving @[expose]DecidableEq, Repr

/-- Validated offsets of a parsed SSH-2.0 banner body after `"SSH-2.0-"`.
Data with one ghost invariant. -/
public structure BannerSpan where
  /-- Byte length of the software version token. -/
  softLen : usize
  /-- Total byte length of the banner body after `"SSH-2.0-"`. -/
  bodyLen : usize
  /-- Whether an optional comments field follows the software token. -/
  hasComments : Bool
  /-- Offset ordering and RFC 4253 length invariant. -/
  fits :
    1 ≤ softLen ∧
      softLen ≤ bodyLen ∧
      bodyLen ≤ bannerLineBodyMax ∧
      (hasComments = false → bodyLen = softLen) ∧ (hasComments = true → softLen + 1 ≤ bodyLen)
  deriving Data

/-- Mutable SSH transport session state with packet sequence counters. This is data. -/
public structure TransportSession where
  /-- Current RFC 4253 transport protocol phase. -/
  state : TransportState
  /-- Outgoing packet sequence counter. -/
  seqOut : UInt64
  /-- Incoming packet sequence counter. -/
  seqIn : UInt64
  deriving Data

/-! ## Wire codec specification -/

/-- Encode a 32-bit unsigned integer in network byte order (`uint32`). -/
@[expose]
public def encodeU32 (v : Nat) : List UInt8 :=
  Parser.fmtBE 4 v

/-- Decode a `uint32` from the front of `bs`, returning its value and remaining bytes. -/
@[expose]
public def decodeU32 (bs : List UInt8) : Option (Nat × List UInt8) :=
  Parser.be4 bs

/-- Encode an SSH wire `string` as `uint32` length followed by its bytes. -/
@[expose]
public def encodeString (s : List UInt8) : List UInt8 :=
  Parser.fmtLengthPrefixed s

/-- Decode an SSH wire `string` whose length is at most `maxPacketLen`. -/
@[expose]
public def decodeString (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  Parser.lengthPrefixed maxPacketLen bs

/-- Decoding a `uint32` prefixed to `more` recovers the original value and `more`. -/
public theorem decodeU32_encodeU32 {v : Nat} (hv : v < 2 ^ 32) (more : List UInt8) :
    decodeU32 (encodeU32 v ++ more) = some (v, more) :=
  Parser.be4_encode v hv more

/-- Decoding a wire `string` of at most `maxPacketLen` bytes prefixed to `more` recovers it.
Delegates to `Parser.lengthPrefixed_fmt` using `maxPacketLen < 2 ^ 32`. -/
public theorem decodeString_encodeString {s more : List UInt8} (hs : s.length ≤ maxPacketLen) :
    decodeString (encodeString s ++ more) = some (s, more) :=
  Parser.lengthPrefixed_fmt maxPacketLen s more hs
    (by
      unfold maxPacketLen at hs
      omega)

/-! ## Version banner specification (`bannerSpec`) -/

/-- ASCII line feed (`'\n'`, `0x0a`). -/
public abbrev lfByte : UInt8 :=
  0x0a

/-- ASCII carriage return (`'\r'`, `0x0d`). -/
public abbrev crByte : UInt8 :=
  0x0d

/-- ASCII space (`' '`, `0x20`). -/
public abbrev spaceByte : UInt8 :=
  0x20

/-- Lowest printable non-space US-ASCII byte (`'!'`, `0x21`). -/
public abbrev asciiExclam : UInt8 :=
  0x21

/-- ASCII hyphen-minus (`'-'`, `0x2d`), disallowed in `softwareversion`. -/
public abbrev asciiHyphen : UInt8 :=
  0x2d

/-- Highest printable US-ASCII byte (`'~'`, `0x7e`). -/
public abbrev asciiTilde : UInt8 :=
  0x7e

/-- The 8-byte `"SSH-2.0-"` prefix. -/
@[expose]
public def ssh20Prefix : List UInt8 :=
  [('S').toNat.toUInt8, ('S').toNat.toUInt8, ('H').toNat.toUInt8, ('-').toNat.toUInt8,
    ('2').toNat.toUInt8, ('.').toNat.toUInt8, ('0').toNat.toUInt8, ('-').toNat.toUInt8]

/-- Printable US-ASCII without whitespace or `'-'` for `softwareversion`. -/
@[expose]
public def isSoftwareByte (b : UInt8) : Bool :=
  asciiExclam.toNat ≤ b.toNat && b.toNat ≤ asciiTilde.toNat && b.toNat != asciiHyphen.toNat

/-- Printable US-ASCII including `' '` for optional banner comments. -/
@[expose]
public def isCommentByte (b : UInt8) : Bool :=
  spaceByte.toNat ≤ b.toNat && b.toNat ≤ asciiTilde.toNat

/-- Body byte sequence encoded after `"SSH-2.0-"` for a `BannerSpec`. -/
@[expose]
public def bannerBodyBytes (b : BannerSpec) : List UInt8 :=
  b.software ++
    match b.comments with
    | none => []
    | some cs => [spaceByte] ++ cs

/-- Well-formedness of an SSH-2.0 banner formatted with `\r\n` within 255 bytes. -/
@[expose]
public def BannerSpec.Wf (b : BannerSpec) : Prop :=
  b.software ≠ [] ∧
    b.software.all isSoftwareByte = true ∧
    (match b.comments with
      | none => true
      | some cs => cs.all isCommentByte) =
      true ∧
    (bannerBodyBytes b).length ≤ bannerBodyMax

/-- Encode an SSH-2.0 banner with `"SSH-2.0-"` prefix and `\r\n` terminator. -/
@[expose]
public def encodeBannerSpec (b : BannerSpec) : List UInt8 :=
  ssh20Prefix ++ bannerBodyBytes b ++ [crByte, lfByte]

/-- Specification of RFC 4253 §4.2 banner body validation after `"SSH-2.0-"`. -/
@[expose]
public def bannerBodySpec (body : List UInt8) : Option BannerSpec :=
  if body.length ≤ bannerLineBodyMax then
    match Parser.splitByte spaceByte body with
    | some (soft, comm) =>
      if
          soft ≠ [] ∧
            (Parser.allSat isSoftwareByte soft).isSome ∧
            (Parser.allSat isCommentByte comm).isSome then
        some ⟨soft, some comm⟩
      else none
    | none =>
      if body ≠ [] ∧ (Parser.allSat isSoftwareByte body).isSome then some ⟨body, none⟩ else none
  else none

/-- Specification of RFC 4253 §4.2 banner parsing (`bannerSpec`). -/
@[expose]
public def bannerSpec (wire : List UInt8) : Option BannerSpec :=
  if wire.length ≤ bannerMaxLen then
    match Parser.takeLine bannerMaxLen wire with
    | none => none
    | some (line, _) =>
      match Parser.tag ssh20Prefix line with
      | none => none
      | some ((), body) => bannerBodySpec body
  else none

private theorem allSat_isSome_iff (p : Parser.CharClass) (bs : List UInt8) :
    (Parser.allSat p bs).isSome ↔ bs.all p = true := by
  unfold Parser.allSat
  by_cases h : bs.all p = true <;> simp [h]

private theorem all_no_space_of_software {l : List UInt8} (h : l.all isSoftwareByte = true) :
    l.all (· != spaceByte) = true := by
  rw [List.all_eq_true] at h ⊢
  intro b hb
  have hs := h b hb
  simp only [isSoftwareByte, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hs
  exact
    bne_iff_ne.mpr fun heq => by
      subst heq
      simp [spaceByte, asciiExclam] at hs

private theorem takeWhile_len_le {α : Type} (p : α → Bool) (bs : List α) :
    (bs.takeWhile p).length ≤ bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih => by_cases h : p b = true <;> simp [h] <;> omega

private theorem takeWhile_ne_eq_len_iff (target : UInt8) (bs : List UInt8) :
    (bs.takeWhile (· != target)).length = bs.length ↔ bs.all (· != target) = true := by
  induction bs with
  | nil => simp
  | cons b bs ih => by_cases h : (b != target) = true <;> simp [h, ih]

private theorem takeLine_some_info {maxLen : Nat} {bs line tail : List UInt8}
    (h : Parser.takeLine maxLen bs = some (line, tail)) :
    bs.length ≤ maxLen ∧ line = bs.take line.length ∧ line.length + 1 ≤ bs.length ∧ tail = [] := by
  unfold Parser.takeLine at h
  split at h
  · split at h
    · split at h <;> cases h <;> simp <;> omega
    · contradiction
  · contradiction

/-- Every well-formed banner encodes to between 11 and 255 bytes. -/
public theorem encodeBannerSpec_bounds {b : BannerSpec} (hw : b.Wf) :
    bannerPrefixLen + 3 ≤ (encodeBannerSpec b).length ∧
      (encodeBannerSpec b).length ≤ bannerMaxLen := by
  rcases hw with ⟨hne, _, _, hlen⟩
  have := List.length_pos_iff.mpr hne
  unfold bannerPrefixLen bannerBodyMax bannerMaxLen at *
  cases hc : b.comments <;>
    simp only [encodeBannerSpec, bannerBodyBytes, ssh20Prefix, hc, List.length_append,
      List.length_cons, List.length_nil] at * <;>
    omega

/-- Parsing an encoded well-formed banner recovers the original `BannerSpec`. -/
public theorem bannerSpec_encodeBannerSpec {b : BannerSpec} (hw : b.Wf) :
    bannerSpec (encodeBannerSpec b) = some b := by
  have hb := encodeBannerSpec_bounds hw
  rcases hw with ⟨hne, hsoft, hcomm, hlen⟩
  have hlenb : (bannerBodyBytes b).length ≤ bannerLineBodyMax := by
    unfold bannerBodyMax bannerLineBodyMax at *
    omega
  have hline :
    Parser.takeLine bannerMaxLen (encodeBannerSpec b) =
      some (ssh20Prefix ++ bannerBodyBytes b, []) := by
    simpa [encodeBannerSpec, List.append_assoc] using
      Parser.takeLine_crlf bannerMaxLen (ssh20Prefix ++ bannerBodyBytes b)
        (by simpa [encodeBannerSpec, List.append_assoc] using hb.2)
  rw [bannerSpec, ite_eq_left hb.2, hline]
  dsimp only
  rw [Parser.tag_append]
  dsimp only
  rw [bannerBodySpec, ite_eq_left hlenb]
  have hno := all_no_space_of_software hsoft
  rcases b with ⟨soft, _ | cs⟩
  · have htw := (takeWhile_ne_eq_len_iff spaceByte soft).mpr hno
    simp only [bannerBodyBytes, List.append_nil, Parser.splitByte_none_of_takeWhile spaceByte soft htw,
      allSat_isSome_iff, hne, hsoft, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
  · simp only [bannerBodyBytes, List.singleton_append, Parser.splitByte_append spaceByte soft cs hno,
      allSat_isSome_iff, hsoft]
    simp only [ne_eq, true_and]
    simp_all

/-- Canonical parser for RFC 4253 §4.2 SSH-2.0 banners (`"SSH-2.0-" ... "\r\n"`). -/
@[expose]
public def bannerP : Parser.Parser BannerSpec := fun bs =>
  match Parser.tag ssh20Prefix bs with
  | none => none
  | some ((), afterPrefix) =>
    match Parser.splitByte lfByte afterPrefix with
    | none => none
    | some (beforeLf, tail) =>
      if 1 ≤ beforeLf.length ∧ beforeLf[beforeLf.length - 1]? = some crByte then
        let body := beforeLf.take (beforeLf.length - 1)
        match bannerBodySpec body with
        | some b => some (b, tail)
        | none => none
      else none

private theorem bannerBodySpec_canonical {body : List UInt8} {b : BannerSpec}
    (h : bannerBodySpec body = some b) : body = bannerBodyBytes b := by
  unfold bannerBodySpec at h
  split at h
  · cases hs : Parser.splitByte spaceByte body with
    | some sc =>
      rcases sc with ⟨soft, comm⟩
      simp only [hs] at h
      split at h
      · cases h
        have hcan := Parser.canonical_splitByte spaceByte body soft comm hs
        simpa [bannerBodyBytes, List.append_assoc] using hcan
      · contradiction
    | none =>
      simp only [hs] at h
      split at h
      · cases h
        simp [bannerBodyBytes]
      · contradiction
  · contradiction

private theorem bannerBodyBytes_no_lf {b : BannerSpec} (hw : b.Wf) :
    (bannerBodyBytes b).all (· != lfByte) = true := by
  have hcheck : ∀ {l : List UInt8}, (∀ x ∈ l, spaceByte.toNat ≤ x.toNat) → l.all (· != lfByte) = true := by
    intro l hl
    rw [List.all_eq_true]
    intro x hx
    have hx20 := hl x hx
    exact bne_iff_ne.mpr fun heq => by
      subst heq
      simp [lfByte, spaceByte] at hx20
  rcases hw with ⟨_, hsoft, hcomm, _⟩
  rw [List.all_eq_true] at hsoft
  apply hcheck
  intro x hx
  simp only [bannerBodyBytes, List.mem_append] at hx
  rcases hx with hx | hx
  · have := hsoft x hx
    simp only [isSoftwareByte, asciiExclam, asciiTilde, UInt8.reduceToNat,
      Bool.and_eq_true, decide_eq_true_eq] at this
    simp only [spaceByte, UInt8.reduceToNat]
    omega
  · cases hc : b.comments with
    | none => simp [hc] at hx
    | some cs =>
      simp only [hc, List.singleton_append, List.mem_cons] at hx
      rcases hx with rfl | hx
      · decide
      · simp only [hc, List.all_eq_true] at hcomm
        have := hcomm x hx
        simp only [isCommentByte, Bool.and_eq_true, decide_eq_true_eq] at this
        omega

/-- `bannerP` is `Parser.Canonical` with respect to `encodeBannerSpec`. -/
public theorem canonical_bannerP : Parser.Canonical bannerP encodeBannerSpec := by
  intro bs b tail h
  unfold bannerP at h
  cases htag : Parser.tag ssh20Prefix bs with
  | none => simp [htag] at h
  | some p1 =>
    rcases p1 with ⟨⟨⟩, afterPrefix⟩
    simp only [htag] at h
    cases hsp : Parser.splitByte lfByte afterPrefix with
    | none => simp [hsp] at h
    | some p2 =>
      rcases p2 with ⟨beforeLf, tail'⟩
      simp only [hsp] at h
      split at h
      · rename_i hcr
        cases hbd : bannerBodySpec (beforeLf.take (beforeLf.length - 1)) with
        | none => simp [hbd] at h
        | some b' =>
          simp only [hbd, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have h1 := Parser.canonical_tag ssh20Prefix bs () afterPrefix htag
          have h2 := Parser.canonical_splitByte lfByte afterPrefix beforeLf tail' hsp
          have hlast : beforeLf.take (beforeLf.length - 1) ++ [crByte] = beforeLf := by
            apply List.ext_getElem
            · simp
              omega
            · intro i hi1 _
              by_cases hlt : i < beforeLf.length - 1
              · simp [List.getElem_append_left, hlt]
              · have heq : i = beforeLf.length - 1 := by
                  simp at hi1
                  omega
                subst heq
                rw [List.getElem_append_right (by simp)]
                simp only [List.length_take, Nat.min_eq_left (by omega : beforeLf.length - 1 ≤ beforeLf.length),
                  Nat.sub_self, List.getElem_singleton]
                have := hcr.2
                rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
                exact this.symm
          have h3 := bannerBodySpec_canonical hbd
          rw [h1, h2, ← hlast, h3]
          simp [encodeBannerSpec, Parser.fmtTag, List.append_assoc]
      · contradiction

/-- `bannerP` inverts `encodeBannerSpec` on every well-formed banner followed by `tail`. -/
public theorem bannerP_encodeBannerSpec {b : BannerSpec} (tail : List UInt8) (hw : b.Wf) :
    bannerP (encodeBannerSpec b ++ tail) = some (b, tail) := by
  have hlenb : (bannerBodyBytes b).length ≤ bannerLineBodyMax := by
    have := hw.2.2.2
    unfold bannerBodyMax bannerLineBodyMax at *
    omega
  have hnolf : (bannerBodyBytes b ++ [crByte]).all (· != lfByte) = true := by
    simp [List.all_append, bannerBodyBytes_no_lf hw, lfByte, crByte]
  unfold bannerP
  simp only [encodeBannerSpec, List.append_assoc]
  rw [Parser.tag_append]
  dsimp only
  rw [show [crByte, lfByte] ++ tail = [crByte] ++ (lfByte :: tail) by rfl, ← List.append_assoc,
    Parser.splitByte_append lfByte (bannerBodyBytes b ++ [crByte]) tail hnolf]
  dsimp only
  have hlen : (bannerBodyBytes b ++ [crByte]).length = (bannerBodyBytes b).length + 1 := by simp
  have hcr : 1 ≤ (bannerBodyBytes b ++ [crByte]).length ∧
      (bannerBodyBytes b ++ [crByte])[(bannerBodyBytes b ++ [crByte]).length - 1]? =
        some crByte := by
    simp [hlen]
  rw [ite_eq_left hcr]
  have htake : (bannerBodyBytes b ++ [crByte]).take ((bannerBodyBytes b ++ [crByte]).length - 1) =
      bannerBodyBytes b := by
    simp [hlen]
  rw [htake]
  have hno := all_no_space_of_software hw.2.1
  rcases hw with ⟨hne, hsoft, hcomm, _⟩
  rw [bannerBodySpec, ite_eq_left hlenb]
  rcases b with ⟨soft, _ | cs⟩
  · have htw := (takeWhile_ne_eq_len_iff spaceByte soft).mpr hno
    simp only [bannerBodyBytes, List.append_nil, Parser.splitByte_none_of_takeWhile spaceByte soft htw,
      allSat_isSome_iff, hne, hsoft, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
  · simp only [bannerBodyBytes, List.singleton_append, Parser.splitByte_append spaceByte soft cs hno,
      allSat_isSome_iff, hsoft, ne_eq, true_and]
    simp_all

/-- Bundled `WireCodec` for RFC 4253 §4.2 SSH-2.0 version banners. -/
public def bannerCodec : Codec.WireCodec BannerSpec where
  WellFormed := BannerSpec.Wf
  encode := encodeBannerSpec
  parse := bannerP
  canonical := canonical_bannerP
  roundTrip := fun _ tail hw => bannerP_encodeBannerSpec tail hw

/-! ## Binary packet specification (`packetWireSpec`) -/

/-- Minimal RFC 4253 padding length (4..11) that aligns `5 + payloadLen + padLen` to 8 bytes. -/
@[expose]
public def minPadFor (payloadLen : Nat) : Nat :=
  maxMinPaddingLen - payloadLen % packetBlockSize

/-- Well-formedness of an SSH binary packet
(`4..255` padding, 8-byte aligned, `minPacketLen..maxPacketLen`). -/
@[expose]
public def PacketSpec.Wf (p : PacketSpec) : Prop :=
  minPaddingLen ≤ p.padding.length ∧
    p.padding.length ≤ maxPaddingLen ∧
    minPacketLen ≤ 5 + p.payload.length + p.padding.length ∧
    5 + p.payload.length + p.padding.length ≤ maxPacketLen ∧
    (5 + p.payload.length + p.padding.length) % packetBlockSize = 0

/-- Encode an SSH binary packet on the wire
(`uint32 packet_length || padding_length || payload || padding`). -/
@[expose]
public def encodePacketSpec (p : PacketSpec) : List UInt8 :=
  Parser.fmtBE 4 (1 + p.payload.length + p.padding.length) ++
    Parser.fmtU8 (UInt8.ofNat p.padding.length) ++
    p.payload ++
    p.padding

/-- Decode and validate an SSH binary packet (`packetWireSpec`) against RFC 4253 §6 bounds. -/
@[expose]
public def packetWireSpec (wire : List UInt8) : Option PacketSpec :=
  if
      minPacketLen ≤ wire.length ∧
        wire.length ≤ maxPacketLen ∧ wire.length % packetBlockSize = 0 then
    match Parser.be4 wire with
    | none => none
    | some (packetLen, afterLen) =>
      match Parser.u8 afterLen with
      | none => none
      | some (padByte, body) =>
        let padLen := padByte.toNat
        if
            minPacketBodyLen ≤ packetLen ∧
              4 + packetLen = wire.length ∧ minPaddingLen ≤ padLen ∧ 1 + padLen ≤ packetLen then
          match Parser.take (packetLen - 1 - padLen) body with
          | none => none
          | some (payload, padding) => some ⟨payload, padding⟩
        else none
  else none

/-- Every well-formed packet encodes within `minPacketLen..maxPacketLen` and is 8-byte aligned. -/
public theorem encodePacketSpec_bounds {p : PacketSpec} (hw : p.Wf) :
    minPacketLen ≤ (encodePacketSpec p).length ∧
      (encodePacketSpec p).length ≤ maxPacketLen ∧
      (encodePacketSpec p).length % packetBlockSize = 0 := by
  rcases hw with ⟨_, _, hmin, hmax, halign⟩
  simp only [encodePacketSpec, Parser.fmtU8, List.length_append, Parser.length_fmtBE,
    List.length_cons, List.length_nil]
  unfold minPacketLen maxPacketLen packetBlockSize at *
  omega

/-- Structured breakdown of `packetWireSpec wire = some p` into its wire header and body fields. -/
private structure PacketWireParts (wire : List UInt8) (p : PacketSpec) where
  /-- Outer wire length satisfies RFC 4253 bounds and block alignment. -/
  wireOk : minPacketLen ≤ wire.length ∧ wire.length ≤ maxPacketLen ∧
    wire.length % packetBlockSize = 0
  /-- Parsed packet length field. -/
  pktLen : Nat
  /-- Bytes remaining after the 4-byte length prefix. -/
  afterLen : List UInt8
  /-- Padding length byte. -/
  padByte : UInt8
  /-- Bytes remaining after the padding length byte. -/
  body : List UInt8
  /-- `be4` parse witness. -/
  hbe : Parser.be4 wire = some (pktLen, afterLen)
  /-- `u8` parse witness. -/
  hu : Parser.u8 afterLen = some (padByte, body)
  /-- Header length bounds witness. -/
  hcond : minPacketBodyLen ≤ pktLen ∧ 4 + pktLen = wire.length ∧
    minPaddingLen ≤ padByte.toNat ∧ 1 + padByte.toNat ≤ pktLen
  /-- Payload/padding split witness. -/
  ht : Parser.take (pktLen - 1 - padByte.toNat) body = some (p.payload, p.padding)

private theorem packetWireSpec_elim {wire : List UInt8} {p : PacketSpec}
    (hd : packetWireSpec wire = some p) : Nonempty (PacketWireParts wire p) := by
  unfold packetWireSpec at hd
  split at hd
  · rename_i hwire
    cases hbe : Parser.be4 wire with
    | none => simp [hbe] at hd
    | some lenPair =>
      rcases lenPair with ⟨pktLen, afterLen⟩
      simp only [hbe] at hd
      cases hu : Parser.u8 afterLen with
      | none => simp [hu] at hd
      | some padPair =>
        rcases padPair with ⟨padByte, body⟩
        simp only [hu] at hd
        split at hd
        · rename_i hcond
          cases ht : Parser.take (pktLen - 1 - padByte.toNat) body with
          | none => simp [ht] at hd
          | some payPair =>
            rcases payPair with ⟨payload, padding⟩
            simp only [ht, Option.some.injEq] at hd
            subst hd
            exact ⟨⟨hwire, pktLen, afterLen, padByte, body, hbe, hu, hcond, ht⟩⟩
        · contradiction
  · contradiction

/-- Every decoded packet satisfies the wire bounds and `PacketSpec.Wf`. -/
public theorem packetWireSpec_bounds {wire : List UInt8} {p : PacketSpec}
    (hd : packetWireSpec wire = some p) :
    minPacketLen ≤ wire.length ∧
      wire.length ≤ maxPacketLen ∧ wire.length % packetBlockSize = 0 ∧ p.Wf := by
  obtain ⟨pw⟩ := packetWireSpec_elim hd
  have hdrop := ((Parser.be4_eq_some wire pw.afterLen pw.pktLen).mp pw.hbe).2.2
  have hcons := congrArg List.length ((Parser.u8_eq_some pw.afterLen pw.body pw.padByte).mp pw.hu)
  have ⟨htle, hpay, hpad⟩ := (Parser.take_eq_some _ pw.body p.payload p.padding).mp pw.ht
  rw [hdrop, List.length_drop, List.length_cons] at hcons
  have hpadLt : pw.padByte.toNat < 256 := pw.padByte.toNat_lt
  have hpayLen : p.payload.length = pw.pktLen - 1 - pw.padByte.toNat := by
    rw [hpay, List.length_take, Nat.min_eq_left htle]
  have hc := pw.hcond
  have hw := pw.wireOk
  have hpadLen : p.padding.length = pw.padByte.toNat := by
    rw [hpad, List.length_drop]
    omega
  unfold PacketSpec.Wf minPaddingLen maxPaddingLen minPacketLen maxPacketLen
    minPacketBodyLen packetBlockSize at *
  refine ⟨hw.1, hw.2.1, hw.2.2, by omega, by omega, by omega, by omega, ?_⟩
  rw [show 5 + p.payload.length + p.padding.length = wire.length by omega]
  exact hw.2.2

/-- Decoding an encoded well-formed packet returns the original `PacketSpec`. -/
public theorem packetWireSpec_encodePacketSpec {p : PacketSpec} (hw : p.Wf) :
    packetWireSpec (encodePacketSpec p) = some p := by
  have hb := encodePacketSpec_bounds hw
  rcases hw with ⟨hpmin, hpmax, hmin, hmax, _⟩
  let pktLen := 1 + p.payload.length + p.padding.length
  have hpktLt : pktLen < 2 ^ 32 := by
    unfold maxPacketLen at hmax
    omega
  have hwEq :
    encodePacketSpec p =
      Parser.fmtBE 4 pktLen ++ (UInt8.ofNat p.padding.length :: (p.payload ++ p.padding)) := by
    simp [encodePacketSpec, Parser.fmtU8, pktLen, List.append_assoc]
  have hpad : (UInt8.ofNat p.padding.length).toNat = p.padding.length := by
    rw [UInt8.toNat_ofNat']
    exact
      Nat.mod_eq_of_lt
        (by
          unfold maxPaddingLen at hpmax
          omega)
  have hlen : (encodePacketSpec p).length = 4 + pktLen := by
    rw [hwEq, List.length_append, Parser.length_fmtBE, List.length_cons, List.length_append]
    omega
  rw [packetWireSpec, ite_eq_left hb, hwEq, Parser.be4_encode pktLen hpktLt]
  dsimp only
  rw [Parser.u8_cons]
  dsimp only
  rw [hpad,
    ite_eq_left
      ⟨by
        unfold minPacketBodyLen minPacketLen at *
        omega, hlen.symm, hpmin, by omega⟩,
    show pktLen - 1 - p.padding.length = p.payload.length by omega,
    Parser.take_append p.payload.length p.payload p.padding rfl]

/-- Every wire byte sequence accepted by `packetWireSpec` equals `encodePacketSpec p`. -/
public theorem packetWireSpec_canonical {wire : List UInt8} {p : PacketSpec}
    (hd : packetWireSpec wire = some p) : wire = encodePacketSpec p := by
  obtain ⟨pw⟩ := packetWireSpec_elim hd
  have hwireEq := Parser.canonical_be4 wire pw.pktLen pw.afterLen pw.hbe
  have hafterEq := Parser.canonical_u8 pw.afterLen pw.padByte pw.body pw.hu
  have hbodyEq :=
    Parser.canonical_take (pw.pktLen - 1 - pw.padByte.toNat) pw.body p.payload p.padding pw.ht
  have ⟨htle, hpay, _⟩ := (Parser.take_eq_some _ pw.body p.payload p.padding).mp pw.ht
  have hpayLen : p.payload.length = pw.pktLen - 1 - pw.padByte.toNat := by
    rw [hpay, List.length_take, Nat.min_eq_left htle]
  have hlenWire : wire.length = 4 + 1 + pw.body.length := by
    have h1 := congrArg List.length hwireEq
    rw [hafterEq, List.length_append, Parser.length_fmtBE, List.length_append,
      Parser.fmtU8, List.length_cons, List.length_nil] at h1
    omega
  have hlenBody : pw.body.length = p.payload.length + p.padding.length := by
    rw [hbodyEq, List.length_append]
    rfl
  have hc := pw.hcond
  have hpadByte : pw.padByte = UInt8.ofNat p.padding.length := by
    rw [show p.padding.length = pw.padByte.toNat by omega]
    exact UInt8.ofNat_toNat.symm
  have hpktLen : pw.pktLen = 1 + p.payload.length + p.padding.length := by omega
  rw [hwireEq, hafterEq, hbodyEq, hpadByte, hpktLen]
  simp [encodePacketSpec, List.append_assoc]

/-- `packetWireSpec` lifted to a whole-input `Parser` is `Parser.Canonical` with respect to
`encodePacketSpec`. -/
public theorem canonical_packetWireSpec :
    Parser.Canonical (fun bs => (packetWireSpec bs).map (·, [])) encodePacketSpec := by
  intro bs p tail h
  cases hspec : packetWireSpec bs with
  | none => simp [hspec] at h
  | some p' =>
    simp only [hspec, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simpa using packetWireSpec_canonical hspec

/-- Two wire byte sequences that decode to the same `PacketSpec` are identical. -/
public theorem packetWireSpec_unique {b₁ b₂ : List UInt8} {p : PacketSpec}
    (h₁ : packetWireSpec b₁ = some p) (h₂ : packetWireSpec b₂ = some p) : b₁ = b₂ :=
  Parser.canonical_unique canonical_packetWireSpec (v := p) (by simp [h₁]) (by simp [h₂])

/-- `packetWireSpec` rejects any non-empty trailing bytes appended to a valid packet. -/
public theorem packetWireSpec_no_trailing {b extra : List UInt8} {p : PacketSpec}
    (h₁ : packetWireSpec b = some p) (h₂ : packetWireSpec (b ++ extra) = some p) :
    extra = [] :=
  Parser.canonical_no_trailing canonical_packetWireSpec (b := b) (v := p)
    (by simp [h₁]) (by simp [h₂])

/-! ## Transport state machine specification (`transportStepSpec`) -/

/-- Phase index of `TransportState`, used to state monotonicity and no-skipping invariants. -/
@[expose]
public def TransportState.rank : TransportState → Nat
  | .init => 0
  | .bannerSent => 1
  | .kexInit => 2
  | .kexExchange => 3
  | .newKeys => 4
  | .userAuth => 5
  | .connected => 6

/-- Generic transport messages allowed after key exchange (`IGNORE`, `UNIMPLEMENTED`, `DEBUG`). -/
@[expose]
public def isGenericTransport (m : Nat) : Bool :=
  m = sshMsgIgnore.toNat || m = sshMsgUnimplemented.toNat || m = sshMsgDebug.toNat

/-- Key-exchange method-specific messages (`30..49`). -/
@[expose]
public def isKexMethodMsg (m : Nat) : Bool :=
  sshMsgKexMethodMin.toNat ≤ m && m ≤ sshMsgKexMethodMax.toNat

/-- User authentication messages excluding `SSH_MSG_USERAUTH_SUCCESS` (`52`). -/
@[expose]
public def isUserauthMsg (m : Nat) : Bool :=
  m = sshMsgServiceAccept.toNat ||
    m = sshMsgUserauthRequest.toNat ||
    m = sshMsgUserauthFailure.toNat ||
    m = sshMsgUserauthBanner.toNat ||
    (sshMsgUserauthMethodMin.toNat ≤ m && m ≤ sshMsgUserauthMethodMax.toNat)

/-- Connection protocol messages (`80..127`). -/
@[expose]
public def isConnectionMsg (m : Nat) : Bool :=
  sshMsgConnectionMin.toNat ≤ m && m ≤ sshMsgConnectionMax.toNat

/-- Pure state transition relation of the SSH-2.0 transport state machine. -/
@[expose]
public def transportStepSpec (s : TransportState) (ev : TransportEvent) : Option TransportState :=
  match s, ev with
  | .init, .banner => some .bannerSent
  | .bannerSent, .packet m => if m.toNat = msgKexInit.toNat then some .kexInit else none
  | .kexInit, .packet m => if isKexMethodMsg m.toNat then some .kexExchange else none
  | .kexExchange, .packet m =>
    if isKexMethodMsg m.toNat then some .kexExchange
    else if m.toNat = msgNewKeys.toNat then some .newKeys else none
  | .newKeys, .packet m =>
    if m.toNat = sshMsgServiceRequest.toNat || m.toNat = sshMsgServiceAccept.toNat then
      some .userAuth
    else if isGenericTransport m.toNat then some .newKeys else none
  | .userAuth, .packet m =>
    if m.toNat = msgUserauthSuccess.toNat then some .connected
    else if isUserauthMsg m.toNat || isGenericTransport m.toNat then some .userAuth else none
  | .connected, .packet m =>
    if isConnectionMsg m.toNat || isGenericTransport m.toNat then some .connected else none
  | _, _ => none

/-- Trace monitor wrapping `transportStepSpec` from `.init`. -/
@[expose]
public def transportMonitor : Trace.Monitor TransportState TransportEvent :=
  ⟨.init, transportStepSpec⟩

/-- Every accepted transition preserves or advances the phase rank by at most one step.
Case-splits on `(s, ev)` and discharges each surviving transition arm by `TransportState.rank`. -/
public theorem transportStepSpec_mono {s s' : TransportState} {ev : TransportEvent}
    (h : transportStepSpec s ev = some s') : s.rank ≤ s'.rank ∧ s'.rank ≤ s.rank + 1 := by
  cases s <;> cases ev <;> simp only [transportStepSpec] at h <;>
    repeat
      (first
        | contradiction
        | (cases h
           simp [TransportState.rank])
        | split at h)
  all_goals
    cases h
    simp [TransportState.rank]

/-- Every binary packet is rejected before the version banner exchange completes. -/
public theorem transportStepSpec_rejects_preBanner (m : UInt8) :
    transportStepSpec .init (.packet m) = none :=
  rfl

/-- Service and userauth messages are rejected before `NEWKEYS` completes. -/
public theorem transportStepSpec_rejects_preNewKeys_auth {s : TransportState} {m : UInt8}
    (hs : s.rank < TransportState.newKeys.rank)
    (hm : m.toNat = 5 ∨ m.toNat = 6 ∨ (50 ≤ m.toNat ∧ m.toNat ≤ 79)) :
    transportStepSpec s (.packet m) = none := by
  cases s <;> simp [TransportState.rank] at hs
  all_goals
    simp only [transportStepSpec, isKexMethodMsg, msgKexInit, msgNewKeys,
      sshMsgKexMethodMin, sshMsgKexMethodMax, UInt8.reduceToNat,
      Bool.and_eq_true, decide_eq_true_eq]
    repeat rw [ite_eq_right (by omega)]

/-- Connection protocol messages (`80..127`) are rejected in every pre-connection state. -/
public theorem transportStepSpec_rejects_preAuth_conn {s : TransportState} {m : UInt8}
    (hs : s ≠ .connected) (hlo : 80 ≤ m.toNat) (hhi : m.toNat ≤ 127) :
    transportStepSpec s (.packet m) = none := by
  cases s <;> try exact absurd rfl hs
  all_goals
    simp only [transportStepSpec, isKexMethodMsg, isUserauthMsg, isGenericTransport,
      msgKexInit, msgNewKeys, msgUserauthSuccess, sshMsgIgnore, sshMsgUnimplemented, sshMsgDebug,
      sshMsgServiceRequest, sshMsgServiceAccept, sshMsgKexMethodMin, sshMsgKexMethodMax,
      sshMsgUserauthRequest, sshMsgUserauthFailure, sshMsgUserauthBanner,
      sshMsgUserauthMethodMin, sshMsgUserauthMethodMax, UInt8.reduceToNat,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    repeat rw [ite_eq_right (by omega)]

/-- Any trace run of `transportMonitor` preserves or advances the phase rank.
Proceeds by induction on `trace`, chaining `transportStepSpec_mono` at each step. -/
public theorem transportMonitor_run_mono {s s' : TransportState} {trace : List TransportEvent}
    (h : transportMonitor.run s trace = some s') : s.rank ≤ s'.rank := by
  induction trace generalizing s with
  | nil =>
    cases h
    exact Nat.le_refl _
  | cons ev _ ih =>
    rw [Trace.Monitor.run_cons] at h
    cases hs : transportStepSpec s ev with
    | none => simp [transportMonitor, hs] at h
    | some mid =>
      simp only [transportMonitor, hs, Option.bind_some] at h
      exact Nat.le_trans (transportStepSpec_mono hs).1 (ih h)

/-- Prefix witness data for `VisitedRank`. This is proof-only data. -/
public structure VisitedRankData where
  /-- Prefix of `trace` reaching rank `k`. -/
  pref : List TransportEvent
  /-- Intermediate transport state reached after `pref`. -/
  mid : TransportState

/-- Proof that `d : VisitedRankData` reaches rank `k` along a prefix of `trace`.
This is proof-only evidence. -/
public structure VisitedRankOk (s : TransportState) (trace : List TransportEvent) (k : Nat)
    (d : VisitedRankData) : Prop where
  /-- `d.pref` is a prefix of `trace`. -/
  isPrefix : d.pref <+: trace
  /-- Running `transportMonitor` on `d.pref` reaches `d.mid`. -/
  reaches : transportMonitor.run s d.pref = some d.mid
  /-- Reached state `d.mid` has rank `k`. -/
  rankEq : d.mid.rank = k

/-- Reachability of intermediate rank `k` along some prefix of `trace`. -/
@[expose]
public def VisitedRank (s : TransportState) (trace : List TransportEvent) (k : Nat) : Prop :=
  ∃ d : VisitedRankData, VisitedRankOk s trace k d

/-- Reaching `.connected` proves every intermediate rank `k ≤ 6` was visited along a prefix of
`trace`.
Inducts on `trace`, stopping when `s.rank = k` and otherwise stepping via `transportStepSpec_mono`.
-/
public theorem transportMonitor_connected_visited_all :
    ∀ {s s' : TransportState} {trace : List TransportEvent} {k : Nat},
      transportMonitor.run s trace = some s' →
        s.rank ≤ k →
        k ≤ s'.rank →
        VisitedRank s trace k
  | s, _, [], k, h, _, _ => by
    cases h
    refine ⟨⟨[], s⟩, ⟨List.nil_prefix, rfl, ?_⟩⟩
    dsimp
    omega
  | s, _, ev :: _, k, h, _, hhi => by
    by_cases heq : s.rank = k
    · exact ⟨⟨[], s⟩, ⟨List.nil_prefix, rfl, heq⟩⟩
    · rw [Trace.Monitor.run_cons] at h
      cases hs : transportStepSpec s ev with
      | none => simp [transportMonitor, hs] at h
      | some mid =>
        simp only [transportMonitor, hs, Option.bind_some] at h
        have hmono := transportStepSpec_mono hs
        obtain ⟨d, hd⟩ := transportMonitor_connected_visited_all h (by omega) hhi
        refine ⟨⟨ev :: d.pref, d.mid⟩, ⟨List.cons_prefix_cons.mpr ⟨rfl, hd.isPrefix⟩, ?_, hd.rankEq⟩⟩
        rw [Trace.Monitor.run_cons]
        simp [transportMonitor, hs]
        exact hd.reaches

/-! ## Constant-time MAC and AEAD tag verification (`ctEq`) -/

set_option mp.constantTime true

-- Constant-time equality check over `Secret` MAC or AEAD tags, releasing only the final bit.
set_option mp.autoProve false in
public mp def ctEq (expected received : &[Secret UInt8]) requires
  expected.len ≤ maxTagLen ∧ received.len ≤ maxTagLen ensures
  (result = true ↔ expected.toList = received.toList) : Bool :=
  declassify (Codec.ctEqMask expected received maxTagLen) != 0

mp prove ctEq by
  mp_vcgen
  all_goals mp_norm
  all_goals
    try
      simp only [ctEq.Pre, ctEq.Post, Codec.ctEqMask.Pre, Codec.ctEqMask.Post, Slice.len, true_and,
        ↓reduceIte, Vector.toList_mk] at *
  all_goals
    try (
        have := expected.bounded
        have := received.bounded
        simp only [sizeMax_eq] at *
        omega)
  case pre.Millipede.Lib.Codec.ctEqMask =>
    simp_all only [and_self]
    decide
  case post =>
    simp only [bne_iff_ne]
    by_cases h : expected.toList = received.toList
    · have ht : r.toNat = 1 := by simp_all only [↓reduceIte]
      exact ⟨fun _ => h, fun _ hz => by simp [hz] at ht⟩
    · have hf : r.toNat = 0 := by
        have _hne : received.toList ≠ expected.toList := Ne.symm h
        simp_all only [↓reduceIte]
      have hz : r = 0 := UInt64.toNat_inj.mp hf
      exact ⟨fun hne => absurd hz hne, fun he => absurd he h⟩

set_option mp.constantTime false

/-! ## Shared slice and window proof helpers -/

private theorem window_add_bounds {α : Type} {a : Slice α} (w : Window 0 a.toList.length) (k : Nat)
    (hk : w.lo + k ≤ w.hi) :
    0 ≤ w.lo + k ∧ w.lo + k ≤ w.hi ∧ w.hi ≤ a.toList.length ∧ a.toList.length ≤ 4294967295 := by
  have hw := w.inside
  simp only [sizeMax_eq] at hw
  exact ⟨Nat.zero_le _, hk, hw.2.2.1, hw.2.2.2⟩

private theorem window_add_bounds_sub {α : Type} {a : Slice α} (r : Window 0 a.toList.length)
    (w : Window r.lo r.hi) (k : Nat) (hk : w.lo + k ≤ w.hi) :
    0 ≤ w.lo + k ∧ w.lo + k ≤ w.hi ∧ w.hi ≤ a.toList.length ∧ a.toList.length ≤ 4294967295 := by
  have hr := r.inside
  have hw := w.inside
  simp only [sizeMax_eq] at hr
  exact ⟨Nat.zero_le _, hk, by omega, by omega⟩

private theorem window_lo_hi_max {lo hi : Nat} (w : Window lo hi) :
    w.lo ≤ w.hi ∧ w.hi ≤ hi ∧ hi ≤ 4294967295 := by
  have := w.inside
  simp only [sizeMax_eq] at this
  exact ⟨this.2.1, this.2.2.1, this.2.2.2⟩

private theorem window_rest_advance_and {α : Type} {x : Slice α} {lo₀ hi₀ lo₁ hi₁ k : Nat}
    {w₀ : Window lo₀ hi₀} {w₁ : Window lo₁ hi₁} (h : w₁.lo = w₀.lo + k ∧ w₁.hi = w₀.hi) :
    Window.rest x w₁ = (Window.rest x w₀).drop k := by
  change
    (x.toList.drop w₁.lo).take (w₁.hi - w₁.lo) = ((x.toList.drop w₀.lo).take (w₀.hi - w₀.lo)).drop k
  rw [h.1, h.2, List.drop_take, List.drop_drop, Nat.sub_sub]

/-- Equal backing slices and window endpoints for transporting `Window.rest`. This is proof-only
evidence. -/
private structure WindowPairEq {lo₀ hi₀ lo₁ hi₁ : Nat} (d : List UInt8) (x y : Slice UInt8)
    (w₀ : Window lo₀ hi₀) (w₁ : Window lo₁ hi₁) : Prop where
  /-- First slice matches `d`. -/
  hx : x.toList = d
  /-- Second slice matches `d`. -/
  hy : y.toList = d
  /-- Lower window endpoints agree. -/
  hlo : w₀.lo = w₁.lo
  /-- Upper window endpoints agree. -/
  hhi : w₀.hi = w₁.hi

private theorem window_rest_eq_pair {d : List UInt8} {x y : Slice UInt8} {lo₀ hi₀ lo₁ hi₁ : Nat}
    {w₀ : Window lo₀ hi₀} {w₁ : Window lo₁ hi₁} (h : WindowPairEq d x y w₀ w₁) :
    Window.rest x w₀ = Window.rest y w₁ :=
  Window.rest_congr (h.hx.trans h.hy.symm) h.hlo h.hhi

/-- Sub-reader window conditions for `take_reader_sub_eq`. This is proof-only evidence. -/
private structure TakeSubEqCond {lo hi : Nat} (s x : Slice UInt8) (n : Nat)
    (w : Window 0 s.toList.length) (sub : Window lo hi) : Prop where
  /-- Sub-slice equality produced by `takeReader`. -/
  ht :
    if w.lo = 0 ∧ w.lo + n - w.lo = s.toList.length then x.toList = s.toList
    else x.toList = (s.toList.drop w.lo).take (w.lo + n - w.lo)
  /-- Sub-window starts at 0. -/
  hlo : sub.lo = 0
  /-- Sub-window ends at `w.lo + n - w.lo`. -/
  hhi : sub.hi = w.lo + n - w.lo
  /-- Requested prefix length fits within `w`. -/
  hn : n ≤ w.hi - w.lo

private theorem take_reader_sub_eq {s x : Slice UInt8} {n lo hi : Nat}
    (w : Window 0 s.toList.length) (sub : Window lo hi) (hc : TakeSubEqCond s x n w sub) :
    Window.rest x sub = (Window.rest s w).take n := by
  have hw := w.inside
  have ht := hc.ht
  have hn := hc.hn
  have htake : x.toList = (s.toList.drop w.lo).take n := by
    split at ht
    · rename_i hc'
      simp [ht, hc'.1, show n = s.toList.length by omega]
    · simpa using ht
  change
    (x.toList.drop sub.lo).take (sub.hi - sub.lo) = ((s.toList.drop w.lo).take (w.hi - w.lo)).take n
  rw [htake, hc.hlo, hc.hhi, List.drop_zero, List.take_take, Nat.min_eq_left (by omega),
    List.take_take, Nat.min_eq_left hn]
  simp

private theorem window_rest_len_sub {s : Slice UInt8} {w : Window 0 s.toList.length}
    (b : Window w.lo w.hi) : (Window.rest s b).length = b.hi - b.lo := by
  have := w.inside
  have := b.inside
  simp only [Window.rest, List.length_take, List.length_drop]
  omega

/-- Length of the remaining body after parsing `be4` and `u8` from `wire`.
Relates `Parser.be4_eq_some` and `Parser.u8_cons` lengths. -/
private theorem body_win_sub {wire : List UInt8} {x : Slice UInt8}
    {r : Window 0 x.toList.length} {b : Window r.lo r.hi}
    (h : (Window.rest x b).length = wire.length - 5) : b.hi - b.lo = wire.length - 5 := by
  have hlen := window_rest_len_sub b
  omega

private theorem be4_u8_body_len {wire mid1 mid2 body : List UInt8} {pktLen : Nat} {padByte : UInt8}
    (hbe4 : Parser.be4 wire = some (pktLen, mid1))
    (hu8 : Parser.u8 mid2 = some (padByte, body)) (hmid : mid1 = mid2) :
    body.length = wire.length - 5 := by
  subst hmid
  have h1 := congrArg List.length ((Parser.be4_eq_some _ _ _).mp hbe4).2.2
  rw [List.length_drop] at h1
  cases mid1 with
  | nil => simp [Parser.u8] at hu8
  | cons _ t =>
    simp only [Parser.u8_cons, Option.some.injEq, Prod.mk.injEq] at hu8
    rw [← hu8.2]
    simp only [List.length_cons] at h1
    omega

/-- Window-bounds transfer conditions for `window_in_sub_bounds`. This is proof-only evidence. -/
private structure SubWinBoundsCond (s x : Slice UInt8) (n : Nat) (w : Window 0 s.toList.length)
    (sub : Window 0 s.toList.length) (u : Window 0 x.toList.length) : Prop where
  /-- `u` matches `sub`'s lower endpoint. -/
  uLo : u.lo = sub.lo
  /-- `u` matches `sub`'s upper endpoint. -/
  uHi : u.hi = sub.hi
  /-- `sub` starts at 0. -/
  subLo : sub.lo = 0
  /-- `sub` ends at `w.lo + n - w.lo`. -/
  subHi : sub.hi = w.lo + n - w.lo
  /-- Requested length fits inside `w`. -/
  nLe : n ≤ w.hi - w.lo

private theorem window_in_sub_bounds {s x : Slice UInt8} {n : Nat}
    {w sub : Window 0 s.toList.length} {u : Window 0 x.toList.length} {b : Window u.lo u.hi}
    (hc : SubWinBoundsCond s x n w sub u) :
    0 ≤ b.lo ∧ b.lo ≤ b.hi ∧ b.hi ≤ s.toList.length ∧ s.toList.length ≤ sizeMax := by
  have := w.inside
  have := u.inside
  have := b.inside
  have := hc.uLo
  have := hc.uHi
  have := hc.subLo
  have := hc.subHi
  have := hc.nLe
  simp only [sizeMax_eq] at *
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem eq_true_of_not_bang_eq {b : Bool} (h : ¬(!b) = true) : b = true := by
  cases b <;> simp at h ⊢

private theorem u8_add_one_lt_bound {u : UInt8} : 1 + u.toNat < Scalar.bound Nat := by
  have := u.toNat_lt
  simp only [Scalar.bound, sizeMax_eq]
  omega

private theorem vec_eq_toVector {b c : Slice UInt8} {v₁ : Vector UInt8 c.toList.length}
    {v₂ : Vector UInt8 b.toList.length} (h1 : v₁.toList = v₂.toList) (h2 : v₂ = b.toVector)
    (h3 : b.toList = c.toList) : v₁ = c.toVector := by
  apply Vector.toArray_inj.mp
  apply Array.toList_inj.mp
  change v₁.toList = c.toVector.toList
  rw [h1, h2, Slice.toList_toVector, Slice.toList_toVector, h3]

private theorem window_rest_eq_self {d x : Slice UInt8} {lo hi : Nat} {w : Window lo hi}
    (hx : x.toList = d.toList) (hlo : w.lo = 0) (hhi : w.hi = d.toList.length) :
    Window.rest x w = d.toList := by
  rw [Window.rest_whole x w hlo (by simpa [Slice.len, hx] using hhi), hx]

private theorem take_reader_bounds_0 {s x : Slice UInt8} {lo hi n : Nat}
    (w : Window 0 s.toList.length) (hsub : lo = 0 ∧ hi = w.lo + n - w.lo)
    (ht :
      if w.lo = 0 ∧ w.lo + n - w.lo = s.toList.length then x.toList = s.toList
      else x.toList = (s.toList.drop w.lo).take (w.lo + n - w.lo))
    (hn : n ≤ w.hi - w.lo) :
    0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ x.toList.length ∧ x.toList.length ≤ 4294967295 :=
  let r : Window 0 s.toList.length :=
    { lo := 0
      hi := s.toList.length
      inside := by
        have := s.bounded
        simp only [sizeMax_eq] at this
        exact ⟨Nat.le_refl _, Nat.zero_le _, Nat.le_refl _, this⟩ }
  Codec.take_reader_bounds r { lo := w.lo, hi := w.hi, inside := w.inside } hn ht hsub.1 hsub.2

/-! ## Wire codec implementations -/

-- Write an SSH wire `string` (`uint32` length followed by bytes) to `w`.
set_option mp.autoProve false in
public mp def putString (w : &mut Writer UInt8) (s : &[UInt8]) requires
  s.len ≤ maxPacketLen ∧ w.pos + 4 + s.len ≤ w.end ensures
  w'.written = w.written ++ (encodeString s.toList).map UInt8.toNat ∧ w'.pos = w.pos + 4 + s.len :
  Unit := Codec.writeLengthPrefixed (&mut w) s

mp prove putString by
  mp_vcgen
  all_goals mp_norm
  all_goals
    simp_all [putString.Pre, putString.Post, Codec.writeLengthPrefixed.Pre,
      Codec.writeLengthPrefixed.Post, Slice.len, Window.pos, Window.end, encodeString, written_map,
      List.map_append, Nat.sub_zero]
  all_goals try omega

-- Read a `uint32` from `cr`, advancing the reader on success and leaving it untouched on `err`.
set_option mp.autoProve false in
public mp def getU32 (cr : &mut Reader UInt8) ensures
  (∀ v,
      result = ok v →
        v < 2 ^ 32 ∧
          ∃ rest,
            decodeU32 (Window.rest cr_data cr) = some (v.toNat, rest) ∧
              Window.rest cr_data cr' = rest) ∧
    (result = err () →
      decodeU32 (Window.rest cr_data cr) = none ∧ cr'.lo = cr.lo ∧ cr'.hi = cr.hi) :
  Result Unit UInt64 := Codec.readBE4 (&mut cr)

mp prove getU32 by
  mp_vcgen
  all_goals mp_norm
  all_goals
    simp_all [getU32.Pre, getU32.Post, Codec.readBE4.Pre, Codec.readBE4.Post, decodeU32,
      Window.start_lo, Window.start_hi]
  all_goals try omega

-- Read an SSH wire `string` into `out` bounded by `maxPacketLen`.
set_option mp.autoProve false in
public mp def getString (cr : &mut Reader UInt8) (out : &mut [UInt8]) ensures
  (∀ n,
      result = ok n →
        n ≤ out.len ∧
          ∃ bs rest,
            decodeString (Window.rest cr_data cr) = some (bs, rest) ∧
              n = bs.length ∧ out'.toList.take n = bs ∧ Window.rest cr_data cr' = rest) ∧
    (result = err () → cr'.lo = cr.lo ∧ cr'.hi = cr.hi ∧ out'.toList = out.toList) :
  Result Unit usize := Codec.readLengthPrefixed (&mut cr) maxPacketLen (&mut out)

mp prove getString by
  mp_vcgen
  all_goals
    simp only [getString.Pre, getString.Post, Codec.readLengthPrefixed.Pre,
      Codec.readLengthPrefixed.Post, Slice.len, Slice.toList_toVector, Slice.toList_ofVector,
      Vector.length_toList, Window.start_lo, Window.start_hi, Nat.zero_add, Nat.sub_zero,
      sizeMax_eq, and_self, ↓reduceIte] at *
  all_goals try first
    | exact trivial | decide | omega
    | (fail_if_success show (∀ _, _) ∧ _
       grind (splits := 0) only [Window.inside, Slice.bounded, Vector.length_toList, sizeMax_eq])
  case post =>
    refine ⟨fun n hn => ?_, fun he => ?_⟩
    · obtain ⟨h1, _, h3⟩ := h_readLengthPrefixed.1.1 n hn
      have hlen : (List.take n a.toList).length = n := by
        rw [List.length_take, Nat.min_eq_left (by grind)]
      refine ⟨by grind, List.take n a.toList, Window.rest cr_data w,
        ?_, hlen.symm, rfl, rfl⟩
      simp_all only [decodeString, Window.rest]
    · have ⟨hstart, hvec⟩ := h_readLengthPrefixed.2 () he
      exact ⟨by grind, by grind, by grind [Slice.toList_toVector]⟩

/-! ## Version banner formatting and parsing -/

/-- The `BannerSpec` slice extracted from `wire` according to `b`. -/
@[expose]
public def BannerSpan.spec (b : BannerSpan) (wire : List UInt8) : BannerSpec :=
  ⟨(wire.drop bannerPrefixLen).take b.softLen,
    if b.hasComments then some (((wire.drop bannerPrefixLen).take b.bodyLen).drop (b.softLen + 1))
    else none⟩

private theorem all_range_iff (lo hi : UInt8) (l : List UInt8) :
    l.all (fun b => decide (lo ≤ b ∧ b ≤ hi)) = true ↔
      l.all (fun b => lo.toNat ≤ b.toNat && b.toNat ≤ hi.toNat) = true := by
  simp only [List.all_eq_true, decide_eq_true_eq, Bool.and_eq_true, UInt8.le_iff_toNat_le]

private theorem all_software_iff (l : List UInt8) :
    l.all isSoftwareByte = true ↔
      l.all (fun b => decide (asciiExclam ≤ b ∧ b ≤ asciiTilde)) = true ∧
        (l.takeWhile (· != asciiHyphen)).length = l.length := by
  rw [takeWhile_ne_eq_len_iff, all_range_iff]
  simp only [List.all_eq_true, isSoftwareByte, asciiExclam, asciiTilde, asciiHyphen,
    Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  constructor
  · intro h
    refine ⟨fun b hb => (h b hb).1, fun b hb heq => (h b hb).2 ?_⟩
    subst heq
    rfl
  · rintro ⟨hr, hn⟩ b hb
    exact ⟨hr b hb, fun h45 => hn b hb (UInt8.toNat_inj.mp h45)⟩

private theorem all_comment_iff (l : List UInt8) :
    l.all isCommentByte = true ↔
      l.all (fun b => decide (spaceByte ≤ b ∧ b ≤ asciiTilde)) = true := by
  rw [all_range_iff]
  simp only [List.all_eq_true, isCommentByte, spaceByte, asciiTilde, Bool.and_eq_true,
    decide_eq_true_eq, UInt8.reduceToNat]

/-- Character and length validity for splitting a banner body at index `sp`.
This is proof-only evidence. -/
private structure BannerBodyParts (body : List UInt8) (sp : Nat) : Prop where
  /-- Body length fits within `bannerLineBodyMax`. -/
  lenLe : body.length ≤ bannerLineBodyMax
  /-- Software prefix is non-empty. -/
  posSp : 0 < sp
  /-- `sp` is the first space offset. -/
  spEq : sp = (body.takeWhile (· != spaceByte)).length
  /-- Software prefix bytes satisfy `isSoftwareByte`. -/
  softOk : (body.take sp).all isSoftwareByte = true
  /-- Optional comment bytes after the space satisfy `isCommentByte`. -/
  commOk : sp < body.length → (body.drop (sp + 1)).all isCommentByte = true

private theorem bannerBodySpec_of_parts {body : List UInt8} {sp : Nat}
    (hp : BannerBodyParts body sp) :
    bannerBodySpec body =
      some ⟨body.take sp, if sp < body.length then some (body.drop (sp + 1)) else none⟩ := by
  have hle : sp ≤ body.length := by
    rw [hp.spEq]
    exact takeWhile_len_le _ _
  have hne : body.take sp ≠ [] := fun h => by
    have hl := congrArg List.length h
    have hpos := hp.posSp
    simp only [List.length_take, List.length_nil] at hl
    omega
  rw [bannerBodySpec, ite_eq_left hp.lenLe]
  by_cases hlt : sp < body.length
  · have hlt' : (body.takeWhile (· != spaceByte)).length < body.length := by
      rw [← hp.spEq]
      exact hlt
    have hsplit := Parser.splitByte_eq_takeWhile spaceByte body hlt'
    rw [← hp.spEq] at hsplit
    simp [hsplit, hlt, allSat_isSome_iff, hne, hp.softOk, hp.commOk hlt]
  · have heq : sp = body.length := by omega
    have heq' : (body.takeWhile (· != spaceByte)).length = body.length := by
      rw [← hp.spEq]
      exact heq
    have hsplit := Parser.splitByte_none_of_takeWhile spaceByte body heq'
    have hsoft := hp.softOk
    rw [heq, List.take_length] at hsoft hne
    simp [hsplit, allSat_isSome_iff, heq, hne, hsoft]

private theorem bannerBodySpec_none_of_bad {body : List UInt8} {sp : Nat}
    (hsp : sp = (body.takeWhile (· != spaceByte)).length)
    (hbad :
      sp = 0 ∨
        (body.take sp).all isSoftwareByte = false ∨
        (sp < body.length ∧ (body.drop (sp + 1)).all isCommentByte = false)) :
    bannerBodySpec body = none := by
  unfold bannerBodySpec
  split
  · by_cases hlt : sp < body.length
    · have hlt' : (body.takeWhile (· != spaceByte)).length < body.length := by
        rw [← hsp]
        exact hlt
      have hsplit := Parser.splitByte_eq_takeWhile spaceByte body hlt'
      rw [← hsp] at hsplit
      rcases hbad with h0 | hsoft | ⟨_, hcomm⟩
      · have hnil : body.take sp = [] := by simp [h0]
        simp only [hsplit, hnil, allSat_isSome_iff, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
      · simp only [hsplit, allSat_isSome_iff, hsoft, Bool.false_eq_true, false_and, and_false,
          ↓reduceIte]
      · simp only [hsplit, allSat_isSome_iff, hcomm, Bool.false_eq_true, and_false, ↓reduceIte]
    · have hle : sp ≤ body.length := by
        rw [hsp]
        exact takeWhile_len_le _ _
      have heq : sp = body.length := by omega
      have heq' : (body.takeWhile (· != spaceByte)).length = body.length := by
        rw [← hsp]
        exact heq
      have hsplit := Parser.splitByte_none_of_takeWhile spaceByte body heq'
      rcases hbad with h0 | hsoft | ⟨h, _⟩
      · have hnil : body = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp [hnil, Parser.splitByte]
      · rw [heq, List.take_length] at hsoft
        simp [hsplit, allSat_isSome_iff, hsoft]
      · exact absurd h hlt
  · rfl

private theorem bannerSpec_of_strip_tag {wire line body : List UInt8}
    (hle : wire.length ≤ bannerMaxLen) (hline : Parser.takeLine bannerMaxLen wire = some (line, []))
    (htag : Parser.tag ssh20Prefix line = some ((), body)) :
    bannerSpec wire = bannerBodySpec body ∧
      body.length ≤ bannerLineBodyMax ∧ body = (wire.drop bannerPrefixLen).take body.length := by
  have ⟨_, hlineTake, hlineLt, _⟩ := takeLine_some_info hline
  have ⟨_, hbodyDrop⟩ := (Parser.tag_eq_some _ _ _).mp htag
  have hlen8 : ssh20Prefix.length = bannerPrefixLen := rfl
  have hbodyLen : body.length = line.length - bannerPrefixLen := by
    rw [hbodyDrop, List.length_drop, hlen8]
  refine ⟨?_, ?_, ?_⟩
  · rw [bannerSpec, ite_eq_left hle, hline]
    dsimp only
    rw [htag]
  · unfold bannerMaxLen bannerLineBodyMax bannerPrefixLen at *
    omega
  · rw [hbodyDrop, hlen8, hlineTake, List.drop_take]
    congr 1
    simp only [List.length_take, List.length_drop]
    omega

private theorem bannerSpec_strip_none {wire line1 line2 tag : List UInt8}
    (hle : wire.length ≤ bannerMaxLen)
    (hline : Parser.takeLine 255 wire = some (line1, []))
    (htag : Parser.tag tag line2 = none)
    (hctx : tag = ssh20Prefix ∧ line1 = line2) :
    bannerSpec wire = none := by
  rcases hctx with ⟨htagEq, hlineEq⟩
  subst hlineEq
  rw [bannerSpec, ite_eq_left hle, show bannerMaxLen = 255 from rfl, hline]
  dsimp only
  rw [← htagEq, htag]

/-- Validated banner body after `Codec.stripLineEnd` and `Codec.expectTag` succeed on `wire`.
This is proof-only evidence. -/
private structure ParsedBannerBody (wire body : List UInt8) : Prop where
  /-- `bannerSpec wire` reduces to `bannerBodySpec body`. -/
  specEq : bannerSpec wire = bannerBodySpec body
  /-- The body fits within `bannerLineBodyMax`. -/
  lenLe : body.length ≤ bannerLineBodyMax
  /-- The body equals the slice of `wire` starting at `bannerPrefixLen`. -/
  bodyEq : body = (wire.drop bannerPrefixLen).take body.length

private theorem ParsedBannerBody.of_strip_tag {wire line1 line2 tag body : List UInt8}
    (hline : Parser.takeLine bannerMaxLen wire = some (line1, []))
    (htag : Parser.tag tag line2 = some ((), body))
    (hctx : wire.length ≤ bannerMaxLen ∧ tag = ssh20Prefix ∧ line1 = line2) :
    ParsedBannerBody wire body := by
  have ⟨hle, hteq, heq⟩ := hctx
  subst hteq heq
  have h := bannerSpec_of_strip_tag hle hline htag
  exact ⟨h.1, h.2.1, h.2.2⟩

private theorem ParsedBannerBody.spec_none_zero {wire body : List UInt8} {sp : Nat}
    (hb : ParsedBannerBody wire body)
    (hsp : sp = (body.takeWhile (· != spaceByte)).length)
    (hzero : sp = 0) :
    bannerSpec wire = none := by
  rw [hb.specEq]
  exact bannerBodySpec_none_of_bad hsp (Or.inl hzero)

private theorem ParsedBannerBody.spec_none_soft_range {wire body : List UInt8} {sp : Nat}
    (hb : ParsedBannerBody wire body)
    (hsp : sp = (body.takeWhile (· != spaceByte)).length)
    (hbad : (body.take sp).all (fun b => decide (asciiExclam ≤ b ∧ b ≤ asciiTilde)) = false) :
    bannerSpec wire = none := by
  rw [hb.specEq]
  refine bannerBodySpec_none_of_bad hsp (Or.inr (Or.inl ?_))
  refine Bool.eq_false_iff.mpr fun hs => ?_
  have hr := ((all_software_iff _).mp hs).1
  rw [hr] at hbad
  cases hbad

private theorem ParsedBannerBody.spec_none_soft_dash {wire body : List UInt8} {sp : Nat}
    (hb : ParsedBannerBody wire body)
    (hsp : sp = (body.takeWhile (· != spaceByte)).length)
    (hbad : ((body.take sp).takeWhile (· != asciiHyphen)).length ≠ (body.take sp).length) :
    bannerSpec wire = none := by
  rw [hb.specEq]
  refine bannerBodySpec_none_of_bad hsp (Or.inr (Or.inl ?_))
  exact Bool.eq_false_iff.mpr fun hs => hbad ((all_software_iff _).mp hs).2

private theorem ParsedBannerBody.spec_none_comment {wire body : List UInt8} {sp : Nat}
    (hb : ParsedBannerBody wire body)
    (hsp : sp = (body.takeWhile (· != spaceByte)).length)
    (hlt : sp < body.length)
    (hbad : (body.drop (sp + 1)).all (fun b => decide (spaceByte ≤ b ∧ b ≤ asciiTilde)) = false) :
    bannerSpec wire = none := by
  rw [hb.specEq]
  refine bannerBodySpec_none_of_bad hsp (Or.inr (Or.inr ⟨hlt, ?_⟩))
  refine Bool.eq_false_iff.mpr fun hc => ?_
  have hr := (all_comment_iff _).mp hc
  rw [hr] at hbad
  cases hbad

private theorem ParsedBannerBody.spec_ok {wire body : List UInt8} {span : BannerSpan}
    (hb : ParsedBannerBody wire body)
    (hsp : span.softLen = (body.takeWhile (· != spaceByte)).length ∧
      span.bodyLen = body.length ∧ span.hasComments = decide (span.softLen < body.length))
    (hsoft : (body.take span.softLen).all (fun b => decide (asciiExclam ≤ b ∧ b ≤ asciiTilde)) = true ∧
      ((body.take span.softLen).takeWhile (· != asciiHyphen)).length = (body.take span.softLen).length)
    (hcomm : span.softLen < body.length →
      (body.drop (span.softLen + 1)).all (fun b => decide (spaceByte ≤ b ∧ b ≤ asciiTilde)) = true) :
    ∃ b, bannerSpec wire = some b ∧ b = span.spec wire := by
  have hpos : 0 < span.softLen := by
    have := span.fits.1
    omega
  have hsoftLe : span.softLen ≤ body.length := by
    have := span.fits.2.1
    omega
  rw [hb.specEq]
  refine ⟨_, bannerBodySpec_of_parts ⟨hb.lenLe, hpos, hsp.1, (all_software_iff _).mpr hsoft,
    fun hlt => (all_comment_iff _).mpr (hcomm hlt)⟩, ?_⟩
  rw [BannerSpan.spec]
  simp only [hsp.2.1, hsp.2.2]
  by_cases hlt : span.softLen < body.length
  · simp only [hlt, decide_true, ite_true, BannerSpec.mk.injEq, Option.some.injEq]
    exact ⟨by rw [hb.bodyEq, List.take_take, Nat.min_eq_left hsoftLe],
      congrArg (List.drop (span.softLen + 1)) hb.bodyEq⟩
  · simp only [hlt, decide_false, Bool.false_eq_true, ite_false, BannerSpec.mk.injEq, and_true]
    rw [hb.bodyEq, List.take_take, Nat.min_eq_left hsoftLe]

private theorem ParsedBannerBody.rest_len {wire : List UInt8} {x : Slice UInt8}
    {w : Window 0 x.toList.length} {b : Window w.lo w.hi}
    (_hb : ParsedBannerBody wire (Window.rest x b)) :
    (Window.rest x b).length = b.hi - b.lo := by
  have hw := w.inside
  have hbi := b.inside
  change ((x.toList.drop b.lo).take (b.hi - b.lo)).length = b.hi - b.lo
  rw [List.length_take, List.length_drop]
  omega

private theorem ParsedBannerBody.align_sp {wire body body' : List UInt8} {sp : Nat}
    (_hb : ParsedBannerBody wire body)
    (hsp : sp = (body'.takeWhile (· != spaceByte)).length)
    (heq : body' = body) :
    sp = (body.takeWhile (· != spaceByte)).length := by
  subst heq
  exact hsp

private theorem ParsedBannerBody.align_take_range {wire body body' : List UInt8}
    {sp : Nat} {val : Bool}
    (_hb : ParsedBannerBody wire body)
    (hr : (body'.take sp).all (fun b => decide (asciiExclam ≤ b ∧ b ≤ asciiTilde)) = val)
    (heq : body' = body) :
    (body.take sp).all (fun b => decide (asciiExclam ≤ b ∧ b ≤ asciiTilde)) = val := by
  subst heq
  exact hr

private theorem ParsedBannerBody.align_take_dash {wire body body' : List UInt8} {sp d : Nat}
    (_hb : ParsedBannerBody wire body)
    (hd : d = ((body'.take sp).takeWhile (· != asciiHyphen)).length)
    (heq : body' = body) :
    d = ((body.take sp).takeWhile (· != asciiHyphen)).length := by
  subst heq
  exact hd

private theorem ParsedBannerBody.align_drop_range {wire body body' : List UInt8}
    {k : Nat} {val : Bool}
    (_hb : ParsedBannerBody wire body)
    (hr : (body'.drop k).all (fun b => decide (spaceByte ≤ b ∧ b ≤ asciiTilde)) = val)
    (heq : body' = body) :
    (body.drop k).all (fun b => decide (spaceByte ≤ b ∧ b ≤ asciiTilde)) = val := by
  subst heq
  exact hr

set_option mp.autoProve false in
public mp def atomic parseBanner (wire : &[UInt8]) (out : &mut BannerSpan) ensures
  (result = ok () → ∃ b, bannerSpec wire.toList = some b ∧ b = out'.spec wire.toList) ∧
    (result = err () → bannerSpec wire.toList = none) :
  Result Unit Unit := do
  if wire.len > bannerMaxLen then
    return err ()
  let mut r := wire.reader
  try? Codec.stripLineEnd (&mut r) bannerMaxLen
  try? Codec.expectTag (&mut r) (&"SSH-2.0-")
  let bodyLen := r.len
  let sp := Codec.findByte (&mut r) spaceByte
  if sp == 0 then
    return err ()
  let mut soft := r.takeReader sp
  if !Codec.allInRange (&mut soft) asciiExclam asciiTilde then
    return err ()
  let dash := Codec.findByte (&mut soft) asciiHyphen
  if dash != soft.len then
    return err ()
  let hasComments := sp < bodyLen
  if hasComments then
    r.advance 1
    if !Codec.allInRange (&mut r) spaceByte asciiTilde then
      return err ()
  out := ⟨sp, bodyLen, hasComments⟩
  return ok ()

private theorem parseBanner_err_post {wire : Slice UInt8} {out : BannerSpan} {e : Unit}
    (h : bannerSpec wire.toList = none) :
    (((err e : Result Unit Unit) = ok () →
          ∃ b, bannerSpec wire.toList = some b ∧ b = out.spec wire.toList) ∧
        (True → bannerSpec wire.toList = none)) ∧
      (∀ _ : Unit, True → True) :=
  ⟨⟨(fun hc => nomatch hc), fun _ => h⟩, fun _ _ => trivial⟩

private theorem parseBanner_obl_le {wire body : List UInt8}
    (hpb : ParsedBannerBody wire body) {wlo whi : Nat} (hblen : body.length = whi - wlo) :
    whi - wlo ≤ 246 := by
  have hle := hpb.lenLe
  rw [hblen] at hle
  unfold bannerLineBodyMax at hle
  omega

/-- Validated field witnesses for constructing a `BannerSpan` in `parseBanner`. This is
proof-only evidence. -/
private structure BannerSpanOk (body : List UInt8) (sp blen : Nat) (hc : Bool) : Prop where
  /-- Space index matches `takeWhile (· != spaceByte)`. -/
  hsp : sp = (body.takeWhile (· != spaceByte)).length
  /-- Body length equals `body.length`. -/
  hlen : blen = body.length
  /-- Comment flag matches `decide (sp < body.length)`. -/
  hhas : hc = decide (sp < body.length)
  /-- Software version bytes are printable non-space ASCII. -/
  hsoft : ((body.take sp).all (fun b => decide (asciiExclam ≤ b ∧ b ≤ asciiTilde))) = true
  /-- Software version contains no hyphens. -/
  hdash : ((body.take sp).takeWhile (· != asciiHyphen)).length = (body.take sp).length
  /-- Comment bytes after the space are printable ASCII or space. -/
  hcmt : sp < body.length →
    ((body.drop (sp + 1)).all (fun b => decide (spaceByte ≤ b ∧ b ≤ asciiTilde))) = true

private theorem ParsedBannerBody.spec_ok_mk {wire body : List UInt8} {sp blen : Nat} {hc : Bool}
    {fits} (hpb : ParsedBannerBody wire body) (hok : BannerSpanOk body sp blen hc) :
    ∃ b, bannerSpec wire = some b ∧ b = (BannerSpan.mk sp blen hc fits).spec wire :=
  hpb.spec_ok ⟨hok.hsp, hok.hlen, hok.hhas⟩ ⟨hok.hsoft, hok.hdash⟩ hok.hcmt

private theorem parseBanner_ok_post {wire : Slice UInt8} {out out' : BannerSpan}
    (h : ∃ b, bannerSpec wire.toList = some b ∧ b = out'.spec wire.toList) :
    ((True → ∃ b, bannerSpec wire.toList = some b ∧ b = out'.spec wire.toList) ∧
        ((ok () : Result Unit Unit) = err () → bannerSpec wire.toList = none)) ∧
      (∀ v : Unit, (ok () : Result Unit Unit) = err v → out' = out) :=
  ⟨⟨fun _ => h, (fun h => nomatch h)⟩, fun _ h => nomatch h⟩

private theorem bannerSpec_strip_eq_none {wire : List UInt8} (hle : wire.length ≤ bannerMaxLen)
    (hnone : Parser.takeLine bannerMaxLen wire = none) : bannerSpec wire = none := by
  rw [bannerSpec, ite_eq_left hle, hnone]

private theorem bannerSpec_gt_none {wire : List UInt8} (hgt : bannerMaxLen < wire.length) :
    bannerSpec wire = none := by
  rw [bannerSpec, ite_eq_right (by omega)]

private theorem bannerMaxLen_le {n : Nat} (h : n ≤ 255) : n ≤ bannerMaxLen := h

private theorem bannerMaxLen_gt {n : Nat} (h : 255 < n) : bannerMaxLen < n := h

private theorem parseBanner_take_dash_lt {body : List UInt8} {n d whi wlo : Nat}
    (hblen : body.length = whi - wlo)
    (hd : d = ((body.take n).takeWhile (· != asciiHyphen)).length)
    (hle : n ≤ whi - wlo) (hbounds : d ≤ n ∧ d ≠ n) :
    ((body.take n).takeWhile (· != asciiHyphen)).length ≠ (body.take n).length := by
  rw [List.length_take, hblen, Nat.min_eq_left hle, ← hd]
  omega

private theorem parseBanner_take_dash_ge {body : List UInt8} {n d whi wlo : Nat}
    (hblen : body.length = whi - wlo) (hle : n ≤ whi - wlo)
    (hd : d = ((body.take n).takeWhile (· != asciiHyphen)).length) (heq : d = n) :
    ((body.take n).takeWhile (· != asciiHyphen)).length = (body.take n).length := by
  rw [List.length_take, hblen, Nat.min_eq_left hle, ← hd]
  omega

private theorem parseBanner_has_comments {body : List UInt8} {sp blen : Nat}
    (hblen : blen = body.length) :
    decide (sp < blen) = decide (sp < body.length) := by
  rw [hblen]

private theorem parseBanner_range_eq_false {b : Bool} (h1 : (!b) = true) : b = false := by
  simpa using h1

mp prove parseBanner by
  mp_vcgen
  all_goals try exact fun _ h => Result.noConfusion h
  all_goals try simp only [h_findByte.2.2, Window.start_lo, Window.start_hi] at *
  all_goals try simp only [h_allInRange.2, Window.start_lo, Window.start_hi] at *
  all_goals try simp only [h_findByte_2.2.2, Window.start_lo, Window.start_hi] at *
  all_goals try simp only [h_allInRange_2.2, Window.start_lo, Window.start_hi] at *
  all_goals try simp only [parseBanner.Post, Codec.stripLineEnd.Pre, Codec.expectTag.Pre,
    Codec.findByte.Pre, Codec.allInRange.Pre, Codec.stripLineEnd.Post, Codec.expectTag.Post,
    Codec.findByte.Post, Codec.allInRange.Post, Window.len, Slice.len, Slice.toList_toVector,
    Nat.zero_add, Nat.add_zero, Nat.sub_zero, Scalar.toNat, Scalar.bound, id_eq, and_true,
    and_self, ↓reduceIte, sizeMax_eq, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at *
  all_goals try (
    fail_if_success show _ ∧ (_ → _)
    fail_if_success show (∀ _, _) ∧ _
    fail_if_success show _ → _
    first
      | (show Lean.Order.bot PUnit.unit
         exfalso
         try have := window_lo_hi_max w
         try simp only [Scalar.bound, Scalar.bound_usize, sizeMax_eq] at *
         omega)
      | exact trivial | exact take_reader_bounds_0 _ (by assumption) (by assumption) (by omega)
      | exact (fun r w ht hn => Codec.take_reader_bounds r w hn ht rfl rfl) _ _ (by assumption) (by omega)
      | (have := window_lo_hi_max w
         exact ⟨by omega, by omega, by omega, by omega⟩)
      | (have htb := take_reader_bounds_0 _ (by assumption) (by assumption) (by omega)
         exact ⟨by omega, by omega, by omega, by omega⟩)
      | exact window_add_bounds _ _ (by omega) | exact window_add_bounds_sub _ _ _ (by omega)
      | omega | grind (splits := 0) only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax_eq])
  case post.then => exact parseBanner_err_post (bannerSpec_gt_none (bannerMaxLen_gt (by omega)))
  case post.else.err => exact parseBanner_err_post (bannerSpec_strip_eq_none (bannerMaxLen_le (by omega)) ((congrArg (Parser.takeLine bannerMaxLen) (window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)).symm).trans (h_stripLineEnd.1.2 h_err)))
  case post.else.ok.err => exact parseBanner_err_post (bannerSpec_strip_none (bannerMaxLen_le (by omega)) ((congrArg (Parser.takeLine bannerMaxLen) (window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)).symm).trans (h_stripLineEnd.1.1 h_ok)) (h_expectTag.1.2 h_err) ⟨by simp [ssh20Prefix, *], window_rest_eq_pair ⟨by assumption, by assumption, by omega, by omega⟩⟩)
  all_goals
    have hpb := ParsedBannerBody.of_strip_tag ((congrArg (Parser.takeLine bannerMaxLen) (window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)).symm).trans (h_stripLineEnd.1.1 h_ok)) (h_expectTag.1.1 h_ok_2) ⟨bannerMaxLen_le (by omega), by simp [ssh20Prefix, *], window_rest_eq_pair ⟨by assumption, by assumption, by omega, by omega⟩⟩
    have hblen := hpb.rest_len
  case obligation.else.ok.ok.else.else.else.then.else | obligation.else.ok.ok.else.else.else.else =>
    exfalso
    have := parseBanner_obl_le hpb hblen
    try simp only [decide_eq_false_iff_not] at *
    omega
  all_goals
    have hsp := hpb.align_sp h_findByte.2 (window_rest_eq_pair ⟨by assumption, by assumption, by omega, by omega⟩)
    try (rw [Codec.window_rest_eq_of_eq _ _ rfl (by assumption), Codec.take_reader_sub _ _ (by assumption) (by assumption) (by omega)] at h_allInRange)
    try (have hdash := h_findByte_2.2
         rw [take_reader_sub_eq _ _ ⟨by assumption, by omega, by omega, by omega⟩] at hdash)
    try (rw [Codec.window_rest_eq_of_eq _ _ (by assumption) (by assumption), window_rest_advance_and (by assumption), Codec.take_reader_rem _ _ (by assumption), List.drop_drop] at h_allInRange_2)
  all_goals try exact parseBanner_err_post (by
    first
    | exact hpb.spec_none_zero hsp (by assumption)
    | exact hpb.spec_none_soft_range hsp (hpb.align_take_range (h_allInRange.symm.trans (parseBanner_range_eq_false h_then)) (window_rest_eq_pair ⟨by first | rfl | assumption, by assumption, by omega, by omega⟩))
    | exact hpb.spec_none_soft_dash hsp (parseBanner_take_dash_lt hblen (hpb.align_take_dash hdash (window_rest_eq_pair ⟨by first | rfl | assumption, by assumption, by omega, by omega⟩)) (by omega) ⟨by omega, by omega⟩)
    | exact hpb.spec_none_comment hsp (by omega) (hpb.align_drop_range (h_allInRange_2.symm.trans (parseBanner_range_eq_false h_then_2)) (window_rest_eq_pair ⟨by first | rfl | assumption, by assumption, by omega, by omega⟩)))
  all_goals
    have hr := hpb.align_take_range (h_allInRange.symm.trans (eq_true_of_not_bang_eq h_else_3)) (window_rest_eq_pair ⟨by first | rfl | assumption, by assumption, by omega, by omega⟩)
    have hd := hpb.align_take_dash hdash (window_rest_eq_pair ⟨by first | rfl | assumption, by assumption, by omega, by omega⟩)
    apply parseBanner_ok_post
    refine hpb.spec_ok_mk ⟨hsp, by omega, parseBanner_has_comments (by omega), hr, parseBanner_take_dash_ge hblen (by omega) hd (by omega), fun hlt => ?_⟩
    first | exact hpb.align_drop_range (h_allInRange_2.symm.trans (eq_true_of_not_bang_eq h_else_5)) (window_rest_eq_pair ⟨by first | rfl | assumption, by assumption, by omega, by omega⟩) | omega

private theorem slice_eq_vec_t {x : Slice UInt8} {n m : Nat} {v1 : Vector UInt8 n}
    {v2 : Vector UInt8 m} (h1 : x.toList = v1.toList) (h2 : v1.toList = v2.toList) :
    x.toList = v2.toList :=
  h1.trans h2

/-- Four-step sequential write trace witnessing `o.take l4 = p1 ++ p2 ++ p3 ++ p4`. This is a
mix of data and proof-only evidence. -/
private structure FourWriteTrace (o p1 p2 p3 p4 : List UInt8) (l4 : Nat) where
  /-- Initial buffer snapshot. -/
  a0 : List UInt8
  /-- Buffer after write 1. -/
  a1 : List UInt8
  /-- Reborrowed buffer before write 2. -/
  a1' : List UInt8
  /-- Buffer after write 2. -/
  a2 : List UInt8
  /-- Reborrowed buffer before write 3. -/
  a2' : List UInt8
  /-- Buffer after write 3. -/
  a3 : List UInt8
  /-- Reborrowed buffer before write 4. -/
  a3' : List UInt8
  /-- Buffer after write 4. -/
  a4 : List UInt8
  /-- Position before write 1. -/
  l0 : Nat
  /-- Position after write 1. -/
  l1 : Nat
  /-- Reborrowed position before write 2. -/
  l1' : Nat
  /-- Position after write 2. -/
  l2 : Nat
  /-- Reborrowed position before write 3. -/
  l2' : Nat
  /-- Position after write 3. -/
  l3 : Nat
  /-- Reborrowed position before write 4. -/
  l3' : Nat
  /-- Initial position is 0. -/
  hl0 : l0 = 0
  /-- First write appends `p1`. -/
  hw1 : a1.take l1 = a0.take l0 ++ p1
  /-- Position after write 1. -/
  hl1 : l1 = l0 + p1.length
  /-- First reborrow buffer equality. -/
  he1 : a1' = a1
  /-- First reborrow position equality. -/
  h1 : l1' = l1
  /-- Second write appends `p2`. -/
  hw2 : a2.take l2 = a1'.take l1' ++ p2
  /-- Position after write 2. -/
  hl2 : l2 = l1' + p2.length
  /-- Second reborrow buffer equality. -/
  he2 : a2' = a2
  /-- Second reborrow position equality. -/
  h2 : l2' = l2
  /-- Third write appends `p3`. -/
  hw3 : a3.take l3 = a2'.take l2' ++ p3
  /-- Position after write 3. -/
  hl3 : l3 = l2' + p3.length
  /-- Third reborrow buffer equality. -/
  he3 : a3' = a3
  /-- Third reborrow position equality. -/
  h3 : l3' = l3
  /-- Fourth write appends `p4`. -/
  hw4 : a4.take l4 = a3'.take l3' ++ p4
  /-- Position after write 4. -/
  hl4 : l4 = l3' + p4.length
  /-- Output buffer equals `a4`. -/
  ho : o = a4

private def FourWriteTrace.of {o p1 p2 p3 p4 a0 a1 a1' a2 a2' a3 a3' a4 : List UInt8}
    {l0 l1 l1' l2 l2' l3 l3' l4 : Nat}
    (hl0 : l0 = 0)
    (hw1 : a1.take l1 = a0.take l0 ++ p1) (hl1 : l1 = l0 + p1.length)
    (he1 : a1' = a1) (h1 : l1' = l1)
    (hw2 : a2.take l2 = a1'.take l1' ++ p2) (hl2 : l2 = l1' + p2.length)
    (he2 : a2' = a2) (h2 : l2' = l2)
    (hw3 : a3.take l3 = a2'.take l2' ++ p3) (hl3 : l3 = l2' + p3.length)
    (he3 : a3' = a3) (h3 : l3' = l3)
    (hw4 : a4.take l4 = a3'.take l3' ++ p4) (hl4 : l4 = l3' + p4.length)
    (ho : o = a4) : FourWriteTrace o p1 p2 p3 p4 l4 :=
  ⟨a0, a1, a1', a2, a2', a3, a3', a4, l0, l1, l1', l2, l2', l3, l3',
    hl0, hw1, hl1, he1, h1, hw2, hl2, he2, h2, hw3, hl3, he3, h3, hw4, hl4, ho⟩

private theorem take_of_four_writes {o p1 p2 p3 p4 : List UInt8} {l4 : Nat}
    (h : FourWriteTrace o p1 p2 p3 p4 l4) :
    o.take (p1.length + p2.length + p3.length + p4.length) = p1 ++ p2 ++ p3 ++ p4 := by
  have hlen : p1.length + p2.length + p3.length + p4.length = l4 := by
    rw [h.hl4, h.h3, h.hl3, h.h2, h.hl2, h.h1, h.hl1, h.hl0, Nat.zero_add]
  rw [h.ho, hlen, h.hw4, h.he3, h.h3, h.hw3, h.he2, h.h2, h.hw2, h.he1, h.h1, h.hw1, h.hl0]
  simp [List.append_assoc]

/-- Write trace witnessing `formatBanner` writes `ssh20Prefix ++ b ++ [13, 10]`. This is a mix of
data and proof-only evidence. -/
private structure BannerWriteTrace (o b : List UInt8) where
  /-- Prefix slice bytes written first. -/
  p : List UInt8
  /-- Body slice bytes written second. -/
  b' : List UInt8
  /-- Final cursor offset. -/
  l4 : Nat
  /-- Prefix matches `ssh20Prefix`. -/
  hp : p = ssh20Prefix
  /-- Body slice matches `b`. -/
  hb : b' = b
  /-- Underlying four-write trace. -/
  writes : FourWriteTrace o p b' [13] [10] l4

private theorem take_banner_of_writes {o b : List UInt8} (h : BannerWriteTrace o b) :
    o.take (10 + b.length) = ssh20Prefix ++ b ++ [13, 10] := by
  have h4 := take_of_four_writes h.writes
  have hplen : h.p.length = 8 := by
    rw [h.hp]
    rfl
  have hblen : h.b'.length = b.length := congrArg List.length h.hb
  have hlen :
      10 + b.length =
        h.p.length + h.b'.length + ([13] : List UInt8).length + ([10] : List UInt8).length := by
    simp only [hplen, hblen, List.length_singleton]
    omega
  exact (congrArg (fun n => o.take n) hlen).trans
    (h4.trans (by simp [h.hp, h.hb, List.append_assoc]))

/-- Write trace witnessing `encodePacket` writes length, padLen, payload, and padding. This is a
mix of data and proof-only evidence. -/
private structure PacketWriteTrace (o pay pad : List UInt8) where
  /-- Payload slice bytes written third. -/
  pay' : List UInt8
  /-- Padding slice bytes written fourth. -/
  pad' : List UInt8
  /-- Final cursor offset. -/
  l4 : Nat
  /-- Payload slice matches `pay`. -/
  hpay : pay' = pay
  /-- Padding slice matches `pad`. -/
  hpad : pad' = pad
  /-- Underlying four-write trace. -/
  writes :
    FourWriteTrace o (Parser.fmtBE 4 (1 + pay.length + pad.length))
      [pad.length.toUInt8] pay' pad' l4

private theorem take_packet_of_writes {o pay pad : List UInt8} (h : PacketWriteTrace o pay pad) :
    o.take (4 + (1 + pay.length + pad.length)) =
      Parser.fmtBE 4 (1 + pay.length + pad.length) ++
        Parser.fmtU8 pad.length.toUInt8 ++ pay ++ pad := by
  have h4 := take_of_four_writes h.writes
  have hpayLen : h.pay'.length = pay.length := congrArg List.length h.hpay
  have hpadLen : h.pad'.length = pad.length := congrArg List.length h.hpad
  have hlen :
      4 + (1 + pay.length + pad.length) =
        (Parser.fmtBE 4 (1 + pay.length + pad.length)).length +
          [pad.length.toUInt8].length + h.pay'.length + h.pad'.length := by
    simp only [Parser.length_fmtBE, List.length_singleton, hpayLen, hpadLen]
    omega
  rw [hlen, h4, h.hpay, h.hpad]
  simp [Parser.fmtU8, List.append_assoc]

private theorem banner_obl_false {body : Slice UInt8}
    (hpre : ∃ b : BannerSpec, b.Wf ∧ body.toList = bannerBodyBytes b)
    (h : ¬(id 10 + id body.toList.length < 4294967295 + 1)) : False := by
  obtain ⟨b, hwf, hbody⟩ := hpre
  have hb := encodeBannerSpec_bounds hwf
  have hbl := congrArg List.length hbody
  simp only [encodeBannerSpec, ssh20Prefix, bannerMaxLen, List.length_append, List.length_cons,
    List.length_nil] at hb
  simp only [id_eq] at h
  omega

-- Format `body` into `out` as `SSH-2.0-<body>\r\n`,
-- returning the written length or `err` if `out` is too small.
set_option mp.autoProve false in
public mp def atomic formatBanner (body : &[UInt8]) (out : &mut [UInt8]) requires
  ∃ b : BannerSpec, b.Wf ∧ body.toList = bannerBodyBytes b ensures
  (∀ n,
      result = ok n →
        n ≤ bannerMaxLen ∧
          ∃ b : BannerSpec,
            b.Wf ∧ body.toList = bannerBodyBytes b ∧ out'.toList.take n = encodeBannerSpec b) ∧
    (result = err () → out.len < bannerFrameOverhead + body.len) :
  Result Unit usize := do
  let total := bannerFrameOverhead + body.len
  if out.len < total then
    return err ()
  let mut w := out.writer
  Codec.writeBytes (&mut w) (&"SSH-2.0-")
  Codec.writeBytes (&mut w) body
  Codec.writeU8 (&mut w) '\r'
  Codec.writeU8 (&mut w) '\n'
  return ok total

mp prove formatBanner by
  mp_vcgen
  all_goals
    try simp only [formatBanner.Pre, Codec.writeBytes.Pre, Codec.writeBytes.Post, Codec.writeU8.Pre,
      Codec.writeU8.Post, Window.pos, Window.end, Slice.len, Slice.toList_toVector,
      Slice.toList_ofVector, Vector.length_toList, Scalar.toNat, Scalar.bound, Nat.zero_add,
      Nat.add_zero, Nat.sub_zero, sizeMax_eq, Nat.le_refl, Nat.zero_le, true_and, and_self,
      ↓reduceIte, decide_eq_true_eq] at *
  all_goals
    try (
      fail_if_success show formatBanner.Post body out _ _
      fail_if_success show _ ∧ (_ → _)
      fail_if_success show (∀ _, _) ∧ _
      fail_if_success show _ → _
      fail_if_success show Lean.Order.bot _
      first
      | exact trivial
      | omega
      | grind (splits := 0) only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax_eq])
  case obligation =>
    exfalso
    exact banner_obl_false h_pre (by assumption)
  all_goals
    try (
      show Lean.Order.bot PUnit.unit
      exfalso
      first
      | exact absurd trivial (by assumption)
      | omega)
  case post.then =>
    exact ⟨⟨(fun _ h => nomatch h), fun _ => by omega⟩, fun _ _ => rfl⟩
  case post.else =>
    obtain ⟨b, hwf, hbody⟩ := h_pre
    have hb := encodeBannerSpec_bounds hwf
    have hbl := congrArg List.length hbody
    simp only [encodeBannerSpec, ssh20Prefix, bannerMaxLen, List.length_append, List.length_cons,
      List.length_nil] at hb
    refine ⟨⟨fun n hn => ?_, (fun h => nomatch h)⟩, fun _ h => nomatch h⟩
    cases hn
    refine ⟨by omega, b, hwf, hbody, ?_⟩
    have ⟨⟨hw1, hl1, _⟩, _⟩ := h_writeBytes
    have ⟨⟨hw2, hl2, _⟩, _⟩ := h_writeBytes_2
    have ⟨⟨hw3, hl3, _⟩, _⟩ := h_writeU8
    have ⟨⟨hw4, hl4, _⟩, _⟩ := h_writeU8_2
    simp only [written] at hw1 hw2 hw3 hw4 hl1 hl2 hl3 hl4
    rw [encodeBannerSpec, ← hbody]
    exact take_banner_of_writes
      ⟨_, _, _, by assumption, by assumption,
        FourWriteTrace.of (by omega) hw1 hl1
          (slice_eq_vec_t (by assumption) (by assumption)) (by omega)
          hw2 hl2 (slice_eq_vec_t (by assumption) (by assumption)) (by omega)
          hw3 hl3 (slice_eq_vec_t (by assumption) (by assumption)) (by omega)
          hw4 hl4 (by assumption)⟩

/-! ## Binary packet codec implementations -/

-- Compute the minimum RFC 4253 padding length (at least 4)
-- for `payloadLen` bytes so the packet aligns to 8 bytes.
set_option mp.autoProve false in
public mp def minPadForLen (payloadLen : usize) requires payloadLen ≤ maxPayloadLen ensures
  result = minPadFor payloadLen : usize := maxMinPaddingLen - payloadLen % packetBlockSize

mp prove minPadForLen by
  intro payloadLen
  vcgen [minPadForLen]
  all_goals
    have := Nat.mod_lt payloadLen (by decide : 0 < 8)
    simp_all [minPadForLen.Pre, minPadForLen.Post, minPadFor, Scalar.toNat]
    try omega

-- Encode an RFC 4253 binary packet into `out`, writing header, payload, and padding atomically.
set_option mp.autoProve false in
public mp def atomic encodePacket (payload : &[UInt8]) (padding : &[UInt8])
  (out : &mut [UInt8]) ensures
  (∀ n,
      result = ok n →
        n = 5 + payload.len + padding.len ∧
          minPacketLen ≤ n ∧
          n ≤ maxPacketLen ∧
          n % packetBlockSize = 0 ∧
          PacketSpec.Wf ⟨payload.toList, padding.toList⟩ ∧
          out'.toList.take n = encodePacketSpec ⟨payload.toList, padding.toList⟩) ∧
    (result = err () →
      ¬PacketSpec.Wf ⟨payload.toList, padding.toList⟩ ∨ out.len < 5 + payload.len + padding.len) :
  Result Unit usize := do
  if padding.len < minPaddingLen then
    return err ()
  if padding.len > maxPaddingLen then
    return err ()
  if payload.len > maxPacketLen then
    return err ()
  let packetLen := 1 + payload.len + padding.len
  let totalLen := 4 + packetLen
  if totalLen < minPacketLen then
    return err ()
  if totalLen > maxPacketLen then
    return err ()
  if totalLen % packetBlockSize != 0 then
    return err ()
  if out.len < totalLen then
    return err ()
  let mut w := out.writer
  Codec.writeBE4 (&mut w) packetLen.toUInt64
  Codec.writeU8 (&mut w) padding.len.toUInt8
  Codec.writeBytes (&mut w) payload
  Codec.writeBytes (&mut w) padding
  return ok totalLen

mp prove encodePacket by
  mp_vcgen
  all_goals
    try simp only [Codec.writeBE4.Pre, Codec.writeBE4.Post, Codec.writeU8.Pre, Codec.writeU8.Post,
      Codec.writeBytes.Pre, Codec.writeBytes.Post, Window.pos, Window.end, Slice.len,
      Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList, Scalar.toNat,
      Scalar.bound, id_eq, bne_iff_ne, Nat.zero_add, Nat.add_zero, Nat.sub_zero,
      UInt64.toNat_ofNat', sizeMax_eq, Nat.le_refl, Nat.zero_le, true_and, and_self, ↓reduceIte,
      decide_eq_true_eq] at *
  all_goals
    try (
      fail_if_success show encodePacket.Post payload padding out _ _
      fail_if_success show (∀ _, _) ∧ _
      fail_if_success show _ → _
      fail_if_success show Lean.Order.bot _
      first
      | exact trivial
      | omega
      | grind (splits := 0) only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax_eq])
  all_goals
    try (
      show Lean.Order.bot PUnit.unit
      exfalso
      first
      | exact absurd trivial (by assumption)
      | omega)
  case post.else.else.else.else.else.else.else =>
    refine ⟨fun n hn => ?_, fun h => nomatch h⟩
    cases hn
    have hwf : PacketSpec.Wf ⟨payload.toList, padding.toList⟩ := by
      simp only [PacketSpec.Wf, minPaddingLen, maxPaddingLen, minPacketLen, maxPacketLen,
        packetBlockSize]
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    refine ⟨by omega, by omega, by omega, by omega, hwf, ?_⟩
    have ⟨⟨hw1, hl1, _⟩, _⟩ := h_writeBE4
    have ⟨⟨hw2, hl2, _⟩, _⟩ := h_writeU8
    have ⟨⟨hw3, hl3, _⟩, _⟩ := h_writeBytes
    have ⟨⟨hw4, hl4, _⟩, _⟩ := h_writeBytes_2
    simp only [written,
      Nat.mod_eq_of_lt (by omega : 1 + payload.toList.length + padding.toList.length < 2 ^ 64),
      UInt8.ofNat_toNat] at hw1 hw2 hw3 hw4
    rw [encodePacketSpec]
    exact take_packet_of_writes
      ⟨_, _, _, by assumption, by assumption,
        FourWriteTrace.of (by omega) hw1 (by simpa [Parser.length_fmtBE] using hl1)
          (slice_eq_vec_t (by assumption) (by assumption)) (by omega)
          hw2 hl2 (slice_eq_vec_t (by assumption) (by assumption)) (by omega)
          hw3 hl3 (slice_eq_vec_t (by assumption) (by assumption)) (by omega)
          hw4 hl4 (by assumption)⟩
  case post.else.else.else.else.else.else.then =>
    exact ⟨(fun _ h => nomatch h), fun _ => Or.inr (by omega)⟩
  all_goals
    exact ⟨(fun _ h => nomatch h), fun _ => Or.inl (by
      simp only [PacketSpec.Wf, minPaddingLen, maxPaddingLen, minPacketLen, maxPacketLen,
        packetBlockSize]
      omega)⟩

private theorem packetWireSpec_of_parts {wire body : List UInt8} {pktLen : Nat} {padByte : UInt8}
    (hb :
      minPacketLen ≤ wire.length ∧ wire.length ≤ maxPacketLen ∧ wire.length % packetBlockSize = 0)
    (hbe4 : Parser.be4 wire = some (pktLen, padByte :: body)) :
    packetWireSpec wire =
      if
          minPacketBodyLen ≤ pktLen ∧
            4 + pktLen = wire.length ∧
            minPaddingLen ≤ padByte.toNat ∧ 1 + padByte.toNat ≤ pktLen then
        some ⟨body.take (pktLen - 1 - padByte.toNat), body.drop (pktLen - 1 - padByte.toNat)⟩
      else none := by
  have hbodyLen : body.length = wire.length - 5 := by
    have h := congrArg List.length ((Parser.be4_eq_some _ _ _).mp hbe4).2.2
    rw [List.length_drop, List.length_cons] at h
    omega
  rw [packetWireSpec, ite_eq_left hb, hbe4]
  dsimp only
  rw [Parser.u8_cons]
  dsimp only
  split
  · rename_i hcond
    rw [Parser.take, ite_eq_left (by omega)]
  · rfl

private theorem packetWireSpec_of_be4_u8_none {wire mid1 mid2 : List UInt8} {pktLen : Nat}
    (hb :
      minPacketLen ≤ wire.length ∧ wire.length ≤ maxPacketLen ∧ wire.length % packetBlockSize = 0)
    (hbe4 : Parser.be4 wire = some (pktLen, mid1)) (hu8 : Parser.u8 mid2 = none)
    (hmid : mid1 = mid2) :
    packetWireSpec wire = none := by
  subst hmid
  rw [packetWireSpec, ite_eq_left hb, hbe4]
  dsimp only
  rw [hu8]

private theorem take_eq_of_rest_eq {a b c d : List UInt8} {n : Nat}
    (hab : a = b) (hcopy : b.take n = c) (hrest : c = d) : a.take n = d := by
  rw [hab, hcopy, hrest]

-- Validate and decode an RFC 4253 binary packet from `wire` into `payloadOut`.
set_option mp.autoProve false in
public mp def atomic decodePacket (wire : &[UInt8]) (payloadOut : &mut [UInt8]) ensures
  (∀ n,
      result = ok n →
        ∃ p,
          packetWireSpec wire.toList = some p ∧
            n = p.payload.length ∧ n ≤ payloadOut.len ∧ payloadOut'.toList.take n = p.payload) ∧
    (result = err () →
      packetWireSpec wire.toList = none ∨
        ∃ p, packetWireSpec wire.toList = some p ∧ payloadOut.len < p.payload.length) :
  Result Unit usize := do
  if wire.len < minPacketLen then
    return err ()
  if wire.len > maxPacketLen then
    return err ()
  if wire.len % packetBlockSize != 0 then
    return err ()
  let mut r := wire.reader
  let packetLen64 := try? Codec.readBE4 (&mut r)
  let packetLen := packetLen64.toUsize
  let padByte := try? Codec.readU8 (&mut r)
  let padLen := padByte.toUsize
  if packetLen < minPacketBodyLen then
    return err ()
  if packetLen != wire.len - 4 then
    return err ()
  if padLen < minPaddingLen then
    return err ()
  if 1 + padLen > packetLen then
    return err ()
  let payloadLen := packetLen - 1 - padLen
  if payloadOut.len < payloadLen then
    return err ()
  let mut payReader := r.takeReader payloadLen
  let n := try? Codec.copyToSlice (&mut payReader) (&mut payloadOut)
  return ok n

/-- Parsed packet header after `Codec.readBE4` and `Codec.readU8` succeed on `wire`.
This is proof-only evidence. -/
private structure DecodedPktHdr (wire : List UInt8) (pktLen : Nat) (padByte : UInt8)
    (body : List UInt8) : Prop where
  /-- Wire length meets RFC 4253 minimum, maximum, and block-alignment bounds. -/
  wireOk : minPacketLen ≤ wire.length ∧ wire.length ≤ maxPacketLen ∧
    wire.length % packetBlockSize = 0
  /-- Big-endian length and padding byte parse from `wire`, leaving `body`. -/
  parsed : Parser.be4 wire = some (pktLen, padByte :: body)

private theorem DecodedPktHdr.body_len {wire body : List UInt8} {pktLen : Nat} {padByte : UInt8}
    (h : DecodedPktHdr wire pktLen padByte body) :
    body.length = wire.length - 5 := by
  have hdrop := congrArg List.length ((Parser.be4_eq_some _ _ _).mp h.parsed).2.2
  rw [List.length_drop, List.length_cons] at hdrop
  omega

private theorem DecodedPktHdr.spec_none {wire body : List UInt8} {pktLen : Nat} {padByte : UInt8}
    (h : DecodedPktHdr wire pktLen padByte body)
    (hbad : ¬(minPacketBodyLen ≤ pktLen ∧ 4 + pktLen = wire.length ∧
      minPaddingLen ≤ padByte.toNat ∧ 1 + padByte.toNat ≤ pktLen)) :
    packetWireSpec wire = none := by
  rw [packetWireSpec_of_parts h.wireOk h.parsed, ite_eq_right hbad]

private theorem DecodedPktHdr.spec_valid {wire body : List UInt8} {pktLen : Nat} {padByte : UInt8}
    (h : DecodedPktHdr wire pktLen padByte body)
    (hcond : minPacketBodyLen ≤ pktLen ∧ 4 + pktLen = wire.length ∧
      minPaddingLen ≤ padByte.toNat ∧ 1 + padByte.toNat ≤ pktLen) :
    packetWireSpec wire =
      some ⟨body.take (pktLen - 1 - padByte.toNat), body.drop (pktLen - 1 - padByte.toNat)⟩ ∧
      (body.take (pktLen - 1 - padByte.toNat)).length = pktLen - 1 - padByte.toNat := by
  have hbl := h.body_len
  refine ⟨?_, ?_⟩
  · rw [packetWireSpec_of_parts h.wireOk h.parsed, ite_eq_left hcond]
  · rw [List.length_take, Nat.min_eq_left (by omega)]

private theorem DecodedPktHdr.of_reads {wire mid1 mid2 body : List UInt8} {pktLen : Nat}
    {padByte : UInt8}
    (hbe4 : Parser.be4 wire = some (pktLen, mid1))
    (hu8 : Parser.u8 mid2 = some (padByte, body))
    (hctx : (minPacketLen ≤ wire.length ∧ wire.length ≤ maxPacketLen ∧
      wire.length % packetBlockSize = 0) ∧ mid1 = mid2) :
    DecodedPktHdr wire pktLen padByte body := by
  have ⟨hwire, hmid⟩ := hctx
  subst hmid
  rw [(Parser.u8_eq_some _ _ _).mp hu8] at hbe4
  exact ⟨hwire, hbe4⟩

private theorem packetWireSpec_none_of_bad_len {wire : List UInt8}
    (h : ¬(minPacketLen ≤ wire.length ∧ wire.length ≤ maxPacketLen ∧
      wire.length % packetBlockSize = 0)) :
    packetWireSpec wire = none := by
  rw [packetWireSpec, ite_eq_right h]

private theorem u64_lt_2_32_toNat {u : UInt64} (h : u < (2 ^ 32 : UInt64)) :
    u.toNat < 4294967296 := by
  have hlt := UInt64.lt_iff_toNat_lt.mp h
  rw [show (2 ^ 32 : UInt64).toNat = 4294967296 from by decide] at hlt
  exact hlt

/-- Unfolded postcondition of `decodePacket` paired with the atomic error-preservation clause. -/
private abbrev DecodePacketUnfolded (wire payloadOut : Slice UInt8) (res : Result Unit Nat)
    (out : Vector UInt8 payloadOut.toList.length) (errClause : Prop) : Prop :=
  ((∀ n, res = ok n →
        ∃ p,
          packetWireSpec wire.toList = some p ∧
            n = p.payload.length ∧ n ≤ payloadOut.toList.length ∧
              out.toList.take n = p.payload) ∧
      (res = err () →
        packetWireSpec wire.toList = none ∨
          ∃ p, packetWireSpec wire.toList = some p ∧ payloadOut.toList.length < p.payload.length)) ∧
    errClause

/-- Unfolded postcondition of `decodePacket` when `result = err e`. -/
private abbrev DecodePacketErrUnfolded (wire payloadOut : Slice UInt8) (e : Unit)
    (P Q : Prop) : Prop :=
  ((∀ n, (err e : Result Unit Nat) = ok n →
        ∃ p,
          packetWireSpec wire.toList = some p ∧
            n = p.payload.length ∧ n ≤ payloadOut.toList.length ∧
              payloadOut.toList.take n = p.payload) ∧
      (P →
        packetWireSpec wire.toList = none ∨
          ∃ p, packetWireSpec wire.toList = some p ∧ payloadOut.toList.length < p.payload.length)) ∧
    (∀ _ : Unit, Q → True)

private theorem decodePacket_err_none {wire payloadOut : Slice UInt8} {e : Unit} {P Q : Prop}
    (h : packetWireSpec wire.toList = none) :
    DecodePacketErrUnfolded wire payloadOut e P Q :=
  ⟨⟨(fun _ hc => nomatch hc), fun _ => Or.inl h⟩, fun _ _ => trivial⟩

private theorem decodePacket_err_short {wire payloadOut : Slice UInt8} {e : Unit} {P Q : Prop}
    {p : PacketSpec} (hspec : packetWireSpec wire.toList = some p)
    (hlt : payloadOut.toList.length < p.payload.length) :
    DecodePacketErrUnfolded wire payloadOut e P Q :=
  ⟨⟨(fun _ hc => nomatch hc), fun _ => Or.inr ⟨p, hspec, hlt⟩⟩, fun _ _ => trivial⟩

private theorem decodePacket_be4_none {wire : List UInt8}
    (hb : minPacketLen ≤ wire.length ∧ wire.length ≤ maxPacketLen ∧
      wire.length % packetBlockSize = 0) (hnone : Parser.be4 wire = none) :
    packetWireSpec wire = none := by
  rw [packetWireSpec, ite_eq_left hb, hnone]

/-- Validated RFC 4253 binary packet wire-length bounds. This is proof-only evidence. -/
private structure WireLenOk (n : Nat) : Prop where
  /-- Wire length meets `minPacketLen`. -/
  minLe : minPacketLen ≤ n
  /-- Wire length fits within `maxPacketLen`. -/
  leMax : n ≤ maxPacketLen
  /-- Wire length is a multiple of `packetBlockSize`. -/
  aligned : n % packetBlockSize = 0

/-- Validated RFC 4253 packet header bounds (`packet_length` and `padding_length`). This is
proof-only evidence. -/
private structure PktHdrOk (pktLen wlen pad : Nat) : Prop where
  /-- Body length meets `minPacketBodyLen`. -/
  bodyMin : minPacketBodyLen ≤ pktLen
  /-- Outer wire length equals `4 + pktLen`. -/
  totalEq : 4 + pktLen = wlen
  /-- Padding length meets `minPaddingLen`. -/
  padMin : minPaddingLen ≤ pad
  /-- Padding plus length byte fits inside `pktLen`. -/
  padFits : 1 + pad ≤ pktLen

private theorem WireLenOk.of_nat {n : Nat} (h1 : 16 ≤ n) (h2 : n ≤ 35000) (h3 : n % 8 = 0) :
    WireLenOk n :=
  ⟨h1, h2, h3⟩

private theorem PktHdrOk.of_nat {pktLen wlen pad : Nat}
    (h1 : 12 ≤ pktLen ∧ 4 + pktLen = wlen) (h2 : 4 ≤ pad ∧ 1 + pad ≤ pktLen) :
    PktHdrOk pktLen wlen pad :=
  ⟨h1.1, h1.2, h2.1, h2.2⟩

private theorem decodePacket_be4_none_ok {wire : List UInt8} (hb : WireLenOk wire.length)
    (hnone : Parser.be4 wire = none) : packetWireSpec wire = none :=
  decodePacket_be4_none ⟨hb.minLe, hb.leMax, hb.aligned⟩ hnone

private theorem decodePacket_be4_u8_none_ok {wire mid1 mid2 : List UInt8} {pktLen : Nat}
    (hb : WireLenOk wire.length) (hbe4 : Parser.be4 wire = some (pktLen, mid1))
    (hu8 : Parser.u8 mid2 = none) (hmid : mid1 = mid2) : packetWireSpec wire = none :=
  packetWireSpec_of_be4_u8_none ⟨hb.minLe, hb.leMax, hb.aligned⟩ hbe4 hu8 hmid

private theorem DecodedPktHdr.of_reads_ok {wire mid1 mid2 body : List UInt8} {pktLen : Nat}
    {padByte : UInt8} (hbe4 : Parser.be4 wire = some (pktLen, mid1))
    (hu8 : Parser.u8 mid2 = some (padByte, body)) (hctx : WireLenOk wire.length ∧ mid1 = mid2) :
    DecodedPktHdr wire pktLen padByte body :=
  DecodedPktHdr.of_reads hbe4 hu8 ⟨⟨hctx.1.minLe, hctx.1.leMax, hctx.1.aligned⟩, hctx.2⟩

private theorem DecodedPktHdr.spec_valid_ok {wire body : List UInt8} {pktLen : Nat} {padByte : UInt8}
    (h : DecodedPktHdr wire pktLen padByte body) (hc : PktHdrOk pktLen wire.length padByte.toNat) :
    packetWireSpec wire =
      some ⟨body.take (pktLen - 1 - padByte.toNat), body.drop (pktLen - 1 - padByte.toNat)⟩ ∧
      (body.take (pktLen - 1 - padByte.toNat)).length = pktLen - 1 - padByte.toNat :=
  h.spec_valid ⟨hc.bodyMin, hc.totalEq, hc.padMin, hc.padFits⟩

private theorem wire_len_bad {n : Nat} (h : ¬(16 ≤ n ∧ n ≤ 35000 ∧ n % 8 = 0)) :
    ¬(minPacketLen ≤ n ∧ n ≤ maxPacketLen ∧ n % packetBlockSize = 0) := h

private theorem pkt_hdr_bad {pktLen wlen pad : Nat}
    (h : ¬(12 ≤ pktLen ∧ 4 + pktLen = wlen ∧ 4 ≤ pad ∧ 1 + pad ≤ pktLen)) :
    ¬(minPacketBodyLen ≤ pktLen ∧ 4 + pktLen = wlen ∧ minPaddingLen ≤ pad ∧ 1 + pad ≤ pktLen) := h

/-- Bundled success evidence for closing `decodePacket.Post`. This is proof-only evidence. -/
private structure DecodePacketOkGoal (wire payloadOut : Slice UInt8)
    (payloadOut' : Vector UInt8 payloadOut.toList.length) (n : Nat) (p : PacketSpec) : Prop where
  /-- Wire spec matches `p`. -/
  hspec : packetWireSpec wire.toList = some p
  /-- Returned byte count matches payload length. -/
  hn : n = p.payload.length
  /-- Returned byte count fits in `payloadOut`. -/
  hle : n ≤ payloadOut.toList.length
  /-- Output slice prefix matches payload bytes. -/
  htake : payloadOut'.toList.take n = p.payload

private theorem DecodePacketOkGoal.to_post {wire payloadOut : Slice UInt8}
    {payloadOut' : Vector UInt8 payloadOut.toList.length} {n : Nat} {p : PacketSpec}
    (g : DecodePacketOkGoal wire payloadOut payloadOut' n p) :
    DecodePacketUnfolded wire payloadOut (ok n) payloadOut'
      (∀ v : Unit, (ok n : Result Unit Nat) = err v → payloadOut' = payloadOut.toVector) := by
  refine ⟨⟨fun m hm => ?_, (fun hc => nomatch hc)⟩, fun _ hc => nomatch hc⟩
  cases hm
  exact ⟨p, g.hspec, g.hn, g.hle, g.htake⟩

private theorem decode_lt_of_len {a b c : Nat} (hlen : b = c) (hlt : a < c) : a < b := by
  omega

private theorem decode_eq_of_len {a b c : Nat} (hlen : b = c) (heq : a = c) : a = b := by
  omega

private theorem decodePacket_be4_u32_false {u : UInt64} (h1 : u < (2 ^ 32 : UInt64))
    (h2 : ¬u.toNat ≤ 4294967295) : False :=
  have := u64_lt_2_32_toNat h1
  by omega

mp prove decodePacket by
  mp_vcgen
  all_goals try exact fun _ h => Result.noConfusion h
  all_goals try simp only [decodePacket.Post, Codec.readBE4.Pre, Codec.readU8.Pre,
    Codec.copyToSlice.Pre, Codec.readBE4.Post, Codec.readU8.Post, Codec.copyToSlice.Post,
    Slice.len, Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList,
    Window.rest_length_of_slice, Scalar.toNat, id_eq, bne_iff_ne, Nat.zero_add, Nat.add_zero,
    Nat.sub_zero, sizeMax_eq, and_self, ↓reduceIte, decide_eq_true_eq] at *
  all_goals try (
    fail_if_success show _ ∧ (_ → _)
    fail_if_success show (∀ _, _) ∧ _
    fail_if_success show _ → _
    fail_if_success show Lean.Order.bot _
    first
      | exact trivial | exact absurd u8_add_one_lt_bound (by assumption)
      | exact (fun r w ht hn => Codec.take_reader_bounds r w hn ht rfl rfl) _ _ (by assumption) (by omega)
      | exact window_add_bounds _ _ (by omega) | exact window_add_bounds_sub _ _ _ (by omega)
      | omega | grind (splits := 0) only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax_eq])
  all_goals try (
    show Lean.Order.bot PUnit.unit
    exfalso
    first | omega | exact absurd u8_add_one_lt_bound (by assumption))
  all_goals try exact decodePacket_err_none (packetWireSpec_none_of_bad_len (wire_len_bad (by omega)))
  case obligation.else.else.else.ok => exact False.elim (decodePacket_be4_u32_false (h_readBE4.1.1 _ h_ok).2 (by assumption))
  case post.else.else.else.err =>
    have hnone := h_readBE4.1.2 h_err
    rw [window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)] at hnone
    exact decodePacket_err_none (decodePacket_be4_none_ok (WireLenOk.of_nat (by omega) (by omega) (by omega)) hnone)
  case post.else.else.else.ok.err =>
    have hbe4 := (h_readBE4.1.1 _ h_ok).1
    rw [window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)] at hbe4
    exact decodePacket_err_none (decodePacket_be4_u8_none_ok (WireLenOk.of_nat (by omega) (by omega) (by omega)) hbe4 (h_readU8.1.2 h_err) (window_rest_eq_pair ⟨by assumption, by assumption, by omega, by omega⟩))
  all_goals
    have hbe4 := (h_readBE4.1.1 _ h_ok).1
    have hu8 := h_readU8.1.1 _ h_ok_2
    rw [window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)] at hbe4
    have hblen := be4_u8_body_len hbe4 hu8 (window_rest_eq_pair ⟨by assumption, by assumption, by omega, by omega⟩)
    have hb2eq := body_win_sub hblen
    try first
      | (have := window_lo_hi_max w
         simp only [Scalar.bound, sizeMax_eq] at *
         first | exact ⟨by omega, by omega, by omega, by omega⟩ | exact False.elim (by omega))
      | exact take_reader_bounds_0 _ (by assumption) (by assumption) (by omega)
      | exact window_in_sub_bounds ⟨And.left (by assumption), And.right (by assumption), And.left (by assumption), And.right (by assumption), by omega⟩
  all_goals
    have hdh := DecodedPktHdr.of_reads_ok hbe4 hu8 ⟨WireLenOk.of_nat (by omega) (by omega) (by omega), window_rest_eq_pair ⟨by assumption, by assumption, by omega, by omega⟩⟩
    try exact decodePacket_err_none (hdh.spec_none (pkt_hdr_bad (by omega)))
  all_goals have ⟨hspec, hplen⟩ := hdh.spec_valid_ok (PktHdrOk.of_nat ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
  case post.else.else.else.ok.ok.else.else.else.else.then => exact decodePacket_err_short hspec (decode_lt_of_len hplen (by omega))
  case post.else.else.else.ok.ok.else.else.else.else.else.err =>
    have hcp := h_copyToSlice.1.2 h_err
    have hpLen := congrArg List.length (by assumption : _ = payloadOut.toList)
    exact ⟨⟨(fun _ h => nomatch h), fun _ => Or.inr ⟨_, hspec, decode_lt_of_len hplen (by omega)⟩⟩, fun _ _ => vec_eq_toVector (by assumption) (h_copyToSlice.2 _ h_err).2 (by assumption)⟩
  case post.else.else.else.ok.ok.else.else.else.else.else.ok =>
    have ⟨hnEq, hnLe, hout, _⟩ := h_copyToSlice.1.1 _ h_ok_3
    rw [take_reader_sub_eq _ _ ⟨by assumption, by omega, by omega, by omega⟩] at hout
    have hpLen := congrArg List.length (by assumption : _ = payloadOut.toList)
    exact DecodePacketOkGoal.to_post ⟨hspec, decode_eq_of_len hplen (by omega), by omega, take_eq_of_rest_eq (by assumption) hout (congrArg (List.take _) (window_rest_eq_pair ⟨by first | rfl | assumption, by first | rfl | assumption, by omega, by omega⟩))⟩

/-- Decoding the slice produced by `encodePacket` recovers `payload` and its byte length.
Combines `encodePacket.Post`, `packetWireSpec_encodePacketSpec`, and `decodePacket.Post`. -/
public theorem encodePacket_decodePacket {payload padding out wire payloadOut out' payloadOut' n m}
    (henc : encodePacket.Post payload padding out (ok n) out')
    (hwire : wire.toList = out'.toList.take n)
    (hdec : decodePacket.Post wire payloadOut (ok m) payloadOut') :
    m = payload.toList.length ∧ payloadOut'.toList.take m = payload.toList := by
  obtain ⟨_, _, h1⟩ := henc.1.1 n rfl
  obtain ⟨_, _, h2⟩ := h1
  obtain ⟨hwf, htake⟩ := h2
  obtain ⟨p, hp, hdecRest⟩ := hdec.1.1 m rfl
  obtain ⟨hmEq, _, hout⟩ := hdecRest
  have hspec : packetWireSpec wire.toList = some ⟨payload.toList, padding.toList⟩ := by
    rw [hwire, htake]
    exact packetWireSpec_encodePacketSpec hwf
  rw [hspec, Option.some.injEq] at hp
  cases hp
  exact ⟨hmEq, hout⟩

/-! ## Transport state machine implementations -/

set_option mp.autoProve false in
private mp def isGenericByte (b : UInt8) ensures result = isGenericTransport b : Bool := do
  if b == sshMsgIgnore then
    return true
  if b == sshMsgUnimplemented then
    return true
  if b == sshMsgDebug then
    return true
  return false

mp prove isGenericByte by
  mp_vcgen
  all_goals
    simp_all [isGenericByte.Post, isGenericTransport, sshMsgIgnore, sshMsgUnimplemented,
      sshMsgDebug, beq_iff_eq, ← UInt8.toNat_inj]

set_option mp.autoProve false in
private mp def isAuthBodyByte (b : UInt8) ensures
  result = (isUserauthMsg b || isGenericTransport b) : Bool := do
  if isGenericByte b then
    return true
  if b == sshMsgServiceAccept then
    return true
  if b == sshMsgUserauthRequest then
    return true
  if b == sshMsgUserauthFailure then
    return true
  if b == sshMsgUserauthBanner then
    return true
  if sshMsgUserauthMethodMin ≤ b then
    if b ≤ sshMsgUserauthMethodMax then
      return true
  return false

mp prove isAuthBodyByte by
  mp_vcgen
  all_goals
    simp_all [isAuthBodyByte.Post, isGenericByte.Pre, isGenericByte.Post, isUserauthMsg,
      isGenericTransport, sshMsgServiceAccept, sshMsgUserauthRequest, sshMsgUserauthFailure,
      sshMsgUserauthBanner, sshMsgUserauthMethodMin, sshMsgUserauthMethodMax,
      sshMsgIgnore, sshMsgUnimplemented, sshMsgDebug,
      beq_iff_eq, ← UInt8.toNat_inj, UInt8.le_iff_toNat_le]
    try omega

-- Advance the SSH transport protocol state machine by one banner or packet message type.
set_option mp.autoProve false in
public mp def stepTransport (state : TransportState) (isBanner : Bool) (msgType : UInt8) ensures
  result =
    match transportStepSpec state (if isBanner then .banner else .packet msgType.toUInt8) with
    | some next => ok next
    | none => err () :
  Result Unit TransportState := do
  if isBanner then
    match state with
    | .init =>
      return ok TransportState.bannerSent
    | _ =>
      return err ()
  match state with
  | .init =>
    return err ()
  | .bannerSent =>
    if msgType == msgKexInit then
      return ok TransportState.kexInit
    else
      return err ()
  | .kexInit =>
    if sshMsgKexMethodMin ≤ msgType then
      if msgType ≤ sshMsgKexMethodMax then
        return ok TransportState.kexExchange
    return err ()
  | .kexExchange =>
    if sshMsgKexMethodMin ≤ msgType then
      if msgType ≤ sshMsgKexMethodMax then
        return ok TransportState.kexExchange
    if msgType == msgNewKeys then
      return ok TransportState.newKeys
    return err ()
  | .newKeys =>
    if msgType == sshMsgServiceRequest then
      return ok TransportState.userAuth
    if msgType == sshMsgServiceAccept then
      return ok TransportState.userAuth
    if isGenericByte msgType then
      return ok TransportState.newKeys
    return err ()
  | .userAuth =>
    if msgType == msgUserauthSuccess then
      return ok TransportState.connected
    if isAuthBodyByte msgType then
      return ok TransportState.userAuth
    return err ()
  | .connected =>
    if isGenericByte msgType then
      return ok TransportState.connected
    if sshMsgConnectionMin ≤ msgType then
      if msgType ≤ sshMsgConnectionMax then
        return ok TransportState.connected
    return err ()

mp prove stepTransport by
  mp_vcgen
  all_goals
    try
      simp_all [stepTransport.Post, isGenericByte.Pre, isGenericByte.Post, isAuthBodyByte.Pre,
        isAuthBodyByte.Post, transportStepSpec, isKexMethodMsg, isGenericTransport, isUserauthMsg,
        isConnectionMsg, msgKexInit, msgNewKeys, msgUserauthSuccess,
        sshMsgIgnore, sshMsgUnimplemented, sshMsgDebug, sshMsgServiceRequest, sshMsgServiceAccept,
        sshMsgKexMethodMin, sshMsgKexMethodMax, sshMsgUserauthRequest, sshMsgUserauthFailure,
        sshMsgUserauthBanner, sshMsgUserauthMethodMin, sshMsgUserauthMethodMax,
        sshMsgConnectionMin, sshMsgConnectionMax,
        beq_iff_eq, ← UInt8.toNat_inj, UInt8.le_iff_toNat_le]
    try cases isBanner <;> simp_all
    try cases state <;> simp_all
  all_goals
    first
    | rfl
    | (split at * <;> simp_all <;> try omega)
    | omega

-- Advance `sess` atomically, updating `state` and incrementing `seqIn`
-- modulo `2^32` on accepted packets.
set_option mp.autoProve false in
public mp def atomic stepSession (sess : &mut TransportSession) (isBanner : Bool)
  (msgType : UInt8) ensures
  (∀ next,
      result = ok next →
        transportStepSpec sess.state (if isBanner then .banner else .packet msgType.toUInt8) =
            some next ∧
          sess'.state = next ∧
          sess'.seqOut = sess.seqOut ∧
          sess'.seqIn = if isBanner then sess.seqIn else sess.seqIn +% 1) ∧
    (result = err () →
      transportStepSpec sess.state (if isBanner then .banner else .packet msgType.toUInt8) = none) :
  Result Unit TransportState := do
  let next := try? stepTransport sess.state isBanner msgType
  sess.state := next
  if !isBanner then
    sess.seqIn := sess.seqIn +% 1
  return ok next

mp prove stepSession by
  mp_vcgen
  all_goals
    simp only [stepTransport.Pre, stepTransport.Post] at *
    repeat' apply And.intro
  all_goals
    first
    | exact True.intro
    | (intro h; cases h; done)
    | (intro _ h; cases h; done)
    |
      (cases h :
            transportStepSpec sess.state
              (if isBanner then TransportEvent.banner else TransportEvent.packet msgType) <;>
          simp_all)

end Millipede.Lib.Ssh

mp unit
