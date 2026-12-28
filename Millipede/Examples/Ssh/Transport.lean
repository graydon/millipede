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

/-- Minimum wire block alignment in bytes for SSH binary packets. -/
public abbrev packetBlockSize : Nat :=
  8

/-- Minimum random padding byte length in an SSH binary packet. -/
public abbrev minPaddingLen : Nat :=
  4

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

/-- `SSH_MSG_KEXINIT` (20). -/
public abbrev msgKexInit : UInt8 :=
  20

/-- `SSH_MSG_NEWKEYS` (21). -/
public abbrev msgNewKeys : UInt8 :=
  21

/-- `SSH_MSG_USERAUTH_SUCCESS` (52). -/
public abbrev msgUserauthSuccess : UInt8 :=
  52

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
  software : List UInt8
  comments : Option (List UInt8)
  deriving @[expose]DecidableEq, Repr

/-- Mathematical model of an un-MAC'd SSH binary packet. This is proof-only data. -/
public structure PacketSpec where
  payload : List UInt8
  padding : List UInt8
  deriving @[expose]DecidableEq, Repr

/-- Validated offsets of a parsed SSH-2.0 banner body after `"SSH-2.0-"`.
Data with one ghost invariant. -/
public structure BannerSpan where
  softLen : usize
  bodyLen : usize
  hasComments : Bool
  fits :
    1 ≤ softLen ∧
      softLen ≤ bodyLen ∧
      bodyLen ≤ bannerLineBodyMax ∧
      (hasComments = false → bodyLen = softLen) ∧ (hasComments = true → softLen + 1 ≤ bodyLen)
  deriving Data

/-- Mutable SSH transport session state with packet sequence counters. This is data. -/
public structure TransportSession where
  state : TransportState
  seqOut : UInt64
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

/-- Decoding a wire `string` of at most `maxPacketLen` bytes prefixed to `more` recovers it. -/
public theorem decodeString_encodeString {s more : List UInt8} (hs : s.length ≤ maxPacketLen) :
    decodeString (encodeString s ++ more) = some (s, more) :=
  Parser.lengthPrefixed_fmt maxPacketLen s more hs
    (by
      unfold maxPacketLen at hs; omega)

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

/-- The 8-byte `"SSH-2.0-"` prefix. -/
@[expose]
public def ssh20Prefix : List UInt8 :=
  [0x53, 0x53, 0x48, 0x2d, 0x32, 0x2e, 0x30, 0x2d]

/-- Printable US-ASCII without whitespace or `'-'` for `softwareversion`. -/
@[expose]
public def isSoftwareByte (b : UInt8) : Bool :=
  0x21 ≤ b.toNat && b.toNat ≤ 0x7e && b.toNat != 0x2d

/-- Printable US-ASCII including `' '` for optional banner comments. -/
@[expose]
public def isCommentByte (b : UInt8) : Bool :=
  spaceByte.toNat ≤ b.toNat && b.toNat ≤ 0x7e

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
      subst heq; simp [spaceByte] at hs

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
    exact bne_iff_ne.mpr fun heq => by subst heq; simp [lfByte, spaceByte] at hx20
  rcases hw with ⟨_, hsoft, hcomm, _⟩
  rw [List.all_eq_true] at hsoft
  apply hcheck
  intro x hx
  simp only [bannerBodyBytes, List.mem_append] at hx
  rcases hx with hx | hx
  · have := hsoft x hx
    simp only [isSoftwareByte, Bool.and_eq_true, decide_eq_true_eq] at this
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
            · simp; omega
            · intro i hi1 _
              by_cases hlt : i < beforeLf.length - 1
              · simp [List.getElem_append_left, hlt]
              · have heq : i = beforeLf.length - 1 := by simp at hi1; omega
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
  11 - payloadLen % 8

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

/-- Every decoded packet satisfies the wire bounds and `PacketSpec.Wf`. -/
public theorem packetWireSpec_bounds {wire : List UInt8} {p : PacketSpec}
    (hd : packetWireSpec wire = some p) :
    minPacketLen ≤ wire.length ∧
      wire.length ≤ maxPacketLen ∧ wire.length % packetBlockSize = 0 ∧ p.Wf := by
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
            have hdrop := ((Parser.be4_eq_some wire afterLen pktLen).mp hbe).2.2
            have hcons := congrArg List.length ((Parser.u8_eq_some afterLen body padByte).mp hu)
            have ⟨htle, hpay, hpad⟩ := (Parser.take_eq_some _ body payload padding).mp ht
            rw [hdrop, List.length_drop, List.length_cons] at hcons
            have hpadLt : padByte.toNat < 256 := padByte.toNat_lt
            have hpayLen : payload.length = pktLen - 1 - padByte.toNat := by
              rw [hpay, List.length_take, Nat.min_eq_left htle]
            have hpadLen : padding.length = padByte.toNat := by
              rw [hpad, List.length_drop]
              omega
            unfold PacketSpec.Wf minPaddingLen maxPaddingLen minPacketLen maxPacketLen
              minPacketBodyLen packetBlockSize at *
            refine ⟨hwire.1, hwire.2.1, hwire.2.2, ?_, ?_, ?_, ?_, ?_⟩
            · simpa [hpadLen] using hcond.2.2.1
            · simp only [hpadLen]
              omega
            · simp only [hpayLen, hpadLen]
              omega
            · simp only [hpayLen, hpadLen]
              omega
            · rw [show 5 + payload.length + padding.length = wire.length by omega]
              exact hwire.2.2
        · contradiction
  · contradiction

/-- Decoding an encoded well-formed packet returns the original `PacketSpec`. -/
public theorem packetWireSpec_encodePacketSpec {p : PacketSpec} (hw : p.Wf) :
    packetWireSpec (encodePacketSpec p) = some p := by
  have hb := encodePacketSpec_bounds hw
  rcases hw with ⟨hpmin, hpmax, hmin, hmax, _⟩
  let pktLen := 1 + p.payload.length + p.padding.length
  have hpktLt : pktLen < 2 ^ 32 := by
    unfold maxPacketLen at hmax; omega
  have hwEq :
    encodePacketSpec p =
      Parser.fmtBE 4 pktLen ++ (UInt8.ofNat p.padding.length :: (p.payload ++ p.padding)) := by
    simp [encodePacketSpec, Parser.fmtU8, pktLen, List.append_assoc]
  have hpad : (UInt8.ofNat p.padding.length).toNat = p.padding.length := by
    rw [UInt8.toNat_ofNat']
    exact
      Nat.mod_eq_of_lt
        (by
          unfold maxPaddingLen at hpmax; omega)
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
        unfold minPacketBodyLen minPacketLen at *; omega, hlen.symm, hpmin, by omega⟩,
    show pktLen - 1 - p.padding.length = p.payload.length by omega,
    Parser.take_append p.payload.length p.payload p.padding rfl]

/-- Every wire byte sequence accepted by `packetWireSpec` equals `encodePacketSpec p`. -/
public theorem packetWireSpec_canonical {wire : List UInt8} {p : PacketSpec}
    (hd : packetWireSpec wire = some p) : wire = encodePacketSpec p := by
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
            have hwireEq := Parser.canonical_be4 wire pktLen afterLen hbe
            have hafterEq := Parser.canonical_u8 afterLen padByte body hu
            have hbodyEq := Parser.canonical_take (pktLen - 1 - padByte.toNat) body payload padding ht
            have ⟨htle, hpay, _⟩ := (Parser.take_eq_some _ body payload padding).mp ht
            have hpayLen : payload.length = pktLen - 1 - padByte.toNat := by
              rw [hpay, List.length_take, Nat.min_eq_left htle]
            have hlenWire : wire.length = 4 + 1 + body.length := by
              rw [hwireEq, hafterEq, List.length_append, Parser.length_fmtBE, List.length_append,
                Parser.fmtU8, List.length_cons, List.length_nil]
              omega
            have hlenBody : body.length = payload.length + padding.length := by
              rw [hbodyEq, List.length_append]; rfl
            have hpadLen : padding.length = padByte.toNat := by omega
            have hpadByte : padByte = UInt8.ofNat padding.length := by
              rw [hpadLen]
              exact (UInt8.ofNat_toNat).symm
            have hpktLen : pktLen = 1 + payload.length + padding.length := by omega
            rw [hwireEq, hafterEq, hbodyEq, hpadByte, hpktLen]
            simp [encodePacketSpec, List.append_assoc]
        · contradiction
  · contradiction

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
  m = 2 || m = 3 || m = 4

/-- Key-exchange method-specific messages (`30..49`). -/
@[expose]
public def isKexMethodMsg (m : Nat) : Bool :=
  30 ≤ m && m ≤ 49

/-- User authentication messages excluding `SSH_MSG_USERAUTH_SUCCESS` (`52`). -/
@[expose]
public def isUserauthMsg (m : Nat) : Bool :=
  m = 6 || m = 50 || m = 51 || m = 53 || (60 ≤ m && m ≤ 79)

/-- Connection protocol messages (`80..127`). -/
@[expose]
public def isConnectionMsg (m : Nat) : Bool :=
  80 ≤ m && m ≤ 127

/-- Pure state transition relation of the SSH-2.0 transport state machine. -/
@[expose]
public def transportStepSpec (s : TransportState) (ev : TransportEvent) : Option TransportState :=
  match s, ev with
  | .init, .banner => some .bannerSent
  | .bannerSent, .packet m => if m.toNat = 20 then some .kexInit else none
  | .kexInit, .packet m => if isKexMethodMsg m.toNat then some .kexExchange else none
  | .kexExchange, .packet m =>
    if isKexMethodMsg m.toNat then some .kexExchange
    else if m.toNat = 21 then some .newKeys else none
  | .newKeys, .packet m =>
    if m.toNat = 5 || m.toNat = 6 then some .userAuth
    else if isGenericTransport m.toNat then some .newKeys else none
  | .userAuth, .packet m =>
    if m.toNat = 52 then some .connected
    else if isUserauthMsg m.toNat || isGenericTransport m.toNat then some .userAuth else none
  | .connected, .packet m =>
    if isConnectionMsg m.toNat || isGenericTransport m.toNat then some .connected else none
  | _, _ => none

/-- Trace monitor wrapping `transportStepSpec` from `.init`. -/
@[expose]
public def transportMonitor : Trace.Monitor TransportState TransportEvent :=
  ⟨.init, transportStepSpec⟩

/-- Every accepted transition preserves or advances the phase rank by at most one step. -/
public theorem transportStepSpec_mono {s s' : TransportState} {ev : TransportEvent}
    (h : transportStepSpec s ev = some s') : s.rank ≤ s'.rank ∧ s'.rank ≤ s.rank + 1 := by
  cases s <;> cases ev <;> simp only [transportStepSpec] at h <;>
    repeat
      (first
        | contradiction
        | (cases h; simp [TransportState.rank])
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
    simp only [transportStepSpec, isKexMethodMsg, Bool.and_eq_true, decide_eq_true_eq]
    repeat rw [ite_eq_right (by omega)]

/-- Connection protocol messages (`80..127`) are rejected in every pre-connection state. -/
public theorem transportStepSpec_rejects_preAuth_conn {s : TransportState} {m : UInt8}
    (hs : s ≠ .connected) (hlo : 80 ≤ m.toNat) (hhi : m.toNat ≤ 127) :
    transportStepSpec s (.packet m) = none := by
  cases s <;> try exact absurd rfl hs
  all_goals
    simp only [transportStepSpec, isKexMethodMsg, isUserauthMsg, isGenericTransport,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    repeat rw [ite_eq_right (by omega)]

/-- Any trace run of `transportMonitor` preserves or advances the phase rank. -/
public theorem transportMonitor_run_mono {s s' : TransportState} {trace : List TransportEvent}
    (h : transportMonitor.run s trace = some s') : s.rank ≤ s'.rank := by
  induction trace generalizing s with
  | nil =>
    cases h; exact Nat.le_refl _
  | cons ev _ ih =>
    rw [Trace.Monitor.run_cons] at h
    cases hs : transportStepSpec s ev with
    | none => simp [transportMonitor, hs] at h
    | some mid =>
      simp only [transportMonitor, hs, Option.bind_some] at h
      exact Nat.le_trans (transportStepSpec_mono hs).1 (ih h)

/-- Reaching `.connected` proves every intermediate rank `k ≤ 6`
was visited along a prefix of `trace`. -/
public theorem transportMonitor_connected_visited_all :
    ∀ {s s' : TransportState} {trace : List TransportEvent} {k : Nat},
      transportMonitor.run s trace = some s' →
        s.rank ≤ k →
        k ≤ s'.rank →
        ∃ pref mid, pref <+: trace ∧ transportMonitor.run s pref = some mid ∧ mid.rank = k
  | s, _, [], k, h, _, _ => by
    cases h; exact ⟨[], s, List.nil_prefix, rfl, by omega⟩
  | s, _, ev :: _, k, h, _, hhi => by
    by_cases heq : s.rank = k
    · exact ⟨[], s, List.nil_prefix, rfl, heq⟩
    · rw [Trace.Monitor.run_cons] at h
      cases hs : transportStepSpec s ev with
      | none => simp [transportMonitor, hs] at h
      | some mid =>
        simp only [transportMonitor, hs, Option.bind_some] at h
        have := transportStepSpec_mono hs
        obtain ⟨pref, fin, hp, hr, hk⟩ := transportMonitor_connected_visited_all h (by omega) hhi
        refine ⟨ev :: pref, fin, List.cons_prefix_cons.mpr ⟨rfl, hp⟩, ?_, hk⟩
        rw [Trace.Monitor.run_cons]
        simp [transportMonitor, hs]
        dsimp only [transportMonitor] at hr
        exact hr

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

private theorem window_lo_le_hi {lo hi : Nat} (w : Window lo hi) : w.lo ≤ w.hi :=
  w.inside.2.1

private theorem window_lo_hi_le {lo hi : Nat} (w : Window lo hi) : w.lo ≤ w.hi ∧ w.hi ≤ hi := by
  have := w.inside
  exact ⟨this.2.1, this.2.2.1⟩

private theorem slice_len_vec_to_out {α : Type} {x y z out : Slice α} (v : Vector α z.toList.length)
    (h1 : x.toList = y.toList) (h2 : y.toList = v.toList) (h3 : z.toList = out.toList) :
    x.toList.length = out.toList.length := by rw [h1, h2, Vector.length_toList, h3]

private theorem window_sub_bounds_3_vec {α : Type} {a c : Slice α} (r : Window 0 a.toList.length)
    (w : Window r.lo r.hi) (v : Vector α c.toList.length) (h : a.toList = v.toList) :
    w.lo ≤ w.hi ∧ w.hi ≤ c.toList.length ∧ c.toList.length ≤ 4294967295 := by
  have hr := r.inside
  have hw := w.inside
  simp only [sizeMax_eq] at hr
  have hl : a.toList.length = c.toList.length := by rw [h, Vector.length_toList]
  exact ⟨hw.2.1, by omega, by omega⟩

private theorem window_bounds_3_vec {α : Type} {a c : Slice α} (w : Window 0 a.toList.length)
    (v : Vector α c.toList.length) (h : a.toList = v.toList) :
    w.lo ≤ w.hi ∧ w.hi ≤ c.toList.length ∧ c.toList.length ≤ 4294967295 := by
  have hw := w.inside
  simp only [sizeMax_eq] at hw
  have hl : a.toList.length = c.toList.length := by rw [h, Vector.length_toList]
  exact ⟨hw.2.1, by omega, by omega⟩

private theorem slice_len_eq_of_vec {α : Type} {a c : Slice α} (v : Vector α c.toList.length)
    (h : a.toList = v.toList) : a.toList.length = c.toList.length := by rw [h, Vector.length_toList]

private theorem vec_len_of_eq_ofVector {α : Type} {b c : Slice α} {a : Vector α c.toList.length}
    {v : Vector α b.toList.length} (h1 : a.toList = (Slice.ofVector v).toList)
    (_h2 : b.toList = c.toList) : a.toList.length = c.toList.length := by
  rw [h1, Slice.toList_ofVector, Vector.length_toList, Slice.len, _h2]

private theorem vec_take_of_eq_ofVector {α : Type} {b c : Slice α} {a : Vector α c.toList.length}
    {v : Vector α b.toList.length} {n : Nat} {bs : List α}
    (h1 : a.toList = (Slice.ofVector v).toList) (h2 : v.toList.take n = bs) :
    a.toList.take n = bs := by rw [h1, Slice.toList_ofVector, h2]

private theorem vec_eq_of_eq_ofVector_toVector {α : Type} {b c : Slice α}
    {a : Vector α c.toList.length} {v : Vector α b.toList.length}
    (h1 : a.toList = (Slice.ofVector v).toList) (hv : v = b.toVector) (h2 : b.toList = c.toList) :
    a.toList = c.toList := by rw [h1, Slice.toList_ofVector, hv, Slice.toList_toVector, h2]

private theorem window_lo_hi_max_vec2 {α : Type} {a b c : Slice α} (w : Window 0 a.toList.length)
    (v : Vector α b.toList.length) (h1 : b.toList = a.toList) (h2 : c.toList = v.toList) :
    w.lo ≤ w.hi ∧ w.hi ≤ c.toList.length ∧ c.toList.length ≤ 4294967295 := by
  have hw := w.inside
  simp only [sizeMax_eq] at hw
  have hl1 := congrArg List.length h1
  have hl2 : c.toList.length = b.toList.length := by rw [h2, Vector.length_toList]
  exact ⟨hw.2.1, by omega, by omega⟩

private theorem window_lo_hi_max_vec3 {α : Type} {a b c d : Slice α} (w : Window 0 a.toList.length)
    (v : Vector α b.toList.length) (h1 : b.toList = a.toList) (h2 : d.toList = c.toList)
    (h3 : c.toList = v.toList) :
    w.lo ≤ w.hi ∧ w.hi ≤ d.toList.length ∧ d.toList.length ≤ 4294967295 :=
  window_lo_hi_max_vec2 w v h1 (h2.trans h3)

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

private theorem window_rest_eq_pair {α : Type} {d : List α} {x y : Slice α} {lo₀ hi₀ lo₁ hi₁ : Nat}
    {w₀ : Window lo₀ hi₀} {w₁ : Window lo₁ hi₁} (hx : x.toList = d) (hy : y.toList = d)
    (hlo : w₀.lo = w₁.lo) (hhi : w₀.hi = w₁.hi) : Window.rest x w₀ = Window.rest y w₁ :=
  Window.rest_congr (hx.trans hy.symm) hlo hhi

private theorem take_reader_sub_eq {α : Type} {s x : Slice α} {n lo hi : Nat}
    (w : Window 0 s.toList.length) (sub : Window lo hi)
    (ht :
      if w.lo = 0 ∧ w.lo + n - w.lo = s.toList.length then x.toList = s.toList
      else x.toList = (s.toList.drop w.lo).take (w.lo + n - w.lo))
    (hlo : sub.lo = 0) (hhi : sub.hi = w.lo + n - w.lo) (hn : n ≤ w.hi - w.lo) :
    Window.rest x sub = (Window.rest s w).take n := by
  have hw := w.inside
  have htake : x.toList = (s.toList.drop w.lo).take n := by
    split at ht
    · rename_i hc
      simp [ht, hc.1, show n = s.toList.length by omega]
    · simpa using ht
  change
    (x.toList.drop sub.lo).take (sub.hi - sub.lo) = ((s.toList.drop w.lo).take (w.hi - w.lo)).take n
  rw [htake, hlo, hhi, List.drop_zero, List.take_take, Nat.min_eq_left (by omega), List.take_take,
    Nat.min_eq_left hn]
  simp

private theorem window_rest_len_eq {α : Type} {x : Slice α} {d : List α} {lo hi : Nat}
    (w : Window lo hi) (hx : x.toList = d) (h : w.hi ≤ d.length) :
    (Window.rest x w).length = w.hi - w.lo := by
  change ((x.toList.drop w.lo).take (w.hi - w.lo)).length = w.hi - w.lo
  rw [hx, List.length_take, List.length_drop]
  omega

private theorem take_rest_len_eq {α : Type} {x : Slice α} {d : List α} {lo hi n : Nat}
    (w : Window lo hi) (hx : x.toList = d) (hw : w.hi ≤ d.length) (hn : n ≤ w.hi - w.lo) :
    (List.take n (Window.rest x w)).length = n := by
  rw [List.length_take, window_rest_len_eq w hx hw, Nat.min_eq_left hn]

private theorem take_list_eq_of_eq {α : Type} {d : List α} {x y : Slice α}
    {lo₀ hi₀ lo₁ hi₁ m₁ m₂ k j : Nat} {w₀ : Window lo₀ hi₀} {w₁ : Window lo₁ hi₁} {v₁ : Vector α m₁}
    {v₂ : Vector α m₂} (ha : v₁.toList = v₂.toList)
    (h : List.take k v₂.toList = List.take j (Window.rest x w₀)) (hx : x.toList = d)
    (hy : y.toList = d) (hlo : w₀.lo = w₁.lo) (hhi : w₀.hi = w₁.hi) :
    List.take k v₁.toList = List.take j (Window.rest y w₁) := by
  rw [ha, h, Window.rest_congr (hx.trans hy.symm) hlo hhi]

private theorem be4_u8_body_len {wire : List UInt8} {x1 x2 : Slice UInt8} {l1 h1 pktLen : Nat}
    {padByte : UInt8} {b1 : Window l1 h1} {w2 : Window 0 x2.toList.length} {b2 : Window w2.lo w2.hi}
    (hbe4 : Parser.be4 wire = some (pktLen, Window.rest x1 b1))
    (hu8 : Parser.u8 (Window.rest x2 w2) = some (padByte, Window.rest x2 b2))
    (hx1 : x1.toList = wire) (hx2 : x2.toList = wire) (hlo : w2.lo = b1.lo) (hhi : w2.hi = b1.hi) :
    (Window.rest x2 b2).length = wire.length - 5 ∧ (b2.hi - b2.lo = wire.length - 5) := by
  have heq : Window.rest x2 w2 = Window.rest x1 b1 := Window.rest_congr (hx2.trans hx1.symm) hlo hhi
  have h1 := congrArg List.length ((Parser.be4_eq_some _ _ _).mp hbe4).2.2
  rw [List.length_drop] at h1
  have h2 : (Window.rest x2 b2).length = (Window.rest x2 w2).length - 1 := by
    cases hr : Window.rest x2 w2 with
    | nil => simp [hr, Parser.u8] at hu8
    | cons _ t =>
      simp only [hr, Parser.u8_cons, Option.some.injEq, Prod.mk.injEq] at hu8
      rw [← hu8.2, List.length_cons]
      omega
  have hb2 : (Window.rest x2 b2).length = b2.hi - b2.lo := by
    have := w2.inside
    have := b2.inside
    change ((x2.toList.drop b2.lo).take (b2.hi - b2.lo)).length = b2.hi - b2.lo
    rw [List.length_take, List.length_drop]
    omega
  constructor
  · rw [h2, heq, h1]
    omega
  · rw [← hb2, h2, heq, h1]
    omega

private theorem not_all_range_of_rest {d : List UInt8} {x y : Slice UInt8} {lo₀ hi₀ lo₁ hi₁ k : Nat}
    {w₀ : Window lo₀ hi₀} {w₁ : Window lo₁ hi₁} {lo hi : UInt8} (hx : x.toList = d)
    (hy : y.toList = d) (hlo : w₀.lo = w₁.lo) (hhi : w₀.hi = w₁.hi)
    (hf : (List.take k (Window.rest x w₀)).all (fun b => decide (lo ≤ b ∧ b ≤ hi)) = false)
    (ht : (List.take k (Window.rest y w₁)).all (fun b => decide (lo ≤ b ∧ b ≤ hi)) = true) :
    False := by
  rw [Window.rest_congr (hx.trans hy.symm) hlo hhi, ht] at hf
  cases hf

private theorem all_range_of_rest {d : List UInt8} {x y : Slice UInt8} {lo₀ hi₀ lo₁ hi₁ k : Nat}
    {w₀ : Window lo₀ hi₀} {w₁ : Window lo₁ hi₁} {lo hi : UInt8} (hx : x.toList = d)
    (hy : y.toList = d) (hlo : w₀.lo = w₁.lo) (hhi : w₀.hi = w₁.hi)
    (ht : (List.take k (Window.rest x w₀)).all (fun b => decide (lo ≤ b ∧ b ≤ hi)) = true) :
    (List.take k (Window.rest y w₁)).all (fun b => decide (lo ≤ b ∧ b ≤ hi)) = true := by
  rw [← Window.rest_congr (hx.trans hy.symm) hlo hhi]
  exact ht

private theorem all_range_drop_of_rest {d : List UInt8} {x y : Slice UInt8}
    {lo₀ hi₀ lo₁ hi₁ k : Nat} {w₀ : Window lo₀ hi₀} {w₁ : Window lo₁ hi₁} {lo hi : UInt8}
    (hx : x.toList = d) (hy : y.toList = d) (hlo : w₀.lo = w₁.lo) (hhi : w₀.hi = w₁.hi)
    (ht : (List.drop k (Window.rest x w₀)).all (fun b => decide (lo ≤ b ∧ b ≤ hi)) = true) :
    (List.drop k (Window.rest y w₁)).all (fun b => decide (lo ≤ b ∧ b ≤ hi)) = true := by
  rw [← Window.rest_congr (hx.trans hy.symm) hlo hhi]
  exact ht

private theorem not_all_range_drop_of_rest {d : List UInt8} {x y : Slice UInt8}
    {lo₀ hi₀ lo₁ hi₁ k : Nat} {w₀ : Window lo₀ hi₀} {w₁ : Window lo₁ hi₁} {lo hi : UInt8}
    (hx : x.toList = d) (hy : y.toList = d) (hlo : w₀.lo = w₁.lo) (hhi : w₀.hi = w₁.hi)
    (hf : (List.drop k (Window.rest x w₀)).all (fun b => decide (lo ≤ b ∧ b ≤ hi)) = false)
    (ht : (List.drop k (Window.rest y w₁)).all (fun b => decide (lo ≤ b ∧ b ≤ hi)) = true) :
    False := by
  rw [Window.rest_congr (hx.trans hy.symm) hlo hhi, ht] at hf
  cases hf

private theorem window_in_sub_bounds {α : Type} {s x : Slice α} {n : Nat}
    {w : Window 0 s.toList.length} {sub : Window 0 s.toList.length} {u : Window 0 x.toList.length}
    {b : Window u.lo u.hi} (hu : u.lo = sub.lo ∧ u.hi = sub.hi)
    (hsub : sub.lo = 0 ∧ sub.hi = w.lo + n - w.lo)
    (_ht :
      if w.lo = 0 ∧ w.lo + n - w.lo = s.toList.length then x.toList = s.toList
      else x.toList = (s.toList.drop w.lo).take (w.lo + n - w.lo))
    (hn : n ≤ w.hi - w.lo) :
    0 ≤ b.lo ∧ b.lo ≤ b.hi ∧ b.hi ≤ s.toList.length ∧ s.toList.length ≤ sizeMax := by
  have := w.inside
  have := u.inside
  have := b.inside
  simp only [sizeMax_eq] at *
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem drop_take_eq_of_eq {α : Type} {k m n : Nat} {l : List α} (h : m = n) :
    (l.take m).drop k = (l.take n).drop k := by rw [h]

private theorem eq_true_of_not_bang_eq {b : Bool} (h : ¬(!b) = true) : b = true := by
  cases b <;> simp at h ⊢

private theorem u8_add_one_lt_bound {u : UInt8} : 1 + u.toNat < Scalar.bound Nat := by
  have := u.toNat_lt
  simp only [Scalar.bound, sizeMax_eq]
  omega

private theorem takeWhile_ne_eq_of_rest_len {d : List UInt8} {x y : Slice UInt8}
    {lo₀ hi₀ lo₁ hi₁ k m : Nat} {w₀ : Window lo₀ hi₀} {w₁ : Window lo₁ hi₁} {b : UInt8}
    (hx : x.toList = d) (hy : y.toList = d) (hlo : w₀.lo = w₁.lo) (hhi : w₀.hi = w₁.hi)
    (hw₁ : w₁.hi ≤ d.length) (hk : k ≤ w₁.hi - w₁.lo)
    (hd : m = (List.takeWhile (fun c => c != b) (List.take k (Window.rest x w₀))).length)
    (he :
      (List.takeWhile (fun c => c != b) (List.take k (Window.rest y w₁))).length =
        (List.take k (Window.rest y w₁)).length) :
    m = k := by
  rw [Window.rest_congr (hx.trans hy.symm) hlo hhi, he, take_rest_len_eq w₁ hy hw₁ hk] at hd
  exact hd

private theorem takeWhile_ne_eq_of_rest_rev_len {d : List UInt8} {x y : Slice UInt8}
    {lo₀ hi₀ lo₁ hi₁ k m : Nat} {w₀ : Window lo₀ hi₀} {w₁ : Window lo₁ hi₁} {b : UInt8}
    (hx : x.toList = d) (hy : y.toList = d) (hlo : w₀.lo = w₁.lo) (hhi : w₀.hi = w₁.hi)
    (hw₁ : w₁.hi ≤ d.length) (hk : k ≤ w₁.hi - w₁.lo)
    (hd : m = (List.takeWhile (fun c => c != b) (List.take k (Window.rest x w₀))).length)
    (hm : m = k) :
    (List.takeWhile (fun c => c != b) (List.take k (Window.rest y w₁))).length =
      (List.take k (Window.rest y w₁)).length := by
  rw [take_rest_len_eq w₁ hy hw₁ hk, ← Window.rest_congr (hx.trans hy.symm) hlo hhi, ← hd, hm]

private theorem vec_eq_toVector {α : Type} {b c : Slice α} {v₁ : Vector α c.toList.length}
    {v₂ : Vector α b.toList.length} (h1 : v₁.toList = v₂.toList) (h2 : v₂ = b.toVector)
    (h3 : b.toList = c.toList) : v₁ = c.toVector := by
  apply Vector.toArray_inj.mp
  apply Array.toList_inj.mp
  change v₁.toList = c.toVector.toList
  rw [h1, h2, Slice.toList_toVector, Slice.toList_toVector, h3]

private theorem window_rest_eq_self {α : Type} {d x : Slice α} {lo hi : Nat} {w : Window lo hi}
    (hx : x.toList = d.toList) (hlo : w.lo = 0) (hhi : w.hi = d.toList.length) :
    Window.rest x w = d.toList := by
  rw [Window.rest_whole x w hlo (by simpa [Slice.len, hx] using hhi), hx]

private theorem take_reader_bounds_0 {α : Type} {s x : Slice α} {lo hi n : Nat}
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
    try
      simp only [getString.Pre, Codec.readLengthPrefixed.Pre, Slice.toList_toVector,
        Window.start_lo, Window.start_hi, Nat.zero_add, Nat.sub_zero, sizeMax_eq, Nat.le_refl,
        Nat.zero_le, true_and, and_self, ↓reduceIte] at *
  all_goals
    try
      first
      | exact trivial
      | exact Nat.zero_le _
      | exact Nat.le_refl _
      | exact window_lo_le_hi _
      | exact window_lo_hi_le _
      | exact window_lo_hi_max _
      | exact Slice.bounded _
      | exact Codec.slice_le_max _
      | exact Codec.slice_bounds_self _
      | exact Codec.slice_bounds_zero_self _
      | exact Codec.window_bounds_of_slice_eq _ (by assumption)
      | exact Codec.window_bounds_of_slice_eq _ (Eq.symm (by assumption))
      | exact Codec.window_sub_bounds_of_slice_eq _ _ (by assumption)
      | exact Codec.window_sub_bounds_of_slice_eq _ _ (Eq.symm (by assumption))
      | exact Codec.window_start_bounds_of_slice_eq _ (by assumption)
      | exact Codec.window_start_sub_bounds_of_slice_eq _ _ (by assumption)
      | exact Codec.window_sub_bounds _ _
      | exact Codec.window_sub_eq_bounds _ _ (by assumption) _
      | exact Codec.window_nested_sub_eq_bounds _ _ _ (by assumption) _
      | exact Codec.slice_len_eq_pair (by assumption)
      | exact Codec.slice_ofVector_bounds _ (by assumption)
      | decide
      | omega
  all_goals
    try (
        fail_if_success show getString.Post _ _ _ _ _ _
        fail_if_success show _ → _
        fail_if_success show ∀ _, _
        fail_if_success show (∀ _, _) ∧ _
        first
        | exact (Codec.window_bounds_of_slice_eq _ (by assumption)).2
        | exact (Codec.window_bounds_of_slice_eq _ (Eq.symm (by assumption))).2
        | exact (Codec.window_sub_bounds_of_slice_eq _ _ (by assumption)).2
        | exact (Codec.window_sub_bounds_of_slice_eq _ _ (Eq.symm (by assumption))).2
        | exact congrArg List.length (by assumption)
        | ( rw [Slice.toList_ofVector, Vector.length_toList]
            exact congrArg List.length (by assumption)))
  case post =>
    have haLen := vec_len_of_eq_ofVector (by assumption) (by assumption)
    have hxLen : x.toList.length = out.toList.length := congrArg List.length (by assumption)
    refine ⟨fun n hn => ?_, fun he => ?_⟩
    · obtain ⟨h1, _h2, h3⟩ := h_readLengthPrefixed.1.1 n hn
      rw [Slice.len] at h3
      have hlen : (List.take n a.toList).length = n := by
        rw [List.length_take, Nat.min_eq_left (by omega)]
      refine
        ⟨by
          rw [Slice.len]; omega, List.take n a.toList, Window.rest cr_data w, ?_, hlen.symm, rfl,
          rfl⟩
      rw [vec_take_of_eq_ofVector (by assumption) rfl, ←
        Codec.window_rest_eq_of_eq (s2 := cr_data) _ _ (by assumption) (by assumption),
        Codec.window_rest_eq_of_eq (s1 := cr_data) _ _ (Eq.symm (by assumption)) (by assumption)]
      exact h1
    · have h := h_readLengthPrefixed.2 () he
      have hstart := h.1
      try simp only [Window.start_lo, Window.start_hi] at hstart
      have hl : w.lo = cr.lo ∧ w.hi = cr.hi := by
        rw [show w.lo = _ from (by assumption : w.lo = _ ∧ w.hi = _).1,
          show w.hi = _ from (by assumption : w.lo = _ ∧ w.hi = _).2, hstart]
        exact ⟨(by assumption : _ = cr.lo ∧ _ = cr.hi).1, (by assumption : _ = cr.lo ∧ _ = cr.hi).2⟩
      exact ⟨hl.1, hl.2, vec_eq_of_eq_ofVector_toVector (by assumption) h.2 (by assumption)⟩
  case obligation => exact absurd trivial (by assumption)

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
      l.all (fun b => decide (0x21 ≤ b ∧ b ≤ 0x7e)) = true ∧
        (l.takeWhile (· != 0x2d)).length = l.length := by
  rw [takeWhile_ne_eq_len_iff, all_range_iff]
  simp only [List.all_eq_true, isSoftwareByte, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  constructor
  · intro h
    exact
      ⟨fun b hb => (h b hb).1, fun b hb heq =>
        (h b hb).2
          (by
            subst heq; rfl)⟩
  · rintro ⟨hr, hn⟩ b hb
    exact ⟨hr b hb, fun h45 => hn b hb (UInt8.toNat_inj.mp h45)⟩

private theorem all_comment_iff (l : List UInt8) :
    l.all isCommentByte = true ↔ l.all (fun b => decide (spaceByte ≤ b ∧ b ≤ 0x7e)) = true := by
  rw [all_range_iff]
  simp only [List.all_eq_true, isCommentByte, spaceByte, Bool.and_eq_true, decide_eq_true_eq,
    UInt8.reduceToNat]

private theorem bannerBodySpec_of_parts {body : List UInt8} {sp : Nat}
    (hlen : body.length ≤ bannerLineBodyMax) (hpos : 0 < sp)
    (hsp : sp = (body.takeWhile (· != spaceByte)).length)
    (hsoft : (body.take sp).all isSoftwareByte = true)
    (hcomm : sp < body.length → (body.drop (sp + 1)).all isCommentByte = true) :
    bannerBodySpec body =
      some ⟨body.take sp, if sp < body.length then some (body.drop (sp + 1)) else none⟩ := by
  have hle : sp ≤ body.length := hsp ▸ takeWhile_len_le _ _
  have hne : body.take sp ≠ [] := fun h => by
    have hl := congrArg List.length h
    simp only [List.length_take, List.length_nil] at hl
    omega
  rw [bannerBodySpec, ite_eq_left hlen]
  by_cases hlt : sp < body.length
  · have hsplit := Parser.splitByte_eq_takeWhile spaceByte body (hsp ▸ hlt)
    rw [← hsp] at hsplit
    simp [hsplit, hlt, allSat_isSome_iff, hne, hsoft, hcomm hlt]
  · have heq : sp = body.length := by omega
    have hsplit := Parser.splitByte_none_of_takeWhile spaceByte body (hsp ▸ heq)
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
    · have hsplit := Parser.splitByte_eq_takeWhile spaceByte body (hsp ▸ hlt)
      rw [← hsp] at hsplit
      rcases hbad with h0 | hsoft | ⟨_, hcomm⟩
      · have hnil : body.take sp = [] := by simp [h0]
        simp only [hsplit, hnil, allSat_isSome_iff, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
      · simp only [hsplit, allSat_isSome_iff, hsoft, Bool.false_eq_true, false_and, and_false,
          ↓reduceIte]
      · simp only [hsplit, allSat_isSome_iff, hcomm, Bool.false_eq_true, and_false, ↓reduceIte]
    · have hle : sp ≤ body.length := hsp ▸ takeWhile_len_le _ _
      have heq : sp = body.length := by omega
      have hsplit := Parser.splitByte_none_of_takeWhile spaceByte body (hsp ▸ heq)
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
  refine
    ⟨by
      rw [bannerSpec, ite_eq_left hle, hline]; dsimp only; rw [htag], ?_, ?_⟩
  · unfold bannerMaxLen bannerLineBodyMax bannerPrefixLen at *
    omega
  · rw [hbodyDrop, hlen8, hlineTake, List.drop_take]
    congr 1
    simp only [List.length_take, List.length_drop]
    omega

private theorem bannerSpec_strip_none {wire : List UInt8} {x1 x2 tag : Slice UInt8}
    {l1 h1 l2 h2 : Nat} {w1 : Window l1 h1} {w2 : Window l2 h2} (hle : wire.length ≤ bannerMaxLen)
    (hline : Parser.takeLine 255 wire = some (Window.rest x2 w2, []))
    (htag : Parser.tag tag.toList (Window.rest x1 w1) = none) (htagEq : tag.toList = ssh20Prefix)
    (hx1 : x1.toList = wire) (hx2 : x2.toList = wire) (hlo : w1.lo = w2.lo) (hhi : w1.hi = w2.hi) :
    bannerSpec wire = none := by
  rw [bannerSpec, ite_eq_left hle, show bannerMaxLen = 255 from rfl, hline]
  dsimp only
  rw [← htagEq, window_rest_eq_pair hx2 hx1 hlo.symm hhi.symm, htag]

private theorem bannerSpec_strip_some {wire : List UInt8} {x1 x2 tag : Slice UInt8}
    {l1 h1 l2 h2 lb hb : Nat} {w1 : Window l1 h1} {w2 : Window l2 h2} {b : Window lb hb}
    (hle : wire.length ≤ bannerMaxLen)
    (hline : Parser.takeLine 255 wire = some (Window.rest x2 w2, []))
    (htag : Parser.tag tag.toList (Window.rest x1 w1) = some ((), Window.rest x1 b))
    (htagEq : tag.toList = ssh20Prefix) (hx1 : x1.toList = wire) (hx2 : x2.toList = wire)
    (hlo1 : w1.lo = w2.lo) (hhi1 : w1.hi = w2.hi) :
    bannerSpec wire = bannerBodySpec (Window.rest x1 b) ∧
      (Window.rest x1 b).length ≤ bannerLineBodyMax ∧
      Window.rest x1 b = (wire.drop bannerPrefixLen).take (Window.rest x1 b).length := by
  rw [window_rest_eq_pair hx2 hx1 hlo1.symm hhi1.symm] at hline
  rw [htagEq] at htag
  exact bannerSpec_of_strip_tag hle hline htag

private theorem bannerBodySpec_none_of_rest {d : List UInt8} {x y : Slice UInt8}
    {l0 h0 l1 h1 sp : Nat} {w0 : Window l0 h0} {w1 : Window l1 h1}
    (hsp : sp = ((Window.rest x w0).takeWhile (· != spaceByte)).length) (hx : x.toList = d)
    (hy : y.toList = d) (hlo : w0.lo = w1.lo) (hhi : w0.hi = w1.hi)
    (hbad :
      sp = 0 ∨
        ((Window.rest y w1).take sp).all isSoftwareByte = false ∨
        (sp < (Window.rest y w1).length ∧
          ((Window.rest y w1).drop (sp + 1)).all isCommentByte = false)) :
    bannerBodySpec (Window.rest y w1) = none := by
  rw [window_rest_eq_pair hx hy hlo hhi] at hsp
  exact bannerBodySpec_none_of_bad hsp hbad

private theorem bannerBodySpec_of_rest {d : List UInt8} {x y : Slice UInt8} {l0 h0 l1 h1 sp : Nat}
    {w0 : Window l0 h0} {w1 : Window l1 h1}
    (hbodyMax : (Window.rest y w1).length ≤ bannerLineBodyMax) (hpos : 0 < sp)
    (hsp : sp = ((Window.rest x w0).takeWhile (· != spaceByte)).length) (hx : x.toList = d)
    (hy : y.toList = d) (hlo : w0.lo = w1.lo) (hhi : w0.hi = w1.hi)
    (hsoft : ((Window.rest y w1).take sp).all isSoftwareByte = true)
    (hcomm :
      sp < (Window.rest y w1).length →
        ((Window.rest y w1).drop (sp + 1)).all isCommentByte = true) :
    bannerBodySpec (Window.rest y w1) =
      some
        ⟨(Window.rest y w1).take sp,
          if sp < (Window.rest y w1).length then some ((Window.rest y w1).drop (sp + 1))
          else none⟩ := by
  rw [window_rest_eq_pair hx hy hlo hhi] at hsp
  exact bannerBodySpec_of_parts hbodyMax hpos hsp hsoft hcomm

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
  let sp := Codec.findByte (&mut r) ' '
  if sp == 0 then
    return err ()
  let mut soft := r.takeReader sp
  if !Codec.allInRange (&mut soft) 0x21 0x7e then
    return err ()
  let dash := Codec.findByte (&mut soft) '-'
  if dash != soft.len then
    return err ()
  let hasComments := sp < bodyLen
  if hasComments then
    r.advance 1
    if !Codec.allInRange (&mut r) spaceByte 0x7e then
      return err ()
  out := ⟨sp, bodyLen, hasComments⟩
  return ok ()

mp prove parseBanner by
  mp_vcgen
  all_goals
    try (
        have hf := h_findByte.2.2
        simp only [hf, Window.start_lo, Window.start_hi] at *)
  all_goals
    try (
        have ha := h_allInRange.2
        simp only [ha, Window.start_lo, Window.start_hi] at *)
  all_goals
    try (
        have hf2 := h_findByte_2.2.2
        simp only [hf2, Window.start_lo, Window.start_hi] at *)
  all_goals
    try (
        have ha2 := h_allInRange_2.2
        simp only [ha2, Window.start_lo, Window.start_hi] at *)
  all_goals
    try (
        fail_if_success show parseBanner.Post _ _ _ _
        fail_if_success show _ ∧ (_ → _)
        simp only [Codec.stripLineEnd.Pre, Codec.expectTag.Pre, Codec.findByte.Pre,
          Codec.allInRange.Pre, Slice.len, Slice.toList_toVector, Nat.zero_add, Nat.add_zero,
          Nat.sub_zero, Scalar.toNat, Scalar.bound, id_eq, and_self, ↓reduceIte, sizeMax_eq,
          decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at *)
  all_goals
    try (
        fail_if_success show parseBanner.Post _ _ _ _
        fail_if_success show _ ∧ (_ → _)
        first
        | exact trivial
        | exact Codec.slice_le_max _
        | exact Codec.slice_bounds_self _
        | exact Codec.slice_bounds_zero_self _
        | exact window_lo_le_hi _
        | exact window_lo_hi_le _
        | exact window_lo_hi_max _
        | exact Codec.window_bounds_of_slice_eq _ (by assumption)
        | exact Codec.window_bounds_of_slice_eq _ (Eq.symm (by assumption))
        | exact Codec.window_sub_bounds_of_slice_eq _ _ (by assumption)
        | exact Codec.window_sub_bounds_of_slice_eq _ _ (Eq.symm (by assumption))
        | exact Codec.window_sub_bounds _ _
        | exact Codec.window_sub_eq_bounds _ _ (by assumption) _
        | exact Codec.window_nested_sub_eq_bounds _ _ _ (by assumption) _
        | exact Codec.slice_len_eq_pair (by assumption)
        | exact take_reader_bounds_0 _ (by assumption) (by assumption) (by omega)
        |
          exact
            (fun r w ht hn => Codec.take_reader_bounds r w hn ht rfl rfl) _ _ (by assumption)
              (by omega)
        | (apply window_add_bounds _ _; omega)
        | (apply window_add_bounds_sub _ _ _; omega)
        | ( show Lean.Order.bot PUnit.unit
            exfalso
            first
            | omega
            | ( have hline := h_stripLineEnd.1.1 h_ok
                have htag := h_expectTag.1.1 h_ok_2
                rw [window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)] at hline
                obtain ⟨_, hbodyMax, _⟩ :=
                  bannerSpec_strip_some
                    (by
                      unfold bannerMaxLen; omega)
                    hline htag (by simp [ssh20Prefix, *]) (by assumption) (by assumption) (by omega)
                    (by omega)
                rw [window_rest_len_eq _ (by assumption)
                    ((Codec.window_sub_bounds_of_slice_eq _ _
                        (Eq.symm (by assumption))).2.2.1)] at hbodyMax
                unfold bannerLineBodyMax at hbodyMax
                omega))
        | decide
        | omega)
  all_goals
    try
      simp only [parseBanner.Post, Codec.stripLineEnd.Post, Codec.expectTag.Post,
        Codec.findByte.Post, Codec.allInRange.Post, BannerSpan.spec, bannerPrefixLen, Window.len,
        Slice.len, Slice.toList_toVector, Nat.zero_add, Nat.add_zero, Nat.sub_zero, Scalar.toNat,
        id_eq, and_true, and_self, ↓reduceIte, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at *
  case post.else.ok.ok.else =>
    have := window_lo_hi_max w
    exact ⟨by omega, by omega, by omega, by omega⟩
  case post.else.ok.ok.else =>
    try simp only [sizeMax_eq]
    exact take_reader_bounds_0 _ (by assumption) (by assumption) (by omega)
  case
    post.else.ok.ok.else.else =>
    have htb := take_reader_bounds_0 _ (by assumption) (by assumption) (by omega)
    exact ⟨by omega, by omega, by omega, by omega⟩
  case obligation.else.ok.ok.else.else.else.then.else =>
    exfalso
    have hline := h_stripLineEnd.1.1 h_ok
    have htag := h_expectTag.1.1 h_ok_2
    rw [window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)] at hline
    obtain ⟨_, hbodyMax, _⟩ :=
      bannerSpec_strip_some
        (by
          unfold bannerMaxLen; omega)
        hline htag (by simp [ssh20Prefix, *]) (by assumption) (by assumption) (by omega) (by omega)
    rw [window_rest_len_eq _ (by assumption)
        ((Codec.window_sub_bounds_of_slice_eq _ _ (Eq.symm (by assumption))).2.2.1)] at hbodyMax
    unfold bannerLineBodyMax at hbodyMax
    try simp only [decide_eq_false_iff_not] at *
    omega
  case obligation.else.ok.ok.else.else.else.else =>
    exfalso
    have hline := h_stripLineEnd.1.1 h_ok
    have htag := h_expectTag.1.1 h_ok_2
    rw [window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)] at hline
    obtain ⟨_, hbodyMax, _⟩ :=
      bannerSpec_strip_some
        (by
          unfold bannerMaxLen; omega)
        hline htag (by simp [ssh20Prefix, *]) (by assumption) (by assumption) (by omega) (by omega)
    rw [window_rest_len_eq _ (by assumption)
        ((Codec.window_sub_bounds_of_slice_eq _ _ (Eq.symm (by assumption))).2.2.1)] at hbodyMax
    unfold bannerLineBodyMax at hbodyMax
    try simp only [decide_eq_false_iff_not] at *
    omega
  case obligation.else.ok.ok.else =>
    exfalso
    have := window_lo_hi_max w
    try simp only [Scalar.bound, sizeMax_eq] at *
    omega
  case obligation.else.ok.ok.else =>
    exfalso
    have := window_lo_hi_max w
    try simp only [Scalar.bound, sizeMax_eq] at *
    omega
  case obligation.else.ok.ok =>
    exfalso
    have := window_lo_hi_max w
    try simp only [Scalar.bound, sizeMax_eq] at *
    omega
  case post.then =>
    refine ⟨⟨(fun h => nomatch h), fun _ => ?_⟩, fun _ _ => trivial⟩
    rw [bannerSpec,
      ite_eq_right
        (by
          unfold bannerMaxLen; omega)]
  case post.else.err =>
    refine ⟨⟨(fun h => nomatch h), fun _ => ?_⟩, fun _ _ => trivial⟩
    have hnone := h_stripLineEnd.1.2 h_err
    rw [window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)] at hnone
    rw [bannerSpec,
      ite_eq_left
        (by
          unfold bannerMaxLen; omega),
      hnone]
  case post.else.ok.err =>
    refine ⟨⟨(fun h => nomatch h), fun _ => ?_⟩, fun _ _ => trivial⟩
    have hline := h_stripLineEnd.1.1 h_ok
    have htag := h_expectTag.1.2 h_err
    rw [window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)] at hline
    exact
      bannerSpec_strip_none
        (by
          unfold bannerMaxLen; omega)
        hline htag (by simp [ssh20Prefix, *]) (by assumption) (by assumption) (by omega) (by omega)
  case post.else.ok.ok.then =>
    refine ⟨⟨(fun h => nomatch h), fun _ => ?_⟩, fun _ _ => trivial⟩
    have hline := h_stripLineEnd.1.1 h_ok
    have htag := h_expectTag.1.1 h_ok_2
    rw [window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)] at hline
    have hsp := h_findByte.2
    obtain ⟨hspec, _, _⟩ :=
      bannerSpec_strip_some
        (by
          unfold bannerMaxLen; omega)
        hline htag (by simp [ssh20Prefix, *]) (by assumption) (by assumption) (by omega) (by omega)
    rw [hspec]
    exact
      bannerBodySpec_none_of_rest hsp (by assumption) (by assumption) (by omega) (by omega)
        (Or.inl (by assumption))
  case
    post.else.ok.ok.else.then =>
    refine ⟨⟨(fun h => nomatch h), fun _ => ?_⟩, fun _ _ => trivial⟩
    have hline := h_stripLineEnd.1.1 h_ok
    have htag := h_expectTag.1.1 h_ok_2
    rw [window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)] at hline
    have hsp := h_findByte.2
    obtain ⟨hspec, _, _⟩ :=
      bannerSpec_strip_some
        (by
          unfold bannerMaxLen; omega)
        hline htag (by simp [ssh20Prefix, *]) (by assumption) (by assumption) (by omega) (by omega)
    rw [hspec]
    simp only [Bool.not_eq_true'] at h_then
    rw [h_allInRange, Codec.window_rest_eq_of_eq _ _ rfl (by assumption),
      Codec.take_reader_sub _ _ (by assumption) (by assumption) (by omega)] at h_then
    refine
      bannerBodySpec_none_of_rest hsp (by assumption) (by assumption) (by omega) (by omega)
        (Or.inr
          (Or.inl
            (Bool.eq_false_iff.mpr fun hs =>
              not_all_range_of_rest
                (by
                  first
                  | rfl
                  | assumption)
                (by
                  first
                  | rfl
                  | assumption)
                (by omega) (by omega) h_then ((all_software_iff _).mp hs).1)))
  case
    post.else.ok.ok.else.else.then =>
    refine ⟨⟨(fun h => nomatch h), fun _ => ?_⟩, fun _ _ => trivial⟩
    have hline := h_stripLineEnd.1.1 h_ok
    have htag := h_expectTag.1.1 h_ok_2
    rw [window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)] at hline
    have hsp := h_findByte.2
    obtain ⟨hspec, _, _⟩ :=
      bannerSpec_strip_some
        (by
          unfold bannerMaxLen; omega)
        hline htag (by simp [ssh20Prefix, *]) (by assumption) (by assumption) (by omega) (by omega)
    rw [hspec]
    have hdash := h_findByte_2.2
    rw [take_reader_sub_eq _ _ (by assumption) (by omega) (by omega) (by omega)] at hdash
    refine
      bannerBodySpec_none_of_rest hsp (by assumption) (by assumption) (by omega) (by omega)
        (Or.inr
          (Or.inl
            (Bool.eq_false_iff.mpr fun hs => by
              have htd :=
                takeWhile_ne_eq_of_rest_len
                  (by
                    first
                    | rfl
                    | assumption)
                  (by
                    first
                    | rfl
                    | assumption)
                  (by omega) (by omega)
                  ((Codec.window_sub_bounds_of_slice_eq _ _ (Eq.symm (by assumption))).2.2.1)
                  (by omega) hdash ((all_software_iff _).mp hs).2
              omega)))
  case
    post.else.ok.ok.else.else.else.then.then =>
    refine ⟨⟨(fun h => nomatch h), fun _ => ?_⟩, fun _ _ => trivial⟩
    have hline := h_stripLineEnd.1.1 h_ok
    have htag := h_expectTag.1.1 h_ok_2
    rw [window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)] at hline
    have hsp := h_findByte.2
    obtain ⟨hspec, _, _⟩ :=
      bannerSpec_strip_some
        (by
          unfold bannerMaxLen; omega)
        hline htag (by simp [ssh20Prefix, *]) (by assumption) (by assumption) (by omega) (by omega)
    rw [hspec]
    simp only [Bool.not_eq_true'] at h_then_2
    rw [h_allInRange_2, Codec.window_rest_eq_of_eq _ _ (by assumption) (by assumption),
      window_rest_advance_and (by assumption), Codec.take_reader_rem _ _ (by assumption),
      List.drop_drop] at h_then_2
    refine
      bannerBodySpec_none_of_rest hsp (by assumption) (by assumption) (by omega) (by omega)
        (Or.inr
          (Or.inr
            ⟨by
              rw [window_rest_len_eq _ (by assumption)
                  ((Codec.window_sub_bounds_of_slice_eq _ _ (Eq.symm (by assumption))).2.2.1)]
              omega,
              Bool.eq_false_iff.mpr fun hc =>
                not_all_range_drop_of_rest
                  (by
                    first
                    | rfl
                    | assumption)
                  (by
                    first
                    | rfl
                    | assumption)
                  (by omega) (by omega) h_then_2 ((all_comment_iff _).mp hc)⟩))
  case
    post.else.ok.ok.else.else.else.then.else =>
    refine ⟨⟨fun _ => ?_, (fun h => nomatch h)⟩, fun _ h => nomatch h⟩
    have hline := h_stripLineEnd.1.1 h_ok
    have htag := h_expectTag.1.1 h_ok_2
    rw [window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)] at hline
    have hsp := h_findByte.2
    obtain ⟨hspec, hbodyMax, hbodyEq⟩ :=
      bannerSpec_strip_some
        (by
          unfold bannerMaxLen; omega)
        hline htag (by simp [ssh20Prefix, *]) (by assumption) (by assumption) (by omega) (by omega)
    have hrange := eq_true_of_not_bang_eq h_else_3
    rw [h_allInRange, Codec.window_rest_eq_of_eq _ _ rfl (by assumption),
      Codec.take_reader_sub _ _ (by assumption) (by assumption) (by omega)] at hrange
    have hdash := h_findByte_2.2
    rw [take_reader_sub_eq _ _ (by assumption) (by omega) (by omega) (by omega)] at hdash
    have hcrange := eq_true_of_not_bang_eq h_else_5
    rw [h_allInRange_2, Codec.window_rest_eq_of_eq _ _ (by assumption) (by assumption),
      window_rest_advance_and (by assumption), Codec.take_reader_rem _ _ (by assumption),
      List.drop_drop] at hcrange
    rw [hspec]
    refine
      ⟨_,
        bannerBodySpec_of_rest hbodyMax (by omega) hsp (by assumption) (by assumption) (by omega)
          (by omega) ?_ ?_,
        ?_⟩
    · exact
        (all_software_iff _).mpr
          ⟨all_range_of_rest
              (by
                first
                | rfl
                | assumption)
              (by
                first
                | rfl
                | assumption)
              (by omega) (by omega) hrange,
            takeWhile_ne_eq_of_rest_rev_len
              (by
                first
                | rfl
                | assumption)
              (by
                first
                | rfl
                | assumption)
              (by omega) (by omega)
              ((Codec.window_sub_bounds_of_slice_eq _ _ (Eq.symm (by assumption))).2.2.1) (by omega)
              hdash (by omega)⟩
    · intro _
      exact
        (all_comment_iff _).mpr
          (all_range_drop_of_rest
            (by
              first
              | rfl
              | assumption)
            (by
              first
              | rfl
              | assumption)
            (by omega) (by omega) hcrange)
    · dsimp only at *
      rw [window_rest_len_eq _ (by assumption)
          (Codec.window_sub_bounds_of_slice_eq _ _ (Eq.symm (by assumption))).2.2.1] at hbodyEq ⊢
      rw [hbodyEq, List.take_take, Nat.min_eq_left (by omega), if_pos (by omega), if_pos (by omega)]
      simp only [bannerPrefixLen, BannerSpec.mk.injEq, Option.some.injEq, true_and]
      exact drop_take_eq_of_eq (by omega)
  case
    post.else.ok.ok.else.else.else.else =>
    refine ⟨⟨fun _ => ?_, (fun h => nomatch h)⟩, fun _ h => nomatch h⟩
    have hline := h_stripLineEnd.1.1 h_ok
    have htag := h_expectTag.1.1 h_ok_2
    rw [window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)] at hline
    have hsp := h_findByte.2
    obtain ⟨hspec, hbodyMax, hbodyEq⟩ :=
      bannerSpec_strip_some
        (by
          unfold bannerMaxLen; omega)
        hline htag (by simp [ssh20Prefix, *]) (by assumption) (by assumption) (by omega) (by omega)
    have hrange := eq_true_of_not_bang_eq h_else_3
    rw [h_allInRange, Codec.window_rest_eq_of_eq _ _ rfl (by assumption),
      Codec.take_reader_sub _ _ (by assumption) (by assumption) (by omega)] at hrange
    have hdash := h_findByte_2.2
    rw [take_reader_sub_eq _ _ (by assumption) (by omega) (by omega) (by omega)] at hdash
    rw [hspec]
    refine
      ⟨_,
        bannerBodySpec_of_rest hbodyMax (by omega) hsp (by assumption) (by assumption) (by omega)
          (by omega) ?_
          (fun hlt => by
            rw [window_rest_len_eq _ (by assumption)
                ((Codec.window_sub_bounds_of_slice_eq _ _ (Eq.symm (by assumption))).2.2.1)] at hlt
            omega),
        ?_⟩
    · exact
        (all_software_iff _).mpr
          ⟨all_range_of_rest
              (by
                first
                | rfl
                | assumption)
              (by
                first
                | rfl
                | assumption)
              (by omega) (by omega) hrange,
            takeWhile_ne_eq_of_rest_rev_len
              (by
                first
                | rfl
                | assumption)
              (by
                first
                | rfl
                | assumption)
              (by omega) (by omega)
              ((Codec.window_sub_bounds_of_slice_eq _ _ (Eq.symm (by assumption))).2.2.1) (by omega)
              hdash (by omega)⟩
    · dsimp only at *
      rw [window_rest_len_eq _ (by assumption)
          (Codec.window_sub_bounds_of_slice_eq _ _ (Eq.symm (by assumption))).2.2.1] at hbodyEq ⊢
      rw [hbodyEq, List.take_take, Nat.min_eq_left (by omega), if_neg (by omega), if_neg (by omega)]

private theorem slice_eq_vec_t {α : Type} {x : Slice α} {n m : Nat} {v1 : Vector α n}
    {v2 : Vector α m} (h1 : x.toList = v1.toList) (h2 : v1.toList = v2.toList) :
    x.toList = v2.toList :=
  h1.trans h2

private theorem take_banner_of_writes {o a0 a1 a1' a2 a2' a3 a3' a4 : List UInt8}
    {p b b' : List UInt8} {l0 l1 l1' l2 l2' l3 l3' l4 : Nat} (hp : p = ssh20Prefix) (hb : b' = b)
    (hl0 : l0 = 0) (hw1 : a1.take l1 = a0.take l0 ++ p) (hl1 : l1 = l0 + p.length) (he1 : a1' = a1)
    (h1 : l1' = l1) (hw2 : a2.take l2 = a1'.take l1' ++ b') (hl2 : l2 = l1' + b'.length)
    (he2 : a2' = a2) (h2 : l2' = l2) (hw3 : a3.take l3 = a2'.take l2' ++ [13]) (hl3 : l3 = l2' + 1)
    (he3 : a3' = a3) (h3 : l3' = l3) (hw4 : a4.take l4 = a3'.take l3' ++ [10]) (hl4 : l4 = l3' + 1)
    (ho : o = a4) : o.take (10 + b.length) = ssh20Prefix ++ b ++ [13, 10] := by
  subst he1 he2 he3 h1 h2 h3 ho hl0
  rw [hp, hb] at *
  have hlen : ssh20Prefix.length = 8 := rfl
  rw [show 10 + b.length = l4 by omega, hw4, hw3, hw2, hw1]
  simp [List.append_assoc]

private theorem take_packet_of_writes {o a0 a1 a1' a2 a2' a3 a3' a4 : List UInt8}
    {hdr pay pay' pad pad' : List UInt8} {pb : UInt8} {l0 l1 l1' l2 l2' l3 l3' l4 : Nat}
    (hl0 : l0 = 0) (hw1 : a1.take l1 = a0.take l0 ++ hdr) (hl1 : l1 = l0 + 4) (he1 : a1' = a1)
    (h1 : l1' = l1) (hw2 : a2.take l2 = a1'.take l1' ++ [pb]) (hl2 : l2 = l1' + 1) (he2 : a2' = a2)
    (h2 : l2' = l2) (hw3 : a3.take l3 = a2'.take l2' ++ pay') (hl3 : l3 = l2' + pay'.length)
    (he3 : a3' = a3) (h3 : l3' = l3) (hw4 : a4.take l4 = a3'.take l3' ++ pad')
    (hl4 : l4 = l3' + pad'.length) (hpay : pay' = pay) (hpad : pad' = pad) (ho : o = a4) :
    o.take (4 + (1 + pay.length + pad.length)) = hdr ++ pb :: (pay ++ pad) := by
  subst he1 he2 he3 h1 h2 h3 ho hl0 hpay hpad
  rw [show 4 + (1 + pay'.length + pad'.length) = l4 by omega, hw4, hw3, hw2, hw1]
  simp [List.append_assoc]

private theorem banner_pre_len {x p : Slice UInt8} {v : Vector UInt8 8} {lo hi : Nat}
    (hx : x.toList = v.toList) (hlo : lo = 0) (hle : ¬hi < 10 + p.toList.length) :
    lo + x.toList.length ≤ hi := by
  have : x.toList.length = 8 := by rw [hx, Vector.length_toList]
  omega

private theorem banner_pre_2 {x p b : Slice UInt8} {v : Vector UInt8 8} {l0 l1 hi : Nat}
    (h0 : l0 = 0) (hl : l1 = l0 + p.toList.length) (hp : p.toList = v.toList)
    (hx : x.toList = b.toList) (hle : ¬hi < 10 + b.toList.length) : l1 + x.toList.length ≤ hi := by
  have h8 : p.toList.length = 8 := by rw [hp, Vector.length_toList]
  have hb := congrArg List.length hx
  omega

private theorem banner_pre_3 {p b body : Slice UInt8} {v : Vector UInt8 8} {l0 l1 l2 hi : Nat}
    (h0 : l0 = 0) (h1 : l1 = l0 + p.toList.length) (h2 : l2 = l1 + b.toList.length)
    (hp : p.toList = v.toList) (hb : b.toList = body.toList) (hle : ¬hi < 10 + body.toList.length) :
    l2 + 1 ≤ hi := by
  have h8 : p.toList.length = 8 := by rw [hp, Vector.length_toList]
  have hbl := congrArg List.length hb
  omega

private theorem banner_pre_4 {p b body : Slice UInt8} {v : Vector UInt8 8} {l0 l1 l2 l3 hi : Nat}
    (h0 : l0 = 0) (h1 : l1 = l0 + p.toList.length) (h2 : l2 = l1 + b.toList.length)
    (h3 : l3 = l2 + 1) (hp : p.toList = v.toList) (hb : b.toList = body.toList)
    (hle : ¬hi < 10 + body.toList.length) : l3 + 1 ≤ hi := by
  have h8 : p.toList.length = 8 := by rw [hp, Vector.length_toList]
  have hbl := congrArg List.length hb
  omega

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
    (result = err () → out.len < 10 + body.len) :
  Result Unit usize := do
  let total := 10 + body.len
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
    try
      simp only [formatBanner.Pre, Codec.writeBytes.Pre, Codec.writeBytes.Post, Codec.writeU8.Pre,
        Codec.writeU8.Post, Window.pos, Window.end, Slice.len, Slice.toList_toVector,
        Slice.toList_ofVector, Vector.length_toList, Scalar.toNat, Scalar.bound, Nat.zero_add,
        Nat.add_zero, Nat.sub_zero, sizeMax_eq, Nat.le_refl, Nat.zero_le, true_and, and_self,
        ↓reduceIte, decide_eq_true_eq] at *
  all_goals
    try
      first
      | exact trivial
      | exact Nat.zero_le _
      | exact Nat.le_refl _
      | exact window_lo_le_hi _
      | exact window_lo_hi_le _
      | exact window_lo_hi_max _
      | exact Slice.bounded _
      | exact Codec.slice_le_max _
      | exact Codec.slice_bounds_self _
      | exact Codec.slice_bounds_zero_self _
      | exact Codec.window_bounds_of_slice_eq _ (by assumption)
      | exact Codec.window_bounds_of_slice_eq _ (Eq.symm (by assumption))
      | exact Codec.window_bounds_of_vec_eq _ _ (by assumption)
      | exact Codec.window_sub_bounds_of_slice_eq _ _ (by assumption)
      | exact Codec.window_sub_bounds_of_slice_eq _ _ (Eq.symm (by assumption))
      | exact Codec.window_sub_bounds_of_vec_eq _ _ _ (by assumption)
      | exact Codec.window_start_bounds_of_slice_eq _ (by assumption)
      | exact Codec.window_start_sub_bounds_of_slice_eq _ _ (by assumption)
      | exact Codec.window_sub_bounds _ _
      | exact Codec.window_sub_eq_bounds _ _ (by assumption) _
      | exact Codec.window_nested_sub_eq_bounds _ _ _ (by assumption) _
      | exact Codec.slice_len_eq_pair (by assumption)
      | exact Codec.slice_len_eq_vec _ (by assumption)
      | exact Codec.slice_ofVector_bounds _ (by assumption)
      | exact Codec.add_le_of_slice_eq (by assumption) (by omega)
      | exact Codec.add_le_of_slice_eq (Eq.symm (by assumption)) (by omega)
      | decide
      | omega
  all_goals
    try (
        fail_if_success show formatBanner.Post _ _ _ _
        fail_if_success show _ → _
        fail_if_success show ∀ _, _
        fail_if_success show (∀ _, _) ∧ _
        first
        | exact (Codec.window_bounds_of_slice_eq _ (by assumption)).2
        | exact (Codec.window_bounds_of_slice_eq _ (Eq.symm (by assumption))).2
        | exact (Codec.window_sub_bounds_of_slice_eq _ _ (by assumption)).2
        | exact (Codec.window_sub_bounds_of_slice_eq _ _ (Eq.symm (by assumption))).2
        | exact (Codec.window_bounds_of_vec_eq _ _ (by assumption)).2
        | exact (Codec.window_sub_bounds_of_vec_eq _ _ _ (by assumption)).2
        | exact window_bounds_3_vec _ _ (by assumption)
        | exact window_sub_bounds_3_vec _ _ _ (by assumption)
        | exact slice_len_eq_of_vec _ (by assumption)
        | exact window_lo_hi_max_vec3 _ _ (by assumption) (by assumption) (by assumption)
        | exact slice_len_vec_to_out _ (by assumption) (by assumption) (by assumption)
        | exact congrArg List.length (by assumption)
        | ( rw [Slice.toList_ofVector, Vector.length_toList]
            exact congrArg List.length (by assumption))
        | exact banner_pre_len (by assumption) (by omega) (by omega)
        | exact banner_pre_2 (by omega) (by omega) (by assumption) (by assumption) (by omega)
        |
          exact
            banner_pre_3 (by omega) (by omega) (by omega) (by assumption) (by assumption) (by omega)
        |
          exact
            banner_pre_4 (by omega) (by omega) (by omega) (by omega) (by assumption) (by assumption)
              (by omega)
        | ( exfalso
            exact absurd trivial (by assumption))
        | ( exfalso
            exact banner_obl_false h_pre (by assumption))
        | ( simp only [Vector.toList_mk] at *
            have h8 :=
              congrArg List.length
                (by assumption : _ = ([83, 83, 72, 45, 50, 46, 48, 45] : List UInt8))
            simp only [List.length_cons, List.length_nil] at h8
            try have hb := congrArg List.length (by assumption : _ = body.toList)
            omega))
  case post.then =>
    refine ⟨⟨(fun _ h => nomatch h), fun _ => ?_⟩, fun _ _ => rfl⟩
    omega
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
    exact
      take_banner_of_writes (by assumption) (by assumption) (by omega) hw1 hl1
        (slice_eq_vec_t (by assumption) (by assumption)) (by omega) hw2 hl2
        (slice_eq_vec_t (by assumption) (by assumption)) (by omega) hw3 hl3
        (slice_eq_vec_t (by assumption) (by assumption)) (by omega) hw4 hl4 (by assumption)

/-! ## Binary packet codec implementations -/

-- Compute the minimum RFC 4253 padding length (at least 4)
-- for `payloadLen` bytes so the packet aligns to 8 bytes.
set_option mp.autoProve false in
public mp def minPadForLen (payloadLen : usize) requires payloadLen ≤ maxPayloadLen ensures
  result = minPadFor payloadLen : usize := 11 - payloadLen % 8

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
    try
      simp only [Codec.writeBE4.Pre, Codec.writeBE4.Post, Codec.writeU8.Pre, Codec.writeU8.Post,
        Codec.writeBytes.Pre, Codec.writeBytes.Post, Window.pos, Window.end, Slice.len,
        Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList, Scalar.toNat,
        Scalar.bound, id_eq, bne_iff_ne, Nat.zero_add, Nat.add_zero, Nat.sub_zero,
        UInt64.toNat_ofNat', sizeMax_eq, Nat.le_refl, Nat.zero_le, true_and, and_self, ↓reduceIte,
        decide_eq_true_eq] at *
  all_goals
    try
      first
      | exact trivial
      | exact Nat.zero_le _
      | exact Nat.le_refl _
      | exact window_lo_le_hi _
      | exact window_lo_hi_le _
      | exact window_lo_hi_max _
      | exact Slice.bounded _
      | exact Codec.slice_le_max _
      | exact Codec.slice_bounds_self _
      | exact Codec.slice_bounds_zero_self _
      | exact Codec.window_bounds_of_slice_eq _ (by assumption)
      | exact Codec.window_bounds_of_slice_eq _ (Eq.symm (by assumption))
      | exact Codec.window_bounds_of_vec_eq _ _ (by assumption)
      | exact Codec.window_sub_bounds_of_slice_eq _ _ (by assumption)
      | exact Codec.window_sub_bounds_of_slice_eq _ _ (Eq.symm (by assumption))
      | exact Codec.window_sub_bounds_of_vec_eq _ _ _ (by assumption)
      | exact Codec.window_start_bounds_of_slice_eq _ (by assumption)
      | exact Codec.window_start_sub_bounds_of_slice_eq _ _ (by assumption)
      | exact Codec.window_sub_bounds _ _
      | exact Codec.window_sub_eq_bounds _ _ (by assumption) _
      | exact Codec.window_nested_sub_eq_bounds _ _ _ (by assumption) _
      | exact Codec.slice_len_eq_pair (by assumption)
      | exact Codec.slice_len_eq_vec _ (by assumption)
      | exact Codec.slice_ofVector_bounds _ (by assumption)
      | exact Codec.add_le_of_slice_eq (by assumption) (by omega)
      | exact Codec.add_le_of_slice_eq (Eq.symm (by assumption)) (by omega)
      | decide
      | omega
  all_goals
    try (
        fail_if_success show encodePacket.Post _ _ _ _ _
        fail_if_success show _ → _
        fail_if_success show ∀ _, _
        fail_if_success show (∀ _, _) ∧ _
        first
        | exact (Codec.window_bounds_of_slice_eq _ (by assumption)).2
        | exact (Codec.window_bounds_of_slice_eq _ (Eq.symm (by assumption))).2
        | exact (Codec.window_sub_bounds_of_slice_eq _ _ (by assumption)).2
        | exact (Codec.window_sub_bounds_of_slice_eq _ _ (Eq.symm (by assumption))).2
        | exact (Codec.window_bounds_of_vec_eq _ _ (by assumption)).2
        | exact (Codec.window_sub_bounds_of_vec_eq _ _ _ (by assumption)).2
        | exact window_bounds_3_vec _ _ (by assumption)
        | exact window_sub_bounds_3_vec _ _ _ (by assumption)
        | exact slice_len_eq_of_vec _ (by assumption)
        | exact window_lo_hi_max_vec3 _ _ (by assumption) (by assumption) (by assumption)
        | exact slice_len_vec_to_out _ (by assumption) (by assumption) (by assumption)
        | exact congrArg List.length (by assumption)
        | ( rw [Slice.toList_ofVector, Vector.length_toList]
            exact congrArg List.length (by assumption))
        | ( exfalso
            exact absurd trivial (by assumption))
        | ( exfalso
            omega)
        | ( have h1 := congrArg List.length (by assumption : _ = payload.toList)
            have h2 := congrArg List.length (by assumption : _ = padding.toList)
            omega)
        | ( simp only [Vector.toList_mk, List.length_cons, List.length_nil] at *
            omega))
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
    exact
      take_packet_of_writes (by omega) hw1 hl1 (slice_eq_vec_t (by assumption) (by assumption))
        (by omega) hw2 hl2 (slice_eq_vec_t (by assumption) (by assumption)) (by omega) hw3 hl3
        (slice_eq_vec_t (by assumption) (by assumption)) (by omega) hw4 hl4 (by assumption)
        (by assumption) (by assumption)
  case post.then =>
    exact
      ⟨(fun _ h => nomatch h), fun _ =>
        Or.inl
          (by
            simp only [PacketSpec.Wf, minPaddingLen, maxPaddingLen, minPacketLen, maxPacketLen,
              packetBlockSize]
            omega)⟩
  case post.else.then =>
    exact
      ⟨(fun _ h => nomatch h), fun _ =>
        Or.inl
          (by
            simp only [PacketSpec.Wf, minPaddingLen, maxPaddingLen, minPacketLen, maxPacketLen,
              packetBlockSize]
            omega)⟩
  case post.else.else.then =>
    exact
      ⟨(fun _ h => nomatch h), fun _ =>
        Or.inl
          (by
            simp only [PacketSpec.Wf, minPaddingLen, maxPaddingLen, minPacketLen, maxPacketLen,
              packetBlockSize]
            omega)⟩
  case post.else.else.else.then =>
    exact
      ⟨(fun _ h => nomatch h), fun _ =>
        Or.inl
          (by
            simp only [PacketSpec.Wf, minPaddingLen, maxPaddingLen, minPacketLen, maxPacketLen,
              packetBlockSize]
            omega)⟩
  case post.else.else.else.else.then =>
    exact
      ⟨(fun _ h => nomatch h), fun _ =>
        Or.inl
          (by
            simp only [PacketSpec.Wf, minPaddingLen, maxPaddingLen, minPacketLen, maxPacketLen,
              packetBlockSize]
            omega)⟩
  case post.else.else.else.else.else.then =>
    exact
      ⟨(fun _ h => nomatch h), fun _ =>
        Or.inl
          (by
            simp only [PacketSpec.Wf, minPaddingLen, maxPaddingLen, minPacketLen, maxPacketLen,
              packetBlockSize]
            omega)⟩
  case post.else.else.else.else.else.else.then =>
    exact ⟨(fun _ h => nomatch h), fun _ => Or.inr (by omega)⟩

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

private theorem packetWireSpec_of_be4_u8_none {wire : List UInt8} {x1 x2 : Slice UInt8}
    {l1 h1 l2 h2 : Nat} {w1 : Window l1 h1} {w2 : Window l2 h2} {pktLen : Nat}
    (hb :
      minPacketLen ≤ wire.length ∧ wire.length ≤ maxPacketLen ∧ wire.length % packetBlockSize = 0)
    (hbe4 : Parser.be4 wire = some (pktLen, Window.rest x2 w2))
    (hu8 : Parser.u8 (Window.rest x1 w1) = none) (hx1 : x1.toList = wire) (hx2 : x2.toList = wire)
    (hlo : w1.lo = w2.lo) (hhi : w1.hi = w2.hi) : packetWireSpec wire = none := by
  rw [packetWireSpec, ite_eq_left hb, hbe4]
  dsimp only
  rw [window_rest_eq_pair hx2 hx1 hlo.symm hhi.symm, hu8]

private theorem packetWireSpec_of_be4_u8_some {wire : List UInt8} {x1 x2 : Slice UInt8}
    {l1 h1 l2 h2 lb hb' : Nat} {w1 : Window l1 h1} {w2 : Window l2 h2} {b : Window lb hb'}
    {pktLen : Nat} {padByte : UInt8}
    (hb :
      minPacketLen ≤ wire.length ∧ wire.length ≤ maxPacketLen ∧ wire.length % packetBlockSize = 0)
    (hbe4 : Parser.be4 wire = some (pktLen, Window.rest x2 w2))
    (hu8 : Parser.u8 (Window.rest x1 w1) = some (padByte, Window.rest x1 b))
    (hx1 : x1.toList = wire) (hx2 : x2.toList = wire) (hlo : w1.lo = w2.lo) (hhi : w1.hi = w2.hi) :
    packetWireSpec wire =
      if
          minPacketBodyLen ≤ pktLen ∧
            4 + pktLen = wire.length ∧
            minPaddingLen ≤ padByte.toNat ∧ 1 + padByte.toNat ≤ pktLen then
        some
          ⟨(Window.rest x1 b).take (pktLen - 1 - padByte.toNat),
            (Window.rest x1 b).drop (pktLen - 1 - padByte.toNat)⟩
      else none := by
  rw [window_rest_eq_pair hx2 hx1 hlo.symm hhi.symm] at hbe4
  rw [(Parser.u8_eq_some _ _ _).mp hu8] at hbe4
  exact packetWireSpec_of_parts hb hbe4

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

mp prove decodePacket by
  mp_vcgen
  all_goals
    try (
        fail_if_success show decodePacket.Post _ _ _ _
        fail_if_success show _ ∧ (_ → _)
        simp only [Codec.readBE4.Pre, Codec.readU8.Pre, Codec.copyToSlice.Pre, Codec.readBE4.Post,
          Codec.readU8.Post, Codec.copyToSlice.Post, Slice.len, Slice.toList_toVector,
          Slice.toList_ofVector, Vector.length_toList, Window.rest_length_of_slice, Scalar.toNat,
          id_eq, bne_iff_ne, Nat.zero_add, Nat.add_zero, Nat.sub_zero, sizeMax_eq, and_self,
          ↓reduceIte, decide_eq_true_eq] at *
        first
        | exact trivial
        | exact Codec.slice_le_max _
        | exact Codec.slice_bounds_self _
        | exact Codec.slice_bounds_zero_self _
        | exact Codec.window_bounds_of_slice_eq _ (by assumption)
        | exact Codec.window_bounds_of_slice_eq _ (Eq.symm (by assumption))
        | exact Codec.window_sub_bounds_of_slice_eq _ _ (by assumption)
        | exact Codec.window_sub_bounds_of_slice_eq _ _ (Eq.symm (by assumption))
        | exact Codec.window_sub_bounds _ _
        | exact Codec.window_sub_eq_bounds _ _ (by assumption) _
        | exact Codec.window_nested_sub_eq_bounds _ _ _ (by assumption) _
        | exact Codec.slice_len_eq_pair (by assumption)
        | exact Codec.slice_ofVector_bounds _ (by assumption)
        | exact fun _ h => Result.noConfusion h
        |
          exact
            (fun r w ht hn => Codec.take_reader_bounds r w hn ht rfl rfl) _ _ (by assumption)
              (by omega)
        | (apply window_add_bounds _ _; omega)
        | (apply window_add_bounds_sub _ _ _; omega)
        | omega)
  all_goals try simp only [Codec.readBE4.Pre, Codec.readU8.Pre, Codec.copyToSlice.Pre]
  all_goals
    try
      simp only [decodePacket.Post, Codec.readBE4.Post, Codec.readU8.Post, Codec.copyToSlice.Post,
        Slice.len, Slice.toList_toVector, Slice.toList_ofVector, Window.rest_length_of_slice,
        Scalar.toNat, id_eq, bne_iff_ne, Nat.zero_add, Nat.add_zero, Nat.sub_zero, and_self,
        ↓reduceIte, decide_eq_true_eq] at *
  case obligation.else.else.else.ok =>
    exfalso
    have hlt := UInt64.lt_iff_toNat_lt.mp (h_readBE4.1.1 _ h_ok).2
    rw [show (2 ^ 32 : UInt64).toNat = 4294967296 from by decide] at hlt
    simp only [sizeMax_eq] at *
    omega
  case obligation.else.else.else.ok.ok.else.else.else =>
    exact absurd u8_add_one_lt_bound (by assumption)
  case obligation.else.else.else.ok.ok.else.else.else.else.else =>
    exfalso
    have hbe4 := (h_readBE4.1.1 _ h_ok).1
    have hu8 := h_readU8.1.1 _ h_ok_2
    rw [window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)] at hbe4
    have ⟨_, _⟩ := be4_u8_body_len hbe4 hu8 (by assumption) (by assumption) (by omega) (by omega)
    have := window_lo_hi_max w
    simp only [Scalar.bound, sizeMax_eq] at *
    omega
  case obligation.else.else.else.ok.ok.else.else.else.else.else =>
    exfalso
    have hbe4 := (h_readBE4.1.1 _ h_ok).1
    have hu8 := h_readU8.1.1 _ h_ok_2
    rw [window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)] at hbe4
    have ⟨_, _⟩ := be4_u8_body_len hbe4 hu8 (by assumption) (by assumption) (by omega) (by omega)
    have := window_lo_hi_max w
    simp only [Scalar.bound, sizeMax_eq] at *
    omega
  case post.else.else.else.ok.ok.else.else.else.else.else =>
    have hbe4 := (h_readBE4.1.1 _ h_ok).1
    have hu8 := h_readU8.1.1 _ h_ok_2
    rw [window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)] at hbe4
    have ⟨_, _⟩ := be4_u8_body_len hbe4 hu8 (by assumption) (by assumption) (by omega) (by omega)
    have := window_lo_hi_max w
    simp only [sizeMax_eq] at *
    exact ⟨by omega, by omega, by omega, by omega⟩
  case post.else.else.else.ok.ok.else.else.else.else.else =>
    have hbe4 := (h_readBE4.1.1 _ h_ok).1
    have hu8 := h_readU8.1.1 _ h_ok_2
    rw [window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)] at hbe4
    have ⟨_, _⟩ := be4_u8_body_len hbe4 hu8 (by assumption) (by assumption) (by omega) (by omega)
    have := window_lo_hi_max w
    exact take_reader_bounds_0 _ (by assumption) (by assumption) (by omega)
  case post.else.else.else.ok.ok.else.else.else.else.else =>
    have hbe4 := (h_readBE4.1.1 _ h_ok).1
    have hu8 := h_readU8.1.1 _ h_ok_2
    rw [window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)] at hbe4
    have ⟨_, _⟩ := be4_u8_body_len hbe4 hu8 (by assumption) (by assumption) (by omega) (by omega)
    exact window_in_sub_bounds (by assumption) (by assumption) (by assumption) (by omega)
  case post.then =>
    refine ⟨⟨(fun _ h => nomatch h), fun _ => Or.inl ?_⟩, fun _ _ => trivial⟩
    rw [packetWireSpec, ite_eq_right]
    simp only [minPacketLen, maxPacketLen, packetBlockSize]
    omega
  case post.else.then =>
    refine ⟨⟨(fun _ h => nomatch h), fun _ => Or.inl ?_⟩, fun _ _ => trivial⟩
    rw [packetWireSpec, ite_eq_right]
    simp only [minPacketLen, maxPacketLen, packetBlockSize]
    omega
  case
    post.else.else.then =>
    refine ⟨⟨(fun _ h => nomatch h), fun _ => Or.inl ?_⟩, fun _ _ => trivial⟩
    rw [packetWireSpec, ite_eq_right]
    simp only [minPacketLen, maxPacketLen, packetBlockSize]
    omega
  case
    post.else.else.else.err =>
    refine ⟨⟨(fun _ h => nomatch h), fun _ => Or.inl ?_⟩, fun _ _ => trivial⟩
    have hnone := h_readBE4.1.2 h_err
    rw [window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)] at hnone
    rw [packetWireSpec, ite_eq_left, hnone]
    simp only [minPacketLen, maxPacketLen, packetBlockSize]
    exact ⟨by omega, by omega, by omega⟩
  case
    post.else.else.else.ok.err =>
    refine ⟨⟨(fun _ h => nomatch h), fun _ => Or.inl ?_⟩, fun _ _ => trivial⟩
    have hbe4 := (h_readBE4.1.1 _ h_ok).1
    have hnone := h_readU8.1.2 h_err
    rw [window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)] at hbe4
    have hb :
      minPacketLen ≤ wire.toList.length ∧
        wire.toList.length ≤ maxPacketLen ∧ wire.toList.length % packetBlockSize = 0 := by
      simp only [minPacketLen, maxPacketLen, packetBlockSize]
      exact ⟨by omega, by omega, by omega⟩
    exact
      packetWireSpec_of_be4_u8_none hb hbe4 hnone (by assumption) (by assumption) (by omega)
        (by omega)
  case
    post.else.else.else.ok.ok.then =>
    refine ⟨⟨(fun _ h => nomatch h), fun _ => Or.inl ?_⟩, fun _ _ => trivial⟩
    have hbe4 := (h_readBE4.1.1 _ h_ok).1
    have hu8 := h_readU8.1.1 _ h_ok_2
    rw [window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)] at hbe4
    have hb :
      minPacketLen ≤ wire.toList.length ∧
        wire.toList.length ≤ maxPacketLen ∧ wire.toList.length % packetBlockSize = 0 := by
      simp only [minPacketLen, maxPacketLen, packetBlockSize]
      exact ⟨by omega, by omega, by omega⟩
    rw [packetWireSpec_of_be4_u8_some hb hbe4 hu8 (by assumption) (by assumption) (by omega)
        (by omega)]
    exact
      ite_eq_right
        (by
          simp only [minPacketBodyLen, minPaddingLen]; omega)
  case
    post.else.else.else.ok.ok.else.then =>
    refine ⟨⟨(fun _ h => nomatch h), fun _ => Or.inl ?_⟩, fun _ _ => trivial⟩
    have hbe4 := (h_readBE4.1.1 _ h_ok).1
    have hu8 := h_readU8.1.1 _ h_ok_2
    rw [window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)] at hbe4
    have hb :
      minPacketLen ≤ wire.toList.length ∧
        wire.toList.length ≤ maxPacketLen ∧ wire.toList.length % packetBlockSize = 0 := by
      simp only [minPacketLen, maxPacketLen, packetBlockSize]
      exact ⟨by omega, by omega, by omega⟩
    rw [packetWireSpec_of_be4_u8_some hb hbe4 hu8 (by assumption) (by assumption) (by omega)
        (by omega)]
    exact
      ite_eq_right
        (by
          simp only [minPacketBodyLen, minPaddingLen]; omega)
  case
    post.else.else.else.ok.ok.else.else.then =>
    refine ⟨⟨(fun _ h => nomatch h), fun _ => Or.inl ?_⟩, fun _ _ => trivial⟩
    have hbe4 := (h_readBE4.1.1 _ h_ok).1
    have hu8 := h_readU8.1.1 _ h_ok_2
    rw [window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)] at hbe4
    have hb :
      minPacketLen ≤ wire.toList.length ∧
        wire.toList.length ≤ maxPacketLen ∧ wire.toList.length % packetBlockSize = 0 := by
      simp only [minPacketLen, maxPacketLen, packetBlockSize]
      exact ⟨by omega, by omega, by omega⟩
    rw [packetWireSpec_of_be4_u8_some hb hbe4 hu8 (by assumption) (by assumption) (by omega)
        (by omega)]
    exact
      ite_eq_right
        (by
          simp only [minPacketBodyLen, minPaddingLen]; omega)
  case
    post.else.else.else.ok.ok.else.else.else.then =>
    refine ⟨⟨(fun _ h => nomatch h), fun _ => Or.inl ?_⟩, fun _ _ => trivial⟩
    have hbe4 := (h_readBE4.1.1 _ h_ok).1
    have hu8 := h_readU8.1.1 _ h_ok_2
    rw [window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)] at hbe4
    have hb :
      minPacketLen ≤ wire.toList.length ∧
        wire.toList.length ≤ maxPacketLen ∧ wire.toList.length % packetBlockSize = 0 := by
      simp only [minPacketLen, maxPacketLen, packetBlockSize]
      exact ⟨by omega, by omega, by omega⟩
    rw [packetWireSpec_of_be4_u8_some hb hbe4 hu8 (by assumption) (by assumption) (by omega)
        (by omega)]
    exact
      ite_eq_right
        (by
          simp only [minPacketBodyLen, minPaddingLen]; omega)
  case
    post.else.else.else.ok.ok.else.else.else.else.then =>
    refine ⟨⟨(fun _ h => nomatch h), fun _ => Or.inr ?_⟩, fun _ _ => trivial⟩
    have hbe4 := (h_readBE4.1.1 _ h_ok).1
    have hu8 := h_readU8.1.1 _ h_ok_2
    rw [window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)] at hbe4
    have ⟨hbl, hw2len⟩ :=
      be4_u8_body_len hbe4 hu8 (by assumption) (by assumption) (by omega) (by omega)
    have hb :
      minPacketLen ≤ wire.toList.length ∧
        wire.toList.length ≤ maxPacketLen ∧ wire.toList.length % packetBlockSize = 0 := by
      simp only [minPacketLen, maxPacketLen, packetBlockSize]
      exact ⟨by omega, by omega, by omega⟩
    refine
      ⟨_, by
        rw [packetWireSpec_of_be4_u8_some hb hbe4 hu8 (by assumption) (by assumption) (by omega)
            (by omega),
          ite_eq_left
            (by
              simp only [minPacketBodyLen, minPaddingLen]
              exact ⟨by omega, by omega, by omega, by omega⟩)],
        ?_⟩
    rw [List.length_take, Nat.min_eq_left (by omega)]
    omega
  case
    post.else.else.else.ok.ok.else.else.else.else.else.err =>
    refine ⟨⟨(fun _ h => nomatch h), fun _ => Or.inr ?_⟩, fun _ _ => ?_⟩
    · have hcp := h_copyToSlice.1.2 h_err
      have hbe4 := (h_readBE4.1.1 _ h_ok).1
      have hu8 := h_readU8.1.1 _ h_ok_2
      rw [window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)] at hbe4
      have ⟨_hbl, hw2len⟩ :=
        be4_u8_body_len hbe4 hu8 (by assumption) (by assumption) (by omega) (by omega)
      have hb :
        minPacketLen ≤ wire.toList.length ∧
          wire.toList.length ≤ maxPacketLen ∧ wire.toList.length % packetBlockSize = 0 := by
        simp only [minPacketLen, maxPacketLen, packetBlockSize]
        exact ⟨by omega, by omega, by omega⟩
      refine
        ⟨_, by
          rw [packetWireSpec_of_be4_u8_some hb hbe4 hu8 (by assumption) (by assumption) (by omega)
              (by omega),
            ite_eq_left
              (by
                simp only [minPacketBodyLen, minPaddingLen]
                exact ⟨by omega, by omega, by omega, by omega⟩)],
          ?_⟩
      have hpLen := congrArg List.length (by assumption : _ = payloadOut.toList)
      rw [List.length_take, Nat.min_eq_left (by omega)]
      omega
    · exact vec_eq_toVector (by assumption) (h_copyToSlice.2 _ h_err).2 (by assumption)
  case
    post.else.else.else.ok.ok.else.else.else.else.else.ok =>
    refine ⟨⟨fun n hn => ?_, (fun h => nomatch h)⟩, fun _ h => nomatch h⟩
    cases hn
    have ⟨hnEq, hnLe, hout, _⟩ := h_copyToSlice.1.1 _ h_ok_3
    have hbe4 := (h_readBE4.1.1 _ h_ok).1
    have hu8 := h_readU8.1.1 _ h_ok_2
    rw [window_rest_eq_self (d := wire) (by assumption) (by omega) (by omega)] at hbe4
    have ⟨hbl, hw2len⟩ :=
      be4_u8_body_len hbe4 hu8 (by assumption) (by assumption) (by omega) (by omega)
    rw [take_reader_sub_eq _ _ (by assumption) (by omega) (by omega) (by omega)] at hout
    have hb :
      minPacketLen ≤ wire.toList.length ∧
        wire.toList.length ≤ maxPacketLen ∧ wire.toList.length % packetBlockSize = 0 := by
      simp only [minPacketLen, maxPacketLen, packetBlockSize]
      exact ⟨by omega, by omega, by omega⟩
    have hpLen := congrArg List.length (by assumption : _ = payloadOut.toList)
    refine
      ⟨_, by
        rw [packetWireSpec_of_be4_u8_some hb hbe4 hu8 (by assumption) (by assumption) (by omega)
            (by omega),
          ite_eq_left
            (by
              simp only [minPacketBodyLen, minPaddingLen]
              exact ⟨by omega, by omega, by omega, by omega⟩)],
        ?_, by omega, ?_⟩
    · rw [List.length_take, Nat.min_eq_left (by omega)]
      omega
    · exact
        take_list_eq_of_eq (by assumption) hout
          (by
            first
            | rfl
            | assumption)
          (by
            first
            | rfl
            | assumption)
          (by omega) (by omega)

/-- Decoding the slice produced by `encodePacket` recovers `payload` and its byte length. -/
public theorem encodePacket_decodePacket {payload padding out wire payloadOut : Slice UInt8}
    {out' : Arr UInt8 out.len} {payloadOut' : Arr UInt8 payloadOut.len} {n m : Nat}
    (henc : encodePacket.Post payload padding out (ok n) out')
    (hwire : wire.toList = out'.toList.take n)
    (hdec : decodePacket.Post wire payloadOut (ok m) payloadOut') :
    m = payload.toList.length ∧ payloadOut'.toList.take m = payload.toList := by
  obtain ⟨_, _, _, _, hwf, htake⟩ := henc.1.1 n rfl
  obtain ⟨p, hp, rfl, _, hout⟩ := hdec.1.1 m rfl
  rw [show packetWireSpec wire.toList = some ⟨payload.toList, padding.toList⟩ from by
      rw [hwire, htake]; exact packetWireSpec_encodePacketSpec hwf,
    Option.some.injEq] at hp
  cases hp
  exact ⟨rfl, hout⟩

/-! ## Transport state machine implementations -/

set_option mp.autoProve false in
private mp def isGenericByte (b : UInt8) ensures result = isGenericTransport b : Bool := do
  if b == 2 then
    return true
  if b == 3 then
    return true
  if b == 4 then
    return true
  return false

mp prove isGenericByte by
  mp_vcgen
  all_goals simp_all [isGenericByte.Post, isGenericTransport, beq_iff_eq, ← UInt8.toNat_inj]

set_option mp.autoProve false in
private mp def isAuthBodyByte (b : UInt8) ensures
  result = (isUserauthMsg b || isGenericTransport b) : Bool := do
  if isGenericByte b then
    return true
  if b == 6 then
    return true
  if b == 50 then
    return true
  if b == 51 then
    return true
  if b == 53 then
    return true
  if 60 ≤ b then
    if b ≤ 79 then
      return true
  return false

mp prove isAuthBodyByte by
  mp_vcgen
  all_goals
    simp_all [isAuthBodyByte.Post, isGenericByte.Pre, isGenericByte.Post, isUserauthMsg,
      isGenericTransport, beq_iff_eq, ← UInt8.toNat_inj, UInt8.le_iff_toNat_le]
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
    if 30 ≤ msgType then
      if msgType ≤ 49 then
        return ok TransportState.kexExchange
    return err ()
  | .kexExchange =>
    if 30 ≤ msgType then
      if msgType ≤ 49 then
        return ok TransportState.kexExchange
    if msgType == msgNewKeys then
      return ok TransportState.newKeys
    return err ()
  | .newKeys =>
    if msgType == 5 then
      return ok TransportState.userAuth
    if msgType == 6 then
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
    if 80 ≤ msgType then
      if msgType ≤ 127 then
        return ok TransportState.connected
    return err ()

mp prove stepTransport by
  mp_vcgen
  all_goals
    try
      simp_all [stepTransport.Post, isGenericByte.Pre, isGenericByte.Post, isAuthBodyByte.Pre,
        isAuthBodyByte.Post, transportStepSpec, isKexMethodMsg, isGenericTransport, isUserauthMsg,
        isConnectionMsg, beq_iff_eq, ← UInt8.toNat_inj, UInt8.le_iff_toNat_le]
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
