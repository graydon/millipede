module

public import Millipede.Lib.Scan

/-!
# SSH transport and binary packet protocol (RFC 4253)

Specifies and implements the RFC 4253 SSH-2.0 version banner codec, binary packet wire codec,
transport protocol state machine, `uint32`/`string` wire helpers, and constant-time MAC/AEAD
tag verification.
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
      (hasComments = false → bodyLen = softLen) ∧
        (hasComments = true → softLen + 1 ≤ bodyLen)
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
  encodeBE 4 v

/-- Decode a `uint32` from the front of `bs`, returning its value and remaining bytes. -/
@[expose]
public def decodeU32 (bs : List UInt8) : Option (Nat × List UInt8) :=
  if bs.length < 4 then none else some (decodeBE (bs.take 4), bs.drop 4)

/-- Encode an SSH wire `string` as `uint32` length followed by its bytes. -/
@[expose]
public def encodeString (s : List UInt8) : List UInt8 :=
  encodeU32 s.length ++ s

/-- Decode an SSH wire `string` whose length is at most `maxPacketLen`. -/
@[expose]
public def decodeString (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  (decodeU32 bs).bind fun (len, rest) =>
    if len ≤ maxPacketLen ∧ len ≤ rest.length then some (rest.take len, rest.drop len)
    else none

/-- Decoding a `uint32` prefixed to `more` recovers the original value and `more`. -/
public theorem decodeU32_encodeU32 {v : Nat} (hv : v < 2 ^ 32) (more : List UInt8) :
    decodeU32 (encodeU32 v ++ more) = some (v, more) := by
  have hlen : (encodeBE 4 v).length = 4 := by simp [encodeBE]
  simp only [decodeU32, encodeU32, List.length_append, hlen];
  rw [ite_eq_right (by omega), List.take_left' hlen, List.drop_left' hlen, decodeBE_encodeBE,
    Nat.mod_eq_of_lt (by simpa using hv)]

/-- Decoding a wire `string` of at most `maxPacketLen` bytes prefixed to `more` recovers it. -/
public theorem decodeString_encodeString {s more : List UInt8} (hs : s.length ≤ maxPacketLen) :
    decodeString (encodeString s ++ more) = some (s, more) := by
  have hv : s.length < 2 ^ 32 := by
    unfold maxPacketLen at hs; omega
  simp only [decodeString, encodeString, List.append_assoc, decodeU32_encodeU32 hv,
    Option.bind_some, List.length_append];
  rw [ite_eq_left ⟨hs, by omega⟩, List.take_left, List.drop_left]

/-! ## Version banner specification (`bannerSpec`) -/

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
  0x20 ≤ b.toNat && b.toNat ≤ 0x7e

/-- Split banner body bytes at the first ASCII space `' '` (`0x20`). -/
@[expose]
public def splitSpace : List UInt8 → List UInt8 × Option (List UInt8)
  | [] => ([], none)
  | b :: bs =>
    if b == 0x20 then ([], some bs)
    else
      let r := splitSpace bs;
      (b :: r.1, r.2)

/-- Strip trailing `\r\n` or `\n` from an identification line, rejecting missing terminators. -/
@[expose]
public def stripBannerEnd (bs : List UInt8) : Option (List UInt8) :=
  if 2 ≤ bs.length ∧ bs[bs.length - 1]? = some 0x0a then
    if bs[bs.length - 2]? = some 0x0d then some (bs.take (bs.length - 2))
    else some (bs.take (bs.length - 1))
  else if bs.length = 1 ∧ bs[0]? = some 0x0a then some [] else none

/-- Body byte sequence encoded after `"SSH-2.0-"` for a `BannerSpec`. -/
@[expose]
public def bannerBodyBytes (b : BannerSpec) : List UInt8 :=
  b.software ++
    match b.comments with
    | none => []
    | some cs => [0x20] ++ cs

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
  ssh20Prefix ++ bannerBodyBytes b ++ [0x0d, 0x0a]

/-- Specification of RFC 4253 §4.2 banner body validation after `"SSH-2.0-"`. -/
@[expose]
public def bannerBodySpec (body : List UInt8) : Option BannerSpec :=
  if body.length ≤ bannerLineBodyMax then
    let (soft, comm) := splitSpace body
    if
        soft ≠ [] ∧
          soft.all isSoftwareByte = true ∧
          (match comm with
            | none => true
            | some cs => cs.all isCommentByte) =
            true then
      some ⟨soft, comm⟩
    else none
  else none

/-- Specification of RFC 4253 §4.2 banner parsing (`bannerSpec`). -/
@[expose]
public def bannerSpec (wire : List UInt8) : Option BannerSpec :=
  if wire.length ≤ bannerMaxLen then
    (stripBannerEnd wire).bind fun line =>
      if line.length ≥ bannerPrefixLen ∧ line.take bannerPrefixLen = ssh20Prefix then
        bannerBodySpec (line.drop bannerPrefixLen)
      else none
  else none

private theorem splitSpace_of_no_space {p tail : List UInt8} (hp : p.all (· != 0x20) = true) :
    splitSpace (p ++ tail) =
      match tail with
      | [] => (p, none)
      | 0x20 :: cs => (p, some cs)
      | b :: cs => (p ++ (splitSpace (b :: cs)).1, (splitSpace (b :: cs)).2) := by
  induction p with
  | nil =>
    cases tail <;> simp [splitSpace]; rename_i b _; by_cases hb : b = 0x20 <;> simp [hb]
  | cons a _ ih =>
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at hp;
    have hne : (a == 0x20) = false := beq_false_of_ne hp.1;
    simp only [List.cons_append, splitSpace, hne, Bool.false_eq_true, ↓reduceIte, ih hp.2];
    cases tail <;> simp; rename_i b _; by_cases hb : b = 0x20 <;> simp [hb]

private theorem all_no_space_of_software {l : List UInt8} (h : l.all isSoftwareByte = true) :
    l.all (· != 0x20) = true := by
  rw [List.all_eq_true] at h ⊢; intro b hb; have hs := h b hb;
  simp only [isSoftwareByte, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hs;
  exact
    bne_iff_ne.mpr fun heq => by
      subst heq; simp at hs

/-- Every well-formed banner encodes to between 11 and 255 bytes. -/
public theorem encodeBannerSpec_bounds {b : BannerSpec} (hw : b.Wf) :
    bannerPrefixLen + 3 ≤ (encodeBannerSpec b).length ∧
      (encodeBannerSpec b).length ≤ bannerMaxLen := by
  rcases hw with ⟨hne, _, _, hlen⟩; have := List.length_pos_iff.mpr hne;
  unfold bannerPrefixLen bannerBodyMax bannerMaxLen at *;
  cases hc : b.comments <;>
    simp only [encodeBannerSpec, bannerBodyBytes, ssh20Prefix, hc, List.length_append,
      List.length_cons, List.length_nil] at * <;>
    omega

private theorem stripBannerEnd_crlf (line : List UInt8) :
    stripBannerEnd (line ++ [0x0d, 0x0a]) = some line := by
  have h2 : 2 ≤ (line ++ [0x0d, 0x0a]).length := (by simp);
  have ha : (line ++ [0x0d, 0x0a])[(line ++ [0x0d, 0x0a]).length - 1]? = some 0x0a :=
    (by rw [List.getElem?_append_right (by simp)] <;> simp)
  have hd : (line ++ [0x0d, 0x0a])[(line ++ [0x0d, 0x0a]).length - 2]? = some 0x0d :=
    (by rw [List.getElem?_append_right (by simp)] <;> simp)
  unfold stripBannerEnd; rw [ite_eq_left (And.intro h2 ha), ite_eq_left hd]; simp

/-- Parsing an encoded well-formed banner recovers the original `BannerSpec`. -/
public theorem bannerSpec_encodeBannerSpec {b : BannerSpec} (hw : b.Wf) :
    bannerSpec (encodeBannerSpec b) = some b := by
  have hb := encodeBannerSpec_bounds hw; rcases hw with ⟨hne, hsoft, hcomm, hlen⟩;
  have hsplit :=
    splitSpace_of_no_space (tail :=
      match b.comments with
      | none => []
      | some cs => [0x20] ++ cs)
      (all_no_space_of_software hsoft)
  have h8 : ssh20Prefix.length = bannerPrefixLen := rfl;
  have hlenb : (bannerBodyBytes b).length ≤ bannerLineBodyMax := by
    unfold bannerBodyMax bannerLineBodyMax at *; omega
  rw [bannerSpec, ite_eq_left hb.2,
    show encodeBannerSpec b = (ssh20Prefix ++ bannerBodyBytes b) ++ [0x0d, 0x0a] by
      simp [encodeBannerSpec],
    stripBannerEnd_crlf, Option.bind_some,
    ite_eq_left ⟨by simp [ssh20Prefix, bannerPrefixLen], List.take_left' h8⟩,
    List.drop_left' h8,
    bannerBodySpec, ite_eq_left hlenb]
  dsimp only;
  rcases b with ⟨soft, (_ | cs)⟩ <;>
    simp only [bannerBodyBytes, List.append_nil,
      List.singleton_append] at hcomm hsplit hsoft hne ⊢ <;>
    simp_all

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
  encodeU32 (1 + p.payload.length + p.padding.length) ++ [UInt8.ofNat p.padding.length] ++
    p.payload ++
    p.padding

/-- Decode and validate an SSH binary packet (`packetWireSpec`) against RFC 4253 §6 bounds. -/
@[expose]
public def packetWireSpec (wire : List UInt8) : Option PacketSpec :=
  if
      minPacketLen ≤ wire.length ∧
        wire.length ≤ maxPacketLen ∧ wire.length % packetBlockSize = 0 then
    let packetLen := decodeBE (wire.take 4);
    let padLen := (wire.getD 4 0).toNat
    if
        minPacketBodyLen ≤ packetLen ∧
          4 + packetLen = wire.length ∧ minPaddingLen ≤ padLen ∧ 1 + padLen ≤ packetLen then
      let body := wire.drop 5;
      some ⟨body.take (packetLen - 1 - padLen), body.drop (packetLen - 1 - padLen)⟩
    else none
  else none

/-- Every well-formed packet encodes within `minPacketLen..maxPacketLen` and is 8-byte aligned. -/
public theorem encodePacketSpec_bounds {p : PacketSpec} (hw : p.Wf) :
    minPacketLen ≤ (encodePacketSpec p).length ∧
      (encodePacketSpec p).length ≤ maxPacketLen ∧
      (encodePacketSpec p).length % packetBlockSize = 0 := by
  rcases hw with ⟨_, _, hmin, hmax, halign⟩;
  have henc : (encodeU32 (1 + p.payload.length + p.padding.length)).length = 4 := by
    simp [encodeU32, encodeBE]
  simp only [encodePacketSpec, List.length_append, List.length_cons, List.length_nil, henc];
  unfold minPacketLen maxPacketLen packetBlockSize at *; omega

/-- Every decoded packet satisfies the wire bounds and `PacketSpec.Wf`. -/
public theorem packetWireSpec_bounds {wire : List UInt8} {p : PacketSpec}
    (hd : packetWireSpec wire = some p) :
    minPacketLen ≤ wire.length ∧
      wire.length ≤ maxPacketLen ∧ wire.length % packetBlockSize = 0 ∧ p.Wf := by
  unfold packetWireSpec at hd; split at hd <;> try contradiction
  dsimp only at hd; split at hd <;> try contradiction
  cases hd; rename_i hwire _; have := (wire.getD 4 0).toNat_lt;
  unfold PacketSpec.Wf minPaddingLen maxPaddingLen minPacketLen maxPacketLen minPacketBodyLen
    packetBlockSize at *
  simp only [List.length_take, List.length_drop];
  refine ⟨hwire.1, hwire.2.1, hwire.2.2, by omega, by omega, by omega, by omega, ?_⟩
  rw [show
      5 + min (decodeBE (wire.take 4) - 1 - (wire.getD 4 0).toNat) (wire.length - 5) +
          (wire.length - 5 - (decodeBE (wire.take 4) - 1 - (wire.getD 4 0).toNat)) =
        wire.length
      by omega];
  exact hwire.2.2

/-- Decoding an encoded well-formed packet returns the original `PacketSpec`. -/
public theorem packetWireSpec_encodePacketSpec {p : PacketSpec} (hw : p.Wf) :
    packetWireSpec (encodePacketSpec p) = some p := by
  have hb := encodePacketSpec_bounds hw; rcases hw with ⟨hpmin, hpmax, _, hmax, _⟩;
  let pktLen := 1 + p.payload.length + p.padding.length;
  have hencLen : (encodeU32 pktLen).length = 4 := by simp [encodeU32, encodeBE]
  have hwEq :
    encodePacketSpec p =
      encodeU32 pktLen ++ ([UInt8.ofNat p.padding.length] ++ p.payload ++ p.padding) := by
    simp [encodePacketSpec, pktLen, List.append_assoc]
  have hdec : decodeBE ((encodePacketSpec p).take 4) = pktLen := by
    rw [hwEq, List.take_left' hencLen, encodeU32, decodeBE_encodeBE,
      Nat.mod_eq_of_lt
        (by
          unfold maxPacketLen at hmax; omega)]
  have h4 : (encodePacketSpec p)[4]? = some (UInt8.ofNat p.padding.length) := by
    rw [hwEq, List.getElem?_append_right (by omega), hencLen, Nat.sub_self]; rfl
  have hpad : ((encodePacketSpec p).getD 4 0).toNat = p.padding.length := by
    simp only [List.getD_eq_getElem?_getD, h4, Option.getD_some, UInt8.toNat_ofNat'];
    exact
      Nat.mod_eq_of_lt
        (by
          unfold maxPaddingLen at hpmax; omega)
  have hbody : (encodePacketSpec p).drop 5 = p.payload ++ p.padding := by
    rw [show
        encodePacketSpec p =
          (encodeU32 pktLen ++ [UInt8.ofNat p.padding.length]) ++ (p.payload ++ p.padding)
        by simp [encodePacketSpec, pktLen, List.append_assoc],
      List.drop_left' (by simp [hencLen])]
  simp only [packetWireSpec, ite_eq_left hb, hdec, hpad, hbody];
  rw [ite_eq_left
      ⟨by
        unfold minPacketBodyLen minPacketLen at *; omega, by
        rw [hwEq]; simp [List.length_append, hencLen, pktLen]; omega, hpmin, by omega⟩];
  simp [show pktLen - 1 - p.padding.length = p.payload.length by omega]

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
  all_goals cases h; simp [TransportState.rank]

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
  all_goals simp only [transportStepSpec, isKexMethodMsg, Bool.and_eq_true, decide_eq_true_eq];
            repeat rw [ite_eq_right (by omega)]

/-- Connection protocol messages (`80..127`) are rejected in every pre-connection state. -/
public theorem transportStepSpec_rejects_preAuth_conn {s : TransportState} {m : UInt8}
    (hs : s ≠ .connected) (hlo : 80 ≤ m.toNat) (hhi : m.toNat ≤ 127) :
    transportStepSpec s (.packet m) = none := by
  cases s <;> try exact absurd rfl hs
  all_goals
    simp only [transportStepSpec, isKexMethodMsg, isUserauthMsg, isGenericTransport,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq];
    repeat rw [ite_eq_right (by omega)]

/-- Any trace run of `transportMonitor` preserves or advances the phase rank. -/
public theorem transportMonitor_run_mono {s s' : TransportState} {trace : List TransportEvent}
    (h : transportMonitor.run s trace = some s') : s.rank ≤ s'.rank := by
  induction trace generalizing s with
  | nil =>
    cases h; exact Nat.le_refl _
  | cons ev _ ih =>
    rw [Trace.Monitor.run_cons] at h;
    cases hs : transportStepSpec s ev with
    | none => simp [transportMonitor, hs] at h
    | some mid =>
      simp only [transportMonitor, hs, Option.bind_some] at h;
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
    · rw [Trace.Monitor.run_cons] at h;
      cases hs : transportStepSpec s ev with
      | none => simp [transportMonitor, hs] at h
      | some mid =>
        simp only [transportMonitor, hs, Option.bind_some] at h; have := transportStepSpec_mono hs;
        obtain ⟨pref, fin, hp, hr, hk⟩ :=
          transportMonitor_connected_visited_all h (by omega) hhi;
        exact
          ⟨ev :: pref, fin, List.cons_prefix_cons.mpr ⟨rfl, hp⟩, by
            rw [Trace.Monitor.run_cons]; simp [transportMonitor, hs];
            dsimp only [transportMonitor] at hr; exact hr, hk⟩

/-! ## Constant-time MAC and AEAD tag verification (`ctEq`) -/

set_option mp.constantTime true

section ConstantTime

variable {ℓ : Secrecy}

-- Constant-time equality check over `Secret` MAC or AEAD tags, releasing only the final bit.
set_option mp.autoProve false in
public mp def ctEq (expected received : &[Secret UInt8]) requires
  expected.len ≤ maxTagLen ∧ received.len ≤ maxTagLen ensures
  (result = true ↔ expected.toList = received.toList) : Bool :=
    Millipede.Lib.ctEq expected received

mp prove ctEq by
  mp_vcgen
  all_goals mp_norm
  all_goals simp_all [ctEq.Pre, ctEq.Post, Millipede.Lib.ctEq.Pre, Millipede.Lib.ctEq.Post]

end ConstantTime

set_option mp.constantTime false

/-! ## Wire codec implementations -/

-- Write an SSH wire `string` (`uint32` length followed by bytes) to `w`.
set_option mp.autoProve false in
public mp def putString (w : &mut Writer UInt8) (s : &[UInt8]) requires
  s.len ≤ maxPacketLen ∧ w.pos + 4 + s.len ≤ w.end ensures
  w'.written = w.written ++ (encodeString s.toList).map UInt8.toNat ∧ w'.pos = w.pos + 4 + s.len :
  Unit := putLengthPrefixed (&mut w) s

mp prove putString by
  mp_vcgen
  all_goals mp_norm
  all_goals
    simp_all [putString.Pre, putString.Post, putLengthPrefixed.Pre, putLengthPrefixed.Post,
      Slice.len, Window.pos, Window.end, encodeString, encodeU32, List.map_append, Nat.sub_zero]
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
  Result Unit UInt64 := do
  if cr.len < 4 then
    return err ()
  let f : BE4 := ⟨#v[cr[0], cr[1], cr[2], cr[3]]⟩
  cr.advance 4
  return ok (BE4.get f)

mp prove getU32 by
  mp_vcgen
  all_goals
    simp_all [getU32.Post, BE4.get.Post, Window.rest, decodeU32, Slice.len, Slice.toVector,
      Vector.getElem_mk, List.getElem_toArray, Scalar.bound, sizeMax_eq, Scalar.toNat, id_eq,
      Nat.zero_add, Window.start_lo, Window.start_hi]
  all_goals try exact trivial
  all_goals
    try (
        have := cr.inside; have := cr.start.inside; have := cr_data.bounded; have := sizeMax_eq
        try have := of_decide_eq_true h_then
        try have := nat_le_of_decide_lt_false h_else
        omega)
  have := cr.inside; have := cr_data.bounded
  have h4 := nat_le_of_decide_lt_false h_else
  refine
    ⟨UInt64.lt_iff_toNat_lt.mpr
        (by
          rw [show (2 ^ 32 : UInt64).toNat = 4294967296 from rfl]; exact h_get.2),
      by omega, ?_, ?_⟩
  · rw [list_take_take_4 cr_data.toList cr.lo cr.hi (by omega) h4, ← h_get.1]
  · simp [List.drop_take, List.drop_drop, Nat.sub_sub]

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
  Result Unit usize := do
  if cr.len < 4 then
    return err ()
  let len := (BE4.get ⟨#v[cr[0], cr[1], cr[2], cr[3]]⟩).toUsize
  if len > maxPacketLen then
    return err ()
  takeLengthPrefixed (&mut cr) (&mut out)

mp prove getString by
  mp_vcgen
  all_goals mp_norm
  all_goals
    try
      simp only [getString.Post, BE4.get.Post, takeLengthPrefixed.Pre, takeLengthPrefixed.Post,
        Window.rest, Window.len, Slice.len, Vector.toList_mk, Vector.length_toList, Window.start_lo,
        Window.start_hi, Nat.sub_zero, true_and, ↓reduceIte] at *
  all_goals try trivial
  all_goals try have := cr.inside
  all_goals try have := cr.start.inside
  all_goals try have := cr_data.bounded
  all_goals try have := out.bounded
  all_goals try have := sizeMax_eq
  all_goals try simp only [‹_ = cr_data.toList›] at *
  all_goals try simp only [‹_ = out.toList›] at *
  all_goals try omega
  mp_case obligation.else =>
    have : ¬(cr.hi - cr.lo < 4) := fun h => h_else (decide_eq_true h)
    exfalso; omega
  mp_case post.then post.else.then =>
    first
    | omega
    |
      (constructor <;>
          (first
            | trivial
            | (intro _ h; try cases h) <;> exact ⟨rfl, rfl, rfl⟩))
  mp_case post.else.else =>
    first
    | (simp_all <;> omega)
    | ( have hwlo := ‹_ = cr.lo›
        have hwhi := ‹_ = cr.hi›
        have ha := ‹a.toList = _›
        refine
          ⟨fun n hn => ?_, fun h => by
            simpa [ha, hwlo, hwhi, ‹w.lo = _›, ‹w.hi = _›] using h_takeLengthPrefixed.2 h⟩
        obtain ⟨hn_out, _h4n, hdec, hout, hlo, hhi, hrest⟩ := h_takeLengthPrefixed.1 n hn
        have h4 : 4 ≤ cr.hi - cr.lo := by omega
        have hlen : cr.hi ≤ cr_data.toList.length := by omega
        have htake4 :
          ((cr_data.toList.drop cr.lo).take (cr.hi - cr.lo)).take 4 =
            [cr_data.toList[cr.lo]'(by omega), cr_data.toList[cr.lo + 1]'(by omega),
              cr_data.toList[cr.lo + 2]'(by omega), cr_data.toList[cr.lo + 3]'(by omega)] :=
          list_take_take_4 cr_data.toList cr.lo cr.hi hlen h4
        have hn_eq : n = r.toNat := by
          rw [hdec, hwlo, hwhi, htake4]; simpa using h_get.1.symm
        have hn_max : n ≤ maxPacketLen := by
          rw [hn_eq]; simp only [maxPacketLen]; omega
        refine
          ⟨hn_out, ((cr_data.toList.drop cr.lo).take (cr.hi - cr.lo)).drop 4 |>.take n,
            (cr_data.toList.drop (cr.lo + 4 + n)).take (cr.hi - (cr.lo + 4 + n)), ?_, ?_, ?_, ?_⟩
        · simp only [decodeString, decodeU32, List.length_take, List.length_drop,
            show ¬min (cr.hi - cr.lo) (cr_data.toList.length - cr.lo) < 4 by omega, ↓reduceIte,
            Option.bind_some]
          rw [← hwlo, ← hwhi, ← hdec]
          rw [if_pos
              ⟨hn_max, by
                first
                | omega
                | (simp only [List.length_take, List.length_drop]; omega)⟩]
          rw [hlo, hhi] at hrest
          rw [List.drop_drop, ← hrest]
        · first
          | omega
          | (simp only [List.length_take, List.length_drop]; omega)
        · simpa [ha, hwlo, hwhi] using hout
        · simpa [hlo, hhi, hwlo, hwhi, ‹w.lo = _›, ‹w.hi = _›] using hrest)

/-! ## Version banner formatting and parsing -/

/-- The `BannerSpec` slice extracted from `wire` according to `b`. -/
@[expose]
public def BannerSpan.spec (b : BannerSpan) (wire : List UInt8) : BannerSpec :=
  ⟨(wire.drop bannerPrefixLen).take b.softLen,
    if b.hasComments then some (((wire.drop bannerPrefixLen).take b.bodyLen).drop (b.softLen + 1))
    else none⟩

private theorem stripBannerEnd_info {wire line : List UInt8} (h : stripBannerEnd wire = some line) :
    line = wire.take line.length ∧ line.length + 1 ≤ wire.length := by
  simp only [stripBannerEnd] at h;
  split at h <;> (split at h <;> cases h <;> (simp [List.take_zero]; try omega))

private theorem bannerBodySpec_of_parts {body : List UInt8} {sl : Nat} {hc : Bool}
    (hlen : body.length ≤ bannerLineBodyMax) (h1 : 1 ≤ sl) (h2 : sl ≤ body.length)
    (hfalse : hc = false → sl = body.length)
    (htrue : hc = true → sl + 1 ≤ body.length ∧ body[sl]? = some 0x20)
    (hsoft : (body.take sl).all isSoftwareByte = true)
    (hcomm : (if hc then (body.drop (sl + 1)).all isCommentByte else true) = true) :
    bannerBodySpec body =
      some ⟨body.take sl, if hc then some (body.drop (sl + 1)) else none⟩ := by
  have hne : body.take sl ≠ [] := fun h => by
    have hl := congrArg List.length h; simp only [List.length_take, List.length_nil] at hl; omega
  have hsplit := splitSpace_of_no_space (all_no_space_of_software hsoft) (tail := body.drop sl);
  rw [List.take_append_drop] at hsplit
  cases hc with
  | false =>
    rw [hfalse rfl, List.drop_of_length_le (by omega)] at hsplit;
    simp_all [bannerBodySpec, List.take_of_length_le]
  | true =>
    obtain ⟨_, hsp⟩ := htrue rfl;
    have heq : body[sl] = 0x20 := by
      simpa [List.getElem?_eq_getElem (by omega : sl < body.length)] using hsp
    rw [List.drop_eq_getElem_cons (by omega), heq] at hsplit; simp_all [bannerBodySpec]

private theorem bannerBodySpec_none_of_bad {body : List UInt8} {i : Nat} (hi : i < body.length)
    (hp : (body.take i).all isSoftwareByte = true) (hb : isSoftwareByte body[i] = false)
    (hsp0 : body[i] = 0x20 → i = 0) : bannerBodySpec body = none := by
  by_cases h0 : body[i] = 0x20
  · have := hsp0 h0; subst this;
    cases body with
    | nil => simp at hi
    | cons =>
      simp at h0; subst h0; simp [bannerBodySpec, splitSpace]
  · have hsp :=
      splitSpace_of_no_space (all_no_space_of_software hp) (tail := body[i] :: body.drop (i + 1));
    conv at hsp =>
      lhs; rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
    have hbeq : (body[i] == 0x20) = false := beq_false_of_ne h0; unfold bannerBodySpec;
    split <;>
      first
      |
        (simp only [hsp, splitSpace, hbeq, Bool.false_eq_true, ↓reduceIte, ne_eq,
           List.append_eq_nil_iff, List.all_append, List.all_cons, Bool.and_eq_true, hb];
         simp)
      | rfl

private theorem bannerBodySpec_none_of_bad_comm {body : List UInt8} {sl i : Nat} (hsl : sl < i)
    (hi : i < body.length) (hsp : body[sl]? = some 0x20)
    (hp : (body.take sl).all isSoftwareByte = true) (hb : isCommentByte body[i] = false) :
    bannerBodySpec body = none := by
  have heq : body[sl] = 0x20 :=
    (by simpa [List.getElem?_eq_getElem (by omega : sl < body.length)] using hsp)
  have hs := splitSpace_of_no_space (all_no_space_of_software hp) (tail := body.drop sl);
  rw [List.take_append_drop, List.drop_eq_getElem_cons (by omega), heq] at hs
  have hmem : body[i] ∈ body.drop (sl + 1) :=
    List.mem_iff_getElem.mpr
      ⟨i - (sl + 1), by
        simp; omega, by
        rw [List.getElem_drop]; congr 1; omega⟩
  have hbad : (body.drop (sl + 1)).all isCommentByte = false :=
    (by
      cases h : (body.drop (sl + 1)).all isCommentByte with
      | false => rfl
      | true => exact absurd (List.all_eq_true.mp h _ hmem) (by simp [hb]))
  unfold bannerBodySpec;
  split <;>
    first
    | simp [hs, hbad]
    | rfl

private theorem bannerSpec_none_bad_hdr {wire : List UInt8}
    (hbad :
      wire.length > bannerMaxLen ∨ wire.length < 10 ∨
        wire.take bannerPrefixLen ≠ ssh20Prefix) :
    bannerSpec wire = none := by
  unfold bannerSpec; split <;> try rfl
  rcases hbad with hgt | hlt | hpfx
  · omega
  all_goals
    cases hs : stripBannerEnd wire with
    | none => rfl
    | some line =>
      have hinfo := stripBannerEnd_info hs; simp only [Option.bind_some]; split <;> try rfl
      rename_i h2; have hlen : bannerPrefixLen ≤ line.length := h2.1
      first
      |
        (have hnil : line.drop bannerPrefixLen = [] :=
           List.drop_of_length_le
             (by
               unfold bannerPrefixLen at *; omega);
         simp [hnil, bannerBodySpec, splitSpace])
      |
        exact
          absurd
            (by
              rw [hinfo.1, List.take_take, Nat.min_eq_left hlen] at h2; exact h2.2)
            hpfx

private theorem bannerSpec_none_bad_end {wire : List UInt8}
    (hbad :
      stripBannerEnd wire = none ∨
        ∃ line, stripBannerEnd wire = some line ∧ line.length ≤ bannerPrefixLen) :
    bannerSpec wire = none := by
  unfold bannerSpec; split <;> try rfl
  rcases hbad with hnone | ⟨line, hs, _⟩
  · simp [hnone]
  · simp only [hs, Option.bind_some]; split <;> try rfl
    simp [List.drop_of_length_le (by omega : line.length ≤ bannerPrefixLen), bannerBodySpec,
      splitSpace]

private theorem bannerSpec_of_line {wire : List UInt8} {endPos : Nat}
    (hle : wire.length ≤ bannerMaxLen) (hend : bannerPrefixLen < endPos)
    (hst : stripBannerEnd wire = some (wire.take endPos))
    (hpfx : wire.take bannerPrefixLen = ssh20Prefix) :
    bannerSpec wire =
      bannerBodySpec ((wire.drop bannerPrefixLen).take (endPos - bannerPrefixLen)) := by
  have hlen : endPos ≤ wire.length :=
    (by
      have h := stripBannerEnd_info hst; simp only [List.length_take] at h; omega);
  have hp : (wire.take endPos).length ≥ bannerPrefixLen :=
    (by
      rw [List.length_take_of_le hlen]; exact Nat.le_of_lt hend)
  have ht8 : (wire.take endPos).take bannerPrefixLen = ssh20Prefix :=
    (by
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hend)]; exact hpfx)
  simp only [bannerSpec, ite_eq_left hle, hst, Option.bind_some, ite_eq_left (And.intro hp ht8),
    List.drop_take]

private theorem all_ne_of_takeWhile_length {l : List UInt8} {b : UInt8} {k : Nat}
    (hk : k = (l.takeWhile (fun x => x.toNat != b.toNat)).length) :
    (l.take k).all (· != b) = true := by
  subst hk
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.takeWhile_cons]
    split
    · simp_all [bne_iff_ne, UInt8.toNat_inj]
    · simp

private theorem getElem_of_takeWhile_length_lt {l : List UInt8} {b : UInt8} {k : Nat}
    (hk : k = (l.takeWhile (fun x => x.toNat != b.toNat)).length) (hlt : k < l.length) :
    l[k] = b := by
  subst hk
  induction l with
  | nil => simp at hlt
  | cons a l ih =>
    simp only [List.takeWhile_cons] at hlt ⊢
    split
    · simp_all
    · rename_i hne
      simpa [bne_iff_ne, UInt8.toNat_inj] using hne

private theorem stripBannerEnd_of_pos {l : List UInt8} {r : Nat} (hlt : r < l.length)
    (h1 :
      l.length > 0 ∧ l[l.length - 1]?.map UInt8.toNat = some 10 →
        (l.length > 1 ∧ l[l.length - 2]?.map UInt8.toNat = some 13 → r = l.length - 2) ∧
          (¬(l.length > 1 ∧ l[l.length - 2]?.map UInt8.toNat = some 13) → r = l.length - 1))
    (h2 : ¬(l.length > 0 ∧ l[l.length - 1]?.map UInt8.toNat = some 10) → r = l.length) :
    stripBannerEnd l = some (l.take r) := by
  have h10 : l.length > 0 ∧ l[l.length - 1]?.map UInt8.toNat = some 10 :=
    Classical.byContradiction fun hnot => by
      have := h2 hnot; omega
  simp only [stripBannerEnd]
  split
  · split
    · rename_i h13; rw [(h1 h10).1 ⟨by omega, by simp [h13]⟩]
    · rename_i h13
      rw [(h1 h10).2
          (fun ⟨_, h⟩ =>
            h13
              (by
                obtain ⟨a, ha, ha13⟩ := Option.map_eq_some_iff.mp h
                have : a = 13 := UInt8.toNat_inj.mp ha13
                subst this; exact ha))]
  · cases h : l[l.length - 1]? with
    | none => simp [h] at h10
    | some b =>
      have hb : b = 10 := UInt8.toNat_inj.mp (by simpa [h] using h10.2)
      subst hb
      have hlen1 : l.length = 1 :=
        Classical.byContradiction fun hne => by
          have : 2 ≤ l.length := by omega
          simp_all
      have hr0 : r = 0 := by
        have := (h1 h10).2 (fun ⟨hgt, _⟩ => by omega)
        omega
      have hl0 : l[0] = 10 := by
        simpa [hlen1, List.getElem?_eq_getElem (by omega : 0 < l.length)] using h
      simp [hlen1, hr0, hl0, List.take_zero]

-- Validate and split an RFC 4253 identification line into software version and optional comments.
private theorem splitSpace_of_takeWhile {l : List UInt8} {n : Nat}
    (hn : n = (l.takeWhile (fun x => x.toNat != UInt8.toNat 0x20)).length) :
    splitSpace l =
      match l.drop n with
      | [] => (l.take n, none)
      | 0x20 :: cs => (l.take n, some cs)
      | b :: cs => (l.take n ++ (splitSpace (b :: cs)).1, (splitSpace (b :: cs)).2) := by
  have hno := all_ne_of_takeWhile_length hn
  have hs := splitSpace_of_no_space hno (tail := l.drop n)
  simpa [List.take_append_drop] using hs

private theorem take_ssh20_of_prefix {wire : List UInt8} {n : Nat}
    (_hst : stripBannerEnd wire = some (wire.take n)) (hn : bannerPrefixLen < n)
    (hpref : ssh20Prefix <+: wire.take n) : wire.take 8 = ssh20Prefix := by
  obtain ⟨t, ht⟩ := hpref
  have h8 := congrArg (List.take 8) ht
  simp only [ssh20Prefix, List.take_left', List.length_cons, List.length_nil, List.take_take] at h8
  simp only [bannerPrefixLen] at hn
  rw [Nat.min_eq_left (by omega)] at h8
  exact h8.symm

private theorem take_ssh20_of_slice {wire line pfx : List UInt8} {n : Nat}
    (_hst : stripBannerEnd wire = some (wire.take n)) (hn : bannerPrefixLen < n)
    (hne : n ≠ wire.length) (hpfx : pfx = [83, 83, 72, 45, 50, 46, 48, 45])
    (hline : if n = wire.length then line = wire else line = (wire.drop 0).take n)
    (hpref : pfx.isPrefixOf line = true) : wire.take 8 = ssh20Prefix := by
  simp only [hne, ↓reduceIte, List.drop_zero] at hline
  subst hpfx hline
  exact take_ssh20_of_prefix _hst hn (by simpa [ssh20Prefix] using hpref)

private theorem bannerSpec_of_findByte {wire : List UInt8} {endPos sp : Nat} {body : List UInt8}
    (hle : wire.length ≤ bannerMaxLen) (hend : bannerPrefixLen < endPos)
    (hst : stripBannerEnd wire = some (wire.take endPos))
    (hpfx : wire.take bannerPrefixLen = ssh20Prefix)
    (hbody : body = (wire.drop 8).take (endPos - 8))
    (_hfb : sp = (body.takeWhile (fun x => x.toNat != UInt8.toNat 0x20)).length) :
    bannerSpec wire = bannerBodySpec body := by
  subst hbody
  exact bannerSpec_of_line hle hend hst hpfx

private theorem splitSpace_eq_of_takeWhile {l : List UInt8} {n : Nat}
    (hn : n = (l.takeWhile (fun x => x.toNat != UInt8.toNat 0x20)).length) (hle : n ≤ l.length) :
    splitSpace l =
      if n < l.length then (l.take n, some (l.drop (n + 1))) else (l.take n, none) := by
  have hs := splitSpace_of_takeWhile hn
  by_cases hlt : n < l.length
  · have heq := getElem_of_takeWhile_length_lt hn hlt
    rw [List.drop_eq_getElem_cons hlt, heq] at hs
    simpa [hlt] using hs
  · have hnil : l.drop n = [] := List.drop_eq_nil_of_le (by omega)
    rw [hnil] at hs
    simpa [hlt] using hs

private theorem body_len_le_max {wire body : List UInt8} {m sp : Nat}
    (_hfb : sp = (body.takeWhile (fun x => x.toNat != UInt8.toNat 0x20)).length)
    (hbody : body = (wire.drop 8).take m) (hm : m ≤ bannerLineBodyMax) :
    body.length ≤ bannerLineBodyMax := by
  subst hbody; simp only [List.length_take]; omega

private theorem bannerBodySpec_none_of_zero {wire body : List UInt8} {m sp : Nat}
    (hfb : sp = (body.takeWhile (fun x => x.toNat != UInt8.toNat 0x20)).length)
    (hbody : body = (wire.drop 8).take m) (hm : 0 < m) (hm2 : m ≤ wire.length - 8) (h0 : sp = 0) :
    bannerBodySpec body = none := by
  subst h0
  have hlt : 0 < body.length := by
    subst hbody; simp only [List.length_take, List.length_drop, Nat.min_eq_left hm2]; omega
  have hsp0 := getElem_of_takeWhile_length_lt hfb hlt
  exact
    bannerBodySpec_none_of_bad (i := 0) (by omega) (by simp) (by simp [hsp0, isSoftwareByte])
      (fun _ => rfl)

private theorem bannerBodySpec_none_of_bad_soft {l : List UInt8} {sp : Nat}
    (hn : sp = (l.takeWhile (fun x => x.toNat != UInt8.toNat 0x20)).length) (hle : sp ≤ l.length)
    (hbad : (l.take sp).all isSoftwareByte = false) : bannerBodySpec l = none := by
  unfold bannerBodySpec
  rw [splitSpace_eq_of_takeWhile hn hle]
  by_cases hle2 : l.length ≤ bannerLineBodyMax
  · by_cases hlt : sp < l.length <;> simp [hle2, hlt, hbad]
  · simp [hle2]

private theorem len_le_of_findByte {wire : List UInt8} {m sp : Nat} {body : List UInt8}
    (h1 : sp ≤ body.length)
    (_hfb : sp = (body.takeWhile (fun x => x.toNat != UInt8.toNat 0x20)).length)
    (hbody : body = (wire.drop 8).take m) : sp ≤ m := by
  subst hbody; simp only [List.length_take] at h1; omega

private theorem sp_lt_body_of_lt {wire body : List UInt8} {m sp : Nat}
    (_hfb : sp = (body.takeWhile (fun x => x.toNat != UInt8.toNat 0x20)).length)
    (hbody : body = (wire.drop 8).take m) (hm : m ≤ wire.length - 8) (hlt : sp < m) :
    sp < body.length := by
  subst hbody; simp only [List.length_take, List.length_drop, Nat.min_eq_left hm]; exact hlt

private theorem sp_eq_body_of_ge {wire body : List UInt8} {m sp : Nat}
    (_hfb : sp = (body.takeWhile (fun x => x.toNat != UInt8.toNat 0x20)).length)
    (hbody : body = (wire.drop 8).take m) (hm : m ≤ wire.length - 8) (hle : sp ≤ body.length)
    (hge : ¬sp < m) : sp = body.length := by
  subst hbody; simp only [List.length_take, List.length_drop, Nat.min_eq_left hm] at *; omega

private theorem bannerSpec_mk_eq_true {wire body : List UInt8} {m sp : Nat} (hlt : sp < body.length)
    (hbody : body = (wire.drop 8).take m) (hm : m ≤ wire.length - 8) :
    ({ software := body.take sp, comments := some (body.drop (sp + 1)) } : BannerSpec) =
      { software := List.take sp (List.drop 8 wire),
        comments :=
          if sp < m then some (List.drop (sp + 1) (List.take m (List.drop 8 wire)))
          else none } := by
  subst hbody
  simp only [List.length_take, List.length_drop, Nat.min_eq_left hm] at hlt
  simp only [hlt, ↓reduceIte, List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt)]

private theorem bannerSpec_mk_eq_false {wire body : List UInt8} {m sp : Nat}
    (heq : sp = body.length) (hbody : body = (wire.drop 8).take m) (hm : m ≤ wire.length - 8) :
    ({ software := body.take sp, comments := none } : BannerSpec) =
      { software := List.take sp (List.drop 8 wire),
        comments :=
          if sp < m then some (List.drop (sp + 1) (List.take m (List.drop 8 wire)))
          else none } := by
  subst hbody
  simp only [List.length_take, List.length_drop, Nat.min_eq_left hm] at heq
  simp only [heq, Nat.lt_irrefl, ↓reduceIte, List.take_take, Nat.min_self]

private theorem bool_true_of_not_bang {b : Bool} (h : ¬(!b) = true) : b = true := by
  cases b <;> simp_all

private theorem all_software_of_range {wire body soft1 soft2 : List UInt8} {m sp : Nat}
    (_hfb : sp = (body.takeWhile (fun x => x.toNat != UInt8.toNat 0x20)).length)
    (hbody : body = (wire.drop 8).take m)
    (hnodash : sp = (soft2.takeWhile (fun x => x.toNat != UInt8.toNat 45)).length)
    (hrange : ∀ b ∈ soft1, 33 ≤ b.toNat ∧ b.toNat ≤ 126)
    (hsoft1 : soft1 = (wire.drop 8).take sp)
    (hsoft2 : soft2 = (wire.drop 8).take sp) (hle : sp ≤ m) :
    (body.take sp).all isSoftwareByte = true := by
  subst hbody hsoft1 hsoft2
  rw [List.take_take, Nat.min_eq_left hle, List.all_eq_true]
  intro b hb
  have hb1 := hrange b hb
  have hb2 : b ≠ 45 := by
    intro heq; subst heq
    have htw := all_ne_of_takeWhile_length hnodash
    rw [List.take_of_length_le (by simp [List.length_take, Nat.min_le_left]),
      List.all_eq_true] at htw
    exact absurd (htw 45 hb) (by decide)
  simp [isSoftwareByte, hb1.1, hb1.2]
  exact fun h => hb2 (UInt8.toNat_inj.mp h)

private theorem all_comment_of_range {wire body comm : List UInt8} {m sp : Nat}
    (_hfb : sp = (body.takeWhile (fun x => x.toNat != UInt8.toNat 0x20)).length)
    (hbody : body = (wire.drop 8).take m)
    (hrange : ∀ b ∈ comm, 32 ≤ b.toNat ∧ b.toNat ≤ 126)
    (hcomm : comm = (wire.drop (8 + (sp + 1))).take (m - (sp + 1))) :
    (body.drop (sp + 1)).all isCommentByte = true := by
  subst hbody hcomm
  rw [List.drop_take, List.all_eq_true]
  intro b hb
  have hb1 := hrange b (by simpa [Nat.add_assoc] using hb)
  simp [isCommentByte, hb1.1, hb1.2]

private theorem bannerBodySpec_none_of_bad_comm' {l : List UInt8} {sp : Nat}
    (hn : sp = (l.takeWhile (fun x => x.toNat != UInt8.toNat 0x20)).length) (hlt : sp < l.length)
    (hbad : (l.drop (sp + 1)).all isCommentByte = false) : bannerBodySpec l = none := by
  unfold bannerBodySpec
  rw [splitSpace_eq_of_takeWhile hn (Nat.le_of_lt hlt)]
  by_cases hle2 : l.length ≤ bannerLineBodyMax <;> simp [hle2, hlt, hbad]

set_option mp.autoProve false in
public mp def atomic parseBanner (wire : &[UInt8]) (out : &mut BannerSpan) ensures
  (result = ok () → ∃ b, bannerSpec wire.toList = some b ∧ b = out'.spec wire.toList) ∧
    (result = err () → bannerSpec wire.toList = none) :
  Result Unit Unit := do
  if wire.len < bannerPrefixLen + 2 then
    return err ()
  if wire.len > bannerMaxLen then
    return err ()
  let endPos := stripLineEnd wire
  if endPos == wire.len then
    return err ()
  if endPos ≤ bannerPrefixLen then
    return err ()
  let line := &wire[0...<endPos]
  let isSsh := sliceStartsWith line (&"SSH-2.0-")
  if !isSsh then
    return err ()
  let body := &wire[bannerPrefixLen...<endPos]
  let sp := findByte body ' '
  if sp == 0 then
    return err ()
  let soft := &body[0...<sp]
  if !allBytesInRange soft 0x21 0x7e then
    return err ()
  let dash := findByte soft '-'
  if dash != soft.len then
    return err ()
  let hasComments := sp < body.len
  if hasComments then
    let comm := &body[sp + 1...<body.len]
    if !allBytesInRange comm 0x20 0x7e then
      return err ()
  out := ⟨sp, body.len, hasComments⟩
  return ok ()

mp prove parseBanner by
  mp_vcgen
  all_goals
    try
      simp only [stripLineEnd.Pre, stripLineEnd.Post, sliceStartsWith.Pre, sliceStartsWith.Post,
        findByte.Pre, findByte.Post, allBytesInRange.Pre, allBytesInRange.Post, BannerSpan.spec,
        ssh20Prefix, bannerPrefixLen, bannerMaxLen, bannerLineBodyMax, Slice.len, Slice.toVector,
        Scalar.bound, sizeMax_eq, Scalar.toNat, id_eq, Nat.zero_add, Nat.sub_zero, Nat.reduceEqDiff,
        false_and, decide_eq_true_eq, beq_iff_eq, eq_self, true_and, ↓reduceIte] at *
  all_goals try exact trivial
  all_goals try have := wire.bounded
  all_goals try have := sizeMax_eq
  all_goals
    try simp only [Vector.toList_mk, Vector.length_toList, List.length_cons, List.length_nil] at *
  all_goals try simp only [‹_ = wire.toList›] at *
  all_goals try omega
  all_goals
    try
      exfalso
      try simp only [decide_eq_false_iff_not, decide_eq_true_eq] at *
      first
      | omega
      | (have := len_le_of_findByte h_findByte.1 h_findByte.2.1 (by assumption); omega)
  all_goals
    try
      (constructor; rotate_left 1;
       (intro _ h;
        first
        | exact trivial
        | rfl
        | cases h))
  first
  | done
  | ( mp_case post.then =>
        constructor
        · intro h; cases h
        · intro _; exact bannerSpec_none_bad_hdr (Or.inr (Or.inl (by omega)))
      mp_case post.else.then =>
        constructor
        · intro h; cases h
        · intro _; exact bannerSpec_none_bad_hdr (Or.inl (by omega))
      mp_case post.else.else.then =>
        constructor
        · intro h; cases h
        · intro _
          apply bannerSpec_none_bad_end
          by_cases h10 :
            wire.toList.length > 0 ∧
              wire.toList[wire.toList.length - 1]?.map UInt8.toNat = some 10
          · by_cases h13 :
              wire.toList.length > 1 ∧
                wire.toList[wire.toList.length - 2]?.map UInt8.toNat = some 13
            · have := (h_stripLineEnd.2.1 h10).1 h13; omega
            · have := (h_stripLineEnd.2.1 h10).2 h13; omega
          · left
            simp only [stripBannerEnd]
            split
            · exfalso; apply h10; exact ⟨by omega, by simp_all⟩
            · split
              · exfalso; apply h10; exact ⟨by omega, by simp_all⟩
              · rfl
      mp_case post.else.else.else.then =>
        constructor
        · intro h; cases h
        · intro _
          apply bannerSpec_none_bad_end
          exact
            Or.inr
              ⟨wire.toList.take r,
                stripBannerEnd_of_pos (by omega) h_stripLineEnd.2.1 h_stripLineEnd.2.2, by
                simp [bannerPrefixLen]; omega⟩
      mp_case post.else.else.else.else.then =>
        constructor
        · intro h; cases h
        · intro _
          apply bannerSpec_none_bad_hdr
          right; right
          intro htake
          have htrue : r = true := by
            rw [h_sliceStartsWith, isPrefixOf_iff_take]
            simp_all [beq_iff_eq, List.drop_zero, List.take_take]
            constructor
            · omega
            · rw [Nat.min_eq_left (by omega)]
              simpa [bannerPrefixLen, ssh20Prefix] using htake
          simp [htrue] at h_then
      all_goals
        have hst := stripBannerEnd_of_pos (by omega) h_stripLineEnd.2.1 h_stripLineEnd.2.2
        have hpfx :=
          take_ssh20_of_slice hst
            (by
              simp [bannerPrefixLen]; omega)
            (by omega) (by assumption) (by assumption)
            (h_sliceStartsWith.mp (bool_true_of_not_bang h_else_5))
        have hspec :=
          bannerSpec_of_findByte
            (by
              simp [bannerMaxLen]; omega)
            (by
              simp [bannerPrefixLen]; omega)
            hst hpfx (by assumption) h_findByte.2.1
      mp_case post.else.else.else.else.else.then =>
        constructor
        · intro h; cases h
        · intro _
          rw [hspec]
          exact
            bannerBodySpec_none_of_zero h_findByte.2.1 (by assumption) (by omega) (by omega)
              (by assumption)
      all_goals have hsplit := splitSpace_eq_of_takeWhile h_findByte.2.1 h_findByte.1
      mp_case post.else.else.else.else.else.else.then =>
        constructor
        · intro h; cases h
        · intro _
          rw [hspec]
          apply bannerBodySpec_none_of_bad_soft h_findByte.2.1 h_findByte.1
          simp_all [List.all_eq_true, isSoftwareByte, List.take_take]
          obtain ⟨x, hx, hbad⟩ := h_allBytesInRange
          exact ⟨x, hx, fun h1 h2 => absurd (hbad h1) (by omega)⟩
      mp_case post.else.else.else.else.else.else.else.then =>
        constructor
        · intro h; cases h
        · intro _
          rw [hspec]
          have hdash := h_findByte_2.2.2 (by try simp_all [bne_iff_ne]; omega)
          obtain ⟨d, hd, hdeq⟩ := Option.map_eq_some_iff.mp hdash
          have hd45 : d = 45 := UInt8.toNat_inj.mp hdeq
          subst hd45
          have hmem : (45 : UInt8) ∈ _ := List.mem_of_getElem? hd
          apply bannerBodySpec_none_of_bad_soft h_findByte.2.1 h_findByte.1
          simp_all [List.all_eq_true, isSoftwareByte, List.take_take]
          exact ⟨45, hmem, by decide⟩
      mp_case post.else.else.else.else.else.else.else.else.then.then =>
        constructor
        · intro h; cases h
        · intro _
          rw [hspec]
          apply
            bannerBodySpec_none_of_bad_comm' h_findByte.2.1
              (by try simp_all [List.length_take]; omega)
          simp_all [List.all_eq_true, isCommentByte, List.drop_take]
      all_goals
        have hmax :=
          body_len_le_max h_findByte.2.1 (by assumption)
            (by
              simp [bannerLineBodyMax]; omega)
        have hsoft_all :=
          all_software_of_range h_findByte.2.1 (by assumption)
            (by
              rw [← h_findByte_2.2.1]; try simp only [bne_iff_ne] at *; omega)
            (h_allBytesInRange.mp (bool_true_of_not_bang (by assumption))) (by assumption)
            (by assumption) (len_le_of_findByte h_findByte.1 h_findByte.2.1 (by assumption))
      mp_case post.else.else.else.else.else.else.else.else.then.else =>
        constructor
        · intro _
          rw [hspec]
          have hcomm := sp_lt_body_of_lt h_findByte.2.1 (by assumption) (by omega) (by omega)
          have hsp_eq := getElem_of_takeWhile_length_lt h_findByte.2.1 hcomm
          have hcomm_all :=
            all_comment_of_range h_findByte.2.1 (by assumption)
              (h_allBytesInRange_2.mp (bool_true_of_not_bang (by assumption))) (by assumption)
          refine
            ⟨_,
              bannerBodySpec_of_parts (hc := true) hmax (by omega) h_findByte.1
                (fun h => by cases h)
                (fun _ => ⟨hcomm, by rw [List.getElem?_eq_getElem hcomm, hsp_eq]⟩) hsoft_all
                hcomm_all,
              ?_⟩
          simp only [↓reduceIte]
          exact bannerSpec_mk_eq_true hcomm (by assumption) (by omega)
        · intro h; cases h
      mp_case post.else.else.else.else.else.else.else.else.else =>
        constructor
        · intro _
          rw [hspec]
          have hr1_eq :=
            sp_eq_body_of_ge h_findByte.2.1 (by assumption) (by omega) h_findByte.1 (by omega)
          refine
            ⟨_,
              bannerBodySpec_of_parts (hc := false) hmax (by omega) h_findByte.1 (fun _ => hr1_eq)
                (fun h => by cases h) hsoft_all rfl,
              ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact bannerSpec_mk_eq_false hr1_eq (by assumption) (by omega)
        · intro h; cases h)

-- Format `body` into `out` as `SSH-2.0-<body>\r\n`,
-- returning the written length or `err` if `out` is too small.
private theorem copySlice_take_zero (before after rhs : List UInt8)
    (hlen : after.length = before.length) (hle : rhs.length ≤ before.length)
    (h1 : ∀ j < 0, after[j]? = before[j]?) (h2 : ∀ j < rhs.length, after[j]? = rhs[j]?) :
    after.take rhs.length = rhs := by
  simpa using copySlice_take before after rhs 0 hlen (by simpa using hle) h1 (by simpa using h2)

set_option mp.autoProve false in
public mp def atomic formatBanner (body : &[UInt8]) (out : &mut [UInt8]) requires
  ∃ b : BannerSpec, b.Wf ∧ body.toList = bannerBodyBytes b ensures
  (∀ n,
      result = ok n →
        n ≤ bannerMaxLen ∧
          ∃ b : BannerSpec,
            b.Wf ∧ body.toList = bannerBodyBytes b ∧
              out'.toList.take n = encodeBannerSpec b) ∧
    (result = err () → out.len < 10 + body.len) :
  Result Unit usize := do
  let total := 10 + body.len
  if out.len < total then
    return err ()
  copySlice (&mut out) 0 (&"SSH-2.0-")
  copySlice (&mut out) 8 body
  out[8 + body.len] := '\r'
  out[9 + body.len] := '\n'
  return ok total

mp prove formatBanner by
  mp_vcgen
  all_goals
    try
      simp only [formatBanner.Pre, formatBanner.Post, copySlice.Pre, copySlice.Post, ssh20Prefix,
        encodeBannerSpec, bannerPrefixLen, bannerMaxLen, Slice.len, Slice.toVector,
        Slice.toList_ofVector, Vector.toList_set, Vector.toList_mk, Vector.length_toList,
        Scalar.bound, sizeMax_eq, Scalar.toNat, id_eq, Nat.zero_add, Nat.sub_zero,
        decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt, eq_self, true_and, and_true,
        ↓reduceIte] at *
  all_goals try exact trivial
  all_goals try have := body.bounded
  all_goals try have := out.bounded
  all_goals try have := sizeMax_eq
  all_goals
    try (
        obtain ⟨b, hwf, hbody⟩ := h_pre
        have hblen := congrArg List.length hbody
        have hb := encodeBannerSpec_bounds hwf
        simp only [encodeBannerSpec, ssh20Prefix, bannerMaxLen, List.length_append,
          List.length_cons, List.length_nil] at hb)
  all_goals try dsimp only at *
  all_goals try simp only [‹_ = ([83, 83, 72, 45, 50, 46, 48, 45] : List UInt8)›] at *
  all_goals try simp only [List.length_cons, List.length_nil] at *
  all_goals try simp only [‹_ = out.toList›]
  all_goals try simp only [‹_ = body.toList›]
  all_goals try simp only [‹_ = a.toList›]
  all_goals try simp only [Vector.length_toList, and_true] at *
  all_goals try omega
  all_goals
    try
      exfalso
      try simp only [decide_eq_false_iff_not, decide_eq_true_eq] at *
      first
      | omega
      | (have := len_le_of_findByte h_findByte.1 h_findByte.2.1 (by assumption); omega)
  all_goals
    try
      (constructor; rotate_left 1;
       (intro _ h;
        first
        | exact trivial
        | rfl
        | cases h))
  first
  | done
  | ( mp_case post.then =>
        constructor
        · intro _ h; cases h
        · intro _; omega
      constructor
      · intro n hn
        cases hn
        refine ⟨by omega, b, hwf, hbody, ?_⟩
        have hpfx :=
          (fun hlen h0 h1 =>
              copySlice_take_zero out.toList _ [0x53, 0x53, 0x48, 0x2d, 0x32, 0x2e, 0x30, 0x2d] hlen
                h0 h1 h_copySlice.2)
            (by simp_all [Vector.length_toList])
            (by
              simp [List.length_cons, List.length_nil]; omega)
            (fun _ hj => by omega)
        have hbody' :=
          (fun hlen h0 => copySlice_take _ _ _ 8 hlen h0 h_copySlice_2.1 h_copySlice_2.2)
            (by simp_all [Vector.length_toList])
            (by
              simp_all [bannerPrefixLen]; omega)
        have h8 :
          a.toList.take (8 + body.toList.length) =
            [83, 83, 72, 45, 50, 46, 48, 45] ++ body.toList := by
          simp_all [List.nil_append]
        rw [show 10 + body.toList.length = (9 + body.toList.length) + 1 by omega, List.take_add_one,
          List.getElem?_set_self (by simp_all [Vector.length_toList] <;> omega), List.take_set,
          List.set_eq_of_length_le (by simp_all <;> omega),
          show 9 + body.toList.length = (8 + body.toList.length) + 1 by omega, List.take_add_one,
          List.getElem?_set_self (by simp_all [Vector.length_toList] <;> omega), List.take_set,
          List.set_eq_of_length_le (by simp_all <;> omega), h8, hbody, List.append_assoc]
        try rfl
      · intro h; cases h)

/-! ## Binary packet codec implementations -/

-- Compute the minimum RFC 4253 padding length (at least 4)
-- for `payloadLen` bytes so the packet aligns to 8 bytes.
set_option mp.autoProve false in
public mp def minPadForLen (payloadLen : usize) requires payloadLen ≤ maxPayloadLen ensures
  result = minPadFor payloadLen : usize := 11 - payloadLen % 8

mp prove minPadForLen by
  intro payloadLen; vcgen [minPadForLen]
  all_goals
    (have := Nat.mod_lt payloadLen (by decide : 0 < 8);
     simp_all [minPadForLen.Pre, minPadForLen.Post, minPadFor, Scalar.toNat]; try omega)

private theorem take5_sets (l : List UInt8) (h : 5 ≤ l.length) (b0 b1 b2 b3 b4 : UInt8) :
    (((((l.set 0 b0).set 1 b1).set 2 b2).set 3 b3).set 4 b4).take 5 = [b0, b1, b2, b3, b4] := by
  rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
    first
    | (exfalso; simp at h; done)
    | rfl

private theorem toUInt8_and_255 (x : UInt64) : x.toUInt8 &&& 255 = (x &&& 255).toUInt8 := by
  apply UInt8.toNat_inj.mp; simp [UInt8.toNat_and]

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
      ¬PacketSpec.Wf ⟨payload.toList, padding.toList⟩ ∨
        out.len < 5 + payload.len + padding.len) :
  Result Unit usize := do
  if padding.len < minPaddingLen then
    return err ()
  if padding.len > maxPaddingLen then
    return err ()
  if payload.len > maxPacketLen then
    return err ()
  let packetLen := 1 + payload.len + padding.len;
  let totalLen := 4 + packetLen
  if totalLen < minPacketLen then
    return err ()
  if totalLen > maxPacketLen then
    return err ()
  if totalLen % packetBlockSize != 0 then
    return err ()
  if out.len < totalLen then
    return err ()
  let v := packetLen.toUInt64
  out[0] := (v >>> 24 &&& 255).toUInt8;
  out[1] := (v >>> 16 &&& 255).toUInt8;
  out[2] := (v >>> 8 &&& 255).toUInt8;
  out[3] := (v &&& 255).toUInt8;
  out[4] := padding.len.toUInt8
  copySlice (&mut out) 5 payload
  copySlice (&mut out) (5 + payload.len) padding
  return ok totalLen

mp prove encodePacket by
  mp_vcgen
  all_goals mp_norm
  all_goals
    try
      simp only [encodePacket.Post, copySlice.Pre, copySlice.Post, encodePacketSpec, PacketSpec.Wf,
        Slice.len, Vector.toList_set, Vector.toList_mk, Vector.length_toList, bne_iff_ne, eq_self,
        Nat.sub_zero, true_and, ↓reduceIte, UInt64.toNat_ofNat', UInt64.toNat_and, minPaddingLen,
        maxPaddingLen, minPacketLen, maxPacketLen, packetBlockSize] at *
  all_goals try trivial
  all_goals try have := payload.bounded
  all_goals try have := padding.bounded
  all_goals try have := out.bounded
  all_goals try have := sizeMax_eq
  all_goals try simp only [‹_ = payload.toList›] at *
  all_goals try simp only [‹_ = padding.toList›] at *
  all_goals try simp only [‹_ = out.toList›] at *
  all_goals
    try
      have hlen :=
        congrArg List.length
          ‹_ = List.set (List.set (List.set (List.set
            (List.set out.toList _ _) _ _) _ _) _ _) _ _›
      simp only [List.length_set] at hlen
  all_goals
    try
      have hlen_vec :
          ∀ {n} {v : Vector UInt8 n} {l : List UInt8}, l = v.toList → l.length = n := by
        intro _ _ _ h; subst h; simp [Vector.length_toList]
      have := hlen_vec ‹_ = Vector.toList _›
  all_goals try simp only [Vector.length_toList] at *
  all_goals try omega
  all_goals
    try
      exact absurd ‹256 ≤ _›
        (Nat.not_le_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)))
  mp_case post.else.else.else.else.else.else.else =>
    constructor
    · constructor
      · intro n hn; cases hn
        let v : UInt64 := UInt64.ofNat (1 + payload.toList.length + padding.toList.length)
        have hv : v.toNat = 1 + payload.toList.length + padding.toList.length := by
          simp [v, UInt64.toNat_ofNat',
            Nat.mod_eq_of_lt
                (by omega : 1 + payload.toList.length + padding.toList.length < 2 ^ 64)]
        have h5 :
          (((((out.toList.set 0
                                  (UInt64.ofNat
                                          (1 + payload.toList.length + padding.toList.length) >>>
                                        24 &&&
                                      255).toUInt8).set
                              1
                              (UInt64.ofNat (1 + payload.toList.length + padding.toList.length) >>>
                                    16 &&&
                                  255).toUInt8).set
                          2
                          (UInt64.ofNat (1 + payload.toList.length + padding.toList.length) >>>
                                8 &&&
                              255).toUInt8).set
                      3
                      (UInt64.ofNat (1 + payload.toList.length + padding.toList.length) &&&
                          255).toUInt8).set
                  4 (UInt8.ofNat padding.toList.length)).take
              5 =
            encodeU32 (1 + payload.toList.length + padding.toList.length) ++
              [UInt8.ofNat padding.toList.length] := by
          rw [take5_sets _ (by omega), encodeU32, ← hv, encodeBE_four]
          simp [UInt64.ofNat_toNat]
        have hpay :=
          copySlice_take _ _ payload.toList 5 (by try simp only [Vector.length_toList]) (by omega)
            h_copySlice.1 h_copySlice.2
        have hpad :=
          copySlice_take _ _ padding.toList (5 + payload.toList.length)
            (by try simp only [Vector.length_toList]) (by omega) h_copySlice_2.1 h_copySlice_2.2
        refine
          ⟨by omega, by omega, by omega, by omega,
            ⟨by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
        try rw [‹a.toList = _›]
        rw [show
            4 + (1 + payload.toList.length + padding.toList.length) =
              5 + payload.toList.length + padding.toList.length
            from by omega]
        clear h_copySlice h_copySlice_2 h_pre
        simp only [List.append_assoc] at h5 hpay hpad ⊢
        grind
      · intro h; cases h
    · intro _ h; cases h
  all_goals
    first
    | omega
    | decide
    |
      (constructor;
       (constructor; (intro _ h; cases h);
        (intro _;
         first
         | (left; omega)
         | (right; omega)));
       (intro _ _; trivial))

private theorem packetWireSpec_of_hdr {wire : List UInt8} {pktLen : Nat}
    (hb :
      minPacketLen ≤ wire.length ∧ wire.length ≤ maxPacketLen ∧
        wire.length % packetBlockSize = 0)
    (hdec : decodeBE (wire.take 4) = pktLen) :
    packetWireSpec wire =
      if
          minPacketBodyLen ≤ pktLen ∧
            4 + pktLen = wire.length ∧
            minPaddingLen ≤ (wire.getD 4 0).toNat ∧ 1 + (wire.getD 4 0).toNat ≤ pktLen then
        some
          ⟨(wire.drop 5).take (pktLen - 1 - (wire.getD 4 0).toNat),
            (wire.drop 5).drop (pktLen - 1 - (wire.getD 4 0).toNat)⟩
      else none := by
  simp [packetWireSpec, ite_eq_left hb, hdec]

-- Validate and decode an RFC 4253 binary packet from `wire` into `payloadOut`.
set_option mp.autoProve false in
public mp def atomic decodePacket (wire : &[UInt8]) (payloadOut : &mut [UInt8]) ensures
  (∀ n,
      result = ok n →
        ∃ p,
          packetWireSpec wire.toList = some p ∧
            n = p.payload.length ∧ n ≤ payloadOut.len ∧
              payloadOut'.toList.take n = p.payload) ∧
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
  let hdr : BE4 := ⟨#v[wire[0], wire[1], wire[2], wire[3]]⟩;
  let packetLen := (BE4.get hdr).toUsize;
  let padLen := wire[4].toUsize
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
  copySlice (&mut payloadOut) 0 (&wire[5...<5 + payloadLen])
  return ok payloadLen

mp prove decodePacket by
  mp_vcgen
  all_goals mp_norm
  all_goals
    try
      simp only [BE4.get.Post, copySlice.Pre, copySlice.Post, Slice.len, Vector.toList_mk,
        Vector.length_toList, Nat.zero_add, Nat.sub_zero, Nat.reduceEqDiff, false_and, bne_iff_ne,
        eq_self, true_and, ↓reduceIte, minPacketLen, maxPacketLen, packetBlockSize,
        minPacketBodyLen, minPaddingLen] at *
  all_goals try trivial
  all_goals try have := wire.bounded
  all_goals try have := payloadOut.bounded
  all_goals try simp only [‹_ = payloadOut.toList›] at *
  all_goals
    try
      (have hlen := congrArg List.length ‹x.toList = _›;
       simp only [List.length_take, List.length_drop] at hlen)
  all_goals
    try
      (have hlen2 := congrArg List.length ‹a.toList = _›
       simp only [Vector.length_toList] at hlen2)
  all_goals try omega
  all_goals try (have := UInt8.toNat_lt (wire.toList[4]'(by omega)); omega)
  all_goals try omega
  all_goals try trivial
  all_goals try exact ‹payloadOut.toList.length = _›.symm
  all_goals
    constructor
    · intro n hn
      first
      | (cases hn; done)
      | ( have hdec : decodeBE (wire.toList.take 4) = r.toNat := by
            have h4 := list_take_take_4 wire.toList 0 wire.toList.length (Nat.le_refl _) (by omega)
            simp only [List.drop_zero, Nat.sub_zero, List.take_length] at h4
            simpa [h4] using h_get.1.symm
          have h4 : (wire.toList.getD 4 0).toNat = wire.toList[4].toNat := by
            simp [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : 4 < wire.toList.length)]
          have hb :
            minPacketLen ≤ wire.toList.length ∧
              wire.toList.length ≤ maxPacketLen ∧ wire.toList.length % packetBlockSize = 0 := by
            simp only [minPacketLen, maxPacketLen, packetBlockSize]; omega
          have hspec :
            packetWireSpec wire.toList =
              if
                  minPacketBodyLen ≤ r.toNat ∧
                    4 + r.toNat = wire.toList.length ∧
                    minPaddingLen ≤ wire.toList[4].toNat ∧
                      1 + wire.toList[4].toNat ≤ r.toNat then
                some
                  ⟨(wire.toList.drop 5).take (r.toNat - 1 - wire.toList[4].toNat),
                    (wire.toList.drop 5).drop (r.toNat - 1 - wire.toList[4].toNat)⟩
              else none := by
            rw [packetWireSpec_of_hdr hb hdec, h4]
          cases hn
          have htake :
            x.toList = (wire.toList.drop 5).take (r.toNat - 1 - wire.toList[4].toNat) := by
            have h := ‹x.toList = List.take _ (List.drop 5 wire.toList)›
            rwa [Nat.add_sub_cancel_left] at h
          have h_cs1 : ∀ j < 0, a.toList[j]? = payloadOut.toList[j]? := by
            simpa only [‹a.toList = _›] using h_copySlice.1
          have h_cs2 : ∀ j < x.toList.length, a.toList[0 + j]? = x.toList[j]? := by
            simpa only [Nat.zero_add, ‹a.toList = _›] using h_copySlice.2
          have hout :=
            copySlice_take payloadOut.toList a.toList x.toList 0
              (by simp only [Vector.length_toList])
              (by
                rw [htake, List.length_take, List.length_drop]; omega)
              h_cs1 h_cs2
          rw [List.take_zero, List.nil_append, htake] at hout
          have hlen_sub :
            min (r.toNat - 1 - wire.toList[4].toNat) (wire.toList.length - 5) =
              r.toNat - 1 - wire.toList[4].toNat := by
            omega
          simp only [List.length_take, List.length_drop, hlen_sub] at hout
          rw [if_pos
              ⟨by
                simp only [minPacketBodyLen]; omega, by omega, by
                simp only [minPaddingLen]; omega, by omega⟩] at hspec
          refine ⟨_, hspec, ?_, by omega, ?_⟩
          · simp only [List.length_take, List.length_drop]; omega
          · simpa only [Nat.zero_add] using hout)
    · intro he
      first
      | (cases he; done)
      | ( have _ := h_get
          have hdec : decodeBE (wire.toList.take 4) = r.toNat := by
            have h4 := list_take_take_4 wire.toList 0 wire.toList.length (Nat.le_refl _) (by omega)
            simp only [List.drop_zero, Nat.sub_zero, List.take_length] at h4
            simpa [h4] using h_get.1.symm
          have h4 : (wire.toList.getD 4 0).toNat = wire.toList[4].toNat := by
            simp [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : 4 < wire.toList.length)]
          have hb :
            minPacketLen ≤ wire.toList.length ∧
              wire.toList.length ≤ maxPacketLen ∧ wire.toList.length % packetBlockSize = 0 := by
            simp only [minPacketLen, maxPacketLen, packetBlockSize]; omega
          have hspec :
            packetWireSpec wire.toList =
              if
                  minPacketBodyLen ≤ r.toNat ∧
                    4 + r.toNat = wire.toList.length ∧
                    minPaddingLen ≤ wire.toList[4].toNat ∧
                      1 + wire.toList[4].toNat ≤ r.toNat then
                some
                  ⟨(wire.toList.drop 5).take (r.toNat - 1 - wire.toList[4].toNat),
                    (wire.toList.drop 5).drop (r.toNat - 1 - wire.toList[4].toNat)⟩
              else none := by
            rw [packetWireSpec_of_hdr hb hdec, h4]
          by_cases hwf :
            minPacketBodyLen ≤ r.toNat ∧
              4 + r.toNat = wire.toList.length ∧
              minPaddingLen ≤ wire.toList[4].toNat ∧ 1 + wire.toList[4].toNat ≤ r.toNat
          · rw [if_pos hwf] at hspec
            first
            | (exfalso; simp only [minPacketBodyLen, minPaddingLen] at hwf; omega)
            | (right; refine ⟨_, hspec, ?_⟩
               simp only [List.length_take, List.length_drop]; omega)
          · rw [if_neg hwf] at hspec; exact Or.inl hspec)
      |
        (exact
            Or.inl
              (by
                simp only [packetWireSpec, minPacketLen, maxPacketLen, packetBlockSize]
                rw [if_neg (by omega)]))
  all_goals
    try
      have h := congrArg List.length ‹a.toList = _›
      simp only [Vector.length_toList] at h
      exact h.symm

/-- Decoding the slice produced by `encodePacket` recovers `payload` and its byte length. -/
public theorem encodePacket_decodePacket {payload padding out wire payloadOut : Slice UInt8}
    {out' : Arr UInt8 out.len} {payloadOut' : Arr UInt8 payloadOut.len} {n m : Nat}
    (henc : encodePacket.Post payload padding out (ok n) out')
    (hwire : wire.toList = out'.toList.take n)
    (hdec : decodePacket.Post wire payloadOut (ok m) payloadOut') :
    m = payload.toList.length ∧ payloadOut'.toList.take m = payload.toList := by
  obtain ⟨_, _, _, _, hwf, htake⟩ := henc.1.1 n rfl
  obtain ⟨p, hp, rfl, _, hout⟩ := hdec.1.1 m rfl
  rw [show packetWireSpec wire.toList = some ⟨payload.toList, padding.toList⟩ from
      (by
        rw [hwire, htake]; exact packetWireSpec_encodePacketSpec hwf),
    Option.some.injEq] at hp;
  cases hp; exact ⟨rfl, hout⟩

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
  mp_vcgen;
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
    (simp_all [isAuthBodyByte.Post, isGenericByte.Pre, isGenericByte.Post, isUserauthMsg,
       isGenericTransport, beq_iff_eq, ← UInt8.toNat_inj, UInt8.le_iff_toNat_le];
     (try omega))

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
    ((try
         simp_all [stepTransport.Post, isGenericByte.Pre, isGenericByte.Post, isAuthBodyByte.Pre,
           isAuthBodyByte.Post, transportStepSpec, isKexMethodMsg, isGenericTransport,
           isUserauthMsg, isConnectionMsg, beq_iff_eq, ← UInt8.toNat_inj, UInt8.le_iff_toNat_le]);
     (try cases isBanner <;> simp_all); (try cases state <;> simp_all))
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
  match stepTransport sess.state isBanner msgType with
  | err e =>
    return err e
  | ok next =>
    sess.state := next
    if !isBanner then
      sess.seqIn := sess.seqIn +% 1
    return ok next

mp prove stepSession by
  mp_vcgen;
  all_goals (simp only [stepTransport.Pre, stepTransport.Post] at *; repeat' apply And.intro)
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
