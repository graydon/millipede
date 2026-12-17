module

public import Millipede.Lib.Bytes
public import Millipede.Lib.Writer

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

/-- Validated offsets of a parsed SSH-2.0 banner body after `"SSH-2.0-"`. This is data with one ghost invariant. -/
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
    if len ≤ maxPacketLen ∧ len ≤ rest.length then some (rest.take len, rest.drop len) else none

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
    ite_eq_left ⟨by simp [ssh20Prefix, bannerPrefixLen], List.take_left' h8⟩, List.drop_left' h8,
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

/-- Well-formedness of an SSH binary packet (`4..255` padding, 8-byte aligned, `minPacketLen..maxPacketLen`). -/
@[expose]
public def PacketSpec.Wf (p : PacketSpec) : Prop :=
  minPaddingLen ≤ p.padding.length ∧
    p.padding.length ≤ maxPaddingLen ∧
    minPacketLen ≤ 5 + p.payload.length + p.padding.length ∧
    5 + p.payload.length + p.padding.length ≤ maxPacketLen ∧
    (5 + p.payload.length + p.padding.length) % packetBlockSize = 0

/-- Encode an SSH binary packet on the wire (`uint32 packet_length || padding_length || payload || padding`). -/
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

/-- Reaching `.connected` proves every intermediate rank `k ≤ 6` was visited along a prefix of `trace`. -/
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
        obtain ⟨pref, fin, hp, hr, hk⟩ := transportMonitor_connected_visited_all h (by omega) hhi;
        exact
          ⟨ev :: pref, fin, List.cons_prefix_cons.mpr ⟨rfl, hp⟩, by
            rw [Trace.Monitor.run_cons]; simp [transportMonitor, hs];
            dsimp only [transportMonitor] at hr; exact hr, hk⟩

/-! ## Constant-time MAC and AEAD tag verification (`ctEq`) -/

set_option mp.constantTime true

section ConstantTime

variable {ℓ : Secrecy}

private theorem toNat_isZero (x : UInt64) :
    (((x ||| (0 - x)) >>> 63) - 1).toNat = if x.toNat = 0 then 2 ^ 64 - 1 else 0 := by
  by_cases hx : x.toNat = 0
  · have : x = 0 := UInt64.toNat_inj.mp hx; subst this; decide
  · simp only [hx, ↓reduceIte]; have hlt := x.toNat_lt;
    have hneg : (0 - x).toNat = 2 ^ 64 - x.toNat := by
      rw [UInt64.toNat_sub]; simp; omega
    have hor : (x ||| (0 - x)).toNat / 2 ^ 63 = 1 := by
      rw [UInt64.toNat_or, hneg]; have := Nat.left_le_or (n := x.toNat) (m := 2 ^ 64 - x.toNat);
      have := Nat.right_le_or (n := x.toNat) (m := 2 ^ 64 - x.toNat);
      have := Nat.or_lt_two_pow hlt (by omega : 2 ^ 64 - x.toNat < 2 ^ 64); omega
    rw [show ((x ||| (0 - x)) >>> 63) = 1 from
        UInt64.toNat_inj.mp
          (by
            rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; exact hor)];
    decide

private theorem or_xor_byte_eq_zero (acc : UInt64) (a b : UInt8) :
    (acc ||| (a ^^^ b).toUInt64) = 0 ↔ acc = 0 ∧ a = b := by
  have hx : ∀ x y : Nat, x ^^^ y = 0 ↔ x = y := fun x y =>
    ⟨fun h => by
      have := congrArg (· ^^^ y) h; simpa [Nat.xor_assoc] using this, fun h => h ▸ Nat.xor_self x⟩
  rw [show ((acc ||| (a ^^^ b).toUInt64) = 0) ↔ (acc.toNat ||| (a.toNat ^^^ b.toNat)) = 0 by
      simp only [← UInt64.toNat_inj, UInt64.toNat_or, UInt8.toNat_toUInt64, UInt8.toNat_xor,
        UInt64.toNat_zero],
    Nat.or_eq_zero_iff, hx, UInt8.toNat_inj, ← UInt64.toNat_inj, UInt64.toNat_zero]

-- Compare two secret or public byte slices up to `maxTagLen`, returning all-ones iff equal.
set_option mp.autoProve false in
public mp def ctEqMask (a b : &[Labeled ℓ UInt8]) requires
  a.len ≤ maxTagLen ∧ b.len ≤ maxTagLen ensures
  result = if a.toList = b.toList then 2 ^ 64 - 1 else 0 : Labeled ℓ UInt64 := do
  if a.len != b.len then
    return 0
  let mut acc : Labeled ℓ UInt64 := 0
  for i in 0...<min a.len maxTagLen
      invariant pref _ =>
      (acc' = 0 ↔ ∀ j, j < min pref.length a.len → a.toList[j]? = b.toList[j]?) do
    acc := acc ||| (a[i] ^^^ b[i]).toUInt64
  ((acc ||| (0 -% acc)) >>> 63) -% 1

mp prove ctEqMask by
  mp_vcgen
  mp_case loop_entry => simp
  mp_case
    loop_step =>
    all_goals
      ((try obtain ⟨rfl, -⟩ := Range.split_usize hsplit); (try dsimp only at *);
       (try
           simp only [ctEqMask.Pre, length_range_usize, Slice.len, List.length_append,
             List.length_singleton] at *))
    all_goals
      first
      | (exfalso; (try simp_all) <;> omega)
      | (simp_all [Nat.min_eq_right]; done)
      |
        (have ha : pref.length < a.toList.length := (by omega);
         have hb : pref.length < b.toList.length := (by omega);
         simp only [Slice.toVector, Nat.zero_add];
         rw [or_xor_byte_eq_zero, hinv, Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)];
         exact
           ⟨fun ⟨hall, heq⟩ j hj => by
             rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl; exact hall j hj;
             simpa [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb] using heq, fun hall =>
             ⟨fun j hj => hall j (by omega), by
               simpa [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb] using
                 hall _ (Nat.lt_succ_self _)⟩⟩)
  mp_case
    loop_exit =>
    simp only [ctEqMask.Pre, ctEqMask.Post, length_range_usize, Slice.len] at *;
    have hlen : a.toList.length = b.toList.length := by simp_all
    have hacc : acc' = 0 ↔ a.toList = b.toList := by
      rw [hinv, Nat.min_eq_right (by omega)];
      exact
        ⟨fun hall =>
          List.ext_getElem hlen fun j hj _ => by
            simpa [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (hlen ▸ hj)] using
              hall j hj,
          fun h _ _ => by rw [h]⟩
    rw [toNat_isZero]; by_cases he : a.toList = b.toList
    · have hz : acc'.toNat = 0 := by
        rw [hacc.mpr he]; rfl
      simp [he, hz]
    · have hnz : acc'.toNat ≠ 0 := fun hz => he (hacc.mp (UInt64.toNat_inj.mp hz)); simp [he, hnz]
  mp_case
    post =>
    have hne : a.toList ≠ b.toList := fun he => by
      have := congrArg List.length he; simp_all
    simp_all [ctEqMask.Post]
  all_goals exfalso; (try simp_all) <;> omega

-- Constant-time equality check over `Secret` MAC or AEAD tags, releasing only the final bit.
set_option mp.autoProve false in
public mp def ctEq (expected received : &[Secret UInt8]) requires
  expected.len ≤ maxTagLen ∧ received.len ≤ maxTagLen ensures
  (result = true ↔ expected.toList = received.toList) : Bool :=
  declassify (ctEqMask expected received) != 0

mp prove ctEq by
  vcgen [ctEq]
  all_goals
    ((try have := expected.bounded); (try have := received.bounded);
     (try simp_all [ctEq.Pre, ctEq.Post, ctEqMask.Pre, ctEqMask.Post, Slice.len, sizeMax]))
  all_goals
    first
    | omega
    | (split at * <;> simp_all [← UInt64.toNat_inj])

end ConstantTime

set_option mp.constantTime false

/-! ## Wire codec and shared copy helpers -/

private theorem toList_take_set_copy {dst orig src : List UInt8} {off i : Nat}
    (hlt : off + i < dst.length) (hi : i < src.length)
    (hpre : dst.take (off + i) = (orig.take off) ++ src.take i) :
    (dst.set (off + i) src[i]).take (off + (i + 1)) = orig.take off ++ src.take (i + 1) := by
  rw [← Nat.add_assoc, List.take_add_one, List.getElem?_set_self hlt, List.take_set,
    List.set_eq_of_length_le
      (by
        simp; omega),
    hpre, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.append_assoc]

private theorem take_set_succ {l : List UInt8} {off : Nat} (b : UInt8) (h : off < l.length) :
    (l.set off b).take (off + 1) = l.take off ++ [b] := by
  simpa using
    toList_take_set_copy (dst := l) (orig := l) (src := [b]) (off := off) (i := 0) h (by simp)
      (by simp)

private theorem take4_eq_list (d : List UInt8) (lo hi : Nat) (h : lo + 4 ≤ hi)
    (hle : hi ≤ d.length) :
    ((d.drop lo).take (hi - lo)).take 4 = [d[lo], d[lo + 1], d[lo + 2], d[lo + 3]] := by
  apply
    List.ext_getElem
      (by
        simp; omega);
  intro j hj _; simp only [List.length_take, List.length_drop] at hj;
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    simp [List.getElem_take, List.getElem_drop]

private theorem decodeU32_window {d : List UInt8} {lo hi v : Nat} (h : lo + 4 ≤ hi)
    (hle : hi ≤ d.length) (hv : decodeBE [d[lo], d[lo + 1], d[lo + 2], d[lo + 3]] = v) :
    decodeU32 ((d.drop lo).take (hi - lo)) = some (v, (d.drop (lo + 4)).take (hi - (lo + 4))) := by
  simp only [decodeU32, List.length_take, List.length_drop,
    show ¬min (hi - lo) (d.length - lo) < 4 by omega, ↓reduceIte, take4_eq_list d lo hi h hle, hv,
    List.drop_take, List.drop_drop, Nat.sub_sub]

set_option mp.autoProve false in
mp def copyBytes (dst : &mut [UInt8]) (off : usize) (src : &[UInt8]) requires
  off + src.len ≤ dst.len ∧ src.len ≤ maxPacketLen ensures
  dst'.toList.take (off + src.len) = dst.toList.take off ++ src.toList : Unit := do
  for i in 0...<min src.len maxPacketLen
      invariant pref _ =>
      dst'.toList.take (off + min pref.length src.len) =
        dst.toList.take off ++ src.toList.take (min pref.length src.len) do
    dst[off + i] := src[i]

mp prove copyBytes by
  mp_vcgen
  all_goals
    ((try have hdb := dst.bounded); (try obtain ⟨rfl, -⟩ := Range.split_usize hsplit);
     (try
         simp only [copyBytes.Pre, copyBytes.Post, Slice.len, Slice.toVector, length_range_usize,
           Scalar.bound, sizeMax, Scalar.toNat, id_eq, Nat.zero_add] at *);
     (try dsimp only at *))
  mp_case obligation =>
    exfalso; (try simp_all) <;> omega
  all_goals
    first
    | (exfalso; omega)
    | (simp [List.take_zero]; done)
    | (simp_all [Nat.min_eq_right, List.take_of_length_le]; done)
    |
      (simp only [List.length_append, List.length_singleton, Vector.toList_set];
       rw [Nat.min_eq_left (by omega)] at hinv ⊢;
       have hdl : dst'.toList.length = dst.toList.length := @Vector.length_toList _ _ dst';
       refine toList_take_set_copy ?_ ?_ hinv <;> omega)

-- Write a `uint32` in network byte order to `w`.
set_option mp.autoProve false in
public mp def putU32 (w : &mut Writer UInt8) (v : UInt64) requires
  v < 2 ^ 32 ∧ w.pos + 4 ≤ w.end ensures
  w'.written = w.written ++ (encodeU32 v).map UInt8.toNat ∧ w'.pos = w.pos + 4 : Unit := do
  w.put (v >>> 24 &&& 255).toUInt8;
  w.put (v >>> 16 &&& 255).toUInt8;
  w.put (v >>> 8 &&& 255).toUInt8;
  w.put (v &&& 255).toUInt8

mp prove putU32 by
  mp_vcgen;
  all_goals
    (have hwi := w.inside;
     (try
         simp only [putU32.Pre, putU32.Post, encodeU32, Window.start_lo, Window.start_hi,
           Window.pos, Window.end, Scalar.bound, sizeMax, Scalar.toNat, id_eq, Nat.zero_add] at *);
     (try dsimp only at *))
  mp_case obligation =>
    exfalso; (try simp_all [and_255_lt]) <;> omega
  all_goals
    first
    | ((repeat' (apply And.intro)) <;> omega)
    |
      (refine ⟨⟨?_, by omega⟩, by omega⟩; rw [encodeBE_four];
       simp_all [written_put, Slice.toList_toVector, List.append_assoc])

set_option mp.autoProve false in
private mp def putBytes (w : &mut Writer UInt8) (s : &[UInt8]) requires
  s.len ≤ maxPacketLen ∧ w.pos + s.len ≤ w.end ensures
  w'.written = w.written ++ s.toList.map UInt8.toNat ∧ w'.pos = w.pos + s.len : Unit := do
  for b in s
      invariant pref _ =>
      w'.lo = w.lo + pref.length ∧
        w'.hi = w.hi ∧ w'.written = w.written ++ (s.toList.take pref.length).map UInt8.toNat do
    w.put b

mp prove putBytes by
  mp_vcgen
  all_goals
    ((try have hwi := w.inside);
     (try
         (have hspl := congrArg List.length hsplit;
          simp only [length_range_usize, List.length_append, List.length_cons] at hspl));
     (try obtain ⟨rfl, -⟩ := Range.split_usize hsplit);
     (try
         simp only [putBytes.Pre, putBytes.Post, Window.start_lo, Window.start_hi, Window.pos,
           Window.end, Slice.len, Slice.toVector, Scalar.bound, sizeMax, Scalar.toNat, id_eq,
           Nat.zero_add, length_range_usize] at *);
     (try dsimp only at *))
  mp_case obligation =>
    exfalso; (try simp_all) <;> omega
  mp_case loop_limit => omega
  mp_case loop_entry => simp [List.take_zero]
  mp_case loop_exit =>
    rw [hinv.1] at *; simp_all [List.take_of_length_le]; try omega
  mp_case loop_step =>
    first
    | ((repeat' (apply And.intro)) <;> omega)
    |
      (refine
         ⟨by
           simp; omega, by omega, ?_⟩;
       have hxlo : x.lo = w'.lo + 1 := ‹x.lo = w'.lo + 1 ∧ x.hi = w'.hi›.1;
       rw [hxlo, written_put, hinv.2.2]; simp only [List.length_append, List.length_singleton];
       rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
         List.map_append, List.map_singleton, List.append_assoc];
       rfl)

-- Write an SSH wire `string` (`uint32` length followed by bytes) to `w`.
set_option mp.autoProve false in
public mp def putString (w : &mut Writer UInt8) (s : &[UInt8]) requires
  s.len ≤ maxPacketLen ∧ w.pos + 4 + s.len ≤ w.end ensures
  w'.written = w.written ++ (encodeString s.toList).map UInt8.toNat ∧ w'.pos = w.pos + 4 + s.len :
  Unit := do
  putU32 (&mut w) s.len.toUInt64;
  putBytes (&mut w) s

mp prove putString by
  mp_vcgen
  all_goals
    ((try have := w_data.bounded); (try have := s.bounded);
     (try have := (‹Window 0 w_data.len›).inside); (try have hwi := w.inside);
     (try
         simp_all [putString.Pre, putString.Post, putU32.Pre, putU32.Post, putBytes.Pre,
           putBytes.Post, Slice.len, encodeString, Window.pos, Window.end, UInt64.toNat_ofNat',
           List.map_append, Vector.length_toList, sizeMax]))
  all_goals
    ((try rw [Nat.mod_eq_of_lt (by omega)] at *);
     (try
         (rcases h_putU32 with ⟨⟨h1, h2⟩, _⟩; rcases h_putBytes with ⟨⟨h3, h4⟩, _⟩; rw [h2] at h1;
          rw [h4] at h3; rw [h3, h1, List.append_assoc]));
     (try omega))

-- Read a `uint32` from `cr`, advancing the cursor on success and leaving it untouched on `err`.
set_option mp.autoProve false in
public mp def getU32 (cr : &mut Cursor UInt8) ensures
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
  let f : BE4 := ⟨#v[cr[0], cr[1], cr[2], cr[3]]⟩;
  cr.advance 4;
  return ok (BE4.get f)

mp prove getU32 by
  mp_vcgen
  all_goals
    ((try have hci := cr.inside); (try have := cr.start.inside); (try have _hcb := cr_data.bounded);
     (try (have hxl : x.toList = cr_data.toList := ‹_›; simp only [hxl] at *));
     (try have := ‹Window cr.lo cr.hi›.inside);
     (try
         simp only [getU32.Post, BE4.get.Post, Window.rest, Slice.len, Window.start_lo,
           Window.start_hi, UInt64.lt_iff_toNat_lt, Scalar.bound, sizeMax_eq, Scalar.toNat, id_eq,
           Nat.zero_add, Slice.toVector, Vector.getElem_mk, List.getElem_toArray] at *);
     (try dsimp at *); (try mp_split_hyps))
  mp_case obligation =>
    first
    | (exfalso; omega)
    |
      (exfalso;
       have _hge : 4 ≤ cr.hi - cr.lo :=
         Nat.le_of_not_lt fun hlt => ‹¬decide (cr.hi - cr.lo < 4) = true› (decide_eq_true hlt);
       omega)
  mp_case pre => exact trivial
  mp_case post.then =>
    have hlt : cr.hi - cr.lo < 4 := of_decide_eq_true ‹decide (cr.hi - cr.lo < 4) = true›;
    refine ⟨fun v hv => (by cases hv), fun _ => ⟨?_, trivial, trivial⟩⟩;
    simp only [decodeU32, List.length_take, List.length_drop]; rw [ite_eq_left (by omega)]
  mp_case post.else =>
    first
    | ((repeat' apply And.intro) <;> omega)
    |
      (have _hge : 4 ≤ cr.hi - cr.lo :=
         Nat.le_of_not_lt fun hlt => ‹¬decide (cr.hi - cr.lo < 4) = true› (decide_eq_true hlt);
       exact
         ⟨fun v hv =>
           (by
             cases hv;
             exact
               ⟨by
                 rw [show (2 ^ 32 : UInt64).toNat = 4294967296 from rfl]; omega, _,
                 decodeU32_window (lo := cr.lo) (hi := cr.hi) (by omega) (by omega)
                   (by simpa [Vector.toList_mk] using ‹r.toNat = _›.symm),
                 by simp_all⟩),
           fun h => (by cases h)⟩)

-- Read an SSH wire `string` into `out` bounded by `maxPacketLen`.
set_option mp.autoProve false in
public mp def getString (cr : &mut Cursor UInt8) (out : &mut [UInt8]) ensures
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
  let f : BE4 := ⟨#v[cr[0], cr[1], cr[2], cr[3]]⟩;
  let len := (BE4.get f).toUsize
  if len > maxPacketLen then
    return err ()
  if len > out.len then
    return err ()
  if cr.len - 4 < len then
    return err ()
  cr.advance 4;
  let s := cr.take len;
  copyBytes (&mut out) 0 s;
  return ok len

mp prove getString by
  mp_vcgen
  all_goals
    ((try have hci := cr.inside); (try have := cr.start.inside); (try have _ := cr_data.bounded);
     (try have := out.bounded);
     (try (have _hxl : x.toList = cr_data.toList := ‹_›; simp only [_hxl] at *));
     (try have := ‹Window cr.lo cr.hi›.inside);
     (try
         simp only [getString.Post, copyBytes.Pre, copyBytes.Post, BE4.get.Post,
           Slice.toList_ofVector, Vector.length_toList, Window.start_lo, Window.start_hi, Slice.len,
           Scalar.bound, sizeMax_eq, Scalar.toNat, id_eq, Nat.zero_add, List.take_zero,
           List.nil_append, decide_eq_true_eq, eq_self, true_and, Slice.toVector, Vector.getElem_mk,
           List.getElem_toArray] at *);
     (try dsimp at *); (try mp_split_hyps))
  all_goals
    ((try
         have _hge : 4 ≤ cr.hi - cr.lo :=
           Nat.le_of_not_lt fun hlt => ‹¬decide (cr.hi - cr.lo < 4) = true› (decide_eq_true hlt));
     (try
         have _hle : r.toNat ≤ cr.hi - cr.lo - 4 :=
           Nat.le_of_not_lt fun hlt =>
             ‹¬decide (cr.hi - cr.lo - 4 < r.toNat) = true› (decide_eq_true hlt)))
  mp_case obligation =>
    exfalso; omega
  mp_case pre =>
    first
    | exact trivial
    | (simp_all <;> omega)
  mp_case post.then post.else.then post.else.else.then post.else.else.else.then =>
    exact ⟨fun _ h => (by cases h), fun _ => rfl⟩
  mp_case post.else.else.else.else =>
    first
    |
      ((repeat' apply And.intro) <;>
          first
          | omega
          | (simp_all <;> omega))
    |
      (refine ⟨fun n hn => ?_, fun he => (by cases he)⟩; cases hn;
       have hu :=
         decodeU32_window (lo := cr.lo) (hi := cr.hi) (by omega) (by omega)
           (by simpa [Vector.toList_mk] using ‹r.toNat = _›.symm);
       have hdec :
         decodeString (Window.rest cr_data cr) =
           some
             ((cr_data.toList.drop (cr.lo + 4)).take r.toNat,
               (cr_data.toList.drop (cr.lo + 4 + r.toNat)).take (cr.hi - (cr.lo + 4 + r.toNat))) :=
         (by
           simp only [decodeString, Window.rest, hu, Option.bind_some];
           rw [ite_eq_left
               ⟨by
                 unfold maxPacketLen; omega, by
                 simp; omega⟩];
           simp only [List.take_take, Nat.min_eq_left (by omega : r.toNat ≤ cr.hi - (cr.lo + 4)),
             List.drop_take, List.drop_drop, Nat.sub_sub]);
       have _hmin : min r.toNat (cr_data.toList.length - (cr.lo + 4)) = r.toNat :=
         Nat.min_eq_left (by omega);
       refine ⟨by omega, _, _, hdec, (by simp [List.length_take, List.length_drop] <;> omega), ?_⟩;
       simp_all [Nat.add_eq_zero_iff, Window.rest, List.length_take, List.length_drop])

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
    bannerBodySpec body = some ⟨body.take sl, if hc then some (body.drop (sl + 1)) else none⟩ := by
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
      wire.length > bannerMaxLen ∨ wire.length < 10 ∨ wire.take bannerPrefixLen ≠ ssh20Prefix) :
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

private theorem vec_toArray_toList {α : Type _} {l : List α} {h : l.toArray.size = l.length} :
    (Vector.mk l.toArray h).toList = l := by simp

private theorem take_add_one_drop_all {l : List UInt8} {sl i : Nat} {b : UInt8} {p : UInt8 → Bool}
    (hsl : sl < i) (hi : i < l.length) (hb : l[i] = b)
    (hall : ((l.take i).drop (sl + 1)).all p = true) (hp : p b = true) :
    ((l.take (i + 1)).drop (sl + 1)).all p = true := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, hb, Option.toList_some,
    List.drop_append_of_le_length
      (by
        simp; omega),
    List.all_append];
  simp [hall, hp]

set_option mp.autoProve false in
private mp def findBannerEnd (wire : &[UInt8]) requires bannerPrefixLen + 2 ≤ wire.len ensures
  result + 1 ≤ wire.len ∧
    (result = 0 ↔ stripBannerEnd wire.toList = none) ∧
    (0 < result → stripBannerEnd wire.toList = some (wire.toList.take result)) :
  usize := do
  let last := wire.len - 1
  if wire[last] != '\n' then
    return 0
  if wire[last - 1] == '\r' then
    return last - 1
  return last

mp prove findBannerEnd by
  mp_vcgen;
  all_goals
    (have := wire.bounded;
     simp_all [findBannerEnd.Pre, findBannerEnd.Post, Slice.len, Slice.toVector, sizeMax_eq,
       stripBannerEnd, Nat.sub_sub])
  all_goals try omega
  all_goals (split <;> simp_all <;> try omega)
  all_goals (split <;> simp_all [List.take_take] <;> try omega)

set_option mp.autoProve false in
private mp def isSsh20Prefix (wire : &[UInt8]) requires bannerPrefixLen ≤ wire.len ensures
  (result = true → wire.toList.take bannerPrefixLen = ssh20Prefix) ∧
    (result = false → wire.toList.take bannerPrefixLen ≠ ssh20Prefix) :
  Bool := do
  if wire[0] != 'S' then
    return false
  if wire[1] != 'S' then
    return false
  if wire[2] != 'H' then
    return false
  if wire[3] != '-' then
    return false
  if wire[4] != '2' then
    return false
  if wire[5] != '.' then
    return false
  if wire[6] != '0' then
    return false
  if wire[7] != '-' then
    return false
  return true

mp prove isSsh20Prefix by
  mp_vcgen;
  all_goals
    ((try have := wire.bounded);
     simp_all [isSsh20Prefix.Pre, isSsh20Prefix.Post, Slice.len, Slice.toVector, ssh20Prefix,
       sizeMax_eq];
     (try omega))
  all_goals
    first
    |
      (intro h;
       have hj :
         ∀ j, j < 8 → wire.toList[j]? = [0x53, 0x53, 0x48, 0x2d, 0x32, 0x2e, 0x30, 0x2d][j]? :=
         (fun j hj => by
           have := congrArg (fun l : List UInt8 => l[j]?) h;
           simpa [List.getElem?_take, hj] using this);
       first
       | (have := hj 0 (by omega); simp_all; done)
       | (have := hj 1 (by omega); simp_all; done)
       | (have := hj 2 (by omega); simp_all; done)
       | (have := hj 3 (by omega); simp_all; done)
       | (have := hj 4 (by omega); simp_all; done)
       | (have := hj 5 (by omega); simp_all; done)
       | (have := hj 6 (by omega); simp_all; done)
       | (have := hj 7 (by omega); simp_all; done))
    |
      (apply
         List.ext_getElem
           (by
             simp; omega);
       intro j hj _; simp only [List.length_take] at hj;
       rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl |
           rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
         simp_all [List.getElem_take])

set_option mp.autoProve false in
private mp def isSoftByte (b : UInt8) ensures result = isSoftwareByte b.toUInt8 : Bool := do
  if b < 0x21 then
    return false
  if b > 0x7e then
    return false
  if b == '-' then
    return false
  return true

mp prove isSoftByte by
  mp_vcgen;
  all_goals
    (simp_all [isSoftByte.Pre, isSoftByte.Post, isSoftwareByte, beq_iff_eq, ← UInt8.toNat_inj,
       UInt8.lt_iff_toNat_lt];
     (try intro _); (try intro _); try omega)

set_option mp.autoProve false in
private mp def isCommByte (b : UInt8) ensures result = isCommentByte b.toUInt8 : Bool := do
  if b < 0x20 then
    return false
  if b > 0x7e then
    return false
  return true

mp prove isCommByte by
  mp_vcgen;
  all_goals
    (simp_all [isCommByte.Pre, isCommByte.Post, isCommentByte, UInt8.lt_iff_toNat_lt];
     (try intro _); try omega)

-- Validate and split an RFC 4253 identification line into software version and optional comments.
set_option mp.autoProve false in
public mp def atomic parseBanner (wire : &[UInt8]) (out : &mut BannerSpan) ensures
  (result = ok () → ∃ b, bannerSpec wire.toList = some b ∧ b = out'.spec wire.toList) ∧
    (result = err () → bannerSpec wire.toList = none) :
  Result Unit Unit := do
  if wire.len < bannerPrefixLen + 2 then
    return err ()
  if wire.len > bannerMaxLen then
    return err ()
  let okPfx := isSsh20Prefix wire
  if !okPfx then
    return err ()
  let endPos := findBannerEnd wire
  if endPos ≤ bannerPrefixLen then
    return err ()
  let bodyLen := endPos - bannerPrefixLen
  let mut softLen := bodyLen;
  let mut hasComments := false;
  let mut okBanner := true
  for i in 0...<min bodyLen bannerLineBodyMax
      invariant pref _ =>
      (okBanner' = false → bannerSpec wire.toList = none) ∧
        (okBanner' = true →
          (hasComments' = false →
              softLen' = bodyLen ∧
                (((wire.toList.drop bannerPrefixLen).take bodyLen).take
                        (min pref.length bodyLen)).all
                    isSoftwareByte =
                  true) ∧
            (hasComments' = true →
              1 ≤ softLen' ∧
                softLen' < min pref.length bodyLen ∧
                ((wire.toList.drop bannerPrefixLen).take bodyLen)[softLen']? = some 0x20 ∧
                (((wire.toList.drop bannerPrefixLen).take bodyLen).take softLen').all
                    isSoftwareByte =
                  true ∧
                ((((wire.toList.drop bannerPrefixLen).take bodyLen).take
                            (min pref.length bodyLen)).drop
                        (softLen' + 1)).all
                    isCommentByte =
                  true)) do
    if okBanner then
      let b := wire[bannerPrefixLen + i]
      if !hasComments then
        if b == ' ' then
          if i == 0 then
            okBanner := false
          else
            hasComments := true
            softLen := i
        else if !isSoftByte b then
          okBanner := false
      else if !isCommByte b then
        okBanner := false
  if !okBanner then
    return err ()
  out := ⟨softLen, bodyLen, hasComments⟩;
  return ok ()

mp prove parseBanner by
  mp_vcgen
  all_goals
    ((try have := wire.bounded); (try obtain ⟨rfl, -⟩ := Range.split_usize hsplit);
     (try
         simp only [parseBanner.Post, isSsh20Prefix.Pre, isSsh20Prefix.Post, findBannerEnd.Pre,
           findBannerEnd.Post, isSoftByte.Pre, isSoftByte.Post, isCommByte.Pre, isCommByte.Post,
           BannerSpan.spec, Slice.len, Slice.toVector, vec_toArray_toList, length_range_usize,
           List.length_append, List.length_singleton, Scalar.bound, sizeMax_eq, Scalar.toNat, id_eq,
           Nat.zero_add, bannerPrefixLen, decide_eq_true_eq, Bool.not_eq_true', Bool.not_eq_true,
           Bool.not_eq_false, eq_self, true_and, ↓reduceIte, UInt8.ofNat_toNat] at *);
     (try simp only [Vector.getElem_mk, List.getElem_toArray] at *); (try dsimp only at *))
  mp_case obligation =>
    exfalso; (try cases hasComments') <;> simp_all <;> try omega
  mp_case pre =>
    first
    | exact trivial
    | (simp_all; try omega)
  mp_case loop_entry =>
    simp [List.length_nil, List.take_zero]; (all_goals (intro h; cases h))
  mp_case post =>
    (repeat' apply And.intro);
    all_goals
      first
      | trivial
      | omega
      | (intro _; trivial)
      | (intro h; cases h; done)
      | (intro _ h; cases h; done)
      | (intro _; apply bannerSpec_none_bad_hdr; left; omega)
      | (intro _; apply bannerSpec_none_bad_hdr; right; left; omega)
      |
        (intro _; have _hp := h_isSsh20Prefix.2 (by assumption); apply bannerSpec_none_bad_hdr;
         right; right; simp_all)
      |
        (intro _; apply bannerSpec_none_bad_end;
         have _hxw : x.toList = wire.toList := (by assumption); rw [_hxw] at h_findBannerEnd;
         by_cases hz : r = 0; exact Or.inl (h_findBannerEnd.2.1.mp hz);
         exact
           Or.inr
             ⟨wire.toList.take r, h_findBannerEnd.2.2 (by omega), by
               simp [bannerPrefixLen] <;> omega⟩)
  mp_case loop_exit =>
    (repeat' apply And.intro);
    all_goals
      first
      | trivial
      | (intro h; cases h; done)
      | (intro _ h; cases h; done)
      | (simp_all; try omega; done)
      | skip
  mp_case
    loop_exit.i.else.else.else.else.else.left.left =>
    have hpfx : wire.toList.take 8 = ssh20Prefix :=
      (by
        first
        | exact h_isSsh20Prefix
        | (have _ := h_isSsh20Prefix.1 (by simp_all); simp_all))
    have hst : stripBannerEnd wire.toList = some (wire.toList.take r) :=
      (by
        have _ := h_findBannerEnd.2.2 (by omega); simp_all)
    have _hr : r + 1 ≤ wire.toList.length := h_findBannerEnd.1;
    have ⟨_hs1, _hs2, _hs3, _hs4⟩ :
      1 ≤ softLen' ∧ softLen' ≤ r - 8 ∧ r ≤ 254 ∧ (hasComments' = true → softLen' + 1 ≤ r - 8) :=
      (by assumption)
    have _hlen : (List.take (r - 8) (List.drop 8 wire.toList)).length = r - 8 :=
      List.length_take_of_le
        (by
          simp only [List.length_drop]; omega)
    rw [show
        List.take softLen' (List.drop 8 wire.toList) =
          List.take softLen' (List.take (r - 8) (List.drop 8 wire.toList))
        by rw [List.take_take, Nat.min_eq_left (by omega)],
      bannerSpec_of_line
        (by
          simp [bannerMaxLen]; omega)
        (by
          simp [bannerPrefixLen]; omega)
        hst hpfx]
    apply
      bannerBodySpec_of_parts
        (by
          rw [_hlen, bannerLineBodyMax]; omega)
        (by omega)
        (by
          rw [_hlen]; omega)
        (fun h => by
          rw [_hlen]; have := hinv.1 h; simp_all)
        (fun h =>
          ⟨by
            rw [_hlen]; exact _hs4 h, by
            have _ := hinv.2 h; simp_all⟩)
        (by cases hasComments' <;> simp_all [List.take_take])
        (by cases hasComments' <;> simp_all [List.take_take])
  mp_case loop_step.i.else.else.else.else.else.else =>
    exact ⟨fun _ => hinv.1 ‹okBanner' = false›, fun h => absurd h (by simp [‹okBanner' = false›])⟩
  mp_case loop_step.i.else.else.else.else.then =>
    have _h_r_le : r ≤ 254 :=
      (by
        simp_all; omega);
    rw [Nat.min_eq_right (by omega : r - 8 ≤ 246),
      Nat.min_eq_right (by omega : r - 8 ≤ pref.length)] at *;
    exact hinv
  mp_case
    loop_step.i.else.else.else.else.else.then =>
    first
    | (rename_i endPos _ _ _ _ _ _; have _ : endPos + 1 ≤ x.toList.length := h_findBannerEnd.1)
    | (obtain ⟨endPos, heq⟩ : ∃ n, r = n := ⟨r, rfl⟩; subst r)
    have _h_r_le : endPos ≤ 254 :=
      (by
        simp_all; omega);
    have hpfx : wire.toList.take 8 = ssh20Prefix :=
      (by
        have _ := h_isSsh20Prefix.1 (by simp_all); simp_all)
    have hst : stripBannerEnd wire.toList = some (wire.toList.take endPos) :=
      (by
        have _ := h_findBannerEnd.2.2 (by omega); simp_all)
    have hsp : bannerSpec wire.toList = bannerBodySpec ((wire.toList.drop 8).take (endPos - 8)) :=
      bannerSpec_of_line
        (by
          simp [bannerMaxLen]; omega)
        (by
          simp [bannerPrefixLen]; omega)
        hst hpfx
    have hgi :
      ((wire.toList.drop 8).take (endPos - 8))[pref.length]? = some wire.toList[8 + pref.length] :=
      (by
        rw [List.getElem?_take, if_pos (by omega), List.getElem?_drop,
          List.getElem?_eq_getElem (by omega)])
    have hge :
      ((wire.toList.drop 8).take (endPos - 8))[pref.length]'(by
            simp; omega) =
        wire.toList[8 + pref.length] :=
      (by simp [List.getElem_take, List.getElem_drop])
    rw [Nat.min_eq_left (by omega : pref.length ≤ endPos - 8)] at hinv;
    rw [Nat.min_eq_left (by omega : pref.length + 1 ≤ endPos - 8)]; constructor
  mp_case loop_step.i.else.else.else.else.else.then.then.then.then.left
    loop_step.i.else.else.else.else.else.then.then.else.then.left =>
    intro _; rw [hsp]; have ⟨_, hs2⟩ := (hinv.2 ‹okBanner' = true›).1 ‹hasComments' = false›;
    apply
      bannerBodySpec_none_of_bad (i := pref.length)
        (by
          simp; try omega)
        hs2
        (by
          rw [hge]; simp_all [isSoftwareByte, beq_iff_eq])
        (by
          rw [hge]; intro h0; (try rw [h0] at hge); simp_all [beq_iff_eq])
  mp_case loop_step.i.else.else.else.else.else.then.then.then.else.left
    loop_step.i.else.else.else.else.else.then.then.else.else.left
    loop_step.i.else.else.else.else.else.then.else.else.left =>
    intro _; exact hinv.1 ‹okBanner' = false›
  mp_case loop_step.i.else.else.else.else.else.then.else.then.left =>
    intro _; rw [hsp];
    have ⟨_, _, hc3, hc4, _⟩ := (hinv.2 ‹okBanner' = true›).2 ‹hasComments' = true›;
    apply
      bannerBodySpec_none_of_bad_comm (sl := softLen') (i := pref.length) (by omega)
        (by
          simp; try omega)
        hc3 hc4;
    rw [hge]; simp_all
  mp_case loop_step.i.else.else.else.else.else.then.then.then.then.right
    loop_step.i.else.else.else.else.else.then.then.else.then.right
    loop_step.i.else.else.else.else.else.then.else.then.right =>
    intro h; cases h
  mp_case loop_step.i.else.else.else.else.else.then.then.then.else.right =>
    intro _; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩;
    have ⟨_, hs2⟩ := (hinv.2 ‹okBanner' = true›).1 ‹hasComments' = false›;
    have hne0 : 1 ≤ pref.length :=
      (by
        cases pref with
        | nil => simp at *
        | cons => simp);
    exact
      ⟨hne0, by omega, by rw [hgi, show wire.toList[8 + pref.length] = 32 by simp_all [beq_iff_eq]],
        hs2, by
        rw [List.drop_of_length_le
              (by
                simp [List.length_take]; try omega)] <;>
          try rfl⟩
  mp_case loop_step.i.else.else.else.else.else.then.then.else.else.right =>
    intro _; have ⟨hs1, hs2⟩ := (hinv.2 ‹okBanner' = true›).1 ‹hasComments' = false›;
    refine
      ⟨fun _ => ⟨hs1, ?_⟩, fun h =>
        (by
          rw [‹hasComments' = false›] at h; cases h)⟩;
    rw [List.take_add_one, hgi, Option.toList_some, List.all_append];
    refine Bool.and_eq_true_iff.mpr ⟨hs2, ?_⟩; simp_all
  mp_case loop_step.i.else.else.else.else.else.then.else.else.right =>
    intro _; have ⟨hc1, _, hc3, hc4, hc5⟩ := (hinv.2 ‹okBanner' = true›).2 ‹hasComments' = true›;
    exact
      ⟨fun h =>
        (by
          rw [‹hasComments' = true›] at h; cases h),
        fun _ =>
        ⟨hc1, by omega, hc3, hc4,
          take_add_one_drop_all (by omega) (by simp <;> omega) rfl hc5 (by simp_all)⟩⟩

private theorem take8_sets (l : List UInt8) (h : 8 ≤ l.length) (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((((((((l.set 0 b0).set 1 b1).set 2 b2).set 3 b3).set 4 b4).set 5 b5).set 6 b6).set 7 b7).take
        8 =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
  rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    first
    | (exfalso; simp at h; done)
    | rfl

set_option mp.autoProve false in
private mp def writeBannerPrefix (out : &mut [UInt8]) requires bannerPrefixLen ≤ out.len ensures
  out'.toList.take bannerPrefixLen = ssh20Prefix : Unit := do
  out[0] := 'S';
  out[1] := 'S';
  out[2] := 'H';
  out[3] := '-';
  out[4] := '2';
  out[5] := '.';
  out[6] := '0';
  out[7] := '-'

mp prove writeBannerPrefix by
  mp_vcgen;
  all_goals
    (have := out.bounded; have := out.toVector.size_toArray;
     simp_all [writeBannerPrefix.Pre, writeBannerPrefix.Post, Slice.len, Slice.toVector,
       ssh20Prefix, sizeMax])
  all_goals
    first
    | omega
    | (apply take8_sets; omega)

-- Format `body` into `out` as `SSH-2.0-<body>\r\n`, returning the written length or `err` if `out` is too small.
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
  let total := 10 + body.len;
  if out.len < total then
    return err ()
  writeBannerPrefix (&mut out);
  copyBytes (&mut out) 8 body;
  out[8 + body.len] := '\r';
  out[9 + body.len] := '\n';
  return ok total

mp prove formatBanner by
  mp_vcgen
  all_goals
    ((try have := body.bounded); (try have := out.bounded);
     (try rcases ‹formatBanner.Pre _ _› with ⟨b, hwf, hbody⟩);
     (try have := encodeBannerSpec_bounds hwf); (try simp only [Slice.toList_ofVector] at *);
     (try
         simp only [formatBanner.Post, writeBannerPrefix.Pre, writeBannerPrefix.Post, copyBytes.Pre,
           copyBytes.Post, Slice.len, Slice.toVector, Vector.toList_set, Vector.length_toList,
           encodeBannerSpec, List.length_append, List.length_cons, List.length_nil, Scalar.bound,
           sizeMax, Scalar.toNat, id_eq, bannerPrefixLen, bannerMaxLen, Nat.zero_add, Nat.sub_zero,
           decide_eq_true_eq, Result.ok.injEq, eq_self, true_and, ↓reduceIte] at *);
     (try dsimp only at *))
  mp_case obligation =>
    exfalso; simp_all; try omega
  all_goals repeat' apply And.intro
  all_goals
    first
    | trivial
    | (intro _; trivial)
    | (intro h; cases h; done)
    | (intro _ h; cases h; done)
    | (intro _; simp_all; try omega; done)
    | (simp_all; try omega; done)
  mp_case post.else.left.left =>
    intro hn; subst hn;
    refine
      ⟨by
        simp_all [ssh20Prefix]; try omega, b, hwf, by simp_all, ?_⟩;
    have _hl : (bannerBodyBytes b).length + 10 ≤ out.toList.length :=
      (by
        simp_all [ssh20Prefix]; try omega);
    have hbl : ∀ {n} {v : Vector UInt8 n}, v.toList.length = n := (fun {n} {v} => by simp);
    rw [show 10 + (bannerBodyBytes b).length = (9 + (bannerBodyBytes b).length) + 1 by omega,
      take_set_succ _
        (by
          rw [List.length_set, hbl]; simp_all; try omega),
      show 9 + (bannerBodyBytes b).length = (8 + (bannerBodyBytes b).length) + 1 by omega,
      take_set_succ _
        (by
          rw [hbl]; simp_all; try omega)];
    simp_all [ssh20Prefix, List.append_assoc]

/-! ## Binary packet codec implementations -/

-- Compute the minimum RFC 4253 padding length (at least 4) for `payloadLen` bytes so the packet aligns to 8 bytes.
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
      ¬PacketSpec.Wf ⟨payload.toList, padding.toList⟩ ∨ out.len < 5 + payload.len + padding.len) :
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
  copyBytes (&mut out) 5 payload;
  copyBytes (&mut out) (5 + payload.len) padding;
  return ok totalLen

mp prove encodePacket by
  mp_vcgen
  all_goals
    ((try have := payload.bounded); (try have := padding.bounded); (try have := out.bounded);
     (try
         simp only [encodePacket.Post, copyBytes.Pre, copyBytes.Post, encodePacketSpec,
           Slice.toList_ofVector, Vector.length_toList, Slice.len, Slice.toVector, Scalar.bound,
           sizeMax_eq, Scalar.toNat, id_eq, PacketSpec.Wf, Vector.toList_set, Nat.sub_zero,
           decide_eq_true_eq, bne_iff_ne, eq_self, true_and, ↓reduceIte] at *);
     (try dsimp only at *))
  mp_case pre => simp_all <;> try omega
  mp_case obligation =>
    exfalso; (try simp_all [and_255_lt]) <;> omega
  all_goals repeat' apply And.intro
  all_goals
    first
    | trivial
    | (intro _; trivial)
    | (intro h; cases h; done)
    | (intro _ h; cases h; done)
    |
      (intro _; left;
       simp only [minPaddingLen, maxPaddingLen, minPacketLen, maxPacketLen, packetBlockSize] at *;
       omega)
    | (intro _; right; omega)
    | (simp_all; try omega; done)
    | skip
  mp_case
    post.else.else.else.else.else.else.else.left.left =>
    let v : UInt64 := 1 + UInt64.ofNat payload.toList.length + UInt64.ofNat padding.toList.length
    have hv : v.toNat = 1 + payload.toList.length + padding.toList.length := by
      simp [v, UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega : 1 + payload.toList.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : payload.toList.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : padding.toList.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 1 + payload.toList.length + padding.toList.length < 2 ^ 64)]
    have hb3 :
      (1 + UInt8.ofNat payload.toList.length + UInt8.ofNat padding.toList.length &&& 255) =
        (v &&& 255).toUInt8 := by
      apply UInt8.toNat_inj.mp; simp [v, UInt8.toNat_and, UInt8.toNat_add, UInt8.toNat_ofNat']
    have h5 :
      (((((out.toList.set 0 ((v >>> 24).toUInt8 &&& 255)).set 1 ((v >>> 16).toUInt8 &&& 255)).set 2
                      ((v >>> 8).toUInt8 &&& 255)).set
                  3
                  (1 + UInt8.ofNat payload.toList.length + UInt8.ofNat padding.toList.length &&&
                    255)).set
              4 (UInt8.ofNat padding.toList.length)).take
          5 =
        encodeU32 (1 + payload.toList.length + padding.toList.length) ++
          [UInt8.ofNat padding.toList.length] := by
      rw [take5_sets _ (by omega), encodeU32, ← hv, encodeBE_four];
      simp only [toUInt8_and_255, hb3]; rfl
    refine
      ⟨by omega, by
        simp only [minPacketLen, maxPacketLen, packetBlockSize]; omega, ?_⟩;
    rw [show
        4 + (1 + payload.toList.length + padding.toList.length) =
          5 + payload.toList.length + padding.toList.length
        by omega,
      h_copyBytes_2,
      show
        List.take 5 (((((out.toList.set 0 _).set 1 _).set 2 _).set 3 _).set 4 _) =
          encodeU32 (1 + payload.toList.length + padding.toList.length) ++
            [UInt8.ofNat padding.toList.length]
        from (by simpa [v] using h5),
      List.append_assoc, List.singleton_append]

private theorem packetWireSpec_of_hdr {wire : List UInt8} {pktLen : Nat}
    (hb :
      minPacketLen ≤ wire.length ∧ wire.length ≤ maxPacketLen ∧ wire.length % packetBlockSize = 0)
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

private theorem take4_list (l : List UInt8) (hlen : 4 ≤ l.length) :
    l.take 4 = [l[0], l[1], l[2], l[3]] := by
  simpa using take4_eq_list l 0 l.length hlen (Nat.le_refl _)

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
  copyBytes (&mut payloadOut) 0 (&wire[5...<5 + payloadLen]);
  return ok payloadLen

mp prove decodePacket by
  mp_vcgen
  all_goals
    ((try have := wire.bounded); (try have := payloadOut.bounded);
     (try
         simp only [BE4.get.Post, copyBytes.Pre, copyBytes.Post, Slice.toList_ofVector,
           Vector.length_toList, Slice.len, Scalar.bound, sizeMax_eq, Scalar.toNat, id_eq,
           Nat.zero_add, List.take_zero, List.nil_append, Nat.sub_zero, decide_eq_true_eq,
           bne_iff_ne, eq_self, true_and, ↓reduceIte, Slice.toVector, Vector.getElem_mk,
           List.getElem_toArray] at *);
     (try dsimp at *))
  mp_case pre => simp_all <;> try omega
  mp_case obligation =>
    (try have := UInt8.toNat_lt (wire.toList[4]'(by omega))); exfalso; (try simp_all) <;> omega
  all_goals repeat' apply And.intro
  all_goals
    first
    | trivial
    | (intro _; trivial)
    | (intro h; cases h; done)
    | (intro _ h; cases h; done)
    |
      ((try intro _); left; simp only [packetWireSpec, minPacketLen, maxPacketLen, packetBlockSize];
       rw [ite_eq_right (by omega)])
    | ((try have := UInt8.toNat_lt (wire.toList[4]'(by omega))); omega)
    | (simp_all; try omega; done)
    | skip
  all_goals
    have hdec : decodeBE (wire.toList.take 4) = r.toNat := by
      rw [take4_list wire.toList (by omega)];
      first
      | exact h_get.1.symm
      | (simp only [← h_else_5, h_get.1])
    have h4 : (wire.toList.getD 4 0).toNat = wire.toList[4].toNat := by
      simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : 4 < wire.toList.length)]
    (try intro _);
    rw [packetWireSpec_of_hdr
        (by
          simp only [minPacketLen, maxPacketLen, packetBlockSize];
          exact ⟨by omega, by omega, by omega⟩)
        hdec,
      h4]
    by_cases hwf :
      minPacketBodyLen ≤ r.toNat ∧
        4 + r.toNat = wire.toList.length ∧
        minPaddingLen ≤ wire.toList[4].toNat ∧ 1 + wire.toList[4].toNat ≤ r.toNat
    · rw [if_pos hwf];
      first
      |
        (exfalso; simp only [minPacketBodyLen, minPaddingLen] at hwf; rcases hwf with ⟨_, _, _, _⟩;
         (try have := h_get.1); omega)
      |
        (right;
         exact ⟨_, rfl, by simp only [List.length_take, List.length_drop, h_get.1] <;> omega⟩)
      |
        (rw [h_get.1];
         exact
           ⟨_, rfl, by simp only [List.length_take, List.length_drop] <;> omega, by
             simpa [Nat.min_eq_left
                   (by omega :
                     wire.toList.length - 4 - 1 - wire.toList[4].toNat ≤
                       wire.toList.length - 5)] using
               h_copyBytes⟩)
    · rw [if_neg hwf];
      first
      | (left; rfl)
      |
        (exfalso; apply hwf; simp only [minPacketBodyLen, minPaddingLen] at *;
         (try have := h_get.1); exact ⟨by omega, by omega, by omega, by omega⟩)

/-- Decoding the slice produced by `encodePacket` recovers `payload` and its byte length. -/
public theorem encodePacket_decodePacket {payload padding out wire payloadOut : Slice UInt8}
    {out' : Arr UInt8 out.len} {payloadOut' : Arr UInt8 payloadOut.len} {n m : Nat}
    (henc : encodePacket.Post payload padding out (ok n) out')
    (hwire : wire.toList = out'.toList.take n)
    (hdec : decodePacket.Post wire payloadOut (ok m) payloadOut') :
    m = payload.toList.length ∧ payloadOut'.toList.take m = payload.toList := by
  obtain ⟨_, _, _, _, hwf, htake⟩ := henc.1.1 n rfl; obtain ⟨p, hp, rfl, _, hout⟩ := hdec.1.1 m rfl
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

-- Advance `sess` atomically, updating `state` and incrementing `seqIn` modulo `2^32` on accepted packets.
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
