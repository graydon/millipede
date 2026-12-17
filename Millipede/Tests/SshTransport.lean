module

public import Millipede.Examples.Ssh.Transport

/-!
# Tests for the RFC 4253 SSH transport layer

Checks the pure specifications, state-machine safety, and axiom hygiene of
`Millipede.Examples.Ssh.Transport`:
1. `uint32` and `string` wire encoding/decoding round-trips and bounds rejections.
2. RFC 4253 version banner formatting, parsing, length caps, and character-set rejections.
3. Binary packet 8-byte block padding alignment, wire round-trips, and malformed packet checks.
4. Transport state-machine progression, monotonic rank, and out-of-order / pre-auth rejections.
5. `#guard_msgs` axiom audit across all pure specs and proved `mp def` operations.
-/

namespace Millipede.Tests.SshTransport

open Millipede Millipede.Lib.Ssh

/-! ## Wire codecs (`uint32` and `string`) -/

example : encodeU32 0 = [0, 0, 0, 0] := rfl
example : encodeU32 0x12345678 = [0x12, 0x34, 0x56, 0x78] := rfl
example : encodeU32 0xffffffff = [0xff, 0xff, 0xff, 0xff] := rfl

example : decodeU32 (encodeU32 0xdeadbeef ++ [0x41]) = some (0xdeadbeef, [0x41]) := rfl
example : decodeU32 [0x00, 0x01, 0x02] = none := rfl

example : encodeString [0x73, 0x73, 0x68] = [0, 0, 0, 3, 0x73, 0x73, 0x68] := rfl

example :
    decodeString (encodeString [0x01, 0x02, 0x03, 0x04] ++ [0x09]) =
      some ([0x01, 0x02, 0x03, 0x04], [0x09]) := by decide

example : decodeString [0, 0, 0, 5, 1, 2, 3, 4] = none := by decide
example : decodeString [0, 0, 0] = none := rfl

example (n : Nat) (hn : n < 2 ^ 32) (rest : List UInt8) :
    decodeU32 (encodeU32 n ++ rest) = some (n, rest) :=
  decodeU32_encodeU32 hn rest

example (s rest : List UInt8) (hs : s.length ≤ maxPacketLen) :
    decodeString (encodeString s ++ rest) = some (s, rest) :=
  decodeString_encodeString hs

/-! ## RFC 4253 version banner exchange -/

-- `"OpenSSH_9.6"`
private def softOpenSsh : List UInt8 :=
  [0x4f, 0x70, 0x65, 0x6e, 0x53, 0x53, 0x48, 0x5f, 0x39, 0x2e, 0x36]

-- `"comment 1"`
private def commentSample : List UInt8 :=
  [0x63, 0x6f, 0x6d, 0x6d, 0x65, 0x6e, 0x74, 0x20, 0x31]

private def bannerNoComment : BannerSpec := ⟨softOpenSsh, none⟩
private def bannerWithComment : BannerSpec := ⟨softOpenSsh, some commentSample⟩

example :
    encodeBannerSpec bannerNoComment =
      ssh20Prefix ++ softOpenSsh ++ [0x0d, 0x0a] := rfl

example : bannerSpec (encodeBannerSpec bannerNoComment) = some bannerNoComment := by decide
example : bannerSpec (encodeBannerSpec bannerWithComment) = some bannerWithComment := by decide

-- LF-only termination (`\n` without `\r`) is also accepted by `bannerSpec`.
example :
    bannerSpec (ssh20Prefix ++ softOpenSsh ++ [0x0a]) = some bannerNoComment := by decide

-- Maximum valid banner: `8` prefix + `245` software bytes + `2` CRLF bytes = `255` bytes.
example :
    let maxSoft := List.replicate 245 (0x61 : UInt8)
    let maxSpec : BannerSpec := ⟨maxSoft, none⟩
    (encodeBannerSpec maxSpec).length = 255 ∧
      bannerSpec (encodeBannerSpec maxSpec) = some maxSpec := by
  refine ⟨by simp only [encodeBannerSpec, bannerBodyBytes, ssh20Prefix, List.length_append,
      List.length_replicate, List.length_cons, List.length_nil],
    bannerSpec_encodeBannerSpec ?_⟩
  simp only [BannerSpec.Wf, bannerBodyMax, bannerBodyBytes, List.all_replicate, ne_eq]
  exact ⟨fun h => by
    have hl := congrArg List.length h
    simp only [List.length_replicate, List.length_nil] at hl
    omega, by decide, trivial, by simp only [List.append_nil, List.length_replicate]; decide⟩

-- Overlong banner (`256` bytes total: `8` + `246` + `2`) is rejected.
example :
    bannerSpec (ssh20Prefix ++ List.replicate 246 (0x61 : UInt8) ++ [0x0d, 0x0a]) = none := by
  simp only [bannerSpec, ite_eq_right_iff]
  intro h
  simp only [bannerMaxLen, ssh20Prefix, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil] at h
  omega

-- Invalid banners rejected: too short, wrong prefix, missing LF, bad software/comment bytes.
example : bannerSpec (ssh20Prefix ++ [0x0d, 0x0a]) = none := by decide
example : bannerSpec (ssh20Prefix ++ [0x0a]) = none := by decide
example :
    bannerSpec [0x53, 0x53, 0x48, 0x2d, 0x31, 0x2e, 0x39, 0x39, 0x2d, 0x61, 0x0d, 0x0a] =
      none := by decide
example : bannerSpec (ssh20Prefix ++ softOpenSsh ++ [0x0d]) = none := by decide
example : bannerSpec (ssh20Prefix ++ softOpenSsh ++ [0x0d, 0x0a, 0x78]) = none := by decide
example : bannerSpec (ssh20Prefix ++ [0x61, 0x2d, 0x62, 0x0d, 0x0a]) = none := by decide
example : bannerSpec (ssh20Prefix ++ [0x20] ++ commentSample ++ [0x0d, 0x0a]) = none := by decide
example : bannerSpec (ssh20Prefix ++ softOpenSsh ++ [0x20, 0x01, 0x0d, 0x0a]) = none := by decide
example : bannerSpec (ssh20Prefix ++ softOpenSsh ++ [0x20, 0x7f, 0x0d, 0x0a]) = none := by decide
example : bannerSpec (ssh20Prefix ++ [0x61, 0x00, 0x62, 0x0d, 0x0a]) = none := by decide

example {b : BannerSpec} (hb : b.Wf) :
    (encodeBannerSpec b).length ≥ bannerPrefixLen + 3 ∧
      (encodeBannerSpec b).length ≤ bannerMaxLen ∧
      bannerSpec (encodeBannerSpec b) = some b :=
  let h := encodeBannerSpec_bounds hb
  ⟨h.1, h.2, bannerSpec_encodeBannerSpec hb⟩

/-! ## RFC 4253 binary packet protocol -/

-- Minimum padding lengths for payloads 0..15 give 8-byte aligned wire lengths (`4 + 1 + n + pad`).
example :
    (List.range 16).map minPadFor =
      [11, 10, 9, 8, 7, 6, 5, 4, 11, 10, 9, 8, 7, 6, 5, 4] := rfl

example :
    (List.range 16).all (fun k =>
      let pad := minPadFor k
      minPaddingLen ≤ pad && pad < minPaddingLen + packetBlockSize &&
        (4 + 1 + k + pad) % packetBlockSize == 0) = true := rfl

private def pktEmpty : PacketSpec := ⟨[], List.replicate (minPadFor 0) 0x55⟩
private def pktFour : PacketSpec := ⟨[20, 1, 2, 3], List.replicate (minPadFor 4) 0xaa⟩
private def pktMultiBlock : PacketSpec :=
  ⟨[5, 0, 0, 0, 12, 0x73, 0x73, 0x68, 0x2d, 0x75, 0x73, 0x65, 0x72, 0x61, 0x75, 0x74, 0x68],
    List.replicate (minPadFor 17) 0x33⟩

example :
    encodePacketSpec pktFour =
      [0, 0, 0, 12, 7, 20, 1, 2, 3, 170, 170, 170, 170, 170, 170, 170] := by decide
example : packetWireSpec (encodePacketSpec pktEmpty) = some pktEmpty := by decide
example : packetWireSpec (encodePacketSpec pktFour) = some pktFour := by decide
example : packetWireSpec (encodePacketSpec pktMultiBlock) = some pktMultiBlock := by decide

-- Invalid packets rejected: <16 bytes, unaligned length, `padding_length < 4`, bad `packet_length`.
example : packetWireSpec (List.replicate 15 0) = none := by decide
example : packetWireSpec ([0, 0, 0, 13, 4] ++ List.replicate 12 0) = none := by decide
example : packetWireSpec ([0, 0, 0, 12, 3] ++ List.replicate 11 0) = none := by decide
example : packetWireSpec ([0, 0, 0, 11, 4] ++ List.replicate 11 0) = none := by decide
example : packetWireSpec ([0, 0, 0, 20, 4] ++ List.replicate 11 0) = none := by decide
example : packetWireSpec ([0, 0, 0, 12, 12] ++ List.replicate 11 0) = none := by decide

example {p : PacketSpec} (hp : p.Wf) :
    packetWireSpec (encodePacketSpec p) = some p :=
  packetWireSpec_encodePacketSpec hp

example {wire : List UInt8} {p : PacketSpec} (hw : packetWireSpec wire = some p) :
    minPacketLen ≤ wire.length ∧ wire.length ≤ maxPacketLen ∧
      wire.length % packetBlockSize = 0 ∧ p.Wf :=
  packetWireSpec_bounds hw

example {payload padding out wire payloadOut : Slice UInt8}
    {out' : Arr UInt8 out.len} {payloadOut' : Arr UInt8 payloadOut.len} {n m : Nat}
    (hEnc : encodePacket.Post payload padding out (ok n) out')
    (hWire : wire.toList = out'.toList.take n)
    (hDec : decodePacket.Post wire payloadOut (ok m) payloadOut') :
    m = payload.toList.length ∧ payloadOut'.toList.take m = payload.toList :=
  encodePacket_decodePacket hEnc hWire hDec

/-! ## RFC 4253 transport state machine -/

private def validSessionTrace : List TransportEvent :=
  [ .banner
  , .packet msgKexInit
  , .packet 30
  , .packet msgNewKeys
  , .packet 2
  , .packet 5
  , .packet 6
  , .packet 3
  , .packet 50
  , .packet msgUserauthSuccess
  , .packet 4
  , .packet 90
  ]

example : transportMonitor.run .init validSessionTrace = some .connected := by decide

-- Generic transport keep-alive (`IGNORE = 2`, `UNIMPLEMENTED = 3`, `DEBUG = 4`) post-NEWKEYS.
example : transportStepSpec .newKeys (.packet 2) = some .newKeys := by decide
example : transportStepSpec .userAuth (.packet 3) = some .userAuth := by decide
example : transportStepSpec .connected (.packet 4) = some .connected := by decide

-- Out-of-order, duplicate banner, pre-NEWKEYS auth, and pre-auth connection messages rejected.
example : transportStepSpec .init (.packet msgKexInit) = none := by decide
example : transportStepSpec .init (.packet 2) = none := by decide
example : transportStepSpec .bannerSent .banner = none := by decide
example : transportStepSpec .bannerSent (.packet 30) = none := by decide
example : transportStepSpec .kexInit (.packet 1) = none := by decide
example : transportStepSpec .kexInit (.packet 2) = none := by decide
example : transportStepSpec .kexInit (.packet msgNewKeys) = none := by decide
example : transportStepSpec .kexInit (.packet 5) = none := by decide
example : transportStepSpec .kexExchange (.packet 6) = none := by decide
example : transportStepSpec .kexExchange (.packet 50) = none := by decide
example : transportStepSpec .newKeys (.packet 90) = none := by decide
example : transportStepSpec .userAuth (.packet 80) = none := by decide
example : transportStepSpec .userAuth (.packet 98) = none := by decide

example (m : UInt8) : transportStepSpec .init (.packet m) = none :=
  transportStepSpec_rejects_preBanner m

example {s : TransportState} (hs : s.rank < TransportState.newKeys.rank) :
    transportStepSpec s (.packet 5) = none ∧ transportStepSpec s (.packet 50) = none :=
  ⟨transportStepSpec_rejects_preNewKeys_auth hs (Or.inl rfl),
    transportStepSpec_rejects_preNewKeys_auth hs (Or.inr (Or.inr ⟨by decide, by decide⟩))⟩

example {s : TransportState} (hs : s ≠ .connected) :
    transportStepSpec s (.packet 90) = none :=
  transportStepSpec_rejects_preAuth_conn hs (by decide) (by decide)

end Millipede.Tests.SshTransport

/-! ## Axiom audit -/

/-- info: 'Millipede.Lib.Ssh.ctEq.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Lib.Ssh.ctEq.spec

/-- info: 'Millipede.Lib.Ssh.ctEq.safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Lib.Ssh.ctEq.safe

/-- info: 'Millipede.Lib.Ssh.putString.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Lib.Ssh.putString.spec

/-- info: 'Millipede.Lib.Ssh.getU32.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Lib.Ssh.getU32.spec

/-- info: 'Millipede.Lib.Ssh.getString.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Lib.Ssh.getString.spec

/-- info: 'Millipede.Lib.Ssh.parseBanner.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Lib.Ssh.parseBanner.spec

/-- info: 'Millipede.Lib.Ssh.parseBanner.safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Lib.Ssh.parseBanner.safe

/-- info: 'Millipede.Lib.Ssh.formatBanner.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Lib.Ssh.formatBanner.spec

/-- info: 'Millipede.Lib.Ssh.encodePacket.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Lib.Ssh.encodePacket.spec

/-- info: 'Millipede.Lib.Ssh.decodePacket.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Lib.Ssh.decodePacket.spec

/-- info: 'Millipede.Lib.Ssh.encodePacket_decodePacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Lib.Ssh.encodePacket_decodePacket

/-- info: 'Millipede.Lib.Ssh.stepTransport.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Lib.Ssh.stepTransport.spec

/-- info: 'Millipede.Lib.Ssh.stepSession.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Lib.Ssh.stepSession.spec

/-- info: 'Millipede.Lib.Ssh.bannerSpec_encodeBannerSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Lib.Ssh.bannerSpec_encodeBannerSpec

/-- info: 'Millipede.Lib.Ssh.packetWireSpec_encodePacketSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Lib.Ssh.packetWireSpec_encodePacketSpec

/-- info: 'Millipede.Lib.Ssh.transportMonitor_connected_visited_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Lib.Ssh.transportMonitor_connected_visited_all
