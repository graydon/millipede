module

public import Millipede.Examples.Ssh.Base64
public import Millipede.Examples.Ssh.Channel
public import Millipede.Examples.Ssh.Keys

/-!
# SSH Base64, channel request, and Ed25519 key codec tests

Pure RFC 4648, RFC 4254 §6/§8, `ssh-ed25519`, `authorized_keys`, and real OpenSSH
`openssh-key-v1\0` test vectors, verified executable compositions, negative constant-time
`#guard_msgs` checks, and `#print axioms` guards.
-/

set_option experimental.vcgen true

namespace Millipede.Tests.SshKeys

open Millipede
open Millipede.Lib
open Millipede.Examples.Ssh
open Millipede.Examples.Ssh.Base64
open Millipede.Examples.Ssh.Channel
open Millipede.Examples.Ssh.Keys

/-! ## Real OpenSSH and RFC 4254 test vectors -/

private def testPk32 : List UInt8 :=
  [36, 71, 8, 209, 233, 46, 195, 56, 113, 210, 27, 30, 181, 131, 221, 37, 212, 165, 5, 19, 86, 180,
    131, 207, 48, 161, 180, 230, 69, 87, 47, 104]

private def testPubB64Bytes : List UInt8 :=
  (#b"AAAAC3NzaC1lZDI1NTE5AAAAICRHCNHpLsM4cdIbHrWD3SXUpQUTVrSDzzChtOZFVy9o").toList

private def testAuthPlainLine : List UInt8 :=
  (#b"ssh-ed25519 ").toList ++ testPubB64Bytes ++ (#b" alice@millipede\n").toList

private def testAuthOptsLine : List UInt8 :=
  (#b"no-port-forwarding,no-X11-forwarding ssh-ed25519 ").toList ++ testPubB64Bytes ++
    (#b" bob@host\r\n").toList

private def testAuthBlankLine : List UInt8 :=
  (#b"   \t  \n").toList

private def testAuthCommentLine : List UInt8 :=
  (#b"  # rotated key\r\n").toList

private def testUnencSecSeed : List UInt8 :=
  [45, 242, 237, 160, 142, 89, 179, 58, 142, 68, 107, 119, 157, 97, 7, 2, 14, 41, 241, 45, 154, 61,
    81, 199, 191, 165, 84, 212, 47, 34, 85, 116]

private def realOpenSshUnencKeyBytes : List UInt8 :=
  [111, 112, 101, 110, 115, 115, 104, 45, 107, 101, 121, 45, 118, 49, 0] ++
    [0, 0, 0, 4, 110, 111, 110, 101] ++
    [0, 0, 0, 4, 110, 111, 110, 101, 0, 0, 0, 0] ++
    [0, 0, 0, 1] ++
    [0, 0, 0, 51, 0, 0, 0, 11, 115, 115, 104, 45, 101, 100, 50, 53, 53, 49, 57, 0, 0, 0, 32] ++
    testPk32 ++
    [0, 0, 0, 152, 167, 32, 63, 226, 167, 32, 63, 226] ++
    [0, 0, 0, 11, 115, 115, 104, 45, 101, 100, 50, 53, 53, 49, 57, 0, 0, 0, 32] ++
    testPk32 ++
    [0, 0, 0, 64] ++
    testUnencSecSeed ++
    testPk32 ++
    [0, 0, 0, 15, 97, 108, 105, 99, 101, 64, 109, 105, 108, 108, 105, 112, 101, 100, 101] ++
    [1, 2, 3, 4, 5, 6]

private def testEncSalt16 : List UInt8 :=
  [42, 156, 225, 252, 45, 234, 189, 159, 178, 24, 209, 145, 191, 175, 77, 135]

private def testEncPk32 : List UInt8 :=
  [175, 139, 116, 62, 242, 227, 68, 27, 62, 38, 169, 126, 167, 109, 224, 212, 100, 28, 150, 76, 237,
    87, 0, 18, 187, 237, 16, 166, 22, 224, 4, 250]

private def testEncPriv1 : List UInt8 :=
  [132, 239, 2, 249, 32, 72, 25, 110, 162, 52, 4, 65, 182, 18, 230, 160, 196, 195, 231, 52, 4, 195,
    223, 34, 110, 222, 244, 198, 79, 65, 50, 101, 86, 57, 138, 118, 57, 124, 139, 92, 4, 169, 10,
    72, 125, 66, 244, 250]

private def testEncPriv2 : List UInt8 :=
  [179, 174, 190, 179, 215, 105, 18, 119, 43, 31, 250, 186, 74, 183, 35, 98, 167, 169, 163, 246, 58,
    186, 149, 190, 215, 230, 149, 39, 83, 240, 211, 34, 112, 14, 21, 171, 88, 0, 157, 199, 133, 129,
    64, 150, 144, 175, 32, 58]

private def testEncPriv3 : List UInt8 :=
  [58, 20, 249, 115, 109, 22, 192, 87, 85, 152, 150, 81, 111, 123, 34, 117, 247, 78, 72, 98, 170,
    252, 26, 229, 237, 252, 68, 106, 6, 121, 216, 133, 210, 13, 201, 24, 236, 11, 184, 31, 140, 68,
    57, 64, 145, 192, 124, 18]

private def testEncPrivBytes : List UInt8 :=
  testEncPriv1 ++ testEncPriv2 ++ testEncPriv3

private def realOpenSshEncKeyBytes : List UInt8 :=
  [111, 112, 101, 110, 115, 115, 104, 45, 107, 101, 121, 45, 118, 49, 0] ++
    [0, 0, 0, 10, 97, 101, 115, 50, 53, 54, 45, 99, 116, 114] ++
    [0, 0, 0, 6, 98, 99, 114, 121, 112, 116] ++
    [0, 0, 0, 24, 0, 0, 0, 16] ++
    testEncSalt16 ++
    [0, 0, 0, 16] ++
    [0, 0, 0, 1] ++
    [0, 0, 0, 51, 0, 0, 0, 11, 115, 115, 104, 45, 101, 100, 50, 53, 53, 49, 57, 0, 0, 0, 32] ++
    testEncPk32 ++
    [0, 0, 0, 144] ++
    testEncPrivBytes

private def sampleModes : List TermMode :=
  [⟨1, 3⟩, ⟨53, 1⟩]

private def samplePtyPkt : ChannelReqPacket :=
  ⟨7, .ptyReq true (#b"xterm-256color").toList 80 24 640 480 (encodeTermModes sampleModes)⟩

private def sampleWinPkt : ChannelReqPacket :=
  ⟨7, .windowChange 120 40 960 640⟩

private def sampleShellPkt : ChannelReqPacket :=
  ⟨7, .shell true⟩

private def sampleExecPkt : ChannelReqPacket :=
  ⟨7, .exec true (#b"uname -a").toList⟩

private def sampleSubsysPkt : ChannelReqPacket :=
  ⟨7, .subsystem true (#b"sftp").toList⟩

private def sampleEnvPkt : ChannelReqPacket :=
  ⟨7, .env false (#b"LANG").toList (#b"C.UTF-8").toList⟩

/-! ## Pure RFC 4648 Base64 vectors -/

theorem b64_rfc_empty : Base64.encode [] = [] ∧ Base64.decode [] = some [] := by decide

theorem b64_rfc_foobar :
    Base64.encode (#b"f").toList = (#b"Zg==").toList ∧
      Base64.encode (#b"fo").toList = (#b"Zm8=").toList ∧
      Base64.encode (#b"foo").toList = (#b"Zm9v").toList ∧
      Base64.encode (#b"foob").toList = (#b"Zm9vYg==").toList ∧
      Base64.encode (#b"fooba").toList = (#b"Zm9vYmE=").toList ∧
      Base64.encode (#b"foobar").toList = (#b"Zm9vYmFy").toList := by
  decide

theorem b64_rfc_decode_foobar :
    Base64.decode (#b"Zg==").toList = some (#b"f").toList ∧
      Base64.decode (#b"Zm8=").toList = some (#b"fo").toList ∧
      Base64.decode (#b"Zm9v").toList = some (#b"foo").toList ∧
      Base64.decode (#b"Zm9vYg==").toList = some (#b"foob").toList ∧
      Base64.decode (#b"Zm9vYmE=").toList = some (#b"fooba").toList ∧
      Base64.decode (#b"Zm9vYmFy").toList = some (#b"foobar").toList := by
  decide

theorem b64_reject_malformed :
    Base64.decode (#b"Zg").toList = none ∧
      Base64.decode (#b"Zm9?").toList = none ∧ Base64.decode (#b"Z===").toList = none := by
  decide

/-! ## Pure RFC 4254 §6/§8 channel request and terminal modes vectors -/

private theorem decodeAuthLine_eq_of_strip {line : List UInt8} {e : AuthKeyEntry}
    (hwf : e.WellFormed) (hlen : line.length ≤ maxAuthLineLen)
    (hstrip : stripTrailingEol line = stripTrailingEol (encodeAuthLine e)) :
    decodeAuthLine line = some e := by
  have he := decodeAuthLine_encodeAuthLine hwf
  have helen := length_encodeAuthLine hwf
  unfold decodeAuthLine at he ⊢
  rw [ite_eq_right (by omega), hstrip]
  rwa [ite_eq_right (by omega)] at he

theorem chan_term_modes_roundtrip :
    decodeTermModes (encodeTermModes sampleModes) = some sampleModes := by
  refine decodeTermModes_encode ⟨?_, by decide⟩
  intro m hm
  simp only [sampleModes, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> decide

theorem chan_term_modes_reject_missing_end : decodeTermModes [1, 0, 0, 0, 3] = none := by decide

theorem chan_requests_roundtrip :
    decodeChannelRequest (encodeChannelRequest samplePtyPkt) = some samplePtyPkt ∧
      decodeChannelRequest (encodeChannelRequest sampleWinPkt) = some sampleWinPkt ∧
      decodeChannelRequest (encodeChannelRequest sampleShellPkt) = some sampleShellPkt ∧
      decodeChannelRequest (encodeChannelRequest sampleExecPkt) = some sampleExecPkt ∧
      decodeChannelRequest (encodeChannelRequest sampleSubsysPkt) = some sampleSubsysPkt ∧
      decodeChannelRequest (encodeChannelRequest sampleEnvPkt) = some sampleEnvPkt := by
  refine
    ⟨decodeChannelRequest_encode ?_, decodeChannelRequest_encode trivial,
      decodeChannelRequest_encode trivial, decodeChannelRequest_encode ?_,
      decodeChannelRequest_encode ?_, decodeChannelRequest_encode ?_⟩
  · exact
      ⟨by decide, by
        rw [length_encodeTermModes]; decide⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide⟩

theorem chan_request_reject_bad_msg : decodeChannelRequest [99, 0, 0, 0, 7] = none := by decide

/-! ## Pure `ssh-ed25519`, `authorized_keys`, and `openssh-key-v1\0` vectors -/

theorem ssh_ed25519_pub_b64_matches :
    Base64.encode (encodeEd25519PubBlob testPk32) = testPubB64Bytes ∧
      decodeEd25519PubBlob (encodeEd25519PubBlob testPk32) = some testPk32 := by
  exact ⟨by decide, decodeEd25519PubBlob_encode testPk32 (by decide)⟩

theorem ssh_auth_plain_parses :
    decodeAuthLine testAuthPlainLine = some ⟨none, testPk32, (#b"alice@millipede").toList⟩ := by
  let e : AuthKeyEntry := ⟨none, testPk32, (#b"alice@millipede").toList⟩
  have hwf : e.WellFormed :=
    { pubLen := by decide
      optsValid := fun _ h => by cases h
      commentLen := by decide
      commentNoEol := fun b hb => by
        have h : ∀ x ∈ (#b"alice@millipede").toList, x ≠ '\r' ∧ x ≠ '\n' := by decide
        exact h b hb
      commentNoLeadSpace := fun b hb => by
        have : b = 'a' := by simpa [e] using hb.symm
        subst this
        decide }
  have hstrip : stripTrailingEol testAuthPlainLine = stripTrailingEol (encodeAuthLine e) := by
    have hb64 := ssh_ed25519_pub_b64_matches.1
    simp only [testAuthPlainLine, encodeAuthLine, e, hb64]
    decide
  have hlen : testAuthPlainLine.length ≤ maxAuthLineLen := by
    simp only [testAuthPlainLine, testPubB64Bytes, maxAuthLineLen, List.length_append,
      Vector.length_toList]
    decide
  exact decodeAuthLine_eq_of_strip hwf hlen hstrip

theorem ssh_auth_opts_parses :
    decodeAuthLine testAuthOptsLine =
      some
        ⟨some (#b"no-port-forwarding,no-X11-forwarding").toList, testPk32,
          (#b"bob@host").toList⟩ := by
  let opts := (#b"no-port-forwarding,no-X11-forwarding").toList
  let e : AuthKeyEntry := ⟨some opts, testPk32, (#b"bob@host").toList⟩
  have hwf : e.WellFormed :=
    { pubLen := by decide
      optsValid := fun o ho => by
        injection ho with ho'
        subst ho'
        refine ⟨by decide, by decide, by decide, by decide, ?_, by decide⟩
        intro b hb
        have : opts.head? = some b := hb
        have : b = 'n' := by simpa [opts] using this.symm
        subst this
        decide
      commentLen := by decide
      commentNoEol := fun b hb => by
        have h : ∀ x ∈ (#b"bob@host").toList, x ≠ '\r' ∧ x ≠ '\n' := by decide
        exact h b hb
      commentNoLeadSpace := fun b hb => by
        have : b = 'b' := by simpa [e] using hb.symm
        subst this
        decide }
  have hstrip : stripTrailingEol testAuthOptsLine = stripTrailingEol (encodeAuthLine e) := by
    have hb64 := ssh_ed25519_pub_b64_matches.1
    simp only [testAuthOptsLine, encodeAuthLine, e, opts, hb64]
    decide
  have hlen : testAuthOptsLine.length ≤ maxAuthLineLen := by
    simp only [testAuthOptsLine, testPubB64Bytes, maxAuthLineLen, List.length_append,
      Vector.length_toList]
    decide
  exact decodeAuthLine_eq_of_strip hwf hlen hstrip

theorem ssh_auth_skips_blank_and_comment :
    decodeAuthLine testAuthBlankLine = none ∧ decodeAuthLine testAuthCommentLine = none := by
  decide

private def testUnencBlock : Ed25519PrivBlock :=
  ⟨0xa7203fe2, testPk32, testUnencSecSeed ++ testPk32, (#b"alice@millipede").toList⟩

theorem ssh_openssh_unenc_roundtrip :
    ∃ b,
      decodeOpenSshUnencryptedEd25519 realOpenSshUnencKeyBytes = some b ∧
        b.pubKey = testPk32 ∧
        b.comment = (#b"alice@millipede").toList ∧
        encodeOpenSshUnencryptedEd25519 b = realOpenSshUnencKeyBytes := by
  have hbytes : encodeOpenSshUnencryptedEd25519 testUnencBlock = realOpenSshUnencKeyBytes := by
    unfold encodeOpenSshUnencryptedEd25519 encodeOpenSshEnvelope encodeEd25519PrivBlock encodeKdf
      encodeEd25519PubBlob realOpenSshUnencKeyBytes
    simp only [Parser.fmtLengthPrefixed, testUnencBlock,
      show (testUnencSecSeed ++ testPk32).length = 64 by simp [testUnencSecSeed, testPk32],
      show testPk32.length = 32 by decide, List.length_append, List.length_nil, List.append_nil,
      List.append_assoc, show Parser.fmtBE 4 64 = [0, 0, 0, 64] by decide,
      show Parser.fmtBE 4 32 = [0, 0, 0, 32] by decide,
      show Parser.fmtBE 4 0 = [0, 0, 0, 0] by decide,
      show Parser.fmtBE 4 1 = [0, 0, 0, 1] by decide,
      show Parser.fmtBE 4 (0xa7203fe2 : UInt32).toNat = [167, 32, 63, 226] by decide,
      show
          openSshMagicBytes = [111, 112, 101, 110, 115, 115, 104, 45, 107, 101, 121, 45, 118, 49, 0]
          by decide,
      show OpenSshCipher.none.nameBytes = [110, 111, 110, 101] by decide,
      show noneBytes = [110, 111, 110, 101] by decide,
      show ed25519AlgBytes = [115, 115, 104, 45, 101, 100, 50, 53, 53, 49, 57] by decide,
      show
          (#b"alice@millipede").toList =
            [97, 108, 105, 99, 101, 64, 109, 105, 108, 108, 105, 112, 101, 100, 101]
          by decide]
    simp only [List.cons_append, List.nil_append]
    rfl
  have hwf : testUnencBlock.WellFormed :=
    ⟨by decide, by simp [testUnencBlock, testUnencSecSeed, testPk32, ed25519PrivKeyLen], by
      simp [testUnencBlock, testUnencSecSeed, testPk32, ed25519PubKeyLen], by decide⟩
  refine ⟨testUnencBlock, ?_, rfl, rfl, hbytes⟩
  rw [← hbytes]
  exact decodeOpenSshUnencryptedEd25519_encode hwf

private def testEncEnvelope : OpenSshEnvelope :=
  ⟨.aes256Ctr, .bcrypt testEncSalt16 16, testEncPk32, testEncPrivBytes, []⟩

theorem ssh_openssh_enc_envelope_parses :
    ∃ env,
      decodeOpenSshEnvelope realOpenSshEncKeyBytes = some env ∧
        env.cipher = .aes256Ctr ∧
        env.authTag = [] ∧ encodeOpenSshEnvelope env = realOpenSshEncKeyBytes := by
  have hbytes : encodeOpenSshEnvelope testEncEnvelope = realOpenSshEncKeyBytes := by
    unfold encodeOpenSshEnvelope encodeKdf encodeEd25519PubBlob realOpenSshEncKeyBytes
    simp only [Parser.fmtLengthPrefixed, testEncEnvelope, show testEncSalt16.length = 16 by decide,
      show testEncPk32.length = 32 by decide,
      show testEncPrivBytes.length = 144 by
          simp [testEncPrivBytes, testEncPriv1, testEncPriv2, testEncPriv3],
      List.length_append, List.append_nil, List.append_assoc,
      show Parser.fmtBE 4 144 = [0, 0, 0, 144] by decide,
      show Parser.fmtBE 4 32 = [0, 0, 0, 32] by decide,
      show Parser.fmtBE 4 16 = [0, 0, 0, 16] by decide,
      show Parser.fmtBE 4 1 = [0, 0, 0, 1] by decide,
      show
          openSshMagicBytes = [111, 112, 101, 110, 115, 115, 104, 45, 107, 101, 121, 45, 118, 49, 0]
          by decide,
      show OpenSshCipher.aes256Ctr.nameBytes = [97, 101, 115, 50, 53, 54, 45, 99, 116, 114] by
          decide,
      show bcryptBytes = [98, 99, 114, 121, 112, 116] by decide,
      show ed25519AlgBytes = [115, 115, 104, 45, 101, 100, 50, 53, 53, 49, 57] by decide]
    simp only [List.cons_append, List.nil_append]
    rfl
  have hwf : testEncEnvelope.WellFormed :=
    { cipherKdfPair := by simp [testEncEnvelope]
      kdfValid := fun s r h => by
        cases h
        exact ⟨by decide, by decide, by decide⟩
      pubLen := by decide
      privBounds := by
        simp [testEncEnvelope, testEncPrivBytes, testEncPriv1, testEncPriv2, testEncPriv3,
          openSshCheckintsBytes, maxPrivSectionLen, OpenSshCipher.blockSize, openSshAesBlockSize]
      tagLen := rfl }
  refine ⟨testEncEnvelope, ?_, rfl, rfl, hbytes⟩
  rw [← hbytes]
  exact decodeOpenSshEnvelope_encode hwf

theorem ssh_openssh_aead_roundtrip :
    let env : OpenSshEnvelope :=
      ⟨.chacha20Poly1305, .bcrypt (List.replicate 16 7) 16, testPk32, List.replicate 16 9,
        List.replicate 16 5⟩
    decodeOpenSshEnvelope (encodeOpenSshEnvelope env) = some env := by
  refine decodeOpenSshEnvelope_encode ?_
  exact
    { cipherKdfPair := by simp
      kdfValid := fun s r h => by
        cases h
        exact ⟨by simp, by simp [maxBcryptSaltLen], by decide⟩
      pubLen := by decide
      privBounds := by
        simp [openSshCheckintsBytes, maxPrivSectionLen, OpenSshCipher.blockSize,
          openSshMinBlockSize]
      tagLen := by simp [OpenSshCipher.authLen, openSshAeadTagLen] }

/-! ## Verified executable compositions -/

set_option mp.autoProve false in
public mp def roundTripEd25519PubBlob (pkIn : &[UInt8]) (pkOut : &mut [UInt8]) requires
  pkIn.len = ed25519PubKeyLen ∧ ed25519PubKeyLen ≤ pkOut.len ensures
  result = ok () ∧ pkOut'.toList.take ed25519PubKeyLen = pkIn.toList : Result Unit Unit := do
  let mut buf : Arr UInt8 51 := .replicate _ 0
  let mut w := buf.writer
  encodeEd25519PubBlobExec (&mut w) pkIn
  let mut r := buf.reader
  decodeEd25519PubBlobExec (&mut r) (&mut pkOut)

private theorem rt_win_bounds {a b : Nat} {x : Slice UInt8} {w : Window 0 x.toList.length}
    {x1 : Window a b} (z : Window w.lo w.hi) (h1 : w.lo = x1.lo ∧ w.hi = x1.hi)
    (h2 : x1.lo = 0 ∧ x1.hi = 51) :
    0 ≤ z.lo ∧ z.lo ≤ z.hi ∧ z.hi ≤ 51 ∧ 51 ≤ 4294967295 := by
  have hi := z.inside
  exact ⟨by omega, hi.2.1, by omega, by decide⟩

private theorem rt_close {r : Result Unit Unit} {buf pkIn pkOut : List UInt8} {P : Prop}
    (hdec :
      (r = ok () → decodeEd25519PubBlob buf = some (pkOut.take 32) ∧ P) ∧
        (r = err () → decodeEd25519PubBlob buf = none))
    (hrt : decodeEd25519PubBlob buf = some pkIn) : r = ok () ∧ pkOut.take 32 = pkIn := by
  cases r with
  | err e =>
    cases e
    have hnone := hdec.2 rfl
    rw [hrt] at hnone
    cases hnone
  | ok p =>
    cases p
    have hsome := (hdec.1 rfl).1
    rw [hrt] at hsome
    exact ⟨rfl, (Option.some.inj hsome).symm⟩

private theorem rt_post_close {s3 s2 s1 s0 pkIn pkOut : Slice UInt8}
    {v_enc : Vector UInt8 s3.toList.length} {v_mid : Vector UInt8 51}
    {v_out : Vector UInt8 s0.toList.length} {v_ret : Vector UInt8 pkOut.toList.length}
    {w2 : Window 0 s3.toList.length} {b1 : Window w2.lo w2.hi} {w1 : Window 0 s1.toList.length}
    {b2 : Window w1.lo w1.hi} {r : Result Unit Unit} (hs3 : s3.toList.length = 51)
    (hw2 : w2.lo = 0 ∧ w2.hi = 51) (hb1 : b1.lo = w2.lo + 51 ∧ b1.hi = w2.hi)
    (henc : written v_enc.toList b1.lo = written s3.toList w2.lo ++ encodeEd25519PubBlob s2.toList)
    (hs2 : s2.toList = pkIn.toList) (hmid : v_mid.toList = v_enc.toList)
    (hs1 : s1.toList = v_mid.toList) (hw1 : w1.lo = 0 ∧ w1.hi = 51)
    (hret : v_ret.toList = v_out.toList) (hpk : pkIn.toList.length = 32)
    (hdec :
      (r = ok () →
          decodeEd25519PubBlob (Window.rest s1 w1) = some (List.take 32 v_out.toList) ∧
            Window.rest s1 b2 = []) ∧
        (r = err () → decodeEd25519PubBlob (Window.rest s1 w1) = none)) :
    r = ok () ∧ List.take 32 v_ret.toList = pkIn.toList := by
  have hlo : w2.lo = 0 := by omega
  have hb1_lo : b1.lo = 51 := by omega
  have hlen : v_enc.toList.length ≤ 51 := by
    rw [Vector.length_toList]; omega
  have henc' : v_enc.toList = encodeEd25519PubBlob pkIn.toList := by
    simpa only [written, hb1_lo, hlo, hs2, List.take_zero, List.nil_append,
      List.take_of_length_le hlen] using henc
  have hrest : Window.rest s1 w1 = encodeEd25519PubBlob pkIn.toList := by
    simp only [Window.rest, show w1.lo = 0 by omega, show w1.hi = 51 by omega, Nat.sub_zero,
      List.drop_zero, hs1, hmid]
    rw [List.take_of_length_le hlen, henc']
  have hrt : decodeEd25519PubBlob (Window.rest s1 w1) = some pkIn.toList := by
    rw [hrest]
    exact decodeEd25519PubBlob_encode pkIn.toList hpk
  rw [hret]
  exact rt_close hdec hrt

mp prove roundTripEd25519PubBlob by
  mp_vcgen
  all_goals
    simp only [roundTripEd25519PubBlob.Pre, roundTripEd25519PubBlob.Post,
      encodeEd25519PubBlobExec.Pre, encodeEd25519PubBlobExec.Post, decodeEd25519PubBlobExec.Pre,
      decodeEd25519PubBlobExec.Post, Window.pos, Window.end, Slice.len, Slice.toList_toVector,
      Slice.toList_ofVector, Vector.length_toList, Nat.zero_add, Nat.add_zero, Nat.sub_zero,
      and_self, ↓reduceIte, sizeMax_eq] at *
  all_goals
    try
      first
      | exact trivial
      | decide
      | exact Nat.le_refl _
      | ( have hb := pkOut.bounded
          simp only [sizeMax_eq] at hb
          exact ⟨Nat.le_refl _, hb⟩)
      | ( have hb := pkIn.bounded
          simp only [sizeMax_eq] at hb
          exact ⟨Nat.le_refl _, hb⟩)
      | ( have h1 := congrArg List.length (by assumption : _ = pkOut.toList)
          omega)
      | ( have h1 := congrArg List.length (by assumption : _ = pkIn.toList)
          omega)
      | ( have h1 :
            ∀ {s : Slice UInt8} {n : Nat} {v : Vector UInt8 n},
              s.toList = v.toList → s.toList.length = n :=
            fun h => by rw [h, Vector.length_toList]
          have := h1 (by assumption)
          omega)
      | (apply rt_win_bounds <;> assumption)
      | omega
  mp_case
    post =>
    have hs3 :
      ∀ {s : Slice UInt8} {v : Vector UInt8 51}, s.toList = v.toList → s.toList.length = 51 :=
      fun h => by rw [h, Vector.length_toList]
    refine
      rt_post_close (hs3 (by assumption)) (by omega) h_encodeEd25519PubBlobExec.1.2
        h_encodeEd25519PubBlobExec.1.1 (by assumption) (by assumption) (by assumption) (by omega)
        (by assumption) h_pre.1 h_decodeEd25519PubBlobExec

public mp def parseAuthLineWrapper (r : &mut Reader UInt8) (pkOut : &mut [UInt8]) requires
  ed25519PubKeyLen ≤ pkOut.len ensures
  (result = ok () →
      ∃ cmt,
        decodeAuthLine r.bytes = some ⟨none, pkOut'.toList.take ed25519PubKeyLen, cmt⟩ ∧
          r'.bytes = cmt) ∧
    (result = err () → True) :
  Result Unit Unit := decodeAuthEd25519LineExec (&mut r) (&mut pkOut)

public mp def validateModesWrapper (r : &mut Reader UInt8) ensures
  (∀ n, result = ok n → ∃ ms, decodeTermModes r.bytes = some ms ∧ ms.length = n) ∧
    (result = err () → decodeTermModes r.bytes = none) :
  Result Unit usize := validateTermModes (&mut r)

/-! ## Negative constant-time `#guard_msgs` checks -/

section ConstantTimeChecks

set_option mp.constantTime true

/-- error: `Millipede.Tests.SshKeys.branchOnCheckint` is checked in constant-time mode, but the
condition of an `if` has the label `Secrecy.secret`, so its time would depend on a secret -/
#guard_msgs (whitespace := lax) in
public mp def branchOnCheckint (c1 c2 : &[Secret UInt8])
    requires c1.len = 4 ∧ c2.len = 4 : UInt8 :=
  do
  if c1[0] == c2[0] then
    1
  else
    0

/-- error: in `Millipede.Tests.SshKeys.leakPrivBlockKey`, what
`Millipede.Lib.Codec.writeBytes` writes into `w_data` has the label `Secrecy.secret`,
which does not flow to `Secrecy.public` -/
#guard_msgs (whitespace := lax) in
public mp def leakPrivBlockKey (w : &mut Writer UInt8) (blk : &Arr (Secret UInt8) 64) requires
  w.pos + 64 ≤ w.end : Unit := Codec.writeBytes (&mut w) (&blk[0...<64])

/-- error: `Millipede.Tests.SshKeys.indexBySecretKey` is checked in constant-time mode, but an
array index has the label `Secrecy.secret`, so its time would depend on a secret -/
#guard_msgs (whitespace := lax) in
public mp def indexBySecretKey (sk : &Arr (Secret UInt8) 64) (tbl : &Arr UInt8 16) : UInt8 :=
  tbl[(sk[0] &&& 15).toUsize]

end ConstantTimeChecks

/-! ## Axiom hygiene -/

/-- info: 'Millipede.Examples.Ssh.Base64.decode_encode' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Millipede.Examples.Ssh.Base64.decode_encode

/-- info: 'Millipede.Examples.Ssh.Base64.decodeBase64.spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Millipede.Examples.Ssh.Base64.decodeBase64.spec

/-- info: 'Millipede.Examples.Ssh.Channel.decodeChannelRequest_encode' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Millipede.Examples.Ssh.Channel.decodeChannelRequest_encode

/-- info: 'Millipede.Examples.Ssh.Channel.decodeChannelRequestExec.spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Millipede.Examples.Ssh.Channel.decodeChannelRequestExec.spec

/-- info: 'Millipede.Examples.Ssh.Keys.decodeEd25519PubBlob_encode' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Millipede.Examples.Ssh.Keys.decodeEd25519PubBlob_encode

/-- info: 'Millipede.Examples.Ssh.Keys.decodeAuthLine_encodeAuthLine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Millipede.Examples.Ssh.Keys.decodeAuthLine_encodeAuthLine

/-- info: 'Millipede.Examples.Ssh.Keys.decodeOpenSshEnvelope_encode' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Millipede.Examples.Ssh.Keys.decodeOpenSshEnvelope_encode

/-- info: 'Millipede.Examples.Ssh.Keys.decodeOpenSshEnvelope_canonical' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Millipede.Examples.Ssh.Keys.decodeOpenSshEnvelope_canonical

example : decodeOpenSshEnvelope (realOpenSshUnencKeyBytes ++ [0]) = none := by
  decide +kernel

/-- info: 'Millipede.Examples.Ssh.Keys.decodeAuthEd25519LineExec.spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Millipede.Examples.Ssh.Keys.decodeAuthEd25519LineExec.spec

/-- info: 'Millipede.Examples.Ssh.Keys.encodeEd25519PrivBlockCT.spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Millipede.Examples.Ssh.Keys.encodeEd25519PrivBlockCT.spec

end Millipede.Tests.SshKeys
