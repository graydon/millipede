module

public import Millipede.Lib.Sys
public import Millipede.Lib.Crypto.Sha256
public import Millipede.Lib.Crypto.Ed25519
public import Millipede.Lib.Crypto.MlKem
public import Millipede.Examples.Crypto.X25519
public import Millipede.Examples.Ssh.AeadCipher
public import Millipede.Examples.Ssh.KexAuth
public import Millipede.Examples.Ssh.Keys
public import Millipede.Examples.Ssh.Transport

/-!
# Key-exchange and user-authentication cryptography for SSH-2.0 (`mp.constantTime true`)

Implements `mlkem768x25519-sha256` hybrid key exchange (`Lib.Crypto.MlKem`, `Examples.X25519`,
`Lib.Crypto.Sha256`, `KexAuth.buildHybridKexTranscript`), RFC 4253 §7.2 key derivation,
Ed25519 host-key signing/verification, and RFC 4252 §7 `publickey` user authentication
(`Lib.Crypto.Ed25519`), building on `Examples.Ssh.AeadCipher`.
-/

set_option experimental.vcgen true
set_option mp.targets "x86_64-linux"
set_option mp.constantTime true

namespace Millipede.Examples.Ssh.Crypto

open Millipede Millipede.Lib Millipede.Lib.Crypto
open Millipede.Examples.X25519
open Millipede.Examples.Ssh.KexAuth Millipede.Examples.Ssh.Keys

/-! ## Hybrid KEX (`mlkem768x25519-sha256`), exchange hash `H`, and RFC 4253 key derivation -/

set_option mp.autoProve false in
mp def computeHybridSharedSecret (kPq kCl : &Arr (Secret UInt8) 32)
    (rawK : &mut Arr (Secret UInt8) 32) : Unit := do
  let mut comb : Arr (Secret UInt8) 64 := .replicate _ 0
  for i in 0...<32 invariant _ _ => True do
    comb[i] := kPq[i]
    comb[32 + i] := kCl[i]
  Sha256.sha256 (&comb[0...<64]) (&mut rawK)

mp prove computeHybridSharedSecret by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals simp only [computeHybridSharedSecret.Pre, computeHybridSharedSecret.Post,
    Sha256.sha256.Pre, Slice.len, Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
  all_goals try (
    rename_i hx
    have hxl := congrArg List.length hx
    simp only [Vector.length_toList] at hxl
    omega)
  all_goals first | trivial | omega | (simp_all; try omega)

set_option mp.autoProve false in
set_option mp.autoProve false in
mp def buildExchangeTranscript (vc vs ic is ks qc qs : &[UInt8])
    (rawK : &Arr (Secret UInt8) 32) (tr : &mut Arr (Secret UInt8) 3360) requires
    vc.len ≤ 64 ∧ vs.len ≤ 64 ∧ ic.len ≤ 300 ∧ is.len ≤ 300 ∧
    ks.len ≤ 64 ∧ qc.len ≤ 1280 ∧ qs.len ≤ 1200 ensures
    ∀ n, result = ok n → n ≤ 3360 : Result Unit usize := do
  let mut w := tr.writer
  buildHybridKexTranscript vc vs ic is ks qc qs (&rawK[0...<32]) (&mut w)
  let tlen := w.pos
  if tlen > 3360 then
    return err ()
  return ok tlen

mp prove buildExchangeTranscript by
  mp_vcgen
  all_goals try simp_all only [buildExchangeTranscript.Pre, buildExchangeTranscript.Post,
    buildHybridKexTranscript.Pre, buildHybridKexTranscript.Post,
    Window.pos, Window.end, Slice.len, Slice.toList_toVector, Slice.toList_ofVector,
    Vector.length_toList, Nat.zero_add, Nat.sub_zero, sizeMax, true_and, and_self,
    ↓reduceIte]
  all_goals try (intro _ hn; cases hn)
  all_goals try (
    rename_i hx
    have hxl := congrArg List.length hx
    simp only [Vector.length_toList] at hxl
    omega)
  all_goals try have := Window.inside ‹_›
  mp_case obligation => exfalso; omega
  all_goals first | trivial | omega | (simp_all; try omega)

set_option mp.autoProve false in
mp def computeExchangeHash (vc vs ic is ks qc qs : &[UInt8])
    (rawK : &Arr (Secret UInt8) 32) (tr : &mut Arr (Secret UInt8) 3360)
    (hSec : &mut Arr (Secret UInt8) 32) (hPub : &mut Arr UInt8 32) requires
    vc.len ≤ 64 ∧ vs.len ≤ 64 ∧ ic.len ≤ 300 ∧ is.len ≤ 300 ∧
    ks.len ≤ 64 ∧ qc.len ≤ 1280 ∧ qs.len ≤ 1200 : Result Unit Unit := do
  let tlen := try? buildExchangeTranscript vc vs ic is ks qc qs (&rawK) (&mut tr)
  Sha256.sha256 (&tr[0...<tlen]) (&mut hSec)
  releaseArr32 (&hSec) (&mut hPub)
  return ok ()

mp prove computeExchangeHash by
  mp_vcgen
  all_goals try simp only [computeExchangeHash.Pre, computeExchangeHash.Post,
    buildExchangeTranscript.Pre, buildExchangeTranscript.Post,
    Sha256.sha256.Pre, releaseArr32.Pre, Slice.len, sizeMax] at *
  mp_case pre.Millipede.Lib.Crypto.Sha256.sha256.buildExchangeTranscript_ok =>
    rename_i hx
    have _hp := ‹∀ n, _ = ok n → _› _ ‹_ = ok _›
    split at hx <;> {
      have hxl := congrArg List.length hx
      simp only [Vector.length_toList, List.length_take, List.length_drop] at hxl
      try omega }
  all_goals first | trivial | omega | (simp_all; try omega) | (simp_all; try omega)

set_option mp.autoProve false in
mp def deriveKeyChar (rawK : &Arr (Secret UInt8) 32) (h : &Arr UInt8 32) (ch : UInt8)
    (out : &mut Arr (Secret UInt8) 32) : Unit := do
  let mut inp : Arr (Secret UInt8) 101 := .replicate _ 0
  inp[0] := 0
  inp[1] := 0
  inp[2] := 0
  inp[3] := 32
  for i in 0...<32 invariant _ _ => True do
    inp[4 + i] := rawK[i]
    let hi : Secret UInt8 := h[i]
    inp[36 + i] := hi
    inp[69 + i] := hi
  let c : Secret UInt8 := ch
  inp[68] := c
  Sha256.sha256 (&inp[0...<101]) (&mut out)

mp prove deriveKeyChar by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals simp only [deriveKeyChar.Pre, deriveKeyChar.Post, Sha256.sha256.Pre,
    Slice.len, Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
  all_goals try (
    rename_i hx
    have hxl := congrArg List.length hx
    simp only [Vector.length_toList] at hxl
    omega)
  all_goals first | trivial | omega | (simp_all; try omega)

mp def copySlice (src : &[UInt8]) (srcOff : usize) (dst : &mut [UInt8]) (dstOff : usize) (n : usize)
    requires srcOff + n ≤ src.len ∧ dstOff + n ≤ dst.len : Unit := do
  for i in 0...<min n 1280 do
    dst[dstOff + i] := src[srcOff + i]

set_option mp.autoProve false in
mp def serverKexEncaps (qc : &Arr UInt8 1216) (rand64 : &Arr UInt8 64)
    (ekBuf : &mut Arr UInt8 1184) (ctBuf : &mut Arr UInt8 1088)
    (qsOut : &mut Arr UInt8 1120) (rawKOut : &mut Arr (Secret UInt8) 32) : Result Unit Unit := do
  let mut xPkC : Arr UInt8 32 := .replicate _ 0
  copySlice (&qc[0...<1216]) 0 (&mut ekBuf[0...<1184]) 0 1184
  copySlice (&qc[0...<1216]) 1184 (&mut xPkC[0...<32]) 0 32
  let mut m : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut xSkS : Arr (Secret UInt8) 32 := .replicate _ 0
  for i in 0...<32 invariant _ _ => True do
    let mi : Secret UInt8 := rand64[i]
    let xi : Secret UInt8 := rand64[32 + i]
    m[i] := mi
    xSkS[i] := xi
  let mut kPq : Arr (Secret UInt8) 32 := .replicate _ 0
  if !MlKem.mlKemEncapsInternal (&ekBuf) (&m) (&mut kPq) (&mut ctBuf) then
    return err ()
  let mut xPkS : Arr UInt8 32 := .replicate _ 0
  X25519.publicKey (&xSkS) (&mut xPkS)
  let mut kCl : Arr (Secret UInt8) 32 := .replicate _ 0
  X25519.x25519 (&mut kCl) (&xSkS) (&xPkC)
  if X25519.isZero (&kCl) then
    return err ()
  computeHybridSharedSecret (&kPq) (&kCl) (&mut rawKOut)
  copySlice (&ctBuf[0...<1088]) 0 (&mut qsOut[0...<1120]) 0 1088
  copySlice (&xPkS[0...<32]) 0 (&mut qsOut[0...<1120]) 1088 32
  return ok ()

mp prove serverKexEncaps by
  mp_vcgen
  all_goals try clear h_mlKemEncapsInternal h_publicKey h_x25519 h_isZero h_computeHybridSharedSecret h_copySlice
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try simp_all only [serverKexEncaps.Post, copySlice.Pre,
    MlKem.mlKemEncapsInternal.Pre, X25519.publicKey.Pre, X25519.x25519.Pre, X25519.isZero.Pre,
    computeHybridSharedSecret.Pre, Slice.len, Slice.toList_ofVector, Vector.length_toList,
    Scalar.toNat_usize, Scalar.bound_usize, sizeMax, ↓reduceIte, Nat.sub_zero, and_self]
  all_goals first | trivial | omega | (simp_all; try omega)

set_option mp.autoProve false in
mp def serverKexSign (hostSk : &Arr (Secret UInt8) 32) (hSec : &Arr (Secret UInt8) 32)
    (sigBlobOut : &mut Arr UInt8 83) : Unit := do
  let mut sigSec : Arr (Secret UInt8) 64 := .replicate _ 0
  Ed25519.edSign (&mut sigSec) (&hostSk) (&hSec[0...<32])
  let mut sigPub : Arr UInt8 64 := .replicate _ 0
  releaseArr64 (&sigSec) (&mut sigPub)
  let mut sbw := sigBlobOut.writer
  encodeEd25519SigBlob (&mut sbw) (&sigPub[0...<64])

mp prove serverKexSign by
  mp_vcgen
  all_goals try clear h_edSign h_releaseArr64 h_encodeEd25519SigBlob
  all_goals try simp_all only [serverKexSign.Post, Ed25519.edSign.Pre,
    releaseArr64.Pre, encodeEd25519SigBlob.Pre,
    Window.pos, Window.end, Slice.len, Slice.toList_ofVector,
    Vector.length_toList, sizeMax, true_and,
    and_self, ↓reduceIte, Nat.sub_zero]
  all_goals try have := Window.inside ‹_›
  mp_case obligation => exfalso; omega
  all_goals first | trivial | omega | (simp_all; try omega)

set_option mp.autoProve false in
mp def serverKexEncodeReply (ks : &Arr UInt8 51) (qs : &Arr UInt8 1120)
    (sigBlob : &Arr UInt8 83) (replyOut : &mut Arr UInt8 1920) ensures
    ∀ n, result = ok n → 1 ≤ n ∧ n ≤ 1920 : Result Unit usize := do
  let mut rw := replyOut.writer
  Codec.writeU8 (&mut rw) msgKexHybridReply
  Codec.writeLengthPrefixed (&mut rw) (&ks[0...<51])
  Codec.writeLengthPrefixed (&mut rw) (&qs[0...<1120])
  Codec.writeLengthPrefixed (&mut rw) (&sigBlob[0...<83])
  let rlen := rw.pos
  if rlen < 1 || rlen > 1920 then
    return err ()
  return ok rlen

mp prove serverKexEncodeReply by
  mp_vcgen
  all_goals try simp_all only [serverKexEncodeReply.Post, Codec.writeU8.Pre,
    Codec.writeU8.Post, Codec.writeLengthPrefixed.Pre, Codec.writeLengthPrefixed.Post,
    Window.pos, Window.end,
    Slice.len, Slice.toList_ofVector, Vector.length_toList, Nat.zero_add,
    Nat.sub_zero, sizeMax, true_and,
    and_self, ↓reduceIte]
  all_goals try (intro _ hn; cases hn)
  all_goals try have := Window.inside ‹_›
  mp_case obligation => exfalso; omega
  all_goals first
    | trivial
    | exact (slice_le_max _).2
    | exact (Codec.window_vec_bounds _ _ (by assumption)).2.2.1
    | exact Codec.window_vec_bounds _ _ (by assumption)
    | exact Codec.window_sub_vec_bounds _ _ _ (by assumption)
    | omega

/- Server-side `mlkem768x25519-sha256` KEX: parse `SSH_MSG_KEX_HYBRID_INIT` (30), encapsulate,
compute X25519 shared secret, exchange hash `H`, Ed25519 host signature, encode
`SSH_MSG_KEX_HYBRID_REPLY` (31), and derive directional AEAD keys (`encKey` S2C, `decKey` C2S). -/
set_option mp.autoProve false in
public mp def serverKexRespond (vc vs ic is : &[UInt8]) (hostSk : &Arr (Secret UInt8) 32)
    (hostPk : &Arr UInt8 32) (initPkt : &[UInt8]) (rand64 : &Arr UInt8 64)
    (ekBuf : &mut Arr UInt8 1184) (ctBuf : &mut Arr UInt8 1088)
    (qcBuf : &mut Arr UInt8 1216) (qsBuf : &mut Arr UInt8 1120)
    (trBuf : &mut Arr (Secret UInt8) 3360) (replyOut : &mut Arr UInt8 1920)
    (encOut decOut : &mut Arr (Secret UInt8) 32) (sessionIdOut : &mut Arr UInt8 32) requires
    vc.len ≤ 64 ∧ vs.len ≤ 64 ∧ ic.len ≤ 300 ∧ is.len ≤ 300 ensures
    ∀ n, result = ok n → 1 ≤ n ∧ n ≤ 1920 : Result Unit usize := do
  let mut ir := initPkt.reader
  let msg := try? Codec.readU8 (&mut ir)
  if msg != msgKexHybridInit then
    return err ()
  let qcLen := try? Codec.readLengthPrefixed (&mut ir) hybridQcLen (&mut qcBuf[0...<hybridQcLen])
  if qcLen != hybridQcLen then
    return err ()
  let mut rawK : Arr (Secret UInt8) 32 := .replicate _ 0
  try? serverKexEncaps (&qcBuf) (&rand64) (&mut ekBuf) (&mut ctBuf) (&mut qsBuf) (&mut rawK)
  let mut ks : Arr UInt8 51 := .replicate _ 0
  let mut ksw := ks.writer
  encodeEd25519PubBlobExec (&mut ksw) (&hostPk[0...<32])
  let mut hSec : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut hPub : Arr UInt8 32 := .replicate _ 0
  try? computeExchangeHash vc vs ic is (&ks[0...<51]) (&qcBuf[0...<1216]) (&qsBuf[0...<1120])
    (&rawK) (&mut trBuf) (&mut hSec) (&mut hPub)
  let mut sigBlob : Arr UInt8 83 := .replicate _ 0
  serverKexSign (&hostSk) (&hSec) (&mut sigBlob)
  let rlen := try? serverKexEncodeReply (&ks) (&qsBuf) (&sigBlob) (&mut replyOut)
  deriveKeyChar (&rawK) (&hPub) 68 (&mut encOut)
  deriveKeyChar (&rawK) (&hPub) 67 (&mut decOut)
  copyArr32 (&hPub) (&mut sessionIdOut)
  return ok rlen

mp prove serverKexRespond by
  mp_vcgen
  all_goals try clear h_readU8 h_readLengthPrefixed h_serverKexEncaps h_encodeEd25519PubBlobExec h_computeExchangeHash h_serverKexSign h_deriveKeyChar h_copyArr32
  all_goals try have := initPkt.bounded
  all_goals try have := congrArg List.length ‹Slice.toList _ = Slice.toList initPkt›
  all_goals try simp only [serverKexRespond.Pre, serverKexRespond.Post, Codec.readU8.Pre,
    Codec.readLengthPrefixed.Pre, serverKexEncaps.Pre, encodeEd25519PubBlobExec.Pre,
    computeExchangeHash.Pre, serverKexSign.Pre, serverKexEncodeReply.Pre,
    serverKexEncodeReply.Post, deriveKeyChar.Pre, copyArr32.Pre,
    Slice.len, Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList,
    Window.pos, Window.end, Window.start_lo, Window.start_hi,
    Nat.zero_add, Nat.sub_zero, sizeMax, true_and, and_self, ↓reduceIte] at *
  all_goals try (have _hse := ‹∀ n, _ = ok n → _› _ rfl)
  all_goals try have := Window.inside ‹_›
  all_goals try (intro _ hn; cases hn)
  mp_case obligation => exfalso; omega
  all_goals first
    | trivial
    | exact (slice_le_max _).2
    | exact (Codec.window_vec_bounds _ _ (by assumption)).2.2.1
    | exact Codec.window_vec_bounds _ _ (by assumption)
    | exact Codec.window_sub_vec_bounds _ _ _ (by assumption)
    | omega
    | (rename_i ha
       try split at ha
       all_goals (
         try have hxl := congrArg List.length ha
         try simp only [Vector.length_toList, List.length_take, List.length_drop] at *
         first
           | omega
           | grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]))

/- Client-side `mlkem768x25519-sha256` initiation: generate ML-KEM-768 and X25519 keypairs
from `rand96`, write `Q_C` into `qcOut`, and encode `SSH_MSG_KEX_HYBRID_INIT` (30) into
`initOut`. -/
set_option mp.autoProve false in
public mp def clientKexInit (rand96 : &Arr UInt8 96) (ekBuf : &mut Arr UInt8 1184)
    (dkOut : &mut Arr (Secret UInt8) 2400) (xSkOut : &mut Arr (Secret UInt8) 32)
    (qcOut : &mut Arr UInt8 1216) (initOut : &mut Arr UInt8 1920) ensures
    ∀ n, result = ok n → 1 ≤ n ∧ n ≤ 1920 : Result Unit usize := do
  let mut d : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut z : Arr (Secret UInt8) 32 := .replicate _ 0
  for i in 0...<32 invariant _ _ => True do
    let di : Secret UInt8 := rand96[i]
    let zi : Secret UInt8 := rand96[32 + i]
    let xi : Secret UInt8 := rand96[64 + i]
    d[i] := di
    z[i] := zi
    xSkOut[i] := xi
  MlKem.mlKemKeyGenInternal (&d) (&z) (&mut ekBuf) (&mut dkOut)
  let mut xPkC : Arr UInt8 32 := .replicate _ 0
  X25519.publicKey (&xSkOut) (&mut xPkC)
  copySlice (&ekBuf[0...<1184]) 0 (&mut qcOut[0...<1216]) 0 1184
  copySlice (&xPkC[0...<32]) 0 (&mut qcOut[0...<1216]) 1184 32
  let mut iw := initOut.writer
  Codec.writeU8 (&mut iw) msgKexHybridInit
  Codec.writeLengthPrefixed (&mut iw) (&qcOut[0...<1216])
  let ilen := iw.pos
  if ilen < 1 || ilen > 1920 then
    return err ()
  return ok ilen

mp prove clientKexInit by
  mp_vcgen
  all_goals try clear h_mlKemKeyGenInternal h_publicKey h_copySlice
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try simp_all only [clientKexInit.Post, MlKem.mlKemKeyGenInternal.Pre,
    X25519.publicKey.Pre, Codec.writeU8.Pre, Codec.writeU8.Post,
    Codec.writeLengthPrefixed.Pre, Codec.writeLengthPrefixed.Post, Slice.len,
    Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList, Window.pos, Window.end,
    Window.start_lo, Window.start_hi, Nat.zero_add, Nat.add_zero, Nat.sub_zero,
    copySlice.Pre, Scalar.toNat_usize, Scalar.bound_usize, sizeMax, ↓reduceIte,
    true_and, and_self]
  all_goals try have := Window.inside ‹_›
  all_goals try (intro _ hn; cases hn)
  mp_case obligation => exfalso; omega
  all_goals first
    | trivial
    | exact (slice_le_max _).2
    | exact (Codec.window_vec_bounds _ _ (by assumption)).2.2.1
    | exact Codec.window_vec_bounds _ _ (by assumption)
    | exact Codec.window_sub_vec_bounds _ _ _ (by assumption)
    | omega

set_option mp.autoProve false in
mp def clientKexParseReply (expectedHostPk : &Arr UInt8 32) (replyPkt : &[UInt8])
    (ksOut : &mut Arr UInt8 51) (qsOut : &mut Arr UInt8 1120) (sigOut : &mut Arr UInt8 64) :
    Result Unit Unit := do
  let mut rr := replyPkt.reader
  let msg := try? Codec.readU8 (&mut rr)
  if msg != msgKexHybridReply then
    return err ()
  let mut ksBuf : Arr UInt8 64 := .replicate _ 0
  let ksLen := try? Codec.readLengthPrefixed (&mut rr) 64 (&mut ksBuf[0...<64])
  if ksLen != sshEd25519PubBlobLen then
    return err ()
  for i in 0...<51 invariant _ _ => True do
    ksOut[i] := ksBuf[i]
  let ksSlice := &ksOut[0...<51]
  let mut ksr := ksSlice.reader
  let mut gotHostPk : Arr UInt8 32 := .replicate _ 0
  try? decodeEd25519PubBlobExec (&mut ksr) (&mut gotHostPk[0...<32])
  if KexAuth.ctEqBytes (&gotHostPk[0...<32]) (&expectedHostPk[0...<32]) == 0 then
    return err ()
  let qsLen := try? Codec.readLengthPrefixed (&mut rr) hybridQsLen (&mut qsOut[0...<hybridQsLen])
  if qsLen != hybridQsLen then
    return err ()
  let mut sigBlob : Arr UInt8 96 := .replicate _ 0
  let sbLen := try? Codec.readLengthPrefixed (&mut rr) 96 (&mut sigBlob[0...<96])
  if sbLen != sshEd25519SigBlobLen then
    return err ()
  return decodeEd25519SigBlob (&sigBlob[0...<83]) (&mut sigOut)

mp prove clientKexParseReply by
  mp_vcgen
  all_goals try clear h_readU8 h_readLengthPrefixed h_decodeEd25519PubBlobExec h_ctEqBytes h_decodeEd25519SigBlob
  all_goals try have := replyPkt.bounded
  all_goals try have := congrArg List.length ‹Slice.toList _ = Slice.toList replyPkt›
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try simp only [clientKexParseReply.Pre, clientKexParseReply.Post, Codec.readU8.Pre,
    Codec.readLengthPrefixed.Pre, decodeEd25519PubBlobExec.Pre, KexAuth.ctEqBytes.Pre,
    decodeEd25519SigBlob.Pre, Slice.len, Slice.toList_toVector, Slice.toList_ofVector,
    Vector.length_toList,
    Nat.zero_add, Nat.sub_zero, Nat.reduceEqDiff, sizeMax,
    true_and, and_self, ↓reduceIte] at *
  all_goals try (
    have hxl := congrArg List.length ‹_ = List.take _ _›
    simp only [List.length_take, List.length_drop, Vector.length_toList] at hxl)
  all_goals try have := Window.inside ‹_›
  all_goals try (intro _ hn; cases hn)
  mp_case obligation => exfalso; omega
  all_goals first
    | trivial
    | exact (slice_le_max _).2
    | exact (Codec.window_vec_bounds _ _ (by assumption)).2.2.1
    | exact Codec.window_vec_bounds _ _ (by assumption)
    | exact Codec.window_sub_vec_bounds _ _ _ (by assumption)
    | omega
    | (rename_i ha
       try split at ha
       all_goals (
         try have hxl := congrArg List.length ha
         try simp only [Vector.length_toList, List.length_take, List.length_drop] at *
         first
           | omega
           | grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]))

set_option mp.autoProve false in
mp def clientKexDecaps (dk : &Arr (Secret UInt8) 2400) (xSkC : &Arr (Secret UInt8) 32)
    (qs : &Arr UInt8 1120) (ctBuf : &mut Arr UInt8 1088)
    (rawKOut : &mut Arr (Secret UInt8) 32) : Result Unit Unit := do
  let mut xPkS : Arr UInt8 32 := .replicate _ 0
  copySlice (&qs[0...<1120]) 0 (&mut ctBuf[0...<1088]) 0 1088
  copySlice (&qs[0...<1120]) 1088 (&mut xPkS[0...<32]) 0 32
  let mut kPq : Arr (Secret UInt8) 32 := .replicate _ 0
  if !MlKem.mlKemDecapsInternal (&dk) (&ctBuf) (&mut kPq) then
    return err ()
  let mut kCl : Arr (Secret UInt8) 32 := .replicate _ 0
  X25519.x25519 (&mut kCl) (&xSkC) (&xPkS)
  if X25519.isZero (&kCl) then
    return err ()
  computeHybridSharedSecret (&kPq) (&kCl) (&mut rawKOut)
  return ok ()

mp prove clientKexDecaps by
  mp_vcgen
  all_goals try clear h_copySlice h_mlKemDecapsInternal h_x25519 h_isZero h_computeHybridSharedSecret
  all_goals try simp_all only [clientKexDecaps.Post, copySlice.Pre,
    MlKem.mlKemDecapsInternal.Pre, X25519.x25519.Pre, X25519.isZero.Pre,
    computeHybridSharedSecret.Pre, Slice.len, Slice.toList_ofVector, Vector.length_toList,
    Scalar.toNat_usize, Scalar.bound_usize, sizeMax, ↓reduceIte, Nat.sub_zero, and_self]
  all_goals first | trivial | omega | (simp_all; try omega)

/- Client-side `mlkem768x25519-sha256` completion: parse `SSH_MSG_KEX_HYBRID_REPLY` (31), verify
`K_S` matches `expectedHostPk`, decapsulate `ct`, compute X25519 shared secret and `H`, verify
the Ed25519 host signature, and derive directional AEAD keys (`encKey` C2S, `decKey` S2C). -/
set_option mp.autoProve false in
public mp def clientKexFinish (vc vs ic is : &[UInt8]) (expectedHostPk : &Arr UInt8 32)
    (dk : &Arr (Secret UInt8) 2400) (xSkC : &Arr (Secret UInt8) 32) (qc : &Arr UInt8 1216)
    (replyPkt : &[UInt8]) (ctBuf : &mut Arr UInt8 1088) (qsBuf : &mut Arr UInt8 1120)
    (trBuf : &mut Arr (Secret UInt8) 3360) (encOut decOut : &mut Arr (Secret UInt8) 32)
    (sessionIdOut : &mut Arr UInt8 32) requires
    vc.len ≤ 64 ∧ vs.len ≤ 64 ∧ ic.len ≤ 300 ∧ is.len ≤ 300 : Result Unit Unit := do
  let mut ks : Arr UInt8 51 := .replicate _ 0
  let mut sig64 : Arr UInt8 64 := .replicate _ 0
  try? clientKexParseReply (&expectedHostPk) replyPkt (&mut ks) (&mut qsBuf) (&mut sig64)
  let mut rawK : Arr (Secret UInt8) 32 := .replicate _ 0
  try? clientKexDecaps (&dk) (&xSkC) (&qsBuf) (&mut ctBuf) (&mut rawK)
  let mut hSec : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut hPub : Arr UInt8 32 := .replicate _ 0
  try? computeExchangeHash vc vs ic is (&ks[0...<51]) (&qc[0...<1216]) (&qsBuf[0...<1120])
    (&rawK) (&mut trBuf) (&mut hSec) (&mut hPub)
  if Ed25519.edVerify (&expectedHostPk) (&hPub[0...<32]) (&sig64) != 1 then
    return err ()
  deriveKeyChar (&rawK) (&hPub) 67 (&mut encOut)
  deriveKeyChar (&rawK) (&hPub) 68 (&mut decOut)
  copyArr32 (&hPub) (&mut sessionIdOut)
  return ok ()

mp prove clientKexFinish by
  mp_vcgen
  all_goals try clear h_clientKexParseReply h_clientKexDecaps h_computeExchangeHash h_edVerify h_deriveKeyChar h_copyArr32
  all_goals try have := replyPkt.bounded
  all_goals try simp only [clientKexFinish.Pre, clientKexFinish.Post, clientKexParseReply.Pre,
    clientKexDecaps.Pre, computeExchangeHash.Pre, Ed25519.edVerify.Pre, deriveKeyChar.Pre,
    copyArr32.Pre, Slice.len,
    Nat.zero_add, Nat.sub_zero, eq_self, sizeMax, and_self, ↓reduceIte] at *
  all_goals try (
    have _h1 := congrArg List.length ‹_ = qc.toList›
    simp only [Vector.length_toList] at _h1)
  all_goals try (
    have _h2 := congrArg List.length ‹_ = Vector.toList (_ : Vector UInt8 51)›
    simp only [Vector.length_toList] at _h2)
  all_goals try (intro _ hn; cases hn)
  mp_case obligation => exfalso; omega
  all_goals first | trivial | omega | (simp_all; try omega)

end Millipede.Examples.Ssh.Crypto

mp unit
