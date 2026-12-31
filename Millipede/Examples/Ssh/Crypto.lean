module

public import Millipede.Lib.Sys
public import Millipede.Lib.Crypto.Sha256
public import Millipede.Lib.Crypto.Ed25519
public import Millipede.Lib.Crypto.MlKem
public import Millipede.Lib.Crypto.X25519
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
open Millipede.Lib.Crypto.X25519
open Millipede.Examples.Ssh.KexAuth Millipede.Examples.Ssh.Keys

/-! ## Pure Level-2 hybrid KEX specifications (`mlkem768x25519-sha256`) -/

/-- Output of the pure `mlkem768x25519-sha256` client key-generation specification (proof-only
model data). -/
public structure HybridClientKexInitSpec where
  /-- ML-KEM-768 encapsulation key `ek` (1184 bytes). -/
  ek : List UInt8
  /-- ML-KEM-768 decapsulation key `dk` (2400 bytes). -/
  dk : List UInt8
  /-- X25519 client secret scalar (32 bytes). -/
  xSk : List UInt8
  /-- X25519 client public key (32 byte values). -/
  xPk : List Nat
  /-- Hybrid client share `Q_C = ek || xPk` (1216 byte values). -/
  qc : List Nat

/-- Output of the pure `mlkem768x25519-sha256` server encapsulation specification (proof-only
model data). -/
public structure HybridServerKexEncapsSpec where
  /-- ML-KEM-768 ciphertext `ct` (1088 bytes). -/
  ct : List UInt8
  /-- X25519 server public key (32 byte values). -/
  xPkS : List Nat
  /-- Hybrid server share `Q_S = ct || xPkS` (1120 byte values). -/
  qs : List Nat
  /-- ML-KEM-768 shared secret `K_PQ` (32 bytes). -/
  kPq : List UInt8
  /-- X25519 shared secret `K_CL` (32 byte values). -/
  kCl : List Nat
  /-- Hybrid shared secret `K = SHA-256(K_PQ || K_CL)` (32 byte values). -/
  rawK : List Nat

/-- Output of the pure `mlkem768x25519-sha256` client decapsulation specification (proof-only
model data). -/
public structure HybridClientKexDecapsSpec where
  /-- ML-KEM-768 decapsulated shared secret `K_PQ` (32 bytes), or FO implicit rejection key. -/
  kPq : List UInt8
  /-- X25519 shared secret `K_CL` (32 byte values). -/
  kCl : List Nat
  /-- Hybrid shared secret `K = SHA-256(K_PQ || K_CL)` (32 byte values). -/
  rawK : List Nat

/-- Pure hybrid shared secret `K = SHA-256(K_PQ || K_CL)` for `mlkem768x25519-sha256`. -/
@[expose] public def hybridSharedSecretSpec (kPq : List UInt8) (kCl : List Nat) : List Nat :=
  Sha256.sha256Spec (kPq.map UInt8.toNat ++ kCl)

/-- Pure RFC 4253 §7.2 key derivation `HASH(K || H || label || sessionId)` for a 32-byte hybrid
shared secret `rawK`. -/
@[expose] public def sshDeriveKeySpec (rawK h : List Nat) (label : Nat)
    (sessionId : List Nat) : List Nat :=
  Sha256.sha256Spec ([0, 0, 0, 32] ++ rawK ++ h ++ [label] ++ sessionId)

/-- Pure RFC 4253 §7.2 key-extension block `K_1 = HASH(K || H || K_2)` for
`chacha20-poly1305@openssh.com` packet-length encryption. -/
@[expose] public def sshDeriveKeyExtSpec (rawK h k2 : List Nat) : List Nat :=
  Sha256.sha256Spec ([0, 0, 0, 32] ++ rawK ++ h ++ k2)

/-- Pure `mlkem768x25519-sha256` client key-generation specification over 96 random bytes
(`d = rand96[0..32]`, `z = rand96[32..64]`, `xSk = rand96[64..96]`). -/
@[expose] public def hybridClientKexInitSpec (rand96 : List UInt8) : HybridClientKexInitSpec :=
  let d := rand96.take 32
  let z := (rand96.drop 32).take 32
  let xSk := (rand96.drop 64).take 32
  let kem := MlKem.mlKemKeyGenInternalSpec d z
  let xPk := Rfc7748.x25519 (xSk.map UInt8.toNat) Rfc7748.basePoint
  { ek := kem.1, dk := kem.2, xSk := xSk, xPk := xPk, qc := kem.1.map UInt8.toNat ++ xPk }

/-- True when every byte value in `bs` is zero (used for RFC 7748 §6.1 all-zero shared-secret
rejection). -/
@[expose] public def isAllZeroBytes (bs : List Nat) : Bool :=
  bs.all (· == 0)

/-- Pure `mlkem768x25519-sha256` server encapsulation specification combining FIPS 203
`ML-KEM.Encaps_internal` (including encapsulation-key modulus validation), RFC 7748 X25519
(including §6.1 all-zero shared-secret rejection), and FIPS 180-4 SHA-256. -/
@[expose] public def hybridServerKexEncapsSpec (qc rand64 : List UInt8) :
    Option HybridServerKexEncapsSpec :=
  let ek := qc.take 1184
  let xPkC := (qc.drop 1184).map UInt8.toNat
  let m := rand64.take 32
  let xSkS := (rand64.drop 32).map UInt8.toNat
  (MlKem.mlKemEncapsInternalSpec ek m).bind fun kem =>
    let kCl := Rfc7748.x25519 xSkS xPkC
    if isAllZeroBytes kCl then
      none
    else
      let xPkS := Rfc7748.x25519 xSkS Rfc7748.basePoint
      let rawK := hybridSharedSecretSpec kem.1 kCl
      some { ct := kem.2, xPkS := xPkS, qs := kem.2.map UInt8.toNat ++ xPkS,
             kPq := kem.1, kCl := kCl, rawK := rawK }

/-- Pure `mlkem768x25519-sha256` client decapsulation specification combining FIPS 203
`ML-KEM.Decaps_internal` (including decapsulation-key validation and FO implicit rejection),
RFC 7748 X25519 (including §6.1 all-zero rejection), and FIPS 180-4 SHA-256. -/
@[expose] public def hybridClientKexDecapsSpec (dk qs : List UInt8) (xSkC : List Nat) :
    Option HybridClientKexDecapsSpec :=
  let ct := qs.take 1088
  let xPkS := (qs.drop 1088).map UInt8.toNat
  (MlKem.mlKemDecapsInternalSpec dk ct).bind fun kPq =>
    let kCl := Rfc7748.x25519 xSkC xPkS
    if isAllZeroBytes kCl then
      none
    else
      some { kPq := kPq, kCl := kCl, rawK := hybridSharedSecretSpec kPq kCl }

/-- Invalid ML-KEM-768 encapsulation keys (`checkEkModulusSpec ek = false`) cause
`hybridServerKexEncapsSpec` to fail. -/
public theorem hybridServerKexEncapsSpec_none_of_invalid_ek (qc rand64 : List UInt8)
    (hinvalid : MlKem.checkEkModulusSpec (qc.take 1184) = false) :
    hybridServerKexEncapsSpec qc rand64 = none := by
  simp [hybridServerKexEncapsSpec, MlKem.mlKemEncapsInternalSpec, hinvalid]

/-- Invalid ML-KEM-768 decapsulation keys (`mlKemDecapsValidSpec dk = false`) cause
`hybridClientKexDecapsSpec` to fail. -/
public theorem hybridClientKexDecapsSpec_none_of_invalid_dk (dk qs : List UInt8) (xSkC : List Nat)
    (hinvalid : MlKem.mlKemDecapsValidSpec dk = false) :
    hybridClientKexDecapsSpec dk qs xSkC = none := by
  simp [hybridClientKexDecapsSpec, MlKem.mlKemDecapsInternalSpec, hinvalid]

/-- Preconditions for FIPS 203 §7.3 FO implicit rejection in `hybridClientKexDecapsSpec`.
This is a predicate. -/
public structure ClientFoRejectCond (dk qs : List UInt8) (xSkC : List Nat) : Prop where
  /-- `dk` passes FIPS 203 decapsulation-key validation. -/
  dkValid : MlKem.mlKemDecapsValidSpec dk = true
  /-- Re-encryption of the decrypted message mismatches the received ciphertext. -/
  ctMismatch :
    MlKem.kPkeEncryptSpec ((dk.drop 1152).take 1184)
        (MlKem.kPkeDecryptSpec (dk.take 1152) (qs.take 1088))
        (((Sha3.sha3_512Spec (MlKem.kPkeDecryptSpec (dk.take 1152) (qs.take 1088) ++
          (dk.drop 2336).take 32)).drop 32).take 32) ≠ qs.take 1088
  /-- The X25519 shared secret is not all-zero. -/
  x25519Nonzero :
    isAllZeroBytes (Rfc7748.x25519 xSkC ((qs.drop 1088).map UInt8.toNat)) = false

/-- Expected FIPS 203 §7.3 implicit-rejection output for `hybridClientKexDecapsSpec`. -/
@[expose] public def clientFoRejectResult (dk qs : List UInt8) (xSkC : List Nat) :
    HybridClientKexDecapsSpec :=
  let kBar := Sha3.shake256Spec ((dk.drop 2368).take 32 ++ qs.take 1088) 32
  let kCl := Rfc7748.x25519 xSkC ((qs.drop 1088).map UInt8.toNat)
  { kPq := kBar, kCl := kCl, rawK := hybridSharedSecretSpec kBar kCl }

/-- FIPS 203 §7.3 FO implicit rejection in `hybridClientKexDecapsSpec`: when `h` holds, the client
binds its hybrid shared secret to the implicit rejection key `J(z || ct)`.
Rewrites via `MlKem.mlKemDecapsInternalSpec_reject` and reduces the X25519 nonzero branch. -/
public theorem hybridClientKexDecapsSpec_fo_reject (dk qs : List UInt8) (xSkC : List Nat)
    (h : ClientFoRejectCond dk qs xSkC) :
    hybridClientKexDecapsSpec dk qs xSkC = some (clientFoRejectResult dk qs xSkC) := by
  simp only [hybridClientKexDecapsSpec, clientFoRejectResult]
  rw [MlKem.mlKemDecapsInternalSpec_reject dk (qs.take 1088) h.dkValid h.ctMismatch]
  simp only [Option.bind_some, h.x25519Nonzero, Bool.false_eq_true, ↓reduceIte]

/-- Wire-agreement and cryptographic-correctness hypotheses for `hybridKex_shared_secret_agree`.
This is a predicate. -/
public structure HybridKexAgreeCond (rand96 rand64 qc qs : List UInt8)
    (srv : HybridServerKexEncapsSpec) : Prop where
  /-- `qc` carries the client's ML-KEM-768 encapsulation key `ek`. -/
  qcEk : qc.take 1184 = (hybridClientKexInitSpec rand96).ek
  /-- `qc` carries the client's X25519 public key `xPk`. -/
  qcXpk : (qc.drop 1184).map UInt8.toNat = (hybridClientKexInitSpec rand96).xPk
  /-- Server encapsulation succeeds with `srv`. -/
  serverOk : hybridServerKexEncapsSpec qc rand64 = some srv
  /-- `qs` carries the server's ML-KEM-768 ciphertext `ct`. -/
  qsCt : qs.take 1088 = srv.ct
  /-- `qs` carries the server's X25519 public key `xPkS`. -/
  qsXpk : (qs.drop 1088).map UInt8.toNat = srv.xPkS
  /-- ML-KEM-768 decapsulation recovers the encapsulated key `srv.kPq`. -/
  kemOk :
    MlKem.mlKemDecapsInternalSpec (hybridClientKexInitSpec rand96).dk srv.ct = some srv.kPq
  /-- X25519 Diffie-Hellman commutes on the client and server keypairs. -/
  dhComm :
    Rfc7748.x25519 ((hybridClientKexInitSpec rand96).xSk.map UInt8.toNat)
        (Rfc7748.x25519 ((rand64.drop 32).map UInt8.toNat) Rfc7748.basePoint) =
      Rfc7748.x25519 ((rand64.drop 32).map UInt8.toNat)
        (Rfc7748.x25519 ((hybridClientKexInitSpec rand96).xSk.map UInt8.toNat)
          Rfc7748.basePoint)

/-- Pure hybrid shared-secret agreement: when ML-KEM-768 decapsulation recovers the encapsulated
key and X25519 Diffie-Hellman commutes, client decapsulation and server encapsulation produce
identical `(kPq, kCl, rawK)`.
Unfolds `hybridServerKexEncapsSpec`, extracts `srv`'s fields, and rewrites client decapsulation. -/
public theorem hybridKex_shared_secret_agree
    (rand96 rand64 qc qs : List UInt8) (srv : HybridServerKexEncapsSpec)
    (h : HybridKexAgreeCond rand96 rand64 qc qs srv) :
    hybridClientKexDecapsSpec (hybridClientKexInitSpec rand96).dk qs
        ((hybridClientKexInitSpec rand96).xSk.map UInt8.toNat) =
      some { kPq := srv.kPq, kCl := srv.kCl, rawK := srv.rawK } := by
  have hsrv := h.serverOk
  have h_kem_ok := h.kemOk
  have h_dh_comm := h.dhComm
  simp only [hybridServerKexEncapsSpec] at hsrv
  rw [h.qcEk, h.qcXpk] at hsrv
  have hxsk_eq : (hybridClientKexInitSpec rand96).xSk = (rand96.drop 64).take 32 := by
    simp only [hybridClientKexInitSpec]
  have hxpkC : (hybridClientKexInitSpec rand96).xPk =
      Rfc7748.x25519 ((hybridClientKexInitSpec rand96).xSk.map UInt8.toNat)
        Rfc7748.basePoint := by
    rw [hxsk_eq]
    simp only [hybridClientKexInitSpec]
  rw [hxpkC] at hsrv
  generalize (hybridClientKexInitSpec rand96).ek = ek at hsrv
  generalize (hybridClientKexInitSpec rand96).dk = dk at h_kem_ok ⊢
  generalize ((hybridClientKexInitSpec rand96).xSk.map UInt8.toNat) = xSkC at hsrv h_dh_comm ⊢
  generalize ((rand64.drop 32).map UInt8.toNat) = xSkS at hsrv h_dh_comm
  generalize Rfc7748.x25519 xSkS (Rfc7748.x25519 xSkC Rfc7748.basePoint) = kClS at hsrv h_dh_comm
  generalize Rfc7748.x25519 xSkS Rfc7748.basePoint = xPkS at hsrv h_dh_comm
  cases henc : MlKem.mlKemEncapsInternalSpec ek (rand64.take 32) with
  | none =>
    rw [henc] at hsrv
    cases hsrv
  | some kem =>
    rw [henc, Option.bind_some] at hsrv
    cases hdec : isAllZeroBytes kClS with
    | true =>
      rw [hdec] at hsrv
      simp at hsrv
    | false =>
      rw [hdec] at hsrv
      simp only [Bool.false_eq_true, ↓reduceIte] at hsrv
      have hs := Option.some.inj hsrv
      have hxpk : srv.xPkS = xPkS := congrArg HybridServerKexEncapsSpec.xPkS hs.symm
      have hkpq : srv.kPq = kem.1 := congrArg HybridServerKexEncapsSpec.kPq hs.symm
      have hkcl : srv.kCl = kClS := congrArg HybridServerKexEncapsSpec.kCl hs.symm
      have hraw : srv.rawK = hybridSharedSecretSpec srv.kPq srv.kCl := by
        rw [hkpq, hkcl]
        exact congrArg HybridServerKexEncapsSpec.rawK hs.symm
      simp only [hybridClientKexDecapsSpec]
      rw [h.qsCt, h.qsXpk, h_kem_ok, Option.bind_some, hxpk, h_dh_comm, hdec]
      simp only [Bool.false_eq_true, ↓reduceIte, hkcl, hraw]

/-- Contract relation for `serverKexEncaps`, binding success and failure directly to
`hybridServerKexEncapsSpec`. -/
@[expose] public def ServerKexEncapsRel (qc : Vector UInt8 1216) (rand64 : Vector UInt8 64)
    (result : Result Unit Unit) (ekBuf' : Vector UInt8 1184) (ctBuf' : Vector UInt8 1088)
    (qsOut' : Vector UInt8 1120) (rawKOut' : Vector UInt8 32) : Prop :=
  (hybridServerKexEncapsSpec qc.toList rand64.toList = none → result = err ()) ∧
  (∀ spec, hybridServerKexEncapsSpec qc.toList rand64.toList = some spec →
    result = ok () ∧
    ekBuf'.toList = qc.toList.take 1184 ∧
    ctBuf'.toList = spec.ct ∧
    qsOut'.toList.take 1088 = spec.ct ∧
    (qsOut'.toList.drop 1088).map UInt8.toNat = spec.xPkS ∧
    qsOut'.toList.map UInt8.toNat = spec.qs ∧
    Sha256.bytes8Arr rawKOut' = spec.rawK)

/-- Contract relation for `clientKexDecaps`, binding success and failure directly to
`hybridClientKexDecapsSpec`. -/
@[expose] public def ClientKexDecapsRel (dk : Vector UInt8 2400) (xSkC : Vector UInt8 32)
    (qs : Vector UInt8 1120) (result : Result Unit Unit)
    (ctBuf' : Vector UInt8 1088) (rawKOut' : Vector UInt8 32) : Prop :=
  (hybridClientKexDecapsSpec dk.toList qs.toList (xSkC.toList.map UInt8.toNat) = none →
    result = err ()) ∧
  (∀ spec, hybridClientKexDecapsSpec dk.toList qs.toList (xSkC.toList.map UInt8.toNat) = some spec →
    result = ok () ∧
    ctBuf'.toList = qs.toList.take 1088 ∧
    Sha256.bytes8Arr rawKOut' = spec.rawK)

private theorem list_set_copy_step {α : Type} {dst src l : List α} {dstOff srcOff k : Nat}
    (hd : dstOff + k < dst.length) (hs : srcOff + k < src.length)
    (hl : l = dst.take dstOff ++ (src.drop srcOff).take k ++ dst.drop (dstOff + k)) :
    l.set (dstOff + k) src[srcOff + k] =
      dst.take dstOff ++ (src.drop srcOff).take (k + 1) ++ dst.drop (dstOff + (k + 1)) := by
  subst hl
  have hlen1 : (dst.take dstOff).length = dstOff := List.length_take_of_le (by omega)
  have hlen2 : ((src.drop srcOff).take k).length = k := by
    simp only [List.length_take, List.length_drop]
    omega
  have hlen2' : ((src.drop srcOff).take (k + 1)).length = k + 1 := by
    simp only [List.length_take, List.length_drop]
    omega
  have hlenEq : (dst.take dstOff ++ (src.drop srcOff).take k ++ dst.drop (dstOff + k)).length =
      (dst.take dstOff ++ (src.drop srcOff).take (k + 1) ++ dst.drop (dstOff + (k + 1))).length := by
    simp only [List.length_append, hlen1, hlen2, hlen2', List.length_drop]
    omega
  refine List.ext_getElem (by rw [List.length_set, hlenEq]) ?_
  intro j hj1 _
  have hj : j < dst.length := by
    simp only [List.length_set, List.length_append, hlen1, hlen2, List.length_drop] at hj1
    omega
  have hltL : ∀ {m}, m < dstOff + k → m < (dst.take dstOff ++ (src.drop srcOff).take k).length := by
    intro m hm
    rw [List.length_append, hlen1, hlen2]
    exact hm
  have hltR : ∀ {m}, m < dstOff + (k + 1) →
      m < (dst.take dstOff ++ (src.drop srcOff).take (k + 1)).length := by
    intro m hm
    rw [List.length_append, hlen1, hlen2']
    exact hm
  rw [List.getElem_set]
  by_cases hlt1 : j < dstOff
  · rw [ite_eq_right (by omega)]
    rw [List.getElem_append_left (hltL (by omega)),
      List.getElem_append_left (by omega : j < (dst.take dstOff).length),
      List.getElem_append_left (hltR (by omega)),
      List.getElem_append_left (by omega : j < (dst.take dstOff).length)]
  · by_cases hlt2 : j < dstOff + k
    · rw [ite_eq_right (by omega)]
      rw [List.getElem_append_left (hltL hlt2),
        List.getElem_append_right (by omega),
        List.getElem_append_left (hltR (by omega)),
        List.getElem_append_right (by omega)]
      simp only [hlen1, List.getElem_take, List.getElem_drop]
    · by_cases heq : j = dstOff + k
      · subst heq
        rw [ite_eq_left rfl]
        rw [List.getElem_append_left (hltR (by omega)),
          List.getElem_append_right (by omega)]
        simp only [hlen1, List.getElem_take, List.getElem_drop,
          show srcOff + (dstOff + k - dstOff) = srcOff + k by omega]
      · have hgeL : (dst.take dstOff ++ (src.drop srcOff).take k).length ≤ j := by
          rw [List.length_append, hlen1, hlen2]
          omega
        have hgeR : (dst.take dstOff ++ (src.drop srcOff).take (k + 1)).length ≤ j := by
          rw [List.length_append, hlen1, hlen2']
          omega
        rw [ite_eq_right (by omega)]
        rw [List.getElem_append_right hgeL, List.getElem_append_right hgeR]
        simp only [List.length_append, hlen1, hlen2, hlen2', List.getElem_drop,
          show dstOff + k + (j - (dstOff + k)) = j by omega,
          show dstOff + (k + 1) + (j - (dstOff + (k + 1))) = j by omega]

private theorem list_slice_full {α : Type} (src dst : List α) (srcOff n : Nat)
    (hd : dst.length = n) :
    dst.take 0 ++ (src.drop srcOff).take n ++ dst.drop (0 + n) = (src.drop srcOff).take n := by
  simp [List.drop_eq_nil_iff.mpr (Nat.le_of_eq hd)]

private theorem bool_eq_false_of_not_eq_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | false => rfl
  | true => cases h

private theorem bool_eq_true_of_not_not_eq_true {b : Bool} (h : ¬(!b) = true) : b = true := by
  cases b <;> simp at h ⊢

private theorem list_slice_concat {α : Type} {a b out : List α} {n1 n2 : Nat}
    (ha : a.length = n1) (hb : b.length = n2) (ho : out.length = n1 + n2) :
    (out.take 0 ++ (a.drop 0).take n1 ++ out.drop (0 + n1)).take n1 ++
      (b.drop 0).take n2 ++
      (out.take 0 ++ (a.drop 0).take n1 ++ out.drop (0 + n1)).drop (n1 + n2) = a ++ b := by
  have h3 : (a ++ out.drop n1).length = n1 + n2 := by simp [ha, ho]
  simp [List.take_append_of_le_length (Nat.le_of_eq ha.symm),
    List.take_of_length_le (Nat.le_of_eq ha), List.take_of_length_le (Nat.le_of_eq hb),
    List.drop_eq_nil_iff.mpr (Nat.le_of_eq h3)]

private theorem allZero_eq_true_of_isZero {k : Vector UInt8 keyLen} {r : Bool}
    (hr : X25519.isZero.Post k r) (ht : r = true) :
    isAllZeroBytes (k.toList.map UInt8.toNat) = true := by
  simp only [X25519.isZero.Post] at hr
  have hall : ∀ i, i < 32 → k[i]! = 0 := of_decide_eq_true (hr.symm.trans ht)
  unfold isAllZeroBytes
  rw [List.all_eq_true]
  intro x hx
  rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
  rcases List.getElem_of_mem hb with ⟨i, hi, rfl⟩
  have hi32 : i < 32 := by simpa using hi
  have hk := hall i hi32
  rw [getElem!_pos k i hi32] at hk
  simp [hk]

private theorem allZero_eq_false_of_isZero {k : Vector UInt8 keyLen} {r : Bool}
    (hr : X25519.isZero.Post k r) (hf : ¬r = true) :
    isAllZeroBytes (k.toList.map UInt8.toNat) = false := by
  simp only [X25519.isZero.Post] at hr
  have hne : ¬(∀ i, i < 32 → k[i]! = 0) := fun h => hf (hr.trans (decide_eq_true h))
  cases h : isAllZeroBytes (k.toList.map UInt8.toNat) with
  | false => rfl
  | true =>
    exfalso
    apply hne
    intro i hi
    rw [getElem!_pos k i hi]
    unfold isAllZeroBytes at h
    rw [List.all_eq_true] at h
    have hmem : k[i].toNat ∈ k.toList.map UInt8.toNat :=
      List.mem_map.mpr ⟨k[i], List.getElem_mem (by simpa using hi), rfl⟩
    have h0 := beq_iff_eq.mp (h _ hmem)
    exact UInt8.toNat_inj.mp (by simpa using h0)

/-! ## Hybrid KEX (`mlkem768x25519-sha256`), exchange hash `H`, and RFC 4253 key derivation -/

/- Zeroize a 64-byte `Secret UInt8` buffer. -/
set_option mp.autoProve false in
mp def zeroizeSecret64 (buf : &mut Arr (Secret UInt8) 64) : Unit := do
  for i in 0...<64 invariant _ _ => True do
    buf[i] := 0

mp prove zeroizeSecret64 by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try simp only [sizeMax, Scalar.toNat_usize, Scalar.bound_usize] at *
  all_goals first | trivial | omega

/- Zeroize a 100-byte `Secret UInt8` buffer. -/
set_option mp.autoProve false in
mp def zeroizeSecret100 (buf : &mut Arr (Secret UInt8) 100) : Unit := do
  for i in 0...<100 invariant _ _ => True do
    buf[i] := 0

mp prove zeroizeSecret100 by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try simp only [sizeMax, Scalar.toNat_usize, Scalar.bound_usize] at *
  all_goals first | trivial | omega

set_option mp.autoProve false in
mp def computeHybridSharedSecret (kPq kCl : &Arr (Secret UInt8) 32)
    (rawK : &mut Arr (Secret UInt8) 32)
    ensures Sha256.bytes8Arr rawK' =
      Sha256.sha256Spec (kPq.toList.map UInt8.toNat ++ kCl.toList.map UInt8.toNat) : Unit := do
  let mut comb : Arr (Secret UInt8) 64 := .replicate _ 0
  for i in 0...<32 invariant pref _ =>
      ∀ j (h : j < 32), j < pref.length → comb'[j] = kPq[j] ∧ comb'[32 + j] = kCl[j] do
    comb[i] := kPq[i]
    comb[32 + i] := kCl[i]
  Sha256.sha256 (&comb[0...<64]) (&mut rawK)
  zeroizeSecret64 (&mut comb)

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
  all_goals try (first | trivial | omega)
  all_goals try (first | trivial | omega)
  case loop_step.i =>
    intro j hj hl
    obtain ⟨rfl, -⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    simp only [List.length_append, List.length_singleton] at hl
    rw [Vector.getElem_set, Vector.getElem_set]
    by_cases hcur : pref.length = j
    · subst hcur
      simp
    · have hprev := ‹∀ j (_ : j < 32), j < pref.length → _› j hj (by omega)
      simp [hcur, show ¬(32 + pref.length = j) by omega,
        show ¬(pref.length = 32 + j) by omega, hprev]
  case loop_exit.i =>
    rw [‹Sha256.sha256.Post _ _ _ _›]
    congr 1
    rename_i hxlist
    simp only [true_and, ↓reduceIte] at hxlist
    apply List.ext_getElem
    · simp [Sha256.bytes8, hxlist]
    · intro j hj1 hj2
      simp only [Sha256.bytes8, List.getElem_map, hxlist, Vector.getElem_toList] at hj1 ⊢
      have h32 : ∀ k (hk : k < 32), _ := fun k hk => hinv k hk (by simp [Range.toList]; omega)
      have hj64 : j < 64 := by simp at hj1; omega
      by_cases hlt : j < 32
      · rw [List.getElem_append_left (by simp [hlt]), (h32 j hlt).1]
        simp
      · have hj' : j - 32 < 32 := by omega
        rw [List.getElem_append_right (by simp; omega)]
        have hcl := (h32 (j - 32) hj').2
        simp only [show 32 + (j - 32) = j by omega] at hcl
        simp [hcl]

/-- Length bounds on banner, `KEXINIT`, host-key, and hybrid share inputs to exchange-hash
computation so the serialized transcript fits inside 6144 bytes. -/
private abbrev ExchangeTranscriptBounds (vc vs ic is ks qc qs : Slice UInt8) : Prop :=
  vc.len ≤ 256 ∧ vs.len ≤ 256 ∧ ic.len + is.len ≤ 2560 ∧
    ks.len ≤ 64 ∧ qc.len ≤ 1280 ∧ qs.len ≤ 1200

set_option mp.autoProve false in
mp def buildExchangeTranscript (vc vs ic is ks qc qs : &[UInt8])
    (rawK : &Arr (Secret UInt8) 32) (tr : &mut Arr (Secret UInt8) 6144) requires
    ExchangeTranscriptBounds vc vs ic is ks qc qs ensures
    ∀ n, result = ok n → n ≤ 6144 ∧
      (tr'.toList.take n).map UInt8.toNat =
        KexAuth.Spec.exchangeTranscript .mlkem768x25519 (vc.toList.map UInt8.toNat)
          (vs.toList.map UInt8.toNat) (ic.toList.map UInt8.toNat) (is.toList.map UInt8.toNat)
          (ks.toList.map UInt8.toNat) (qc.toList.map UInt8.toNat) (qs.toList.map UInt8.toNat)
          (rawK.toList.map UInt8.toNat) : Result Unit usize := do
  let mut w := tr.writer
  buildHybridKexTranscript vc vs ic is ks qc qs (&rawK[0...<32]) (&mut w)
  let tlen := w.pos
  if tlen > 6144 then
    return err ()
  return ok tlen

mp prove buildExchangeTranscript by
  mp_vcgen
  all_goals try simp_all only [buildExchangeTranscript.Pre, buildExchangeTranscript.Post,
    ExchangeTranscriptBounds, buildHybridKexTranscript.Pre, buildHybridKexTranscript.Post,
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
  all_goals try (exfalso; omega)
  all_goals try (first | trivial | omega | (simp_all; try omega))
  · simpa [written] using h_buildHybridKexTranscript.1

set_option mp.autoProve false in
mp def computeExchangeHash (vc vs ic is ks qc qs : &[UInt8])
    (rawK : &Arr (Secret UInt8) 32) (tr : &mut Arr (Secret UInt8) 6144)
    (hSec : &mut Arr (Secret UInt8) 32) (hPub : &mut Arr UInt8 32) requires
    ExchangeTranscriptBounds vc vs ic is ks qc qs ensures
    result = ok () →
      Sha256.bytes8Arr hPub' =
        Sha256.sha256Spec
          (KexAuth.Spec.exchangeTranscript .mlkem768x25519 (vc.toList.map UInt8.toNat)
            (vs.toList.map UInt8.toNat) (ic.toList.map UInt8.toNat) (is.toList.map UInt8.toNat)
            (ks.toList.map UInt8.toNat) (qc.toList.map UInt8.toNat) (qs.toList.map UInt8.toNat)
            (rawK.toList.map UInt8.toNat)) ∧
      hSec'.toList.map UInt8.toNat = hPub'.toList.map UInt8.toNat : Result Unit Unit := do
  let tlen := try? buildExchangeTranscript vc vs ic is ks qc qs (&rawK) (&mut tr)
  Sha256.sha256 (&tr[0...<tlen]) (&mut hSec)
  releaseArr32 (&hSec) (&mut hPub)
  return ok ()

mp prove computeExchangeHash by
  mp_vcgen
  all_goals try have := vc.bounded
  all_goals try simp only [computeExchangeHash.Pre, computeExchangeHash.Post,
    ExchangeTranscriptBounds, buildExchangeTranscript.Pre, buildExchangeTranscript.Post,
    Sha256.sha256.Pre, releaseArr32.Pre, Slice.len, sizeMax] at *
  all_goals try (intro hn; cases hn)
  all_goals try (first | trivial | omega)
  case obligation.buildExchangeTranscript_ok =>
    have hle := ‹∀ n, _ = ok n → _› _ ‹_ = ok _›
    exfalso; have := hle.1; omega
  case pre.Millipede.Examples.Ssh.Crypto.buildExchangeTranscript => simp_all
  mp_case pre.Millipede.Lib.Crypto.Sha256.sha256.buildExchangeTranscript_ok =>
    rename_i hx
    have _hp := ‹∀ n, _ = ok n → _› _ ‹_ = ok _›
    have _hp1 := _hp.1
    split at hx <;> {
      have hxl := congrArg List.length hx
      simp only [Vector.length_toList, List.length_take, List.length_drop] at hxl
      try omega }
  · rename_i h_vc h_vs h_ic h_is h_ks h_qc h_qs h_tr
    have hbt := ‹∀ n, _ = ok n → _› _ ‹_ = ok _›
    have hsha := ‹Sha256.sha256.Post _ _ _ _›
    simp only [true_and, ↓reduceIte, Slice.toList_toVector] at h_vc h_vs h_ic h_is h_ks h_qc h_qs
    rw [h_vc, h_vs, h_ic, h_is, h_ks, h_qc, h_qs] at hbt
    simp only [Sha256.sha256.Post, Sha256.bytes8] at hsha
    split at h_tr
    · have h6144_eq := ‹True ∧ _ - 0 = 6144›.2
      simp only [Nat.sub_zero] at h6144_eq
      have h6144 := hbt.2
      rw [List.take_of_length_le (by simp [h6144_eq])] at h6144
      rw [h_tr, h6144] at hsha
      apply And.symm
      refine ⟨?_, Eq.trans ?_ hsha⟩
      · apply List.ext_getElem
        · simp
        · intro i hi1 _
          simp only [List.getElem_map]
          exact congrArg UInt8.toNat (‹releaseArr32.Post _ _ _ _› i (by simp at hi1; omega)).symm
      · unfold Sha256.bytes8Arr
        apply List.ext_getElem
        · simp
        · intro i hi1 _
          simp only [List.getElem_map]
          exact congrArg UInt8.toNat (‹releaseArr32.Post _ _ _ _› i (by simp at hi1; omega))
    · simp only [Nat.sub_zero, List.drop_zero] at h_tr
      rw [h_tr, hbt.2] at hsha
      apply And.symm
      refine ⟨?_, Eq.trans ?_ hsha⟩
      · apply List.ext_getElem
        · simp
        · intro i hi1 _
          simp only [List.getElem_map]
          exact congrArg UInt8.toNat (‹releaseArr32.Post _ _ _ _› i (by simp at hi1; omega)).symm
      · unfold Sha256.bytes8Arr
        apply List.ext_getElem
        · simp
        · intro i hi1 _
          simp only [List.getElem_map]
          exact congrArg UInt8.toNat (‹releaseArr32.Post _ _ _ _› i (by simp at hi1; omega))

/- Zeroize a 32-byte `Secret UInt8` buffer. -/
mp def zeroizeSecret32 (buf : &mut Arr (Secret UInt8) 32) : Unit := do
  for i in 0...<32 do
    buf[i] := 0

/- Zeroize 32 bytes at `off` in a 6144-byte `Secret UInt8` buffer. -/
set_option mp.autoProve false in
mp def zeroizeSecret32At (buf : &mut Arr (Secret UInt8) 6144) (off : usize)
    requires off + 32 ≤ 6144 : Unit := do
  for j in 0...<32 invariant _ _ => True do
    buf[off + j] := 0

mp prove zeroizeSecret32At by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals simp_all [zeroizeSecret32At.Pre, sizeMax_eq]
  all_goals first | trivial | omega

/- Zeroize a 6144-byte `Secret UInt8` exchange transcript buffer (`192 * 32 = 6144`). -/
set_option mp.autoProve false in
mp def zeroizeSecret6144 (buf : &mut Arr (Secret UInt8) 6144) : Unit := do
  for i in 0...<192 invariant _ _ => True do
    zeroizeSecret32At (&mut buf) (32 * i)

mp prove zeroizeSecret6144 by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals simp_all [zeroizeSecret32At.Pre, sizeMax_eq]
  all_goals first | trivial | omega

/- Derive the 32-byte RFC 4253 §7.2 key-extension block `K_1 = HASH(K || H || K_2)` for
`chacha20-poly1305@openssh.com` packet-length encryption. -/
set_option mp.autoProve false in
mp def deriveKeyExt (rawK k2 : &Arr (Secret UInt8) 32) (h : &Arr UInt8 32)
    (out : &mut Arr (Secret UInt8) 32)
    ensures Sha256.bytes8Arr out' =
      sshDeriveKeyExtSpec (rawK.toList.map UInt8.toNat) (h.toList.map UInt8.toNat)
        (k2.toList.map UInt8.toNat) : Unit := do
  let mut inp : Arr (Secret UInt8) 100 := .replicate _ 0
  inp[0] := 0
  inp[1] := 0
  inp[2] := 0
  inp[3] := 32
  for i in 0...<32 invariant pref _ =>
      inp'[0] = 0 ∧ inp'[1] = 0 ∧ inp'[2] = 0 ∧ inp'[3] = 32 ∧
      ∀ j (hj : j < 32), j < pref.length →
        inp'[4 + j] = rawK[j] ∧ inp'[36 + j] = h[j] ∧ inp'[68 + j] = k2[j] do
    inp[4 + i] := rawK[i]
    let hi : Secret UInt8 := h[i]
    inp[36 + i] := hi
    inp[68 + i] := k2[i]
  Sha256.sha256 (&inp[0...<100]) (&mut out)
  zeroizeSecret100 (&mut inp)

mp prove deriveKeyExt by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals simp only [deriveKeyExt.Pre, deriveKeyExt.Post, sshDeriveKeyExtSpec,
    Sha256.sha256.Pre, Slice.len, Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
  all_goals try (
    rename_i hx
    have hxl := congrArg List.length hx
    simp only [Vector.length_toList] at hxl
    omega)
  all_goals try (first | trivial | omega)
  case loop_entry.i => simp
  case loop_step.i =>
    obtain ⟨rfl, -⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    rcases ‹_ ∧ _ ∧ _ ∧ _ ∧ _› with ⟨h0, h1, h2, h3, hloop⟩
    refine ⟨?_, ?_, ?_, ?_, fun j hj hl => ?_⟩
    · simp [h0]
    · simp [h1, show ¬(68 + pref.length = 1) by omega, show ¬(36 + pref.length = 1) by omega,
        show ¬(4 + pref.length = 1) by omega]
    · simp [h2, show ¬(68 + pref.length = 2) by omega, show ¬(36 + pref.length = 2) by omega,
        show ¬(4 + pref.length = 2) by omega]
    · simp [h3, show ¬(68 + pref.length = 3) by omega, show ¬(36 + pref.length = 3) by omega,
        show ¬(4 + pref.length = 3) by omega]
    · simp only [List.length_append, List.length_singleton] at hl
      rw [Vector.getElem_set, Vector.getElem_set, Vector.getElem_set]
      by_cases hcur : pref.length = j
      · subst hcur; simp
      · have hprev := hloop j hj (by omega)
        simp [hcur, show ¬(4 + pref.length = 36 + j) by omega,
          show ¬(4 + pref.length = 68 + j) by omega,
          show ¬(36 + pref.length = 4 + j) by omega,
          show ¬(36 + pref.length = 68 + j) by omega,
          show ¬(68 + pref.length = 4 + j) by omega,
          show ¬(68 + pref.length = 36 + j) by omega, hprev]
  case loop_exit.i =>
    rw [‹Sha256.sha256.Post _ _ _ _›]
    congr 1
    rcases ‹_ ∧ _ ∧ _ ∧ _ ∧ _› with ⟨h0, h1, h2, h3, hloop⟩
    have h32 : ∀ j (hj : j < 32), _ := fun j hj => hloop j hj (by simp [Range.toList]; omega)
    rename_i hxlist
    simp only [true_and, ↓reduceIte] at hxlist
    apply List.ext_getElem
    · simp [Sha256.bytes8, hxlist]
    · intro k hk1 _
      simp only [Sha256.bytes8, List.getElem_map, hxlist, Vector.getElem_toList] at hk1 ⊢
      have hk100 : k < 100 := by simp at hk1; omega
      by_cases h04 : k < 4
      · rcases k with _ | _ | _ | _ | k
        · simp [h0]
        · simp [h1]
        · simp [h2]
        · simp [h3]
        · omega
      · by_cases h36 : k < 36
        · have := (h32 (k - 4) (by omega)).1
          simp only [show 4 + (k - 4) = k by omega] at this
          rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
          simp [this]
        · by_cases h68 : k < 68
          · have := (h32 (k - 36) (by omega)).2.1
            simp only [show 36 + (k - 36) = k by omega] at this
            rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
            simp [this]
          · have := (h32 (k - 68) (by omega)).2.2
            simp only [show 68 + (k - 68) = k by omega] at this
            rw [List.getElem_append_right (by simp; omega)]
            simp [this]

set_option mp.autoProve false in
mp def deriveKeyChar (rawK : &Arr (Secret UInt8) 32) (h : &Arr UInt8 32) (ch : UInt8)
    (out : &mut Arr (Secret UInt8) 32)
    ensures Sha256.bytes8Arr out' =
      Sha256.sha256Spec ([0, 0, 0, 32] ++ rawK.toList.map UInt8.toNat ++
        h.toList.map UInt8.toNat ++ [ch] ++ h.toList.map UInt8.toNat) : Unit := do
  let mut inp : Arr (Secret UInt8) 101 := .replicate _ 0
  inp[0] := 0
  inp[1] := 0
  inp[2] := 0
  inp[3] := 32
  for i in 0...<32 invariant pref _ =>
      inp'[0] = 0 ∧ inp'[1] = 0 ∧ inp'[2] = 0 ∧ inp'[3] = 32 ∧
      ∀ j (hj : j < 32), j < pref.length →
        inp'[4 + j] = rawK[j] ∧ inp'[36 + j] = h[j] ∧ inp'[69 + j] = h[j] do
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
  all_goals try (first | trivial | omega)
  case loop_entry.i =>
    simp
  case loop_step.i =>
    obtain ⟨rfl, -⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    rcases ‹_ ∧ _ ∧ _ ∧ _ ∧ _› with ⟨h0, h1, h2, h3, hloop⟩
    refine ⟨?_, ?_, ?_, ?_, fun j hj hl => ?_⟩
    · simp [h0]
    · simp [h1, show ¬(69 + pref.length = 1) by omega, show ¬(36 + pref.length = 1) by omega,
        show ¬(4 + pref.length = 1) by omega]
    · simp [h2, show ¬(69 + pref.length = 2) by omega, show ¬(36 + pref.length = 2) by omega,
        show ¬(4 + pref.length = 2) by omega]
    · simp [h3, show ¬(69 + pref.length = 3) by omega, show ¬(36 + pref.length = 3) by omega,
        show ¬(4 + pref.length = 3) by omega]
    · simp only [List.length_append, List.length_singleton] at hl
      rw [Vector.getElem_set, Vector.getElem_set, Vector.getElem_set]
      by_cases hcur : pref.length = j
      · subst hcur
        simp
      · have hprev := hloop j hj (by omega)
        simp [hcur, show ¬(4 + pref.length = 36 + j) by omega,
          show ¬(4 + pref.length = 69 + j) by omega,
          show ¬(36 + pref.length = 4 + j) by omega,
          show ¬(36 + pref.length = 69 + j) by omega,
          show ¬(69 + pref.length = 4 + j) by omega,
          show ¬(69 + pref.length = 36 + j) by omega, hprev]
  case loop_exit.i =>
    rw [‹Sha256.sha256.Post _ _ _ _›]
    congr 1
    rcases ‹_ ∧ _ ∧ _ ∧ _ ∧ _› with ⟨h0, h1, h2, h3, hloop⟩
    have h32 : ∀ j (hj : j < 32), _ := fun j hj => hloop j hj (by simp [Range.toList]; omega)
    rename_i hxlist
    simp only [true_and, ↓reduceIte] at hxlist
    apply List.ext_getElem
    · simp [Sha256.bytes8, hxlist]
    · intro k hk1 hk2
      simp only [Sha256.bytes8, List.getElem_map, hxlist, Vector.getElem_toList,
        Vector.getElem_set] at hk1 ⊢
      have hk101 : k < 101 := by simp at hk1; omega
      by_cases h04 : k < 4
      · rcases k with _ | _ | _ | _ | k
        · try simp [h0]
        · try simp [h1]
        · try simp [h2]
        · try simp [h3]
        · omega
      · by_cases h36 : k < 36
        · have hj : k - 4 < 32 := by omega
          have := (h32 (k - 4) hj).1
          simp only [show 4 + (k - 4) = k by omega] at this
          rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
          simp [this, show ¬(68 = k) by omega]
        · by_cases h68 : k < 68
          · have hj : k - 36 < 32 := by omega
            have := (h32 (k - 36) hj).2.1
            simp only [show 36 + (k - 36) = k by omega] at this
            rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
            simp [this, show ¬(68 = k) by omega]
          · by_cases h69 : k = 68
            · subst h69
              rw [List.getElem_append_left (by simp),
                  List.getElem_append_right (by simp)]
              simp
            · have hj : k - 69 < 32 := by omega
              have := (h32 (k - 69) hj).2.2
              simp only [show 69 + (k - 69) = k by omega] at this
              rw [List.getElem_append_right (by simp; omega)]
              simp [this, show ¬(68 = k) by omega]

private theorem range_usize_len (m : Nat) :
    ({ lo := 0, hi := (m : usize) } : Range usize).toList.length = m := by
  simp [Range.toList]

set_option mp.autoProve false in
mp def copySlice (src : &[UInt8]) (srcOff : usize) (dst : &mut [UInt8]) (dstOff : usize) (n : usize)
    requires srcOff + n ≤ src.len ∧ dstOff + n ≤ dst.len ∧ n ≤ 1280
    ensures dst'.toList =
      dst.toList.take dstOff ++ (src.toList.drop srcOff).take n ++ dst.toList.drop (dstOff + n) :
    Unit := do
  for i in 0...<min n 1280 invariant pref _ =>
      dst'.toList =
        dst.toList.take dstOff ++ (src.toList.drop srcOff).take (min pref.length n) ++
          dst.toList.drop (dstOff + min pref.length n) do
    dst[dstOff + i] := src[srcOff + i]

mp prove copySlice by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try clear hsplit
  all_goals try rw [range_usize_len 1280] at *
  all_goals try have := src.bounded
  all_goals try have := dst.bounded
  all_goals try simp only [copySlice.Pre, copySlice.Post, Slice.len, decide_eq_true_eq,
    Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
  all_goals try (first | trivial | omega)
  case loop_entry.i =>
    simp only [List.length_nil, Nat.zero_min, List.take_zero, List.append_nil, Nat.add_zero,
      Slice.toList_toVector, List.take_append_drop]
  case loop_step.i.then =>
    rw [Nat.min_eq_right (by omega : n ≤ 1280)]
    rwa [Nat.min_eq_right (by omega : n ≤ pref.length)] at hinv
  case loop_step.i.else =>
    have hieq : i = pref.length := by omega
    subst hieq
    simp only [List.length_append, List.length_singleton, Nat.zero_add, Vector.toList_set] at *
    rw [Nat.min_eq_left (by omega : pref.length + 1 ≤ n)]
    rw [Nat.min_eq_left (by omega : pref.length ≤ n)] at hinv
    have hsrc : src.toVector[srcOff + pref.length] = src.toList[srcOff + pref.length] := rfl
    rw [hsrc]
    exact list_set_copy_step (by omega) (by omega) hinv
  case loop_exit.i =>
    rw [Nat.min_eq_right (by omega : n ≤ 1280)] at hinv
    exact hinv

set_option mp.autoProve false in
mp def splitRand64 (rand64 : &Arr UInt8 64) (m xSkS : &mut Arr (Secret UInt8) 32)
    ensures m'.toList = rand64.toList.take 32 ∧ xSkS'.toList = rand64.toList.drop 32 : Unit := do
  for i in 0...<32 invariant pref _ =>
      m'.toList.take pref.length = rand64.toList.take pref.length ∧
      xSkS'.toList.take pref.length = (rand64.toList.drop 32).take pref.length do
    let mi : Secret UInt8 := rand64[i]
    let xi : Secret UInt8 := rand64[32 + i]
    m[i] := mi
    xSkS[i] := xi

mp prove splitRand64 by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try simp only [splitRand64.Pre, splitRand64.Post,
    Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
  all_goals try (first | trivial | omega)
  case loop_step.i =>
    obtain ⟨rfl, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    simp only [List.length_append, List.length_singleton]
    refine ⟨?_, ?_⟩
    · exact MlKem.slice_copy_step _ rand64.toList pref.length (by omega) (by simp; omega)
        rand64[pref.length] rfl hinv.1
    · exact MlKem.slice_copy_step _ (rand64.toList.drop 32) pref.length (by omega) (by simp; omega)
        rand64[32 + pref.length] (by simp) hinv.2
  case loop_exit.i =>
    have h1 : m'.toList.take 32 = rand64.toList.take 32 := by simpa [Range.toList] using hinv.1
    have h2 : xSkS'.toList.take 32 = (rand64.toList.drop 32).take 32 := by
      simpa [Range.toList] using hinv.2
    rw [List.take_of_length_le (by simp)] at h1 h2
    rw [List.take_of_length_le (by simp)] at h2
    exact ⟨h1, h2⟩

set_option mp.autoProve false in
mp def splitRand96 (rand96 : &Arr UInt8 96) (d z xSk : &mut Arr (Secret UInt8) 32)
    ensures d'.toList = rand96.toList.take 32 ∧
      z'.toList = (rand96.toList.drop 32).take 32 ∧
      xSk'.toList = (rand96.toList.drop 64).take 32 : Unit := do
  for i in 0...<32 invariant pref _ =>
      d'.toList.take pref.length = rand96.toList.take pref.length ∧
      z'.toList.take pref.length = (rand96.toList.drop 32).take pref.length ∧
      xSk'.toList.take pref.length = (rand96.toList.drop 64).take pref.length do
    let di : Secret UInt8 := rand96[i]
    let zi : Secret UInt8 := rand96[32 + i]
    let xi : Secret UInt8 := rand96[64 + i]
    d[i] := di
    z[i] := zi
    xSk[i] := xi

mp prove splitRand96 by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try simp only [splitRand96.Pre, splitRand96.Post,
    Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *
  all_goals try (first | trivial | omega)
  case loop_step.i =>
    obtain ⟨rfl, _⟩ := Range.split_usize ‹_ = _ ++ _ :: _›
    simp only [List.length_append, List.length_singleton]
    refine ⟨?_, ?_, ?_⟩
    · exact MlKem.slice_copy_step _ rand96.toList pref.length (by omega) (by simp; omega)
        rand96[pref.length] rfl hinv.1
    · exact MlKem.slice_copy_step _ (rand96.toList.drop 32) pref.length (by omega) (by simp; omega)
        rand96[32 + pref.length] (by simp) hinv.2.1
    · exact MlKem.slice_copy_step _ (rand96.toList.drop 64) pref.length (by omega) (by simp; omega)
        rand96[64 + pref.length] (by simp) hinv.2.2
  case loop_exit.i =>
    have h1 : d'.toList.take 32 = rand96.toList.take 32 := by simpa [Range.toList] using hinv.1
    have h2 : z'.toList.take 32 = (rand96.toList.drop 32).take 32 := by
      simpa [Range.toList] using hinv.2.1
    have h3 : xSk'.toList.take 32 = (rand96.toList.drop 64).take 32 := by
      simpa [Range.toList] using hinv.2.2
    rw [List.take_of_length_le (by simp)] at h1 h2 h3
    exact ⟨h1, h2, h3⟩

set_option mp.autoProve false in
mp def splitQc (qc : &Arr UInt8 1216) (ek : &mut Arr UInt8 1184) (xPkC : &mut Arr UInt8 32)
    ensures ek'.toList = qc.toList.take 1184 ∧ xPkC'.toList = qc.toList.drop 1184 : Unit := do
  copySlice (&qc[0...<1216]) 0 (&mut ek[0...<1184]) 0 1184
  copySlice (&qc[0...<1216]) 1184 (&mut xPkC[0...<32]) 0 32

mp prove splitQc by
  mp_vcgen
  all_goals try simp only [splitQc.Pre, splitQc.Post, copySlice.Pre, Slice.len,
    Slice.toList_ofVector, Vector.length_toList, sizeMax, ↓reduceIte, Nat.sub_zero, and_self] at *
  all_goals try (
    rename_i ha hb
    have := congrArg List.length ha
    have := congrArg List.length hb
    simp only [Vector.length_toList] at *
    omega)
  all_goals try (first | trivial | omega)
  · simp_all only [copySlice.Post]
    refine ⟨by simpa using list_slice_full qc.toList ek.toList 0 1184 (by simp), ?_⟩
    rw [list_slice_full qc.toList xPkC.toList 1184 32 (by simp), List.take_of_length_le (by simp)]

set_option mp.autoProve false in
mp def concatQc (ek : &Arr UInt8 1184) (xPkC : &Arr UInt8 32) (qc : &mut Arr UInt8 1216)
    ensures qc'.toList = ek.toList ++ xPkC.toList : Unit := do
  copySlice (&ek[0...<1184]) 0 (&mut qc[0...<1216]) 0 1184
  copySlice (&xPkC[0...<32]) 0 (&mut qc[0...<1216]) 1184 32

mp prove concatQc by
  mp_vcgen
  all_goals try simp only [concatQc.Pre, concatQc.Post, copySlice.Pre, Slice.len,
    Slice.toList_ofVector, Vector.length_toList, sizeMax, ↓reduceIte, Nat.sub_zero, and_self] at *
  all_goals try (
    rename_i ha hb
    have := congrArg List.length ha
    have := congrArg List.length hb
    simp only [Vector.length_toList] at *
    omega)
  all_goals try (first | trivial | omega)
  · simp_all only [copySlice.Post]
    exact list_slice_concat (by simp) (by simp) (by simp)

set_option mp.autoProve false in
mp def splitQs (qs : &Arr UInt8 1120) (ct : &mut Arr UInt8 1088) (xPkS : &mut Arr UInt8 32)
    ensures ct'.toList = qs.toList.take 1088 ∧ xPkS'.toList = qs.toList.drop 1088 : Unit := do
  copySlice (&qs[0...<1120]) 0 (&mut ct[0...<1088]) 0 1088
  copySlice (&qs[0...<1120]) 1088 (&mut xPkS[0...<32]) 0 32

mp prove splitQs by
  mp_vcgen
  all_goals try simp only [splitQs.Pre, splitQs.Post, copySlice.Pre, Slice.len,
    Slice.toList_ofVector, Vector.length_toList, sizeMax, ↓reduceIte, Nat.sub_zero, and_self] at *
  all_goals try (
    rename_i ha hb
    have := congrArg List.length ha
    have := congrArg List.length hb
    simp only [Vector.length_toList] at *
    omega)
  all_goals try (first | trivial | omega)
  · simp_all only [copySlice.Post]
    refine ⟨by simpa using list_slice_full qs.toList ct.toList 0 1088 (by simp), ?_⟩
    rw [list_slice_full qs.toList xPkS.toList 1088 32 (by simp), List.take_of_length_le (by simp)]

set_option mp.autoProve false in
mp def concatQs (ct : &Arr UInt8 1088) (xPkS : &Arr UInt8 32) (qs : &mut Arr UInt8 1120)
    ensures qs'.toList = ct.toList ++ xPkS.toList : Unit := do
  copySlice (&ct[0...<1088]) 0 (&mut qs[0...<1120]) 0 1088
  copySlice (&xPkS[0...<32]) 0 (&mut qs[0...<1120]) 1088 32

mp prove concatQs by
  mp_vcgen
  all_goals try simp only [concatQs.Pre, concatQs.Post, copySlice.Pre, Slice.len,
    Slice.toList_ofVector, Vector.length_toList, sizeMax, ↓reduceIte, Nat.sub_zero, and_self] at *
  all_goals try (
    rename_i ha hb
    have := congrArg List.length ha
    have := congrArg List.length hb
    simp only [Vector.length_toList] at *
    omega)
  all_goals try (first | trivial | omega)
  · simp_all only [copySlice.Post]
    exact list_slice_concat (by simp) (by simp) (by simp)

set_option mp.autoProve false in
public mp def serverKexEncaps (qc : &Arr UInt8 1216) (rand64 : &Arr UInt8 64)
    (ekBuf : &mut Arr UInt8 1184) (ctBuf : &mut Arr UInt8 1088)
    (qsOut : &mut Arr UInt8 1120) (rawKOut : &mut Arr (Secret UInt8) 32) ensures
    ServerKexEncapsRel qc rand64 result ekBuf' ctBuf' qsOut' rawKOut' : Result Unit Unit := do
  let mut xPkC : Arr UInt8 32 := .replicate _ 0
  splitQc (&qc) (&mut ekBuf) (&mut xPkC)
  let mut m : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut xSkS : Arr (Secret UInt8) 32 := .replicate _ 0
  splitRand64 (&rand64) (&mut m) (&mut xSkS)
  let mut kPq : Arr (Secret UInt8) 32 := .replicate _ 0
  if !MlKem.mlKemEncapsInternal (&ekBuf) (&m) (&mut kPq) (&mut ctBuf) then
    zeroizeSecret32 (&mut m)
    zeroizeSecret32 (&mut xSkS)
    zeroizeSecret32 (&mut kPq)
    return err ()
  let mut xPkS : Arr UInt8 32 := .replicate _ 0
  X25519.publicKey (&xSkS) (&mut xPkS)
  let mut kCl : Arr (Secret UInt8) 32 := .replicate _ 0
  X25519.x25519 (&mut kCl) (&xSkS) (&xPkC)
  zeroizeSecret32 (&mut m)
  zeroizeSecret32 (&mut xSkS)
  if X25519.isZero (&kCl) then
    zeroizeSecret32 (&mut kPq)
    zeroizeSecret32 (&mut kCl)
    return err ()
  computeHybridSharedSecret (&kPq) (&kCl) (&mut rawKOut)
  zeroizeSecret32 (&mut kPq)
  zeroizeSecret32 (&mut kCl)
  concatQs (&ctBuf) (&xPkS) (&mut qsOut)
  return ok ()

mp prove serverKexEncaps by
  mp_vcgen
  all_goals try exact True.intro
  all_goals (
    rcases h_splitQc with ⟨hek, hxpkc⟩
    rcases h_splitRand64 with ⟨hm, hxsk⟩
    simp only [MlKem.mlKemEncapsInternal.Post] at h_mlKemEncapsInternal
    simp only [serverKexEncaps.Post, ServerKexEncapsRel, hybridServerKexEncapsSpec])
  · rw [← hek, ← hm]
    have hfalse := bool_eq_false_of_not_eq_true ‹(!_) = true›
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at h_mlKemEncapsInternal
    rw [h_mlKemEncapsInternal.2]
    simp only [Option.bind_none, reduceCtorEq]
    exact ⟨fun _ => True.intro, fun _ h => False.elim h⟩
  · have htrue := bool_eq_true_of_not_not_eq_true ‹¬(!_) = true›
    simp only [htrue, ↓reduceIte] at h_mlKemEncapsInternal
    simp only [X25519.x25519.Post] at h_x25519
    have hdec := allZero_eq_true_of_isZero h_isZero ‹_ = true›
    rw [h_x25519, hxsk, hxpkc] at hdec
    rw [show qc.toList.take 1184 = _ from hek.symm, show rand64.toList.take 32 = _ from hm.symm,
      h_mlKemEncapsInternal.2, Option.bind_some]
    simp only [hdec, ↓reduceIte, reduceCtorEq]
    exact ⟨fun _ => True.intro, fun _ h => False.elim h⟩
  · have htrue := bool_eq_true_of_not_not_eq_true ‹¬(!_) = true›
    simp only [htrue, ↓reduceIte] at h_mlKemEncapsInternal
    simp only [X25519.publicKey.Post, X25519.x25519.Post,
      computeHybridSharedSecret.Post, concatQs.Post]
      at h_publicKey h_x25519 h_computeHybridSharedSecret h_concatQs
    have hdec := allZero_eq_false_of_isZero h_isZero ‹¬_ = true›
    rw [h_x25519, hxsk, hxpkc] at hdec
    rw [show qc.toList.take 1184 = _ from hek.symm, show rand64.toList.take 32 = _ from hm.symm,
      h_mlKemEncapsInternal.2, Option.bind_some]
    simp only [hdec, Bool.false_eq_true, ↓reduceIte, reduceCtorEq]
    refine ⟨fun h => False.elim h, fun spec hspec => ?_⟩
    have hs := Option.some.inj hspec
    have hct := congrArg HybridServerKexEncapsSpec.ct hs.symm
    have hxpkS := congrArg HybridServerKexEncapsSpec.xPkS hs.symm
    have hqsS := congrArg HybridServerKexEncapsSpec.qs hs.symm
    have hraw := congrArg HybridServerKexEncapsSpec.rawK hs.symm
    dsimp only at hct hxpkS hqsS hraw
    refine ⟨True.intro, True.intro, hct.symm, ?_, ?_, ?_, ?_⟩
    · rw [h_concatQs, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp), hct]
    · rw [h_concatQs, List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp),
        List.nil_append, h_publicKey, hxsk, hxpkS]
    · rw [h_concatQs, List.map_append, h_publicKey, hxsk, hqsS]
    · rw [hraw, hybridSharedSecretSpec, h_computeHybridSharedSecret, h_x25519, hxsk, hxpkc]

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
  all_goals try (
    rename_i ha _
    have hxl := congrArg List.length ha
    simp only [Vector.length_toList] at hxl
    omega)
  all_goals try have := Window.inside ‹_›
  all_goals try (exfalso; omega)
  all_goals first
    | trivial
    | omega
    | (try clear h_clientKexDecaps h_deriveKeyExt h_deriveKeyExt_2; simp_all; try omega)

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
  all_goals try (
    rename_i ha _
    have hxl := congrArg List.length ha
    simp only [Vector.length_toList] at hxl
    omega)
  all_goals try have := Window.inside ‹_›
  all_goals try (exfalso; omega)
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
    (trBuf : &mut Arr (Secret UInt8) 6144) (replyOut : &mut Arr UInt8 1920)
    (encOut decOut encLenOut decLenOut : &mut Arr (Secret UInt8) 32)
    (sessionIdOut : &mut Arr UInt8 32) requires
    vc.len ≤ 256 ∧ vs.len ≤ 256 ∧ ic.len ≤ 2048 ∧ is.len ≤ 512 ensures
    ∀ n, result = ok n → 1 ≤ n ∧ n ≤ 1920 ∧
      (∃ spec : HybridServerKexEncapsSpec,
        hybridServerKexEncapsSpec qcBuf'.toList rand64.toList = some spec ∧
        ekBuf'.toList = qcBuf'.toList.take 1184 ∧
        ctBuf'.toList = spec.ct ∧
        qsBuf'.toList.take 1088 = spec.ct ∧
        (qsBuf'.toList.drop 1088).map UInt8.toNat = spec.xPkS ∧
        qsBuf'.toList.map UInt8.toNat = spec.qs ∧
        Sha256.bytes8Arr sessionIdOut' =
          Sha256.sha256Spec
            (KexAuth.Spec.exchangeTranscript .mlkem768x25519 (vc.toList.map UInt8.toNat)
              (vs.toList.map UInt8.toNat) (ic.toList.map UInt8.toNat) (is.toList.map UInt8.toNat)
              ((encodeEd25519PubBlob hostPk.toList).map UInt8.toNat)
              (qcBuf'.toList.map UInt8.toNat) (qsBuf'.toList.map UInt8.toNat) spec.rawK) ∧
        Sha256.bytes8Arr encOut' =
          sshDeriveKeySpec spec.rawK (sessionIdOut'.toList.map UInt8.toNat) 'D'.toNat
            (sessionIdOut'.toList.map UInt8.toNat) ∧
        Sha256.bytes8Arr decOut' =
          sshDeriveKeySpec spec.rawK (sessionIdOut'.toList.map UInt8.toNat) 'C'.toNat
            (sessionIdOut'.toList.map UInt8.toNat) ∧
        Sha256.bytes8Arr encLenOut' =
          sshDeriveKeyExtSpec spec.rawK (sessionIdOut'.toList.map UInt8.toNat)
            (encOut'.toList.map UInt8.toNat) ∧
        Sha256.bytes8Arr decLenOut' =
          sshDeriveKeyExtSpec spec.rawK (sessionIdOut'.toList.map UInt8.toNat)
            (decOut'.toList.map UInt8.toNat)) : Result Unit usize := do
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
  match computeExchangeHash vc vs ic is (&ks[0...<51]) (&qcBuf[0...<1216]) (&qsBuf[0...<1120])
      (&rawK) (&mut trBuf) (&mut hSec) (&mut hPub) with
  | err _ =>
    zeroizeSecret6144 (&mut trBuf)
    zeroizeSecret32 (&mut hSec)
    zeroizeSecret32 (&mut rawK)
    return err ()
  | ok _ =>
    zeroizeSecret6144 (&mut trBuf)
    let mut sigBlob : Arr UInt8 83 := .replicate _ 0
    serverKexSign (&hostSk) (&hSec) (&mut sigBlob)
    zeroizeSecret32 (&mut hSec)
    match serverKexEncodeReply (&ks) (&qsBuf) (&sigBlob) (&mut replyOut) with
    | err _ =>
      zeroizeSecret32 (&mut rawK)
      return err ()
    | ok rlen =>
      deriveKeyChar (&rawK) (&hPub) 68 (&mut encOut)
      deriveKeyChar (&rawK) (&hPub) 67 (&mut decOut)
      deriveKeyExt (&rawK) (&encOut) (&hPub) (&mut encLenOut)
      deriveKeyExt (&rawK) (&decOut) (&hPub) (&mut decLenOut)
      zeroizeSecret32 (&mut rawK)
      copyArr32 (&hPub) (&mut sessionIdOut)
      return ok rlen

mp prove serverKexRespond by
  mp_vcgen
  all_goals try clear h_readU8 h_readLengthPrefixed h_serverKexSign
  all_goals try have := initPkt.bounded
  all_goals try have := congrArg List.length ‹Slice.toList _ = Slice.toList initPkt›
  all_goals try simp only [serverKexRespond.Pre, Codec.readU8.Pre,
    Codec.readLengthPrefixed.Pre, serverKexEncaps.Pre, encodeEd25519PubBlobExec.Pre,
    computeExchangeHash.Pre, ExchangeTranscriptBounds, serverKexSign.Pre, serverKexEncodeReply.Pre,
    serverKexEncodeReply.Post, deriveKeyChar.Pre, deriveKeyExt.Pre, copyArr32.Pre,
    Slice.len, Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList,
    Window.pos, Window.end,
    Nat.zero_add, Nat.sub_zero, sizeMax, and_self, ↓reduceIte] at *
  all_goals try (have _hse := ‹∀ n, _ = ok n → _› _ rfl)
  all_goals try (
    rename_i ha _
    have hxl := congrArg List.length ha
    simp only [Vector.length_toList] at hxl
    (try clear h_serverKexEncaps); (try clear h_deriveKeyExt); (try clear h_deriveKeyExt_2)
    (try clear h_deriveKeyChar); (try clear h_deriveKeyChar_2); (try clear h_computeExchangeHash)
    exfalso; omega)
  all_goals try have := Window.inside ‹_›
  all_goals try (unfold serverKexRespond.Post; intro _ hn; cases hn)
  all_goals try (
    exfalso
    (try clear h_serverKexEncaps); (try clear h_deriveKeyExt); (try clear h_deriveKeyExt_2)
    (try clear h_deriveKeyChar); (try clear h_deriveKeyChar_2); (try clear h_computeExchangeHash)
    omega)
  all_goals try (
    rename_i ha
    have hxl := congrArg List.length ha
    simp only [Vector.length_toList] at hxl
    (try clear h_serverKexEncaps); (try clear h_deriveKeyExt); (try clear h_deriveKeyExt_2)
    (try clear h_deriveKeyChar); (try clear h_deriveKeyChar_2); (try clear h_computeExchangeHash)
    exfalso; omega)
  all_goals try first
    | exact True.intro
    | exact (slice_le_max _).2
    | exact (Codec.window_vec_bounds _ _ (by assumption)).2.2.1
    | exact Codec.window_vec_bounds _ _ (by assumption)
    | exact Codec.window_sub_vec_bounds _ _ _ (by assumption)
    | (fail_if_success (have _ := h_copyArr32);
       (try clear h_serverKexEncaps); (try clear h_deriveKeyExt); (try clear h_deriveKeyExt_2);
       (try clear h_deriveKeyChar); (try clear h_deriveKeyChar_2); (try clear h_computeExchangeHash);
       omega; done)
    | (fail_if_success (have _ := h_copyArr32);
       (try clear h_serverKexEncaps); (try clear h_deriveKeyExt); (try clear h_deriveKeyExt_2);
       (try clear h_deriveKeyChar); (try clear h_deriveKeyChar_2); (try clear h_computeExchangeHash);
       rename_i ha _
       try split at ha
       all_goals (
         try have hxl := congrArg List.length ha
         try simp only [Vector.length_toList] at *
         first
           | omega
           | grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]);
       done)
  · have hse := h_serverKexEncodeReply _ (by first | rfl | assumption)
    have ⟨rawK, hsk, hdk1, hdk2, hde1, hde2, hch'⟩ :
        ∃ rawK : Vector UInt8 32,
          serverKexEncaps.Post _ rand64 ekBuf ctBuf qsBuf _ _ _ _ _ rawK ∧
          deriveKeyChar.Post rawK _ 68 _ _ _ ∧
          deriveKeyChar.Post rawK _ 67 _ _ _ ∧
          deriveKeyExt.Post rawK _ _ _ _ _ ∧
          deriveKeyExt.Post rawK _ _ _ _ _ ∧
          computeExchangeHash.Post _ _ _ _ _ _ _ rawK _ _ _ _ _ _ _ :=
      ⟨_, h_serverKexEncaps, h_deriveKeyChar, h_deriveKeyChar_2,
        h_deriveKeyExt, h_deriveKeyExt_2, h_computeExchangeHash⟩
    simp only [serverKexEncaps.Post, ServerKexEncapsRel, computeExchangeHash.Post,
      encodeEd25519PubBlobExec.Post, copyArr32.Post, deriveKeyChar.Post, deriveKeyExt.Post]
      at hsk hch' h_encodeEd25519PubBlobExec h_copyArr32 hdk1 hdk2 hde1 hde2
    cases hspec : hybridServerKexEncapsSpec _ rand64.toList with
    | none =>
      have herr := hsk.1 hspec
      have hcontra : ∀ (x : Result Unit Unit), x = err () → x = ok () → False := by
        rintro _ rfl h; cases h
      exact False.elim (hcontra _ herr (by first | rfl | assumption))
    | some spec =>
      rcases hsk.2 spec hspec with ⟨_, hek, hct, hqs1, hqs2, hqs3, hrawK⟩
      have hch := (hch' (by first | rfl | assumption)).1
      have hrawK' : rawK.toList.map UInt8.toNat = spec.rawK := hrawK
      refine ⟨hse.1, hse.2, spec, rfl, hek, hct, hqs1, hqs2, hqs3, ?_, ?_, ?_, ?_, ?_⟩
      · rw [h_copyArr32, hch, hrawK']
        congr 2
        · rw [‹Slice.toList _ = vc.toList›]
        · rw [‹Slice.toList _ = vs.toList›]
        · rw [‹Slice.toList _ = ic.toList›]
        · rw [‹Slice.toList _ = is.toList›]
        · clear hsk h_serverKexEncaps hspec hek hct hqs1 hqs2 hqs3 hdk1 hdk2 hde1 hde2
            hch hch' h_computeExchangeHash h_deriveKeyChar h_deriveKeyChar_2 h_deriveKeyExt
            h_deriveKeyExt_2 hrawK hrawK'
          simp_all [written, Window.pos]
          rw [← h_encodeEd25519PubBlobExec.1.1, List.take_of_length_le (by simp_all [Slice.len])]
        · rw [‹Slice.toList _ = _›]
        · rw [‹Slice.toList _ = _›]
      · rw [h_copyArr32, ← hrawK']; simpa [sshDeriveKeySpec, List.append_assoc] using hdk1
      · rw [h_copyArr32, ← hrawK']; simpa [sshDeriveKeySpec, List.append_assoc] using hdk2
      · rw [h_copyArr32, ← hrawK']; exact hde1
      · rw [h_copyArr32, ← hrawK']; exact hde2

/- Client-side `mlkem768x25519-sha256` initiation: generate ML-KEM-768 and X25519 keypairs
from `rand96`, write `Q_C` into `qcOut`, and encode `SSH_MSG_KEX_HYBRID_INIT` (30) into
`initOut`. -/
set_option mp.autoProve false in
mp def clientKexEncodeInit (qc : &Arr UInt8 1216) (initOut : &mut Arr UInt8 1920)
    ensures result = ok 1221 : Result Unit usize := do
  let mut iw := initOut.writer
  Codec.writeU8 (&mut iw) msgKexHybridInit
  Codec.writeLengthPrefixed (&mut iw) (&qc[0...<1216])
  let ilen := iw.pos
  if ilen < 1 || ilen > 1920 then
    return err ()
  return ok ilen

mp prove clientKexEncodeInit by
  mp_vcgen
  all_goals try simp_all only [clientKexEncodeInit.Pre, clientKexEncodeInit.Post,
    Codec.writeU8.Pre, Codec.writeU8.Post, Codec.writeLengthPrefixed.Pre,
    Codec.writeLengthPrefixed.Post, Slice.len, Slice.toList_ofVector, Vector.length_toList,
    Window.pos, Window.end, Nat.zero_add, Nat.sub_zero, sizeMax, ↓reduceIte,
    and_self]
  all_goals try (
    rename_i ha _
    have hxl := congrArg List.length ha
    simp only [Vector.length_toList] at hxl
    omega)
  all_goals try have := Window.inside ‹_›
  all_goals try (exfalso; omega)
  all_goals first
    | trivial
    | exact (slice_le_max _).2
    | exact (Codec.window_vec_bounds _ _ (by assumption)).2.2.1
    | exact Codec.window_vec_bounds _ _ (by assumption)
    | exact Codec.window_sub_vec_bounds _ _ _ (by assumption)
    | omega
    | (congr 1; omega)

/-- Contract relation for `clientKexInit`, binding the generated keys, `Q_C`, and wire packet
length to `hybridClientKexInitSpec`. -/
public abbrev ClientKexInitRel (rand96 : Vector UInt8 96) (result : Result Unit usize)
    (ekBuf' : Vector UInt8 1184) (dkOut' : Vector UInt8 2400)
    (xSkOut' : Vector UInt8 32) (qcOut' : Vector UInt8 1216) : Prop :=
  let spec := hybridClientKexInitSpec rand96.toList
  result = ok 1221 ∧
  ekBuf'.toList = spec.ek ∧
  dkOut'.toList = spec.dk ∧
  xSkOut'.toList = spec.xSk ∧
  qcOut'.toList.take 1184 = spec.ek ∧
  (qcOut'.toList.drop 1184).map UInt8.toNat = spec.xPk ∧
  qcOut'.toList.map UInt8.toNat = spec.qc

set_option mp.autoProve false in
public mp def clientKexInit (rand96 : &Arr UInt8 96) (ekBuf : &mut Arr UInt8 1184)
    (dkOut : &mut Arr (Secret UInt8) 2400) (xSkOut : &mut Arr (Secret UInt8) 32)
    (qcOut : &mut Arr UInt8 1216) (initOut : &mut Arr UInt8 1920) ensures
    ClientKexInitRel rand96 result ekBuf' dkOut' xSkOut' qcOut' : Result Unit usize := do
  let mut d : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut z : Arr (Secret UInt8) 32 := .replicate _ 0
  splitRand96 (&rand96) (&mut d) (&mut z) (&mut xSkOut)
  MlKem.mlKemKeyGenInternal (&d) (&z) (&mut ekBuf) (&mut dkOut)
  zeroizeSecret32 (&mut d)
  zeroizeSecret32 (&mut z)
  let mut xPkC : Arr UInt8 32 := .replicate _ 0
  X25519.publicKey (&xSkOut) (&mut xPkC)
  concatQc (&ekBuf) (&xPkC) (&mut qcOut)
  return clientKexEncodeInit (&qcOut) (&mut initOut)

mp prove clientKexInit by
  mp_vcgen
  all_goals try exact True.intro
  · rcases h_splitRand96 with ⟨hd, hz, hxsk⟩
    simp only [clientKexInit.Post, ClientKexInitRel, hybridClientKexInitSpec,
      MlKem.mlKemKeyGenInternal.Post, X25519.publicKey.Post,
      concatQc.Post, clientKexEncodeInit.Post]
      at h_mlKemKeyGenInternal h_publicKey h_concatQc h_clientKexEncodeInit ⊢
    have hkem1 := congrArg Prod.fst h_mlKemKeyGenInternal
    have hkem2 := congrArg Prod.snd h_mlKemKeyGenInternal
    dsimp only at hkem1 hkem2
    rw [hd, hz] at hkem1 hkem2
    refine ⟨h_clientKexEncodeInit, hkem1, hkem2, hxsk, ?_, ?_, ?_⟩
    · rw [h_concatQc, List.take_append_of_le_length (by simp),
        List.take_of_length_le (by simp), hkem1]
    · rw [h_concatQc, List.drop_append_of_le_length (by simp),
        List.drop_of_length_le (by simp), List.nil_append, h_publicKey, hxsk]
    · rw [h_concatQc, List.map_append, hkem1, h_publicKey, hxsk]

set_option mp.autoProve false in
mp def clientKexParseReply (expectedHostPk : &Arr UInt8 32) (replyPkt : &[UInt8])
    (ksOut : &mut Arr UInt8 51) (qsOut : &mut Arr UInt8 1120) (sigOut : &mut Arr UInt8 64)
    ensures result = ok () → ksOut'.toList = encodeEd25519PubBlob expectedHostPk.toList :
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
  all_goals try clear h_readU8 h_readLengthPrefixed h_decodeEd25519SigBlob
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
  all_goals try (
    rename_i ha
    have hxl := congrArg List.length ha
    simp only [Vector.length_toList] at hxl
    omega)
  all_goals try (
    rename_i ha _
    have hxl := congrArg List.length ha
    simp only [Vector.length_toList] at hxl
    omega)
  all_goals try have := Window.inside ‹_›
  all_goals try (intro hn; cases hn)
  all_goals try (exfalso; omega)
  all_goals try first
    | exact True.intro
    | exact (slice_le_max _).2
    | exact (Codec.window_vec_bounds _ _ (by assumption)).2.2.1
    | exact Codec.window_vec_bounds _ _ (by assumption)
    | exact Codec.window_sub_vec_bounds _ _ _ (by assumption)
    | omega
    | (try clear h_serverKexEncaps h_deriveKeyExt h_deriveKeyExt_2
       rename_i ha _
       try split at ha
       all_goals (
         try have hxl := congrArg List.length ha
         try simp only [Vector.length_toList] at *
         first
           | omega
           | grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]))
  · simp only [decodeEd25519PubBlobExec.Post, ctEqBytes.Post] at h_decodeEd25519PubBlobExec h_ctEqBytes
    have hdec := (h_decodeEd25519PubBlobExec.1 h_ok_3).1
    have hne : r.toNat ≠ 0 := by
      intro h
      exact h_else_3 (beq_iff_eq.mpr (UInt64.toNat_inj.mp (by simpa using h)))
    rw [h_ctEqBytes] at hne
    have hcan := Parser.canonical_within canonical_ed25519PubBlobP (by
      simpa [decodeEd25519PubBlob] using hdec)
    split at hne
    · rw [← List.take_of_length_le (by simp : expectedHostPk.toList.length ≤ 32)]
      simp_all [Window.rest]
      rw [List.take_of_length_le (by simp)] at hcan
      exact hcan
    · contradiction

set_option mp.autoProve false in
public mp def clientKexDecaps (dk : &Arr (Secret UInt8) 2400) (xSkC : &Arr (Secret UInt8) 32)
    (qs : &Arr UInt8 1120) (ctBuf : &mut Arr UInt8 1088)
    (rawKOut : &mut Arr (Secret UInt8) 32) ensures
    ClientKexDecapsRel dk xSkC qs result ctBuf' rawKOut' : Result Unit Unit := do
  let mut xPkS : Arr UInt8 32 := .replicate _ 0
  splitQs (&qs) (&mut ctBuf) (&mut xPkS)
  let mut kPq : Arr (Secret UInt8) 32 := .replicate _ 0
  if !MlKem.mlKemDecapsInternal (&dk) (&ctBuf) (&mut kPq) then
    zeroizeSecret32 (&mut kPq)
    return err ()
  let mut kCl : Arr (Secret UInt8) 32 := .replicate _ 0
  X25519.x25519 (&mut kCl) (&xSkC) (&xPkS)
  if X25519.isZero (&kCl) then
    zeroizeSecret32 (&mut kPq)
    zeroizeSecret32 (&mut kCl)
    return err ()
  computeHybridSharedSecret (&kPq) (&kCl) (&mut rawKOut)
  zeroizeSecret32 (&mut kPq)
  zeroizeSecret32 (&mut kCl)
  return ok ()

mp prove clientKexDecaps by
  mp_vcgen
  all_goals try exact True.intro
  all_goals (
    rcases h_splitQs with ⟨hct, hxpks⟩
    simp only [MlKem.mlKemDecapsInternal.Post] at h_mlKemDecapsInternal
    simp only [clientKexDecaps.Post, ClientKexDecapsRel, hybridClientKexDecapsSpec])
  · rw [← hct]
    have hfalse := bool_eq_false_of_not_eq_true ‹(!_) = true›
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at h_mlKemDecapsInternal
    rw [h_mlKemDecapsInternal.2]
    simp only [Option.bind_none, reduceCtorEq]
    exact ⟨fun _ => True.intro, fun _ h => False.elim h⟩
  · have htrue := bool_eq_true_of_not_not_eq_true ‹¬(!_) = true›
    simp only [htrue, ↓reduceIte] at h_mlKemDecapsInternal
    simp only [X25519.x25519.Post] at h_x25519
    have hdec := allZero_eq_true_of_isZero h_isZero ‹_ = true›
    rw [h_x25519, hxpks] at hdec
    rw [show qs.toList.take 1088 = _ from hct.symm, h_mlKemDecapsInternal.2, Option.bind_some]
    simp only [hdec, ↓reduceIte, reduceCtorEq]
    exact ⟨fun _ => True.intro, fun _ h => False.elim h⟩
  · have htrue := bool_eq_true_of_not_not_eq_true ‹¬(!_) = true›
    simp only [htrue, ↓reduceIte] at h_mlKemDecapsInternal
    simp only [X25519.x25519.Post, computeHybridSharedSecret.Post]
      at h_x25519 h_computeHybridSharedSecret
    have hdec := allZero_eq_false_of_isZero h_isZero ‹¬_ = true›
    rw [h_x25519, hxpks] at hdec
    rw [show qs.toList.take 1088 = _ from hct.symm, h_mlKemDecapsInternal.2, Option.bind_some]
    simp only [hdec, Bool.false_eq_true, ↓reduceIte, reduceCtorEq]
    refine ⟨fun h => False.elim h, fun spec hspec => ?_⟩
    have hs := Option.some.inj hspec
    have hraw := congrArg HybridClientKexDecapsSpec.rawK hs.symm
    dsimp only at hraw
    refine ⟨True.intro, True.intro, ?_⟩
    rw [hraw, hybridSharedSecretSpec, h_computeHybridSharedSecret, h_x25519, hxpks]

/-- Contract relation for `clientKexFinish`, binding host-key signature verification,
decapsulation, exchange hash `H`, and directional AEAD + length keys to the pure specs. -/
public abbrev ClientKexFinishRel (vc vs ic is : Slice UInt8) (expectedHostPk : Vector UInt8 32)
    (dk : Vector UInt8 2400) (xSkC : Vector UInt8 32) (qc : Vector UInt8 1216)
    (ctBuf' : Vector UInt8 1088) (qsBuf' : Vector UInt8 1120)
    (encOut' decOut' encLenOut' decLenOut' : Vector UInt8 32)
    (sessionIdOut' : Vector UInt8 32) : Prop :=
  (∃ sig64 : List UInt8, sig64.length = 64 ∧
    Ed25519.edVerifySpec expectedHostPk.toList sessionIdOut'.toList sig64 = true) ∧
  ∃ spec : HybridClientKexDecapsSpec,
    hybridClientKexDecapsSpec dk.toList qsBuf'.toList (xSkC.toList.map UInt8.toNat) = some spec ∧
    ctBuf'.toList = qsBuf'.toList.take 1088 ∧
    Sha256.bytes8Arr sessionIdOut' =
      Sha256.sha256Spec
        (KexAuth.Spec.exchangeTranscript .mlkem768x25519 (vc.toList.map UInt8.toNat)
          (vs.toList.map UInt8.toNat) (ic.toList.map UInt8.toNat) (is.toList.map UInt8.toNat)
          ((encodeEd25519PubBlob expectedHostPk.toList).map UInt8.toNat)
          (qc.toList.map UInt8.toNat) (qsBuf'.toList.map UInt8.toNat) spec.rawK) ∧
    Sha256.bytes8Arr encOut' =
      sshDeriveKeySpec spec.rawK (sessionIdOut'.toList.map UInt8.toNat) 'C'.toNat
        (sessionIdOut'.toList.map UInt8.toNat) ∧
    Sha256.bytes8Arr decOut' =
      sshDeriveKeySpec spec.rawK (sessionIdOut'.toList.map UInt8.toNat) 'D'.toNat
        (sessionIdOut'.toList.map UInt8.toNat) ∧
    Sha256.bytes8Arr encLenOut' =
      sshDeriveKeyExtSpec spec.rawK (sessionIdOut'.toList.map UInt8.toNat)
        (encOut'.toList.map UInt8.toNat) ∧
    Sha256.bytes8Arr decLenOut' =
      sshDeriveKeyExtSpec spec.rawK (sessionIdOut'.toList.map UInt8.toNat)
        (decOut'.toList.map UInt8.toNat)

/- Client-side `mlkem768x25519-sha256` completion: parse `SSH_MSG_KEX_HYBRID_REPLY` (31), verify
`K_S` matches `expectedHostPk`, decapsulate `ct`, compute X25519 shared secret and `H`, verify
the Ed25519 host signature, and derive directional AEAD keys (`encKey` C2S, `decKey` S2C). -/
set_option mp.autoProve false in
public mp def clientKexFinish (vc vs ic is : &[UInt8]) (expectedHostPk : &Arr UInt8 32)
    (dk : &Arr (Secret UInt8) 2400) (xSkC : &Arr (Secret UInt8) 32) (qc : &Arr UInt8 1216)
    (replyPkt : &[UInt8]) (ctBuf : &mut Arr UInt8 1088) (qsBuf : &mut Arr UInt8 1120)
    (trBuf : &mut Arr (Secret UInt8) 6144)
    (encOut decOut encLenOut decLenOut : &mut Arr (Secret UInt8) 32)
    (sessionIdOut : &mut Arr UInt8 32) requires
    vc.len ≤ 256 ∧ vs.len ≤ 256 ∧ ic.len + is.len ≤ 2560 ensures
    result = ok () →
      ClientKexFinishRel vc vs ic is expectedHostPk dk xSkC qc ctBuf' qsBuf'
        encOut' decOut' encLenOut' decLenOut' sessionIdOut' : Result Unit Unit := do
  let mut ks : Arr UInt8 51 := .replicate _ 0
  let mut sig64 : Arr UInt8 64 := .replicate _ 0
  try? clientKexParseReply (&expectedHostPk) replyPkt (&mut ks) (&mut qsBuf) (&mut sig64)
  let mut rawK : Arr (Secret UInt8) 32 := .replicate _ 0
  try? clientKexDecaps (&dk) (&xSkC) (&qsBuf) (&mut ctBuf) (&mut rawK)
  let mut hSec : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut hPub : Arr UInt8 32 := .replicate _ 0
  match computeExchangeHash vc vs ic is (&ks[0...<51]) (&qc[0...<1216]) (&qsBuf[0...<1120])
      (&rawK) (&mut trBuf) (&mut hSec) (&mut hPub) with
  | err _ =>
    zeroizeSecret6144 (&mut trBuf)
    zeroizeSecret32 (&mut hSec)
    zeroizeSecret32 (&mut rawK)
    return err ()
  | ok _ =>
    zeroizeSecret6144 (&mut trBuf)
    zeroizeSecret32 (&mut hSec)
    if Ed25519.edVerify (&expectedHostPk) (&hPub[0...<32]) (&sig64) != 1 then
      zeroizeSecret32 (&mut rawK)
      return err ()
    deriveKeyChar (&rawK) (&hPub) 67 (&mut encOut)
    deriveKeyChar (&rawK) (&hPub) 68 (&mut decOut)
    deriveKeyExt (&rawK) (&encOut) (&hPub) (&mut encLenOut)
    deriveKeyExt (&rawK) (&decOut) (&hPub) (&mut decLenOut)
    zeroizeSecret32 (&mut rawK)
    copyArr32 (&hPub) (&mut sessionIdOut)
    return ok ()

mp prove clientKexFinish by
  mp_vcgen
  all_goals try have := replyPkt.bounded
  all_goals try simp only [clientKexFinish.Pre, clientKexParseReply.Pre,
    clientKexDecaps.Pre, computeExchangeHash.Pre, ExchangeTranscriptBounds, Ed25519.edVerify.Pre,
    deriveKeyChar.Pre,
    deriveKeyExt.Pre, copyArr32.Pre, Slice.len, Slice.toList_toVector,
    Nat.zero_add, Nat.sub_zero, eq_self, sizeMax, and_self, ↓reduceIte] at *
  all_goals try (
    have _h1 := congrArg List.length ‹_ = qc.toList›
    simp only [Vector.length_toList] at _h1)
  all_goals try (
    have _h2 := congrArg List.length ‹_ = Vector.toList (_ : Vector UInt8 51)›
    simp only [Vector.length_toList] at _h2)
  all_goals try (unfold clientKexFinish.Post; intro hn; cases hn)
  all_goals try (
    exfalso
    (try clear h_clientKexDecaps); (try clear h_deriveKeyExt); (try clear h_deriveKeyExt_2)
    (try clear h_deriveKeyChar); (try clear h_deriveKeyChar_2); (try clear h_computeExchangeHash)
    (try clear h_edVerify)
    omega)
  all_goals try first
    | exact True.intro
    | (fail_if_success (have _ := h_copyArr32);
       (try clear h_clientKexDecaps); (try clear h_deriveKeyExt); (try clear h_deriveKeyExt_2);
       (try clear h_deriveKeyChar); (try clear h_deriveKeyChar_2); (try clear h_computeExchangeHash);
       (try clear h_edVerify); omega; done)
    | (fail_if_success (have _ := h_copyArr32);
       (try clear h_clientKexDecaps); (try clear h_deriveKeyExt); (try clear h_deriveKeyExt_2);
       (try clear h_deriveKeyChar); (try clear h_deriveKeyChar_2); (try clear h_computeExchangeHash);
       (try clear h_edVerify); simp_all; try omega; done)
  · have ⟨rawK, hcd, hdk1, hdk2, hde1, hde2, hch'⟩ :
        ∃ rawK : Vector UInt8 32,
          clientKexDecaps.Post dk xSkC _ ctBuf _ _ _ rawK ∧
          deriveKeyChar.Post rawK _ 67 _ _ _ ∧
          deriveKeyChar.Post rawK _ 68 _ _ _ ∧
          deriveKeyExt.Post rawK _ _ _ _ _ ∧
          deriveKeyExt.Post rawK _ _ _ _ _ ∧
          computeExchangeHash.Post _ _ _ _ _ _ _ rawK _ _ _ _ _ _ _ :=
      ⟨_, h_clientKexDecaps, h_deriveKeyChar, h_deriveKeyChar_2,
        h_deriveKeyExt, h_deriveKeyExt_2, h_computeExchangeHash⟩
    have ⟨sig64, rEd, hPubS, hPub, hedV, hne, hcp32, hhPubS⟩ :
        ∃ (sig64 : Vector UInt8 64) (rEd : UInt64) (hPubS : Slice UInt8) (hPub : Vector UInt8 32),
          Ed25519.edVerify.Post expectedHostPk hPubS sig64 rEd ∧
          ¬(rEd != 1) = true ∧
          copyArr32.Post hPub sessionIdOut _ _ ∧
          hPubS.toList = hPub.toList :=
      ⟨_, _, _, _, h_edVerify, h_else, h_copyArr32, by assumption⟩
    have hrEd : rEd = 1 := by simpa using hne
    simp only [clientKexParseReply.Post, clientKexDecaps.Post, ClientKexDecapsRel,
      computeExchangeHash.Post, Ed25519.edVerify.Post, deriveKeyChar.Post, deriveKeyExt.Post,
      copyArr32.Post]
      at h_clientKexParseReply hcd hch' hedV hdk1 hdk2 hde1 hde2 h_copyArr32 hcp32
    cases hspec : hybridClientKexDecapsSpec dk.toList _ (xSkC.toList.map UInt8.toNat) with
    | none =>
      have herr := hcd.1 hspec
      have hcontra : ∀ (x : Result Unit Unit), x = err () → x = ok () → False := by
        rintro _ rfl h; cases h
      exact False.elim (hcontra _ herr (by first | rfl | assumption))
    | some spec =>
      rcases hcd.2 spec hspec with ⟨_, hct, hrawK⟩
      have hks := h_clientKexParseReply (by first | rfl | assumption)
      have hch := (hch' (by first | rfl | assumption)).1
      have _hed := hedV.2.mp (congrArg UInt64.toNat hrEd)
      have hrawK' : rawK.toList.map UInt8.toNat = spec.rawK := hrawK
      refine ⟨⟨sig64.toList, by simp, ?_⟩, spec, hspec, hct, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hcp32, ← hhPubS]; exact _hed
      · rw [h_copyArr32, hch, hrawK']
        congr 3
        rw [← hks]; assumption
      · rw [h_copyArr32, ← hrawK']; simpa [sshDeriveKeySpec, List.append_assoc] using hdk1
      · rw [h_copyArr32, ← hrawK']; simpa [sshDeriveKeySpec, List.append_assoc] using hdk2
      · rw [h_copyArr32, ← hrawK']; exact hde1
      · rw [h_copyArr32, ← hrawK']; exact hde2

end Millipede.Examples.Ssh.Crypto

mp unit
