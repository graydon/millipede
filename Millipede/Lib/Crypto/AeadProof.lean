module

public import Millipede.Lib.Crypto.Aead

/-!
# Sealing and opening, end to end

The contracts of `Millipede/Lib/Crypto/Aead.lean` state that `aeadSeal` writes RFC 8439's sealed
message and that `aeadOpen` gives RFC 8439's opening. This module proves, against the functions of
`Millipede/Lib/Crypto/Rfc8439.lean`, that opening a sealed message under the same key, nonce and
additional data gives the plaintext back, and joins that to `aeadSeal`'s contract: the bytes
`aeadSeal` writes open to the plaintext it was given.
-/

@[expose] public section

namespace Millipede.Lib.Crypto.Rfc8439

/-- Opening a sealed message, cut into its ciphertext and its tag, under the same key, nonce and
additional data gives the plaintext: the tag over the ciphertext is the tag sent, and encrypting
twice under the same key stream gives the message. -/
theorem aeadOpen_aeadSeal (key nonce aad pt : List Nat) (hk : key.length = 32)
    (hn : nonce.length = 12) :
    aeadOpen key nonce aad ((aeadSeal key nonce aad pt).take pt.length)
        ((aeadSeal key nonce aad pt).drop pt.length) =
      some pt := by
  have hkw : (leWords key).length = 8 := by rw [length_leWords, hk]
  have hnw : (leWords nonce).length = 3 := by rw [length_leWords, hn]
  have hlen : (encrypt key 1 nonce pt).length = pt.length :=
    length_encryptWords (leWords key) 1 (leWords nonce) pt hkw hnw
  simp only [aeadSeal]
  rw [List.take_left' hlen, List.drop_left' hlen, aeadOpen, ite_eq_left rfl, encrypt, encrypt,
    encryptWords_encryptWords (leWords key) 1 (leWords nonce) pt hkw hnw]

/-- Opening succeeds with `some pt` iff `received` matches the Poly1305 tag over `aad` and `ct`
and `pt` is the ChaCha20 decryption of `ct`. -/
theorem aeadOpen_some_iff (key nonce aad ct received pt : List Nat) :
    aeadOpen key nonce aad ct received = some pt ↔
      tag key nonce aad ct = received ∧ pt = encrypt key 1 nonce ct := by
  unfold aeadOpen
  split <;> simp_all [eq_comm]

end Millipede.Lib.Crypto.Rfc8439

namespace Millipede.Lib.Crypto.Aead

open Millipede Millipede.Lib

/-- Valid input bounds for `aeadOpen`: additional data and ciphertext fit within `maxLen`, the
output buffer holds the ciphertext, and the tag is 16 bytes. This is proof-only evidence. -/
structure OpenBounds (aad ct received out : Slice UInt8) : Prop where
  /-- Additional data fits within `maxLen`. -/
  aadLe : aad.len ≤ maxLen
  /-- Ciphertext fits within `maxLen`. -/
  ctLe : ct.len ≤ maxLen
  /-- Output buffer is at least as long as the ciphertext. -/
  ctOutLe : ct.len ≤ out.len
  /-- Received tag is 16 bytes. -/
  recvLen : received.len = tagLen

/-- Key and nonce material passed to `aeadSeal` or `aeadOpen`. This is data. -/
structure AeadKeyNonce where
  /-- 256-bit ChaCha20-Poly1305 key as eight 4-byte little-endian words. -/
  key : Vector LE4 8
  /-- 96-bit nonce as three 4-byte little-endian words. -/
  nonce : Vector LE4 3

/-- What `aeadSeal` writes opens to its plaintext: when it gives `ok n`, the first `pt.len` bytes
of `out` are a ciphertext and the next 16 its tag, and RFC 8439's opening of them under the same
key, nonce and additional data is the plaintext. -/
theorem aeadSeal_opens {key : Vector LE4 8} {nonce : Vector LE4 3} {aad pt out : Slice UInt8}
    {out' : Vector UInt8 out.toList.length} {n : Nat}
    (h : aeadSeal.Post key nonce aad pt out (ok n) out') :
    Rfc8439.aeadOpen (Rfc8439.fieldBytes key) (Rfc8439.fieldBytes nonce)
        (aad.toList.map UInt8.toNat) ((out'.toList.map UInt8.toNat).take pt.len)
        (((out'.toList.map UInt8.toNat).take n).drop pt.len) =
      some (pt.toList.map UInt8.toNat) := by
  obtain ⟨hn, hs⟩ := h n rfl
  have e :
    (out'.toList.map UInt8.toNat).take pt.len =
      ((out'.toList.map UInt8.toNat).take n).take pt.len := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  rw [e, hs]
  have hopen :=
    Rfc8439.aeadOpen_aeadSeal (Rfc8439.fieldBytes key) (Rfc8439.fieldBytes nonce)
      (aad.toList.map UInt8.toNat) (pt.toList.map UInt8.toNat) (by simp) (by simp)
  simpa using hopen

/-- `aeadOpen` succeeds with `ok n` iff `n = ct.len`, `received` matches the RFC 8439 Poly1305
tag, and the first `n` bytes of `out'` equal the ChaCha20 decryption of `ct` on valid inputs. -/
theorem aeadOpen_some_iff {kn : AeadKeyNonce} {aad ct received out : Slice UInt8}
    {res : Result Unit usize} {out' : Vector UInt8 out.toList.length}
    (hpost : aeadOpen.Post kn.key kn.nonce aad ct received out res out')
    (hbounds : OpenBounds aad ct received out) :
    (∃ n, res = ok n) ↔
      Rfc8439.tag (Rfc8439.fieldBytes kn.key) (Rfc8439.fieldBytes kn.nonce)
            (aad.toList.map UInt8.toNat) (ct.toList.map UInt8.toNat) =
          received.toList.map UInt8.toNat ∧
        (∀ n,
          res = ok n →
            n = ct.len ∧
              (out'.toList.map UInt8.toNat).take n =
                Rfc8439.encrypt (Rfc8439.fieldBytes kn.key) 1 (Rfc8439.fieldBytes kn.nonce)
                  (ct.toList.map UInt8.toNat)) := by
  rcases hpost with ⟨⟨h_ok, h_err⟩, _⟩
  constructor
  · rintro ⟨n, rfl⟩
    obtain ⟨hn, hopen⟩ := h_ok n rfl
    rw [Rfc8439.aeadOpen_some_iff] at hopen
    refine ⟨hopen.1, fun m hm => ?_⟩
    cases hm
    exact ⟨hn, hopen.2⟩
  · rintro ⟨htag, _⟩
    cases res with
    | ok n => exact ⟨n, rfl⟩
    | err e =>
      exfalso
      cases e
      have haad := hbounds.aadLe
      have hct := hbounds.ctLe
      have hout := hbounds.ctOutLe
      have hrecv := hbounds.recvLen
      rcases h_err rfl with h1 | h2 | h3 | h4 | h5
      · unfold maxLen at *
        omega
      · unfold maxLen at *
        omega
      · omega
      · unfold tagLen at hrecv
        omega
      · simp [Rfc8439.aeadOpen, htag] at h5

/-- When `aeadOpen` fails with `err ()`, `out'` equals `out.toVector`. -/
theorem aeadOpen_err_unmodified {key : Vector LE4 8} {nonce : Vector LE4 3}
    {aad ct received out : Slice UInt8} {out' : Vector UInt8 out.toList.length}
    (hpost : aeadOpen.Post key nonce aad ct received out (err ()) out') : out' = out.toVector :=
  hpost.2 () rfl

/-- On any Poly1305 tag mismatch, `aeadOpen` fails and leaves `out` completely unmodified. -/
theorem aeadOpen_tag_mismatch_unmodified {kn : AeadKeyNonce} {aad ct received out : Slice UInt8}
    {res : Result Unit usize} {out' : Vector UInt8 out.toList.length}
    (hpost : aeadOpen.Post kn.key kn.nonce aad ct received out res out')
    (hmismatch :
      Rfc8439.tag (Rfc8439.fieldBytes kn.key) (Rfc8439.fieldBytes kn.nonce)
          (aad.toList.map UInt8.toNat) (ct.toList.map UInt8.toNat) ≠
        received.toList.map UInt8.toNat) :
    res = err () ∧ out' = out.toVector := by
  cases res with
  | err e =>
    cases e
    exact ⟨rfl, hpost.2 () rfl⟩
  | ok n =>
    exfalso
    have hopen := (hpost.1.1 n rfl).2
    rw [Rfc8439.aeadOpen_some_iff] at hopen
    exact hmismatch hopen.1

end Millipede.Lib.Crypto.Aead
