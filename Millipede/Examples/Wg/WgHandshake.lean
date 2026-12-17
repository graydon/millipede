module

public import Millipede.Examples.Wg.WgNoise

/-!
# The two messages of WireGuard's handshake

This module writes the initiation, the first message of WireGuard's handshake, and checks the
response, the second, for the peer that starts the handshake, in constant-time mode, with the
functions of `Examples/Wg/WgNoise.lean`. The initiation is 148 bytes: its type 1, the sender's
index,
the ephemeral public key, the static public key and a TAI64N timestamp each sealed under a key
that the chaining key gives, and two MACs, of which only the first is computed and the second is
zero. The response is 92 bytes, and `consume` checks its first MAC and its empty sealed message
and derives the keys of the transport from it.

A response that fails a check leaves the state of the handshake as it was, because `consume`
works on copies of the chaining key and the hash, so the peer goes on waiting for the true one.
-/

set_option experimental.vcgen true
set_option mp.constantTime true
set_option mp.autoProve false

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib Millipede.Examples.Aead Millipede.Examples.Blake2s
  Millipede.Examples.X25519 Millipede.Examples.Ct

-- Slice-borrowing length identities for arrays and slices.
private theorem slice_vec_eq {α : Type} {m lo n : Nat} {x : List α} {v : Vector α m} :
    (if lo = 0 ∧ n = m then x = v.toList else x = List.take n (List.drop lo v.toList)) ↔
    x = List.take n (List.drop lo v.toList) := by
  by_cases h : lo = 0 ∧ n = m
  · have hlen : List.take m v.toList = v.toList := List.take_of_length_le (by simp)
    simp [h, hlen]
  · simp [h]

private theorem slice_vec_zero {α : Type} {m n : Nat} {x : List α} {v : Vector α m} :
    (if n = m then x = v.toList else x = List.take n v.toList) ↔
    x = List.take n v.toList := by
  by_cases h : n = m
  · have hlen : List.take m v.toList = v.toList := List.take_of_length_le (by simp)
    simp [h, hlen]
  · simp [h]

private theorem slice_list_eq {α : Type} {x v : List α} {k n : Nat} :
    (if k = 0 ∧ n = v.length then x = v else x = List.take n (List.drop k v)) ↔
    x = List.take n (List.drop k v) := by
  by_cases h : k = 0 ∧ n = v.length
  · simp [h]
  · simp [h]

private theorem slice_list_zero {α : Type} {x v : List α} {n : Nat} :
    (if n = v.length then x = v else x = List.take n v) ↔
    x = List.take n v := by
  by_cases h : n = v.length
  · simp [h]
  · simp [h]

-- The four little-endian bytes of the low 32 bits of `v` at `pos` in `msg`.
public mp def putLE4 (msg : &mut Arr UInt8 256) (pos : usize) (v : UInt64) requires pos + 4 ≤ 256 :
    Unit := do
  msg[pos] := lowByte v
  msg[pos + 1] := lowByte (v >>> 8)
  msg[pos + 2] := lowByte (v >>> 16)
  msg[pos + 3] := lowByte (v >>> 24)

mp prove putLE4 by
  mp_vcgen
  all_goals
    (try simp only [putLE4.Pre, putLE4.Post, lowByte.Pre, UInt64.reduceToNat,
      Scalar.toNat_u64, Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *)
    first | done | exact True.intro | omega

-- The start of the initiation: its type, the sender's index `sender` and the public key of the
-- ephemeral private key `eph` in `msg`, and the chaining key `ck` and hash `h` after them, which
-- are still public.
mp def initHead (peer : &Arr UInt8 32) (eph : &Arr (Secret UInt8) 32) (sender : UInt64)
    (msg : &mut Arr UInt8 256) (ck : &mut Arr UInt8 32) (h : &mut Arr UInt8 32) : Unit := do
  let mut start : Arr UInt8 32 := .replicate _ 0
  chainStart (&peer) (&mut start) (&mut h)
  let mut epub : Arr UInt8 32 := .replicate _ 0
  publicKey (&eph) (&mut epub)
  msg[0] := 1
  msg[1] := 0
  msg[2] := 0
  msg[3] := 0
  putLE4 (&mut msg) 4 sender
  for i in 0...<32 do
    msg[8 + i] := epub[i]
  kdf1 (&start) (&epub[0...<32]) (&mut ck)
  Blake2s.mixHash (&mut h) (&epub[0...<32])

mp prove initHead by
  mp_vcgen
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    (try simp_all only [initHead.Pre, initHead.Post, chainStart.Pre, publicKey.Pre, putLE4.Pre,
      kdf1.Pre, Blake2s.mixHash.Pre, Slice.len, Vector.length_toList,
      Nat.zero_add, Nat.sub_zero, and_self, true_and, and_true, ite_true,
      Nat.not_le, Scalar.toNat_usize, Scalar.bound_usize, sizeMax])
    first | done | exact True.intro | decide | omega

-- Mix `dhPriv` and `peer` into `ck` and `k`, seal `plain` into `out[lo...<hi]` and mix into `h`.
mp def sealPart (dhPriv : &Arr (Secret UInt8) 32) (peer : &Arr UInt8 32) (plain : &[UInt8])
    (out : &mut Arr UInt8 256) (lo hi : usize)
    (ck : &mut Arr (Secret UInt8) 32) (h : &mut Arr UInt8 32)
    (k : &mut Arr (Secret UInt8) 32)
    requires lo ≤ hi ∧ hi ≤ 256 ∧ plain.len + 16 = hi - lo : Bool := do
  if !mixDh (&mut ck) (&mut k) (&dhPriv) (&peer) then
    return false
  if !sealMsg (&k) 0 (&h[0...<32]) plain (&mut out[lo...<hi]) then
    return false
  Blake2s.mixHash (&mut h) (&out[lo...<hi])
  return true

mp prove sealPart by
  mp_vcgen
  all_goals first
    | done | exact True.intro | omega
    | ((try simp only [sealPart.Pre, Blake2s.mixHash.Pre,
        Slice.toList_ofVector, Slice.toList_toVector, Slice.len, Vector.length_toList,
        Nat.zero_add, Nat.sub_zero, slice_vec_eq,
        List.drop_zero, and_self, ite_true, sizeMax] at *)
       first | done | exact True.intro | decide | omega |
         (simp_all only [List.length_take, List.length_drop, Vector.length_toList];
           first | done | omega))

-- Write the initiation of 148 bytes into `msg` with the sender's index `sender`, the ephemeral
-- private key `eph`, the static private key `priv` and the TAI64N timestamp `ts`, and keep the
-- chaining key in `ckOut` and the hash in `h` for the response. False when a shared secret is
-- zero.
public mp def initiation (keys : &Statics) (priv eph : &Arr (Secret UInt8) 32) (sender : UInt64)
    (ts : &Arr UInt8 12) (ckOut : &mut Arr UInt8 32) (h : &mut Arr UInt8 32)
    (msg : &mut Arr UInt8 256) : Bool := do
  let mut ck0 : Arr UInt8 32 := .replicate _ 0
  initHead (&keys.peer) (&eph) sender (&mut msg) (&mut ck0) (&mut h)
  let mut ck : Arr (Secret UInt8) 32 := .replicate _ 0
  for i in 0...<32 do
    ck[i] := ck0[i]
  let mut k : Arr (Secret UInt8) 32 := .replicate _ 0
  if !sealPart (&eph) (&keys.peer) (&keys.pub[0...<32]) (&mut msg) 40 88
      (&mut ck) (&mut h) (&mut k) then
    return false
  if !sealPart (&priv) (&keys.peer) (&ts[0...<12]) (&mut msg) 88 116
      (&mut ck) (&mut h) (&mut k) then
    return false
  storeKey (&ck) (&mut ckOut)
  let mut m : Arr UInt8 16 := .replicate _ 0
  mac1 (&keys.peer) (&msg[0...<116]) (&mut m)
  for i in 0...<16 do
    msg[116 + i] := m[i]
    msg[132 + i] := 0
  return true

mp prove initiation by
  mp_vcgen
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals first
    | done | exact True.intro | omega
    | ((try simp only [initiation.Pre, sealPart.Pre, mac1.Pre,
        Slice.len, Nat.zero_add, Nat.sub_zero,
        slice_vec_zero, List.drop_zero, true_and, ite_true,
        Nat.not_le, Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *)
       first | done | exact True.intro | decide | omega |
         (simp_all only [List.length_take, Vector.length_toList];
           first | done | decide | omega))

-- Open the empty message `tag` of the response under `k` with the additional data that is the
-- hash `h` with `τ` mixed into it: whether its tag holds. The hash is released, since the
-- responder computes it from the same values and it is only additional data, and the empty
-- plaintext is written into a slice of a local array, which only a function that releases may lend.
public mp def openEmpty (h : &Arr UInt8 32) (tau : &Arr (Secret UInt8) 32)
    (k : &Arr (Secret UInt8) 32) (tag : &[UInt8]) : Bool := do
  let mut mixed : Arr (Secret UInt8) 32 := .replicate _ 0
  for i in 0...<32 do
    mixed[i] := h[i]
  Blake2s.mixHash (&mut mixed) (&tau[0...<32])
  let mut aad : Arr UInt8 32 := .replicate _ 0
  for i in 0...<32 do
    aad[i] := declassify mixed[i]
  let mut none : Arr (Secret UInt8) 1 := #v[0]
  openMsg (&k) 0 (&aad[0...<32]) (&tag[0...<0]) tag (&mut none[0...<0])

mp prove openEmpty by
  mp_vcgen
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals first
    | done | exact True.intro | omega
    | (try have := tag.bounded
       (try simp only [openEmpty.Pre, Blake2s.mixHash.Pre,
         Slice.toList_ofVector, Slice.toList_toVector, Slice.len, Vector.length_toList,
         Nat.add_zero, Nat.zero_add, Nat.sub_zero,
         slice_vec_zero, slice_list_zero, List.drop_zero,
         true_and, and_self, ite_true, Nat.not_le, Scalar.toNat_usize, sizeMax] at *)
       first | done | exact True.intro | decide | omega |
         (simp_all only [List.length_take, Vector.length_toList, true_and];
           first | done | omega))

-- Mix the shared secret of `priv` and `pub` into the chaining key `ck`: false, with `ck` as it
-- was, when it is zero.
public mp def mixDh1 (ck : &mut Arr (Secret UInt8) 32) (priv : &Arr (Secret UInt8) 32)
    (pub : &Arr UInt8 32) : Bool := do
  let mut dh : Arr (Secret UInt8) 32 := .replicate _ 0
  x25519 (&mut dh) (&priv) (&pub)
  if isZero (&dh) then
    return false
  let prev : Arr (Secret UInt8) 32 := ck
  kdf1 (&prev) (&dh[0...<32]) (&mut ck)
  return true

mp prove mixDh1 by
  mp_vcgen
  all_goals
    (try simp_all only [mixDh1.Pre, mixDh1.Post, x25519.Pre, isZero.Pre, kdf1.Pre, Slice.len,
      Vector.length_toList, Nat.zero_add, Nat.sub_zero, and_self, true_and, ite_true, sizeMax])
    first | done | exact True.intro | decide | omega

-- Check the response `resp` of 92 bytes to the initiation that left the chaining key `ck0` and the
-- hash `h0`, made with the static private key `priv` and the ephemeral private key `eph`, with
-- the pre-shared key `psk`, and keep the keys of the transport in `send` and `recv`: false, with
-- both as they were, when its MAC, a shared secret or its empty sealed message is wrong.
public mp def consume (keys : &Statics) (priv psk eph ck0 : &Arr (Secret UInt8) 32)
    (h0 : &Arr UInt8 32) (resp : &[UInt8]) (send recv : &mut Arr UInt8 32) : Bool := do
  if resp.len != responseLen then
    return false
  let mut mac : Arr UInt8 16 := .replicate _ 0
  mac1 (&keys.pub) (&resp[0...<60]) (&mut mac)
  let mut same := true
  for i in 0...<16 do
    if mac[i] != resp[60 + i] then
      same := false
  if !same then
    return false
  let mut epr : Arr UInt8 32 := .replicate _ 0
  for i in 0...<32 do
    epr[i] := resp[12 + i]
  let mut h : Arr UInt8 32 := h0
  Blake2s.mixHash (&mut h) (&epr[0...<32])
  let mut ck : Arr (Secret UInt8) 32 := ck0
  kdf1 (&ck0) (&epr[0...<32]) (&mut ck)
  if !mixDh1 (&mut ck) (&eph) (&epr) then
    return false
  if !mixDh1 (&mut ck) (&priv) (&epr) then
    return false
  let mut tau : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut k : Arr (Secret UInt8) 32 := .replicate _ 0
  let last : Arr (Secret UInt8) 32 := ck
  kdf3 (&last) (&psk[0...<32]) (&mut ck) (&mut tau) (&mut k)
  if !openEmpty (&h) (&tau) (&k) (&resp[44...<60]) then
    return false
  let none : Arr UInt8 1 := #v[0]
  let mut ks : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut kr : Arr (Secret UInt8) 32 := .replicate _ 0
  kdf2 (&ck) (&none[0...<0]) (&mut ks) (&mut kr)
  storeKey (&ks) (&mut send)
  storeKey (&kr) (&mut recv)
  return true

mp prove consume by
  mp_vcgen
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals first
    | done | exact True.intro | omega
    | (try have := resp.bounded
       (try simp only [consume.Pre, mac1.Pre, Blake2s.mixHash.Pre, kdf1.Pre,
         kdf3.Pre, kdf2.Pre, Slice.len, Slice.toList_toVector,
         bne_iff_ne, ne_eq, Decidable.not_not, Nat.add_zero, Nat.zero_add, Nat.sub_zero,
         slice_vec_zero, slice_list_eq, slice_list_zero, List.drop_zero,
         true_and, and_self, ite_true, Nat.not_le, Scalar.toNat_usize, Scalar.bound_usize,
         sizeMax] at *)
       first | done | exact True.intro | decide | omega |
         (simp_all only [List.length_take, Vector.length_toList, true_and];
           first | done | omega))

end Millipede.Examples.Wg

mp unit
