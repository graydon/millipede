module

public import Millipede.Examples.Wg.WgHandshake

/-!
# The responder's half of WireGuard's handshake

This module takes an initiation, the first message of WireGuard's handshake, and writes the
response, the second, for the peer that answers, in constant-time mode, with the functions of
`Examples/Wg/WgNoise.lean` and `Examples/Wg/WgHandshake.lean`. `consumeInit` opens the initiation's
sealed static key and timestamp and keeps what the response needs in an `Init`, and `respond`
writes the response of 92 bytes and derives the keys of the transport. The responder receives with
the first key the last step of the handshake derives and sends with the second, the reverse of the
initiator. `stampAfter` compares two TAI64N timestamps, because a responder accepts an initiation
only when its timestamp is later than that of the last one it accepted from the same peer, which
refuses a replayed initiation.

The static key and the timestamp leave the AEAD as secret bytes, and `openReleased` releases them,
since they are the initiator's public key and a time it chose. `sealEmpty` releases the transcript
hash after the pre-shared key's output is mixed into it, which is the additional data of the
response's empty sealed message, as `openEmpty` does for the initiator. The chaining key reaches
the `Init` through `storeKey`.

Nothing here is proved: the run of `wg` against boringtun as its responder tests it.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib Millipede.Examples.Aead Millipede.Examples.Blake2s
  Millipede.Examples.X25519 Millipede.Examples.Ct

/-- What a responder keeps of an initiation it has opened, for its response. This is data. -/
public structure Init where
  /-- the initiator's static public key -/
  peer : Arr UInt8 32
  /-- the initiator's TAI64N timestamp -/
  stamp : Arr UInt8 12
  /-- the chaining key after the initiation -/
  ck : Arr (Secret UInt8) 32
  /-- the transcript hash after the initiation -/
  h : Arr UInt8 32
  /-- the initiator's ephemeral public key -/
  epub : Arr UInt8 32
  /-- the initiator's index, which the response carries back -/
  sender : UInt64
  deriving Data

/-! ## Taking the initiation -/

-- Open the first `n` bytes sealed at the front of `sealed`, with their tag after them, under `k`
-- with the additional data `h`, into `out`, released: false, with `out` as it was, when the tag
-- does not hold. The bytes are the initiator's static public key or its timestamp, and they are
-- opened into a local array, which only a function that releases may lend.
set_option mp.autoProve false in
mp def openReleased (k : &Arr (Secret UInt8) 32) (h : &Arr UInt8 32) (sealed : &[UInt8])
    (n : usize) (out : &mut Arr UInt8 32) requires n ≤ 32 : Bool := do
  if sealed.len != n + 16 then
    return false
  let mut plain : Arr (Secret UInt8) 32 := .replicate _ 0
  if !openMsg (&k) 0 (&h[0...<32]) (&sealed[0...<n]) (&sealed[n...<n + 16])
      (&mut plain[0...<n]) then
    return false
  for i in 0...<32 do
    if i < n then
      out[i] := declassify plain[i]
  return true

mp prove openReleased by
  mp_vcgen
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    try have := sealed.bounded
    (try simp only [openReleased.Pre, openReleased.Post, openMsg.Pre, Slice.toList_ofVector,
      Slice.toList_toVector, Vector.length_toList, bne_iff_ne, Nat.add_zero, Nat.zero_add,
      Nat.sub_zero, and_self, ite_true, Nat.not_le, Scalar.toNat_usize, Scalar.bound_usize,
      sizeMax] at *)
    first | done | exact True.intro | omega | grind

-- The start of an initiation `msg` to the responder whose public key is `pub`: the initiator's
-- ephemeral key into `epub`, and the chaining key and hash after it into `ck` and `h`.
set_option mp.autoProve false in
mp def initStart (pub : &Arr UInt8 32) (msg : &[UInt8]) (epub : &mut Arr UInt8 32)
    (ck : &mut Arr UInt8 32) (h : &mut Arr UInt8 32) requires msg.len = 148 : Unit := do
  let mut start : Arr UInt8 32 := .replicate _ 0
  chainStart (&pub) (&mut start) (&mut h)
  for i in 0...<32 do
    epub[i] := msg[8 + i]
  kdf1 (&start) (&epub[0...<32]) (&mut ck)
  Blake2s.mixHash (&mut h) (&epub[0...<32])

mp prove initStart by
  mp_vcgen
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    (try simp only [initStart.Pre, initStart.Post, chainStart.Pre, kdf1.Pre, Blake2s.mixHash.Pre,
      Nat.zero_add, Nat.sub_zero, and_self, ite_true, Nat.not_le,
      Scalar.toNat_usize, sizeMax] at *)
    first | done | exact True.intro | omega | grind

-- Open the static key and the timestamp of the initiation `msg` with the responder's private key
-- `priv`, from the chaining key `ck` and the hash `h` after its ephemeral key `epub`, into `peer`
-- and `stamp`, and keep the chaining key and the hash after them: false when a shared secret is
-- zero or a tag does not hold.
set_option mp.autoProve false in
mp def initOpen (priv : &Arr (Secret UInt8) 32) (msg : &[UInt8]) (epub : &Arr UInt8 32)
    (ck : &mut Arr (Secret UInt8) 32) (h : &mut Arr UInt8 32) (peer : &mut Arr UInt8 32)
    (stamp : &mut Arr UInt8 32) requires msg.len = 148 : Bool := do
  let mut k : Arr (Secret UInt8) 32 := .replicate _ 0
  if !mixDh (&mut ck) (&mut k) (&priv) (&epub) then
    return false
  if !openReleased (&k) (&h) (&msg[40...<88]) 32 (&mut peer) then
    return false
  Blake2s.mixHash (&mut h) (&msg[40...<88])
  if !mixDh (&mut ck) (&mut k) (&priv) (&peer) then
    return false
  if !openReleased (&k) (&h) (&msg[88...<116]) 12 (&mut stamp) then
    return false
  Blake2s.mixHash (&mut h) (&msg[88...<116])
  return true

mp prove initOpen by
  mp_vcgen
  all_goals
    (try simp only [initOpen.Pre, initOpen.Post, mixDh.Pre, openReleased.Pre, Blake2s.mixHash.Pre,
      Slice.toList_toVector, Nat.zero_add, sizeMax] at *)
    first | done | exact True.intro | omega | grind

-- Open the initiation `msg` of 148 bytes, whose MACs are already checked, to the responder whose
-- private and public keys are `priv` and `pub`, and keep what the response needs in `init`: false
-- when its length is wrong, a shared secret is zero or a tag does not hold.
set_option mp.autoProve false in
public mp def consumeInit (priv : &Arr (Secret UInt8) 32) (pub : &Arr UInt8 32) (msg : &[UInt8])
    (init : &mut Init) : Bool := do
  if msg.len != initiationLen then
    return false
  let mut ck0 : Arr UInt8 32 := .replicate _ 0
  initStart (&pub) msg (&mut init.epub) (&mut ck0) (&mut init.h)
  let mut ck : Arr (Secret UInt8) 32 := ck0
  let mut stamp : Arr UInt8 32 := .replicate _ 0
  if !initOpen (&priv) msg (&init.epub) (&mut ck) (&mut init.h) (&mut init.peer) (&mut stamp) then
    return false
  for i in 0...<12 do
    init.stamp[i] := stamp[i]
  init.ck := ck
  init.sender := msg[4].toUInt64 ||| (msg[5].toUInt64 <<< 8) ||| (msg[6].toUInt64 <<< 16) |||
    (msg[7].toUInt64 <<< 24)
  return true

mp prove consumeInit by
  mp_vcgen
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    try have := msg.bounded
    (try simp only [consumeInit.Pre, consumeInit.Post, initStart.Pre, initOpen.Pre,
      bne_iff_ne, Nat.not_le, UInt64.reduceToNat, Scalar.toNat_u64,
      Scalar.toNat_usize, sizeMax] at *)
    first | done | exact True.intro | omega | grind

/-- `a` is strictly later than `b` in 12-byte big-endian (TAI64N) order. -/
@[expose] public def stampAfterSpec (a b : List UInt8) : Prop :=
  ∃ i < 12, (∀ j < i, a[j]! = b[j]!) ∧ b[i]! < a[i]!

/-- `stampAfterSpec` is irreflexive. -/
public theorem stampAfterSpec_irrefl (a : List UInt8) : ¬ stampAfterSpec a a := by
  rintro ⟨i, -, -, hlt⟩
  exact Nat.lt_irrefl _ hlt

/-- `stampAfterSpec` is transitive. -/
public theorem stampAfterSpec_trans {a b c : List UInt8}
    (hab : stampAfterSpec b a) (hbc : stampAfterSpec c b) : stampAfterSpec c a := by
  rcases hab with ⟨i, hi, heq1, hlt1⟩
  rcases hbc with ⟨k, hk, heq2, hlt2⟩
  by_cases hik : i < k
  · refine ⟨i, hi, fun j hj => (heq2 j (Nat.lt_trans hj hik)).trans (heq1 j hj), ?_⟩
    rw [heq2 i hik]; exact hlt1
  · by_cases hki : k < i
    · refine ⟨k, hk, fun j hj => (heq2 j hj).trans (heq1 j (Nat.lt_trans hj hki)), ?_⟩
      rw [← heq1 k hki]; exact hlt2
    · have : i = k := Nat.le_antisymm (Nat.not_lt.mp hki) (Nat.not_lt.mp hik)
      subst this
      exact ⟨i, hi, fun j hj => (heq2 j hj).trans (heq1 j hj), Nat.lt_trans hlt1 hlt2⟩

-- Whether the timestamp `a` is later than `b`: the first byte in which they differ is larger in
-- `a`, both being big-endian.
set_option mp.autoProve false in
public mp def stampAfter (a b : &Arr UInt8 12) : Bool := do
  let mut decided := false
  let mut later := false
  for i in 0...<12 do
    if !decided && a[i] != b[i] then
      decided := true
      later := a[i] > b[i]
  return later

mp prove stampAfter by
  mp_vcgen
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    (try simp only [stampAfter.Pre, stampAfter.Post, Nat.not_le, Scalar.toNat_usize] at *)
    first | done | exact True.intro | omega

/-! ## Writing the response -/

-- The empty message of the response under `k`, sealed into `tag` with the additional data that is
-- the hash `h` with `τ` mixed into it: false when it does not fit. The hash is released, since the
-- initiator computes it from the same values and it is only additional data.
set_option mp.autoProve false in
mp def sealEmpty (h : &Arr UInt8 32) (tau : &Arr (Secret UInt8) 32) (k : &Arr (Secret UInt8) 32)
    (tag : &mut [UInt8]) : Bool := do
  let mut mixed : Arr (Secret UInt8) 32 := .replicate _ 0
  for i in 0...<32 do
    mixed[i] := h[i]
  Blake2s.mixHash (&mut mixed) (&tau[0...<32])
  let mut aad : Arr UInt8 32 := .replicate _ 0
  for i in 0...<32 do
    aad[i] := declassify mixed[i]
  let none : Arr UInt8 1 := #v[0]
  return sealMsg (&k) 0 (&aad[0...<32]) (&none[0...<0]) tag

mp prove sealEmpty by
  mp_vcgen
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    try have := tag.bounded
    (try simp only [sealEmpty.Pre, sealEmpty.Post, Blake2s.mixHash.Pre, sealMsg.Pre,
      Slice.toList_ofVector, Slice.toList_toVector, Vector.length_toList,
      Nat.add_zero, Nat.zero_add, Nat.sub_zero, and_self, ite_true,
      Nat.not_le, Scalar.toNat_usize, sizeMax] at *)
    first | done | exact True.intro | omega | grind

-- The head of the response to `init` in `msg`: its type, the responder's index `index`, the
-- initiator's index and the public key of the ephemeral private key `eph`, with the hash and the
-- chaining key after the public key into `h` and `ck`.
set_option mp.autoProve false in
mp def respHead (eph : &Arr (Secret UInt8) 32) (init : &Init) (index : UInt64)
    (msg : &mut Arr UInt8 256) (h : &mut Arr UInt8 32) (ck : &mut Arr (Secret UInt8) 32) :
    Unit := do
  let mut epub : Arr UInt8 32 := .replicate _ 0
  publicKey (&eph) (&mut epub)
  msg[0] := 2
  msg[1] := 0
  msg[2] := 0
  msg[3] := 0
  putLE4 (&mut msg) 4 index
  putLE4 (&mut msg) 8 init.sender
  for i in 0...<32 do
    msg[12 + i] := epub[i]
  h := init.h
  Blake2s.mixHash (&mut h) (&epub[0...<32])
  let start : Arr (Secret UInt8) 32 := init.ck
  kdf1 (&start) (&epub[0...<32]) (&mut ck)

mp prove respHead by
  mp_vcgen
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    (try simp only [respHead.Pre, respHead.Post, publicKey.Pre, putLE4.Pre, Blake2s.mixHash.Pre,
      kdf1.Pre, Nat.zero_add, Nat.sub_zero, and_self, ite_true,
      Nat.not_le, Scalar.toNat_usize, sizeMax] at *)
    first | done | exact True.intro | omega | grind

-- Mix the two shared secrets of `eph` with the initiator's ephemeral and static keys, and the
-- pre-shared key `psk`, into the chaining key `ck`, and seal the empty message into bytes 44 to 60
-- of `msg` with the hash `h`: false when a shared secret is zero.
set_option mp.autoProve false in
mp def respMix (eph psk : &Arr (Secret UInt8) 32) (init : &Init) (h : &Arr UInt8 32)
    (msg : &mut Arr UInt8 256) (ck : &mut Arr (Secret UInt8) 32) : Bool := do
  if !mixDh1 (&mut ck) (&eph) (&init.epub) then
    return false
  if !mixDh1 (&mut ck) (&eph) (&init.peer) then
    return false
  let mut tau : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut k : Arr (Secret UInt8) 32 := .replicate _ 0
  let last : Arr (Secret UInt8) 32 := ck
  kdf3 (&last) (&psk[0...<32]) (&mut ck) (&mut tau) (&mut k)
  return sealEmpty (&h) (&tau) (&k) (&mut msg[44...<60])

mp prove respMix by
  mp_vcgen
  all_goals
    (try simp only [respMix.Pre, respMix.Post, mixDh1.Pre, kdf3.Pre, sealEmpty.Pre,
      Slice.toList_ofVector, Vector.length_toList, Nat.zero_add, Nat.sub_zero,
      and_self, ite_true, sizeMax] at *)
    first | done | exact True.intro | omega | grind

-- Write the response to `init` of 92 bytes into `msg`, with the responder's index `index`, its
-- ephemeral private key `eph` and the pre-shared key `psk`, and derive the keys of the transport,
-- `send` and `recv`, which are the initiator's receiving and sending keys: false when a shared
-- secret is zero. The response's second MAC is zero.
set_option mp.autoProve false in
public mp def respond (psk eph : &Arr (Secret UInt8) 32) (init : &Init) (index : UInt64)
    (msg : &mut Arr UInt8 256) (send recv : &mut Arr (Secret UInt8) 32) : Bool := do
  let mut h : Arr UInt8 32 := .replicate _ 0
  let mut ck : Arr (Secret UInt8) 32 := .replicate _ 0
  respHead (&eph) (&init) index (&mut msg) (&mut h) (&mut ck)
  if !respMix (&eph) (&psk) (&init) (&h) (&mut msg) (&mut ck) then
    return false
  let mut m : Arr UInt8 16 := .replicate _ 0
  mac1 (&init.peer) (&msg[0...<60]) (&mut m)
  for i in 0...<16 do
    msg[60 + i] := m[i]
    msg[76 + i] := 0
  let none : Arr UInt8 1 := #v[0]
  let mut t1 : Arr (Secret UInt8) 32 := .replicate _ 0
  let mut t2 : Arr (Secret UInt8) 32 := .replicate _ 0
  kdf2 (&ck) (&none[0...<0]) (&mut t1) (&mut t2)
  recv := t1
  send := t2
  return true

mp prove respond by
  mp_vcgen
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    (try simp only [respond.Pre, respond.Post, respHead.Pre, respMix.Pre, mac1.Pre, kdf2.Pre,
      Nat.zero_add, Nat.sub_zero, Nat.not_le, Scalar.toNat_usize, sizeMax] at *)
    first | done | exact True.intro | omega | grind

end Millipede.Examples.Wg

mp unit
