module

public import Millipede.Examples.WgNoise
public import Millipede.Examples.WgProto

/-!
# WireGuard's transport messages

This module seals and opens the transport messages of WireGuard, in constant-time mode. A
transport message is its type 4, three zero bytes, the receiver's index of four bytes, a counter
of eight bytes, both little-endian, and the packet sealed under the key of its direction with the
counter as its nonce and no additional data. `sealData` writes one, and `openData` opens one and
compares its packet with the one the peer expects back, releasing only the outcome.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib Millipede.Examples.Aead Millipede.Examples.Ct

/-- A byte whose number is `x` modulo 256 is the byte of `x`. -/
theorem byte_of_mod {r : UInt8} {x : Nat} (h : r.toNat = x % 256) : r = UInt8.ofNat x :=
  UInt8.toNat_inj.mp (by simp [h])

/-- The header of a transport message, byte by byte, as `putHeader` writes it. -/
theorem header_bytes (receiver c : UInt64) :
    header receiver.toNat c.toNat = [4, 0, 0, 0, UInt8.ofNat receiver.toNat,
      UInt8.ofNat (receiver >>> 8).toNat, UInt8.ofNat (receiver >>> 16).toNat,
      UInt8.ofNat (receiver >>> 24).toNat, UInt8.ofNat c.toNat, UInt8.ofNat (c >>> 8).toNat,
      UInt8.ofNat (c >>> 16).toNat, UInt8.ofNat (c >>> 24).toNat, UInt8.ofNat (c >>> 32).toNat,
      UInt8.ofNat (c >>> 40).toNat, UInt8.ofNat (c >>> 48).toNat,
      UInt8.ofNat (c >>> 56).toNat] := by
  simp [header, encodeLE, encodeBE, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul]

-- The header of the transport message `c` to the receiver `receiver` in the first 16 bytes of
-- `out`.
set_option mp.autoProve false in
mp def putHeader (out : &mut Arr UInt8 256) (receiver : UInt64) (c : UInt64)
    ensures out'.toList.take 16 = header receiver c : Unit := do
  out[0] := 4
  out[1] := 0
  out[2] := 0
  out[3] := 0
  out[4] := lowByte receiver
  out[5] := lowByte (receiver >>> 8)
  out[6] := lowByte (receiver >>> 16)
  out[7] := lowByte (receiver >>> 24)
  out[8] := lowByte c
  out[9] := lowByte (c >>> 8)
  out[10] := lowByte (c >>> 16)
  out[11] := lowByte (c >>> 24)
  out[12] := lowByte (c >>> 32)
  out[13] := lowByte (c >>> 40)
  out[14] := lowByte (c >>> 48)
  out[15] := lowByte (c >>> 56)

mp prove putHeader by
  mp_vcgen
  mp_case post =>
    simp only [putHeader.Post, lowByte.Post] at *
    simp only [byte_of_mod h_lowByte, byte_of_mod h_lowByte_2, byte_of_mod h_lowByte_3,
      byte_of_mod h_lowByte_4, byte_of_mod h_lowByte_5, byte_of_mod h_lowByte_6,
      byte_of_mod h_lowByte_7, byte_of_mod h_lowByte_8, byte_of_mod h_lowByte_9,
      byte_of_mod h_lowByte_10, byte_of_mod h_lowByte_11, byte_of_mod h_lowByte_12]
    rw [take_sixteen _ (by decide), header_bytes]
    simp [List.ofFn_succ, Vector.getElem_set]
  all_goals first
    | (simp [lowByte.Pre]; done)
    | (exfalso; simp_all)

-- Seal the packet `pkt` as the transport message `c` to the receiver `receiver` under `key` into
-- the front of `out`: the message's length, or 0 when the packet is longer than 208 bytes.
mp def sealData (key : &Arr (Secret UInt8) 32) (receiver : UInt64) (c : UInt64) (pkt : &[UInt8])
    (out : &mut Arr UInt8 256)
    ensures result = 0 ∨ (32 ≤ result ∧ result ≤ 240 ∧ out'.toList.take 16 = header receiver c) :
    usize := do
  if pkt.len > 208 then
    return 0
  let none : Arr UInt8 1 := #v[0]
  if !sealMsg (&key) c (&none[0...<0]) pkt (&mut out[16...<32 + pkt.len]) then
    return 0
  putHeader (&mut out) receiver c
  return 32 + pkt.len

-- Open the transport message `msg` with the counter `c` under `key` and compare its packet with
-- `expected`: 0 when the message is not authentic, 1 when it is and its packet is `expected`, and 2
-- when it is authentic and its packet is another. The packet is opened into a local array, which
-- only a function that releases may lend, and only the outcome of the comparison is released.
mp def openData (key : &Arr (Secret UInt8) 32) (c : UInt64) (msg : &[UInt8]) (expected : &[UInt8]) :
    UInt64 := do
  if msg.len < 32 || msg.len - 32 > 64 then
    return 0
  let n := msg.len - 32
  let none : Arr UInt8 1 := #v[0]
  let mut plain : Arr (Secret UInt8) 64 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  if !openMsg (&key) c (&none[0...<0]) (&msg[16...<16 + n]) (&msg[16 + n...<msg.len])
      (&mut plain[0...<n]) then
    return 0
  if declassify (ctEqBytes (&plain[0...<n]) expected) != 0 then
    return 1
  return 2

end Millipede.Examples.Wg

mp unit
