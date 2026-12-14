module

public import Millipede.Meta

/-!
# The routing table of the WireGuard peer

WireGuard routes by cryptokey: each peer's `AllowedIPs` lists the networks it may send from, and a
packet read from the device goes to the peer whose network holds its destination with the longest
prefix. `Routes` holds every peer's networks in one table of `maxRoutes` entries, IPv4 and IPv6
alike. An entry is an address of 128 bits in two words, `hi` and `lo`, a mask of the same shape,
the prefix's length, the peer's slot and whether it is an IPv6 network. An IPv4 network keeps its
address and mask in the low 32 bits of `lo`, with `hi` and `mhi` zero.

`addRoute` adds a network, computing its mask from the prefix's length.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Wg

open Millipede

/-- The number of entries of the routing table. -/
public abbrev maxRoutes : Nat := 64

/-- The slot that no peer has, which a lookup gives when no network holds an address. -/
public abbrev noPeer : Nat := 255

/-- The networks of every peer. This is data. -/
public structure Routes where
  /-- the high 64 bits of each network's address, 0 for IPv4 -/
  hi : Arr UInt64 64
  /-- the low 64 bits of each network's address, the IPv4 address in the low 32 -/
  lo : Arr UInt64 64
  /-- the high 64 bits of each network's mask -/
  mhi : Arr UInt64 64
  /-- the low 64 bits of each network's mask -/
  mlo : Arr UInt64 64
  /-- the length of each network's prefix in bits -/
  bits : Arr UInt64 64
  /-- the slot of each network's peer -/
  peer : Arr UInt64 64
  /-- whether each network is an IPv6 network -/
  v6 : Arr Bool 64
  /-- the number of entries in use -/
  count : UInt64
  deriving Data

/-- The address of a packet, as the table compares it. This is data. -/
public structure Key where
  /-- whether the address is an IPv6 address -/
  v6 : Bool
  /-- its high 64 bits, 0 for IPv4 -/
  hi : UInt64
  /-- its low 64 bits, the IPv4 address in the low 32 -/
  lo : UInt64
  deriving Data

-- The mask of a prefix of `bits` bits, at most 64, in a word whose top bit is the prefix's first.
mp def prefixMask (bits : UInt64) requires bits ≤ 64 : UInt64 :=
  if bits == 0 then 0 else 0xFFFFFFFFFFFFFFFF <<< (64 - bits)

-- Add the network of the first `bits` bits of the address `hi`, `lo` for the peer in slot `peer`:
-- false when the table is full or the prefix is longer than the address.
mp def addRoute (t : &mut Routes) (v6 : Bool) (hi : UInt64) (lo : UInt64) (bits : UInt64)
    (peer : UInt64) : Bool := do
  if t.count ≥ 64 then
    return false
  if v6 && bits > 128 || !v6 && bits > 32 then
    return false
  let mut mhi : UInt64 := 0
  let mut mlo : UInt64 := 0
  if v6 then
    if bits ≥ 64 then
      mhi := 0xFFFFFFFFFFFFFFFF
      mlo := prefixMask (bits - 64)
    else
      mhi := prefixMask bits
  else
    mlo := prefixMask bits >>> 32
  let k := t.count.toUsize
  t.hi[k] := hi &&& mhi
  t.lo[k] := lo &&& mlo
  t.mhi[k] := mhi
  t.mlo[k] := mlo
  t.bits[k] := bits
  t.peer[k] := peer
  t.v6[k] := v6
  t.count := t.count + 1
  return true

end Millipede.Examples.Wg

mp unit
