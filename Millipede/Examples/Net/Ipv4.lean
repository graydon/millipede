module

public import Millipede.Lib.Bytes

/-!
# The IPv4 header

This module and `Examples/Net/Udp.lean` are a piece of a network stack. The IPv4 header is a
structure of 20 bytes laid out as on the wire: the version and header length share one byte, a
bitfield, the total length, identification, flags with fragment offset, and checksum are
big-endian fields of two bytes, and the addresses are big-endian fields of four.

`Ipv4.read` copies a header out of a received buffer, and `Ipv4.plain` says whether it is a
header the stack accepts: version 4, no options, a length that holds the header, and not a
fragment. Its contract states the condition over the fields' numbers alone, through the contracts
of the getters, so its proof needs no reasoning about bits. `Ipv4.sum` gives the ones'-complement
sum of the header's ten words: a received header is intact when the sum is `0xffff`, and the
checksum of a header the stack sends is the complement of the sum with the checksum field zero.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Ipv4
open Millipede.Lib

/-- The length in bytes of an IPv4 header without options. -/
public abbrev headerLen : UInt64 := 20

/-- The version field of an IPv4 header. -/
public abbrev version4 : UInt64 := 4

/-- The header length, in words of four bytes, of an IPv4 header without options. -/
public abbrev plainIhl : UInt64 := 5

/-- The bits of a word of the header, the unit of its checksum. -/
public abbrev wordBits : UInt64 := 16

/-- The mask of the low word of a number, `2^wordBits - 1`. -/
public abbrev wordMask : UInt64 := 0xffff

/-- The first byte of an IPv4 header: the version and the header's length in words of four
bytes. -/
mp bitfield Lead : UInt8 where
  version : 4
  ihl : 4

/-- The word of flags and fragment offset, as the big-endian field holds it: the reserved bit,
don't fragment, more fragments, and the offset in units of eight bytes. -/
mp bitfield Frag : UInt64 where
  unused : 48
  reserved : 1
  dontFrag : 1
  moreFrags : 1
  offset : 13

/-- An IPv4 header without options, laid out as on the wire. This is data. -/
public structure Header where
  /-- the version and the header length -/
  lead : Lead
  /-- the type of service -/
  tos : UInt8
  /-- the length of the datagram, header included -/
  totalLen : BE2
  /-- the identification of the datagram's fragments -/
  ident : BE2
  /-- the flags and the fragment offset -/
  frag : BE2
  /-- the time to live -/
  ttl : UInt8
  /-- the protocol of the payload -/
  proto : UInt8
  /-- the ones' complement of the header's sum -/
  checksum : BE2
  /-- the source address -/
  src : BE4
  /-- the destination address -/
  dst : BE4
  deriving Data

/-- The number a big-endian field of two bytes holds. -/
@[expose] public def num2 (x : BE2) : Nat := decodeBE x.bytes.toList

/-- The number a big-endian field of four bytes holds. -/
@[expose] public def num4 (x : BE4) : Nat := decodeBE x.bytes.toList

mp def read (s : &[UInt8]) requires headerLen.toNat ≤ s.len : Header :=
  ⟨⟨s[0]⟩, s[1], ⟨#v[s[2], s[3]]⟩, ⟨#v[s[4], s[5]]⟩, ⟨#v[s[6], s[7]]⟩, s[8], s[9],
    ⟨#v[s[10], s[11]]⟩, ⟨#v[s[12], s[13], s[14], s[15]]⟩, ⟨#v[s[16], s[17], s[18], s[19]]⟩⟩

/-- A header the stack accepts: version 4 without options, a total length that holds the header,
and a datagram that is not a fragment. -/
@[expose] public def Plain (h : Header) : Prop :=
  h.lead.version = version4.toNat ∧ h.lead.ihl = plainIhl.toNat ∧ headerLen.toNat ≤ num2 h.totalLen ∧
    (Frag.mk (num2 h.frag).toUInt64).moreFrags = 0 ∧ (Frag.mk (num2 h.frag).toUInt64).offset = 0

set_option mp.autoProve false in
mp def plain (h : &Header) ensures (result = true ↔ Plain h) : Bool := do
  let frag : Frag := ⟨BE2.get h.frag⟩
  let version := Lead.getVersion h.lead
  let ihl := Lead.getIhl h.lead
  let len := BE2.get h.totalLen
  let more := Frag.getMoreFrags frag
  let offset := Frag.getOffset frag
  version == version4 && ihl == plainIhl && headerLen ≤ len && more == 0 && offset == 0

mp prove plain by
  intro h
  vcgen [plain]
  all_goals simp only [plain.Post, Plain, num2, BE2.get.Pre, BE2.get.Post, Lead.getVersion.Pre,
    Lead.getVersion.Post, Lead.getIhl.Pre, Lead.getIhl.Post, Frag.getMoreFrags.Pre,
    Frag.getMoreFrags.Post, Frag.getOffset.Pre, Frag.getOffset.Post, Frag.moreFrags, Frag.offset,
    Nat.toUInt64_eq] at *
  all_goals grind [UInt64.ofNat_toNat]

/-- Ones'-complement addition of two words of 16 bits: their sum with the carry out of 16 bits
added back in. -/
@[expose] public def onesAdd (a b : Nat) : Nat := (a + b) % 65536 + (a + b) / 65536

/-- The ones'-complement sum of words of 16 bits. -/
@[expose] public def onesSum (ws : List Nat) : Nat := ws.foldl onesAdd 0

/-- The ten words of a header, each two of its bytes in network order. -/
@[expose] public def words (h : Header) : List Nat :=
  [h.lead.bits.toNat * 256 + h.tos.toNat, num2 h.totalLen, num2 h.ident, num2 h.frag,
    h.ttl.toNat * 256 + h.proto.toNat, num2 h.checksum, num4 h.src / 65536, num4 h.src % 65536,
    num4 h.dst / 65536, num4 h.dst % 65536]

/-- The low 16 bits of a number. -/
public theorem and_65535 (n : Nat) : n &&& 65535 = n % 65536 := Nat.and_two_pow_sub_one_eq_mod n 16

set_option mp.autoProve false in
public mp def add16 (a : UInt64) (b : UInt64) requires a < 65536 ∧ b < 65536
    ensures result = onesAdd a b ∧ result < 65536 : UInt64 := do
  let s := a + b
  (s &&& wordMask) + (s >>> wordBits)

mp prove add16 by
  intro a b
  vcgen [add16]
  all_goals simp only [add16.Pre, add16.Post, onesAdd, Scalar.toNat, Scalar.bound,
    UInt64.toNat_add, UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    and_65535, UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow] at *
  all_goals grind

set_option mp.autoProve false in
mp def sum (h : &Header) ensures result = onesSum (words h) : UInt64 := do
  let src := BE4.get h.src
  let dst := BE4.get h.dst
  let mut acc := add16 0 (h.lead.bits.toUInt64 * 256 + h.tos.toUInt64)
  acc := add16 acc (BE2.get h.totalLen)
  acc := add16 acc (BE2.get h.ident)
  acc := add16 acc (BE2.get h.frag)
  acc := add16 acc (h.ttl.toUInt64 * 256 + h.proto.toUInt64)
  acc := add16 acc (BE2.get h.checksum)
  acc := add16 acc (src >>> wordBits)
  acc := add16 acc (src &&& wordMask)
  acc := add16 acc (dst >>> wordBits)
  add16 acc (dst &&& wordMask)

mp prove sum by
  intro h
  vcgen [sum]
  all_goals simp only [sum.Post, onesSum, words, num2, num4, List.foldl, add16.Pre, add16.Post,
    BE2.get.Pre, BE2.get.Post, BE4.get.Pre, BE4.get.Post, Scalar.toNat, Scalar.bound,
    UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_and, UInt64.toNat_shiftRight,
    Nat.shiftRight_eq_div_pow, and_65535, UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow,
    UInt8.toNat_toUInt64] at *
  all_goals
    have := h.lead.bits.toNat_lt
    have := h.tos.toNat_lt
    have := h.ttl.toNat_lt
    have := h.proto.toNat_lt
    first | (exfalso; omega) | (simp_all [Nat.mod_eq_of_lt]; done) | grind

end Millipede.Examples.Ipv4

mp unit
