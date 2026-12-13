module

public import Millipede.Examples.Ipv4

/-!
# The UDP header and CRC-32

The second module of the piece of a network stack that `Examples/Ipv4.lean` begins. A UDP header
is four big-endian fields of two bytes. `Udp.make` builds the header of a datagram the stack sends
through `BE2.of`, and its contract states the numbers the fields hold, so a caller never sees the
bytes. `Udp.pseudoSum` gives the ones'-complement sum of the pseudo-header, the addresses and
protocol of the IPv4 header with the UDP length, and of the UDP header, through `Ipv4.add16` of the
other module, whose contract its proof cites.

`crc32` is the CRC-32 of IEEE 802.3, which the framing below IP and formats such as gzip check
data with. Its table, the remainder of each byte, is computed at elaboration by `mp table` from
`crcStep`, eight rounds of the reflected polynomial, and `crcTab.get` states each entry as
`crcStep` of its index. The loop indexes the table with a byte, which no conversion to a size
precedes, and whose bound `not_le_xor` gives. The contract states the result as a fold of
`crcUpdate` over the bytes, the byte-at-a-time definition of the CRC.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Udp
open Millipede.Lib Millipede.Examples.Ipv4

/-- A UDP header, laid out as on the wire. This is data. -/
public structure Header where
  /-- the port of the sender -/
  srcPort : BE2
  /-- the port of the receiver -/
  dstPort : BE2
  /-- the length of the datagram, header included -/
  length : BE2
  /-- the ones' complement of the sum over the pseudo-header, the header and the payload -/
  checksum : BE2
  deriving Data

/-- A big-endian field of two bytes made from a number below `2^16` holds that number. -/
public theorem num2_of {x : BE2} {v : Nat} (h : x.bytes.toList = encodeBE 2 v) (hv : v < 2 ^ 16) :
    num2 x = v := by
  simp [num2, h, Nat.mod_eq_of_lt hv]

set_option mp.autoProve false in
mp def make (src : UInt64) (dst : UInt64) (len : UInt64)
    requires src < 2 ^ 16 ∧ dst < 2 ^ 16 ∧ len < 2 ^ 16
    ensures num2 result.srcPort = src ∧ num2 result.dstPort = dst ∧ num2 result.length = len ∧
      num2 result.checksum = 0 : Header :=
  ⟨BE2.of src, BE2.of dst, BE2.of len, BE2.of 0⟩

mp prove make by
  intro src dst len
  vcgen [make]
  all_goals simp only [make.Pre, make.Post, BE2.of.Pre, BE2.of.Post] at *
  all_goals grind [num2_of]

/-- The words of the pseudo-header and of the UDP header, each two bytes in network order, over
which with the payload the UDP checksum is computed. -/
@[expose] public def pseudoWords (ip : Ipv4.Header) (u : Header) : List Nat :=
  [num4 ip.src / 65536, num4 ip.src % 65536, num4 ip.dst / 65536, num4 ip.dst % 65536,
    ip.proto.toNat, num2 u.length, num2 u.srcPort, num2 u.dstPort, num2 u.length,
    num2 u.checksum]

set_option mp.autoProve false in
mp def pseudoSum (ip : &Ipv4.Header) (u : &Header)
    ensures result = onesSum (pseudoWords ip u) : UInt64 := do
  let src := BE4.get ip.src
  let dst := BE4.get ip.dst
  let mut acc := add16 0 (src >>> 16)
  acc := add16 acc (src &&& 65535)
  acc := add16 acc (dst >>> 16)
  acc := add16 acc (dst &&& 65535)
  acc := add16 acc ip.proto.toUInt64
  acc := add16 acc (BE2.get u.length)
  acc := add16 acc (BE2.get u.srcPort)
  acc := add16 acc (BE2.get u.dstPort)
  acc := add16 acc (BE2.get u.length)
  add16 acc (BE2.get u.checksum)

mp prove pseudoSum by
  intro ip u
  vcgen [pseudoSum]
  all_goals simp only [pseudoSum.Post, onesSum, pseudoWords, num2, num4, List.foldl, add16.Pre,
    add16.Post, BE2.get.Pre, BE2.get.Post, BE4.get.Pre, BE4.get.Post, Scalar.toNat,
    UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, and_65535,
    UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow, UInt8.toNat_toUInt64] at *
  all_goals
    have := ip.proto.toNat_lt
    first | (exfalso; omega) | (simp_all; done) | grind

/-! ## CRC-32 -/

/-- One round of the CRC: a shift by one bit, with the reflected polynomial added when the bit
shifted out is set. -/
@[expose] public def crcRound (c : UInt64) : UInt64 :=
  if c &&& 1 != 0 then (c >>> 1) ^^^ 0xEDB88320 else c >>> 1

/-- The remainder of the byte `i`, eight rounds from `i`. -/
@[expose] public def crcStep (i : Nat) : UInt64 := Nat.repeat crcRound 8 i.toUInt64

/-- The remainder of each byte, computed at elaboration. -/
mp table crcTab : Arr UInt64 256 := Arr.ofFn crcStep

/-- The CRC after one more byte: the remainder of the byte added to the CRC's low byte, added to
the rest of the CRC. -/
@[expose] public def crcUpdate (c : UInt64) (b : UInt8) : UInt64 :=
  crcStep (c.toUInt8 ^^^ b).toNat ^^^ (c >>> 8)

/-- The CRC of bytes from `c`, one byte at a time. -/
@[expose] public def crcFold (c : UInt64) (l : List UInt8) : UInt64 := l.foldl crcUpdate c

/-- One more byte of a prefix is one more update. -/
public theorem crcFold_take_succ (c : UInt64) (l : List UInt8) (n : Nat) (h : n < l.length) :
    crcFold c (l.take (n + 1)) = crcUpdate (crcFold c (l.take n)) l[n] := by
  simp only [crcFold, List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- An update reads the table at the byte the loop indexes it with. -/
public theorem crcUpdate_eq (c : UInt64) (b : UInt8) :
    crcUpdate c b = crcTab[c.toNat % 256 ^^^ b.toNat]'(Nat.xor_lt_two_pow (n := 8)
      (Nat.mod_lt _ (by decide)) b.toNat_lt) ^^^ (c >>> 8) := by
  rw [crcTab.get]
  simp only [crcUpdate, UInt8.toNat_xor, UInt64.toNat_toUInt8]

/-- The index the loop reads the table at is a byte. -/
public theorem not_le_xor (n : Nat) (b : UInt8) : ¬256 ≤ n % 256 ^^^ b.toNat :=
  Nat.not_le.mpr (Nat.xor_lt_two_pow (n := 8) (Nat.mod_lt _ (by decide)) b.toNat_lt)

/-- The low byte of a number. -/
public theorem and_255 (n : Nat) : n &&& 255 = n % 256 := Nat.and_two_pow_sub_one_eq_mod n 8

set_option mp.autoProve false in
mp def crc32 (tab : &(Arr UInt64 256)) (s : &[UInt8]) (init : UInt64)
    requires tab = crcTab ∧ s.len ≤ 65536
    ensures result = (crcFold init.toUInt64 s.toList).toNat : UInt64 := do
  let mut c := init
  for i in 0...<min s.len 65536 do
    let low := (c &&& 255).toUInt8
    c := tab[low ^^^ s[i]] ^^^ (c >>> 8)
  c

mp prove crc32 by
  intro tab s init
  vcgen [crc32] invariants
    · fun pref _ (st : Option Empty × UInt64) => st.2 = crcFold init (s.toList.take pref.length)
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals simp_all [crc32.Pre, crc32.Post, Range.toList, Slice.len, List.take_of_length_le,
    crcFold_take_succ, crcUpdate_eq, Slice.toVector, and_255, not_le_xor]
  all_goals first
    | rfl
    | rw [List.take_of_length_le (by omega)]
    | omega

/-- The CRC-32 of the ASCII digits one to nine, from the initial value and with the final
complement the standard fixes, is the standard's check value. -/
example : crcFold 0xFFFFFFFF [0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39] ^^^ 0xFFFFFFFF =
    0xCBF43926 := by
  decide +kernel

end Millipede.Examples.Udp

mp unit
