module

public import Millipede.Examples.Net.Ipv4

/-!
# The UDP header and CRC-32

The second module of the piece of a network stack that `Examples/Net/Ipv4.lean` begins. A UDP header
is four big-endian fields of two bytes, serialised by `Header.bytes`. `Udp.make` builds the header
of a datagram through `BE2.of`, and its contract states both the numbers the fields hold and the
wire bytes they produce. `Udp.pseudoSum` computes the ones'-complement sum of the pseudo-header and
the UDP header through `Ipv4.add16`, and `udpChecksum_verifies` proves the RFC 768 complement
property over any payload sum below `2^16`.

`crc32` is the CRC-32 of IEEE 802.3, which the framing below IP and formats such as gzip check
data with. Its table is computed at elaboration by `mp table` from `crcStep`, and its contract
states the result as a fold of `crcUpdate` over the bytes, whose algebraic properties `crcFold_nil`,
`crcFold_cons` and `crcFold_append_bytes` capture.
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

/-- The 8 wire bytes of a UDP header, in network order. -/
@[expose] public def Header.bytes (u : Header) : List UInt8 :=
  u.srcPort.bytes.toList ++ u.dstPort.bytes.toList ++ u.length.bytes.toList ++
    u.checksum.bytes.toList

/-- A UDP header serialises to 8 bytes. -/
public theorem Header.bytes_length (u : Header) : u.bytes.length = 8 := by
  simp [Header.bytes]

/-- Two UDP headers with the same wire bytes are identical. -/
public theorem Header.ext_bytes {a b : Header} (h : a.bytes = b.bytes) : a = b := by
  rcases a with ⟨⟨asrc⟩, ⟨adst⟩, ⟨alen⟩, ⟨ack⟩⟩
  rcases b with ⟨⟨bsrc⟩, ⟨bdst⟩, ⟨blen⟩, ⟨bck⟩⟩
  simp only [Header.bytes, toList_two, List.cons_append, List.nil_append, List.cons.injEq,
    and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hvec2 : ∀ (u v : Arr UInt8 2), u[0] = v[0] → u[1] = v[1] → u = v := fun u v e0 e1 => by
    apply Vector.ext
    intro i hi
    match i with
    | 0 => exact e0
    | 1 => exact e1
  simp only [hvec2 asrc bsrc h0 h1, hvec2 adst bdst h2 h3, hvec2 alen blen h4 h5,
    hvec2 ack bck h6 h7]

/-- A big-endian field of two bytes made from a number below `2^16` holds that number. -/
public theorem num2_of {x : BE2} {v : Nat} (h : x.bytes.toList = encodeBE 2 v) (hv : v < 2 ^ 16) :
    num2 x = v := by
  simp [num2, h, Nat.mod_eq_of_lt hv]

set_option mp.autoProve false in
mp def make (src : UInt64) (dst : UInt64) (len : UInt64)
    requires src < 2 ^ 16 ∧ dst < 2 ^ 16 ∧ len < 2 ^ 16
    ensures num2 result.srcPort = src ∧ num2 result.dstPort = dst ∧ num2 result.length = len ∧
      num2 result.checksum = 0 ∧
      result.bytes = encodeBE 2 src ++ encodeBE 2 dst ++ encodeBE 2 len ++ encodeBE 2 0 :
    Header :=
  ⟨BE2.of src, BE2.of dst, BE2.of len, BE2.of 0⟩

mp prove make by
  mp_vcgen
  all_goals
    mp_split_hyps
    simp only [make.Pre, make.Post, BE2.of.Pre, BE2.of.Post, Header.bytes, UInt64.toNat_zero] at *
  case post =>
    simp_all only [num2, decodeBE_encodeBE, Nat.reducePow]
    have h1 : src.toNat % 65536 = src.toNat := Nat.mod_eq_of_lt (by omega)
    have h2 : dst.toNat % 65536 = dst.toNat := Nat.mod_eq_of_lt (by omega)
    have h3 : len.toNat % 65536 = len.toNat := Nat.mod_eq_of_lt (by omega)
    simp only [h1, h2, h3, and_self]
  all_goals omega

/-- The words of the pseudo-header and of the UDP header, each two bytes in network order, over
which with the payload the UDP checksum is computed. -/
@[expose] public def pseudoWords (ip : Ipv4.Header) (u : Header) : List Nat :=
  [num4 ip.src / 65536, num4 ip.src % 65536, num4 ip.dst / 65536, num4 ip.dst % 65536,
    ip.proto.toNat, num2 u.length, num2 u.srcPort, num2 u.dstPort, num2 u.length,
    num2 u.checksum]

/-- Every word of the pseudo-header and UDP header is below `65536`. -/
public theorem pseudoWords_lt (ip : Ipv4.Header) (u : Header) :
    ∀ w ∈ pseudoWords ip u, w < 65536 := by
  intro w hw
  simp only [pseudoWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := num4_lt ip.src
    omega
  · exact Nat.mod_lt _ (by decide)
  · have := num4_lt ip.dst
    omega
  · exact Nat.mod_lt _ (by decide)
  · have := ip.proto.toNat_lt
    omega
  · exact num2_lt _
  · exact num2_lt _
  · exact num2_lt _
  · exact num2_lt _
  · exact num2_lt _

/-- The ones'-complement sum of `pseudoWords` is below `65536`. -/
public theorem onesSum_pseudoWords_lt (ip : Ipv4.Header) (u : Header) :
    onesSum (pseudoWords ip u) < 65536 :=
  onesSum_lt (pseudoWords_lt ip u)

/-- The ones'-complement UDP checksum for pseudo-header `ip`, UDP header `u` with its checksum
field zeroed, and payload sum `payloadSum`. -/
@[expose] public def udpChecksumOf (ip : Ipv4.Header) (u : Header) (payloadSum : Nat) : Nat :=
  65535 - onesAdd (onesSum (pseudoWords ip { u with checksum := ⟨#v[0, 0]⟩ })) payloadSum

/-- `udpChecksumOf` fits in a 16-bit field. -/
public theorem udpChecksumOf_lt (ip : Ipv4.Header) (u : Header) (payloadSum : Nat) :
    udpChecksumOf ip u payloadSum < 65536 := by
  unfold udpChecksumOf
  omega

/-- Replacing `u.checksum` by `c` leaves the ones'-complement sum equal to the zero-checksum
pseudo-header sum added to `num2 c`. -/
public theorem onesSum_pseudoWords_withChecksum (ip : Ipv4.Header) (u : Header) (c : BE2) :
    onesSum (pseudoWords ip { u with checksum := c }) =
      onesAdd (onesSum (pseudoWords ip { u with checksum := ⟨#v[0, 0]⟩ })) (num2 c) := by
  let prefixWords :=
    [num4 ip.src / 65536, num4 ip.src % 65536, num4 ip.dst / 65536, num4 ip.dst % 65536,
      ip.proto.toNat, num2 u.length, num2 u.srcPort, num2 u.dstPort, num2 u.length]
  have hp : ∀ w ∈ prefixWords, w < 65536 := by
    intro w hw
    simp only [prefixWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have := num4_lt ip.src
      omega
    · exact Nat.mod_lt _ (by decide)
    · have := num4_lt ip.dst
      omega
    · exact Nat.mod_lt _ (by decide)
    · have := ip.proto.toNat_lt
      omega
    · exact num2_lt _
    · exact num2_lt _
    · exact num2_lt _
    · exact num2_lt _
  have hw0 : pseudoWords ip { u with checksum := ⟨#v[0, 0]⟩ } = prefixWords ++ [0] := by
    simp [pseudoWords, num2, decodeBE, prefixWords]
  have hwc : pseudoWords ip { u with checksum := c } = prefixWords ++ [num2 c] := by
    simp [pseudoWords, prefixWords]
  rw [hwc, hw0, onesSum_append hp (by simp [num2_lt]), onesSum_singleton (num2_lt c),
    onesSum_append hp (by simp), onesSum_singleton (by decide : 0 < 65536),
    onesAdd_zero_right (onesSum_lt hp)]

/-- **UDP checksum verification**: a UDP header whose checksum field holds `udpChecksumOf ip u
payloadSum` gives ones'-complement sum `0xffff` with `payloadSum`. -/
public theorem udpChecksum_verifies (ip : Ipv4.Header) (u : Header) {payloadSum : Nat}
    (hp : payloadSum < 65536) (c : BE2) (hc : num2 c = udpChecksumOf ip u payloadSum) :
    onesAdd (onesSum (pseudoWords ip { u with checksum := c })) payloadSum = 65535 := by
  have hs0 : onesSum (pseudoWords ip { u with checksum := ⟨#v[0, 0]⟩ }) < 65536 :=
    onesSum_pseudoWords_lt ip _
  have hlt : udpChecksumOf ip u payloadSum < 65536 := udpChecksumOf_lt ip u payloadSum
  rw [onesSum_pseudoWords_withChecksum, hc, onesAdd_assoc hs0 hlt hp, onesAdd_comm _ payloadSum,
    ← onesAdd_assoc hs0 hp hlt]
  unfold udpChecksumOf
  exact onesAdd_complement (onesAdd_lt hs0 hp)

set_option mp.autoProve false in
mp def pseudoSum (ip : &Ipv4.Header) (u : &Header)
    ensures result = onesSum (pseudoWords ip u) : UInt64 := do
  let src := BE4.get ip.src
  let dst := BE4.get ip.dst
  let mut acc := add16 0 (src >>> wordBits)
  acc := add16 acc (src &&& wordMask)
  acc := add16 acc (dst >>> wordBits)
  acc := add16 acc (dst &&& wordMask)
  acc := add16 acc ip.proto.toUInt64
  acc := add16 acc (BE2.get u.length)
  acc := add16 acc (BE2.get u.srcPort)
  acc := add16 acc (BE2.get u.dstPort)
  acc := add16 acc (BE2.get u.length)
  add16 acc (BE2.get u.checksum)

mp prove pseudoSum by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    mp_split_hyps
    simp only [add16.Pre, add16.Post, BE2.get.Post, BE4.get.Post, Scalar.toNat,
      UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, and_65535,
      UInt8.toNat_toUInt64, UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow] at *
  case post =>
    simp only [pseudoSum.Post, onesSum, pseudoWords, num2, num4, List.foldl]
    simp_all only
  all_goals try constructor
  all_goals
    have := ip.proto.toNat_lt
    have := show decodeBE ip.src.bytes.toList < 2 ^ 32 from by simpa [num4] using num4_lt ip.src
    have := show decodeBE ip.dst.bytes.toList < 2 ^ 32 from by simpa [num4] using num4_lt ip.dst
    (try simp_all only) <;> (first | exact trivial | omega)

/-! ## CRC-32 -/

/-- The CRC-32 polynomial of IEEE 802.3, its bits reflected. -/
public abbrev crcPoly : UInt64 := 0xEDB88320

/-- The longest run of bytes `crc32` reads in one call. -/
public abbrev crcMax : Nat := 65536

/-- One round of the CRC: a shift by one bit, with the reflected polynomial added when the bit
shifted out is set. -/
@[expose] public def crcRound (c : UInt64) : UInt64 :=
  if c &&& 1 != 0 then (c >>> 1) ^^^ crcPoly else c >>> 1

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

/-- Folding the CRC over an empty list returns the initial state. -/
public theorem crcFold_nil (c : UInt64) : crcFold c [] = c := rfl

/-- Folding the CRC over a cons steps through `crcUpdate`. -/
public theorem crcFold_cons (c : UInt64) (b : UInt8) (bs : List UInt8) :
    crcFold c (b :: bs) = crcFold (crcUpdate c b) bs := rfl

/-- Folding the CRC over appended byte lists folds the suffix from the prefix's state. -/
public theorem crcFold_append_bytes (c : UInt64) (xs ys : List UInt8) :
    crcFold c (xs ++ ys) = crcFold (crcFold c xs) ys := by
  simp [crcFold, List.foldl_append]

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
public mp def crc32 (tab : &(Arr UInt64 256)) (s : &[UInt8]) (init : UInt64)
    requires tab = crcTab ∧ s.len ≤ crcMax
    ensures result = (crcFold init.toUInt64 s.toList).toNat : UInt64 := do
  let mut c := init
  for i in 0...<min s.len crcMax do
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

end Millipede.Examples.Udp

mp unit
