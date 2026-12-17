module

public import Millipede.Lib.Bytes

/-!
# The IPv4 header

This module and `Examples/Net/Udp.lean` are a piece of a network stack. The IPv4 header is a
structure of 20 bytes laid out as on the wire: the version and header length share one byte, a
bitfield, the total length, identification, flags with fragment offset, and checksum are
big-endian fields of two bytes, and the addresses are big-endian fields of four.

`Ipv4.read` copies a header out of a received buffer, and its contract proves that the header's
wire bytes `Header.bytes` match the first 20 bytes of the slice, so `read_bytes` shows it inverts
serialisation. `Ipv4.plain` says whether it is a header the stack accepts: version 4, no options, a
length that holds the header, and not a fragment. `Ipv4.sum` gives the ones'-complement sum of the
header's ten words: `onesSum_with_checksum` proves that setting the checksum to `checksumOf` makes
the sum `0xffff`.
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

/-- The 20 wire bytes of an IPv4 header without options, in network order. -/
@[expose] public def Header.bytes (h : Header) : List UInt8 :=
  [h.lead.bits, h.tos] ++ h.totalLen.bytes.toList ++ h.ident.bytes.toList ++
    h.frag.bytes.toList ++ [h.ttl, h.proto] ++ h.checksum.bytes.toList ++
    h.src.bytes.toList ++ h.dst.bytes.toList

/-- An IPv4 header without options serialises to 20 bytes. -/
public theorem Header.bytes_length (h : Header) : h.bytes.length = 20 := by
  simp [Header.bytes]

/-- Two IPv4 headers with the same wire bytes are identical. -/
public theorem Header.ext_bytes {a b : Header} (h : a.bytes = b.bytes) : a = b := by
  rcases a with ⟨⟨al⟩, atos, ⟨atl⟩, ⟨aid⟩, ⟨afr⟩, attl, apr, ⟨ack⟩, ⟨asrc⟩, ⟨adst⟩⟩
  rcases b with ⟨⟨bl⟩, btos, ⟨btl⟩, ⟨bid⟩, ⟨bfr⟩, bttl, bpr, ⟨bck⟩, ⟨bsrc⟩, ⟨bdst⟩⟩
  simp only [Header.bytes, toList_two, toList_four, List.cons_append, List.nil_append,
    List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl, h2, h3, h4, h5, h6, h7, rfl, rfl, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19⟩ := h
  have hvec2 : ∀ (u v : Arr UInt8 2), u[0] = v[0] → u[1] = v[1] → u = v := fun u v e0 e1 => by
    apply Vector.ext
    intro i hi
    match i with
    | 0 => exact e0
    | 1 => exact e1
  have hvec4 : ∀ (u v : Arr UInt8 4),
      u[0] = v[0] → u[1] = v[1] → u[2] = v[2] → u[3] = v[3] → u = v := fun u v e0 e1 e2 e3 => by
    apply Vector.ext
    intro i hi
    match i with
    | 0 => exact e0
    | 1 => exact e1
    | 2 => exact e2
    | 3 => exact e3
  simp only [hvec2 atl btl h2 h3, hvec2 aid bid h4 h5, hvec2 afr bfr h6 h7,
    hvec2 ack bck h10 h11, hvec4 asrc bsrc h12 h13 h14 h15, hvec4 adst bdst h16 h17 h18 h19]

/-- The first 20 elements of a list of at least 20 elements. -/
private theorem list_take_20 {α : Type} (l : List α) (h : 20 ≤ l.length) :
    l.take 20 = [l[0], l[1], l[2], l[3], l[4], l[5], l[6], l[7], l[8], l[9],
      l[10], l[11], l[12], l[13], l[14], l[15], l[16], l[17], l[18], l[19]] := by
  apply List.ext_getElem (by simp [h])
  intro i hi _
  simp only [List.length_take, Nat.min_eq_left h] at hi
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => simp
  | n + 20 => omega

/-- The number a big-endian field of two bytes holds. -/
@[expose] public def num2 (x : BE2) : Nat := decodeBE x.bytes.toList

/-- The number a big-endian field of four bytes holds. -/
@[expose] public def num4 (x : BE4) : Nat := decodeBE x.bytes.toList

set_option mp.autoProve false in
mp def read (s : &[UInt8]) requires headerLen.toNat ≤ s.len
    ensures result.bytes = s.toList.take headerLen.toNat : Header :=
  ⟨⟨s[0]⟩, s[1], ⟨#v[s[2], s[3]]⟩, ⟨#v[s[4], s[5]]⟩, ⟨#v[s[6], s[7]]⟩, s[8], s[9],
    ⟨#v[s[10], s[11]]⟩, ⟨#v[s[12], s[13], s[14], s[15]]⟩, ⟨#v[s[16], s[17], s[18], s[19]]⟩⟩

mp prove read by
  mp_vcgen
  case post =>
    have hlen : 20 ≤ s.toList.length := by
      simpa [read.Pre, Slice.len, UInt64.reduceToNat] using h_pre
    simp only [read.Post, Header.bytes, toList_two, toList_four, Slice.toVector,
      Vector.getElem_mk, List.getElem_toArray, List.cons_append, List.nil_append,
      List.getElem_cons_zero, List.getElem_cons_succ, UInt64.reduceToNat, Nat.zero_add]
    rw [list_take_20 s.toList hlen]
  all_goals
    try simp only [read.Pre, Slice.len, UInt64.reduceToNat, Nat.zero_add] at *
    try unfold sizeMax at *
    try omega

/-- Reading a slice that begins with `h.bytes` returns `h`. -/
theorem read_bytes (h : Header) (rest : List UInt8) (hlen : (h.bytes ++ rest).length ≤ sizeMax) :
    read ⟨h.bytes ++ rest, hlen⟩ = some h := by
  have hpre : read.Pre ⟨h.bytes ++ rest, hlen⟩ := by
    simp [read.Pre, Slice.len, h.bytes_length]
  obtain ⟨res, hsome, hpost⟩ := Triple.option_some (read.spec ⟨h.bytes ++ rest, hlen⟩) hpre
  rw [hsome]
  congr 1
  apply Header.ext_bytes
  simpa [read.Post, Slice.toList, h.bytes_length] using hpost

/-- A header the stack accepts: version 4 without options, a total length that holds the header,
and a datagram that is not a fragment. -/
@[expose] public def Plain (h : Header) : Prop :=
  h.lead.version = version4.toNat ∧ h.lead.ihl = plainIhl.toNat ∧
    headerLen.toNat ≤ num2 h.totalLen ∧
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
  all_goals try exact trivial
  all_goals simp only [plain.Post, Plain, num2, BE2.get.Post, Lead.getVersion.Post,
    Lead.getIhl.Post, Frag.getMoreFrags.Post, Frag.getOffset.Post, Frag.moreFrags, Frag.offset,
    Nat.toUInt64_eq] at *
  all_goals grind [UInt64.ofNat_toNat]

/-- Ones'-complement addition of two words of 16 bits: their sum with the carry out of 16 bits
added back in. -/
@[expose] public def onesAdd (a b : Nat) : Nat := (a + b) % 65536 + (a + b) / 65536

/-- The ones'-complement sum of words of 16 bits. -/
@[expose] public def onesSum (ws : List Nat) : Nat := ws.foldl onesAdd 0

/-- Ones'-complement addition of two 16-bit words folds any single carry bit into the sum. -/
public theorem onesAdd_eq {a b : Nat} (ha : a < 65536) (hb : b < 65536) :
    onesAdd a b = if a + b < 65536 then a + b else a + b - 65535 := by
  unfold onesAdd
  split
  · next h => rw [Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]; omega
  · next h =>
    have hdiv : (a + b) / 65536 = 1 := by
      have h1 : 1 ≤ (a + b) / 65536 := Nat.div_pos (by omega) (by decide)
      have h2 : (a + b) / 65536 < 2 := Nat.div_lt_of_lt_mul (by omega)
      omega
    have hmod := Nat.div_add_mod (a + b) 65536
    rw [hdiv] at hmod
    omega

/-- Ones'-complement addition of two 16-bit words produces a 16-bit word. -/
public theorem onesAdd_lt {a b : Nat} (ha : a < 65536) (hb : b < 65536) : onesAdd a b < 65536 := by
  rw [onesAdd_eq ha hb]; split <;> omega

/-- Ones'-complement addition is commutative. -/
public theorem onesAdd_comm (a b : Nat) : onesAdd a b = onesAdd b a := by
  simp only [onesAdd, Nat.add_comm]

/-- Adding zero on the left leaves a 16-bit word unchanged. -/
public theorem onesAdd_zero_left {a : Nat} (ha : a < 65536) : onesAdd 0 a = a := by
  rw [onesAdd_eq (by decide) ha]; split <;> omega

/-- Adding zero on the right leaves a 16-bit word unchanged. -/
public theorem onesAdd_zero_right {a : Nat} (ha : a < 65536) : onesAdd a 0 = a := by
  rw [onesAdd_comm, onesAdd_zero_left ha]

/-- Ones'-complement addition is associative on 16-bit words. -/
public theorem onesAdd_assoc {a b c : Nat} (ha : a < 65536) (hb : b < 65536) (hc : c < 65536) :
    onesAdd (onesAdd a b) c = onesAdd a (onesAdd b c) := by
  rw [onesAdd_eq (onesAdd_lt ha hb) hc, onesAdd_eq ha (onesAdd_lt hb hc),
    onesAdd_eq ha hb, onesAdd_eq hb hc]
  split <;> split <;> split <;> split <;> omega

/-- Adding a 16-bit word to its ones' complement gives `0xffff`. -/
public theorem onesAdd_complement {a : Nat} (ha : a < 65536) : onesAdd a (65535 - a) = 65535 := by
  rw [onesAdd_eq ha (by omega)]; split <;> omega

/-- Adding `0xffff` to a non-zero 16-bit word returns that word, and adding it to `0` returns
`0xffff`. -/
public theorem onesAdd_ffff {a : Nat} (ha : a < 65536) :
    onesAdd a 65535 = if a = 0 then 65535 else a := by
  rw [onesAdd_eq ha (by decide)]; split <;> split <;> omega

/-- Folding `onesAdd` from any 16-bit accumulator produces a 16-bit word. -/
theorem foldl_onesAdd_lt (ws : List Nat) (hw : ∀ w ∈ ws, w < 65536) :
    ∀ acc, acc < 65536 → ws.foldl onesAdd acc < 65536 := by
  induction ws with
  | nil =>
    intro acc hacc
    exact hacc
  | cons w rest ih =>
    intro acc hacc
    exact ih (fun x hx => hw x (List.mem_cons_of_mem w hx)) _
      (onesAdd_lt hacc (hw w List.mem_cons_self))

/-- The ones'-complement sum of 16-bit words is a 16-bit word. -/
public theorem onesSum_lt {ws : List Nat} (hw : ∀ w ∈ ws, w < 65536) : onesSum ws < 65536 :=
  foldl_onesAdd_lt ws hw 0 (by decide)

/-- Folding `onesAdd` from `acc` adds `acc` to `onesSum`. -/
theorem foldl_onesAdd_eq (ws : List Nat) (hw : ∀ w ∈ ws, w < 65536) :
    ∀ acc, acc < 65536 → ws.foldl onesAdd acc = onesAdd acc (onesSum ws) := by
  induction ws with
  | nil =>
    intro acc hacc
    simp [onesSum, onesAdd_zero_right hacc]
  | cons w rest ih =>
    intro acc hacc
    have hw0 : w < 65536 := hw w List.mem_cons_self
    have hrest : ∀ x ∈ rest, x < 65536 := fun x hx => hw x (List.mem_cons_of_mem w hx)
    simp only [onesSum, List.foldl_cons] at ih ⊢
    rw [ih hrest _ (onesAdd_lt hacc hw0), onesAdd_zero_left hw0, ih hrest w hw0]
    exact onesAdd_assoc hacc hw0 (onesSum_lt hrest)

/-- The ones'-complement sum of two lists of 16-bit words is the ones'-complement sum of their
sums. -/
public theorem onesSum_append {xs ys : List Nat} (hx : ∀ w ∈ xs, w < 65536)
    (hy : ∀ w ∈ ys, w < 65536) : onesSum (xs ++ ys) = onesAdd (onesSum xs) (onesSum ys) := by
  simp only [onesSum, List.foldl_append]
  exact foldl_onesAdd_eq ys hy (onesSum xs) (onesSum_lt hx)

/-- The ones'-complement sum of a single 16-bit word is that word. -/
public theorem onesSum_singleton {w : Nat} (hw : w < 65536) : onesSum [w] = w := by
  simp [onesSum, onesAdd_zero_left hw]

/-- The ten words of a header, each two of its bytes in network order. -/
@[expose] public def words (h : Header) : List Nat :=
  [h.lead.bits.toNat * 256 + h.tos.toNat, num2 h.totalLen, num2 h.ident, num2 h.frag,
    h.ttl.toNat * 256 + h.proto.toNat, num2 h.checksum, num4 h.src / 65536, num4 h.src % 65536,
    num4 h.dst / 65536, num4 h.dst % 65536]

/-- The value of two bytes in network order is below `65536`. -/
private theorem bytes2_lt (a b : UInt8) : a.toNat * 256 + b.toNat < 65536 := by
  have := a.toNat_lt
  have := b.toNat_lt
  omega

/-- A big-endian field of two bytes holds a number below `65536`. -/
public theorem num2_lt (x : BE2) : num2 x < 65536 := by
  simpa [num2] using decodeBE_lt x.bytes.toList

/-- A big-endian field of four bytes holds a number below `2^32`. -/
public theorem num4_lt (x : BE4) : num4 x < 2 ^ 32 := by
  simpa [num4] using decodeBE_lt x.bytes.toList

/-- Every word of an IPv4 header is below `65536`. -/
public theorem words_lt (h : Header) : ∀ w ∈ words h, w < 65536 := by
  intro w hw
  simp only [words, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bytes2_lt _ _
  · exact num2_lt _
  · exact num2_lt _
  · exact num2_lt _
  · exact bytes2_lt _ _
  · exact num2_lt _
  · have := num4_lt h.src
    omega
  · exact Nat.mod_lt _ (by decide)
  · have := num4_lt h.dst
    omega
  · exact Nat.mod_lt _ (by decide)

/-- The ones'-complement sum of an IPv4 header's ten words is below `65536`. -/
public theorem onesSum_words_lt (h : Header) : onesSum (words h) < 65536 :=
  onesSum_lt (words_lt h)

/-- The ones'-complement checksum to write into `h`: the complement of the sum of `h` with its
checksum field zeroed. -/
@[expose] public def checksumOf (h : Header) : Nat :=
  65535 - onesSum (words { h with checksum := ⟨#v[0, 0]⟩ })

/-- `checksumOf` fits in a 16-bit field. -/
public theorem checksumOf_lt (h : Header) : checksumOf h < 65536 := by
  unfold checksumOf
  omega

/-- Replacing `h.checksum` by `c` leaves the ones'-complement sum equal to the sum with zero
checksum added to `num2 c`. -/
public theorem onesSum_withChecksum (h : Header) (c : BE2) :
    onesSum (words { h with checksum := c }) =
      onesAdd (onesSum (words { h with checksum := ⟨#v[0, 0]⟩ })) (num2 c) := by
  let h0 : Header := { h with checksum := ⟨#v[0, 0]⟩ }
  let prefixWords :=
    [h.lead.bits.toNat * 256 + h.tos.toNat, num2 h.totalLen, num2 h.ident, num2 h.frag,
      h.ttl.toNat * 256 + h.proto.toNat]
  let suffixWords :=
    [num4 h.src / 65536, num4 h.src % 65536, num4 h.dst / 65536, num4 h.dst % 65536]
  have hp : ∀ w ∈ prefixWords, w < 65536 := by
    intro w hw
    simp only [prefixWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact bytes2_lt _ _
    · exact num2_lt _
    · exact num2_lt _
    · exact num2_lt _
    · exact bytes2_lt _ _
  have hs : ∀ w ∈ suffixWords, w < 65536 := by
    intro w hw
    simp only [suffixWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · have := num4_lt h.src
      omega
    · exact Nat.mod_lt _ (by decide)
    · have := num4_lt h.dst
      omega
    · exact Nat.mod_lt _ (by decide)
  have hw0 : words h0 = prefixWords ++ [0] ++ suffixWords := by
    simp [words, h0, num2, decodeBE, prefixWords, suffixWords]
  have hwc : words { h with checksum := c } = prefixWords ++ [num2 c] ++ suffixWords := by
    simp [words, prefixWords, suffixWords]
  have h0_eq : onesSum (words h0) = onesAdd (onesSum prefixWords) (onesSum suffixWords) := by
    rw [hw0, onesSum_append (fun w hw => by
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with h | rfl
      · exact hp w h
      · decide) hs,
      onesSum_append hp (by simp), onesSum_singleton (by decide),
      onesAdd_zero_right (onesSum_lt hp)]
  rw [hwc, onesSum_append (fun w hw => by
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with h | rfl
    · exact hp w h
    · exact num2_lt c) hs,
    onesSum_append hp (by simp [num2_lt]), onesSum_singleton (num2_lt c), h0_eq,
    onesAdd_assoc (onesSum_lt hp) (num2_lt c) (onesSum_lt hs),
    onesAdd_comm (num2 c) (onesSum suffixWords),
    ← onesAdd_assoc (onesSum_lt hp) (onesSum_lt hs) (num2_lt c)]

/-- **IPv4 checksum verification**: a header whose checksum field holds `checksumOf h` has
ones'-complement sum `0xffff`. -/
public theorem onesSum_with_checksum (h : Header) (c : BE2) (hc : num2 c = checksumOf h) :
    onesSum (words { h with checksum := c }) = 65535 := by
  rw [onesSum_withChecksum, hc, checksumOf]
  exact onesAdd_complement (onesSum_words_lt _)

/-- The low 16 bits of a number. -/
public theorem and_65535 (n : Nat) : n &&& 65535 = n % 65536 := Nat.and_two_pow_sub_one_eq_mod n 16

set_option mp.autoProve false in
public mp def add16 (a : UInt64) (b : UInt64) requires a < 65536 ∧ b < 65536
    ensures result = onesAdd a b ∧ result < 65536 : UInt64 := do
  let s := a + b
  (s &&& wordMask) + (s >>> wordBits)

mp prove add16 by
  mp_vcgen
  all_goals simp only [add16.Pre, add16.Post, onesAdd, Scalar.toNat, Scalar.bound,
    UInt64.toNat_add, UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    and_65535, UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow] at *
  all_goals
    have hab : a.toNat + b.toNat < 18446744073709551616 := by omega
    try simp only [Nat.mod_eq_of_lt hab]
  all_goals first
    | omega
    | (have hmod := Nat.mod_lt (a.toNat + b.toNat) (by decide : 0 < 65536)
       have hdiv : (a.toNat + b.toNat) / 65536 < 2 := Nat.div_lt_of_lt_mul (by omega)
       have hsum : (a.toNat + b.toNat) % 65536 + (a.toNat + b.toNat) / 65536 <
           18446744073709551616 := by omega
       rw [Nat.mod_eq_of_lt hsum]
       exact ⟨rfl, by omega⟩)

/-- A byte shifted left by eight bits in `UInt64` does not overflow. -/
private theorem u8_mul_256_toNat (a : UInt8) :
    (a.toUInt64 * 256).toNat = a.toNat * 256 := by
  have := a.toNat_lt
  simp [UInt64.toNat_mul, UInt8.toNat_toUInt64, UInt64.reduceToNat,
    Nat.mod_eq_of_lt (by omega : a.toNat * 256 < 2 ^ 64)]

/-- Two bytes packed into a 16-bit word in `UInt64` do not overflow. -/
private theorem u8_pair_toNat (a b : UInt8) :
    (a.toUInt64 * 256 + b.toUInt64).toNat = a.toNat * 256 + b.toNat := by
  have := a.toNat_lt
  have := b.toNat_lt
  simp [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, UInt64.reduceToNat,
    Nat.mod_eq_of_lt (by omega : a.toNat * 256 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a.toNat * 256 + b.toNat < 2 ^ 64)]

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
  mp_vcgen
  all_goals try exact trivial
  all_goals
    mp_split_hyps
    simp only [add16.Pre, add16.Post, BE2.get.Post, BE4.get.Post, Scalar.toNat, Scalar.bound,
      u8_mul_256_toNat, u8_pair_toNat, UInt64.toNat_and, UInt64.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow, and_65535, UInt8.toNat_toUInt64, UInt64.reduceToNat,
      Nat.reduceMod, Nat.reducePow] at *
  case post =>
    simp only [sum.Post, onesSum, words, num2, num4, List.foldl]
    simp_all only
  all_goals try constructor
  all_goals
    have := h.lead.bits.toNat_lt
    have := h.tos.toNat_lt
    have := h.ttl.toNat_lt
    have := h.proto.toNat_lt
    have := bytes2_lt h.lead.bits h.tos
    have := bytes2_lt h.ttl h.proto
    have := show decodeBE h.src.bytes.toList < 2 ^ 32 from by simpa [num4] using num4_lt h.src
    have := show decodeBE h.dst.bytes.toList < 2 ^ 32 from by simpa [num4] using num4_lt h.dst
    (try simp_all only) <;> (first | exact trivial | omega)

/-- `Ipv4.sum` of a header whose checksum is `checksumOf h` returns `0xffff`. -/
theorem sum_with_checksum (h : Header) (c : BE2) (hc : num2 c = checksumOf h) :
    sum { h with checksum := c } = some (UInt64.ofNat 65535) := by
  obtain ⟨res, hsome, hpost⟩ := Triple.option_some (sum.spec { h with checksum := c }) trivial
  rw [hsome]
  congr 1
  apply UInt64.toNat_inj.mp
  rw [sum.Post] at hpost
  rw [hpost, onesSum_with_checksum h c hc]
  rfl

end Millipede.Examples.Ipv4

mp unit
