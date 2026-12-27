module

public import Millipede.Meta

/-!
# CRC-32

`crc32` is the CRC-32 of IEEE 802.3, which Ethernet frames and formats such as gzip and LZ4 check
data with. Its table `crcTab` is computed at elaboration by `mp table` from `crcStep`, and its
contract states the result as a fold of `crcUpdate` over the bytes, whose algebraic properties
`crcFold_nil`, `crcFold_cons` and `crcFold_append_bytes` capture.
-/

set_option experimental.vcgen true

namespace Millipede.Lib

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

private theorem crcFold_take_succ (c : UInt64) (l : List UInt8) (n : Nat) (h : n < l.length) :
    crcFold c (l.take (n + 1)) = crcUpdate (crcFold c (l.take n)) l[n] := by
  simp only [crcFold, List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem crcUpdate_eq (c : UInt64) (b : UInt8) :
    crcUpdate c b = crcTab[c.toNat % 256 ^^^ b.toNat]'(Nat.xor_lt_two_pow (n := 8)
      (Nat.mod_lt _ (by decide)) b.toNat_lt) ^^^ (c >>> 8) := by
  rw [crcTab.get]
  simp only [crcUpdate, UInt8.toNat_xor, UInt64.toNat_toUInt8]

private theorem not_le_xor (n : Nat) (b : UInt8) : ¬256 ≤ n % 256 ^^^ b.toNat :=
  Nat.not_le.mpr (Nat.xor_lt_two_pow (n := 8) (Nat.mod_lt _ (by decide)) b.toNat_lt)

private theorem and_255 (n : Nat) : n &&& 255 = n % 256 := Nat.and_two_pow_sub_one_eq_mod n 8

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

end Millipede.Lib

mp unit
