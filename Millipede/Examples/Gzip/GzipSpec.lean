module

public import Millipede.Examples.Gzip.DeflateSpec

/-!
# A specification of the gzip format

A gzip file, RFC 1952, is a run of members, each a header, a DEFLATE stream and a trailer of the
CRC-32 and the length modulo `2 ^ 32` of the bytes the stream decompresses to. This module states
the format as plain Lean over the bits of the file, on top of `Spec.inflate` of `DeflateSpec`, and
nothing here runs in a compiled program.

`crc32` is the CRC of section 8 of the RFC, bit by bit. `header` reads a member's header as
section 2.3.1.2 requires of a compliant decompressor: it checks the magic, the method and the
reserved flags and skips the optional fields the flags name, without checking the header's own
CRC. `member` reads a header, a stream and a trailer, and gives the stream's bytes when the
trailer matches them, and `gunzip` reads members until the input ends.
-/

@[expose] public section

namespace Millipede.Examples.Deflate.Spec

/-! ## CRC-32 -/

/-- One bit of the CRC of section 8: the register shifts right, and when the bit shifted out is
set the reflected polynomial `0xEDB88320` is added. -/
def crcBit (c : Nat) : Nat :=
  if c % 2 = 1 then c / 2 ^^^ 0xEDB88320 else c / 2

/-- The CRC register after the byte `b`: the byte is added into its low bits, then eight bits are
shifted out. -/
def crcByte (c : Nat) (b : UInt8) : Nat :=
  Nat.repeat crcBit 8 (c ^^^ b.toNat)

/-- The CRC-32 of a list of bytes: the register starts as all ones and ends complemented. -/
def crc32 (bytes : List UInt8) : Nat :=
  bytes.foldl crcByte 0xFFFFFFFF ^^^ 0xFFFFFFFF

/-- The check value of the CRC-32 used by gzip, the CRC of the ASCII digits `123456789`. -/
theorem crc32_check : crc32 [49, 50, 51, 52, 53, 54, 55, 56, 57] = 0xCBF43926 := by decide +kernel

/-! ## Members -/

/-- The bytes up to and including the next zero byte, in at most `fuel` bytes, as a file name or a
comment ends. -/
def readZeroEnded : Nat → List Bool → Option (Taken (List UInt8))
  | 0, _ => none
  | fuel + 1, bits => do
    let b ← readBits 8 bits
    if b.value = 0 then
      some ⟨[0], b.rest⟩
    else
      do
        let more ← readZeroEnded fuel b.rest
        some ⟨b.value.toUInt8 :: more.value, more.rest⟩

/-- The flag `FEXTRA`: an extra field follows the fixed bytes. -/
def flagExtra : Nat :=
  4

/-- The flag `FNAME`: a file name ended by a zero byte follows. -/
def flagName : Nat :=
  8

/-- The flag `FCOMMENT`: a comment ended by a zero byte follows. -/
def flagComment : Nat :=
  16

/-- The flag `FHCRC`: two bytes of the header's CRC follow. -/
def flagHcrc : Nat :=
  2

/-- The reserved flags, which must be zero. -/
def flagsReserved : Nat :=
  0xE0

/-- An optional field: when `flg` has the flag `flag`, what `read` reads, and nothing otherwise. -/
def optional (flg flag : Nat) (read : List Bool → Option (Taken (List UInt8))) (bits : List Bool) :
    Option (Taken (List UInt8)) :=
  if flg &&& flag ≠ 0 then read bits else some ⟨[], bits⟩

/-- The extra field: its length `XLEN` in two bytes, then that many bytes. -/
def readExtraField (bits : List Bool) : Option (Taken (List UInt8)) := do
  let xlen ← readBytes 2 bits
  let data ← readBytes ((xlen.value.getD 0 0).toNat + 256 * (xlen.value.getD 1 0).toNat) xlen.rest
  some ⟨xlen.value ++ data.value, data.rest⟩

/-- A member's header, section 2.3: the ten fixed bytes `ID1`, `ID2`, `CM`, `FLG`, `MTIME`, `XFL`
and `OS`, then the optional fields in the order the RFC gives them. It gives the bytes of the
header. The magic must be `1f 8b`, the method 8 and the reserved flags zero. -/
def header (bits : List Bool) : Option (Taken (List UInt8)) := do
  let fixed ← readBytes 10 bits
  let flg := (fixed.value.getD 3 0).toNat
  if
      fixed.value.getD 0 0 = 31 ∧
        fixed.value.getD 1 0 = 139 ∧ fixed.value.getD 2 0 = 8 ∧ flg &&& flagsReserved = 0 then
    do
      let extra ← optional flg flagExtra readExtraField fixed.rest
      let name ← optional flg flagName (fun b => readZeroEnded (b.length + 1) b) extra.rest
      let comment ← optional flg flagComment (fun b => readZeroEnded (b.length + 1) b) name.rest
      let hcrc ← optional flg flagHcrc (readBytes 2) comment.rest
      some ⟨fixed.value ++ extra.value ++ name.value ++ comment.value, hcrc.rest⟩
  else
    none

/-- The number of four little-endian bytes. -/
def le32 (b : List UInt8) : Nat :=
  (b.getD 0 0).toNat + 2 ^ 8 * (b.getD 1 0).toNat + 2 ^ 16 * (b.getD 2 0).toNat +
    2 ^ 24 * (b.getD 3 0).toNat

/-- One member, section 2.2: a header, a DEFLATE stream from the byte after it, and from the next
byte boundary after the stream the trailer `CRC32` and `ISIZE`, which must be the CRC-32 of the
stream's bytes and their number modulo `2 ^ 32`. It gives the stream's bytes. -/
def member (bits : List Bool) : Option (Taken (List UInt8)) := do
  let h ← header bits
  let d ← inflate h.rest
  let trailer ← readBytes 8 (align d.rest)
  if le32 trailer.value = crc32 d.out ∧ le32 (trailer.value.drop 4) = d.out.length % 2 ^ 32 then
    some ⟨d.out, trailer.rest⟩
  else
    none

/-- The members of a file after `out`, in at most `fuel` members, until the input ends. -/
def members : Nat → List Bool → List UInt8 → Option (List UInt8)
  | 0, _, _ => none
  | _ + 1, [], out => some out
  | fuel + 1, bits@(_ :: _), out => do
    let m ← member bits
    members fuel m.rest (out ++ m.value)

/-- What a gzip file decompresses to: the bytes of its members in order. -/
def gunzip (file : List UInt8) : Option (List UInt8) :=
  members ((bitsOf file).length + 1) (bitsOf file) []

/-- The rules RFC 1952 sets on a member that a decompressor need not check but a compressor must
keep. This is proof-only evidence, and each field is one rule. -/
structure MemberWellFormed (bits : List Bool) : Prop where
  /-- the member reads -/
  reads : (member bits).isSome
  /-- when the flag `FHCRC` is set, the two bytes after the optional fields are the low 16 bits
  of the CRC-32 of the header before them -/
  headerCrc :
    ∀ h,
      header bits = some h →
        (h.value.getD 3 0).toNat &&& flagHcrc ≠ 0 →
        (readBytes 2 (bits.drop (8 * h.value.length))).map (fun t => le32 (t.value ++ [0, 0])) =
          some (crc32 h.value % 2 ^ 16)

end Millipede.Examples.Deflate.Spec
