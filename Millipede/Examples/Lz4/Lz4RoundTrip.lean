module

public import Millipede.Examples.Lz4.Lz4Decode
public import Millipede.Examples.Lz4.Lz4Encode
public import Millipede.Examples.Lz4.Lz4Frame

/-!
# The LZ4 block codec's round trip

`encode_decode` puts the specifications of `encodeBlock` and `decodeBlock` together: a block that
`encodeBlock` wrote, handed to `decodeBlock` with an output of at least the input's length,
decompresses to the input. It holds for every table of hashes the compressor starts from, and
for any array whose first bytes are the block, because the decoder reads only the length it is
given. `encodeBlock` writes a block whenever its output has the room of `Spec.compressBound` of
its input, which its own specification says.
-/

@[expose] public section

namespace Millipede.Examples.Lz4

open Millipede

/-- Inputs and postconditions for a single-block `encodeBlock` followed by `decodeBlock`.
This is a mix of data and proof-only evidence. -/
structure BlockRoundTrip where
  /-- compressed buffer capacity -/
  n : Nat
  /-- output buffer capacity -/
  m : Nat
  /-- input slice encoded by `encodeBlock` -/
  src : Slice UInt8
  /-- destination slice passed to `encodeBlock` -/
  dst : Slice UInt8
  /-- initial hash table -/
  hashes : Vector UInt64 4096
  /-- updated hash table -/
  hashes' : Vector UInt64 4096
  /-- bytes written by `encodeBlock` -/
  dst' : Vector UInt8 dst.toList.length
  /-- compressed byte count returned by `encodeBlock` -/
  k : Nat
  /-- `encodeBlock` postcondition -/
  henc : encodeBlock.Post src hashes dst (ok k) hashes' dst'
  /-- compressed buffer handed to `decodeBlock` -/
  block : Vector UInt8 n
  /-- `block` holds the compressed bytes written by `encodeBlock` -/
  hblock : block.toList.take k = dst'.toList.take k
  /-- initial output array for `decodeBlock` -/
  out : Vector UInt8 m
  /-- output array written by `decodeBlock` -/
  out' : Vector UInt8 m
  /-- result returned by `decodeBlock` -/
  result : Result Unit Nat
  /-- output array has room for `src` -/
  hm : src.len ≤ m
  /-- `decodeBlock` postcondition -/
  hdec : decodeBlock.Post block k out result out'

theorem encode_decode (rt : BlockRoundTrip) :
    rt.result = ok rt.src.len ∧ rt.out'.toList.take rt.src.len = rt.src.toList := by
  obtain ⟨-, hd⟩ := rt.henc.2 rt.k rfl
  have hdec : Spec.decompress (rt.block.toList.take rt.k) rt.m = some rt.src.toList := by
    rw [rt.hblock]
    exact Spec.decompress_of_encodes hd rt.hm
  simpa using (rt.hdec.2 rt.src.toList).1 hdec

namespace Spec

open Millipede.Lib

/-- Decoding an 8-byte trailer succeeds with the accumulated bytes iff the checksum matches
`Spec.crc32 acc`. -/
theorem decodeBlocks_trailer (crc : Nat) (acc : List UInt8) (h : crc < fieldRange) :
    decodeBlocks (trailerBytes crc) acc = if crc = crc32 acc then some acc else none := by
  rw [decodeBlocks.eq_1]
  have hlen : ¬(trailerBytes crc).length < fieldSize := by
    rw [trailerBytes_length]
    decide
  rw [dite_eq_right hlen]
  have htake0 : (trailerBytes crc).take fieldSize = le32 0 := by
    rw [trailerBytes, List.take_left' (le32_length 0)]
  have hdrop0 : (trailerBytes crc).drop fieldSize = le32 crc := by
    rw [trailerBytes, List.drop_left' (le32_length 0)]
  have hdec0 : decodeLE ((trailerBytes crc).take fieldSize) = 0 := by
    rw [htake0, decodeLE_le32 (by decide)]
  have hdecc : decodeLE ((trailerBytes crc).drop fieldSize) = crc := by rw [hdrop0, decodeLE_le32 h]
  have hdrop_len : ((trailerBytes crc).drop fieldSize).length = fieldSize := by
    rw [hdrop0, le32_length]
  simp only [hdec0, hdecc, hdrop_len, beq_self_eq_true, Bool.true_and, ↓reduceIte, beq_iff_eq]

/-- Decoding a length-prefixed valid block followed by `rest` decodes the block and continues
with `rest` and `acc ++ raw`. -/
theorem decodeBlocks_frameBlock_append {raw comp rest acc : List UInt8}
    (hp : ValidBlockPair raw comp) :
    decodeBlocks (frameBlock comp ++ rest) acc = decodeBlocks rest (acc ++ raw) := by
  rcases hp with ⟨_, hraw_le, hcomp_pos, hcomp_le, henc⟩
  rw [decodeBlocks.eq_1]
  have hfb : frameBlock comp ++ rest = le32 comp.length ++ (comp ++ rest) := by
    simp only [frameBlock, List.append_assoc]
  have hlen_ge : ¬(frameBlock comp ++ rest).length < fieldSize := by
    rw [hfb, List.length_append, le32_length]
    omega
  rw [dite_eq_right hlen_ge]
  have htake_len : (frameBlock comp ++ rest).take fieldSize = le32 comp.length := by
    rw [hfb, List.take_left' (le32_length comp.length)]
  have hdrop_len : (frameBlock comp ++ rest).drop fieldSize = comp ++ rest := by
    rw [hfb, List.drop_left' (le32_length comp.length)]
  have hcomp_lt : comp.length < fieldRange := by
    simp only [packedMax, fieldSize, fieldRange] at *
    omega
  have hdec_len : decodeLE ((frameBlock comp ++ rest).take fieldSize) = comp.length := by
    rw [htake_len, decodeLE_le32 hcomp_lt]
  have hne0 : (comp.length == 0) = false := beq_false_of_ne (by omega)
  have hbounds : comp.length ≤ packedMax ∧ comp.length ≤ (comp ++ rest).length := by
    simp only [packedMax, fieldSize, List.length_append] at *
    omega
  have htake_comp : (comp ++ rest).take comp.length = comp := List.take_left
  have hdrop_comp : (comp ++ rest).drop comp.length = rest := List.drop_left
  have hdecomp : decompress comp blockMax = some raw := decompress_of_encodes henc hraw_le
  simp only [hdec_len, hne0, Bool.false_eq_true, ↓reduceIte, hdrop_len, ite_eq_left hbounds,
    htake_comp, hdecomp, hdrop_comp]

/-- Decoding a sequence of valid framed blocks followed by a trailer checks the trailer against
`Spec.crc32 (acc ++ pairs.flatMap Prod.fst)`. -/
theorem decodeBlocks_pairs {pairs : List (List UInt8 × List UInt8)}
    (hpairs : ∀ p ∈ pairs, ValidBlockPair p.fst p.snd) (acc : List UInt8) {crc : Nat}
    (hcrc : crc < fieldRange) :
    decodeBlocks ((pairs.map Prod.snd).flatMap frameBlock ++ trailerBytes crc) acc =
      if crc = crc32 (acc ++ pairs.flatMap Prod.fst) then some (acc ++ pairs.flatMap Prod.fst)
      else none := by
  induction pairs generalizing acc with
  | nil =>
    simp only [List.map_nil, List.flatMap_nil, List.nil_append, List.append_nil]
    exact decodeBlocks_trailer crc acc hcrc
  | cons p ps ih =>
    have hp : ValidBlockPair p.fst p.snd := hpairs p (by simp)
    have hps : ∀ q ∈ ps, ValidBlockPair q.fst q.snd := fun q hq => hpairs q (by simp [hq])
    simp only [List.map_cons, List.flatMap_cons, List.append_assoc]
    rw [decodeBlocks_frameBlock_append hp, ih hps (acc ++ p.fst)]
    simp only [List.append_assoc]

/-- Whole-frame round-trip: every valid encoded frame decodes to its original uncompressed bytes,
including CRC-32 trailer verification. -/
theorem decodeFrame_of_encodesFrame {data frame : List UInt8} (henc : EncodesFrame data frame) :
    decodeFrame frame = some data := by
  rcases henc with ⟨pairs, rfl, hpairs, rfl⟩
  rw [decodeFrame, frameBytes]
  have htake :
    (headerBytes ++ (pairs.map Prod.snd).flatMap frameBlock ++
            trailerBytes (crc32 (pairs.flatMap Prod.fst))).take
        headerSize =
      headerBytes := by
    rw [List.append_assoc, List.take_left' headerBytes_length]
  have hdrop :
    (headerBytes ++ (pairs.map Prod.snd).flatMap frameBlock ++
            trailerBytes (crc32 (pairs.flatMap Prod.fst))).drop
        headerSize =
      (pairs.map Prod.snd).flatMap frameBlock ++ trailerBytes (crc32 (pairs.flatMap Prod.fst)) := by
    rw [List.append_assoc, List.drop_left' headerBytes_length]
  rw [htake, beq_self_eq_true, ite_eq_left rfl, hdrop, decodeBlocks_pairs hpairs [] (crc32_lt _)]
  simp

/-- A frame with a valid header and valid blocks whose trailer checksum does not match
`Spec.crc32` of the uncompressed payload is rejected (`none`). -/
theorem decodeFrame_badCrc {pairs : List (List UInt8 × List UInt8)}
    (hpairs : ∀ p ∈ pairs, ValidBlockPair p.fst p.snd) {badCrc : Nat} (hlt : badCrc < fieldRange)
    (hne : badCrc ≠ crc32 (pairs.flatMap Prod.fst)) :
    decodeFrame (headerBytes ++ (pairs.map Prod.snd).flatMap frameBlock ++ trailerBytes badCrc) =
      none := by
  rw [decodeFrame]
  have htake :
    (headerBytes ++ (pairs.map Prod.snd).flatMap frameBlock ++ trailerBytes badCrc).take
        headerSize =
      headerBytes := by
    rw [List.append_assoc, List.take_left' headerBytes_length]
  have hdrop :
    (headerBytes ++ (pairs.map Prod.snd).flatMap frameBlock ++ trailerBytes badCrc).drop
        headerSize =
      (pairs.map Prod.snd).flatMap frameBlock ++ trailerBytes badCrc := by
    rw [List.append_assoc, List.drop_left' headerBytes_length]
  rw [htake, beq_self_eq_true, ite_eq_left rfl, hdrop, decodeBlocks_pairs hpairs [] hlt]
  simp [hne]

/-- A frame whose leading 8 bytes do not equal `Spec.headerBytes` is rejected (`none`). -/
theorem decodeFrame_badHeader {frame : List UInt8} (hne : frame.take headerSize ≠ headerBytes) :
    decodeFrame frame = none := by
  rw [decodeFrame]
  simp [beq_iff_eq, hne]

end Spec

open Millipede.Lib

/-- Runtime header write and check step. This is a mix of data and proof-only evidence. -/
structure HeaderRoundTrip where
  /-- initial packed buffer -/
  packed : Arr UInt8 packedMax
  /-- packed buffer after `putHeader` -/
  packed' : Arr UInt8 packedMax
  /-- byte count returned by `putHeader` -/
  n : Nat
  /-- header buffer read by `checkHeader` -/
  field : Arr UInt8 headerSize
  /-- boolean result of `checkHeader` -/
  okFlag : Bool
  /-- `putHeader` postcondition -/
  hput : putHeader.Post packed n packed'
  /-- `field` holds the header bytes written by `putHeader` -/
  hcopy : field.toList = packed'.toList.take headerSize
  /-- `checkHeader` postcondition -/
  hchk : checkHeader.Post field okFlag

/-- Runtime header round-trip: `checkHeader` accepts the bytes emitted by `putHeader`. -/
theorem putHeader_checkHeader (h : HeaderRoundTrip) : h.n = headerSize ∧ h.okFlag = true := by
  refine ⟨h.hput.1, h.hchk.mpr ?_⟩
  rw [h.hcopy, h.hput.2]

/-- Runtime single-block pack, length-read, and unpack step. This is a mix of data and
proof-only evidence. -/
structure PackUnpackBlock where
  /-- uncompressed block buffer -/
  raw : Arr UInt8 blockMax
  /-- uncompressed block length -/
  len : usize
  /-- initial compressor hash table -/
  hashes : Arr UInt64 hashCount
  /-- updated compressor hash table -/
  hashes' : Arr UInt64 hashCount
  /-- initial packed buffer -/
  packed : Arr UInt8 packedMax
  /-- packed buffer written by `packBlock` -/
  packed' : Arr UInt8 packedMax
  /-- initial encoder CRC accumulator -/
  crc : UInt64
  /-- updated encoder CRC accumulator -/
  crc' : UInt64
  /-- framed byte count returned by `packBlock` -/
  n : Nat
  /-- `len` fits in `blockMax` -/
  hle : len ≤ blockMax
  /-- `packBlock` postcondition -/
  hpack : packBlock.Post raw len hashes packed crc (ok n) hashes' packed' crc'
  /-- length field buffer passed to `blockLength` -/
  field : Arr UInt8 headerSize
  /-- block size decoded by `blockLength` -/
  size : UInt64
  /-- `field` holds the 4-byte length prefix from `packed'` -/
  hfield : field.toList.take fieldSize = packed'.toList.take fieldSize
  /-- `blockLength` postcondition -/
  hlen : blockLength.Post field (ok size)
  /-- compressed buffer passed to `unpackBlock` -/
  decBuf : Arr UInt8 packedMax
  /-- initial decoder raw buffer -/
  decRaw : Arr UInt8 blockMax
  /-- decoded raw buffer written by `unpackBlock` -/
  decRaw' : Arr UInt8 blockMax
  /-- initial decoder CRC accumulator -/
  decCrc : UInt64
  /-- updated decoder CRC accumulator -/
  decCrc' : UInt64
  /-- result returned by `unpackBlock` -/
  decRes : Result Unit Nat
  /-- `decBuf` holds the compressed payload from `packed'` -/
  hcopy : decBuf.toList.take size.toNat = (packed'.toList.drop fieldSize).take size.toNat
  /-- `unpackBlock` postcondition -/
  hunpack : unpackBlock.Post decBuf size decRaw decCrc decRes decRaw' decCrc'

/-- Runtime single-block + CRC-32 round-trip: `blockLength` recovers the compressed block length
from `packBlock`'s framed header, `unpackBlock` recovers the exact uncompressed block bytes, and
starting from equal CRC accumulators yields equal updated CRC-32 accumulators. -/
theorem pack_unpack_block (b : PackUnpackBlock) :
    fieldSize < b.n ∧
      b.n ≤ packedMax ∧
      b.size.toNat = b.n - fieldSize ∧
      b.decRes = ok b.len ∧
      b.decRaw'.toList.take b.len = b.raw.toList.take b.len ∧
      (b.decCrc = b.crc → b.decCrc' = b.crc') := by
  have hok := b.hpack.2.2 b.n rfl
  have hgt := hok.1
  have hn_le := hok.2.1
  have hcomp_len :
    ((b.packed'.toList.drop fieldSize).take (b.n - fieldSize)).length = b.n - fieldSize := by
    simp only [List.length_take, List.length_drop, Vector.length_toList, packedMax, fieldSize] at *
    omega
  have hpre_take : b.packed'.toList.take fieldSize = Spec.le32 (b.n - fieldSize) := by
    have htake_fb :
      (b.packed'.toList.take b.n).take fieldSize = b.packed'.toList.take fieldSize := by
      rw [List.take_take,
        Nat.min_eq_left
          (by
            simp only [fieldSize] at *
            omega)]
    rw [← htake_fb, hok.2.2.1, Spec.frameBlock, hcomp_len, List.take_left' (Spec.le32_length _)]
  rcases b.hlen with ⟨v, hv_eq, hv_dec, -⟩
  cases hv_eq
  have hsize_eq : b.size.toNat = b.n - fieldSize := by
    rw [hv_dec, b.hfield, hpre_take,
      Spec.decodeLE_le32
        (by
          simp only [packedMax, fieldSize, fieldRange] at *
          omega)]
  have hraw_len : (b.raw.toList.take b.len).length = b.len := by
    rw [List.length_take, Vector.length_toList]
    exact Nat.min_eq_left b.hle
  have hdecomp :
    Spec.decompress (b.decBuf.toList.take b.size.toNat) blockMax =
      some (b.raw.toList.take b.len) := by
    rw [b.hcopy, hsize_eq]
    exact
      Spec.decompress_of_encodes hok.2.2.2
        (by
          rw [hraw_len]
          exact b.hle)
  have hsize_le : b.size.toNat ≤ packedMax := by
    simp only [packedMax, fieldSize] at *
    omega
  obtain ⟨k, hk_res⟩ := b.hunpack.1.mp ⟨hsize_le, b.raw.toList.take b.len, hdecomp⟩
  have hdec_post := b.hunpack.2.1 k hk_res
  have hdecomp_out := hdec_post.2.2.1
  rw [hdecomp] at hdecomp_out
  have heq : b.decRaw'.toList.take k = b.raw.toList.take b.len := (Option.some.inj hdecomp_out).symm
  have hk_len : k = b.len := by
    have h1 : (b.decRaw'.toList.take k).length = k := by
      rw [List.length_take, Vector.length_toList]
      exact Nat.min_eq_left hdec_post.2.1
    rw [← h1, heq, hraw_len]
  refine ⟨hgt, hn_le, hsize_eq, by simpa [hk_len] using hk_res, by simpa [hk_len] using heq, ?_⟩
  intro hcrc_match
  apply UInt64.toNat_inj.mp
  rw [hdec_post.2.2.2, b.hpack.1]
  simp only [UInt64.ofNat_toNat, hcrc_match, heq]

/-- Runtime trailer write, zero-length read, and checksum verification step. This is a mix of data
and proof-only evidence. -/
structure TrailerRoundTrip where
  /-- initial packed buffer -/
  packed : Arr UInt8 packedMax
  /-- packed buffer written by `putTrailer` -/
  packed' : Arr UInt8 packedMax
  /-- encoder CRC accumulator -/
  crc : UInt64
  /-- byte count returned by `putTrailer` -/
  n : Nat
  /-- length field buffer passed to `blockLength` -/
  field : Arr UInt8 headerSize
  /-- result of `blockLength` -/
  lenRes : Result Unit UInt64
  /-- checksum buffer passed to `checkTrailer` -/
  chkBuf : Arr UInt8 packedMax
  /-- decoder CRC accumulator -/
  decCrc : UInt64
  /-- boolean result of `checkTrailer` -/
  okFlag : Bool
  /-- `putTrailer` postcondition -/
  hput : putTrailer.Post packed crc n packed'
  /-- `field` holds the leading 4 zero bytes from `packed'` -/
  hfield : field.toList.take fieldSize = packed'.toList.take fieldSize
  /-- `blockLength` postcondition -/
  hlen : blockLength.Post field lenRes
  /-- `chkBuf` holds the trailing 4 CRC bytes from `packed'` -/
  hcopy : chkBuf.toList.take fieldSize = (packed'.toList.take headerSize).drop fieldSize
  /-- `checkTrailer` postcondition -/
  hchk : checkTrailer.Post chkBuf decCrc okFlag

/-- Runtime trailer + CRC-32 round-trip: `putTrailer` emits a 0-length end-of-frame marker
followed by the complemented CRC-32 word, which `blockLength` identifies as `ok 0` and
`checkTrailer` accepts iff the checksum matches. -/
theorem putTrailer_checkTrailer (t : TrailerRoundTrip) :
    t.n = headerSize ∧
      t.lenRes = ok 0 ∧
      (t.okFlag = true ↔
        (t.decCrc.toNat ^^^ crcMask.toNat) % fieldRange =
          (t.crc.toNat ^^^ crcMask.toNat) % fieldRange) := by
  refine ⟨t.hput.1, ?_, ?_⟩
  · rcases t.hlen with ⟨v, hv_eq, hv_dec, -⟩
    have ht0 : t.packed'.toList.take fieldSize = Spec.le32 0 := by
      have htk :
        (t.packed'.toList.take headerSize).take fieldSize = t.packed'.toList.take fieldSize := by
        rw [List.take_take]
        rfl
      rw [← htk, t.hput.2, Spec.trailerBytes, List.take_left' (Spec.le32_length 0)]
    have hv0 : v.toNat = 0 := by rw [hv_dec, t.hfield, ht0, Spec.decodeLE_le32 (by decide)]
    have hv_u64 : v = 0 := UInt64.toNat_inj.mp (by simpa using hv0)
    rw [hv_eq, hv_u64]
  · have ht1 :
      (t.packed'.toList.take headerSize).drop fieldSize =
        Spec.le32 ((t.crc.toNat ^^^ crcMask.toNat) % fieldRange) := by
      rw [t.hput.2, Spec.trailerBytes, List.drop_left' (Spec.le32_length 0)]
    have hchk := t.hchk
    rw [checkTrailer.Post] at hchk
    rw [hchk, t.hcopy, ht1]
    constructor
    · intro heq
      have hdec := congrArg decodeLE heq
      rw [Spec.decodeLE_le32 (Nat.mod_lt _ (by decide)),
        Spec.decodeLE_le32 (Nat.mod_lt _ (by decide))] at hdec
      simpa [crcMask] using hdec.symm
    · intro heq
      rw [heq]

/-- A sequence of `packBlock` steps chaining the running CRC-32 accumulator across non-empty
blocks of at most `blockMax` bytes. -/
inductive FrameChain : UInt64 → List (List UInt8) → List (List UInt8) → UInt64 → Prop where
  | nil (crc : UInt64) : FrameChain crc [] [] crc
  |
  cons {crc0 crc1 crc2 : UInt64} {raw : Arr UInt8 blockMax} {len : usize}
    {hashes hashes' : Arr UInt64 hashCount} {packed packed' : Arr UInt8 packedMax} {n : Nat}
    {raws comps : List (List UInt8)} (hpos : 0 < len) (hle : len ≤ blockMax)
    (hpack : packBlock.Post raw len hashes packed crc0 (ok n) hashes' packed' crc1)
    (htail : FrameChain crc1 raws comps crc2) :
    FrameChain crc0 (raw.toList.take len :: raws)
      ((packed'.toList.drop fieldSize).take (n - fieldSize) :: comps) crc2

theorem FrameChain.crc_eq {crc0 crcEnd : UInt64} {raws comps : List (List UInt8)}
    (hc : FrameChain crc0 raws comps crcEnd) : crcEnd = crcFold crc0 raws.flatten := by
  induction hc with
  | nil crc => simp [crcFold]
  | @cons crc0 crc1 crc2 raw len hashes hashes' packed packed' n raws comps _ _ hpack _
    ih =>
    have h1 : crc1 = crcFold crc0 (raw.toList.take len) := by
      apply UInt64.toNat_inj.mp
      simpa [UInt64.ofNat_toNat] using hpack.1
    rw [ih, h1, List.flatten_cons, Spec.crcFold_append]

/-- Witness that `pairs` zips `raws` and `comps` into valid LZ4 block pairs.
This is proof-only evidence. -/
structure ValidPairList (raws comps : List (List UInt8)) (pairs : List (List UInt8 × List UInt8)) :
    Prop where
  /-- first projections recover `raws` -/
  fstEq : pairs.map Prod.fst = raws
  /-- second projections recover `comps` -/
  sndEq : pairs.map Prod.snd = comps
  /-- every pair satisfies `Spec.ValidBlockPair` -/
  valid : ∀ p ∈ pairs, Spec.ValidBlockPair p.fst p.snd

theorem FrameChain.validPairs {crc0 crcEnd : UInt64} {raws comps : List (List UInt8)}
    (hc : FrameChain crc0 raws comps crcEnd) :
    ∃ pairs : List (List UInt8 × List UInt8), ValidPairList raws comps pairs := by
  induction hc with
  | nil _ => exact ⟨[], ⟨rfl, rfl, fun _ h => by cases h⟩⟩
  | @cons _ _ _ raw len _ _ _ packed' n _ _ hpos hle hpack _
    ih =>
    obtain ⟨pairs, hp⟩ := ih
    have hok := hpack.2.2 n rfl
    have hgt := hok.1
    have hn_le := hok.2.1
    have henc := hok.2.2.2
    have hraw_len : (raw.toList.take len).length = len := by
      rw [List.length_take, Vector.length_toList]
      exact Nat.min_eq_left hle
    have hcomp_len :
      ((packed'.toList.drop fieldSize).take (n - fieldSize)).length = n - fieldSize := by
      rw [List.length_take, List.length_drop, Vector.length_toList]
      have hpm : packedMax = 66064 := rfl
      have hfs : fieldSize = 4 := rfl
      omega
    have hv :
      Spec.ValidBlockPair (raw.toList.take len)
        ((packed'.toList.drop fieldSize).take (n - fieldSize)) := by
      have hbm : blockMax = 65536 := rfl
      have hpm : packedMax = 66064 := rfl
      have hfs : fieldSize = 4 := rfl
      refine ⟨by omega, by omega, by omega, by omega, henc⟩
    refine
      ⟨(raw.toList.take len, (packed'.toList.drop fieldSize).take (n - fieldSize)) :: pairs,
        ⟨by simp [hp.fstEq], by simp [hp.sndEq], ?_⟩⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hmem
    · exact hv
    · exact hp.valid q hmem

private theorem flatMap_fst_eq_flatten_map {α β : Type} (l : List (List α × β)) :
    l.flatMap Prod.fst = (l.map Prod.fst).flatten := by induction l <;> simp_all

/-- Complete frame-encoding run: header, chained block encodings, and trailer. This is a mix of
data and proof-only evidence. -/
structure FramePackRun where
  /-- initial header buffer -/
  hdrIn : Arr UInt8 packedMax
  /-- written header buffer -/
  hdrOut : Arr UInt8 packedMax
  /-- initial trailer buffer -/
  trlIn : Arr UInt8 packedMax
  /-- written trailer buffer -/
  trlOut : Arr UInt8 packedMax
  /-- header byte count -/
  hn : Nat
  /-- trailer byte count -/
  tn : Nat
  /-- final CRC accumulator after all blocks -/
  crcEnd : UInt64
  /-- raw block payloads -/
  raws : List (List UInt8)
  /-- compressed block payloads -/
  comps : List (List UInt8)
  /-- `putHeader` postcondition -/
  hhdr : putHeader.Post hdrIn hn hdrOut
  /-- chained `packBlock` steps starting at `crcMask` -/
  hchain : FrameChain crcMask raws comps crcEnd
  /-- `putTrailer` postcondition -/
  htrl : putTrailer.Post trlIn crcEnd tn trlOut

/-- End-to-end whole-frame + CRC-32 round-trip: header bytes from `putHeader`, framed block bytes
from any `FrameChain` of `packBlock` steps starting at `crcMask`, and trailer bytes from
`putTrailer` on the final CRC accumulator satisfy `Spec.EncodesFrame` and decode back to the exact
concatenated uncompressed blocks via `Spec.decodeFrame`. -/
theorem pack_unpack_frame (run : FramePackRun) :
    let stream :=
      run.hdrOut.toList.take run.hn ++ run.comps.flatMap Spec.frameBlock ++
        run.trlOut.toList.take run.tn
    Spec.EncodesFrame run.raws.flatten stream ∧
      Spec.decodeFrame stream = some run.raws.flatten := by
  intro stream
  obtain ⟨pairs, hp⟩ := run.hchain.validPairs
  have hflat : pairs.flatMap Prod.fst = run.raws.flatten := by
    rw [flatMap_fst_eq_flatten_map, hp.fstEq]
  have hcrc : Spec.crc32 run.raws.flatten = (run.crcEnd.toNat ^^^ crcMask.toNat) % fieldRange := by
    rw [Spec.crc32, ← run.hchain.crc_eq]
  have hstream : stream = Spec.frameBytes (pairs.map Prod.snd) run.raws.flatten := by
    change
      run.hdrOut.toList.take run.hn ++ run.comps.flatMap Spec.frameBlock ++
          run.trlOut.toList.take run.tn =
        Spec.headerBytes ++ (pairs.map Prod.snd).flatMap Spec.frameBlock ++
          Spec.trailerBytes (Spec.crc32 run.raws.flatten)
    rw [run.hhdr.1, run.hhdr.2, hp.sndEq, run.htrl.1, run.htrl.2, hcrc]
  have henc : Spec.EncodesFrame run.raws.flatten stream := ⟨pairs, hflat, hp.valid, hstream⟩
  exact ⟨henc, Spec.decodeFrame_of_encodesFrame henc⟩

/-- A sequence of `blockLength` and `unpackBlock` steps chaining the running CRC-32 accumulator
across framed compressed blocks. -/
inductive UnpackChain : UInt64 → List (List UInt8) → List (List UInt8) → UInt64 → Prop where
  | nil (crc : UInt64) : UnpackChain crc [] [] crc
  |
  cons {crc0 crc1 crc2 : UInt64} {comp : List UInt8} {field : Arr UInt8 headerSize} {size : UInt64}
    {decBuf : Arr UInt8 packedMax} {decRaw decRaw' : Arr UInt8 blockMax} {k : Nat}
    {comps decRaws : List (List UInt8)}
    (hfield : field.toList.take fieldSize = Spec.le32 comp.length)
    (hlen : blockLength.Post field (ok size)) (hcopy : decBuf.toList.take size.toNat = comp)
    (hunpack : unpackBlock.Post decBuf size decRaw crc0 (ok k) decRaw' crc1)
    (htail : UnpackChain crc1 comps decRaws crc2) :
    UnpackChain crc0 (comp :: comps) (decRaw'.toList.take k :: decRaws) crc2

/-- Decoding every block of a `FrameChain` via `UnpackChain` from the same starting CRC-32
accumulator recovers the exact uncompressed blocks and produces the same final CRC-32
accumulator. -/
theorem FrameChain.unpack {crc0 encCrcEnd decCrcEnd : UInt64}
    {raws comps decRaws : List (List UInt8)} (henc : FrameChain crc0 raws comps encCrcEnd)
    (hdec : UnpackChain crc0 comps decRaws decCrcEnd) : decRaws = raws ∧ decCrcEnd = encCrcEnd := by
  induction henc generalizing decRaws with
  | nil _ =>
    cases hdec
    exact ⟨rfl, rfl⟩
  | @cons crc0 crc1 encCrcEnd raw len hashes hashes' packed packed' n raws comps _ hle hpack htail
    ih =>
    cases hdec with
    | @cons _ decCrc1 _ _ field size decBuf decRaw decRaw' k _ decRawsTail hfield hlen hcopy hunpack
      htailDec =>
      have hok := hpack.2.2 n rfl
      have hn_le := hok.2.1
      have henc := hok.2.2.2
      have hcomp_len :
        ((packed'.toList.drop fieldSize).take (n - fieldSize)).length = n - fieldSize := by
        rw [List.length_take, List.length_drop, Vector.length_toList]
        have hpm : packedMax = 66064 := rfl
        have hfs : fieldSize = 4 := rfl
        omega
      have hcomp_lt :
        ((packed'.toList.drop fieldSize).take (n - fieldSize)).length < fieldRange := by
        have hpm : packedMax = 66064 := rfl
        have hfs : fieldSize = 4 := rfl
        have hfr : fieldRange = 0x1_0000_0000 := rfl
        omega
      rcases hlen with ⟨v, hv_eq, hv_dec, -⟩
      cases hv_eq
      have hsize_eq :
        size.toNat = ((packed'.toList.drop fieldSize).take (n - fieldSize)).length := by
        rw [hv_dec, hfield, Spec.decodeLE_le32 hcomp_lt]
      have hraw_len : (raw.toList.take len).length = len := by
        rw [List.length_take, Vector.length_toList]
        exact Nat.min_eq_left hle
      have hdecomp :
        Spec.decompress (decBuf.toList.take size.toNat) blockMax = some (raw.toList.take len) := by
        rw [hcopy]
        have hraw_le : (raw.toList.take len).length ≤ blockMax := by
          rw [hraw_len]
          exact hle
        exact Spec.decompress_of_encodes henc hraw_le
      have hdec_post := hunpack.2.1 k rfl
      have hdecomp_out := hdec_post.2.2.1
      have hdec_crc := hdec_post.2.2.2
      rw [hdecomp] at hdecomp_out
      have hblock_eq : decRaw'.toList.take k = raw.toList.take len :=
        (Option.some.inj hdecomp_out).symm
      have hcrc_eq : decCrc1 = crc1 := by
        apply UInt64.toNat_inj.mp
        rw [hdec_crc, hpack.1, hblock_eq]
      subst hcrc_eq
      obtain ⟨htail_eq, hcrc_end⟩ := ih htailDec
      exact ⟨by rw [hblock_eq, htail_eq], hcrc_end⟩

/-- Complete runtime encode/decode round-trip across header, block chains, and trailer. This is a
mix of data and proof-only evidence. -/
structure FrameRuntimeRoundTrip where
  /-- header round-trip step -/
  hdr : HeaderRoundTrip
  /-- trailer round-trip step -/
  trl : TrailerRoundTrip
  /-- raw block payloads -/
  raws : List (List UInt8)
  /-- compressed block payloads -/
  comps : List (List UInt8)
  /-- decoded block payloads -/
  decRaws : List (List UInt8)
  /-- chained `packBlock` steps starting at `crcMask` and ending at `trl.crc` -/
  hchain : FrameChain crcMask raws comps trl.crc
  /-- chained `unpackBlock` steps starting at `crcMask` and ending at `trl.decCrc` -/
  hdecChain : UnpackChain crcMask comps decRaws trl.decCrc

/-- Runtime whole-frame round-trip: feeding the header from `putHeader`, the blocks from a
`FrameChain` starting at `crcMask`, and the trailer from `putTrailer` into `checkHeader`, an
`UnpackChain`, `blockLength`, and `checkTrailer` accepts the header and trailer, recovers every
uncompressed block, and sees the `0`-length end-of-frame marker. -/
theorem pack_unpack_frame_runtime (rt : FrameRuntimeRoundTrip) :
    rt.hdr.okFlag = true ∧ rt.decRaws = rt.raws ∧ rt.trl.lenRes = ok 0 ∧ rt.trl.okFlag = true := by
  obtain ⟨h2, hcrc⟩ := rt.hchain.unpack rt.hdecChain
  have h3 := putTrailer_checkTrailer rt.trl
  refine ⟨(putHeader_checkHeader rt.hdr).2, h2, h3.2.1, h3.2.2.mpr ?_⟩
  rw [hcrc]

end Millipede.Examples.Lz4
