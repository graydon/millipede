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

theorem encode_decode {n m : Nat} {src dst : Slice UInt8} {hashes hashes' : Vector UInt64 4096}
    {dst' : Vector UInt8 dst.toList.length} {k : Nat}
    (henc : encodeBlock.Post src hashes dst (ok k) hashes' dst')
    {block : Vector UInt8 n} (hblock : block.toList.take k = dst'.toList.take k)
    {out out' : Vector UInt8 m} {result : Result Unit Nat} (hm : src.len ≤ m)
    (hdec : decodeBlock.Post block k out result out') :
    result = ok src.len ∧ out'.toList.take src.len = src.toList := by
  obtain ⟨-, hd⟩ := henc.2 k rfl
  have h := (hdec.2 src.toList).1 (by rw [hblock]; exact Spec.decompress_of_encodes hd hm)
  simpa using h

namespace Spec

open Millipede.Lib Millipede.Examples.Net Millipede.Examples.Udp

/-- Decoding an 8-byte trailer succeeds with the accumulated bytes iff the checksum matches
`Spec.crc32 acc`. -/
theorem decodeBlocks_trailer (crc : Nat) (acc : List UInt8) (h : crc < fieldRange) :
    decodeBlocks (trailerBytes crc) acc =
      if crc = crc32 acc then some acc else none := by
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
  have hdecc : decodeLE ((trailerBytes crc).drop fieldSize) = crc := by
    rw [hdrop0, decodeLE_le32 h]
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
theorem decodeBlocks_pairs (pairs : List (List UInt8 × List UInt8))
    (hpairs : ∀ p ∈ pairs, ValidBlockPair p.fst p.snd)
    (acc : List UInt8) (crc : Nat) (hcrc : crc < fieldRange) :
    decodeBlocks ((pairs.map Prod.snd).flatMap frameBlock ++ trailerBytes crc) acc =
      if crc = crc32 (acc ++ pairs.flatMap Prod.fst) then
        some (acc ++ pairs.flatMap Prod.fst)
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
theorem decodeFrame_of_encodesFrame {data frame : List UInt8}
    (henc : EncodesFrame data frame) :
    decodeFrame frame = some data := by
  rcases henc with ⟨pairs, rfl, hpairs, rfl⟩
  rw [decodeFrame, frameBytes]
  have htake : (headerBytes ++ (pairs.map Prod.snd).flatMap frameBlock ++
      trailerBytes (crc32 (pairs.flatMap Prod.fst))).take headerSize = headerBytes := by
    rw [List.append_assoc, List.take_left' headerBytes_length]
  have hdrop : (headerBytes ++ (pairs.map Prod.snd).flatMap frameBlock ++
      trailerBytes (crc32 (pairs.flatMap Prod.fst))).drop headerSize =
      (pairs.map Prod.snd).flatMap frameBlock ++
        trailerBytes (crc32 (pairs.flatMap Prod.fst)) := by
    rw [List.append_assoc, List.drop_left' headerBytes_length]
  rw [htake, beq_self_eq_true, ite_eq_left rfl, hdrop,
    decodeBlocks_pairs pairs hpairs [] _ (crc32_lt _)]
  simp

/-- A frame with a valid header and valid blocks whose trailer checksum does not match
`Spec.crc32` of the uncompressed payload is rejected (`none`). -/
theorem decodeFrame_badCrc {pairs : List (List UInt8 × List UInt8)}
    (hpairs : ∀ p ∈ pairs, ValidBlockPair p.fst p.snd)
    {badCrc : Nat} (hlt : badCrc < fieldRange)
    (hne : badCrc ≠ crc32 (pairs.flatMap Prod.fst)) :
    decodeFrame (headerBytes ++ (pairs.map Prod.snd).flatMap frameBlock ++ trailerBytes badCrc) =
      none := by
  rw [decodeFrame]
  have htake : (headerBytes ++ (pairs.map Prod.snd).flatMap frameBlock ++
      trailerBytes badCrc).take headerSize = headerBytes := by
    rw [List.append_assoc, List.take_left' headerBytes_length]
  have hdrop : (headerBytes ++ (pairs.map Prod.snd).flatMap frameBlock ++
      trailerBytes badCrc).drop headerSize =
      (pairs.map Prod.snd).flatMap frameBlock ++ trailerBytes badCrc := by
    rw [List.append_assoc, List.drop_left' headerBytes_length]
  rw [htake, beq_self_eq_true, ite_eq_left rfl, hdrop,
    decodeBlocks_pairs pairs hpairs [] badCrc hlt]
  simp [hne]

/-- A frame whose leading 8 bytes do not equal `Spec.headerBytes` is rejected (`none`). -/
theorem decodeFrame_badHeader {frame : List UInt8}
    (hne : frame.take headerSize ≠ headerBytes) :
    decodeFrame frame = none := by
  rw [decodeFrame]
  simp [beq_iff_eq, hne]

end Spec

open Millipede.Lib Millipede.Examples.Net Millipede.Examples.Udp

/-- Runtime header round-trip: `checkHeader` accepts the bytes emitted by `putHeader`. -/
theorem putHeader_checkHeader {packed packed' : Arr UInt8 packedMax} {n : Nat}
    {field : Arr UInt8 headerSize} {okFlag : Bool}
    (hput : putHeader.Post packed n packed')
    (hcopy : field.toList = packed'.toList.take headerSize)
    (hchk : checkHeader.Post field okFlag) :
    n = headerSize ∧ okFlag = true := by
  refine ⟨hput.1, hchk.mpr ?_⟩
  rw [hcopy, hput.2]

/-- Runtime single-block + CRC-32 round-trip: `blockLength` recovers the compressed block length
from `packBlock`'s framed header, `unpackBlock` recovers the exact uncompressed block bytes, and
starting from equal CRC accumulators yields equal updated CRC-32 accumulators. -/
theorem pack_unpack_block {raw : Arr UInt8 blockMax} {len : usize}
    {hashes hashes' : Arr UInt64 hashCount} {packed packed' : Arr UInt8 packedMax}
    {crc crc' : UInt64} {res : Result Unit Nat} {n : Nat}
    (hle : len ≤ blockMax)
    (hpack : packBlock.Post raw len hashes packed crc res hashes' packed' crc')
    (hres : res = ok n)
    {field : Arr UInt8 headerSize} {lenRes : Result Unit UInt64}
    (hfield : field.toList.take fieldSize = packed'.toList.take fieldSize)
    (hlen : blockLength.Post field lenRes)
    {decBuf : Arr UInt8 packedMax} {size : UInt64}
    {decRaw decRaw' : Arr UInt8 blockMax} {decCrc decCrc' : UInt64}
    {decRes : Result Unit Nat}
    (hsize : lenRes = ok size)
    (hcopy : decBuf.toList.take size.toNat = (packed'.toList.drop fieldSize).take size.toNat)
    (hunpack : unpackBlock.Post decBuf size decRaw decCrc decRes decRaw' decCrc') :
    fieldSize < n ∧ n ≤ packedMax ∧ size.toNat = n - fieldSize ∧
      decRes = ok len ∧ decRaw'.toList.take len = raw.toList.take len ∧
      (decCrc = crc → decCrc' = crc') := by
  rcases hpack with ⟨hcrc_eq, -, hok⟩
  obtain ⟨hgt, hn_le, hframe, henc⟩ := hok n hres
  have hk_lt : n - fieldSize < fieldRange := by
    have hpm : packedMax = 66064 := rfl
    have hfs : fieldSize = 4 := rfl
    have hfr : fieldRange = 0x1_0000_0000 := rfl
    omega
  have hcomp_len :
      ((packed'.toList.drop fieldSize).take (n - fieldSize)).length = n - fieldSize := by
    rw [List.length_take, List.length_drop, Vector.length_toList]
    have hpm : packedMax = 66064 := rfl
    have hfs : fieldSize = 4 := rfl
    omega
  have hpre_take : packed'.toList.take fieldSize = Spec.le32 (n - fieldSize) := by
    have hfs : fieldSize = 4 := rfl
    have htake_fb : (packed'.toList.take n).take fieldSize = packed'.toList.take fieldSize := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [← htake_fb, hframe, Spec.frameBlock, hcomp_len, List.take_left' (Spec.le32_length _)]
  rcases hlen with ⟨v, hv_eq, hv_dec, -⟩
  rw [hsize] at hv_eq
  cases hv_eq
  have hsize_eq : size.toNat = n - fieldSize := by
    rw [hv_dec, hfield, hpre_take, Spec.decodeLE_le32 hk_lt]
  have hraw_len : (raw.toList.take len).length = len := by
    rw [List.length_take, Vector.length_toList]
    exact Nat.min_eq_left hle
  have hdecomp : Spec.decompress (decBuf.toList.take size.toNat) blockMax =
      some (raw.toList.take len) := by
    rw [hcopy, hsize_eq]
    exact Spec.decompress_of_encodes henc (by rw [hraw_len]; exact hle)
  have hsize_le : size.toNat ≤ packedMax := by
    have hpm : packedMax = 66064 := rfl
    have hfs : fieldSize = 4 := rfl
    omega
  obtain ⟨k, hk_res⟩ := hunpack.1.mp ⟨hsize_le, raw.toList.take len, hdecomp⟩
  obtain ⟨_, hk_le, hdecomp_out, hdec_crc⟩ := hunpack.2.1 k hk_res
  rw [hdecomp] at hdecomp_out
  have heq : decRaw'.toList.take k = raw.toList.take len := (Option.some.inj hdecomp_out).symm
  have hdec_take_len : (decRaw'.toList.take k).length = k := by
    rw [List.length_take, Vector.length_toList]
    exact Nat.min_eq_left hk_le
  have hk_len : k = len := by rw [← hdec_take_len, heq, hraw_len]
  refine ⟨hgt, hn_le, hsize_eq, ?_, ?_, ?_⟩
  · simpa [hk_len] using hk_res
  · simpa [hk_len] using heq
  · intro hcrc_match
    apply UInt64.toNat_inj.mp
    rw [hdec_crc, hcrc_eq]
    simp only [UInt64.ofNat_toNat, hcrc_match, heq]

/-- Runtime trailer + CRC-32 round-trip: `putTrailer` emits a 0-length end-of-frame marker
followed by the complemented CRC-32 word, which `blockLength` identifies as `ok 0` and
`checkTrailer` accepts iff the checksum matches. -/
theorem putTrailer_checkTrailer {packed packed' : Arr UInt8 packedMax} {crc : UInt64} {n : Nat}
    {field : Arr UInt8 headerSize} {lenRes : Result Unit UInt64}
    {chkBuf : Arr UInt8 packedMax} {decCrc : UInt64} {okFlag : Bool}
    (hput : putTrailer.Post packed crc n packed')
    (hfield : field.toList.take fieldSize = packed'.toList.take fieldSize)
    (hlen : blockLength.Post field lenRes)
    (hcopy : chkBuf.toList.take fieldSize = (packed'.toList.take headerSize).drop fieldSize)
    (hchk : checkTrailer.Post chkBuf decCrc okFlag) :
    n = headerSize ∧ lenRes = ok 0 ∧
      (okFlag = true ↔
        (decCrc.toNat ^^^ crcMask.toNat) % fieldRange =
          (crc.toNat ^^^ crcMask.toNat) % fieldRange) := by
  refine ⟨hput.1, ?_, ?_⟩
  · rcases hlen with ⟨v, hv_eq, hv_dec, -⟩
    have ht0 : packed'.toList.take fieldSize = Spec.le32 0 := by
      have htk :
          (packed'.toList.take headerSize).take fieldSize = packed'.toList.take fieldSize := by
        rw [List.take_take]
        rfl
      rw [← htk, hput.2, Spec.trailerBytes, List.take_left' (Spec.le32_length 0)]
    have hv0 : v.toNat = 0 := by
      rw [hv_dec, hfield, ht0, Spec.decodeLE_le32 (by decide)]
    have hv_u64 : v = 0 := UInt64.toNat_inj.mp (by simpa using hv0)
    rw [hv_eq, hv_u64]
  · have ht1 : (packed'.toList.take headerSize).drop fieldSize =
        Spec.le32 ((crc.toNat ^^^ crcMask.toNat) % fieldRange) := by
      rw [hput.2, Spec.trailerBytes, List.drop_left' (Spec.le32_length 0)]
    rw [checkTrailer.Post] at hchk
    rw [hchk, hcopy, ht1]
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
  | cons {crc0 crc1 crc2 : UInt64} {raw : Arr UInt8 blockMax} {len : usize}
      {hashes hashes' : Arr UInt64 hashCount} {packed packed' : Arr UInt8 packedMax} {n : Nat}
      {raws comps : List (List UInt8)}
      (hpos : 0 < len) (hle : len ≤ blockMax)
      (hpack : packBlock.Post raw len hashes packed crc0 (ok n) hashes' packed' crc1)
      (htail : FrameChain crc1 raws comps crc2) :
      FrameChain crc0 (raw.toList.take len :: raws)
        ((packed'.toList.drop fieldSize).take (n - fieldSize) :: comps) crc2

theorem FrameChain.crc_eq {crc0 crcEnd : UInt64} {raws comps : List (List UInt8)}
    (hc : FrameChain crc0 raws comps crcEnd) :
    crcEnd = crcFold crc0 raws.flatten := by
  induction hc with
  | nil crc => simp [crcFold]
  | @cons crc0 crc1 crc2 raw len hashes hashes' packed packed' n raws comps _ _ hpack _ ih =>
    have h1 : crc1 = crcFold crc0 (raw.toList.take len) := by
      apply UInt64.toNat_inj.mp
      simpa [UInt64.ofNat_toNat] using hpack.1
    rw [ih, h1, List.flatten_cons, Spec.crcFold_append]

theorem FrameChain.validPairs {crc0 crcEnd : UInt64} {raws comps : List (List UInt8)}
    (hc : FrameChain crc0 raws comps crcEnd) :
    ∃ pairs : List (List UInt8 × List UInt8),
      pairs.map Prod.fst = raws ∧ pairs.map Prod.snd = comps ∧
      ∀ p ∈ pairs, Spec.ValidBlockPair p.fst p.snd := by
  induction hc with
  | nil _ => exact ⟨[], rfl, rfl, fun _ h => by cases h⟩
  | @cons _ _ _ raw len _ _ _ packed' n _ _ hpos hle hpack _ ih =>
    obtain ⟨pairs, hf, hs, hp⟩ := ih
    obtain ⟨hgt, hn_le, _, henc⟩ := hpack.2.2 n rfl
    have hraw_len : (raw.toList.take len).length = len := by
      rw [List.length_take, Vector.length_toList]
      exact Nat.min_eq_left hle
    have hcomp_len :
        ((packed'.toList.drop fieldSize).take (n - fieldSize)).length = n - fieldSize := by
      rw [List.length_take, List.length_drop, Vector.length_toList]
      have hpm : packedMax = 66064 := rfl
      have hfs : fieldSize = 4 := rfl
      omega
    have hv : Spec.ValidBlockPair (raw.toList.take len)
        ((packed'.toList.drop fieldSize).take (n - fieldSize)) := by
      have hbm : blockMax = 65536 := rfl
      have hpm : packedMax = 66064 := rfl
      have hfs : fieldSize = 4 := rfl
      refine ⟨by omega, by omega, by omega, by omega, henc⟩
    refine ⟨(raw.toList.take len, (packed'.toList.drop fieldSize).take (n - fieldSize)) :: pairs,
      by simp [hf], by simp [hs], ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hmem
    · exact hv
    · exact hp q hmem

private theorem flatMap_fst_eq_flatten_map {α β : Type} (l : List (List α × β)) :
    l.flatMap Prod.fst = (l.map Prod.fst).flatten := by
  induction l <;> simp_all

/-- End-to-end whole-frame + CRC-32 round-trip: header bytes from `putHeader`, framed block bytes
from any `FrameChain` of `packBlock` steps starting at `crcMask`, and trailer bytes from
`putTrailer` on the final CRC accumulator satisfy `Spec.EncodesFrame`, decode back to the exact
concatenated uncompressed blocks via `Spec.decodeFrame`, and verify cleanly under `checkHeader`,
`blockLength` (`0`), and `checkTrailer`. -/
theorem pack_unpack_frame {hdrIn hdrOut trlIn trlOut : Arr UInt8 packedMax}
    {hn tn : Nat} {crcEnd : UInt64} {raws comps : List (List UInt8)}
    (hhdr : putHeader.Post hdrIn hn hdrOut)
    (hchain : FrameChain crcMask raws comps crcEnd)
    (htrl : putTrailer.Post trlIn crcEnd tn trlOut) :
    let stream := hdrOut.toList.take hn ++ comps.flatMap Spec.frameBlock ++ trlOut.toList.take tn
    Spec.EncodesFrame raws.flatten stream ∧ Spec.decodeFrame stream = some raws.flatten := by
  intro stream
  obtain ⟨pairs, hf, hs, hp⟩ := hchain.validPairs
  have hflat : pairs.flatMap Prod.fst = raws.flatten := by
    rw [flatMap_fst_eq_flatten_map, hf]
  have hcrc : Spec.crc32 raws.flatten = (crcEnd.toNat ^^^ crcMask.toNat) % fieldRange := by
    rw [Spec.crc32, ← hchain.crc_eq]
  have hstream : stream = Spec.frameBytes (pairs.map Prod.snd) raws.flatten := by
    change hdrOut.toList.take hn ++ comps.flatMap Spec.frameBlock ++ trlOut.toList.take tn =
      Spec.headerBytes ++ (pairs.map Prod.snd).flatMap Spec.frameBlock ++
        Spec.trailerBytes (Spec.crc32 raws.flatten)
    rw [hhdr.1, hhdr.2, hs, htrl.1, htrl.2, hcrc]
  have henc : Spec.EncodesFrame raws.flatten stream := ⟨pairs, hflat, hp, hstream⟩
  exact ⟨henc, Spec.decodeFrame_of_encodesFrame henc⟩

/-- A sequence of `blockLength` and `unpackBlock` steps chaining the running CRC-32 accumulator
across framed compressed blocks. -/
inductive UnpackChain : UInt64 → List (List UInt8) → List (List UInt8) → UInt64 → Prop where
  | nil (crc : UInt64) : UnpackChain crc [] [] crc
  | cons {crc0 crc1 crc2 : UInt64} {comp : List UInt8}
      {field : Arr UInt8 headerSize} {size : UInt64}
      {decBuf : Arr UInt8 packedMax} {decRaw decRaw' : Arr UInt8 blockMax} {k : Nat}
      {comps decRaws : List (List UInt8)}
      (hfield : field.toList.take fieldSize = Spec.le32 comp.length)
      (hlen : blockLength.Post field (ok size))
      (hcopy : decBuf.toList.take size.toNat = comp)
      (hunpack : unpackBlock.Post decBuf size decRaw crc0 (ok k) decRaw' crc1)
      (htail : UnpackChain crc1 comps decRaws crc2) :
      UnpackChain crc0 (comp :: comps) (decRaw'.toList.take k :: decRaws) crc2

/-- Decoding every block of a `FrameChain` via `UnpackChain` from the same starting CRC-32
accumulator recovers the exact uncompressed blocks and produces the same final CRC-32
accumulator. -/
theorem FrameChain.unpack {crc0 encCrcEnd decCrcEnd : UInt64}
    {raws comps decRaws : List (List UInt8)}
    (henc : FrameChain crc0 raws comps encCrcEnd)
    (hdec : UnpackChain crc0 comps decRaws decCrcEnd) :
    decRaws = raws ∧ decCrcEnd = encCrcEnd := by
  induction henc generalizing decRaws with
  | nil _ =>
    cases hdec
    exact ⟨rfl, rfl⟩
  | @cons crc0 crc1 encCrcEnd raw len hashes hashes' packed packed' n raws comps
      _ hle hpack htail ih =>
    cases hdec with
    | @cons _ decCrc1 _ _ field size decBuf decRaw decRaw' k _ decRawsTail
        hfield hlen hcopy hunpack htailDec =>
      obtain ⟨_, hn_le, _, henc⟩ := hpack.2.2 n rfl
      have hcomp_len :
          ((packed'.toList.drop fieldSize).take (n - fieldSize)).length = n - fieldSize := by
        rw [List.length_take, List.length_drop, Vector.length_toList]
        have hpm : packedMax = 66064 := rfl
        have hfs : fieldSize = 4 := rfl
        omega
      have hcomp_lt : ((packed'.toList.drop fieldSize).take (n - fieldSize)).length <
          fieldRange := by
        have hpm : packedMax = 66064 := rfl
        have hfs : fieldSize = 4 := rfl
        have hfr : fieldRange = 0x1_0000_0000 := rfl
        omega
      rcases hlen with ⟨v, hv_eq, hv_dec, -⟩
      cases hv_eq
      have hsize_eq : size.toNat =
          ((packed'.toList.drop fieldSize).take (n - fieldSize)).length := by
        rw [hv_dec, hfield, Spec.decodeLE_le32 hcomp_lt]
      have hraw_len : (raw.toList.take len).length = len := by
        rw [List.length_take, Vector.length_toList]
        exact Nat.min_eq_left hle
      have hdecomp : Spec.decompress (decBuf.toList.take size.toNat) blockMax =
          some (raw.toList.take len) := by
        rw [hcopy]
        exact Spec.decompress_of_encodes henc (by rw [hraw_len]; exact hle)
      obtain ⟨_, _, hdecomp_out, hdec_crc⟩ := hunpack.2.1 k rfl
      rw [hdecomp] at hdecomp_out
      have hblock_eq : decRaw'.toList.take k = raw.toList.take len :=
        (Option.some.inj hdecomp_out).symm
      have hcrc_eq : decCrc1 = crc1 := by
        apply UInt64.toNat_inj.mp
        rw [hdec_crc, hpack.1, hblock_eq]
      subst hcrc_eq
      obtain ⟨htail_eq, hcrc_end⟩ := ih htailDec
      exact ⟨by rw [hblock_eq, htail_eq], hcrc_end⟩

/-- Runtime whole-frame round-trip: feeding the header from `putHeader`, the blocks from a
`FrameChain` starting at `crcMask`, and the trailer from `putTrailer` into `checkHeader`, an
`UnpackChain`, `blockLength`, and `checkTrailer` accepts the header and trailer, recovers every
uncompressed block, and sees the `0`-length end-of-frame marker. -/
theorem pack_unpack_frame_runtime {hdrIn hdrOut trlIn trlOut : Arr UInt8 packedMax}
    {hn tn : Nat} {encCrcEnd decCrcEnd : UInt64} {raws comps decRaws : List (List UInt8)}
    (hhdr : putHeader.Post hdrIn hn hdrOut)
    (hchain : FrameChain crcMask raws comps encCrcEnd)
    (htrl : putTrailer.Post trlIn encCrcEnd tn trlOut)
    {hdrField : Arr UInt8 headerSize} {hdrOk : Bool}
    (hhdrCopy : hdrField.toList = hdrOut.toList.take headerSize)
    (hchkHdr : checkHeader.Post hdrField hdrOk)
    (hdecChain : UnpackChain crcMask comps decRaws decCrcEnd)
    {trlField : Arr UInt8 headerSize} {trlLenRes : Result Unit UInt64}
    {chkBuf : Arr UInt8 packedMax} {trlOk : Bool}
    (htrlField : trlField.toList.take fieldSize = trlOut.toList.take fieldSize)
    (htrlLen : blockLength.Post trlField trlLenRes)
    (htrlCopy : chkBuf.toList.take fieldSize = (trlOut.toList.take headerSize).drop fieldSize)
    (hchkTrl : checkTrailer.Post chkBuf decCrcEnd trlOk) :
    hdrOk = true ∧ decRaws = raws ∧ trlLenRes = ok 0 ∧ trlOk = true := by
  have h1 := (putHeader_checkHeader hhdr hhdrCopy hchkHdr).2
  obtain ⟨h2, hcrc⟩ := hchain.unpack hdecChain
  have h3 := putTrailer_checkTrailer htrl htrlField htrlLen htrlCopy hchkTrl
  refine ⟨h1, h2, h3.2.1, h3.2.2.mpr ?_⟩
  rw [hcrc]

end Millipede.Examples.Lz4
