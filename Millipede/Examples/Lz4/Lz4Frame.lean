module

public import Millipede.Lib.Codec
public import Millipede.Examples.Lz4.Lz4Decode
public import Millipede.Examples.Lz4.Lz4Encode
public import Millipede.Lib.Crc32

/-!
# The frame of the LZ4 programs

A frame is a header, a run of blocks and a trailer. The header is the magic number `MLZ4` and the
largest block, each a little-endian field of four bytes. Each block is the length of its LZ4
data, a little-endian field of four bytes, followed by the data, which decompresses to at most
65536 bytes. A length of zero ends the blocks, and the trailer is the CRC-32 of all the
decompressed bytes, little-endian.

The functions of this module are pure, and each takes the arrays of a reactor's root that it
needs as references: `raw` for one block of decompressed bytes, `packed` for one block as it is
on the wire, `hashes` for the compressor's table and `field` for a field the decompressor has
read. `putHeader`, `packBlock` and `putTrailer` write the parts of a frame through sticky writers
using `Millipede.Lib.Codec.stickyLE4`, and `checkHeader`, `blockLength`, `unpackBlock` and
`checkTrailer` read them through readers using `Millipede.Lib.Codec.readLE4`. The CRC is `crc32` of
`Millipede.Lib.Crc32`, over the table that `mp table` computes. Each tests the lengths it
is given rather than requiring them, except that `packBlock` requires a block of at most
`blockMax` bytes, because a caller's proof needs a bound on every size it passes. `packBlock`,
`blockLength` and `unpackBlock` return `err` where they fail.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Lz4

open Millipede Millipede.Lib

/-- The bytes of a field of a frame: a block's length, the header's two fields and the trailer. -/
public abbrev fieldSize : Nat :=
  4

/-- The numbers a field of `fieldSize` bytes holds are below this. -/
public abbrev fieldRange : Nat :=
  0x1_0000_0000

/-- The bytes of a header: the magic number and the largest block, a field each. The decompressor
reads each block's length into an array of this size too. -/
public abbrev headerSize : Nat :=
  8

/-- The capacity of the array that holds a block as it is on the wire: its length field and its
LZ4 data, which `Spec.compressBound` of `blockMax` bounds, with room to spare. -/
public abbrev packedMax : Nat :=
  66064

/-- The CRC-32's starting value and the mask of its final complement. -/
public abbrev crcMask : UInt64 :=
  0xFFFFFFFF

/-- The header of a frame: the magic number and the largest block. This is data. -/
public structure FrameHeader where
  /-- `MLZ4` -/
  magic : LE4
  /-- the most bytes a block decompresses to, `blockMax` -/
  blockMax : LE4
  deriving Data

/-- The magic number, the bytes `MLZ4` read as a little-endian number. -/
public def frameMagic : UInt64 :=
  0x345A4C4D

namespace Spec

/-- Four little-endian bytes for `v` modulo `2 ^ 32`. -/
@[expose]
public def le32 (v : Nat) : List UInt8 :=
  Parser.fmtLE fieldSize v

/-- The 8-byte LZ4 frame header: magic number `MLZ4` and `blockMax`, each 4 bytes little-endian. -/
@[expose]
public def headerBytes : List UInt8 :=
  le32 frameMagic.toNat ++ le32 blockMax

/-- The IEEE 802.3 CRC-32 of `data`, as a 32-bit unsigned integer. -/
@[expose]
public def crc32 (data : List UInt8) : Nat :=
  ((crcFold crcMask data).toNat ^^^ crcMask.toNat) % fieldRange

/-- A length-prefixed block on the wire: 4-byte little-endian length followed by compressed data. -/
@[expose]
public def frameBlock (comp : List UInt8) : List UInt8 :=
  le32 comp.length ++ comp

/-- The 8-byte trailer of an LZ4 frame: 4 zero bytes followed by the 4-byte little-endian CRC-32. -/
@[expose]
public def trailerBytes (crc : Nat) : List UInt8 :=
  le32 0 ++ le32 crc

/-- Wire bytes of a complete LZ4 frame for compressed blocks `blocks` and original bytes
`allRaw`. -/
@[expose]
public def frameBytes (blocks : List (List UInt8)) (allRaw : List UInt8) : List UInt8 :=
  headerBytes ++ blocks.flatMap frameBlock ++ trailerBytes (crc32 allRaw)

/-- A valid encoded block pair `(raw, comp)` in a frame: non-empty, `raw` fits in `blockMax`,
`comp` is non-empty and fits in `packedMax - fieldSize`, and `Encodes raw comp`. -/
@[expose]
public def ValidBlockPair (raw comp : List UInt8) : Prop :=
  0 < raw.length ∧
    raw.length ≤ blockMax ∧ 0 < comp.length ∧ comp.length ≤ packedMax - fieldSize ∧ Encodes raw comp

/-- `EncodesFrame data frame` holds when `frame` is a well-formed LZ4 frame with CRC-32 trailer
whose encoded blocks expand in order to `data`. -/
@[expose]
public def EncodesFrame (data frame : List UInt8) : Prop :=
  ∃ pairs : List (List UInt8 × List UInt8),
    pairs.flatMap Prod.fst = data ∧
      (∀ p ∈ pairs, ValidBlockPair p.1 p.2) ∧ frame = frameBytes (pairs.map Prod.snd) data

/-- Decode length-prefixed compressed blocks from `rest` onto `acc`, stopping at length `0` and
checking the 4-byte CRC-32 trailer against `crc32 acc`. -/
@[expose]
public def decodeBlocks : List UInt8 → List UInt8 → Option (List UInt8)
  | rest, acc =>
    if _h4 : rest.length < fieldSize then none
    else
      let len := decodeLE (rest.take fieldSize)
      let afterLen := rest.drop fieldSize
      if len == 0 then
        if afterLen.length == fieldSize && decodeLE afterLen == crc32 acc then some acc else none
      else
        if len ≤ packedMax ∧ len ≤ afterLen.length then
          match decompress (afterLen.take len) blockMax with
          | none => none
          | some out => decodeBlocks (afterLen.drop len) (acc ++ out)
        else none
termination_by rest _ => rest.length
decreasing_by
  have hge : fieldSize ≤ rest.length := Nat.le_of_not_lt (by assumption)
  simp only [List.length_drop, fieldSize] at hge ⊢
  omega

/-- Decode a complete LZ4 frame: verify `headerBytes` and decode the block stream and CRC-32
trailer. -/
@[expose]
public def decodeFrame (frame : List UInt8) : Option (List UInt8) :=
  if frame.take headerSize == headerBytes then decodeBlocks (frame.drop headerSize) [] else none

public theorem le32_length (v : Nat) : (le32 v).length = fieldSize :=
  Parser.length_fmtLE fieldSize v

public theorem decodeLE_le32 {v : Nat} (hv : v < fieldRange) : decodeLE (le32 v) = v := by
  have h : v < 256 ^ fieldSize := by simpa [fieldSize, fieldRange] using hv
  rw [le32, Parser.fmtLE, decodeLE_encodeLE, Nat.mod_eq_of_lt h]

private theorem toNat_div_mod_bytes (b0 b1 b2 b3 : UInt8) :
    let v := ((b3.toNat * 256 + b2.toNat) * 256 + b1.toNat) * 256 + b0.toNat
    v < 2 ^ 32 ∧ encodeLE 4 v = [b0, b1, b2, b3] := by
  intro v
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  refine ⟨by omega, ?_⟩
  simp only [encodeLE, encodeBE, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · apply UInt8.toNat_inj.mp
      simp
      omega

public theorem encodeLE_decodeLE_four {bs : List UInt8} (h : bs.length = fieldSize) :
    le32 (decodeLE bs) = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | bs⟩⟩⟩⟩ <;> simp [fieldSize] at h
  simp only [decodeLE, decodeBE, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add]
  simpa [le32, Parser.fmtLE, fieldSize] using (toNat_div_mod_bytes b0 b1 b2 b3).2

public theorem eq_le32_of_decodeLE {bs : List UInt8} {v : Nat} (hlen : bs.length = fieldSize)
    (hv : v < fieldRange) : decodeLE bs = v ↔ bs = le32 v := by
  constructor
  · intro heq
    subst heq
    exact (encodeLE_decodeLE_four hlen).symm
  · intro hbs
    subst hbs
    exact decodeLE_le32 hv

public theorem headerBytes_length : headerBytes.length = headerSize := by
  simp [headerBytes, le32_length, fieldSize, headerSize]

public theorem trailerBytes_length (crc : Nat) : (trailerBytes crc).length = headerSize := by
  simp [trailerBytes, le32_length, fieldSize, headerSize]

public theorem parse_nil : parse [] = none := by simp [parse, parseFrom]

public theorem encodes_nonempty {data block : List UInt8} (h : Encodes data block) :
    0 < block.length := by
  rcases h with ⟨_, hp, -, -⟩
  cases block with
  | nil => simp [parse_nil] at hp
  | cons _ _ => simp

public theorem compressBound_le_packed {len : Nat} (hlen : len ≤ blockMax) :
    compressBound len ≤ packedMax - fieldSize := by
  simp only [compressBound, blockMax, packedMax, fieldSize] at hlen ⊢
  omega

public theorem crc32_lt (data : List UInt8) : crc32 data < fieldRange :=
  Nat.mod_lt _ (by decide)

public theorem crcFold_append (c : UInt64) (a b : List UInt8) :
    crcFold c (a ++ b) = crcFold (crcFold c a) b :=
  List.foldl_append

end Spec

private theorem u64_toNat_mask (x : Nat) : (x ^^^ crcMask.toNat) % fieldRange < fieldRange :=
  Nat.mod_lt _ (by decide)

/-! ## Writing a frame -/

set_option mp.autoProve false in
public mp def putHeader (packed : &mut (Arr UInt8 packedMax)) ensures
  result = headerSize ∧ packed'.toList.take headerSize = Spec.headerBytes : usize := do
  let mut w := packed.stickyWriter
  Codec.stickyLE4 (&mut w) frameMagic
  Codec.stickyLE4 (&mut w) blockMax
  match w.finish with
  | ok n =>
    n
  | err _ =>
    0

mp prove putHeader by
  mp_vcgen
  all_goals
    try
      simp_all [Codec.stickyLE4.Pre, Codec.stickyLE4.Post, Window.pos, Window.end, Slice.len,
        sizeMax]
      try decide
      try omega
  case post.then.ok =>
    have hb1 := h_stickyLE4.1 h_stickyLE4.2.1.1
    have hb2 := h_stickyLE4_2.1
    rw [h_stickyLE4.2.1.2] at hb1
    rw [h_stickyLE4_2.2.1] at hb2
    refine ⟨by omega, ?_⟩
    rw [show a.toList = _ from ‹_›]
    simp only [written] at hb1 hb2
    rw [hb2, hb1]
    simp [Spec.headerBytes, Spec.le32, Parser.fmtLE, fieldSize, frameMagic, blockMax]

set_option mp.autoProve false in
mp def putLength (out : &mut [UInt8]) (k : usize) requires out.len = fieldSize ensures
  out'.toList = Spec.le32 k : Unit := do
  let mut w := out.stickyWriter
  Codec.stickyLE4 (&mut w) k.toUInt64

mp prove putLength by
  mp_vcgen
  all_goals
    try
      have := out.bounded
      simp_all [putLength.Pre, Codec.stickyLE4.Pre, Slice.len, sizeMax, UInt64.toNat_ofNat']
      try omega
  mp_case post =>
    first
    | ( have := ‹Window _ _›.inside
        refine ⟨by omega, by omega⟩)
    | ( unfold putLength.Post
        simp only [Codec.stickyLE4.Post, Window.pos, Window.end, Slice.len,
          UInt64.toNat_ofNat'] at *
        have h1 := h_stickyLE4.2.1 trivial (by omega)
        have hb := h_stickyLE4.1 h1.1
        rw [h1.2] at hb
        have htake := hb.2
        simp only [written, Spec.le32, fieldSize, *] at htake ⊢
        rw [List.take_of_length_le
            (by
              simp only [Vector.length_toList, *]
              omega)] at htake
        simpa [Nat.mod_eq_of_lt (by omega : k < 18446744073709551616)] using htake)

set_option mp.autoProve false in
public mp def putTrailer (packed : &mut (Arr UInt8 packedMax)) (crc : UInt64) ensures
  result = headerSize ∧
    packed'.toList.take headerSize = Spec.trailerBytes ((crc ^^^ crcMask.toNat) % fieldRange) :
  usize := do
  let mut w := packed.stickyWriter
  Codec.stickyLE4 (&mut w) 0
  Codec.stickyLE4 (&mut w) ((crc ^^^ crcMask) % fieldRange)
  match w.finish with
  | ok n =>
    n
  | err _ =>
    0

mp prove putTrailer by
  mp_vcgen
  all_goals
    try
      simp_all [Codec.stickyLE4.Pre, Codec.stickyLE4.Post, Window.pos, Window.end, Slice.len,
        sizeMax]
      try exact Nat.mod_lt _ (by decide)
      try omega
  case post.then.ok =>
    have hb1 := h_stickyLE4.1 h_stickyLE4.2.1.1
    have hb2 := h_stickyLE4_2.1
    rw [h_stickyLE4.2.1.2] at hb1
    rw [h_stickyLE4_2.2.1] at hb2
    refine ⟨by omega, ?_⟩
    rw [show a.toList = _ from ‹_›]
    simp only [written] at hb1 hb2
    rw [hb2, hb1]
    simp [Spec.trailerBytes, Spec.le32, Parser.fmtLE, fieldSize]

set_option mp.autoProve false in
public mp def packBlock (raw : &(Arr UInt8 blockMax)) (len : usize)
  (hashes : &mut (Arr UInt64 hashCount)) (packed : &mut (Arr UInt8 packedMax))
  (crc : &mut UInt64) requires len ≤ blockMax ensures
  crc' = (crcFold crc.toUInt64 (raw.toList.take len)).toNat ∧
    (∃ n, result = ok n) ∧
    ∀ n,
      result = ok n →
        fieldSize < n ∧
          n ≤ packedMax ∧
          packed'.toList.take n =
            Spec.frameBlock ((packed'.toList.drop fieldSize).take (n - fieldSize)) ∧
          Spec.Encodes (raw.toList.take len)
            ((packed'.toList.drop fieldSize).take (n - fieldSize)) :
  Result Unit usize := do
  let tab := crcTab.make ()
  crc := crc32 (&tab) (&raw[0...<len]) crc
  let k := try? encodeBlock (&raw[0...<len]) (&mut hashes) (&mut packed[fieldSize...<packedMax])
  putLength (&mut packed[0...<fieldSize]) k
  return ok (k + fieldSize)

/-- Normalise the full-or-prefix slice equality produced by `arr[0...<len]` into `xs = l.take len`. -/
private theorem slice_eq_take_of_ite {len n : Nat} {l xs : List UInt8} (hl : l.length = n)
    (hif : if len = n then xs = l else xs = l.take len) : xs = l.take len := by
  by_cases h : len = n
  · subst h
    simp only [↓reduceIte] at hif
    rw [hif, List.take_of_length_le (Nat.le_of_eq hl)]
  · simpa [h] using hif

/-- A `raw` prefix slice of length `len ≤ blockMax` has compressed bound within the payload
region of `packed`. -/
private theorem compressBound_slice_le_payload {len : Nat} {raw xs : List UInt8}
    (hlen : len ≤ blockMax) (hraw : raw.length = blockMax)
    (hif : if len = blockMax then xs = raw else xs = raw.take len) :
    Spec.compressBound xs.length ≤ packedMax - fieldSize := by
  have hxs := slice_eq_take_of_ite hraw hif
  rw [hxs, List.length_take, hraw, Nat.min_eq_left hlen]
  exact Spec.compressBound_le_packed hlen

mp prove packBlock by
  mp_vcgen
  all_goals
    try
      simp_all [packBlock.Pre, crc32.Pre, encodeBlock.Pre, putLength.Pre, Slice.len, sizeMax,
        List.length_take]
      try omega
      try
        grind
        done
  mp_case pre.Millipede.Lib.crcTab.make => simp [crcTab.make.Pre]
  mp_case
    pre.Millipede.Lib.crc32 =>
    have hxs := slice_eq_take_of_ite (n := blockMax) Vector.length_toList ‹_›
    simp_all [crcTab.make.Post, List.length_take]
    try omega
  mp_case pre.Millipede.Examples.Lz4.putLength.ok
    obligation.ok =>
    have hk_le := (h_encodeBlock.2 _ rfl).1
    simp_all [Slice.len, List.length_take]
    try omega
  mp_case
    post.ok =>
    try
      simp_all [sizeMax]
      grind
      done
    all_goals
      have hxs := slice_eq_take_of_ite (n := blockMax) Vector.length_toList ‹_›
      simp only [packBlock.Post, crc32.Post, encodeBlock.Post, putLength.Post] at *
      have _hdrop_nil : List.drop 66064 packed.toList = [] := by simp
      obtain ⟨_hk_le, hk_enc⟩ := h_encodeBlock.2 _ rfl
      have hk_pos : 0 < _ :=
        Nat.lt_of_lt_of_le (Spec.encodes_nonempty hk_enc) (List.length_take_le _ _)
      refine ⟨?_, ⟨_, rfl⟩, fun n hn => ?_⟩
      · rw [h_crc32]
        exact
          congrArg (fun l => (crcFold crc.toNat.toUInt64 l).toNat)
            (slice_eq_take_of_ite (n := blockMax) Vector.length_toList (by assumption))
      cases hn
      refine ⟨by omega, ?_, ?_, ?_⟩
      · simp_all [Slice.len]
        try omega
      · simp only [Nat.add_comm _ fieldSize, List.take_add]
        simp_all [Spec.frameBlock, Spec.le32_length, Slice.len, fieldSize]
      · simp_all [Nat.add_sub_cancel, List.take_of_length_le, Spec.le32_length, fieldSize]
  mp_case post.err =>
    simp only [packBlock.Post, encodeBlock.Post] at *
    exfalso
    have hcb := compressBound_slice_le_payload ‹len ≤ blockMax› Vector.length_toList ‹_›
    obtain ⟨_, hk0⟩ :=
      h_encodeBlock.1 <| by
        simpa [Slice.len, packedMax, fieldSize, List.length_take, List.length_drop,
          Vector.length_toList, ‹_ = List.take 66060 (List.drop 4 packed.toList)›] using hcb
    cases hk0

/-! ## Reading a frame -/

set_option mp.autoProve false in
public mp def checkHeader (field : &(Arr UInt8 headerSize)) ensures
  result = true ↔ field.toList = Spec.headerBytes : Bool := do
  let mut c := field.reader
  match Codec.readLE4 (&mut c) with
  | err _ =>
    return false
  | ok magic =>
    match Codec.readLE4 (&mut c) with
    | err _ =>
      return false
    | ok largest =>
      return magic == frameMagic && largest == blockMax

/-- An 8-byte header buffer equals `Spec.headerBytes` iff its two 4-byte little-endian words
decode to `frameMagic` and `blockMax`. -/
private theorem headerBytes_iff_decodeLE {bs : List UInt8} (hlen : bs.length = headerSize) :
    bs = Spec.headerBytes ↔
      decodeLE (bs.take fieldSize) = frameMagic.toNat ∧
        decodeLE (bs.drop fieldSize) = blockMax := by
  constructor
  · intro hfd
    have h1 : bs.take fieldSize = Spec.le32 frameMagic.toNat := by
      rw [hfd, Spec.headerBytes, List.take_left' (Spec.le32_length _)]
    have h2 : bs.drop fieldSize = Spec.le32 blockMax := by
      rw [hfd, Spec.headerBytes, List.drop_left' (Spec.le32_length _)]
    exact
      ⟨by rw [h1, Spec.decodeLE_le32 (by simp [frameMagic, fieldRange])], by
        rw [h2, Spec.decodeLE_le32 (by simp [blockMax, fieldRange])]⟩
  · intro ⟨h1, h2⟩
    have h1b : bs.take fieldSize = Spec.le32 frameMagic.toNat :=
      (Spec.eq_le32_of_decodeLE (by simp [hlen, headerSize, fieldSize])
            (by simp [frameMagic, fieldRange])).mp
        h1
    have h2b : bs.drop fieldSize = Spec.le32 blockMax :=
      (Spec.eq_le32_of_decodeLE (by simp [hlen, headerSize, fieldSize])
            (by simp [blockMax, fieldRange])).mp
        h2
    rw [← List.take_append_drop fieldSize bs, h1b, h2b, Spec.headerBytes]

mp prove checkHeader by
  mp_vcgen
  all_goals
    try
      simp_all [Codec.readLE4.Pre, sizeMax]
      try omega
  mp_case post.ok.ok.then =>
    have h1 := (Parser.le4_eq_some _ _ _).mp (h_readLE4.1.1 _ rfl).1
    have h2 := (Parser.le4_eq_some _ _ _).mp (h_readLE4_2.1.1 _ rfl).1
    simp only [checkHeader.Post, beq_iff_eq, Window.rest] at *
    try
      simp_all only [List.drop_zero, Nat.sub_zero,
        List.take_of_length_le (by simp : field.toList.length ≤ 8)]
    try rw [h1.2.2] at h2
    have htake4 : (field.toList.drop 4).take 4 = field.toList.drop 4 :=
      List.take_of_length_le (by simp)
    rw [htake4] at h2
    have hm : decodeLE (field.toList.take fieldSize) = frameMagic.toNat := by
      simpa [fieldSize, frameMagic] using h1.2.1
    rw [headerBytes_iff_decodeLE Vector.length_toList, ← UInt64.toNat_inj, ← h2.2.1]
    have hbmax : (65536 : UInt64).toNat = blockMax := by decide
    simp [hm, hbmax, fieldSize]
  mp_case post.ok.ok.else =>
    have h1 := (Parser.le4_eq_some _ _ _).mp (h_readLE4.1.1 _ rfl).1
    simp only [checkHeader.Post, Window.rest] at *
    try
      simp_all only [List.drop_zero, Nat.sub_zero,
        List.take_of_length_le (by simp : field.toList.length ≤ 8)]
    rw [headerBytes_iff_decodeLE Vector.length_toList]
    constructor
    · intro hf
      cases hf
    · intro ⟨hm, _⟩
      have hm_u64 := (UInt64.toNat_inj (b := frameMagic)).mp (h1.2.1.symm.trans hm)
      simp_all [frameMagic]
  mp_case post.err =>
    exfalso
    have hnone := (Parser.le4_eq_none _).mp (h_readLE4.1.2 rfl)
    simp only [Window.rest] at hnone
    simp_all only [List.drop_zero, Nat.sub_zero,
      List.take_of_length_le (by simp : field.toList.length ≤ 8), Vector.length_toList]
    try omega
  mp_case post.ok.err =>
    exfalso
    have h1 := (Parser.le4_eq_some _ _ _).mp (h_readLE4.1.1 _ rfl).1
    have hnone := (Parser.le4_eq_none _).mp (h_readLE4_2.1.2 rfl)
    simp only [Window.rest] at h1 hnone
    try
      simp_all only [List.drop_zero, Nat.sub_zero,
        List.take_of_length_le (by simp : field.toList.length ≤ 8), List.length_drop,
        Vector.length_toList]
    try omega
  all_goals grind [Window.inside, Slice.bounded]

set_option mp.autoProve false in
public mp def blockLength (field : &(Arr UInt8 headerSize)) ensures
  ∃ v : UInt64,
    result = ok v ∧ v.toNat = decodeLE (field.toList.take fieldSize) ∧ v.toNat < fieldRange :
  Result Unit UInt64 := do
  let mut c := field.reader
  return Codec.readLE4 (&mut c)

mp prove blockLength by
  mp_vcgen
  all_goals
    try
      simp_all [Codec.readLE4.Pre, sizeMax]
      try omega
  mp_case post =>
    first
    | ( have := ‹Window _ _›.inside
        omega)
    | ( have helper :
          ∀ (res : Result PUnit UInt64) (bs tail : List UInt8),
            bs.length = 8 →
              ((∀ v, res = ok v → Parser.le4 bs = some (v.toNat, tail) ∧ v.toNat < 2 ^ 32) ∧
                (res = err () → Parser.le4 bs = none)) →
              ∃ v : UInt64,
                res = ok v ∧ v.toNat = decodeLE (bs.take fieldSize) ∧ v.toNat < fieldRange := by
          intro res bs tail hlen ⟨hok, herr⟩
          cases res with
          | err _ =>
            have hnone := (Parser.le4_eq_none _).mp (herr rfl)
            omega
          | ok v =>
            obtain ⟨hp, hlt⟩ := hok v rfl
            have h1 := (Parser.le4_eq_some _ _ _).mp hp
            exact ⟨v, rfl, h1.2.1.symm, hlt⟩
        rcases h_readLE4 with ⟨hpair, _⟩
        simp only [Window.rest] at hpair
        simp_all only [List.drop_zero, Nat.sub_zero,
          List.take_of_length_le (by simp : field.toList.length ≤ 8)]
        exact helper _ field.toList _ (by simp) hpair)

private theorem decodeBlock_ok_exists {n m srcLen k : Nat} {src : Vector UInt8 n}
    {out' : Vector UInt8 m}
    (h2 :
      ∀ out : List UInt8,
        Spec.decompress (src.toList.take srcLen) m = some out ↔
          (ok k : Result Unit Nat) = ok out.length ∧ out'.toList.take out.length = out)
    (hle : k ≤ m) : Spec.decompress (src.toList.take srcLen) m = some (out'.toList.take k) :=
  (h2 (out'.toList.take k)).2 ⟨by simp [hle], by simp [hle]⟩

set_option mp.autoProve false in
public mp def unpackBlock (packed : &(Arr UInt8 packedMax)) (size : UInt64)
  (raw : &mut (Arr UInt8 blockMax)) (crc : &mut UInt64) ensures
  (size ≤ packedMax ∧ (∃ out, Spec.decompress (packed.toList.take size) blockMax = some out) ↔
      ∃ k, result = ok k) ∧
    (∀ k,
      result = ok k →
        size ≤ packedMax ∧
          k ≤ blockMax ∧
          Spec.decompress (packed.toList.take size) blockMax = some (raw'.toList.take k) ∧
          crc' = (crcFold crc.toUInt64 (raw'.toList.take k)).toNat) ∧
    (∀ e, result = err e → crc' = crc) :
  Result Unit usize := do
  if size > packedMax then
    return err ()
  let k := try? decodeBlock (&packed) size.toUsize (&mut raw)
  if k > blockMax then
    return err ()
  let tab := crcTab.make ()
  crc := crc32 (&tab) (&raw[0...<k]) crc
  return ok k

/-- Error postcondition of `unpackBlock` when `size > packedMax` or `Spec.decompress` fails. -/
private theorem unpackBlock_post_err {packed : Arr UInt8 packedMax} {size crc : UInt64}
    {raw' : Arr UInt8 blockMax}
    (hfail :
      size.toNat ≤ packedMax →
        ∀ out, Spec.decompress (packed.toList.take size.toNat) blockMax ≠ some out) :
    unpackBlock.Post packed size raw' crc (err ()) raw' crc :=
  ⟨⟨fun ⟨hle, out, hout⟩ => absurd hout (hfail hle out), fun ⟨_, h⟩ => by cases h⟩,
    (fun _ h => by cases h), fun _ _ => rfl⟩

mp prove unpackBlock by
  mp_vcgen
  all_goals
    try
      simp_all [decodeBlock.Pre, crc32.Pre, Slice.len, sizeMax, decide_eq_true_eq,
        UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]
      try omega
  mp_case pre.Millipede.Lib.crcTab.make => simp [crcTab.make.Pre]
  mp_case
    pre.Millipede.Lib.crc32 =>
    have hxs := slice_eq_take_of_ite (n := blockMax) Vector.length_toList ‹_›
    simp only [crcTab.make.Post] at h_make
    exact ⟨h_make, by simp only [hxs, List.length_take, Vector.length_toList, Nat.min_le_right]⟩
  mp_case post.then =>
    exact
      unpackBlock_post_err
        (fun hle _ _ => by
          simp only [packedMax] at hle
          omega)
  mp_case
    post.else.decodeBlock_ok.then =>
    try simp only [unpackBlock.Post, decodeBlock.Post] at *
    try rw [h_decodeBlock_ok] at h_decodeBlock
    have hle := h_decodeBlock.1 _ rfl
    omega
  mp_case post.else.decodeBlock_ok.else =>
    try simp only [decodeBlock.Post] at *
    try rw [h_decodeBlock_ok] at h_decodeBlock
    have hle := h_decodeBlock.1 _ rfl
    have hdec_out := decodeBlock_ok_exists h_decodeBlock.2 hle
    have hxs := slice_eq_take_of_ite (n := blockMax) Vector.length_toList ‹_›
    refine
      ⟨⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨by omega, _, hdec_out⟩⟩, fun k1 hk1 => ?_, fun _ he => by
        cases he⟩
    cases hk1
    simp only [crc32.Post, UInt64.ofNat_toNat] at *
    exact ⟨by omega, hle, hdec_out, by rw [h_crc32, hxs]⟩
  mp_case post.else.decodeBlock_err =>
    try simp only [decodeBlock.Post] at *
    try rw [h_decodeBlock_err] at h_decodeBlock
    exact unpackBlock_post_err (fun _ out hout => by cases ((h_decodeBlock.2 out).1 hout).1)

set_option mp.autoProve false in
public mp def checkTrailer (packed : &(Arr UInt8 packedMax)) (crc : UInt64) ensures
  result = true ↔ packed.toList.take fieldSize = Spec.le32 ((crc ^^^ crcMask.toNat) % fieldRange) :
  Bool := do
  let mut c := packed.reader
  match Codec.readLE4 (&mut c) with
  | err _ =>
    return false
  | ok check =>
    return check == (crc ^^^ crcMask) % fieldRange

mp prove checkTrailer by
  mp_vcgen
  all_goals
    try
      simp_all [Codec.readLE4.Pre, sizeMax]
      try omega
  mp_case post.ok =>
    have h1 := (Parser.le4_eq_some _ _ _).mp (h_readLE4.1.1 _ rfl).1
    simp only [checkTrailer.Post, Window.rest] at *
    try
      simp_all only [List.drop_zero, Nat.sub_zero,
        List.take_of_length_le (by simp : packed.toList.length ≤ 66064)]
    rw [beq_iff_eq, ← UInt64.toNat_inj, ← h1.2.1]
    have hr :
      UInt64.toNat ((crc ^^^ 4294967295) % 4294967296) =
        (crc.toNat ^^^ crcMask.toNat) % fieldRange := by
      rw [UInt64.toNat_mod, UInt64.toNat_xor]
      simp [crcMask, fieldRange]
    rw [hr]
    exact Spec.eq_le32_of_decodeLE (by simp [fieldSize]) (u64_toNat_mask crc.toNat)
  mp_case post.err =>
    exfalso
    have hnone := (Parser.le4_eq_none _).mp (h_readLE4.1.2 rfl)
    simp only [Window.rest] at hnone
    simp_all only [List.drop_zero, Nat.sub_zero,
      List.take_of_length_le (by simp : packed.toList.length ≤ 66064), Vector.length_toList]
    omega
  mp_case post =>
    have := ‹Window _ _›.inside
    omega

/-! ## Bundled wire-format codec -/

/-- A wire-format chunk of an LZ4 frame: the 8-byte header, a length-prefixed compressed
block, or the 8-byte end-of-frame trailer. -/
public inductive Lz4FrameChunk where
  /-- The 8-byte frame header (`MLZ4` magic + `blockMax`). -/
  | header
  /-- A length-prefixed compressed block (`le32 comp.length ++ comp`). -/
  | block (comp : List UInt8)
  /-- The 8-byte end-of-frame trailer (`le32 0 ++ le32 crc`). -/
  | trailer (crc : Nat)
  deriving DecidableEq, Repr

namespace Lz4FrameChunk

/-- Domain well-formedness for LZ4 frame chunks. -/
@[expose]
public def WellFormed : Lz4FrameChunk → Prop
  | .header => True
  | .block comp => 0 < comp.length ∧ comp.length ≤ packedMax - fieldSize
  | .trailer crc => crc < fieldRange

/-- Encode a chunk into its wire byte representation. -/
@[expose]
public def encode : Parser.Format Lz4FrameChunk
  | .header => Spec.headerBytes
  | .block comp => Spec.frameBlock comp
  | .trailer crc => Spec.trailerBytes crc

/-- Parse a single LZ4 frame chunk from the front of a byte stream. -/
@[expose]
public def parse (bs : List UInt8) : Option (Lz4FrameChunk × List UInt8) :=
  if bs.length < fieldSize then none
  else
    let tag := decodeLE (bs.take fieldSize)
    let rest := bs.drop fieldSize
    if tag == frameMagic.toNat then
      if rest.length < fieldSize then none
      else
        let bm := decodeLE (rest.take fieldSize)
        if bm == blockMax then some (.header, rest.drop fieldSize) else none
    else
      if tag == 0 then
        if rest.length < fieldSize then none
        else
          let crc := decodeLE (rest.take fieldSize)
          some (.trailer crc, rest.drop fieldSize)
      else
        if 0 < tag ∧ tag ≤ packedMax - fieldSize then
          if rest.length < tag then none else some (.block (rest.take tag), rest.drop tag)
        else none

private theorem take_four_le32 {bs : List UInt8} (h : fieldSize ≤ bs.length) :
    bs.take fieldSize = Spec.le32 (decodeLE (bs.take fieldSize)) := by
  have hlen : (bs.take fieldSize).length = fieldSize := by
    rw [List.length_take]
    omega
  exact (Spec.encodeLE_decodeLE_four hlen).symm

private theorem split_two_takes (bs : List UInt8) (n : Nat) :
    bs = bs.take fieldSize ++ ((bs.drop fieldSize).take n ++ (bs.drop fieldSize).drop n) := by
  rw [List.take_append_drop, List.take_append_drop]

private theorem parse_canonical_header {bs tail : List UInt8} {v : Lz4FrameChunk}
    (hlen : fieldSize ≤ bs.length) (hmagic : decodeLE (bs.take fieldSize) = frameMagic.toNat)
    (hp :
      (if (bs.drop fieldSize).length < fieldSize then none
        else
          if decodeLE ((bs.drop fieldSize).take fieldSize) == blockMax then
            some (Lz4FrameChunk.header, (bs.drop fieldSize).drop fieldSize)
          else none) =
        some (v, tail)) :
    bs = encode v ++ tail := by
  by_cases hrest : bs.length - fieldSize < fieldSize
  · simp only [List.length_drop, hrest, ↓reduceIte] at hp
    cases hp
  simp only [List.length_drop, hrest, ↓reduceIte] at hp
  have hrest' : fieldSize ≤ (bs.drop fieldSize).length := by
    rw [List.length_drop]
    omega
  by_cases hbm : decodeLE ((bs.drop fieldSize).take fieldSize) = blockMax
  · have htag : bs.take fieldSize = Spec.le32 frameMagic.toNat := by
      rw [← hmagic]
      exact take_four_le32 hlen
    have hbm_eq : (bs.drop fieldSize).take fieldSize = Spec.le32 blockMax := by
      rw [← hbm]
      exact take_four_le32 hrest'
    simp only [hbm, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    calc
      bs =
          bs.take fieldSize ++
            ((bs.drop fieldSize).take fieldSize ++ (bs.drop fieldSize).drop fieldSize) :=
        split_two_takes bs fieldSize
      _ =
          Spec.le32 frameMagic.toNat ++
            (Spec.le32 blockMax ++ (bs.drop fieldSize).drop fieldSize) :=
        by rw [htag, hbm_eq]
      _ = encode header ++ (bs.drop fieldSize).drop fieldSize := by
        simp [encode, Spec.headerBytes, List.append_assoc]
  · simp [hbm] at hp

private theorem parse_canonical_trailer {bs tail : List UInt8} {v : Lz4FrameChunk}
    (hlen : fieldSize ≤ bs.length) (hzero : decodeLE (bs.take fieldSize) = 0)
    (hp :
      (if (bs.drop fieldSize).length < fieldSize then none
        else
          some
            (Lz4FrameChunk.trailer (decodeLE ((bs.drop fieldSize).take fieldSize)),
              (bs.drop fieldSize).drop fieldSize)) =
        some (v, tail)) :
    bs = encode v ++ tail := by
  by_cases hrest : bs.length - fieldSize < fieldSize
  · simp only [List.length_drop, hrest, ↓reduceIte] at hp
    cases hp
  simp only [List.length_drop, hrest, ↓reduceIte] at hp
  have hrest' : fieldSize ≤ (bs.drop fieldSize).length := by
    rw [List.length_drop]
    omega
  have htag : bs.take fieldSize = Spec.le32 0 := by
    rw [← hzero]
    exact take_four_le32 hlen
  have hcrc_eq := take_four_le32 hrest'
  simp only [Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  calc
    bs =
        bs.take fieldSize ++
          ((bs.drop fieldSize).take fieldSize ++ (bs.drop fieldSize).drop fieldSize) :=
      split_two_takes bs fieldSize
    _ =
        Spec.le32 0 ++
          (Spec.le32 (decodeLE ((bs.drop fieldSize).take fieldSize)) ++
            (bs.drop fieldSize).drop fieldSize) :=
      by
      rw [htag]
      rw [← hcrc_eq]
    _ =
        encode (trailer (decodeLE ((bs.drop fieldSize).take fieldSize))) ++
          (bs.drop fieldSize).drop fieldSize :=
      by simp [encode, Spec.trailerBytes, List.append_assoc]

private theorem parse_canonical_block {bs tail : List UInt8} {v : Lz4FrameChunk}
    (hlen : fieldSize ≤ bs.length)
    (hp :
      (if (bs.drop fieldSize).length < decodeLE (bs.take fieldSize) then none
        else
          some
            (Lz4FrameChunk.block ((bs.drop fieldSize).take (decodeLE (bs.take fieldSize))),
              (bs.drop fieldSize).drop (decodeLE (bs.take fieldSize)))) =
        some (v, tail)) :
    bs = encode v ++ tail := by
  by_cases hrest : bs.length - fieldSize < decodeLE (bs.take fieldSize)
  · simp only [List.length_drop, hrest, ↓reduceIte] at hp
    cases hp
  simp only [List.length_drop, hrest, ↓reduceIte] at hp
  have hcomp_len :
    ((bs.drop fieldSize).take (decodeLE (bs.take fieldSize))).length =
      decodeLE (bs.take fieldSize) := by
    rw [List.length_take, List.length_drop]
    omega
  have htag :
    bs.take fieldSize =
      Spec.le32 ((bs.drop fieldSize).take (decodeLE (bs.take fieldSize))).length := by
    rw [hcomp_len]
    exact take_four_le32 hlen
  simp only [Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  calc
    bs =
        bs.take fieldSize ++
          ((bs.drop fieldSize).take (decodeLE (bs.take fieldSize)) ++
            (bs.drop fieldSize).drop (decodeLE (bs.take fieldSize))) :=
      split_two_takes bs (decodeLE (bs.take fieldSize))
    _ =
        Spec.le32 ((bs.drop fieldSize).take (decodeLE (bs.take fieldSize))).length ++
          ((bs.drop fieldSize).take (decodeLE (bs.take fieldSize)) ++
            (bs.drop fieldSize).drop (decodeLE (bs.take fieldSize))) :=
      by rw [← htag]
    _ =
        encode (block ((bs.drop fieldSize).take (decodeLE (bs.take fieldSize)))) ++
          (bs.drop fieldSize).drop (decodeLE (bs.take fieldSize)) :=
      by simp [encode, Spec.frameBlock, List.append_assoc]

private theorem parse_canonical : Parser.Canonical parse encode := by
  intro bs v tail hp
  simp only [parse] at hp
  by_cases hlen : bs.length < fieldSize
  · simp [hlen] at hp
  simp only [hlen, ↓reduceIte] at hp
  have hlen' : fieldSize ≤ bs.length := Nat.le_of_not_lt hlen
  by_cases hmagic : decodeLE (bs.take fieldSize) = frameMagic.toNat
  · simp only [hmagic, beq_self_eq_true, ↓reduceIte] at hp
    exact parse_canonical_header hlen' hmagic hp
  · have hmagic_b : (decodeLE (bs.take fieldSize) == frameMagic.toNat) = false :=
      beq_false_of_ne hmagic
    simp only [hmagic_b, Bool.false_eq_true, ↓reduceIte] at hp
    by_cases hzero : decodeLE (bs.take fieldSize) = 0
    · simp only [hzero, beq_self_eq_true, ↓reduceIte] at hp
      exact parse_canonical_trailer hlen' hzero hp
    · have hzero_b : (decodeLE (bs.take fieldSize) == 0) = false := beq_false_of_ne hzero
      simp only [hzero_b, Bool.false_eq_true, ↓reduceIte] at hp
      by_cases hblk :
        0 < decodeLE (bs.take fieldSize) ∧ decodeLE (bs.take fieldSize) ≤ packedMax - fieldSize
      · simp only [hblk, and_self, ↓reduceIte] at hp
        exact parse_canonical_block hlen' hp
      · simp [hblk] at hp

private theorem parse_roundTrip :
    ∀ v tail, WellFormed v → parse (encode v ++ tail) = some (v, tail) := by
  intro v tail hw
  cases v with
  | header =>
    have hmagic : frameMagic.toNat < fieldRange := by decide
    have hbm : blockMax < fieldRange := by decide
    have hlen1 : (Spec.le32 frameMagic.toNat).length = fieldSize := Spec.le32_length _
    have hlen2 : (Spec.le32 blockMax).length = fieldSize := Spec.le32_length _
    simp only [parse, encode, Spec.headerBytes, List.append_assoc]
    have htake1 :
      (Spec.le32 frameMagic.toNat ++ (Spec.le32 blockMax ++ tail)).take fieldSize =
        Spec.le32 frameMagic.toNat :=
      List.take_left' hlen1
    have hdrop1 :
      (Spec.le32 frameMagic.toNat ++ (Spec.le32 blockMax ++ tail)).drop fieldSize =
        Spec.le32 blockMax ++ tail :=
      List.drop_left' hlen1
    have htake2 : (Spec.le32 blockMax ++ tail).take fieldSize = Spec.le32 blockMax :=
      List.take_left' hlen2
    have hdrop2 : (Spec.le32 blockMax ++ tail).drop fieldSize = tail := List.drop_left' hlen2
    simp [htake1, hdrop1, Spec.decodeLE_le32 hmagic, htake2, hdrop2, Spec.decodeLE_le32 hbm, hlen1,
      hlen2]
  | trailer crc =>
    have hzero : (0 : Nat) < fieldRange := by decide
    have hne : (0 : Nat) ≠ frameMagic.toNat := by decide
    have hcrc : crc < fieldRange := hw
    have hlen1 : (Spec.le32 0).length = fieldSize := Spec.le32_length 0
    have hlen2 : (Spec.le32 crc).length = fieldSize := Spec.le32_length crc
    simp only [parse, encode, Spec.trailerBytes, List.append_assoc]
    have htake1 : (Spec.le32 0 ++ (Spec.le32 crc ++ tail)).take fieldSize = Spec.le32 0 :=
      List.take_left' hlen1
    have hdrop1 : (Spec.le32 0 ++ (Spec.le32 crc ++ tail)).drop fieldSize = Spec.le32 crc ++ tail :=
      List.drop_left' hlen1
    have htake2 : (Spec.le32 crc ++ tail).take fieldSize = Spec.le32 crc := List.take_left' hlen2
    have hdrop2 : (Spec.le32 crc ++ tail).drop fieldSize = tail := List.drop_left' hlen2
    simp [htake1, hdrop1, Spec.decodeLE_le32 hzero, hne, htake2, hdrop2, Spec.decodeLE_le32 hcrc,
      hlen1, hlen2]
  | block comp =>
    obtain ⟨hpos, hle⟩ := hw
    have hlt : comp.length < fieldRange := by
      have hpm : packedMax - fieldSize < fieldRange := by decide
      omega
    have hne1 : comp.length ≠ frameMagic.toNat := by
      have hpm : packedMax - fieldSize < frameMagic.toNat := by decide
      omega
    have hne0 : comp.length ≠ 0 := by omega
    have hlen1 : (Spec.le32 comp.length).length = fieldSize := Spec.le32_length _
    simp only [parse, encode, Spec.frameBlock, List.append_assoc]
    have htake1 :
      (Spec.le32 comp.length ++ (comp ++ tail)).take fieldSize = Spec.le32 comp.length :=
      List.take_left' hlen1
    have hdrop1 : (Spec.le32 comp.length ++ (comp ++ tail)).drop fieldSize = comp ++ tail :=
      List.drop_left' hlen1
    simp [htake1, hdrop1, Spec.decodeLE_le32 hlt, hne1, hne0, hpos, hle, hlen1]

end Lz4FrameChunk

/-- Bundled `WireCodec` for `Lz4FrameChunk` wrapping `Spec.headerBytes`, `Spec.frameBlock`,
and `Spec.trailerBytes`. -/
public def frameChunkCodec : Codec.WireCodec Lz4FrameChunk where
  WellFormed := Lz4FrameChunk.WellFormed
  encode := Lz4FrameChunk.encode
  parse := Lz4FrameChunk.parse
  canonical := Lz4FrameChunk.parse_canonical
  roundTrip := Lz4FrameChunk.parse_roundTrip

/-- First `len` bytes of `packed` hold a valid length-prefixed LZ4 block encoding `rawSlice`. -/
public abbrev FramedBlockAt (rawSlice packed : List UInt8) (len : Nat) : Prop :=
  fieldSize < len ∧
    len ≤ packedMax ∧
    packed.take len = Spec.frameBlock ((packed.drop fieldSize).take (len - fieldSize)) ∧
    Spec.Encodes rawSlice ((packed.drop fieldSize).take (len - fieldSize))

set_option mp.autoProve false in
public mp def tryPackBlock (raw : &(Arr UInt8 blockMax)) (len : usize)
  (hashes : &mut (Arr UInt64 hashCount)) (packed : &mut (Arr UInt8 packedMax))
  (crc : &mut UInt64) requires len ≤ blockMax ensures
  crc' = (crcFold crc.toUInt64 (raw.toList.take len)).toNat ∧
    FramedBlockAt (raw.toList.take len) packed'.toList result :
  usize := do
  match packBlock (&raw) len (&mut hashes) (&mut packed) (&mut crc) with
  | Result.err _ =>
    return 0
  | Result.ok n =>
    return n

mp prove tryPackBlock by
  mp_vcgen
  · exact h_pre
  · exact ⟨h_packBlock.1, h_packBlock.2.2 _ h_packBlock_ok⟩
  · obtain ⟨_, hn⟩ := h_packBlock.2.1
    rw [h_packBlock_err] at hn
    cases hn

set_option mp.autoProve false in
public mp def tryBlockLength (field : &(Arr UInt8 headerSize)) ensures
  result = decodeLE (field.toList.take fieldSize) ∧ result < fieldRange : UInt64 := do
  match blockLength (&field) with
  | Result.err _ =>
    return 0
  | Result.ok v =>
    return v

mp prove tryBlockLength by
  mp_vcgen
  all_goals try exact trivial
  · obtain ⟨_, hok, hpost⟩ := h_blockLength
    rw [h_blockLength_ok] at hok
    cases hok
    exact hpost
  · obtain ⟨_, hok, _⟩ := h_blockLength
    rw [h_blockLength_err] at hok
    cases hok

set_option mp.autoProve false in
public mp def tryUnpackBlock (packed : &(Arr UInt8 packedMax)) (size : UInt64)
  (raw : &mut (Arr UInt8 blockMax)) (crc : &mut UInt64) ensures
  (result ≤ blockMax →
      size ≤ packedMax ∧
        Spec.decompress (packed.toList.take size) blockMax = some (raw'.toList.take result) ∧
        crc' = (crcFold crc.toUInt64 (raw'.toList.take result)).toNat) ∧
    (result > blockMax → crc' = crc) :
  usize := do
  match unpackBlock (&packed) size (&mut raw) (&mut crc) with
  | Result.err _ =>
    return blockMax + 1
  | Result.ok k =>
    return k

mp prove tryUnpackBlock by
  mp_vcgen
  all_goals try exact trivial
  · have hok := h_unpackBlock.2.1 _ h_unpackBlock_ok
    refine ⟨fun _ => ⟨hok.1, hok.2.2⟩, fun hgt => ?_⟩
    have hk_le := hok.2.1
    omega
  · exact ⟨fun hle => absurd hle (by decide), fun _ => h_unpackBlock.2.2 _ h_unpackBlock_err⟩

end Millipede.Examples.Lz4

mp unit
