module

public import Millipede.Lib.Codec
public import Millipede.Examples.Lz4.Lz4Decode
public import Millipede.Examples.Lz4.Lz4Encode
public import Millipede.Examples.Net.Udp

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
`Millipede.Examples.Net.Udp`, over the table that `mp table` computes. Each tests the lengths it
is given rather than requiring them, except that `packBlock` requires a block of at most
`blockMax` bytes, because a caller's proof needs a bound on every size it passes. `packBlock`,
`blockLength` and `unpackBlock` return `err` where they fail.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Lz4

open Millipede Millipede.Lib Millipede.Examples.Udp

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
  let k :=
    try
      encodeBlock (&raw[0...<len]) (&mut hashes) (&mut packed[fieldSize...<packedMax])
  putLength (&mut packed[0...<fieldSize]) k
  return ok (k + fieldSize)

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
  mp_case pre.Millipede.Examples.Udp.crcTab.make => simp [crcTab.make.Pre]
  mp_case pre.Millipede.Examples.Udp.crc32 =>
    simp_all [crcTab.make.Post]
    by_cases _hlen : len = 65536
    · simp_all
      try omega
    · simp_all [List.length_take]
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
      try simp only [packBlock.Post, crc32.Post, encodeBlock.Post, putLength.Post] at *
      have hcb : Spec.compressBound len ≤ packedMax - fieldSize := Spec.compressBound_le_packed ‹_›
      by_cases hlen : len = 65536 <;> simp only [hlen, ↓reduceIte] at *
      all_goals
        have _hdrop_nil : List.drop 66064 packed.toList = [] := by simp
        obtain ⟨_k0, _hk0⟩ :=
          h_encodeBlock.1 <| by
            simp only [Slice.len]
            simp only [*, Vector.length_toList, List.length_take, List.length_drop]
            try simp only [Nat.min_eq_left (by omega : len ≤ 65536)]
            try exact hcb
            try simpa [packedMax, fieldSize] using hcb
        obtain ⟨_hk_le, hk_enc⟩ := h_encodeBlock.2 _ rfl
        have hk_ne := Spec.encodes_nonempty hk_enc
        have hk_pos : 0 < _ := Nat.lt_of_lt_of_le hk_ne (List.length_take_le _ _)
        refine ⟨by simp_all [List.take_of_length_le], ⟨_, rfl⟩, fun n hn => ?_⟩
        cases hn
        refine ⟨by omega, ?_, ?_, ?_⟩
        · simp_all [Slice.len]
          try omega
        · simp only [Nat.add_comm _ fieldSize, List.take_add]
          simp_all [Spec.frameBlock, Spec.le32_length, Slice.len, fieldSize]
        · simp_all [Nat.add_sub_cancel, List.take_of_length_le, Spec.le32_length, fieldSize]
  mp_case post.err =>
    try simp only [packBlock.Post, encodeBlock.Post] at *
    exfalso
    have hcb : Spec.compressBound len ≤ packedMax - fieldSize := Spec.compressBound_le_packed ‹_›
    by_cases hlen : len = 65536 <;> simp only [hlen, ↓reduceIte] at *
    all_goals
      obtain ⟨k0, hk0⟩ :=
        h_encodeBlock.1 <| by
          simp only [Slice.len]
          simp only [*, Vector.length_toList, List.length_take, List.length_drop]
          try simp only [Nat.min_eq_left (by omega : len ≤ 65536)]
          try exact hcb
          try simpa [packedMax, fieldSize] using hcb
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
    have hm_dec : decodeLE (field.toList.take fieldSize) = frameMagic.toNat := by
      simpa [fieldSize, frameMagic] using h1.2.1
    rw [← UInt64.toNat_inj, ← h2.2.1]
    have hbmax : (65536 : UInt64).toNat = blockMax := by decide
    rw [hbmax]
    constructor
    · intro hl
      have h1b : field.toList.take fieldSize = Spec.le32 frameMagic.toNat :=
        (Spec.eq_le32_of_decodeLE (by simp [fieldSize]) (by simp [frameMagic, fieldRange])).mp
          hm_dec
      have h2b : field.toList.drop fieldSize = Spec.le32 blockMax :=
        (Spec.eq_le32_of_decodeLE (by simp [fieldSize]) (by simp [blockMax, fieldRange])).mp hl
      rw [← List.take_append_drop fieldSize field.toList, h1b, h2b, Spec.headerBytes]
    · intro hfd
      have h2b : field.toList.drop 4 = Spec.le32 blockMax := by
        rw [hfd, Spec.headerBytes, ← show fieldSize = 4 from rfl,
          List.drop_left' (Spec.le32_length _)]
      rw [h2b, Spec.decodeLE_le32 (by simp [blockMax, fieldRange])]
  mp_case post.ok.ok.else =>
    have h1 := (Parser.le4_eq_some _ _ _).mp (h_readLE4.1.1 _ rfl).1
    simp only [checkHeader.Post, Window.rest] at *
    try
      simp_all only [List.drop_zero, Nat.sub_zero,
        List.take_of_length_le (by simp : field.toList.length ≤ 8)]
    constructor
    · intro hf
      cases hf
    · intro hfd
      exfalso
      have h1b : field.toList.take 4 = Spec.le32 frameMagic.toNat := by
        rw [hfd, Spec.headerBytes, ← show fieldSize = 4 from rfl,
          List.take_left' (Spec.le32_length _)]
      have hm_u64 :=
        (UInt64.toNat_inj (b := frameMagic)).mp
          (h1.2.1.symm.trans
            ((congrArg decodeLE h1b).trans (Spec.decodeLE_le32 (by simp [frameMagic, fieldRange]))))
      simp_all [frameMagic]
  mp_case post.err =>
    exfalso
    have hnone := (Parser.le4_eq_none _).mp (h_readLE4.1.2 rfl)
    simp only [Window.rest] at hnone
    simp_all only [List.drop_zero, Nat.sub_zero,
      List.take_of_length_le (by simp : field.toList.length ≤ 8), Vector.length_toList]
    omega
  mp_case post.ok.err =>
    exfalso
    have h1 := (Parser.le4_eq_some _ _ _).mp (h_readLE4.1.1 _ rfl).1
    have hnone := (Parser.le4_eq_none _).mp (h_readLE4_2.1.2 rfl)
    simp only [Window.rest] at h1 hnone
    try
      simp_all only [List.drop_zero, Nat.sub_zero,
        List.take_of_length_le (by simp : field.toList.length ≤ 8), List.length_drop,
        Vector.length_toList]
    omega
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

private theorem decodeBlock_ok_exists {n m : Nat} {src : Vector UInt8 n} {srcLen : Nat}
    {out' : Vector UInt8 m} {res : Result Unit Nat} {k : Nat}
    (h2 :
      ∀ out : List UInt8,
        Spec.decompress (src.toList.take srcLen) m = some out ↔
          res = ok out.length ∧ out'.toList.take out.length = out)
    (hres : res = ok k) (hle : k ≤ m) :
    Spec.decompress (src.toList.take srcLen) m = some (out'.toList.take k) := by
  subst hres
  exact (h2 (out'.toList.take k)).2 ⟨by simp [hle], by simp [hle]⟩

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
  let k :=
    try
      decodeBlock (&packed) size.toUsize (&mut raw)
  if k > blockMax then
    return err ()
  let tab := crcTab.make ()
  crc := crc32 (&tab) (&raw[0...<k]) crc
  return ok k

mp prove unpackBlock by
  mp_vcgen
  all_goals
    try
      simp_all [decodeBlock.Pre, crc32.Pre, Slice.len, sizeMax, decide_eq_true_eq,
        UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]
      try omega
  mp_case pre.Millipede.Examples.Udp.crcTab.make => simp [crcTab.make.Pre]
  mp_case
    pre.Millipede.Examples.Udp.crc32 =>
    have hslice_le :
      ∀ {k : Nat} {l xs : List UInt8},
        l.length = 65536 → (if k = 65536 then xs = l else xs = l.take k) → xs.length ≤ 65536 := by
      intro k l xs hl hif
      by_cases hk : k = 65536
      · subst hk
        simp_all
      · simp_all [List.length_take]
        try omega
    simp only [crcTab.make.Post] at h_make
    exact ⟨h_make, hslice_le Vector.length_toList (by assumption)⟩
  mp_case post.then =>
    try simp only [unpackBlock.Post] at *
    constructor
    · constructor
      · intro ⟨hle, _⟩
        try omega
      · intro ⟨_, h⟩
        cases h
    · constructor
      · intro _ h
        cases h
      · intro _ _
        trivial
  mp_case
    post.else.decodeBlock_ok.then =>
    try simp only [unpackBlock.Post, decodeBlock.Post] at *
    try rw [h_decodeBlock_ok] at h_decodeBlock
    have hle := h_decodeBlock.1 _ rfl
    try omega
  mp_case post.else.decodeBlock_ok.else =>
    try simp only [decodeBlock.Post] at *
    try rw [h_decodeBlock_ok] at h_decodeBlock
    have _hle := h_decodeBlock.1 _ rfl
    have _hdec_out := decodeBlock_ok_exists h_decodeBlock.2 rfl _hle
    constructor
    · constructor
      · intro _
        exact ⟨_, rfl⟩
      · intro _
        exact ⟨by omega, ⟨_, _hdec_out⟩⟩
    · constructor
      · intro k1 hk1
        cases hk1
        refine ⟨by omega, _hle, ?_, ?_⟩
        · exact _hdec_out
        · have hslice_take :
            ∀ {k : Nat} {l xs : List UInt8},
              l.length = 65536 → (if k = 65536 then xs = l else xs = l.take k) → xs = l.take k := by
            intro k l xs hl hif
            by_cases hk : k = 65536
            · subst hk
              subst hif
              exact (List.take_of_length_le (Nat.le_of_eq hl)).symm
            · simp_all
          simp only [crc32.Post, UInt64.ofNat_toNat] at *
          rw [h_crc32]
          exact
            congrArg (fun l => (crcFold crc l).toNat)
              (hslice_take Vector.length_toList (by assumption))
      · intro _ he
        cases he
  mp_case post.else.decodeBlock_err =>
    try simp only [unpackBlock.Post, decodeBlock.Post] at *
    try rw [h_decodeBlock_err] at h_decodeBlock
    constructor
    · constructor
      · intro ⟨_, out, hout⟩
        obtain ⟨hk, _⟩ := (h_decodeBlock.2 out).1 hout
        cases hk
      · intro ⟨_, h⟩; cases h
    · constructor
      · intro _ h
        cases h
      · intro _ _
        trivial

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

end Millipede.Examples.Lz4

mp unit
