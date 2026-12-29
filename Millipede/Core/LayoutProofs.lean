module

public import Millipede.Core.Layout

/-!
# Layout proofs

The headline theorem is `Millipede.Core.Layout.roundTrip`: the encoding of a value takes exactly
its type's size and decodes back to the value. It follows from `Ty.encode_roundTrip`, which is
proved by induction over types together with `TyList.encodeFields_roundTrip` for the fields of a
structure and `TyList.encodeAt_roundTrip` for the payloads of an enum.

The induction states more than the headline, because a decoder may be handed bytes beyond the
value: an element of a `Slots` cell is read from the rest of the cell, padding included. So each
case shows that decoding the encoding followed by any bytes gives the value. The cases rest on
three lemmas about lists of bytes. `Layout.enumBytes_spec` says where the tag and payload of an
enum lie, `Layout.mapM_windows` reads the elements of an array or the cells of a `Slots` row back
from their concatenated encodings, and `Layout.slotCell_roundTrip` reads one cell back.
-/

namespace Millipede.Core

/-- A word holds at least one byte. -/
public theorem Width.bytes_pos (width : Width) : 0 < width.bytes := by
  rcases width with ⟨bits, h | h⟩ <;> simp [Width.bytes, h]

/-- A word of `bytes` bytes holds the numbers below `2 ^ bits`. -/
public theorem Width.pow_bytes (width : Width) : 256 ^ width.bytes = 2 ^ width.bits := by
  rcases width with ⟨bits, h | h⟩ <;> simp [Width.bytes, h]

/-- The bytes of a number begin with its low byte, followed by the bytes of the number shifted
right by one byte. -/
public theorem _root_.Millipede.Memory.natBytes_succ (value count : Nat) :
    Memory.natBytes value (count + 1) =
      UInt8.ofNat value :: Memory.natBytes (value / 256) count := by
  simp [Memory.natBytes, List.range_succ_eq_map, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]

@[simp]
public theorem _root_.Millipede.Memory.natBytes_length (value count : Nat) :
    (Memory.natBytes value count).length = count := by simp [Memory.natBytes]

namespace Layout

/-- Every value of a scalar type fits in the scalar's bytes. -/
public theorem scalar_size_le (width : Width) (scalar : Scalar) :
    scalar.size width ≤ 256 ^ scalar.bytes width := by
  cases scalar <;> simp [Scalar.size, Scalar.bytes, Width.pow_bytes]

/-- Reading back the `count` bytes of a number gives the number modulo `256 ^ count`. -/
public theorem bytesToNat_natBytes (value count : Nat) :
    bytesToNat (Memory.natBytes value count) = value % 256 ^ count := by
  induction count generalizing value with
  | zero => simp [Memory.natBytes, bytesToNat, Nat.mod_one]
  | succ count
    ih =>
    rw [Memory.natBytes_succ, bytesToNat, ih, Nat.pow_succ, Nat.mul_comm _ 256, Nat.mod_mul]
    simp

/-- Reading the first `count` bytes of a number's bytes followed by others gives the number,
when it fits in `count` bytes. -/
private theorem bytesToNat_natBytes_append {value count : Nat} (h : value < 256 ^ count)
    (rest : List UInt8) :
    bytesToNat ((Memory.natBytes value count ++ rest).take count) = value := by
  rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
    bytesToNat_natBytes, Nat.mod_eq_of_lt h]

@[simp]
public theorem zeros_length (count : Nat) : (zeros count).length = count := by simp [zeros]

/-- Rounding up to a positive alignment never lowers a number. -/
public theorem roundUp_ge (n align : Nat) (h : 0 < align) : n ≤ roundUp n align := by
  unfold roundUp
  have := Nat.lt_div_mul_add (a := n + align - 1) h
  omega

/-- The largest alignment of a list of shapes is at least 1. -/
public theorem maxAlign_pos : (shapes : List Shape) → 0 < maxAlign shapes
  | [] => by simp [maxAlign]
  | s :: ss => by
    have := maxAlign_pos ss
    simp [maxAlign]
    omega

/-- A window past a prefix is a window of what follows the prefix. -/
private theorem window_append (pre rest : List UInt8) (start count : Nat) :
    window (pre ++ rest) (pre.length + start) count = window rest start count := by simp [window]

/-- The window at 0 as long as a list's prefix is the prefix. -/
private theorem window_self (bytes rest : List UInt8) :
    window (bytes ++ rest) 0 bytes.length = bytes := by simp [window]

/-- Where the bytes of an enum value put its parts, read from those bytes followed by any bytes
`extra`. This is proof-only evidence. -/
public structure EnumBytesRead (width : Width) (payloads : List Shape) (tag : Nat)
    (payload : List UInt8) : Prop where
  /-- the bytes take the enum's size -/
  size : (enumBytes width payloads tag payload).length = (enumShape width payloads).size
  /-- the first word of the bytes is the tag -/
  tagFirst :
    ∀ extra, bytesToNat ((enumBytes width payloads tag payload ++ extra).take width.bytes) = tag
  /-- the payload starts at the payload's offset -/
  payloadAt :
    ∀ extra,
      ∃ rest,
        (enumBytes width payloads tag payload ++ extra).drop (payloadOffset width payloads) =
          payload ++ rest

/-- The bytes of an enum value take the enum's size, start with the tag and hold the payload at
the payload's offset, when the tag fits in a word and the payload in the largest payload. -/
public theorem enumBytes_spec (width : Width) (payloads : List Shape) {tag : Nat}
    {payload : List UInt8} (htag : tag < 2 ^ width.bits)
    (hpayload : payload.length ≤ maxSize payloads) : EnumBytesRead width payloads tag payload := by
  -- The bytes are the tag word, padding up to the payload's offset, the payload and padding up to
  -- the enum's size, and both paddings are non-negative because rounding up never lowers.
  have hoffset := roundUp_ge width.bytes _ (maxAlign_pos payloads)
  have hsize :=
    roundUp_ge (payloadOffset width payloads + maxSize payloads)
      (max width.bytes (maxAlign payloads))
      (by
        have := Width.bytes_pos width
        omega)
  refine ⟨?_, fun extra => ?_, fun extra => ?_⟩
  · simp [enumBytes, enumShape, payloadOffset] at *
    omega
  · simp only [enumBytes, List.append_assoc]
    exact
      bytesToNat_natBytes_append
        (by
          rw [Width.pow_bytes]
          exact htag)
        _
  · refine
      ⟨zeros ((enumShape width payloads).size - payloadOffset width payloads - payload.length) ++
          extra,
        ?_⟩
    simp only [enumBytes, List.append_assoc]
    rw [← List.append_assoc,
      List.drop_left'
        (by
          simp [payloadOffset] at *
          omega)]

/-- Values whose encodings all take `stride` bytes are read back, each from its window, from the
concatenation of their encodings followed by any bytes. This is how the elements of an array and
the cells of a `Slots` row are read. -/
private theorem mapM_windows {α : Type} (enc : α → Option (List UInt8))
    (dec : List UInt8 → Option α) (stride : Nat) (extra : List UInt8) :
    (xs : List α) →
      (chunks : List (List UInt8)) →
      xs.mapM enc = some chunks →
        (∀ x ∈ xs, ∀ chunk, enc x = some chunk → chunk.length = stride ∧ dec chunk = some x) →
        chunks.flatten.length = xs.length * stride ∧
          (List.range xs.length).mapM
              (fun i => dec (window (chunks.flatten ++ extra) (i * stride) stride)) =
            some xs
  | [], chunks, h, _ => by simp_all
  | x :: xs, chunks, h, hx => by
    -- The first window holds the first encoding, and every later window lies past it.
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hc : enc x with
    | none => simp [hc] at h
    | some c =>
      simp only [hc] at h
      cases hcs : xs.mapM enc with
      | none => simp [hcs] at h
      | some cs =>
        simp only [hcs, pure, Option.some.injEq] at h
        subst h
        obtain ⟨hlen, hdec⟩ := hx x (by simp) c hc
        obtain ⟨ihlen, ihdec⟩ :=
          mapM_windows enc dec stride extra xs cs hcs (fun y hy => hx y (by simp [hy]))
        refine
          ⟨by
            simp [ihlen, hlen, Nat.succ_mul]
            omega, ?_⟩
        subst hlen
        simp only [List.length_cons, List.range_succ_eq_map, List.mapM_cons, List.mapM_map,
          Function.comp_def, List.flatten_cons, List.append_assoc, Nat.succ_mul, Nat.zero_mul,
          Nat.add_comm _ c.length, window_append]
        simp [window_self, hdec, ihdec]

/-- An encoding of the values of one shape that reads back: every encoding takes the shape's size,
and decoding it followed by any bytes gives the value. This is a mix: `encode` and `decode` are
the data the layout computes with, `roundTrip` is proof. -/
structure ElemCodec (elem : Shape) where
  /-- the encoding of a value, or `none` when the value does not have the shape -/
  encode : Val → Option (List UInt8)
  /-- the value that bytes encode, or `none` -/
  decode : List UInt8 → Option Val
  /-- every encoding takes the shape's size and reads back from it followed by any bytes -/
  roundTrip :
    ∀ v bytes,
      encode v = some bytes → bytes.length = elem.size ∧ ∀ extra, decode (bytes ++ extra) = some v

/-- A `Slots` cell's bytes take the cell's size and read back as the cell, when the element's
encoding reads back as `codec` says. -/
private theorem slotCell_roundTrip (width : Width) (elem : Shape) (codec : ElemCodec elem) :
    ∀ (cell : Val) (bytes : List UInt8),
      slotCellBytes width elem codec.encode cell = some bytes →
        bytes.length = (enumShape width (slotPayloads elem)).size ∧
          slotCellOfBytes width elem codec.decode bytes = some cell := by
  intro cell bytes h
  -- An empty cell has tag 0 and a full one tag 1 with the element at the payload's offset.
  have hone : 1 < 2 ^ width.bits := Nat.one_lt_two_pow (by rcases width.valid with h | h <;> omega)
  unfold slotCellBytes at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    have read :=
      enumBytes_spec width (slotPayloads elem) (tag := 0) (payload := []) (by omega) (by simp)
    have htag := read.tagFirst []
    simp only [List.append_nil] at htag
    simp [read.size, slotCellOfBytes, htag]
  · rename_i v
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨payload, hpayload, rfl⟩ := h
    obtain ⟨plen, pdec⟩ := codec.roundTrip v payload hpayload
    have read :=
      enumBytes_spec width (slotPayloads elem) (tag := 1) (payload := payload) (by omega)
        (by simp [slotPayloads, maxSize, plen])
    have htag := read.tagFirst []
    obtain ⟨rest, hdrop⟩ := read.payloadAt []
    simp only [List.append_nil] at htag hdrop
    simp [read.size, slotCellOfBytes, htag, hdrop, pdec]
  · simp at h

/-- A fixed-stride element codec whose encodings all take `stride` bytes and decode back. This is
a mix: `encode`, `decode` and `stride` are data, and `roundTrip` is proof. -/
private structure SeqCodec (xs : List Val) where
  /-- the encoding of one element -/
  encode : Val → Option (List UInt8)
  /-- the decoding of one element -/
  decode : List UInt8 → Option Val
  /-- the byte stride of each element -/
  stride : Nat
  /-- every encoded element in `xs` takes `stride` bytes and decodes back -/
  roundTrip : ∀ x ∈ xs, ∀ c, encode x = some c → c.length = stride ∧ decode c = some x

/-- A fixed-length sequence of values whose encodings each take `codec.stride` bytes encodes to
`len * codec.stride` bytes and decodes back through `window` from that encoding followed by any
bytes. -/
private theorem encodeSeq_roundTrip {xs : List Val} (codec : SeqCodec xs) (len : Nat)
    {bytes : List UInt8}
    (h : (if xs.length = len then (xs.mapM codec.encode).map List.flatten else none) = some bytes) :
    bytes.length = len * codec.stride ∧
      ∀ extra,
        ((List.range len).mapM fun i =>
                codec.decode (window (bytes ++ extra) (i * codec.stride) codec.stride)).map
            Val.agg =
          some (.agg xs) := by
  split at h <;> try cases h
  rename_i hlen
  subst hlen
  obtain ⟨chunks, hchunks, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨?_, fun extra => ?_⟩
  · exact
      (mapM_windows codec.encode codec.decode codec.stride [] xs chunks hchunks codec.roundTrip).1
  · simp [(mapM_windows codec.encode codec.decode codec.stride extra xs chunks hchunks
            codec.roundTrip).2]

end Layout

/-- Every type's alignment is at least 1. -/
public theorem Ty.align_pos (width : Width) : (ty : Ty) → 0 < ty.align width
  | .unit | .ref _ _ | .slice _ _ => by simp [Ty.align, Ty.shape, Width.bytes_pos]
  | .scalar s => by cases s <;> simp [Ty.align, Ty.shape, Scalar.bytes, Width.bytes_pos]
  | .arr elem _ => by simpa [Ty.align, Ty.shape] using Ty.align_pos width elem
  | .struct _ _ => by simp [Ty.align, Ty.shape, Layout.structShape, Layout.maxAlign_pos]
  | .enum _ _ | .slots _ _ => by
    have := Width.bytes_pos width
    simp [Ty.align, Ty.shape, Layout.enumShape]
    omega

mutual
/-- The encoding of a value takes its type's size, and decoding it followed by any bytes gives
the value. Each case reads the parts back from where the encoding put them. -/
public theorem Ty.encode_roundTrip (width : Width) :
    (ty : Ty) →
      (v : Val) →
      (bytes : List UInt8) →
      ty.encode width v = some bytes →
        bytes.length = ty.size width ∧ ∀ extra, ty.decode width (bytes ++ extra) = some v
  | .unit, v, bytes, h => by
    cases v <;> simp [Ty.encode] at h
    subst h
    simp [Ty.size, Ty.shape, Ty.decode]
  | .scalar s, v, bytes, h => by
    cases v <;> simp [Ty.encode] at h
    obtain ⟨⟨rfl, hn⟩, rfl⟩ := h
    have hfit := Nat.lt_of_lt_of_le hn (Layout.scalar_size_le width s)
    simp [Ty.size, Ty.shape, Ty.decode, Layout.bytesToNat_natBytes, Nat.mod_eq_of_lt hfit, hn]
  | .arr elem len, v, bytes, h => by
    cases v <;> simp only [Ty.encode] at h <;> try cases h
    rename_i elems
    let codec : Layout.SeqCodec elems :=
      ⟨elem.encode width, elem.decode width, elem.size width, fun x _ c hc =>
        ⟨(Ty.encode_roundTrip width elem x c hc).1, by
          simpa using (Ty.encode_roundTrip width elem x c hc).2 []⟩⟩
    simpa [Ty.size, Ty.shape, Ty.decode, Nat.mul_comm] using Layout.encodeSeq_roundTrip codec len h
  | .struct fields _, v, bytes, h => by
    cases v <;> simp [Ty.encode] at h
    rename_i elems
    obtain ⟨enc, henc, rfl⟩ := h
    -- The fields end before the structure's size, and they are read back past the empty prefix.
    obtain ⟨hlen, hdec⟩ := TyList.encodeFields_roundTrip width fields elems 0 enc henc
    have hround :=
      Layout.roundUp_ge (Layout.fieldsEnd (fields.shapes width) 0)
        (Layout.maxAlign (fields.shapes width)) (Layout.maxAlign_pos _)
    refine
      ⟨by
        simp [Ty.size, Ty.shape, Layout.structShape] at *
        omega, fun extra => ?_⟩
    simpa [Ty.decode] using hdec [] (Layout.zeros _ ++ extra) rfl
  | .enum payloads _, v, bytes, h => by
    cases v <;> simp only [Ty.encode] at h <;> try cases h
    rename_i tag payload
    split at h <;> try cases h
    rename_i htag
    obtain ⟨enc, henc, rfl⟩ := Option.map_eq_some_iff.mp h
    -- The tag word reads back as the tag, and the payload is read from its offset.
    obtain ⟨hlen, hdec⟩ := TyList.encodeAt_roundTrip width payloads tag payload enc henc
    have read := Layout.enumBytes_spec width _ htag hlen
    refine ⟨read.size, fun extra => ?_⟩
    obtain ⟨rest, hdrop⟩ := read.payloadAt extra
    simp [Ty.decode, read.tagFirst extra, hdrop, hdec]
  | .ref _ _, _, _, h => by simp [Ty.encode] at h
  | .slice _ _, _, _, h => by simp [Ty.encode] at h
  | .slots elem len, v, bytes, h => by
    cases v <;> simp only [Ty.encode] at h <;> try cases h
    rename_i cells
    have hcell :=
      Layout.slotCell_roundTrip width (elem.shape width)
        ⟨elem.encode width, elem.decode width, Ty.encode_roundTrip width elem⟩
    let codec : Layout.SeqCodec cells := ⟨_, _, _, fun x _ => hcell x⟩
    simpa [Ty.size, Ty.shape, Ty.decode, Nat.mul_comm] using Layout.encodeSeq_roundTrip codec len h
/-- The encoding of a structure's fields from `offset` ends where the last field ends, and the
fields read back from it when it lies at `offset` among other bytes. -/
private theorem TyList.encodeFields_roundTrip (width : Width) :
    (fields : TyList) →
      (vs : List Val) →
      (offset : Nat) →
      (bytes : List UInt8) →
      fields.encodeFields width vs offset = some bytes →
        offset + bytes.length = Layout.fieldsEnd (fields.shapes width) offset ∧
          ∀ pre extra,
            pre.length = offset → fields.decodeFields width (pre ++ bytes ++ extra) offset = some vs
  | .nil, vs, offset, bytes, h => by
    cases vs <;> simp [TyList.encodeFields] at h
    subst h
    simp [Layout.fieldsEnd, TyList.shapes, TyList.decodeFields]
  | .cons t ts, [], offset, bytes, h => by simp [TyList.encodeFields] at h
  | .cons t ts, v :: rest, offset, bytes, h => by
    simp only [TyList.encodeFields] at h
    split at h
    · rename_i here later hhere hlater
      simp only [Option.some.injEq] at h
      subst h
      -- The field starts at `offset` rounded up to its alignment, after the padding between.
      have hstart := Layout.roundUp_ge offset (t.align width) (Ty.align_pos width t)
      obtain ⟨hlen, hdec⟩ := Ty.encode_roundTrip width t v here hhere
      obtain ⟨llen, ldec⟩ := TyList.encodeFields_roundTrip width ts rest _ later hlater
      simp only [Ty.size, Ty.align] at *
      refine
        ⟨by
          simp [TyList.shapes, Layout.fieldsEnd]
          omega, fun pre extra hpre => ?_⟩
      -- The field lies just after `pre` and its padding, and the later fields just after it.
      have hfield :=
        Layout.window_append
          (pre ++ Layout.zeros (Layout.roundUp offset (t.shape width).align - offset))
          (here ++ (later ++ extra)) 0 here.length
      have hrest :=
        ldec (pre ++ Layout.zeros (Layout.roundUp offset (t.shape width).align - offset) ++ here)
          extra
          (by
            simp
            omega)
      simp only [List.length_append, Layout.zeros_length, hpre, Nat.add_zero,
        Nat.add_sub_cancel' hstart, Layout.window_self] at hfield
      simp only [List.append_assoc] at hfield hrest ⊢
      simp only [TyList.decodeFields, Ty.size, Ty.align, ← hlen, hfield]
      simp only [hlen, hrest, by simpa using hdec []]
    · simp at h
/-- The encoding of the payload of constructor `tag` fits in the largest payload, and reads back
from itself followed by any bytes. -/
private theorem TyList.encodeAt_roundTrip (width : Width) :
    (payloads : TyList) →
      (tag : Nat) →
      (v : Val) →
      (bytes : List UInt8) →
      payloads.encodeAt width tag v = some bytes →
        bytes.length ≤ Layout.maxSize (payloads.shapes width) ∧
          ∀ extra, payloads.decodeAt width tag (bytes ++ extra) = some v
  | .nil, _, _, _, h => by simp [TyList.encodeAt] at h
  | .cons t ts, 0, v, bytes, h => by
    obtain ⟨hlen, hdec⟩ := Ty.encode_roundTrip width t v bytes h
    refine
      ⟨by
        rw [hlen]
        exact Nat.le_max_left _ _, fun extra => ?_⟩
    simpa [TyList.decodeAt, ← hlen] using hdec []
  | .cons t ts, k + 1, v, bytes, h => by
    obtain ⟨hlen, hdec⟩ := TyList.encodeAt_roundTrip width ts k v bytes h
    refine
      ⟨by
        simp [TyList.shapes, Layout.maxSize]
        omega, fun extra => ?_⟩
    simpa [TyList.decodeAt] using hdec extra
end

/-- The encoding of a value takes exactly its type's size and decodes back to the value. A type
that holds a reference or a slice, and an enum value whose tag does not fit in a word, have no
encoding, which is why the encoding is assumed to exist. -/
-- readability-allow: binders (public API with 32 positional call sites in Millipede/Link)
public theorem Layout.roundTrip (width : Width) (ty : Ty) (v : Val) (bytes : List UInt8)
    (h : ty.encode width v = some bytes) :
    bytes.length = ty.size width ∧ ty.decode width bytes = some v := by
  have ⟨hlen, hdec⟩ := Ty.encode_roundTrip width ty v bytes h
  exact ⟨hlen, by simpa using hdec []⟩

end Millipede.Core
