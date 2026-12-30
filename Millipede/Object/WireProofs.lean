module

public import Millipede.Object.Bytes
public import Millipede.Object.Obj

/-!
# Declarative wire records, aligned placement, multi-part file slicing, and relocatable round-trips

Shared proof abstractions for binary object and executable formats (`Millipede/Object/`).

Theorem map:
- `Record.bytes_length`, `Record.readLe_at_eq`, `Record.slice_at_eq`, `Record.take_head_prefix`,
  and `Record.drop_end` prove byte lengths and field readback for declarative fixed-width
  `Wire.Record` specifications.
- `zeros_eq_of_all_zero`, `decodeSigned_mod`, `StringTable.drop_padded`, and
  `StringTable.readName_at` factor zero-filled section, signed two's-complement, and
  string-table readback across formats.
- `ok_bind`, `range_map_eq`, `range_mapM_ok`, `range_filterMapM_some_ok`,
  `RecordTableView.Valid.drop_at`, `RecordTableView.Valid.map_eq`,
  `RecordTableView.Valid.mapM_ok`, `RecordTableView.Valid.mapM_zip_ok`, and
  `RecordTableView.Valid.groupedRelocs_section_ok` read back tables of fixed-size records at
  `base + stride * index`.
- `Placement.place_items`, `Placement.place_length`, `Placement.bodies_length`,
  `Placement.bodies_split`, `Placement.bodies_split_at`, and `Placement.bodies_unpadded` cover
  aligned and sequential section and segment placement.
- `PartList.bytes_length`, `PartList.drop_at_eq`, `PartList.slice_at`, `slice_eq_after_prefix`,
  and `readLe_eq_after_prefix` handle multi-part file slicing.
- `groupedRelocs_split`, `groupedRelocs_flatten_map`, `groupedRelocs_filter_nonempty`, and
  `RelocRoundTrip.ok` capture the format-agnostic relocatable object normalization round-trip
  shared by ELF, Mach-O, and COFF.
-/

namespace Millipede.Wire

open Millipede.Bytes

/-! ## Declarative binary wire records -/

/-- One fixed-width entry in a binary wire record: either a `width`-byte little-endian unsigned
integer holding `value`, or an opaque byte slice `bytes`. This is data. -/
public inductive Field where
  /-- a `width`-byte little-endian unsigned integer holding `value` -/
  | le (width value : Nat)
  /-- a raw byte slice -/
  | raw (bytes : List UInt8)

/-- A declarative binary wire record represented as a list of fixed-width fields. -/
public abbrev Record :=
  List Field

/-- The encoded bytes of one wire field. -/
@[expose]
public def Field.bytes : Field → List UInt8
  | .le width value => Bytes.le width value
  | .raw bytes => bytes

/-- The byte width of one wire field. -/
@[expose, simp]
public def Field.size : Field → Nat
  | .le width _ => width
  | .raw bytes => bytes.length

/-- The encoded bytes of a wire record, concatenating its fields in order. -/
@[expose]
public def Record.bytes : Record → List UInt8
  | [] => []
  | field :: rest => field.bytes ++ Record.bytes rest

/-- The total byte size of a wire record. -/
@[expose, simp]
public def Record.size : Record → Nat
  | [] => 0
  | field :: rest => field.size + Record.size rest

/-- The byte offset of field `index` within a wire record. -/
@[expose, simp]
public def Record.offset : Record → Nat → Nat
  | [], _ => 0
  | _, 0 => 0
  | field :: rest, index + 1 => field.size + Record.offset rest index

/-- One wire field encodes to `field.size` bytes. -/
private theorem Field.bytes_length (field : Field) : field.bytes.length = field.size := by
  cases field with
  | le width value => exact length_le width value
  | raw bytes => rfl

/-- A wire record encodes to `record.size` bytes. -/
public theorem Record.bytes_length (record : Record) : record.bytes.length = record.size := by
  induction record with
  | nil => rfl
  | cons field rest ih => simp [Record.bytes, Record.size, Field.bytes_length, ih]

/-- Dropping `record.size` bytes from `record.bytes ++ rest` leaves `rest`. -/
public theorem Record.drop_end (record : Record) (rest : List UInt8) :
    (Record.bytes record ++ rest).drop (Record.size record) = rest := by
  rw [← Record.bytes_length record, List.drop_left]

/-- Dropping to the offset of field `index` exposes `record[index].bytes` followed by the rest of
the record and `rest`. -/
private theorem Record.drop_offset {record : Record} {index : Nat} (inRange : index < record.length)
    (rest : List UInt8) :
    (Record.bytes record ++ rest).drop (Record.offset record index) =
      record[index].bytes ++ (Record.bytes (record.drop (index + 1)) ++ rest) := by
  induction record generalizing index with
  | nil => cases inRange
  | cons field tail ih =>
    cases index with
    | zero => simp [Record.bytes, Record.offset]
    | succ
      next =>
      rw [Record.bytes, Record.offset, List.append_assoc, ← Field.bytes_length field,
        List.drop_length_add_append, ih (by simpa using inRange)]
      rfl

private theorem getElem?_some_getElem {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : ∃ hi : i < xs.length, xs[i] = x := by
  have hi : i < xs.length :=
    Nat.lt_of_not_ge fun ge => by
      rw [List.getElem?_eq_none ge] at h
      cases h
  rw [List.getElem?_eq_getElem hi] at h
  exact ⟨hi, Option.some.inj h⟩

/-- Reading a little-endian integer field at its offset yields its value modulo `256 ^ width`. -/
private theorem Record.readLe_at_mod {record : Record} {index off width value : Nat}
    {rest : List UInt8} (atIdx : record[index]? = some (.le width value))
    (hOff : off = Record.offset record index) :
    readLe (Record.bytes record ++ rest) off width = value % 256 ^ width := by
  obtain ⟨inRange, fieldEq⟩ := getElem?_some_getElem atIdx
  rw [hOff, ← Nat.add_zero (Record.offset record index), ← readLe_drop, Record.drop_offset inRange,
    fieldEq, Field.bytes, readLe_eq, List.drop_zero, take_le_append]
  exact leValue_le width value

/-- Reading a little-endian integer field at its offset recovers its exact value when it fits in
`width` bytes. -/
public theorem Record.readLe_at_eq {record : Record} {index off width value : Nat}
    {rest : List UInt8} (atIdx : record[index]? = some (.le width value))
    (hOff : off = Record.offset record index) (fits : value < 256 ^ width) :
    readLe (Record.bytes record ++ rest) off width = value :=
  (Record.readLe_at_mod atIdx hOff).trans (Nat.mod_eq_of_lt fits)

/-- Taking `len` bytes at the offset of a raw field of length `len` recovers the raw bytes. -/
public theorem Record.slice_at_eq {record : Record} {index off len : Nat} {bs rest : List UInt8}
    (atIdx : record[index]? = some (.raw bs)) (hOff : off = Record.offset record index)
    (hLen : bs.length = len) : ((Record.bytes record ++ rest).drop off).take len = bs := by
  obtain ⟨inRange, fieldEq⟩ := getElem?_some_getElem atIdx
  rw [hOff, Record.drop_offset inRange, fieldEq, Field.bytes, ← hLen, List.take_left]

/-- Taking a prefix of length `len ≤ bs.length` from a record starting with raw bytes `bs` yields
`bs.take len`. -/
public theorem Record.take_head_prefix {record : Record} {bs rest : List UInt8} {len : Nat}
    (atZero : record[0]? = some (.raw bs)) (hLe : len ≤ bs.length) :
    (Record.bytes record ++ rest).take len = bs.take len := by
  cases record with
  | nil => cases atZero
  | cons field tail =>
    cases atZero
    simp only [Record.bytes, Field.bytes, List.append_assoc]
    exact List.take_append_of_le_length hLe

/-! ## Fixed-size record tables -/

/-- Reading `count` bytes little-endian from `file` at `off` equals reading from `tail` at `0`
whenever `file.drop off = tail`. -/
public theorem readLe_at_drop {file tail : List UInt8} {off count : Nat}
    (hDrop : file.drop off = tail) : readLe file off count = readLe tail 0 count := by
  rw [← Nat.add_zero off, ← readLe_drop, hDrop]

/-- A fixed-size encoded record table embedded in `file` starting at `base`. This is data. -/
public structure RecordTableView (α : Type) where
  /-- the file bytes containing the table -/
  file : List UInt8
  /-- the byte offset where the table starts -/
  base : Nat
  /-- the fixed byte width of each encoded record -/
  stride : Nat
  /-- the encoder producing one record's bytes -/
  enc : α → List UInt8
  /-- the logical items encoded in the table -/
  items : List α

/-- Evidence that `view` encodes `view.items` as `view.stride`-byte records starting at
`view.base`. This is proof-only evidence. -/
public structure RecordTableView.Valid {α : Type} (view : RecordTableView α) : Prop where
  /-- every encoded record has length `view.stride` -/
  sized : ∀ item, (view.enc item).length = view.stride
  /-- dropping `view.base` bytes from `view.file` begins with the flattened encoded records -/
  dropped : ∃ rest, view.file.drop view.base = (view.items.map view.enc).flatten ++ rest

/-- Dropping to record `index` at `view.base + view.stride * index` exposes its encoded bytes
followed by a trailing byte list. -/
public theorem RecordTableView.Valid.drop_at {α : Type} {view : RecordTableView α}
    (valid : view.Valid) {index : Nat} (inRange : index < view.items.length) :
    ∃ tail,
      view.file.drop (view.base + view.stride * index) = view.enc view.items[index] ++ tail := by
  obtain ⟨rest, hDrop⟩ := valid.dropped
  exact ⟨_, by rw [Nat.mul_comm, ← List.drop_drop, hDrop, drop_flatten_records valid.sized inRange]⟩

/-- Binding a succeeding `Except` computation evaluates its continuation on the result. -/
public theorem ok_bind {ε α β : Type} {m : Except ε α} {x : α} {f : α → Except ε β}
    (hm : m = .ok x) : (m >>= f) = f x := by
  rw [hm]
  rfl

/-- Mapping a pure function over `List.range items.length` produces `items.map g` when each
index `i < items.length` evaluates to `g items[i]`. -/
public theorem range_map_eq {α β : Type} {f : Nat → β} {g : α → β} {items : List α}
    (each : ∀ i (hi : i < items.length), f i = g items[i]) :
    (List.range items.length).map f = items.map g := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range]
  exact each i hi

/-- Mapping a fallible function over `List.range items.length` produces `.ok (items.map g)`
when each index `i < items.length` evaluates to `.ok (g items[i])`. -/
public theorem range_mapM_ok {α β ε : Type} {f : Nat → Except ε β} {g : α → β} {items : List α}
    (each : ∀ i (hi : i < items.length), f i = .ok (g items[i])) :
    (List.range items.length).mapM f = .ok (items.map g) := by
  induction items generalizing f with
  | nil => rfl
  | cons head tail
    ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.mapM_cons, each 0 (Nat.zero_lt_succ _),
      List.mapM_map, ih (f := f ∘ Nat.succ) (fun i hi => each (i + 1) (Nat.succ_lt_succ hi))]
    rfl

/-- Filtering and mapping over a mapped list composes the mapping into the predicate. -/
public theorem filterMapM_map {α β γ ε : Type} (f : β → Except ε (Option γ)) (g : α → β)
    (xs : List α) : (xs.map g).filterMapM f = xs.filterMapM (f ∘ g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.filterMapM_cons, ih]

/-- Applying `filterMapM` over `List.range items.length` produces `.ok (items.map g)` when each
index `i < items.length` evaluates to `.ok (some (g items[i]))`. -/
public theorem range_filterMapM_some_ok {α β ε : Type} {f : Nat → Except ε (Option β)} {g : α → β}
    {items : List α} (each : ∀ i (hi : i < items.length), f i = .ok (some (g items[i]))) :
    (List.range items.length).filterMapM f = .ok (items.map g) := by
  induction items generalizing f with
  | nil => rfl
  | cons head tail
    ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filterMapM_cons,
      ok_bind (each 0 (Nat.zero_lt_succ _)), filterMapM_map]
    exact ok_bind (ih (f := f ∘ Nat.succ) fun i hi => each (i + 1) (Nat.succ_lt_succ hi))

/-- Mapping a pure record reader over every index of a valid table produces `view.items.map decode`
when the reader decodes each encoded record at `view.base + view.stride * i`. -/
public theorem RecordTableView.Valid.map_eq {α β : Type} {view : RecordTableView α}
    {read : List UInt8 → Nat → β} {decode : α → β} (valid : view.Valid)
    (readAt :
      ∀ i (inRange : i < view.items.length) tail,
        view.file.drop (view.base + view.stride * i) = view.enc view.items[i] ++ tail →
          read view.file (view.base + view.stride * i) = decode view.items[i]) :
    (List.range view.items.length).map (fun i => read view.file (view.base + view.stride * i)) =
      view.items.map decode :=
  range_map_eq fun i hi =>
    let ⟨tail, hDrop⟩ := valid.drop_at hi
    readAt i hi tail hDrop

/-- Mapping a fallible record reader over every index of a valid table returns
`.ok (view.items.map decode)` when each record decodes at `view.base + view.stride * i`. -/
public theorem RecordTableView.Valid.mapM_ok {α β ε : Type} {view : RecordTableView α}
    {read : List UInt8 → Nat → Except ε β} {decode : α → β} (valid : view.Valid)
    (readAt :
      ∀ i (inRange : i < view.items.length) tail,
        view.file.drop (view.base + view.stride * i) = view.enc view.items[i] ++ tail →
          read view.file (view.base + view.stride * i) = .ok (decode view.items[i])) :
    (List.range view.items.length).mapM (fun i => read view.file (view.base + view.stride * i)) =
      .ok (view.items.map decode) :=
  range_mapM_ok fun i hi =>
    let ⟨tail, hDrop⟩ := valid.drop_at hi
    readAt i hi tail hDrop

/-- Fallible readback of an index-zipped table `view.items = (List.range xs.length).zip xs`,
returning `.ok (xs.map decode)`. -/
public theorem RecordTableView.Valid.mapM_zip_ok {α β ε : Type} {view : RecordTableView (Nat × α)}
    {read : List UInt8 → Nat → Except ε β} {decode : α → β} (valid : view.Valid) :
    ∀ {xs : List α},
      view.items = (List.range xs.length).zip xs →
        (∀ i (hi : i < xs.length) tail,
          view.file.drop (view.base + view.stride * i) = view.enc (i, xs[i]) ++ tail →
            read view.file (view.base + view.stride * i) = .ok (decode xs[i])) →
        (List.range xs.length).mapM (fun i => read view.file (view.base + view.stride * i)) =
          .ok (xs.map decode) := by
  intro xs hItems readAt
  exact
    range_mapM_ok fun i hi => by
      obtain ⟨tail, hDrop⟩ := valid.drop_at (index := i) (by simpa [hItems] using hi)
      simp only [hItems, List.getElem_zip, List.getElem_range] at hDrop
      exact readAt i hi tail hDrop

/-! ## Generic aligned placement -/

/-- An item placed at a byte offset in a file or section. This is data. -/
public structure Placed (α : Type) where
  /-- the placed item -/
  item : α
  /-- the byte offset where the item's bytes begin -/
  offset : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Alignment and body-extraction rules for placing items sequentially in a file. This is data. -/
public structure Placement (α : Type) where
  /-- the aligned start offset for `item` at or after `pos` -/
  nextOffset : Nat → α → Nat
  /-- the encoded bytes of `item` -/
  bodyOf : α → List UInt8

/-- Whether a placement rule never moves backward from the current position. -/
@[expose]
public def Placement.Monotone {α : Type} (rule : Placement α) : Prop :=
  ∀ pos item, pos ≤ rule.nextOffset pos item

/-- Place items sequentially from `pos` using `rule`. -/
@[expose]
public def Placement.place {α : Type} (rule : Placement α) : Nat → List α → List (Placed α)
  | _, [] => []
  | pos, item :: rest =>
    let offset := rule.nextOffset pos item
    { item, offset } :: rule.place (offset + (rule.bodyOf item).length) rest

/-- Concatenate the zero-padded bodies of placed items starting from `pos`. -/
@[expose]
public def Placement.bodies {α : Type} (rule : Placement α) : Nat → List (Placed α) → List UInt8
  | _, [] => []
  | pos, placed :: rest =>
    zeros (placed.offset - pos) ++ rule.bodyOf placed.item ++
      rule.bodies (placed.offset + (rule.bodyOf placed.item).length) rest

/-- The end byte offset after the last placed item, or `pos` when none are placed. -/
@[expose]
public def Placement.endPos {α : Type} (rule : Placement α) : Nat → List (Placed α) → Nat
  | pos, [] => pos
  | _, placed :: rest => rule.endPos (placed.offset + (rule.bodyOf placed.item).length) rest

/-- Placing items preserves them in order. -/
public theorem Placement.place_items {α : Type} (rule : Placement α) (pos : Nat) (items : List α) :
    (rule.place pos items).map Placed.item = items := by
  induction items generalizing pos <;> simp_all [Placement.place]

/-- Placing items preserves their count. -/
public theorem Placement.place_length {α : Type} (rule : Placement α) (pos : Nat) (items : List α) :
    (rule.place pos items).length = items.length := by
  rw [← List.length_map (f := Placed.item), rule.place_items]

/-- The concatenated placed bodies end at `rule.endPos` whenever `rule` is monotone. -/
public theorem Placement.bodies_length {α : Type} {rule : Placement α} (mono : rule.Monotone)
    (pos : Nat) (items : List α) :
    pos + (rule.bodies pos (rule.place pos items)).length =
      rule.endPos pos (rule.place pos items) := by
  induction items generalizing pos with
  | nil => simp [Placement.place, Placement.bodies, Placement.endPos]
  | cons item rest ih =>
    have above := mono pos item
    have step := ih (rule.nextOffset pos item + (rule.bodyOf item).length)
    simp [Placement.place, Placement.bodies, Placement.endPos, zeros] at step ⊢
    omega

/-- Every placed item's body appears inside `rule.bodies` at its recorded offset. -/
public theorem Placement.bodies_split {α : Type} {rule : Placement α} {pos : Nat} {items : List α}
    (mono : rule.Monotone) :
    ∀ {placed : Placed α},
      placed ∈ rule.place pos items →
        ∃ before tail : List UInt8,
          rule.bodies pos (rule.place pos items) = before ++ rule.bodyOf placed.item ++ tail ∧
            pos + before.length = placed.offset := by
  induction items generalizing pos with
  | nil =>
    intro _ mem
    simp [Placement.place] at mem
  | cons item rest ih =>
    intro placed mem
    have above := mono pos item
    rcases List.mem_cons.mp (by simpa [Placement.place] using mem) with rfl | memRest
    · exact
        ⟨zeros (rule.nextOffset pos item - pos), _, rfl, by
          simp [zeros]
          omega⟩
    · obtain ⟨before, tail, hSplit⟩ := ih memRest
      have hLen := hSplit.2
      exact
        ⟨zeros (rule.nextOffset pos item - pos) ++ rule.bodyOf item ++ before, tail, by
          simp only [Placement.place, Placement.bodies, hSplit.1, List.append_assoc], by
          simp [zeros]
          omega⟩

/-- Index-based specialization of `Placement.bodies_split` exposing the `index`-th item's body at
its placed offset. -/
public theorem Placement.bodies_split_at {α : Type} {rule : Placement α} {pos index : Nat}
    {items : List α} (mono : rule.Monotone) (inRange : index < items.length) :
    let placed := rule.place pos items
    let entry :=
      placed[index]'(by
          rw [rule.place_length]
          exact inRange)
    ∃ before tail : List UInt8,
      rule.bodies pos placed = before ++ rule.bodyOf items[index] ++ tail ∧
        pos + before.length = entry.offset := by
  intro placed entry
  have inPlaced : index < placed.length := by
    rw [rule.place_length]
    exact inRange
  have itemEq : entry.item = items[index] := by
    have h := congrArg (·[index]?) (rule.place_items pos items)
    rw [List.getElem?_map, List.getElem?_eq_getElem inPlaced, List.getElem?_eq_getElem inRange] at h
    exact Option.some.inj h
  rw [← itemEq]
  exact rule.bodies_split mono (List.getElem_mem inPlaced)

/-- Sequential unpadded placement (`nextOffset := fun pos _ => pos`) emits the flattened item
bodies directly. -/
public theorem Placement.bodies_unpadded {α : Type} (bodyOf : α → List UInt8) (pos : Nat)
    (items : List α) :
    let rule : Placement α := ⟨fun p _ => p, bodyOf⟩
    rule.bodies pos (rule.place pos items) = (items.map bodyOf).flatten := by
  induction items generalizing pos with
  | nil => rfl
  | cons item rest ih => simp [Placement.place, Placement.bodies, zeros, ih]

/-! ## Multi-part file slicing -/

/-- A file or section decomposed into contiguous byte chunks. -/
public abbrev PartList :=
  List (List UInt8)

/-- The concatenated bytes of a `PartList`. -/
@[expose]
public def PartList.bytes : PartList → List UInt8
  | [] => []
  | part :: rest => part ++ PartList.bytes rest

/-- The byte offset where chunk `index` begins in a `PartList`. -/
@[expose, simp]
public def PartList.offset : PartList → Nat → Nat
  | [], _ => 0
  | _, 0 => 0
  | part :: rest, index + 1 => part.length + PartList.offset rest index

/-- The total length of a `PartList` equals the offset past its last chunk. -/
public theorem PartList.bytes_length (parts : PartList) :
    (PartList.bytes parts).length = PartList.offset parts parts.length := by
  induction parts with
  | nil => rfl
  | cons part rest ih => simp [PartList.bytes, PartList.offset, ih]

/-- Dropping `PartList.offset parts index` bytes from `PartList.bytes parts` leaves the
concatenated tail from chunk `index` onward. -/
private theorem PartList.drop_at (parts : PartList) (index : Nat) :
    (PartList.bytes parts).drop (PartList.offset parts index) =
      PartList.bytes (parts.drop index) := by
  induction parts generalizing index with
  | nil => simp [PartList.bytes, PartList.offset]
  | cons part rest ih =>
    cases index with
    | zero => rfl
    | succ next => rw [PartList.bytes, PartList.offset, List.drop_length_add_append, ih, List.drop]

/-- Dropping `off = PartList.offset parts index` bytes from `file = PartList.bytes parts` exposes
the remaining chunks. -/
public theorem PartList.drop_at_eq {file : List UInt8} {parts : PartList} {index off : Nat}
    (hFile : file = PartList.bytes parts) (hOff : off = PartList.offset parts index) :
    file.drop off = PartList.bytes (parts.drop index) := by rw [hFile, hOff, PartList.drop_at]

/-- Slicing `parts[index].length` bytes at `PartList.offset parts index` recovers
`parts[index]`. -/
public theorem PartList.slice_at {parts : PartList} {index : Nat} (inRange : index < parts.length) :
    ((PartList.bytes parts).drop (PartList.offset parts index)).take parts[index].length =
      parts[index] := by
  rw [PartList.drop_at, List.drop_eq_getElem_cons inRange, PartList.bytes, List.take_left]

/-- Two files with equal-length prefixes sharing `body` agree on every slice inside `body`. -/
public theorem slice_eq_after_prefix {h1 h2 body trailer : List UInt8} {off len : Nat}
    (sameLen : h1.length = h2.length) (ge : h2.length ≤ off)
    (inside : off + len ≤ h2.length + body.length) :
    ((h1 ++ body ++ trailer).drop off).take len = ((h2 ++ body).drop off).take len := by
  rw [List.append_assoc, List.drop_append (l₁ := h1), List.drop_append (l₁ := h2),
    List.drop_eq_nil_of_le (as := h1) (by omega), List.drop_eq_nil_of_le (as := h2) ge,
    List.nil_append, List.nil_append, sameLen, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length
      (by
        simp
        omega)]

/-- Two files with equal-length prefixes sharing `body` agree on every little-endian read inside
`body`. -/
public theorem readLe_eq_after_prefix {h1 h2 body trailer : List UInt8} {off count : Nat}
    (sameLen : h1.length = h2.length) (ge : h2.length ≤ off)
    (inside : off + count ≤ h2.length + body.length) :
    readLe (h1 ++ body ++ trailer) off count = readLe (h2 ++ body) off count := by
  rw [readLe_eq, readLe_eq, slice_eq_after_prefix sameLen ge inside]

/-! ## Common byte, signed-integer, and string-table lemmas -/

/-- A byte list consisting entirely of zero bytes equals `zeros bytes.length`. -/
public theorem zeros_eq_of_all_zero {bytes : List UInt8} (allZero : ∀ byte ∈ bytes, byte = 0) :
    zeros bytes.length = bytes :=
  (List.eq_replicate_iff.mpr ⟨rfl, allZero⟩).symm

/-- Two's-complement decoding recovers any signed integer in `[-2^(bits-1), 2^(bits-1))` from its
`bits`-bit unsigned residue `(x % 2^bits).toNat`. -/
public theorem decodeSigned_mod {bits : Nat} (pos : 0 < bits) {x : Int}
    (lo : -(2 ^ (bits - 1) : Int) ≤ x) (hi : x < 2 ^ (bits - 1)) :
    let u := (x % (2 ^ bits : Int)).toNat
    u < 2 ^ bits ∧ (if u < 2 ^ (bits - 1) then (u : Int) else (u : Int) - 2 ^ bits) = x := by
  cases bits with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel] at lo hi ⊢
    have hPos : (0 : Int) < (2 ^ m : Nat) := Int.natCast_pos.mpr (Nat.two_pow_pos m)
    have hHalf : ((2 ^ m : Nat) : Int) = (2 ^ m : Int) := by norm_cast
    have hFull : ((2 ^ (m + 1) : Nat) : Int) = (2 ^ (m + 1) : Int) := by norm_cast
    have hDouble : (2 ^ (m + 1) : Int) = 2 * (2 ^ m : Int) := by
      rw [Int.pow_succ]
      omega
    have hNonneg : 0 ≤ x % (2 ^ (m + 1) : Int) := Int.emod_nonneg x (by omega)
    have hLt : x % (2 ^ (m + 1) : Int) < 2 ^ (m + 1) := Int.emod_lt_of_pos x (by omega)
    have hCast : ((x % (2 ^ (m + 1) : Int)).toNat : Int) = x % (2 ^ (m + 1) : Int) :=
      Int.toNat_of_nonneg hNonneg
    refine ⟨by omega, ?_⟩
    by_cases hNeg : x < 0
    · have : x % (2 ^ (m + 1) : Int) = x + 2 ^ (m + 1) := by
        rw [← Int.add_emod_right x (2 ^ (m + 1)), Int.emod_eq_of_lt (by omega) (by omega)]
      split <;> omega
    · have : x % (2 ^ (m + 1) : Int) = x := Int.emod_eq_of_lt (by omega) (by omega)
      split <;> omega

/-- Dropping `table.offset index` bytes from `table.bytes ++ pad` exposes `cString names[index]`. -/
public theorem StringTable.drop_padded {table : StringTable} {names : List String}
    (holds : table.Holds names) {index : Nat} (inRange : index < names.length) (pad : List UInt8) :
    ∃ tail, (table.bytes ++ pad).drop (table.offset index) = cString names[index] ++ tail := by
  obtain ⟨rest, found⟩ := holds.2 index inRange
  have ltLen := StringTable.offset_lt holds index inRange
  exact
    ⟨rest ++ pad, by
      rw [List.drop_append_of_le_length (Nat.le_of_lt ltLen), found, List.append_assoc]⟩

/-- Reading the `index`-th name from a valid string table followed by optional padding recovers
`names[index]` when it contains no zero byte. -/
public theorem StringTable.readName_at {table : StringTable} {names : List String}
    (holds : table.Holds names) {index : Nat} (inRange : index < names.length)
    (noZero : 0 ∉ names[index].toUTF8.toList) :
    ∀ pad : List UInt8, readName (table.bytes ++ pad) (table.offset index) = .ok names[index] :=
  fun pad => readName_of_drop (StringTable.drop_padded holds inRange pad) noZero

/-- Offset bound and name readback for `StringTable.buildFrom pfx names`. -/
public theorem StringTable.buildFrom_read_at (pfx : List UInt8) {names : List String} {index : Nat}
    (inRange : index < names.length) (noZero : 0 ∉ names[index].toUTF8.toList) (pad : List UInt8) :
    let table := StringTable.buildFrom pfx names
    table.offset index < table.bytes.length ∧
      readName (table.bytes ++ pad) (table.offset index) = .ok names[index] :=
  let holds := StringTable.buildFrom_holds pfx names
  ⟨StringTable.offset_lt holds index inRange, StringTable.readName_at holds inRange noZero pad⟩

/-- Offset bound and name readback for `StringTable.build names`. -/
public theorem StringTable.build_read_at {names : List String} {index : Nat}
    (inRange : index < names.length) (noZero : 0 ∉ names[index].toUTF8.toList) (pad : List UInt8) :
    let table := StringTable.build names
    table.offset index < table.bytes.length ∧
      readName (table.bytes ++ pad) (table.offset index) = .ok names[index] :=
  StringTable.buildFrom_read_at [0] inRange noZero pad

/-! ## Format-agnostic relocatable object normalization and round-trip -/

/-- The relocations of `obj` that patch section `sectionIdx`, in their order in `obj.relocs`. -/
@[expose]
public def sectionRelocs (obj : Obj.Object) (sectionIdx : Nat) : List Obj.Reloc :=
  obj.relocs.filter fun reloc => reloc.sectionIdx = sectionIdx

/-- All relocations of `obj`, grouped by section index `0 .. obj.sections.length - 1`. -/
@[expose]
public def groupedRelocs (obj : Obj.Object) : List Obj.Reloc :=
  (List.range obj.sections.length).flatMap (sectionRelocs obj)

/-- `groupedRelocs obj` splits around section `k < obj.sections.length` into preceding sections'
relocations, section `k`'s relocations, and the remaining sections' relocations. -/
public theorem groupedRelocs_split {obj : Obj.Object} {k : Nat} (own : k < obj.sections.length) :
    ∃ rest,
      groupedRelocs obj =
        (List.range k).flatMap (sectionRelocs obj) ++ (sectionRelocs obj k ++ rest) := by
  obtain ⟨more, count⟩ : ∃ more, obj.sections.length = k + 1 + more :=
    ⟨_, (Nat.add_sub_cancel' own).symm⟩
  refine ⟨((List.range more).map (k + 1 + ·)).flatMap (sectionRelocs obj), ?_⟩
  rw [groupedRelocs, count, List.range_add, List.range_succ]
  simp [List.flatMap_append]

/-- Flattening per-section mapped relocation lists yields `(groupedRelocs obj).map renum`. -/
public theorem groupedRelocs_flatten_map (obj : Obj.Object) (renum : Obj.Reloc → Obj.Reloc) :
    ((List.range obj.sections.length).map fun k => (sectionRelocs obj k).map renum).flatten =
      (groupedRelocs obj).map renum := by
  simp only [groupedRelocs, List.flatMap_def, List.map_flatten, List.map_map, Function.comp_def]

/-- Filtering `List.range obj.sections.length` to sections with at least one relocation yields the
same flattened relocations as grouping across all sections. -/
public theorem groupedRelocs_filter_nonempty (obj : Obj.Object) (renum : Obj.Reloc → Obj.Reloc) :
    (((List.range obj.sections.length).filter
              (fun idx => obj.relocs.any fun reloc => reloc.sectionIdx = idx)).map
          fun k => (sectionRelocs obj k).map renum).flatten =
      (groupedRelocs obj).map renum := by
  rw [← groupedRelocs_flatten_map]
  generalize List.range obj.sections.length = is
  induction is with
  | nil => rfl
  | cons idx rest
    ih =>
    by_cases has : obj.relocs.any fun reloc => reloc.sectionIdx = idx
    · simp [has, ih]
    · have hNil : sectionRelocs obj idx = [] :=
        List.filter_eq_nil_iff.mpr fun r mr heq => has (List.any_eq_true.mpr ⟨r, mr, heq⟩)
      simp [has, hNil, ih]

/-- Reading section `k`'s relocations from a valid `RecordTableView` over `groupedRelocs obj`
produces section `k`'s renumbered relocations. -/
public theorem RecordTableView.Valid.groupedRelocs_section_ok {obj : Obj.Object}
    {view : RecordTableView Obj.Reloc} (valid : view.Valid)
    (hItems : view.items = groupedRelocs obj) {k : Nat} (own : k < obj.sections.length) :
    ∀ (read : Nat → Except String Obj.Reloc) (renum : Obj.Reloc → Obj.Reloc),
      let secOff := view.base + view.stride * ((List.range k).flatMap (sectionRelocs obj)).length
      (∀ j (inSec : j < (sectionRelocs obj k).length) tail,
          view.file.drop (secOff + view.stride * j) = view.enc (sectionRelocs obj k)[j] ++ tail →
            read (secOff + view.stride * j) = .ok (renum (sectionRelocs obj k)[j])) →
        (List.range (sectionRelocs obj k).length).mapM (fun j => read (secOff + view.stride * j)) =
          .ok ((sectionRelocs obj k).map renum) := by
  intro read renum secOff readAt
  obtain ⟨tail, hDrop⟩ := valid.dropped
  obtain ⟨rest, hSplit⟩ := groupedRelocs_split own
  have secTable :
    RecordTableView.Valid
      { file := view.file, base := secOff, stride := view.stride, enc := view.enc,
        items := sectionRelocs obj k } :=
    ⟨valid.sized, (rest.map view.enc).flatten ++ tail, by
      rw [← List.drop_drop, hDrop, hItems, hSplit]
      simp only [List.map_append, List.flatten_append, List.append_assoc]
      exact List.drop_left' (by rw [length_flatten_records _ valid.sized, Nat.mul_comm])⟩
  exact secTable.mapM_ok (read := fun _ off => read off) (decode := renum) readAt

/-- A format's normalization rule: how it normalizes sections, orders symbols, normalizes
symbols, and renumbers relocations. This is data. -/
public structure RelocNorm where
  /-- section normalizer -/
  sectionOf : Obj.Section → Obj.Section
  /-- symbol-table index ordering -/
  symOrder : Obj.Object → List Nat
  /-- symbol normalizer -/
  symbolOf : Obj.Symbol → Obj.Symbol
  /-- relocation renumberer -/
  relocOf : Obj.Object → Obj.Reloc → Obj.Reloc

/-- The normalized object specified by `norm` on `obj`. -/
@[expose]
public def RelocNorm.apply (norm : RelocNorm) (obj : Obj.Object) : Obj.Object :=
  { sections := obj.sections.map norm.sectionOf,
    symbols := (norm.symOrder obj).map fun i => norm.symbolOf (obj.symbols.getD i default),
    relocs := (groupedRelocs obj).map (norm.relocOf obj), machine := obj.machine }

/-- Proof-only evidence that a decoded object `got` matches `norm.apply obj`: normalized sections,
normalized symbols in format order, grouped renumbered relocations, and matching machine. This is
proof-only evidence. -/
public structure RelocRoundTrip (norm : RelocNorm) (obj got : Obj.Object) : Prop where
  /-- stage 1: decoded sections match the normalized sections -/
  sectionsEq : got.sections = obj.sections.map norm.sectionOf
  /-- stage 2: decoded symbols match the normalized symbols in format order -/
  symbolsEq :
    got.symbols = (norm.symOrder obj).map fun i => norm.symbolOf (obj.symbols.getD i default)
  /-- stage 3: decoded relocations match the grouped, renumbered relocations -/
  relocsEq : got.relocs = (groupedRelocs obj).map (norm.relocOf obj)
  /-- stage 4: decoded machine matches the object's machine -/
  machineEq : got.machine = obj.machine

/-- Any decoded object `got` satisfying `RelocRoundTrip` equals `norm.apply obj`. -/
public theorem RelocRoundTrip.ok {norm : RelocNorm} {obj got : Obj.Object}
    (rt : RelocRoundTrip norm obj got) : got = norm.apply obj := by
  rcases rt with ⟨hSec, hSym, hRel, hMach⟩
  cases got
  simp only [RelocNorm.apply, Obj.Object.mk.injEq] at hSec hSym hRel hMach ⊢
  exact ⟨hSec, hSym, hRel, hMach⟩

end Millipede.Wire
