module

public import Millipede.Object.Bytes
public import Millipede.Object.Format

/-!
# Declarative wire records, aligned placement, multi-part file slicing, and loader proof kit

Shared proof abstractions for binary object and executable formats (`Millipede/Object/`).

Theorem map:
- `Record.bytes_length`, `Record.readLe_at_eq`, `Record.slice_at_eq`, `Record.take_head_prefix`,
  and `Record.drop_end` prove byte lengths and field readback for fixed-width `Wire.Record`s.
- `uint8_toNat_ofNat_lt`, `zeros_eq_of_all_zero`, `decodeSigned_mod`, `StringTable.readName_at`,
  `StringTable.buildFrom_read_at`, and `StringTable.build_read_at` factor byte, zero-filled,
  signed two's-complement, and string-table readback.
- `ok_bind`, `filterMap_head?_none`, `link_guard_ok`, `range_map_eq`, `range_mapM_ok`,
  `range_filterMapM_some_ok`, and `RecordTableView.Valid.*` handle loader guards and record tables.
- `Placement.*` and `PartList.*` cover aligned placement and multi-part file slicing.
- `placed_segment_mem`, `placed_segments_map_eq`, `segmentBodies_at_offset`, and
  `LoaderMappingChecks.mappings_ok` factor `Loaded.ofImage` and loader mapping-bounds proofs.
- `groupedRelocs_*` and `RelocRoundTrip.ok` factor relocatable object normalization round-trips.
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

private theorem Field.bytes_length (field : Field) : field.bytes.length = field.size := by
  cases field <;> simp [Field.bytes, length_le]

/-- A wire record encodes to `record.size` bytes. -/
public theorem Record.bytes_length (record : Record) : record.bytes.length = record.size := by
  induction record <;> simp_all [Record.bytes, Field.bytes_length]

/-- Dropping `record.size` bytes from `record.bytes ++ rest` leaves `rest`. -/
public theorem Record.drop_end (record : Record) (rest : List UInt8) :
    (Record.bytes record ++ rest).drop (Record.size record) = rest := by
  rw [← Record.bytes_length record, List.drop_left]

private theorem Record.drop_offset {record : Record} {index : Nat} (inRange : index < record.length)
    (rest : List UInt8) :
    (Record.bytes record ++ rest).drop (Record.offset record index) =
      record[index].bytes ++ (Record.bytes (record.drop (index + 1)) ++ rest) := by
  induction record generalizing index with
  | nil => cases inRange
  | cons field tail ih =>
    cases index with
    | zero => simp [Record.bytes]
    | succ
      next =>
      rw [Record.bytes, Record.offset, List.append_assoc, ← Field.bytes_length field,
        List.drop_length_add_append, ih (by simpa using inRange)]
      rfl

/-- Reading a little-endian integer field at its offset recovers its exact value when it fits in
`width` bytes. -/
public theorem Record.readLe_at_eq {record : Record} {index off width value : Nat}
    {rest : List UInt8} (atIdx : record[index]? = some (.le width value))
    (hOff : off = Record.offset record index) (fits : value < 256 ^ width) :
    readLe (Record.bytes record ++ rest) off width = value := by
  obtain ⟨inRange, fieldEq⟩ := List.getElem?_eq_some_iff.mp atIdx
  rw [hOff, ← Nat.add_zero (Record.offset record index), ← readLe_drop, Record.drop_offset inRange,
    fieldEq, Field.bytes, readLe_eq, List.drop_zero, take_le_append]
  exact (leValue_le width value).trans (Nat.mod_eq_of_lt fits)

/-- Taking `len` bytes at the offset of a raw field of length `len` recovers the raw bytes. -/
public theorem Record.slice_at_eq {record : Record} {index off len : Nat} {bs rest : List UInt8}
    (atIdx : record[index]? = some (.raw bs)) (hOff : off = Record.offset record index)
    (hLen : bs.length = len) : ((Record.bytes record ++ rest).drop off).take len = bs := by
  obtain ⟨inRange, fieldEq⟩ := List.getElem?_eq_some_iff.mp atIdx
  rw [hOff, Record.drop_offset inRange, fieldEq, Field.bytes, ← hLen, List.take_left]

/-- Taking a prefix of length `len ≤ bs.length` from a record starting with raw bytes `bs` yields
`bs.take len`. -/
public theorem Record.take_head_prefix {record : Record} {bs rest : List UInt8} {len : Nat}
    (atZero : record[0]? = some (.raw bs)) (hLe : len ≤ bs.length) :
    (Record.bytes record ++ rest).take len = bs.take len := by
  cases record with
  | nil => cases atZero
  | cons _ _ =>
    cases atZero
    simpa [Record.bytes, Field.bytes, List.append_assoc] using List.take_append_of_le_length hLe

/-! ## Fixed-size record tables and `Except` combinators -/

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
  obtain ⟨_, hDrop⟩ := valid.dropped
  exact ⟨_, by rw [Nat.mul_comm, ← List.drop_drop, hDrop, drop_flatten_records valid.sized inRange]⟩

/-- Binding a succeeding `Except` computation evaluates its continuation on the result. -/
public theorem ok_bind {ε α β : Type} {m : Except ε α} {x : α} {f : α → Except ε β}
    (hm : m = .ok x) : (m >>= f) = f x := by
  rw [hm]
  rfl

/-- When `(xs.filterMap f).head? = none`, `f` returns `none` on every element of `xs`. -/
public theorem filterMap_head?_none {α β : Type} {xs : List α} {f : α → Option β}
    (h : (xs.filterMap f).head? = none) : ∀ x ∈ xs, f x = none := by
  cases hFilt : xs.filterMap f with
  | nil => exact List.filterMap_eq_nil_iff.mp hFilt
  | cons _ _ => simp [hFilt] at h

/-- When a linker step checks `fits` on its produced image and throws otherwise, succeeding yields
both the inner link result and `fits x = true`. -/
public theorem link_guard_ok {α : Type} {m : Except String α} {fits : α → Bool} {err : String}
    {x : α}
    (h :
      (do
          let y ← m
          if !fits y then
            throw err
          return y) =
        .ok x) :
    m = .ok x ∧ fits x = true := by
  simp only [bind_eq_ok] at h
  obtain ⟨y, hy, rest⟩ := h
  cases hFit : fits y <;>
    simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]

/-- Mapping a pure function over `List.range items.length` produces `items.map g` when each
index `i < items.length` evaluates to `g items[i]`. -/
public theorem range_map_eq {α β : Type} {f : Nat → β} {g : α → β} {items : List α}
    (each : ∀ i (hi : i < items.length), f i = g items[i]) :
    (List.range items.length).map f = items.map g := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simpa using each i (by simpa using hi)

/-- Mapping a fallible function over `List.range items.length` produces `.ok (items.map g)`
when each index `i < items.length` evaluates to `.ok (g items[i])`. -/
public theorem range_mapM_ok {α β ε : Type} {f : Nat → Except ε β} {g : α → β} {items : List α}
    (each : ∀ i (hi : i < items.length), f i = .ok (g items[i])) :
    (List.range items.length).mapM f = .ok (items.map g) := by
  induction items generalizing f with
  | nil => rfl
  | cons _ _
    ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.mapM_cons, each 0 (Nat.zero_lt_succ _),
      List.mapM_map, ih (f := f ∘ Nat.succ) fun i hi => each (i + 1) (Nat.succ_lt_succ hi)]
    rfl

/-- Filtering and mapping over a mapped list composes the mapping into the predicate. -/
public theorem filterMapM_map {α β γ ε : Type} (f : β → Except ε (Option γ)) (g : α → β)
    (xs : List α) : (xs.map g).filterMapM f = xs.filterMapM (f ∘ g) := by
  induction xs <;> simp_all [List.filterMapM_cons]

/-- Applying `filterMapM` over `List.range items.length` produces `.ok (items.map g)` when each
index `i < items.length` evaluates to `.ok (some (g items[i]))`. -/
public theorem range_filterMapM_some_ok {α β ε : Type} {f : Nat → Except ε (Option β)} {g : α → β}
    {items : List α} (each : ∀ i (hi : i < items.length), f i = .ok (some (g items[i]))) :
    (List.range items.length).filterMapM f = .ok (items.map g) := by
  induction items generalizing f with
  | nil => rfl
  | cons _ _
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
          .ok (xs.map decode) :=
  fun hItems readAt =>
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

/-- The concatenated placed bodies end at `rule.endPos` whenever `rule` is monotone. -/
public theorem Placement.bodies_length {α : Type} {rule : Placement α} (mono : rule.Monotone)
    (pos : Nat) (items : List α) :
    pos + (rule.bodies pos (rule.place pos items)).length =
      rule.endPos pos (rule.place pos items) := by
  induction items generalizing pos with
  | nil => simp [Placement.place, Placement.bodies, Placement.endPos]
  | cons item rest ih =>
    have := mono pos item
    have := ih (rule.nextOffset pos item + (rule.bodyOf item).length)
    simp [Placement.place, Placement.bodies, Placement.endPos, zeros] at this ⊢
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
    cases mem
  | cons item rest ih =>
    intro placed mem
    have := mono pos item
    rcases List.mem_cons.mp (by simpa [Placement.place] using mem) with rfl | memRest
    · exact
        ⟨zeros (rule.nextOffset pos item - pos), _, rfl, by
          simp [zeros]
          omega⟩
    · obtain ⟨before, tail, hSplit⟩ := ih memRest
      have := hSplit.2
      exact
        ⟨zeros (rule.nextOffset pos item - pos) ++ rule.bodyOf item ++ before, tail, by
          simp [Placement.place, Placement.bodies, hSplit.1, List.append_assoc], by
          simp [zeros]
          omega⟩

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
  induction parts <;> simp_all [PartList.bytes, PartList.offset]

private theorem PartList.drop_at (parts : PartList) (index : Nat) :
    (PartList.bytes parts).drop (PartList.offset parts index) =
      PartList.bytes (parts.drop index) := by
  induction parts generalizing index with
  | nil => simp [PartList.bytes]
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

/-! ## Common byte, signed-integer, and string-table lemmas -/

/-- Converting a natural number below 256 to `UInt8` and back returns the original number. -/
public theorem uint8_toNat_ofNat_lt {b : Nat} (h : b < 256) : (UInt8.ofNat b).toNat = b := by
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h]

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
  | succ
    m =>
    have hPow : (2 ^ (m + 1) : Int) = 2 * (2 ^ m : Int) := by
      rw [Int.pow_succ]
      omega
    have hPos : (0 : Int) < (2 ^ m : Nat) := Int.natCast_pos.mpr (Nat.two_pow_pos m)
    have hNonneg : 0 ≤ x % (2 ^ (m + 1) : Int) := Int.emod_nonneg x (by grind)
    have hLt : x % (2 ^ (m + 1) : Int) < 2 ^ (m + 1) := Int.emod_lt_of_pos x (by grind)
    have hMod : x % (2 ^ (m + 1) : Int) = if x < 0 then x + 2 ^ (m + 1) else x := by
      split
      · rw [← Int.add_emod_right x (2 ^ (m + 1)), Int.emod_eq_of_lt (by grind) (by grind)]
      · exact Int.emod_eq_of_lt (by grind) (by grind)
    grind

private theorem StringTable.drop_padded {table : StringTable} {names : List String}
    (holds : table.Holds names) {index : Nat} (inRange : index < names.length) (pad : List UInt8) :
    ∃ tail, (table.bytes ++ pad).drop (table.offset index) = cString names[index] ++ tail := by
  obtain ⟨rest, found⟩ := holds.2 index inRange
  exact
    ⟨rest ++ pad, by
      rw [List.drop_append_of_le_length (Nat.le_of_lt (StringTable.offset_lt holds index inRange)),
        found, List.append_assoc]⟩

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
  refine
    ⟨((List.range (obj.sections.length - (k + 1))).map (k + 1 + ·)).flatMap (sectionRelocs obj), ?_⟩
  rw [groupedRelocs, ← Nat.add_sub_cancel' own, List.range_add, List.range_succ]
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
  | cons idx _ ih =>
    by_cases has : obj.relocs.any fun reloc => reloc.sectionIdx = idx
    · simp [has, ih]
    · have hNil : sectionRelocs obj idx = [] :=
        List.filter_eq_nil_iff.mpr fun r mr heq => has (List.any_eq_true.mpr ⟨r, mr, heq⟩)
      simp [has, hNil, ih]

/-- Reading section `k`'s relocations from a valid `RecordTableView` over `groupedRelocs obj`
produces section `k`'s renumbered relocations. -/
public theorem RecordTableView.Valid.groupedRelocs_section_ok {obj : Obj.Object}
    {view : RecordTableView Obj.Reloc} {k : Nat} (valid : view.Valid)
    (own : view.items = groupedRelocs obj ∧ k < obj.sections.length) :
    ∀ {read : Nat → Except String Obj.Reloc} {renum : Obj.Reloc → Obj.Reloc},
      let secOff := view.base + view.stride * ((List.range k).flatMap (sectionRelocs obj)).length
      (∀ j (inSec : j < (sectionRelocs obj k).length) tail,
          view.file.drop (secOff + view.stride * j) = view.enc (sectionRelocs obj k)[j] ++ tail →
            read (secOff + view.stride * j) = .ok (renum (sectionRelocs obj k)[j])) →
        (List.range (sectionRelocs obj k).length).mapM (fun j => read (secOff + view.stride * j)) =
          .ok ((sectionRelocs obj k).map renum) := by
  intro read renum secOff readAt
  obtain ⟨tail, hDrop⟩ := valid.dropped
  obtain ⟨rest, hSplit⟩ := groupedRelocs_split own.2
  have secTable :
    RecordTableView.Valid
      { view with
        base := secOff, items := sectionRelocs obj k } :=
    ⟨valid.sized, (rest.map view.enc).flatten ++ tail, by
      rw [← List.drop_drop, hDrop, own.1, hSplit]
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
  cases got
  cases rt
  simp_all [RelocNorm.apply]

/-! ## Shared executable-loader proof kit -/

/-- Every placed segment's underlying segment belongs to `segments`. -/
public theorem placed_segment_mem {page start : Nat} {segments : List Obj.Segment}
    {placed : Obj.PlacedSegment} (mem : placed ∈ Obj.placeSegments page start segments) :
    placed.segment ∈ segments := by
  rw [← Obj.placeSegments_segments page start segments]
  exact List.mem_map_of_mem mem

/-- Mapping `f` over `placeSegments page start image.segments` yields `imageMapping bias` over
`image.segments` whenever each placed segment maps to `imageMapping bias placed.segment`. -/
public theorem placed_segments_map_eq {page start bias : Nat} {image : Obj.Image}
    {f : Obj.PlacedSegment → Loader.Mapping}
    (each :
      ∀ placed ∈ Obj.placeSegments page start image.segments,
        f placed = Loader.imageMapping bias placed.segment) :
    (Obj.placeSegments page start image.segments).map f =
      image.segments.map (Loader.imageMapping bias) := by
  conv =>
    rhs
    rw [← Obj.placeSegments_segments page start image.segments]
  rw [List.map_map]
  exact List.map_congr_left each

/-- When a file begins with `pfx` followed by `segmentBodies pfx.length placed` and a trailer, each
placed segment's bytes appear at `placed.offset`. -/
public theorem segmentBodies_at_offset {page : Nat} {segments : List Obj.Segment}
    {pfx trailer : List UInt8} {placed : Obj.PlacedSegment} (pos : 0 < page)
    (mem : placed ∈ Obj.placeSegments page pfx.length segments) :
    ∃ before tail : List UInt8,
      pfx ++ Obj.segmentBodies pfx.length (Obj.placeSegments page pfx.length segments) ++ trailer =
          before ++ placed.segment.bytes ++ tail ∧
        before.length = placed.offset := by
  obtain ⟨before, tail, hSplit⟩ := Obj.segmentBodies_split pos mem
  exact ⟨pfx ++ before, tail ++ trailer, by simp [hSplit.1, List.append_assoc], by grind⟩

/-- Invariants of a loaded executable: disjoint mapping regions, mappings equal to segment mappings
followed by the stack, valid stack placement, and per-segment size and address bounds. This is
proof-only evidence. -/
public structure LoaderMappingChecks (config : Loader.LoadConfig) (loaded : Loader.Loaded)
    (segs : List Loader.Mapping) (residue maxAddr : Nat) : Prop where
  /-- the mapped regions are pairwise disjoint -/
  disjoint : Loader.disjointRegions (loaded.mappings.map Loader.Mapping.region) = true
  /-- the mappings consist of `segs` followed by the stack -/
  mappingsEq : loaded.mappings = segs ++ [Loader.stackMapping config]
  /-- the stack region is placed below `maxAddr` -/
  stack : Loader.StackPlaced residue config loaded maxAddr
  /-- every segment mapping's file bytes fit within its mapped region -/
  segSize : ∀ mapping ∈ segs, mapping.bytes.length ≤ mapping.region.size
  /-- every segment mapping ends at or below `maxAddr` -/
  segBound : ∀ mapping ∈ segs, mapping.region.base + mapping.region.size ≤ maxAddr

/-- Combine `LoaderMappingChecks` into the standard loader mapping-bounds postcondition shared by
ELF, Mach-O, and PE. -/
public theorem LoaderMappingChecks.mappings_ok {config : Loader.LoadConfig} {loaded : Loader.Loaded}
    {segs : List Loader.Mapping} {residue maxAddr : Nat}
    (checks : LoaderMappingChecks config loaded segs residue maxAddr) :
    Loader.disjointRegions (loaded.mappings.map Loader.Mapping.region) = true ∧
      ∀ mapping ∈ loaded.mappings,
        mapping.bytes.length ≤ mapping.region.size ∧
          mapping.region.base + mapping.region.size ≤ maxAddr := by
  refine ⟨checks.disjoint, fun mapping member => ?_⟩
  rw [checks.mappingsEq, List.mem_append, List.mem_singleton] at member
  rcases member with segMem | rfl
  · exact ⟨checks.segSize mapping segMem, checks.segBound mapping segMem⟩
  · have := checks.stack.2
    simp only [Loader.stackMapping, List.length_nil]
    omega

end Millipede.Wire
