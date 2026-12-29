module

public import Millipede.Core.Layout
import Millipede.Core.LayoutProofs
public import Millipede.Core.Memory

/-!
# Bytes of files

The pieces every object and executable format shares: little-endian fields, padding, alignment,
string tables of names ended by a zero, and the reading of a field back from a file. The lemmas
read a field back from the bytes a writer gives, so that each format's reader is proved inverse
to its writer by rewriting with them: `readLe_eq` turns a read into Core's `bytesToNat` of a
window of the file, which `drop_le_append`, `take_le_append` and `leValue_le` evaluate on a run of
fields, and `drop_flatten_records` finds one record of a table of records of one size.
-/

namespace Millipede.Bytes

/-! ## Writing -/

/-- The little-endian bytes of the low `count` bytes of a number. -/
@[expose]
public def le (count value : Nat) : List UInt8 :=
  Memory.natBytes value count

/-- A signed number as 8 little-endian bytes in two's complement. -/
@[expose]
public def leInt64 (value : Int) : List UInt8 :=
  le 8 (value % (2 ^ 64 : Int)).toNat

/-- A signed number as 4 little-endian bytes in two's complement. -/
@[expose]
public def leInt32 (value : Int) : List UInt8 :=
  le 4 (value % (2 ^ 32 : Int)).toNat

/-- The smallest multiple of `align` at or above `pos`, where an alignment of zero means one. -/
@[expose]
public def alignUp (pos align : Nat) : Nat :=
  if align ≤ 1 then pos else (pos + align - 1) / align * align

/-- `count` zero bytes. -/
@[expose]
public def zeros (count : Nat) : List UInt8 :=
  List.replicate count 0

/-- The bytes of a name followed by the zero that ends it in a string table. -/
@[expose]
public def cString (name : String) : List UInt8 :=
  name.toUTF8.toList ++ [0]

/-- A string table and where each of its names starts. This is data. -/
public structure StringTable where
  /-- the table's bytes, starting with the empty name -/
  bytes : List UInt8
  /-- the offset of each name in `bytes`, in the order the names were given -/
  offsets : List Nat

/-- The string table of a list of names after the bytes `start`, which ELF and Mach-O begin with
the empty name and COFF with the table's length. -/
@[expose]
public def StringTable.buildFrom (start : List UInt8) (names : List String) : StringTable :=
  names.foldl
    (fun (table : StringTable) (name : String) =>
      { bytes := table.bytes ++ cString name, offsets := table.offsets ++ [table.bytes.length] })
    { bytes := start, offsets := [] }

/-- The string table of a list of names, starting with the empty name. -/
@[expose]
public def StringTable.build (names : List String) : StringTable :=
  StringTable.buildFrom [0] names

/-- The offset of the `index`-th name of a string table. -/
@[expose]
public def StringTable.offset (table : StringTable) (index : Nat) : Nat :=
  table.offsets.getD index 0

/-! ## Reading -/

/-- The little-endian number in `count` bytes of a file from `offset`, with bytes past the end of
the file read as zero. -/
@[expose]
public def readLe (file : List UInt8) (offset count : Nat) : Nat :=
  (List.range count).foldr (fun i acc => acc * 256 + (file.getD (offset + i) 0).toNat) 0

/-- The name that starts at `offset` of a string table. -/
@[expose]
public def readName (table : List UInt8) (offset : Nat) : Except String String :=
  let bytes : List UInt8 := (table.drop offset).takeWhile (· ≠ 0)
  match String.fromUTF8? ⟨bytes.toArray⟩ with
  | some name => pure name
  | none => throw "a name is not valid UTF-8"

/-! ## Fields read back -/

/-- The number held little-endian in a list of bytes, which is Core's `bytesToNat`. -/
public abbrev leValue : List UInt8 → Nat :=
  Core.Layout.bytesToNat

/-- The little-endian bytes of the low `count` bytes of a number read back as the number modulo
`256 ^ count`. -/
public theorem leValue_le (count value : Nat) : leValue (le count value) = value % 256 ^ count :=
  Core.Layout.bytesToNat_natBytes value count

/-- A field of `count` bytes takes `count` bytes. -/
public theorem length_le (count value : Nat) : (le count value).length = count := by
  simp [le, Memory.natBytes]

/-- A field of one byte is the byte. -/
public theorem le_one (value : Nat) : le 1 value = [UInt8.ofNat value] := by
  simp [le, Memory.natBytes]

/-- Aligning a position up never lowers it. -/
public theorem le_alignUp (pos align : Nat) : pos ≤ alignUp pos align := by
  unfold alignUp
  split
  · exact Nat.le_refl pos
  · have divided := Nat.div_add_mod (pos + align - 1) align
    have below := Nat.mod_lt (pos + align - 1) (show align > 0 by omega)
    rw [Nat.mul_comm] at divided
    omega

/-- A position aligned up is a multiple of the alignment, when that is not zero. -/
public theorem alignUp_dvd (pos : Nat) {align : Nat} (positive : 0 < align) :
    align ∣ alignUp pos align := by
  unfold alignUp
  split
  · rename_i small
    obtain rfl : align = 1 := by omega
    exact Nat.one_dvd _
  · exact ⟨_, Nat.mul_comm _ _⟩

/-- Reading `count` bytes little-endian from `offset` is Core's `bytesToNat` of the bytes there,
with bytes past the end of the file missing. -/
public theorem readLe_eq (file : List UInt8) (offset count : Nat) :
    readLe file offset count = Core.Layout.bytesToNat ((file.drop offset).take count) := by
  induction count generalizing offset with
  | zero => simp [readLe, Core.Layout.bytesToNat]
  | succ count
    ih =>
    have shift :
      readLe file offset (count + 1) =
        (file.getD offset 0).toNat + 256 * readLe file (offset + 1) count := by
      have reorder : ∀ i : Nat, offset + 1 + i = offset + (i + 1) := by omega
      simp only [readLe, List.range_succ_eq_map, List.foldr_cons, List.foldr_map,
        Nat.succ_eq_add_one, reorder, Nat.add_zero]
      omega
    rw [shift, ih]
    rcases h : file.drop offset with _ | ⟨byte, rest⟩
    · simp at h
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : file.length ≤ offset),
        List.drop_eq_nil_of_le (by omega : file.length ≤ offset + 1), Core.Layout.bytesToNat]
    · have next : file.drop (offset + 1) = rest := by
        rw [← List.drop_drop, h]
        rfl
      have first : file[offset]? = some byte := by
        rw [← List.head?_drop, h]
        rfl
      simp [next, first, Core.Layout.bytesToNat]

/-- Reading from the bytes after `pos` is reading `pos` bytes further into the file. -/
public theorem readLe_drop (file : List UInt8) (pos offset count : Nat) :
    readLe (file.drop pos) offset count = readLe file (pos + offset) count := by simp [readLe_eq]

/-- A field that lies in the first part of a file reads the same from that part. -/
public theorem readLe_append_left {front back : List UInt8} {offset count : Nat}
    (inside : offset + count ≤ front.length) :
    readLe (front ++ back) offset count = readLe front offset count := by
  rw [readLe_eq, readLe_eq, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length
      (by
        simp
        omega)]

/-- Dropping `n` bytes from a field of `count` bytes and what follows it, when `count ≤ n`. -/
public theorem drop_le_append {count n : Nat} (value : Nat) (rest : List UInt8) (h : count ≤ n) :
    (le count value ++ rest).drop n = rest.drop (n - count) := by
  simp [List.drop_append, length_le, List.drop_eq_nil_of_le, h]

/-- The first `count` bytes of a field of `count` bytes and what follows it are the field. -/
public theorem take_le_append (count value : Nat) (rest : List UInt8) :
    (le count value ++ rest).take count = le count value :=
  List.take_left' (length_le count value)

/-- Skipping a prefix of length `k ≤ off` shifts the `readLe` offset. -/
public theorem readLe_skip {pre rest : List UInt8} {k off n : Nat} (len : pre.length = k)
    (past : k ≤ off) : readLe (pre ++ rest) off n = readLe rest (off - k) n := by
  rw [readLe_eq, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, len,
    readLe_eq]

/-- Skipping a little-endian `le c v` field past its end shifts the read offset. -/
public theorem readLe_skip_le {c v : Nat} {rest : List UInt8} {off n : Nat} (past : c ≤ off) :
    readLe (le c v ++ rest) off n = readLe rest (off - c) n :=
  readLe_skip (length_le c v) past

/-- Reading a little-endian `le c v` field at offset 0 reads back `v` when `v < 256 ^ c`. -/
public theorem readLe_here_le {c v : Nat} {rest : List UInt8} (fits : v < 256 ^ c) :
    readLe (le c v ++ rest) 0 c = v := by
  rw [readLe_eq, List.drop_zero, take_le_append]
  exact (leValue_le c v).trans (Nat.mod_eq_of_lt fits)

/-! ## Tables of fixed-size records -/

/-- A table of records of `size` bytes each takes `size` bytes per record. -/
public theorem length_flatten_records {α : Type} {size : Nat} (enc : α → List UInt8)
    (sized : ∀ item, (enc item).length = size) (items : List α) :
    (items.map enc).flatten.length = items.length * size := by
  induction items with
  | nil => simp
  | cons item items ih => simp_all [Nat.succ_mul, Nat.add_comm]

/-- The `i`-th record of a table starts `i * size` bytes into it. -/
public theorem drop_flatten_records {α : Type} {size i : Nat} {enc : α → List UInt8}
    {items : List α} (sized : ∀ item, (enc item).length = size) (hi : i < items.length) :
    ∀ rest : List UInt8,
      ((items.map enc).flatten ++ rest).drop (i * size) =
        enc items[i] ++ (((items.drop (i + 1)).map enc).flatten ++ rest) := by
  intro rest
  induction items generalizing i with
  | nil => simp at hi
  | cons item items ih =>
    cases i with
    | zero => simp
    | succ
      i =>
      rw [List.map_cons, List.flatten_cons, List.append_assoc,
        show (i + 1) * size = (enc item).length + i * size by
          rw [sized, Nat.succ_mul, Nat.add_comm],
        List.drop_length_add_append, ih (by simpa using hi)]
      simp

/-- A list is its elements at the indices below its length. -/
public theorem map_range_getD {α : Type} [Inhabited α] (items : List α) :
    (List.range items.length).map (fun k => items.getD k default) = items := by
  apply List.ext_getElem (by simp)
  intro k _ _
  simp_all [List.getD_eq_getElem?_getD]

/-! ## Tables ended by a zero record -/

/-- The shape of a table of records that a record with a zero key ends, as PE's import tables
are: the size of a record and the offset and width of its key. This is data. -/
public structure RecordShape where
  /-- the size of a record -/
  size : Nat
  /-- the offset of the key in a record -/
  key : Nat
  /-- the width of the key -/
  width : Nat

/-- The number of records from `pos` before the first whose key is zero, of at most `fuel`. -/
@[expose]
public def countRecords (shape : RecordShape) (bytes : List UInt8) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, pos =>
    if readLe bytes (pos + shape.key) shape.width = 0 then 0
    else countRecords shape bytes fuel (pos + shape.size) + 1

/-- Evidence that `bytes` at `pos` holds fixed-size records with nonzero keys followed by `rest`
whose key is zero, with `fuel` strictly greater than the record count. This is proof-only
evidence. -/
public structure RecordTable (shape : RecordShape) (bytes rest : List UInt8) (fuel pos : Nat)
    (records : List (List UInt8)) : Prop where
  /-- every record has `shape.size` bytes and a nonzero key regardless of trailing bytes -/
  each :
    ∀ record ∈ records,
      record.length = shape.size ∧ ∀ tail, readLe (record ++ tail) shape.key shape.width ≠ 0
  /-- the trailing bytes start with a zero key -/
  ends : readLe rest shape.key shape.width = 0
  /-- the fuel exceeds the number of records -/
  enough : records.length < fuel
  /-- `bytes` from `pos` consists of the flattened records followed by `rest` -/
  table : bytes.drop pos = records.flatten ++ rest

/-- Records of a shape whose keys are not zero, followed by bytes whose key is zero, count as
many as they are, when the fuel exceeds their number. -/
public theorem countRecords_flatten {shape : RecordShape} {bytes rest : List UInt8} {fuel pos : Nat}
    {records : List (List UInt8)} (spec : RecordTable shape bytes rest fuel pos records) :
    countRecords shape bytes fuel pos = records.length := by
  induction records generalizing pos fuel with
  | nil =>
    obtain ⟨fuel, rfl⟩ : ∃ less, fuel = less + 1 :=
      ⟨fuel - 1, by
        have enough := spec.enough
        simp at enough
        omega⟩
    simp [countRecords, ← readLe_drop, spec.table, spec.ends]
  | cons record later
    ih =>
    obtain ⟨fuel, rfl⟩ : ∃ less, fuel = less + 1 :=
      ⟨fuel - 1, by
        have enough := spec.enough
        simp at enough
        omega⟩
    obtain ⟨sized, keyed⟩ := spec.each record List.mem_cons_self
    have next :=
      ih (fuel := fuel) (pos := pos + shape.size)
        { each := fun other mem => spec.each other (List.mem_cons_of_mem _ mem)
          ends := spec.ends
          enough := by
            have enough := spec.enough
            simp at enough
            omega
          table := by
            rw [← List.drop_drop, spec.table, List.flatten_cons, List.append_assoc, ← sized,
              List.drop_left] }
    simp [countRecords, ← readLe_drop, spec.table, keyed, next]

/-! ## Names -/

/-- Core's `ByteArray.toList` is the list of the array's bytes. -/
theorem byteArray_toList (bytes : ByteArray) : bytes.toList = bytes.data.toList := by
  have loop : ∀ i r, ByteArray.toList.loop bytes i r = r.reverse ++ bytes.data.toList.drop i := by
    intro i r
    fun_induction ByteArray.toList.loop bytes i r with
    | case1 i r inside
      ih =>
      have inData : i < bytes.data.toList.length := by
        rw [Array.length_toList]
        exact inside
      rw [ih, List.drop_eq_getElem_cons (l := bytes.data.toList) inData]
      simp [ByteArray.get!, inside]
    | case2 i r
      outside =>
      have past : bytes.data.toList.length ≤ i := by
        rw [Array.length_toList]
        exact Nat.le_of_not_lt outside
      simp [List.drop_eq_nil_of_le past]
  simp [ByteArray.toList, loop]

/-- The UTF-8 bytes of a string decode back to it. -/
theorem fromUTF8_toUTF8 (name : String) :
    String.fromUTF8? ⟨name.toUTF8.toList.toArray⟩ = some name := by
  simp [String.fromUTF8?, byteArray_toList]
  exact ⟨name.isValidUTF8, rfl⟩

/-- A name stored with its ending zero in a table reads back, when it holds no zero byte. -/
public theorem readName_of_drop {table : List UInt8} {offset : Nat} {name : String}
    (found : ∃ rest, table.drop offset = cString name ++ rest) (noZero : 0 ∉ name.toUTF8.toList) :
    readName table offset = .ok name := by
  obtain ⟨rest, found⟩ := found
  have before : (cString name ++ rest).takeWhile (· ≠ 0) = name.toUTF8.toList := by
    rw [cString, List.append_assoc, List.takeWhile_append_of_pos]
    · simp
    · intro byte mem
      simp only [ne_eq, decide_eq_true_eq]
      rintro rfl
      exact noZero mem
  simp only [readName, found]
  rw [before, fromUTF8_toUTF8]
  rfl

/-- Every name of a table holds its bytes followed by a zero at its offset. -/
@[expose]
public def StringTable.Holds (table : StringTable) (names : List String) : Prop :=
  table.offsets.length = names.length ∧
    ∀ i (inRange : i < names.length),
      ∃ rest, table.bytes.drop (table.offset i) = cString names[i] ++ rest

/-- Adding names to a table that holds names keeps them and holds the new ones too. -/
theorem StringTable.holds_foldl (names : List String) {table : StringTable} {done : List String}
    (holds : table.Holds done) :
    (names.foldl
          (fun (table : StringTable) (name : String) =>
            { bytes := table.bytes ++ cString name,
              offsets := table.offsets ++ [table.bytes.length] })
          table).Holds
      (done ++ names) := by
  induction names generalizing table done with
  | nil => simpa using holds
  | cons name names
    ih =>
    rw [List.foldl_cons, show done ++ name :: names = (done ++ [name]) ++ names by simp]
    apply ih
    refine ⟨by simp [holds.1], fun i inRange => ?_⟩
    simp only [StringTable.offset, List.length_append, List.length_cons,
      List.length_nil] at inRange ⊢
    by_cases old : i < done.length
    · obtain ⟨rest, found⟩ := holds.2 i old
      have inside : table.offset i < table.bytes.length := by
        have := congrArg List.length found
        simp [cString] at this
        omega
      refine ⟨rest ++ cString name, ?_⟩
      simp only [StringTable.offset, List.getD_eq_getElem?_getD] at found inside ⊢
      rw [List.getElem?_append_left
          (by
            rw [holds.1]
            exact old),
        List.drop_append_of_le_length (Nat.le_of_lt inside), found, List.getElem_append_left old]
      simp
    · have last : i = done.length := by omega
      subst last
      refine ⟨[], ?_⟩
      simp [List.getD_eq_getElem?_getD, holds.1]

/-- A string table holds the names it is built from, whatever bytes it starts with. -/
public theorem StringTable.buildFrom_holds (start : List UInt8) (names : List String) :
    (StringTable.buildFrom start names).Holds names :=
  StringTable.holds_foldl names (done := []) ⟨rfl, fun _ inRange => by simp at inRange⟩

/-- A string table holds the names it is built from. -/
public theorem StringTable.build_holds (names : List String) :
    (StringTable.build names).Holds names :=
  StringTable.buildFrom_holds [0] names

/-- Each name of a string table starts inside it. -/
public theorem StringTable.offset_lt {table : StringTable} {names : List String}
    (holds : table.Holds names) : ∀ k < names.length, table.offset k < table.bytes.length := by
  intro k inRange
  obtain ⟨rest, found⟩ := holds.2 k inRange
  have := congrArg List.length found
  simp [cString] at this
  omega

/-! ## Reading without error -/

/-- A bind succeeds when both its steps do. -/
public theorem bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {y : β} :
    x >>= f = .ok y ↔ ∃ a, x = .ok a ∧ f a = .ok y := by cases x <;> simp [bind, Except.bind]

/-- A conditional succeeds when the branch taken does. -/
public theorem ite_eq_ok {ε α : Type} {c : Prop} [Decidable c] {a b : Except ε α} {y : α} :
    (if c then a else b) = .ok y ↔ (c ∧ a = .ok y) ∨ (¬c ∧ b = .ok y) := by split <;> simp_all

/-- A throw never succeeds. -/
public theorem throw_eq_ok {ε α : Type} {e : ε} {y : α} :
    (throw e : Except ε α) = .ok y ↔ False := by simp [throw, throwThe, MonadExceptOf.throw]

/-- A guarded continuation succeeds when the guard is false and the continuation succeeds. -/
public theorem guard_eq_ok {ε β : Type} {c : Prop} [Decidable c] {e : ε} {k : Except ε β} {y : β} :
    (if c then ((throw e : Except ε PUnit) >>= fun _ => k) else k) = .ok y ↔ ¬c ∧ k = .ok y := by
  by_cases h : c <;> simp [h, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- An option that is never `some` is `none`. -/
public theorem eq_none_of {α : Type} {o : Option α} (h : ∀ a, o = some a → False) : o = none := by
  cases o <;> simp_all

/-- Mapping a list without error gives the image of each element, when each succeeds. -/
public theorem mapM_ok_of_mem {α β ε : Type} {f : α → Except ε β} {g : α → β} {items : List α}
    (each : ∀ item ∈ items, f item = .ok (g item)) : items.mapM f = .ok (items.map g) := by
  induction items with
  | nil => rfl
  | cons item items ih =>
    simp [List.mapM_cons, each item List.mem_cons_self,
      ih (fun other mem => each other (List.mem_cons_of_mem _ mem)), pure, Except.pure, bind,
      Except.bind]

/-- Filtering and mapping without error gives each image, when each succeeds and is kept. -/
public theorem filterMapM_ok_of_mem {α β ε : Type} {f : α → Except ε (Option β)} {g : α → β}
    {items : List α} (each : ∀ item ∈ items, f item = .ok (some (g item))) :
    items.filterMapM f = .ok (items.map g) := by
  induction items with
  | nil => rfl
  | cons item items ih =>
    simp [List.filterMapM_cons, each item List.mem_cons_self,
      ih (fun other mem => each other (List.mem_cons_of_mem _ mem)), pure, Except.pure, bind,
      Except.bind]

/-- A loop that succeeds, over a body whose every result is to go on, ran the body without error
on each element. -/
public theorem forIn_each_ok {α ε : Type} {items : List α}
    {body : α → PUnit.{1} → Except ε (ForInStep PUnit.{1})} {done : PUnit.{1}}
    (yields : ∀ item result, body item PUnit.unit = .ok result → result = .yield PUnit.unit)
    (ok : forIn items PUnit.unit body = .ok done) :
    ∀ item ∈ items, ∃ result, body item PUnit.unit = .ok result := by
  induction items with
  | nil =>
    intro _ member
    cases member
  | cons first rest ih =>
    simp only [List.forIn_cons] at ok
    cases firstOk : body first PUnit.unit with
    | error message => simp [firstOk, bind, Except.bind] at ok
    | ok result =>
      rw [yields first result firstOk] at firstOk
      simp only [firstOk, bind, Except.bind] at ok
      intro item member
      rcases List.mem_cons.mp member with rfl | inRest
      · exact ⟨_, firstOk⟩
      · exact ih ok item inRest

end Millipede.Bytes
