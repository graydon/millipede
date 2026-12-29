module

public import Millipede.Object.CoffRead
import Millipede.Object.MachOReadProofs

/-!
# Proofs about the COFF reader

The headline is `readRelocatable_relocatableBytes`: reading the COFF relocatable file the writer
gives for a well-formed object gives the object in the form the writer stores it, `normalize`.

The proof follows the reader through the file. `readSectionHeaders` reads a table of section
headers back, which the PE loader's proofs share, `relocatable_parts` cuts the file where the
layout says each part starts, `section_read` reads each section, `symbols_read` each symbol from
its record and `relocs_read` each section's relocations from the table of relocations grouped by
section.
-/

namespace Millipede.Coff

open Millipede.Obj Millipede.Bytes

/-! ## Section headers -/

/-- A field of 8 bytes takes 8 bytes. -/
theorem field8_length (bytes : List UInt8) : (field8 bytes).length = 8 := by simp [field8, zeros]

/-- A field of 8 bytes holds bytes that take 8 bytes as they are. -/
theorem field8_of_length {bytes : List UInt8} (sized : bytes.length = 8) :
    field8 bytes = bytes := by simp [field8, ← sized]

/-- A section header takes 40 bytes. -/
public theorem SectionHeader.bytes_length (header : SectionHeader) :
    header.bytes.length = sectionHeaderSize := by
  simp [SectionHeader.bytes, length_le, field8_length, sectionHeaderSize]

/-- The numbers of a section header fit its fields and its name takes 8 bytes. This is
proof-only evidence. -/
public structure SectionHeader.Fits (header : SectionHeader) : Prop where
  /-- the name takes 8 bytes -/
  name : header.name.length = 8
  /-- the sizes, addresses, offsets and characteristics fit in 32 bits -/
  narrow :
    header.virtualSize < 2 ^ 32 ∧
      header.virtualAddress < 2 ^ 32 ∧
      header.rawSize < 2 ^ 32 ∧
      header.rawPointer < 2 ^ 32 ∧ header.relocPointer < 2 ^ 32 ∧ header.flags < 2 ^ 32
  /-- the number of relocations fits in 16 bits -/
  count : header.relocCount < 2 ^ 16

/-- A section header reads back, whatever bytes follow it, when its numbers fit. -/
public theorem readSectionHeader_bytes {header : SectionHeader} (fits : header.Fits) (rest : List UInt8) :
    readSectionHeader (header.bytes ++ rest) 0 = header := by
  have name := fits.name
  have narrow := fits.narrow
  have count := fits.count
  simp only [Nat.reducePow] at narrow count
  simp only [readSectionHeader, List.drop_zero, Nat.zero_add,
    show (header.bytes ++ rest).take 8 = header.name by
        simp only [SectionHeader.bytes, List.append_assoc, field8_of_length name,
          List.take_left' name]]
  simp [readLe_eq, SectionHeader.bytes, List.drop_append, field8_length, List.drop_eq_nil_of_le,
    length_le, leValue_le, Nat.mod_eq_of_lt, narrow, count]

/-- A table of section headers that fit reads back from any offset of a file. Each header is found
with `drop_flatten_records`. -/
public theorem readSectionHeaders {headers : List SectionHeader} (fits : ∀ header ∈ headers, header.Fits)
    (front rest : List UInt8) :
    (List.range headers.length).map
        (fun k =>
          readSectionHeader (front ++ ((headers.map SectionHeader.bytes).flatten ++ rest))
            (front.length + sectionHeaderSize * k)) =
      headers := by
  conv =>
    rhs
    rw [← map_range_getD headers]
  refine List.map_congr_left fun k inRange => ?_
  rw [List.mem_range] at inRange
  rw [show ∀ (f : List UInt8) o, readSectionHeader f o = readSectionHeader (f.drop o) 0 from
      fun _ _ => by simp [readSectionHeader, readLe_drop],
    ← List.drop_drop, List.drop_left, Nat.mul_comm,
    drop_flatten_records SectionHeader.bytes_length inRange,
    readSectionHeader_bytes (fits _ (List.getElem_mem inRange))]
  simp [List.getD_eq_getElem?_getD, inRange]

/-! ## The layout -/

/-- The contents of the sections before the `k`-th, then its own, then the others'. -/
theorem bodies_split {obj : Object} {k : Nat} (own : k < obj.sections.length) :
    ∃ tail,
      bodies obj =
        ((obj.sections.take k).map Section.bytes).flatten ++ (obj.sections[k].bytes ++ tail) := by
  have split :
    obj.sections = obj.sections.take k ++ obj.sections[k] :: obj.sections.drop (k + 1) := by
    rw [← List.drop_eq_getElem_cons own, List.take_append_drop]
  refine ⟨((obj.sections.drop (k + 1)).map Section.bytes).flatten, ?_⟩
  conv =>
    lhs
    rw [bodies, split]
  simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons]

/-- A relocation takes 10 bytes. -/
public theorem relocBytes_length (reloc : Reloc) : (relocBytes reloc).length = relocSize := by
  simp [relocBytes, length_le, relocSize]

/-- A symbol takes 18 bytes. -/
public theorem symbolBytes_length (nameOffset : Nat) (sym : Symbol) :
    (symbolBytes nameOffset sym).length = symbolSize := by simp [symbolBytes, length_le, symbolSize]

/-- The symbol table holds one record per symbol. -/
public theorem symbolTable_length (obj : Object) :
    (symbolTable obj).length = symbolSize * obj.symbols.length := by
  simp [symbolTable,
    length_flatten_records
        (fun entry : Nat × Symbol => symbolBytes ((symbolNames obj).offset entry.1) entry.2)
        (fun entry => symbolBytes_length _ _),
    Nat.mul_comm]

/-- The headers of an object's sections. -/
public abbrev headerTable (obj : Object) : List SectionHeader :=
  (List.range obj.sections.length).map (objectSectionHeader obj)

/-- The relocations of an object's file. -/
public abbrev relocTable (obj : Object) : List UInt8 :=
  ((MachO.groupedRelocs obj).map relocBytes).flatten

/-- The section headers of an object take 40 bytes each. -/
theorem headerTable_length (obj : Object) :
    ((headerTable obj).map SectionHeader.bytes).flatten.length =
      sectionHeaderSize * obj.sections.length := by
  rw [length_flatten_records _ SectionHeader.bytes_length]
  simp [Nat.mul_comm]

/-- Where the parts of an object's file start, as the layout says. This is proof-only
evidence. -/
public structure FileParts (obj : Object) : Prop where
  /-- the file starts with its header and the section headers -/
  headers :
    relocatableBytes obj =
      fileHeader obj ++
        (((headerTable obj).map SectionHeader.bytes).flatten ++
          (bodies obj ++ (relocTable obj ++ (symbolTable obj ++ (symbolNames obj).bytes))))
  /-- the sections' contents start after the headers -/
  data :
    (relocatableBytes obj).drop (layout obj).dataStart =
      bodies obj ++ (relocTable obj ++ (symbolTable obj ++ (symbolNames obj).bytes))
  /-- the relocations start at `relStart` -/
  relocs :
    (relocatableBytes obj).drop (layout obj).relStart =
      relocTable obj ++ (symbolTable obj ++ (symbolNames obj).bytes)
  /-- the symbols start at `symStart` -/
  symbols :
    (relocatableBytes obj).drop (layout obj).symStart = symbolTable obj ++ (symbolNames obj).bytes
  /-- the string table starts at `strStart` and ends the file -/
  strings : (relocatableBytes obj).drop (layout obj).strStart = (symbolNames obj).bytes

/-- An object's file header takes 20 bytes. -/
theorem fileHeader_length (obj : Object) : (fileHeader obj).length = fileHeaderSize := by
  simp [fileHeader, length_le, fileHeaderSize]

/-- An object's file holds each part where the layout says. -/
public theorem relocatable_parts (obj : Object) : FileParts obj := by
  have headers :
    relocatableBytes obj =
      fileHeader obj ++
        (((headerTable obj).map SectionHeader.bytes).flatten ++
          (bodies obj ++ (relocTable obj ++ (symbolTable obj ++ (symbolNames obj).bytes)))) := by
    simp [relocatableBytes]
  have data :
    (relocatableBytes obj).drop (layout obj).dataStart =
      bodies obj ++ (relocTable obj ++ (symbolTable obj ++ (symbolNames obj).bytes)) := by
    rw [headers, ← List.append_assoc]
    exact
      List.drop_left'
        (by simp only [List.length_append, fileHeader_length, headerTable_length, layout])
  have relocs :
    (relocatableBytes obj).drop (layout obj).relStart =
      relocTable obj ++ (symbolTable obj ++ (symbolNames obj).bytes) := by
    rw [show (layout obj).relStart = (layout obj).dataStart + (bodies obj).length from rfl, ←
      List.drop_drop, data, List.drop_left]
  have symbols :
    (relocatableBytes obj).drop (layout obj).symStart =
      symbolTable obj ++ (symbolNames obj).bytes := by
    rw [show
        (layout obj).symStart = (layout obj).relStart + relocSize * (MachO.groupedRelocs obj).length
        from rfl,
      ← List.drop_drop, relocs]
    exact List.drop_left' (by rw [length_flatten_records _ relocBytes_length, Nat.mul_comm])
  exact
    ⟨headers, data, relocs, symbols, by
      rw [show (layout obj).strStart = (layout obj).symStart + symbolSize * obj.symbols.length from
          rfl,
        ← List.drop_drop, symbols]
      exact List.drop_left' (symbolTable_length obj)⟩

/-- An object's file ends with its string table. -/
public theorem relocatable_length (obj : Object) :
    (relocatableBytes obj).length = (layout obj).strStart + (symbolNames obj).bytes.length := by
  rw [(relocatable_parts obj).headers]
  simp only [List.length_append, fileHeader_length, headerTable_length, relocTable,
    length_flatten_records _ relocBytes_length, symbolTable_length, layout, relocSize]
  omega

/-- The parts of a well-formed object's file lie within its first `2^32` bytes. This is
proof-only evidence. -/
public structure Bounded (obj : Object) : Prop where
  /-- the sections' contents lie before the relocations -/
  bodies : (layout obj).dataStart + (bodies obj).length = (layout obj).relStart
  /-- the relocations lie before the symbols -/
  relocs :
    (layout obj).relStart + relocSize * (MachO.groupedRelocs obj).length = (layout obj).symStart
  /-- the symbols lie before the strings, below `2^32` -/
  file : (layout obj).symStart ≤ (layout obj).strStart ∧ (layout obj).strStart < 2 ^ 32

/-- A well-formed object's file lies within `2^32` bytes, its parts in order. -/
public theorem bounded {obj : Object} (wellFormed : WellFormed obj) : Bounded obj := by
  have := relocatable_length obj
  have := wellFormed.file
  exact ⟨rfl, rfl, by simp [layout], by omega⟩

/-- The kind and the alignment number of a section read back from the characteristics the writer
gives. -/
theorem flags_read (kind : SectionKind) :
    ∀ code,
      code < 16 →
        flagsKind (kindFlags kind + code * 2 ^ 20) = kind ∧
          (kindFlags kind + code * 2 ^ 20) / 2 ^ 20 % 16 = code ∧
          kindFlags kind + code * 2 ^ 20 < 2 ^ 32 := by
  cases kind <;> decide

/-- The header of each section of a well-formed object fits its fields. -/
public theorem objectSectionHeader_fits {obj : Object} (wellFormed : WellFormed obj) {k : Nat}
    (own : k < obj.sections.length) : (objectSectionHeader obj k).Fits := by
  obtain ⟨-, relocs, file⟩ := bounded wellFormed
  obtain ⟨tail, split⟩ := bodies_split own
  obtain ⟨rest, grouped⟩ := MachO.groupedRelocs_split own
  have bodies := congrArg List.length split
  have count := congrArg List.length grouped
  have filtered : (MachO.sectionRelocs obj k).length ≤ obj.relocs.length :=
    List.length_filter_le _ _
  have align := (wellFormed.sections _ (List.getElem_mem own)).1
  have log : Nat.log2 obj.sections[k].align < 14 :=
    if z : obj.sections[k].align = 0 then by simp [z] else (Nat.log2_lt z).mpr align
  have flags :=
    (flags_read obj.sections[k].kind (Nat.log2 obj.sections[k].align + 1) (by omega)).2.2
  have := wellFormed.count.2
  simp only [List.length_append, List.length_flatten, List.map_map] at bodies count
  simp only [relocSize] at relocs
  refine ⟨field8_length _, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals
    simp only [objectSectionHeader, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem own,
      Option.getD_some, bodyOffset, layout, relocSize] at flags relocs file ⊢
  all_goals
    first
    | omega
    | (split <;> simp_all <;> omega)

/-! ## The sections read back -/

/-- A section as the writer stores it: named for its kind, with its alignment a power of two. -/
@[expose] public def normalSection (sec : Section) : Section :=
  { sec with
    name := sectName sec.kind, align := 2 ^ Nat.log2 sec.align }

/-- Each section of a well-formed object reads back in the writer's form. -/
public theorem section_read {obj : Object} (wellFormed : WellFormed obj) {k : Nat}
    (own : k < obj.sections.length) :
    readSection (relocatableBytes obj) (objectSectionHeader obj k) =
      normalSection obj.sections[k] := by
  obtain ⟨align, zeroed⟩ := wellFormed.sections _ (List.getElem_mem own)
  have log : Nat.log2 obj.sections[k].align < 14 :=
    if z : obj.sections[k].align = 0 then by simp [z] else (Nat.log2_lt z).mpr align
  obtain ⟨kind, code, -⟩ :=
    flags_read obj.sections[k].kind (Nat.log2 obj.sections[k].align + 1) (by omega)
  have sec : obj.sections.getD k default = obj.sections[k] := by
    simp [List.getD_eq_getElem?_getD, own]
  simp only [readSection, objectSectionHeader, sec, kind, code, Nat.add_one_ne_zero, ite_false,
    Nat.add_sub_cancel, normalSection]
  by_cases bss : obj.sections[k].kind = .bss
  · have zeros : zeros obj.sections[k].bytes.length = obj.sections[k].bytes :=
      (List.eq_replicate_iff.mpr ⟨rfl, zeroed bss⟩).symm
    simp [bss, zeros]
  · obtain ⟨tail, split⟩ := bodies_split own
    have contents :
      ((relocatableBytes obj).drop ((layout obj).dataStart + bodyOffset obj k)).take
          obj.sections[k].bytes.length =
        obj.sections[k].bytes := by
      rw [← List.drop_drop, (relocatable_parts obj).data, split, bodyOffset]
      simp
    simp [bss, contents]

/-! ## Symbols read back -/

/-- What makes one symbol's record read back: its name is at its offset of the string table and
has no zero byte, the offset fits in 32 bits, and its section is one of the `nsections` sections,
which number fewer than `2^15`, at an offset that fits in 32 bits. This is proof-only evidence. -/
public structure SymbolFits (strings : List UInt8) (nsections nameOffset : Nat) (sym : Symbol) : Prop where
  /-- the name's offset fits in 32 bits -/
  offset : nameOffset < 2 ^ 32
  /-- the name, with its ending zero, is at its offset of the string table -/
  named : ∃ tail, strings.drop nameOffset = cString sym.name ++ tail
  /-- the name has no zero byte -/
  noZero : 0 ∉ sym.name.toUTF8.toList
  /-- the section and the offset in it fit -/
  defined :
    ∀ place, sym.def? = some place → place.1 < nsections ∧ nsections < 2 ^ 15 ∧ place.2 < 2 ^ 32

/-- The record the writer gives a symbol reads back as the symbol, external when it is undefined
and without a size, whatever bytes follow it. -/
public theorem readSymbol_bytes {strings : List UInt8} {nsections nameOffset : Nat} {sym : Symbol}
    (fits : SymbolFits strings nsections nameOffset sym) (rest : List UInt8) :
    readSymbol (symbolBytes nameOffset sym ++ rest) strings nsections 0 =
      .ok
        { sym with
          global := sym.global || sym.def?.isNone, size := 0 } := by
  have offset := fits.offset
  have named := fits.named
  have noZero := fits.noZero
  have defined := fits.defined
  cases sym with
  | mk name def? global size =>
    simp only at named noZero defined ⊢
    simp only [Nat.reducePow] at offset
    have read := readName_of_drop named noZero
    cases def? with
    | none =>
      simp [readSymbol, symbolBytes, readLe_eq, drop_le_append, take_le_append, leValue_le, le_one,
        Core.Layout.bytesToNat, Nat.mod_eq_of_lt offset, read, classExternal, pure, Except.pure,
        bind, Except.bind]
    | some place =>
      obtain ⟨inRange, small, value⟩ := defined place rfl
      simp only [Nat.reducePow] at small value
      have sect : (place.1 + 1) % 65536 = place.1 + 1 := Nat.mod_eq_of_lt (by omega)
      cases global <;>
        simp [readSymbol, symbolBytes, readLe_eq, drop_le_append, take_le_append, leValue_le,
          le_one, Core.Layout.bytesToNat, Nat.mod_eq_of_lt offset, Nat.mod_eq_of_lt value, sect,
          read, classExternal, classStatic, pure, Except.pure, bind, Except.bind] <;>
        omega

/-- The symbol table of a well-formed object reads back as its symbols, undefined ones external
and none with a size. Each record is found with `drop_flatten_records`. -/
public theorem symbols_read {obj : Object} (wellFormed : WellFormed obj) :
    (List.range obj.symbols.length).mapM
        (fun i =>
          readSymbol (relocatableBytes obj) (symbolNames obj).bytes obj.sections.length
            ((layout obj).symStart + symbolSize * i)) =
      .ok
        (obj.symbols.map fun sym =>
          { sym with
            global := sym.global || sym.def?.isNone, size := 0 }) := by
  have := relocatable_length obj
  have := wellFormed.file
  have holds :=
    StringTable.buildFrom_holds
      (le 4 (4 + (((obj.symbols.map Symbol.name).map cString).flatten).length))
      (obj.symbols.map Symbol.name)
  conv =>
    rhs
    rw [← map_range_getD obj.symbols, List.map_map]
  refine mapM_ok_of_mem fun j mem => ?_
  rw [List.mem_range] at mem
  have items : j < ((List.range obj.symbols.length).zip obj.symbols).length := by simpa using mem
  rw [show ∀ (f s : List UInt8) n o, readSymbol f s n o = readSymbol (f.drop o) s n 0 from
      fun f s n o => by simp [readSymbol, readLe_drop],
    ← List.drop_drop, (relocatable_parts obj).symbols, symbolTable, Nat.mul_comm,
    drop_flatten_records
      (enc := fun entry : Nat × Symbol => symbolBytes ((symbolNames obj).offset entry.1) entry.2)
      (fun entry => symbolBytes_length _ _) items]
  simp only [List.getElem_zip, List.getElem_range]
  obtain ⟨placed, noZero⟩ := wellFormed.symbols _ (List.getElem_mem mem)
  obtain ⟨tail, named⟩ := holds.2 j (by simpa using mem)
  have nameIn := StringTable.offset_lt holds j (by simpa using mem)
  rw [readSymbol_bytes
      ⟨by
        simp only [symbolNames] at *
        omega,
        ⟨tail, by simpa [symbolNames] using named⟩, noZero,
        fun place defined =>
        ⟨(placed place defined).1, wellFormed.count.1, (placed place defined).2⟩⟩]
  simp [List.getD_eq_getElem?_getD, mem]

/-! ## Relocations read back -/

/-- What makes a relocation's record read back for section `k` with the sections read: it patches
that section, its symbol is one of `nsyms`, fewer than `2^32`, its offset fits in 32 bits, and
its field holds its addend. This is proof-only evidence. -/
public structure RelocFits (sections : List Section) (nsyms k : Nat) (reloc : Reloc) : Prop where
  /-- the relocation patches section `k` -/
  same : reloc.sectionIdx = k
  /-- its symbol is one of fewer than `2^32` -/
  symbol : reloc.symbol < nsyms ∧ nsyms < 2 ^ 32
  /-- its offset fits in 32 bits -/
  offset : reloc.offset < 2 ^ 32
  /-- its field holds its addend -/
  inPlace : InPlace (sections.getD k default).bytes reloc

/-- The record the writer gives a relocation reads back as the relocation, whatever bytes follow
it. -/
public theorem readReloc_bytes {sections : List Section} {nsyms k : Nat} {reloc : Reloc}
    (fits : RelocFits sections nsyms k reloc) (rest : List UInt8) :
    readReloc (relocBytes reloc ++ rest) sections nsyms k 0 = .ok reloc := by
  have same := fits.same
  have symbol := fits.symbol.1
  have count := fits.symbol.2
  have offset := fits.offset
  have inPlace := fits.inPlace
  cases reloc with
  | mk sectionIdx at' sym kind addend =>
    simp only at same symbol offset inPlace ⊢
    subst same
    simp only [Nat.reducePow] at offset count
    have type : rel32Type addend = 4 ∨ (5 ≤ rel32Type addend ∧ rel32Type addend ≤ 9) := by
      unfold rel32Type
      split <;> omega
    have fields :
      ∀ type < 65536,
        readLe (le 4 at' ++ (le 4 sym ++ (le 2 type ++ rest))) 0 4 = at' ∧
          readLe (le 4 at' ++ (le 4 sym ++ (le 2 type ++ rest))) 4 4 = sym ∧
          readLe (le 4 at' ++ (le 4 sym ++ (le 2 type ++ rest))) 8 2 = type := by
      intro type small
      simp [readLe_eq, drop_le_append, take_le_append, leValue_le, Nat.mod_eq_of_lt offset,
        Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (show sym < 4294967296 by omega)]
    rcases inPlace with ⟨rfl, low, high, field⟩ | ⟨rfl, low, high, field⟩ <;>
      simp only [List.getD_eq_getElem?_getD] at low high field
    · have back :
        signed 32 ((addend + rel32Type addend) % 4294967296).toNat - rel32Type addend = addend := by
        simp only [signed]
        split <;> omega
      obtain ⟨at'', sym', type'⟩ := fields (rel32Type addend) (by omega)
      have notAbs : rel32Type addend ≠ relAddr64 := by
        simp only [relAddr64]
        omega
      have range : 4 ≤ rel32Type addend ∧ rel32Type addend ≤ 9 := by omega
      simp only [relocBytes, relocType, List.append_assoc] at at'' sym' type' ⊢
      simp [readReloc, at'', sym', type', field, back, Nat.not_le.mpr symbol, notAbs, range, pure,
        Except.pure]
    · have back : signed 64 (addend % 18446744073709551616).toNat = addend := by
        simp only [signed]
        split <;> omega
      obtain ⟨at'', sym', type'⟩ := fields relAddr64 (by decide)
      simp only [relocBytes, relocType, List.append_assoc] at at'' sym' type' ⊢
      simp [readReloc, at'', sym', type', field, back, Nat.not_le.mpr symbol, pure, Except.pure,
        Except.pure]

/-- Each section's relocations read back from the table of relocations grouped by section. Each
record is found with `drop_flatten_records`. -/
public theorem relocs_read {obj : Object} (wellFormed : WellFormed obj) :
    (List.range obj.sections.length).mapM
        (fun k =>
          (List.range ((headerTable obj).getD k default).relocCount).mapM fun j =>
            readReloc (relocatableBytes obj) (obj.sections.map normalSection) obj.symbols.length k
              (((headerTable obj).getD k default).relocPointer + relocSize * j)) =
      .ok ((List.range obj.sections.length).map (MachO.sectionRelocs obj)) := by
  have bound := bounded wellFormed
  refine mapM_ok_of_mem fun k own => ?_
  rw [List.mem_range] at own
  simp only [show (headerTable obj).getD k default = objectSectionHeader obj k by
        simp [List.getD_eq_getElem?_getD, own]]
  obtain ⟨rest, grouped⟩ := MachO.groupedRelocs_split own
  conv =>
    rhs
    rw [← map_range_getD (MachO.sectionRelocs obj k)]
  refine mapM_ok_of_mem fun j inside => ?_
  rw [List.mem_range] at inside
  simp only [objectSectionHeader] at inside ⊢
  -- the `j`-th relocation of section `k` follows those of the sections before it
  have table :
    (relocatableBytes obj).drop
        ((layout obj).relStart +
          relocSize * ((List.range k).flatMap (MachO.sectionRelocs obj)).length) =
      ((MachO.sectionRelocs obj k).map relocBytes).flatten ++
        ((rest.map relocBytes).flatten ++ (symbolTable obj ++ (symbolNames obj).bytes)) := by
    rw [← List.drop_drop, (relocatable_parts obj).relocs, relocTable, grouped]
    simp only [List.map_append, List.flatten_append, List.append_assoc]
    exact List.drop_left' (by rw [length_flatten_records _ relocBytes_length, Nat.mul_comm])
  rw [show
      ∀ f o,
        readReloc f (obj.sections.map normalSection) obj.symbols.length k o =
          readReloc (f.drop o) (obj.sections.map normalSection) obj.symbols.length k 0
      from fun _ _ => by simp [readReloc, readLe_drop],
    ← List.drop_drop, table, Nat.mul_comm, drop_flatten_records relocBytes_length inside]
  -- the relocation is one of the object's and patches section `k`
  obtain ⟨member, same⟩ := List.mem_filter.mp (List.getElem_mem inside)
  simp only [decide_eq_true_eq] at same
  have relocOk := wellFormed.relocs _ member
  have symbols : obj.symbols.length < 2 ^ 32 := by
    have := bound.file
    have := bound.relocs
    simp only [layout, symbolSize] at *
    omega
  rw [readReloc_bytes ⟨same, ⟨relocOk.2.1, symbols⟩, relocOk.2.2.1, ?_⟩]
  · simp [List.getD_eq_getElem?_getD, inside]
  · have bytes :
      (obj.sections.getD (MachO.sectionRelocs obj k)[j].sectionIdx default).bytes =
        ((obj.sections.map normalSection).getD k default).bytes := by
      rw [same]
      simp [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases obj.sections[k]? <;> rfl
    rw [← bytes]
    exact relocOk.2.2.2

/-- Reading the COFF relocatable file the writer gives for a well-formed object gives the object
in the form the writer stores it. The proof rewrites each step of the reader in turn. -/
public theorem readRelocatable_relocatableBytes {obj : Object} (wellFormed : WellFormed obj) :
    readRelocatable (relocatableBytes obj) = .ok (normalize obj) := by
  have bound := bounded wellFormed
  have count := wellFormed.count.1
  have symbols : obj.symbols.length < 2 ^ 32 := by
    have := bound.file
    have := bound.relocs
    simp only [layout, symbolSize] at *
    omega
  -- the file header's fields read back
  have header :
    readLe (relocatableBytes obj) 0 2 = machineAmd64 ∧
      readLe (relocatableBytes obj) 16 2 = 0 ∧
      readLe (relocatableBytes obj) 2 2 = obj.sections.length ∧
      readLe (relocatableBytes obj) 8 4 = (layout obj).symStart ∧
      readLe (relocatableBytes obj) 12 4 = obj.symbols.length := by
    have symStart := bound.file
    simp only [Nat.reducePow] at count symbols symStart
    rw [(relocatable_parts obj).headers]
    simp [fileHeader, readLe_eq, drop_le_append, take_le_append, leValue_le, Nat.mod_eq_of_lt,
      symbols, machineAmd64, show (layout obj).symStart < 4294967296 by omega,
      show obj.sections.length < 65536 by omega]
  -- the section headers read back
  have headers :
    (List.range obj.sections.length).map
        (fun k =>
          readSectionHeader (relocatableBytes obj) (fileHeaderSize + sectionHeaderSize * k)) =
      headerTable obj := by
    have :=
      readSectionHeaders (headers := headerTable obj)
        (by
          simp only [headerTable, List.mem_map, List.mem_range]
          rintro _ ⟨k, own, rfl⟩
          exact objectSectionHeader_fits wellFormed own)
        (fileHeader obj)
        (bodies obj ++ (relocTable obj ++ (symbolTable obj ++ (symbolNames obj).bytes)))
    rw [← (relocatable_parts obj).headers, fileHeader_length] at this
    simpa using this
  have sections :
    (headerTable obj).map (readSection (relocatableBytes obj)) =
      obj.sections.map normalSection := by
    conv =>
      rhs
      rw [← map_range_getD obj.sections, List.map_map]
    simp only [headerTable, List.map_map]
    refine List.map_congr_left fun k own => ?_
    rw [List.mem_range] at own
    simp [section_read wellFormed own, List.getD_eq_getElem?_getD, own]
  simp only [readRelocatable, header.1, header.2.1, header.2.2.1, header.2.2.2.1, header.2.2.2.2,
    ne_eq, not_true_eq_false, ite_false, headers, sections,
    show
        (relocatableBytes obj).drop ((layout obj).symStart + symbolSize * obj.symbols.length) =
          (symbolNames obj).bytes
        from (relocatable_parts obj).strings,
    symbols_read wellFormed, relocs_read wellFormed, bind, Except.bind, pure, Except.pure]
  simp [normalize, normalSection, MachO.groupedRelocs, List.flatMap_def, wellFormed.machine]

end Millipede.Coff
