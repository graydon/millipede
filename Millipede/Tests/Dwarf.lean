module

public import Millipede.Object.Dwarf
public import Millipede.Object.ElfLoad
public import Millipede.Object.Link
public import Millipede.Object.Loader
public import Millipede.Core.Ty
public import Millipede.Tests.ObjectSamples

meta import Millipede.Object.Dwarf
meta import Millipede.Object.ElfLoad
meta import Millipede.Object.Link
meta import Millipede.Object.Loader
meta import Millipede.Core.Ty
meta import Millipede.Tests.ObjectSamples

/-!
# DWARF v4 debuginfo tests

Checks LEB128 round-trips, `.debug_abbrev` decoding, `.debug_line` encoding and special-opcode
packing, `.debug_info` type/subprogram encoding (`Core.Ty` conversion via `TypeBuilder`),
non-`SHF_ALLOC` ELF section headers across executables and relocatable objects (`x86_64`, `aarch64`,
`riscv64`), `Elf.load` and `Elf.readRelocatable` invariance, seeded negative checks, and axiom
hygiene.
-/

@[expose] public section

namespace Millipede.Tests.Dwarf

open Millipede.Obj Millipede.Bytes Millipede.Core Millipede.Dwarf Millipede.Elf
open Millipede.Linker Millipede.Loader Millipede.Tests.ObjectSamples

/-! ## Sample types, units, objects, and images -/

/-- Type table built from `Core.Ty` scalars, compounds, and `TypeBuilder.addNamedStruct`. -/
def sampleTypeBuild : BuiltType :=
  let b0 : TypeBuilder := {}
  let bU64 := b0.addCoreTy .w64 (.scalar .u64)
  let bI64 := bU64.builder.addCoreTy .w64 (.scalar .i64)
  let bU8 := bI64.builder.addCoreTy .w64 (.scalar .u8)
  let bBool := bU8.builder.addCoreTy .w64 (.scalar .bool)
  let bUsize := bBool.builder.addCoreTy .w64 (.scalar .usize)
  let bU32 := bUsize.builder.addCoreTy .w64 (.scalar .u32)
  let bI32 := bU32.builder.addCoreTy .w64 (.scalar .i32)
  let bUnit := bI32.builder.addCoreTy .w64 .unit
  let bArr := bUnit.builder.addCoreTy .w64 (.arr (.scalar .u64) 4)
  let bArrZero := bArr.builder.addCoreTy .w64 (.arr (.scalar .u8) 0)
  let bRef := bArrZero.builder.addCoreTy .w64 (.ref false (.scalar .u64))
  let bVoidPtr := bRef.builder.add (.pointer 8 none)
  let bSlice := bVoidPtr.builder.addCoreTy .w64 (.slice false (.scalar .u8))
  let bSlots := bSlice.builder.addCoreTy .w64 (.slots (.scalar .u64) 2)
  let bEnum := bSlots.builder.addCoreTy .w64
    (.enum (.cons .unit (.cons (.scalar .u64) .nil)) false)
  bEnum.builder.addNamedStruct .w64 "Point"
    [("x", .scalar .i64), ("y", .scalar .i64)]

/-- Sample `DebugUnit` for `ObjectSamples.exit42` (`relocate` offsets from `0` for `ET_REL` or
from `baseAddr` for `ET_EXEC`). -/
def makeExit42Debug (baseAddr : Nat) : DebugUnit :=
  let types := sampleTypeBuild.builder.types
  let textLen := (exit42.sections.getD 0 default).bytes.length
  let rows := lineRowsOfOffsets baseAddr [0, 7, 10] 1 5
  { producer := "Millipede 0.1",
    sourceFile := "exit42.mp",
    compDir := "/workspace",
    lowPc := baseAddr,
    highPc := baseAddr + textLen,
    types,
    subprograms :=
      [{ name := "_start", lowPc := baseAddr, highPc := baseAddr + textLen,
         declFile := 1, declLine := 5, returnType? := some sampleTypeBuild.index }],
    lineProgram :=
      { dirs := ["src"],
        files := [{ name := "exit42.mp", dirIdx := 1 }],
        rows,
        endPc := baseAddr + textLen } }

/-- Linked `ET_EXEC` image of `[answer, start]`. -/
def linkedExecImage : Image :=
  match link [answer, start] { entry := "_start", positionIndependent := false } with
  | .ok img => img
  | .error _ => default

/-- Linked `ET_DYN` (PIE) image of `[answer, start]`. -/
def linkedDynImage : Image :=
  match link [answer, start] { entry := "_start", positionIndependent := true } with
  | .ok img => img
  | .error _ => default

/-- Single-object `ET_EXEC` image of `[exit42]`. -/
def exit42ExecImage : Image :=
  match link [exit42] { entry := "_start", positionIndependent := false } with
  | .ok img => img
  | .error _ => default

/-- Compilation unit covering `[answer, start]` with subprograms for `exit_answer` and `_start`
plus multi-file line mappings. -/
def linkedExecDebug (image : Image) : DebugUnit :=
  let opts : LinkOptions := { entry := "_start", positionIndependent := image.positionIndependent }
  let runs := imageLayout [answer, start] opts
  let answerAddr := (sectionAddress runs 0 0).getD 0x400000
  let answerLen := (answer.sections.getD 0 default).bytes.length
  let startAddr := (sectionAddress runs 1 0).getD (answerAddr + answerLen)
  let startLen := (start.sections.getD 0 default).bytes.length
  let textSeg := image.segments.getD 0 default
  let textEnd := textSeg.vaddr + textSeg.bytes.length
  let rows : List LineRow :=
    [ { addr := answerAddr, file := 1, line := 3, column := 1, isStmt := true },
      { addr := answerAddr + 4, file := 1, line := 4, column := 3, isStmt := true },
      { addr := startAddr, file := 2, line := 2, column := 1, isStmt := true },
      { addr := startAddr + 5, file := 2, line := 3, column := 5, isStmt := false } ]
  { producer := "Millipede 0.1",
    sourceFile := "start.mp",
    compDir := "/workspace",
    lowPc := textSeg.vaddr,
    highPc := textEnd,
    types := sampleTypeBuild.builder.types,
    subprograms :=
      [ { name := "exit_answer", lowPc := answerAddr, highPc := answerAddr + answerLen,
          declFile := 1, declLine := 3, returnType? := none },
        { name := "_start", lowPc := startAddr, highPc := startAddr + startLen,
          declFile := 2, declLine := 2, returnType? := some sampleTypeBuild.index } ],
    lineProgram :=
      { dirs := ["lib", "app"],
        files := [{ name := "answer.mp", dirIdx := 1 }, { name := "start.mp", dirIdx := 2 }],
        rows,
        endPc := textEnd } }

/-- Rich line program exercising special opcodes, negative line delta, non-special advance,
column updates, and decreasing-address sequence reset. -/
def richLineProgram : LineProgram :=
  { dirs := ["src"],
    files := [{ name := "a.mp", dirIdx := 1 }, { name := "b.mp", dirIdx := 0 }],
    rows :=
      [ { addr := 0x1000, file := 1, line := 10, column := 4, isStmt := true },
        { addr := 0x1004, file := 1, line := 8, column := 4, isStmt := true },
        { addr := 0x1020, file := 2, line := 42, column := 1, isStmt := false },
        { addr := 0x1010, file := 1, line := 20, column := 0, isStmt := true } ],
    endPc := 0x1018 }

/-- Minimal well-formed AArch64 relocatable object for cross-target DWARF checks. -/
def aarch64Sample : Object :=
  { sections := [{ name := ".text", kind := .text, align := 4, bytes := [0x00, 0x00, 0x80, 0xd2, 0xc0, 0x03, 0x5f, 0xd6] }],
    symbols := [{ name := "_start", def? := some (0, 0), global := true, size := 8 }],
    relocs := [],
    machine := .aarch64 }

/-- Minimal well-formed RISC-V 64 relocatable object for cross-target DWARF checks. -/
def riscv64Sample : Object :=
  { sections := [{ name := ".text", kind := .text, align := 4, bytes := [0x93, 0x08, 0xd0, 0x05, 0x73, 0x00, 0x00, 0x00] }],
    symbols := [{ name := "_start", def? := some (0, 0), global := true, size := 8 }],
    relocs := [],
    machine := .riscv64 }

/-- Minimal `DebugUnit` for an 8-byte relocatable `.text` section starting at offset `0`. -/
def tinyObjDebug (source : String) : DebugUnit :=
  { sourceFile := source,
    lowPc := 0,
    highPc := 8,
    types := sampleTypeBuild.builder.types,
    subprograms := [{ name := "_start", lowPc := 0, highPc := 8, declFile := 1, declLine := 1 }],
    lineProgram :=
      { files := [{ name := source }],
        rows := lineRowsOfOffsets 0 [0, 4] 1 1,
        endPc := 8 } }

/-- Multi-function x86-64 relocatable object (`helper` at offset 0, `_start` at offset 6). -/
def multiFnObj : Object :=
  { sections :=
      [{ name := ".text", kind := .text, align := 16,
         bytes :=
           [ 0xb8, 0x2a, 0x00, 0x00, 0x00, 0xc3,
             0xe8, 0xf5, 0xff, 0xff, 0xff,
             0x89, 0xc7,
             0xb8, 0x3c, 0x00, 0x00, 0x00,
             0x0f, 0x05 ] }],
    symbols :=
      [ { name := "helper", def? := some (0, 0), global := false, size := 6 },
        { name := "_start", def? := some (0, 6), global := true, size := 14 } ],
    relocs := [],
    machine := .x86_64 }

/-- Multi-function `DebugUnit` for `multiFnObj` starting at `baseAddr`. -/
def multiFnDebug (baseAddr : Nat) : DebugUnit :=
  let rows : List LineRow :=
    [ { addr := baseAddr, file := 1, line := 2, column := 1, isStmt := true },
      { addr := baseAddr + 5, file := 1, line := 3, column := 1, isStmt := true },
      { addr := baseAddr + 6, file := 1, line := 6, column := 1, isStmt := true },
      { addr := baseAddr + 11, file := 1, line := 7, column := 3, isStmt := true },
      { addr := baseAddr + 13, file := 1, line := 8, column := 3, isStmt := true } ]
  { producer := "Millipede 0.1",
    sourceFile := "multi.mp",
    compDir := "/workspace",
    lowPc := baseAddr,
    highPc := baseAddr + 20,
    types := sampleTypeBuild.builder.types,
    subprograms :=
      [ { name := "helper", lowPc := baseAddr, highPc := baseAddr + 6,
          declFile := 1, declLine := 2, returnType? := some sampleTypeBuild.index,
          external := false },
        { name := "_start", lowPc := baseAddr + 6, highPc := baseAddr + 20,
          declFile := 1, declLine := 6, returnType? := none, external := true } ],
    lineProgram :=
      { dirs := ["src"],
        files := [{ name := "multi.mp", dirIdx := 1 }],
        rows,
        endPc := baseAddr + 20 } }

/-! ## Pure ELF section-header parser and DWARF checks -/

/-- Decode a zero-terminated ASCII/UTF-8 section name from `.shstrtab` at `offset`. -/
def readCStringAt (bytes : List UInt8) (offset : Nat) : String :=
  let rec go : Nat → List UInt8 → List UInt8
    | 0, _ => []
    | _ + 1, [] => []
    | fuel + 1, byte :: rest => if byte == 0 then [] else byte :: go fuel rest
  let raw := go 256 (bytes.drop offset)
  String.fromUTF8! ⟨raw.toArray⟩

/-- Read an ELF64 section's `sh_addr` field (`offset + 16`, 8 bytes). -/
def readSectionAddr (file : List UInt8) (offset : Nat) : Nat :=
  readLe file (offset + 16) 8

/-- A parsed ELF64 section header together with its index, resolved name, and `sh_addr`. This is
data. -/
structure ParsedSection where
  /-- ELF section index -/
  index : Nat
  /-- section name from `.shstrtab` -/
  name : String
  /-- parsed section header -/
  header : Elf.SectionHeader
  /-- `sh_addr` field -/
  addr : Nat
  deriving DecidableEq, Repr

/-- Parse all section headers from an ELF64 file byte list. -/
def parseSectionHeaders (file : List UInt8) : List ParsedSection :=
  let shoff := readLe file (shoffOffset .w64) 8
  let shnum := readLe file (shnumOffset .w64) 2
  let shstrndx := readLe file (shstrndxOffset .w64) 2
  let rawHeaders := (List.range shnum).map fun i =>
    (i, readSectionHeader .w64 file (shoff + i * sectionHeaderSize .w64),
      readSectionAddr file (shoff + i * sectionHeaderSize .w64))
  let shstrHdr := (rawHeaders.getD shstrndx (0, default, 0)).2.1
  let shstrBytes := Elf.contents file shstrHdr
  rawHeaders.map fun (index, header, addr) =>
    { index, name := readCStringAt shstrBytes header.name, header, addr }

/-- Check that every `.debug_*` and `.rela.debug_*` section is non-`SHF_ALLOC` with `sh_addr = 0`,
all three required DWARF sections are present with valid v4 headers, and `.rela.debug_*` sections
target their matching `.debug_*` section indices when present. -/
def checkElfDwarfHeaders (file : List UInt8) : Bool :=
  let secs := parseSectionHeaders file
  let findSec (name : String) : Option ParsedSection := secs.find? fun s => s.name == name
  let debugSecs := secs.filter fun s => s.name.startsWith ".debug_"
  let debugRelaSecs := secs.filter fun s => s.name.startsWith ".rela.debug_"
  let nonAllocDebug := debugSecs.all fun s =>
    s.header.type == Elf.shtProgbits && s.header.flags == 0 && s.addr == 0 &&
      !Elf.isLoaded s.header
  let nonAllocRela := debugRelaSecs.all fun s =>
    s.header.type == Elf.shtRela && s.header.flags == 0x40 && s.addr == 0 &&
      !Elf.isLoaded s.header && ((s.header.flags / 2) % 2 == 0)
  match findSec ".debug_abbrev", findSec ".debug_info", findSec ".debug_line" with
  | some abSec, some infoSec, some lineSec =>
    let abBytes := Elf.contents file abSec.header
    let infoBytes := Elf.contents file infoSec.header
    let lineBytes := Elf.contents file lineSec.header
    let infoOk := readLe infoBytes 0 4 + 4 == infoBytes.length &&
      readLe infoBytes 4 2 == dwarfVersion &&
      readLe infoBytes 6 4 == 0 &&
      readLe infoBytes 10 1 == dwarfAddrSize
    let lineOk := readLe lineBytes 0 4 + 4 == lineBytes.length &&
      readLe lineBytes 4 2 == dwarfVersion
    let abOk := !abBytes.isEmpty && abBytes.getLast? == some 0
    let relaInfoOk := match findSec ".rela.debug_info" with
      | none => true
      | some r => r.header.info == infoSec.index && r.header.size > 0
    let relaLineOk := match findSec ".rela.debug_line" with
      | none => true
      | some r => r.header.info == lineSec.index && r.header.size > 0
    nonAllocDebug && nonAllocRela && infoOk && lineOk && abOk && relaInfoOk && relaLineOk
  | _, _, _ => false

/-- Check that reading a relocatable ELF file recovers `Elf.normalize expected`. -/
def checkReadRelocMatches (bytes : List UInt8) (expected : Object) : Bool :=
  match Elf.readRelocatable bytes with
  | .ok parsed => parsed == Elf.normalize expected
  | .error _ => false

/-- Check `Elf.load` equality between `executableBytes` and `Elf.executableBytes` at `config`. -/
def checkLoadMatchesPlain (config : LoadConfig) (image : Image) (debug : DebugUnit) : Bool :=
  match Elf.load image.machine config (Dwarf.executableBytes image debug),
        Elf.load image.machine config (Elf.executableBytes image) with
  | .ok dwarfLoaded, .ok plainLoaded =>
    dwarfLoaded.mappings == plainLoaded.mappings &&
      dwarfLoaded.entry == plainLoaded.entry &&
      dwarfLoaded.stackPointer == plainLoaded.stackPointer &&
      dwarfLoaded.imports == plainLoaded.imports &&
      dwarfLoaded.stdHandles == plainLoaded.stdHandles
  | _, _ => false

/-! ## Pure DWARF v4 `.debug_line` statement decoder -/

/-- One decoded row emitted by the DWARF v4 line-number state machine. This is data. -/
structure DecodedLineEntry where
  /-- code address -/
  addr : Nat
  /-- 1-based file index -/
  file : Nat
  /-- 1-based line number -/
  line : Nat
  /-- column number -/
  column : Nat
  /-- statement flag -/
  isStmt : Bool
  /-- whether this entry was emitted by `DW_LNE_end_sequence` -/
  endSeq : Bool
  deriving DecidableEq, Repr

/-- Mutable registers of the DWARF v4 line-number state machine. This is data. -/
structure LineVmState where
  /-- current address -/
  addr : Nat
  /-- current 1-based file index -/
  file : Nat
  /-- current signed line number -/
  line : Int
  /-- current column number -/
  column : Nat
  /-- current `is_stmt` flag -/
  isStmt : Bool

/-- Execute DWARF v4 `.debug_line` statement bytes into a list of `DecodedLineEntry` rows. -/
def decodeLineOpsAux (lineBase : Int) (lineRange opcodeBase : Nat) (defaultIsStmt : Bool) :
    Nat → LineVmState → List UInt8 → Except String (List DecodedLineEntry)
  | 0, _, _ => .error "debug_line: statement stream exceeds fuel"
  | _, _, [] => .ok []
  | fuel + 1, st, op :: rest => do
    let opNat := op.toNat
    if opNat = 0 then
      let lenDec ← decodeUleb128 rest
      let extLen := lenDec.value
      let extBytes := lenDec.rest.take extLen
      let after := lenDec.rest.drop extLen
      match extBytes with
      | [] => .error "debug_line: empty extended opcode"
      | extOp :: extBody =>
        if extOp == dwLneEndSequence then
          let row : DecodedLineEntry :=
            { addr := st.addr, file := st.file, line := st.line.toNat,
              column := st.column, isStmt := st.isStmt, endSeq := true }
          let reset : LineVmState :=
            { addr := 0, file := 1, line := 1, column := 0, isStmt := defaultIsStmt }
          let tail ← decodeLineOpsAux lineBase lineRange opcodeBase defaultIsStmt fuel reset after
          .ok (row :: tail)
        else if extOp == dwLneSetAddress then
          let nextSt := { st with addr := readLe extBody 0 8 }
          decodeLineOpsAux lineBase lineRange opcodeBase defaultIsStmt fuel nextSt after
        else
          decodeLineOpsAux lineBase lineRange opcodeBase defaultIsStmt fuel st after
    else if opNat < opcodeBase then
      if op == dwLnsCopy then
        let row : DecodedLineEntry :=
          { addr := st.addr, file := st.file, line := st.line.toNat,
            column := st.column, isStmt := st.isStmt, endSeq := false }
        let tail ← decodeLineOpsAux lineBase lineRange opcodeBase defaultIsStmt fuel st rest
        .ok (row :: tail)
      else if op == dwLnsAdvancePc then
        let dec ← decodeUleb128 rest
        let nextSt := { st with addr := st.addr + dec.value }
        decodeLineOpsAux lineBase lineRange opcodeBase defaultIsStmt fuel nextSt dec.rest
      else if op == dwLnsAdvanceLine then
        let dec ← decodeSleb128 rest
        let nextSt := { st with line := st.line + dec.value }
        decodeLineOpsAux lineBase lineRange opcodeBase defaultIsStmt fuel nextSt dec.rest
      else if op == dwLnsSetFile then
        let dec ← decodeUleb128 rest
        let nextSt := { st with file := dec.value }
        decodeLineOpsAux lineBase lineRange opcodeBase defaultIsStmt fuel nextSt dec.rest
      else if op == dwLnsSetColumn then
        let dec ← decodeUleb128 rest
        let nextSt := { st with column := dec.value }
        decodeLineOpsAux lineBase lineRange opcodeBase defaultIsStmt fuel nextSt dec.rest
      else if op == dwLnsNegateStmt then
        let nextSt := { st with isStmt := !st.isStmt }
        decodeLineOpsAux lineBase lineRange opcodeBase defaultIsStmt fuel nextSt rest
      else
        .error s!"debug_line: unsupported standard opcode {opNat}"
    else
      let adj := opNat - opcodeBase
      let dAddr := adj / lineRange
      let dLine : Int := ((adj % lineRange : Nat) : Int) + lineBase
      let nextSt := { st with addr := st.addr + dAddr, line := st.line + dLine }
      let row : DecodedLineEntry :=
        { addr := nextSt.addr, file := nextSt.file, line := nextSt.line.toNat,
          column := nextSt.column, isStmt := nextSt.isStmt, endSeq := false }
      let tail ← decodeLineOpsAux lineBase lineRange opcodeBase defaultIsStmt fuel nextSt rest
      .ok (row :: tail)

/-- Decode a complete DWARF v4 `.debug_line` section into its emitted line-table rows. -/
def decodeDebugLineRows (bytes : List UInt8) : Except String (List DecodedLineEntry) := do
  let unitLen := readLe bytes 0 4
  let version := readLe bytes 4 2
  let headerLen := readLe bytes 6 4
  if unitLen + 4 != bytes.length then
    .error "debug_line: unit_length mismatch"
  else if version != dwarfVersion then
    .error s!"debug_line: unexpected version {version}"
  else
    let defaultIsStmt := readLe bytes 12 1 != 0
    let lineBaseRaw := readLe bytes 13 1
    let lineBase : Int :=
      if lineBaseRaw < 128 then (lineBaseRaw : Int) else (lineBaseRaw : Int) - 256
    let lineRange := readLe bytes 14 1
    let opcodeBase := readLe bytes 15 1
    let stmts := bytes.drop (10 + headerLen)
    let init : LineVmState :=
      { addr := 0, file := 1, line := 1, column := 0, isStmt := defaultIsStmt }
    decodeLineOpsAux lineBase lineRange opcodeBase defaultIsStmt (stmts.length + 1) init stmts

/-- Convert a `LineRow` to a non-terminating `DecodedLineEntry`. -/
def lineRowToDecoded (row : LineRow) : DecodedLineEntry :=
  { addr := row.addr, file := row.file, line := row.line,
    column := row.column, isStmt := row.isStmt, endSeq := false }

/-! ## Seeded corruptions for negative verification -/

/-- Replace byte `idx` in `xs` with `val`. -/
def setByteAt (xs : List UInt8) (idx : Nat) (val : UInt8) : List UInt8 :=
  xs.take idx ++ [val] ++ xs.drop (idx + 1)

/-- Seeded bug 1: mark the `.debug_line` section header with `SHF_ALLOC` (`0x2`). -/
def seedAllocFlagOnDebugLine (file : List UInt8) : List UInt8 :=
  let secs := parseSectionHeaders file
  let shoff := readLe file (shoffOffset .w64) 8
  match secs.find? fun s => s.name == ".debug_line" with
  | none => file
  | some s => setByteAt file (shoff + s.index * sectionHeaderSize .w64 + 8) 2

/-- Seeded bug 2: corrupt the `.debug_line` DWARF version from `4` to `99`. -/
def seedBadDebugLineVersion (file : List UInt8) : List UInt8 :=
  let secs := parseSectionHeaders file
  match secs.find? fun s => s.name == ".debug_line" with
  | none => file
  | some s => setByteAt file (s.header.offset + 4) 99

/-! ## `#guard` unit and integration checks -/

-- LEB128 round-trips (including edge values up to 64 bits)
#guard [0, 1, 63, 64, 127, 128, 16383, 16384, 2 ^ 32 - 1, 2 ^ 64 - 1].all fun n =>
  match decodeUleb128 (encodeUleb128 n ++ [0xaa]) with
  | .ok decoded => decoded == { value := n, rest := [0xaa] }
  | .error _ => false

#guard [(0 : Int), 1, -1, 63, -64, 64, -65, 8191, -8192,
    -(2 ^ 63 : Int), (2 ^ 63 : Int) - 1].all fun z =>
  match decodeSleb128 (encodeSleb128 z ++ [0x55]) with
  | .ok decoded => decoded == { value := z, rest := [0x55] }
  | .error _ => false

-- `.debug_abbrev` decoding and terminator
#guard
  match decodeAbbrevTableAux 16 16 standardAbbrevBytes with
  | .ok decoded => decoded == { value := standardAbbrevs, rest := [] }
  | .error _ => false
#guard standardAbbrevBytes.getLast? == some 0

-- Special opcode compression and inverse decoding
#guard match specialOpcode? 3 (-2) with
  | some op =>
    defaultOpcodeBase ≤ op.toNat &&
      (op.toNat - defaultOpcodeBase) / defaultLineRange == 3 &&
      (((op.toNat - defaultOpcodeBase) % defaultLineRange : Nat) : Int) + defaultLineBase == -2
  | none => false
#guard (specialOpcode? 0 9).isNone
#guard (specialOpcode? 30 0).isNone

-- `.debug_line` header, multi-sequence encoding, and decoded line-table rows
#guard
  let enc := encodeDebugLine richLineProgram false
  let expected : List DecodedLineEntry :=
    [ lineRowToDecoded (richLineProgram.rows.getD 0 { addr := 0, line := 1 }),
      lineRowToDecoded (richLineProgram.rows.getD 1 { addr := 0, line := 1 }),
      lineRowToDecoded (richLineProgram.rows.getD 2 { addr := 0, line := 1 }),
      { addr := 0x1020, file := 2, line := 42, column := 1, isStmt := false, endSeq := true },
      lineRowToDecoded (richLineProgram.rows.getD 3 { addr := 0, line := 1 }),
      { addr := 0x1018, file := 1, line := 20, column := 0, isStmt := true, endSeq := true } ]
  readLe enc.bytes 0 4 + 4 == enc.bytes.length &&
    readLe enc.bytes 4 2 == 4 &&
    readLe enc.bytes 6 4 == (debugLinePrologue richLineProgram).length &&
    enc.addrSlots.length == 2 &&
    (match decodeDebugLineRows enc.bytes with
     | .ok rows => rows == expected
     | .error _ => false)

#guard
  let debug := linkedExecDebug linkedExecImage
  let enc := encodeDebugLine debug.lineProgram false
  let expected :=
    debug.lineProgram.rows.map lineRowToDecoded ++
      [{ addr := debug.lineProgram.endPc, file := 2, line := 3, column := 5,
         isStmt := false, endSeq := true }]
  match decodeDebugLineRows enc.bytes with
  | .ok rows => rows == expected
  | .error _ => false

#guard
  let base := (exit42ExecImage.segments.getD 0 default).vaddr
  let debug := makeExit42Debug base
  let enc := encodeDebugLine debug.lineProgram false
  let expected :=
    debug.lineProgram.rows.map lineRowToDecoded ++
      [{ addr := debug.lineProgram.endPc, file := 1, line := 7, column := 0,
         isStmt := true, endSeq := true }]
  match decodeDebugLineRows enc.bytes with
  | .ok rows => rows == expected
  | .error _ => false

-- `TypeBuilder` deduplication and DIE offset slicing match
#guard
  let b1 := TypeBuilder.addCoreTy .w64 {} (.scalar .u64)
  let b2 := b1.builder.addCoreTy .w64 (.scalar .u64)
  b1.index == b2.index && b1.builder == b2.builder

#guard
  let debug := linkedExecDebug linkedExecImage
  let bytes := (encodeDebugInfo debug false).bytes
  let offsets := typeDieOffsets debug false
  let resolve (idx : Nat) : Nat := offsets.getD idx 0
  (List.range debug.types.length).all fun i =>
    let off := offsets.getD i 0
    let die := encodeTypeDie resolve (debug.types.getD i default)
    (bytes.drop off).take die.length == die

-- Multi-function `.debug_info` subprogram DIEs, `high_pc` bounds, and `addrSlots`
#guard
  let debug := linkedExecDebug linkedExecImage
  let enc := encodeDebugInfo debug false
  let offsets := typeDieOffsets debug false
  let resolve (idx : Nat) : Nat := offsets.getD idx 0
  let typesBytes := (debug.types.map (encodeTypeDie resolve)).flatten
  let subsStart := debugInfoHeaderSize + (encodeCuDie debug false).bytes.length + typesBytes.length
  let sub0 := encodeSubprogramDie resolve subsStart false (debug.subprograms.getD 0 default)
  let sub1Off := subsStart + sub0.bytes.length
  let sub1 := encodeSubprogramDie resolve sub1Off false (debug.subprograms.getD 1 default)
  enc.addrSlots.length == 1 + debug.subprograms.length &&
    (enc.bytes.drop subsStart).take sub0.bytes.length == sub0.bytes &&
    (enc.bytes.drop sub1Off).take sub1.bytes.length == sub1.bytes &&
    enc.bytes.drop (sub1Off + sub1.bytes.length) == [0]

-- Multi-function `ET_REL` object with 2 subprograms and `.rela.debug_info` / `.rela.debug_line`
#guard
  let relBytes := Dwarf.relocatableBytes multiFnObj (multiFnDebug 0)
  let secs := parseSectionHeaders relBytes
  let relaInfo := secs.find? fun s => s.name == ".rela.debug_info"
  let relaLine := secs.find? fun s => s.name == ".rela.debug_line"
  checkElfDwarfHeaders relBytes &&
    checkReadRelocMatches relBytes multiFnObj &&
    (relaInfo.map (·.header.size)) == some (3 * Elf.relaEntrySize .w64) &&
    (relaLine.map (·.header.size)) == some (Elf.relaEntrySize .w64)

-- Linked `ET_EXEC` DWARF executable checks + `Elf.load` invariance
#guard checkElfDwarfHeaders (Dwarf.executableBytes linkedExecImage (linkedExecDebug linkedExecImage))
#guard checkLoadMatchesPlain
  { loadBias := 0, stackTop := 0x700000, stackSize := 0x1000, background := fun _ => 0 }
  linkedExecImage (linkedExecDebug linkedExecImage)

-- Linked `ET_DYN` (PIE) DWARF executable checks + `Elf.load` invariance with nonzero load bias
#guard checkElfDwarfHeaders (Dwarf.executableBytes linkedDynImage (linkedExecDebug linkedDynImage))
#guard checkLoadMatchesPlain
  { loadBias := 0x1000000, stackTop := 0x700000, stackSize := 0x1000, background := fun _ => 0 }
  linkedDynImage (linkedExecDebug linkedDynImage)

-- Single-object `exit42` `ET_EXEC` DWARF executable checks
#guard
  let base := (exit42ExecImage.segments.getD 0 default).vaddr
  let dbg := makeExit42Debug base
  checkElfDwarfHeaders (Dwarf.executableBytes exit42ExecImage dbg) &&
    checkLoadMatchesPlain
      { loadBias := 0, stackTop := 0x700000, stackSize := 0x1000, background := fun _ => 0 }
      exit42ExecImage dbg

-- Relocatable `ET_REL` DWARF checks & `Elf.readRelocatable` invariance across `x86_64`, `aarch64`, `riscv64`
#guard
  let relBytes := Dwarf.relocatableBytes exit42 (makeExit42Debug 0)
  checkElfDwarfHeaders relBytes && checkReadRelocMatches relBytes exit42

#guard
  let a64Bytes := Dwarf.relocatableBytes aarch64Sample (tinyObjDebug "a64.mp")
  checkElfDwarfHeaders a64Bytes && checkReadRelocMatches a64Bytes aarch64Sample

#guard
  let rv64Bytes := Dwarf.relocatableBytes riscv64Sample (tinyObjDebug "rv64.mp")
  checkElfDwarfHeaders rv64Bytes && checkReadRelocMatches rv64Bytes riscv64Sample

-- Negative seeded checks must reject `SHF_ALLOC` on `.debug_line` and invalid DWARF version
#guard
  let good := Dwarf.executableBytes linkedExecImage (linkedExecDebug linkedExecImage)
  !checkElfDwarfHeaders (seedAllocFlagOnDebugLine good) &&
    !checkElfDwarfHeaders (seedBadDebugLineVersion good)

/-! ## Axiom hygiene for DWARF theorems -/

/-- info: 'Millipede.Dwarf.decodeUleb128_encodeUleb128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Dwarf.decodeUleb128_encodeUleb128

/-- info: 'Millipede.Dwarf.decodeSleb128_encodeSleb128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Dwarf.decodeSleb128_encodeSleb128

/-- info: 'Millipede.Dwarf.decodeAbbrevTable_standard' does not depend on any axioms -/
#guard_msgs in #print axioms Millipede.Dwarf.decodeAbbrevTable_standard

/-- info: 'Millipede.Dwarf.specialOpcode_decodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Dwarf.specialOpcode_decodes

/-- info: 'Millipede.Dwarf.encodeDebugLine_header_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Dwarf.encodeDebugLine_header_reads

/-- info: 'Millipede.Dwarf.encodeDebugInfo_header_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Dwarf.encodeDebugInfo_header_reads

/-- info: 'Millipede.Dwarf.encodeDebugInfo_drop_typeOffset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Dwarf.encodeDebugInfo_drop_typeOffset

/-- info: 'Millipede.Dwarf.load_executableBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Dwarf.load_executableBytes

/-- info: 'Millipede.Dwarf.readRelocatable_relocatableBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.Dwarf.readRelocatable_relocatableBytes

end Millipede.Tests.Dwarf
