module

public import Millipede.Object.ElfLoad
public import Millipede.Object.ElfRead
public import Millipede.Object.Elf
public import Millipede.Object.Bytes
public import Millipede.Core.Layout
public import Millipede.Object.ElfLoadProofs
public import Millipede.Object.ElfReadProofs

/-!
# Minimal DWARF v4 debug information

This module implements minimal DWARF v4 debug section builders and opt-in ELF64 emitters for
relocatable objects (`relocatableBytes`) and executables (`executableBytes`), following
`DECISIONS.md` #38: line number programs (`.debug_line`), abbreviation tables (`.debug_abbrev`),
and compilation units with subprograms and base, pointer, structure, field and array type entries
(`.debug_info`). All emitted debug sections are non-`SHF_ALLOC` (`flags = 0`, `addr = 0`), so the
ELF loader and relocatable reader ignore them. This module currently targets 64-bit ELF (`ELF64`)
only.

Theorem map:
- `decodeUleb128_encodeUleb128` and `decodeSleb128_encodeSleb128` prove LEB128 round-trip
  correctness for all 64-bit unsigned and signed integers.
- `decodeAbbrevTable_standard` and `standardAbbrevBytes_ends_zero` prove well-formedness of
  `.debug_abbrev`.
- `encodeDebugLine_header_reads` and `specialOpcode_decodes` prove `.debug_line` v4 header
  layout and special-opcode compression.
- `encodeDebugInfo_header_reads`, `encodeDebugInfo_drop_typeOffset`, and
  `typeDieOffsets_in_bounds` prove `.debug_info` v4 header layout and exact `DW_FORM_ref4` type
  DIE offsets.
- `load_executableBytes_eq` and `load_executableBytes` prove that `Elf.load` produces the exact
  same `Loader.Loaded` state on DWARF-annotated executables as on plain `Elf.executableBytes`.
- `readRelocatable_relocatableBytes` proves that `Elf.readRelocatable` ignores the debug
  sections and reads back `Elf.normalize obj`.
-/

namespace Millipede.Dwarf

open Millipede.Obj Millipede.Bytes Millipede.Core

/-! ## DWARF v4 constants -/

/-- The DWARF format version emitted by this module: DWARF version 4. -/
@[expose] public def dwarfVersion : Nat :=
  4

/-- The size of a target address in bytes on 64-bit ELF targets. -/
@[expose] public def dwarfAddrSize : Nat :=
  8

/-- `DW_CHILDREN_no`: a DIE abbreviation has no child DIEs. -/
@[expose] public def dwChildrenNo : Nat :=
  0

/-- `DW_CHILDREN_yes`: a DIE abbreviation is followed by child DIEs ended by `0`. -/
@[expose] public def dwChildrenYes : Nat :=
  1

/-- DWARF tag constants (`DW_TAG_*`). -/
@[expose] public def dwTagArrayType : Nat :=
  0x01

@[inherit_doc dwTagArrayType, expose] public def dwTagMember : Nat :=
  0x0d

@[inherit_doc dwTagArrayType, expose] public def dwTagPointerType : Nat :=
  0x0f

@[inherit_doc dwTagArrayType, expose] public def dwTagCompileUnit : Nat :=
  0x11

@[inherit_doc dwTagArrayType, expose] public def dwTagStructureType : Nat :=
  0x13

@[inherit_doc dwTagArrayType, expose] public def dwTagSubrangeType : Nat :=
  0x21

@[inherit_doc dwTagArrayType, expose] public def dwTagBaseType : Nat :=
  0x24

@[inherit_doc dwTagArrayType, expose] public def dwTagSubprogram : Nat :=
  0x2e

/-- DWARF attribute name constants (`DW_AT_*`). -/
@[expose] public def dwAtName : Nat :=
  0x03

@[inherit_doc dwAtName, expose] public def dwAtByteSize : Nat :=
  0x0b

@[inherit_doc dwAtName, expose] public def dwAtStmtList : Nat :=
  0x10

@[inherit_doc dwAtName, expose] public def dwAtLowPc : Nat :=
  0x11

@[inherit_doc dwAtName, expose] public def dwAtHighPc : Nat :=
  0x12

@[inherit_doc dwAtName, expose] public def dwAtLanguage : Nat :=
  0x13

@[inherit_doc dwAtName, expose] public def dwAtCompDir : Nat :=
  0x1b

@[inherit_doc dwAtName, expose] public def dwAtProducer : Nat :=
  0x25

@[inherit_doc dwAtName, expose] public def dwAtUpperBound : Nat :=
  0x2f

@[inherit_doc dwAtName, expose] public def dwAtCount : Nat :=
  0x37

@[inherit_doc dwAtName, expose] public def dwAtDataMemberLocation : Nat :=
  0x38

@[inherit_doc dwAtName, expose] public def dwAtDeclFile : Nat :=
  0x3a

@[inherit_doc dwAtName, expose] public def dwAtDeclLine : Nat :=
  0x3b

@[inherit_doc dwAtName, expose] public def dwAtEncoding : Nat :=
  0x3e

@[inherit_doc dwAtName, expose] public def dwAtExternal : Nat :=
  0x3f

@[inherit_doc dwAtName, expose] public def dwAtType : Nat :=
  0x49

/-- DWARF attribute form constants (`DW_FORM_*`). -/
@[expose] public def dwFormAddr : Nat :=
  0x01

@[inherit_doc dwFormAddr, expose] public def dwFormData2 : Nat :=
  0x05

@[inherit_doc dwFormAddr, expose] public def dwFormData4 : Nat :=
  0x06

@[inherit_doc dwFormAddr, expose] public def dwFormData8 : Nat :=
  0x07

@[inherit_doc dwFormAddr, expose] public def dwFormString : Nat :=
  0x08

@[inherit_doc dwFormAddr, expose] public def dwFormData1 : Nat :=
  0x0b

@[inherit_doc dwFormAddr, expose] public def dwFormFlag : Nat :=
  0x0c

@[inherit_doc dwFormAddr, expose] public def dwFormRef4 : Nat :=
  0x13

@[inherit_doc dwFormAddr, expose] public def dwFormSecOffset : Nat :=
  0x17

/-- DWARF base-type encoding constants (`DW_ATE_*`). -/
def dwAteAddress : Nat :=
  0x01

@[inherit_doc dwAteAddress, expose] public def dwAteBoolean : Nat :=
  0x02

@[inherit_doc dwAteAddress, expose] public def dwAteSigned : Nat :=
  0x05

@[inherit_doc dwAteAddress, expose] public def dwAteUnsigned : Nat :=
  0x07

@[inherit_doc dwAteAddress, expose] public def dwAteUnsignedChar : Nat :=
  0x08

/-- `DW_LANG_C99`, used as a standard DWARF v4 language code recognized by all tools. -/
@[expose] public def dwLangC99 : Nat :=
  0x000c

/-- Standard DWARF v4 line-program opcodes (`DW_LNS_*`). -/
@[expose] public def dwLnsCopy : UInt8 :=
  1

@[inherit_doc dwLnsCopy, expose] public def dwLnsAdvancePc : UInt8 :=
  2

@[inherit_doc dwLnsCopy, expose] public def dwLnsAdvanceLine : UInt8 :=
  3

@[inherit_doc dwLnsCopy, expose] public def dwLnsSetFile : UInt8 :=
  4

@[inherit_doc dwLnsCopy, expose] public def dwLnsSetColumn : UInt8 :=
  5

@[inherit_doc dwLnsCopy, expose] public def dwLnsNegateStmt : UInt8 :=
  6

/-- Extended DWARF v4 line-program opcodes (`DW_LNE_*`). -/
@[expose] public def dwLneEndSequence : UInt8 :=
  1

@[inherit_doc dwLneEndSequence, expose] public def dwLneSetAddress : UInt8 :=
  2

/-- The line-base parameter of the `.debug_line` v4 header (`-5`). -/
@[expose] public def defaultLineBase : Int :=
  -5

/-- The encoded unsigned byte for `defaultLineBase` in two's complement (`251`). -/
@[expose] public def defaultLineBaseByte : UInt8 :=
  251

/-- The line-range parameter of the `.debug_line` v4 header (`14`). -/
@[expose] public def defaultLineRange : Nat :=
  14

/-- The first special opcode number in the `.debug_line` v4 header (`13`). -/
@[expose] public def defaultOpcodeBase : Nat :=
  13

/-- Operand counts for standard opcodes 1 through 12 in DWARF v4. -/
@[expose] public def stdOpcodeLengths : List UInt8 :=
  [0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1]

/-- Abbreviation codes used in the standard `.debug_abbrev` table. -/
@[expose] public def abbrevCompileUnit : Nat :=
  1

@[inherit_doc abbrevCompileUnit, expose] public def abbrevBaseType : Nat :=
  2

@[inherit_doc abbrevCompileUnit, expose] public def abbrevPointerType : Nat :=
  3

@[inherit_doc abbrevCompileUnit, expose] public def abbrevVoidPointerType : Nat :=
  4

@[inherit_doc abbrevCompileUnit, expose] public def abbrevStructType : Nat :=
  5

@[inherit_doc abbrevCompileUnit, expose] public def abbrevMember : Nat :=
  6

@[inherit_doc abbrevCompileUnit, expose] public def abbrevArrayType : Nat :=
  7

@[inherit_doc abbrevCompileUnit, expose] public def abbrevSubrangeUpper : Nat :=
  8

@[inherit_doc abbrevCompileUnit, expose] public def abbrevSubrangeCount : Nat :=
  9

@[inherit_doc abbrevCompileUnit, expose] public def abbrevSubprogramVoid : Nat :=
  10

@[inherit_doc abbrevCompileUnit, expose] public def abbrevSubprogramTyped : Nat :=
  11

@[inherit_doc abbrevCompileUnit, expose] public def abbrevStructEmpty : Nat :=
  12

/-! ## LEB128 encoding and decoding -/

/-- The maximum number of bytes needed to encode any 64-bit integer in LEB128 (`10` chunks hold
70 bits). -/
@[expose] public def lebFuel : Nat :=
  10

/-- The result of decoding a LEB128 value together with the remaining unread bytes. This is
data. -/
public structure LebDecoded (α : Type) where
  /-- the decoded integer value -/
  value : α
  /-- the trailing unread bytes -/
  rest : List UInt8
  deriving DecidableEq, Repr

/-- Encode a natural number in unsigned LEB128 using at most `fuel` seven-bit chunks. -/
@[expose] public def encodeUleb128Aux : Nat → Nat → List UInt8
  | 0, _ => []
  | fuel + 1, value =>
    if value < 128 then [UInt8.ofNat value]
    else UInt8.ofNat (value % 128 + 128) :: encodeUleb128Aux fuel (value / 128)

/-- Encode a 64-bit natural number in unsigned LEB128. -/
@[expose] public def encodeUleb128 (value : Nat) : List UInt8 :=
  encodeUleb128Aux lebFuel value

/-- Decode an unsigned LEB128 integer using at most `fuel` bytes. -/
@[expose] public def decodeUleb128Aux : Nat → List UInt8 → Except String (LebDecoded Nat)
  | 0, _ => .error "uleb128: integer exceeds maximum byte length"
  | _, [] => .error "uleb128: unexpected end of input"
  | fuel + 1, byte :: rest =>
    let low : Nat := byte.toNat % 128
    if byte.toNat < 128 then .ok { value := low, rest }
    else do
      let tail ← decodeUleb128Aux fuel rest
      .ok { value := low + 128 * tail.value, rest := tail.rest }

/-- Decode a 64-bit unsigned LEB128 integer. -/
@[expose] public def decodeUleb128 (bytes : List UInt8) : Except String (LebDecoded Nat) :=
  decodeUleb128Aux lebFuel bytes

/-- Encode a signed integer in signed LEB128 using at most `fuel` seven-bit chunks. -/
@[expose] public def encodeSleb128Aux : Nat → Int → List UInt8
  | 0, _ => []
  | fuel + 1, value =>
    let byte : Nat := (value % 128).toNat
    let next : Int := value / 128
    if (next == 0 && byte < 64) || (next == -1 && 64 ≤ byte) then [UInt8.ofNat byte]
    else UInt8.ofNat (byte + 128) :: encodeSleb128Aux fuel next

/-- Encode a 64-bit signed integer in signed LEB128. -/
@[expose] public def encodeSleb128 (value : Int) : List UInt8 :=
  encodeSleb128Aux lebFuel value

/-- Decode a signed LEB128 integer using at most `fuel` bytes. -/
@[expose] public def decodeSleb128Aux : Nat → List UInt8 → Except String (LebDecoded Int)
  | 0, _ => .error "sleb128: integer exceeds maximum byte length"
  | _, [] => .error "sleb128: unexpected end of input"
  | fuel + 1, byte :: rest =>
    let low : Nat := byte.toNat % 128
    if byte.toNat < 128 then
      let value : Int := if low < 64 then (low : Int) else (low : Int) - 128
      .ok { value, rest }
    else do
      let tail ← decodeSleb128Aux fuel rest
      .ok { value := (low : Int) + 128 * tail.value, rest := tail.rest }

/-- Decode a 64-bit signed LEB128 integer. -/
@[expose] public def decodeSleb128 (bytes : List UInt8) : Except String (LebDecoded Int) :=
  decodeSleb128Aux lebFuel bytes

private theorem uleb_step_fits {fuel value : Nat} (fits : value < 2 ^ (7 * (fuel + 1)))
    (notSmall : ¬value < 128) : 0 < fuel ∧ value / 128 < 2 ^ (7 * fuel) := by
  have pos : 0 < fuel := by
    cases fuel with
    | zero => simp at fits; omega
    | succ _ => exact Nat.succ_pos _
  rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, show 2 ^ 7 = 128 by decide, Nat.mul_comm] at fits
  exact ⟨pos, Nat.div_lt_of_lt_mul fits⟩

private theorem uint8_cont_byte {b : Nat} (hlt : b < 128) :
    128 ≤ (UInt8.ofNat (b + 128)).toNat ∧ (UInt8.ofNat (b + 128)).toNat % 128 = b := by
  have h : (UInt8.ofNat (b + 128)).toNat = b + 128 := by
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show b + 128 < 2 ^ 8 by omega)]
  omega

/-- Decoding an unsigned LEB128 encoding recovers the original natural number and leaves the
trailing bytes intact, whenever the value fits in `7 * fuel` bits. -/
theorem decodeUleb128Aux_encodeUleb128Aux :
    ∀ {fuel value : Nat} (rest : List UInt8),
      0 < fuel →
        value < 2 ^ (7 * fuel) →
        decodeUleb128Aux fuel (encodeUleb128Aux fuel value ++ rest) = .ok { value, rest }
  | 0, _, _, pos, _ => by omega
  | fuel + 1, value, rest, _, fits => by
    unfold encodeUleb128Aux
    by_cases small : value < 128
    · have byteVal : (UInt8.ofNat value).toNat = value := by
        rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show value < 2 ^ 8 by omega)]
      simp [small, decodeUleb128Aux, byteVal, Nat.mod_eq_of_lt small]
    · have ⟨pos, subFits⟩ := uleb_step_fits fits small
      have ih := decodeUleb128Aux_encodeUleb128Aux rest pos subFits
      have ⟨headGe, headMod⟩ := uint8_cont_byte (show value % 128 < 128 by omega)
      simp only [small, ↓reduceIte, List.cons_append, decodeUleb128Aux,
        show ¬(UInt8.ofNat (value % 128 + 128)).toNat < 128 by omega, headMod, ih, bind,
        Except.bind, Except.ok.injEq, LebDecoded.mk.injEq, and_true]
      omega

/-- Decoding `encodeUleb128 value ++ rest` returns `value` and `rest` for every 64-bit natural
number (`value < 2 ^ 64`). -/
public theorem decodeUleb128_encodeUleb128 {value : Nat} (fits : value < 2 ^ 64) (rest : List UInt8) :
    decodeUleb128 (encodeUleb128 value ++ rest) = .ok { value, rest } :=
  decodeUleb128Aux_encodeUleb128Aux rest (by decide)
    (Nat.lt_of_lt_of_le fits (by decide : 2 ^ 64 ≤ 2 ^ (7 * lebFuel)))

/-- Decoding a signed LEB128 encoding recovers the original integer and leaves the trailing bytes
intact, whenever `-2 ^ (7 * fuel - 1) ≤ value < 2 ^ (7 * fuel - 1)`. -/
theorem decodeSleb128Aux_encodeSleb128Aux :
    ∀ {fuel : Nat} {value : Int} (rest : List UInt8),
      0 < fuel →
        -(2 ^ (7 * fuel - 1) : Int) ≤ value →
        value < (2 ^ (7 * fuel - 1) : Int) →
        decodeSleb128Aux fuel (encodeSleb128Aux fuel value ++ rest) = .ok { value, rest }
  | 0, _, _, pos, _, _ => by omega
  | fuel + 1, value, rest, _, lowBound, highBound => by
    let byte : Nat := (value % 128).toNat
    let next : Int := value / 128
    have byteLt : byte < 128 := by omega
    have split : value = 128 * next + (byte : Int) := by omega
    rw [show
        encodeSleb128Aux (fuel + 1) value =
          if ((next == 0 && byte < 64) || (next == -1 && 64 ≤ byte)) then [UInt8.ofNat byte]
          else UInt8.ofNat (byte + 128) :: encodeSleb128Aux fuel next
        from rfl]
    by_cases stop : ((next == 0 && byte < 64) || (next == -1 && 64 ≤ byte)) = true
    · rw [ite_eq_left stop, List.cons_append, List.nil_append, decodeSleb128Aux]
      have byteVal : (UInt8.ofNat byte).toNat = byte := by
        rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      simp only [byteVal, byteLt, ↓reduceIte, Nat.mod_eq_of_lt byteLt, Except.ok.injEq,
        LebDecoded.mk.injEq, and_true]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at stop
      rcases stop with ⟨hNext, hByte⟩ | ⟨hNext, hByte⟩ <;> simp [hByte, split, hNext] <;> omega
    · have pos : 0 < fuel := by
        cases fuel
        · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at stop
          exact
            absurd
              (by
                simp at lowBound highBound; omega :
                (next = 0 ∧ byte < 64) ∨ (next = -1 ∧ 64 ≤ byte))
              stop
        · exact Nat.succ_pos _
      have powStep : (2 ^ (7 * (fuel + 1) - 1) : Int) = 128 * (2 ^ (7 * fuel - 1) : Int) := by
        rw [show 7 * (fuel + 1) - 1 = 7 * fuel - 1 + 7 by omega, Int.pow_add,
          show (2 : Int) ^ 7 = 128 by decide, Int.mul_comm]
      have ih := decodeSleb128Aux_encodeSleb128Aux (value := next) rest pos (by omega) (by omega)
      have ⟨_, headMod⟩ := uint8_cont_byte byteLt
      rw [ite_eq_right fun h => absurd h stop, List.cons_append, decodeSleb128Aux]
      dsimp only;
      rw [ite_eq_right (by omega : ¬(UInt8.ofNat (byte + 128)).toNat < 128), headMod, ih]
      simp only [bind, Except.bind, Except.ok.injEq, LebDecoded.mk.injEq, and_true]; omega

/-- Decoding `encodeSleb128 value ++ rest` returns `value` and `rest` for every 64-bit signed
integer (`-2 ^ 63 ≤ value < 2 ^ 63`). -/
public theorem decodeSleb128_encodeSleb128 {value : Int} (low : -(2 ^ 63 : Int) ≤ value)
    (high : value < (2 ^ 63 : Int)) (rest : List UInt8) :
    decodeSleb128 (encodeSleb128 value ++ rest) = .ok { value, rest } :=
  have bound : (2 ^ 63 : Int) ≤ 2 ^ (7 * lebFuel - 1) := by decide
  decodeSleb128Aux_encodeSleb128Aux rest (by decide) (by omega) (by omega)

/-! ## `.debug_abbrev` -/

/-- One `(attribute, form)` specification inside an abbreviation declaration. This is data. -/
public structure AbbrevAttr where
  /-- the attribute name (`DW_AT_*`) -/
  attr : Nat
  /-- the encoding form (`DW_FORM_*`) -/
  form : Nat
  deriving DecidableEq, Repr, Inhabited

/-- One abbreviation declaration in `.debug_abbrev`. This is data. -/
public structure AbbrevDecl where
  /-- nonzero abbreviation code -/
  code : Nat
  /-- DWARF DIE tag (`DW_TAG_*`) -/
  tag : Nat
  /-- whether DIEs using this abbreviation are followed by child DIEs -/
  hasChildren : Bool
  /-- attribute specifications in order -/
  attrs : List AbbrevAttr
  deriving DecidableEq, Repr, Inhabited

/-- Encode one `(attr, form)` pair of an abbreviation declaration. -/
@[expose] public def encodeAbbrevAttr (spec : AbbrevAttr) : List UInt8 :=
  encodeUleb128 spec.attr ++ encodeUleb128 spec.form

/-- Encode one abbreviation declaration, ending its attribute list with `(0, 0)`. -/
@[expose] public def encodeAbbrevDecl (decl : AbbrevDecl) : List UInt8 :=
  encodeUleb128 decl.code ++ encodeUleb128 decl.tag ++
    [UInt8.ofNat (if decl.hasChildren then dwChildrenYes else dwChildrenNo)] ++
    (decl.attrs.map encodeAbbrevAttr).flatten ++
    [0, 0]

/-- Encode a complete `.debug_abbrev` table, ending with the `0` terminator byte. -/
@[expose] public def encodeAbbrevTable (decls : List AbbrevDecl) : List UInt8 :=
  (decls.map encodeAbbrevDecl).flatten ++ [0]

/-- The standard minimal DWARF v4 abbreviation table covering compile units, base types, pointer
types, structure types and members, array types and subranges, and subprograms. -/
@[expose] public def standardAbbrevs : List AbbrevDecl :=
  [{ code := abbrevCompileUnit, tag := dwTagCompileUnit, hasChildren := true,
     attrs :=
       [⟨dwAtProducer, dwFormString⟩, ⟨dwAtLanguage, dwFormData2⟩, ⟨dwAtName, dwFormString⟩,
         ⟨dwAtCompDir, dwFormString⟩, ⟨dwAtLowPc, dwFormAddr⟩, ⟨dwAtHighPc, dwFormData8⟩,
         ⟨dwAtStmtList, dwFormSecOffset⟩] },
    { code := abbrevBaseType, tag := dwTagBaseType, hasChildren := false,
      attrs :=
        [⟨dwAtName, dwFormString⟩, ⟨dwAtEncoding, dwFormData1⟩, ⟨dwAtByteSize, dwFormData1⟩] },
    { code := abbrevPointerType, tag := dwTagPointerType, hasChildren := false,
      attrs := [⟨dwAtByteSize, dwFormData1⟩, ⟨dwAtType, dwFormRef4⟩] },
    { code := abbrevVoidPointerType, tag := dwTagPointerType, hasChildren := false,
      attrs := [⟨dwAtByteSize, dwFormData1⟩] },
    { code := abbrevStructType, tag := dwTagStructureType, hasChildren := true,
      attrs := [⟨dwAtName, dwFormString⟩, ⟨dwAtByteSize, dwFormData4⟩] },
    { code := abbrevMember, tag := dwTagMember, hasChildren := false,
      attrs :=
        [⟨dwAtName, dwFormString⟩, ⟨dwAtType, dwFormRef4⟩, ⟨dwAtDataMemberLocation, dwFormData4⟩] },
    { code := abbrevArrayType, tag := dwTagArrayType, hasChildren := true,
      attrs := [⟨dwAtType, dwFormRef4⟩] },
    { code := abbrevSubrangeUpper, tag := dwTagSubrangeType, hasChildren := false,
      attrs := [⟨dwAtType, dwFormRef4⟩, ⟨dwAtUpperBound, dwFormData4⟩] },
    { code := abbrevSubrangeCount, tag := dwTagSubrangeType, hasChildren := false,
      attrs := [⟨dwAtType, dwFormRef4⟩, ⟨dwAtCount, dwFormData4⟩] },
    { code := abbrevSubprogramVoid, tag := dwTagSubprogram, hasChildren := false,
      attrs :=
        [⟨dwAtExternal, dwFormFlag⟩, ⟨dwAtName, dwFormString⟩, ⟨dwAtDeclFile, dwFormData4⟩,
          ⟨dwAtDeclLine, dwFormData4⟩, ⟨dwAtLowPc, dwFormAddr⟩, ⟨dwAtHighPc, dwFormData8⟩] },
    { code := abbrevSubprogramTyped, tag := dwTagSubprogram, hasChildren := false,
      attrs :=
        [⟨dwAtExternal, dwFormFlag⟩, ⟨dwAtName, dwFormString⟩, ⟨dwAtDeclFile, dwFormData4⟩,
          ⟨dwAtDeclLine, dwFormData4⟩, ⟨dwAtType, dwFormRef4⟩, ⟨dwAtLowPc, dwFormAddr⟩,
          ⟨dwAtHighPc, dwFormData8⟩] },
    { code := abbrevStructEmpty, tag := dwTagStructureType, hasChildren := false,
      attrs := [⟨dwAtName, dwFormString⟩, ⟨dwAtByteSize, dwFormData4⟩] }]

/-- The encoded bytes of the standard `.debug_abbrev` section. -/
@[expose] public def standardAbbrevBytes : List UInt8 :=
  encodeAbbrevTable standardAbbrevs

/-- Decode the attribute list of one abbreviation declaration, stopping at `(0, 0)`. -/
@[expose] public def decodeAbbrevAttrsAux : Nat → List UInt8 → Except String (LebDecoded (List AbbrevAttr))
  | 0, _ => .error "debug_abbrev: attribute list exceeds fuel"
  | fuel + 1, bytes => do
    let first ← decodeUleb128 bytes
    let second ← decodeUleb128 first.rest
    if first.value = 0 ∧ second.value = 0 then
      .ok { value := [], rest := second.rest }
    else if first.value = 0 ∨ second.value = 0 then
      .error "debug_abbrev: partial zero attribute pair"
    else
      do
        let tail ← decodeAbbrevAttrsAux fuel second.rest
        .ok { value := ⟨first.value, second.value⟩ :: tail.value, rest := tail.rest }

/-- Decode one abbreviation declaration if the next code is nonzero, or `none` on the terminating
`0` code. -/
@[expose] public def decodeAbbrevEntry (attrFuel : Nat) (bytes : List UInt8) :
    Except String (LebDecoded (Option AbbrevDecl)) := do
  let codeRes ← decodeUleb128 bytes
  if codeRes.value = 0 then
    .ok { value := none, rest := codeRes.rest }
  else
    do
      let tagRes ← decodeUleb128 codeRes.rest
      match tagRes.rest with
      | [] =>
        .error "debug_abbrev: missing DW_CHILDREN byte"
      | childByte :: attrBytes =>
        let hasChildren ←
          if childByte.toNat = dwChildrenNo then
            .ok false
          else if childByte.toNat = dwChildrenYes then
            .ok true
          else
            .error "debug_abbrev: invalid DW_CHILDREN byte"
        let attrsRes ← decodeAbbrevAttrsAux attrFuel attrBytes
        .ok
            {
              value :=
                some
                  { code := codeRes.value, tag := tagRes.value, hasChildren,
                    attrs := attrsRes.value },
              rest := attrsRes.rest }

/-- Decode a `.debug_abbrev` table up to `entryFuel` entries. -/
@[expose] public def decodeAbbrevTableAux : Nat → Nat → List UInt8 → Except String (LebDecoded (List AbbrevDecl))
  | 0, _, _ => .error "debug_abbrev: entry count exceeds fuel"
  | entryFuel + 1, attrFuel, bytes => do
    let entry ← decodeAbbrevEntry attrFuel bytes
    match entry.value with
    | none =>
      .ok { value := [], rest := entry.rest }
    | some decl =>
      do
        let tail ← decodeAbbrevTableAux entryFuel attrFuel entry.rest
        .ok { value := decl :: tail.value, rest := tail.rest }

/-- Whether an abbreviation declaration has nonzero code, valid tag, and nonzero 64-bit
attribute pairs. -/
@[expose] public def AbbrevDecl.WellFormed (decl : AbbrevDecl) : Prop :=
  0 < decl.code ∧
    decl.code < 2 ^ 64 ∧
    decl.tag < 2 ^ 64 ∧
    ∀ spec ∈ decl.attrs, 0 < spec.attr ∧ spec.attr < 2 ^ 64 ∧ 0 < spec.form ∧ spec.form < 2 ^ 64

/-- Decoding encoded attributes stops at `(0, 0)` and recovers the attributes. -/
theorem decodeAbbrevAttrsAux_encode :
    ∀ {fuel : Nat} {attrs : List AbbrevAttr} (rest : List UInt8),
      attrs.length < fuel →
        (∀ spec ∈ attrs, 0 < spec.attr ∧ spec.attr < 2 ^ 64 ∧ 0 < spec.form ∧ spec.form < 2 ^ 64) →
        decodeAbbrevAttrsAux fuel ((attrs.map encodeAbbrevAttr).flatten ++ [0, 0] ++ rest) =
          .ok { value := attrs, rest }
  | 0, _, _, enough, _ => by omega
  | fuel + 1, [], rest, _, _ => by
    simp [lebFuel, decodeAbbrevAttrsAux, decodeUleb128, decodeUleb128Aux, bind, Except.bind]
  | fuel + 1, spec :: specs, rest, enough, wf => by
    have specWf := wf spec List.mem_cons_self
    have ih :=
      decodeAbbrevAttrsAux_encode rest (fuel := fuel)
        (by
          simp at enough; omega)
        (fun item mem => wf item (List.mem_cons_of_mem _ mem))
    have hAttr :=
      decodeUleb128_encodeUleb128 specWf.2.1
        (encodeUleb128 spec.form ++ ((specs.map encodeAbbrevAttr).flatten ++ [0, 0] ++ rest))
    have hForm :=
      decodeUleb128_encodeUleb128 specWf.2.2.2
        ((specs.map encodeAbbrevAttr).flatten ++ [0, 0] ++ rest)
    simp only [List.map_cons, List.flatten_cons, encodeAbbrevAttr,
      List.append_assoc] at hAttr hForm ih ⊢
    rw [decodeAbbrevAttrsAux]
    simp only [hAttr, hForm, bind, Except.bind,
      ite_eq_right (by omega : ¬(spec.attr = 0 ∧ spec.form = 0)),
      ite_eq_right (by omega : ¬(spec.attr = 0 ∨ spec.form = 0)), ih]

/-- Decoding one encoded abbreviation declaration recovers `decl` and leaves `rest`. -/
theorem decodeAbbrevEntry_encodeAbbrevDecl {attrFuel : Nat} {decl : AbbrevDecl}
    (enough : decl.attrs.length < attrFuel) (wf : decl.WellFormed) (rest : List UInt8) :
    decodeAbbrevEntry attrFuel (encodeAbbrevDecl decl ++ rest) =
      .ok { value := some decl, rest } := by
  obtain ⟨codePos, codeLt, tagLt, attrsWf⟩ := wf
  have hCode :=
    decodeUleb128_encodeUleb128 codeLt
      (encodeUleb128 decl.tag ++
        [UInt8.ofNat (if decl.hasChildren then dwChildrenYes else dwChildrenNo)] ++
        (decl.attrs.map encodeAbbrevAttr).flatten ++
        [0, 0] ++
        rest)
  have hTag :=
    decodeUleb128_encodeUleb128 tagLt
      ([UInt8.ofNat (if decl.hasChildren then dwChildrenYes else dwChildrenNo)] ++
        (decl.attrs.map encodeAbbrevAttr).flatten ++
        [0, 0] ++
        rest)
  have hAttrs := decodeAbbrevAttrsAux_encode rest enough attrsWf
  simp only [encodeAbbrevDecl, List.append_assoc] at hCode hTag hAttrs ⊢
  simp only [List.cons_append, List.nil_append] at hAttrs
  rw [decodeAbbrevEntry]
  simp only [hCode, show decl.code ≠ 0 by omega, ↓reduceIte, hTag, bind, Except.bind]
  cases decl with
  | mk _ _ hasChildren _ => cases hasChildren <;> simp [dwChildrenYes, dwChildrenNo, hAttrs]

/-- Decoding an encoded `.debug_abbrev` table recovers all declarations and consumes the trailing
`0` terminator. -/
theorem decodeAbbrevTableAux_encode :
    ∀ {entryFuel attrFuel : Nat} {decls : List AbbrevDecl} (rest : List UInt8),
      decls.length < entryFuel →
        (∀ decl ∈ decls, decl.attrs.length < attrFuel ∧ decl.WellFormed) →
        decodeAbbrevTableAux entryFuel attrFuel (encodeAbbrevTable decls ++ rest) =
          .ok { value := decls, rest }
  | 0, _, _, _, enough, _ => by omega
  | entryFuel + 1, attrFuel, [], rest, _, _ => by
    simp [encodeAbbrevTable, decodeAbbrevTableAux, decodeAbbrevEntry, decodeUleb128,
      decodeUleb128Aux, lebFuel, bind, Except.bind]
  | entryFuel + 1, attrFuel, decl :: decls, rest, enough, wf => by
    have headWf := wf decl List.mem_cons_self
    have tailWf : ∀ item ∈ decls, item.attrs.length < attrFuel ∧ item.WellFormed := fun item mem =>
      wf item (List.mem_cons_of_mem _ mem)
    have hEntry :=
      decodeAbbrevEntry_encodeAbbrevDecl headWf.1 headWf.2
        ((decls.map encodeAbbrevDecl).flatten ++ [0] ++ rest)
    have ih :=
      decodeAbbrevTableAux_encode rest (entryFuel := entryFuel) (attrFuel := attrFuel)
        (by
          simp at enough; omega)
        tailWf
    simp only [encodeAbbrevTable, List.map_cons, List.flatten_cons,
      List.append_assoc] at hEntry ih ⊢
    rw [decodeAbbrevTableAux]
    simp only [hEntry, bind, Except.bind, ih]

/-- The standard `.debug_abbrev` table decodes back identically to `standardAbbrevs`. -/
public theorem decodeAbbrevTable_standard :
    decodeAbbrevTableAux 16 16 standardAbbrevBytes = .ok { value := standardAbbrevs, rest := [] } :=
  (rfl)

/-- The standard `.debug_abbrev` byte stream is nonempty and ends with the `0` terminator. -/
theorem standardAbbrevBytes_ends_zero :
    standardAbbrevBytes ≠ [] ∧ standardAbbrevBytes.getLast? = some 0 := by decide

/-! ## `.debug_line` -/

/-- A source file entry in `.debug_line`. This is data. -/
public structure DebugFile where
  /-- the source file name or relative path -/
  name : String
  /-- 1-based directory index, or `0` for `compDir` -/
  dirIdx : Nat := 0
  /-- last modification timestamp, or `0` when unknown -/
  mtime : Nat := 0
  /-- file byte size, or `0` when unknown -/
  size : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- One row in the `.debug_line` address-to-source matrix. This is data. -/
public structure LineRow where
  /-- code address (virtual address in executables, section offset in objects) -/
  addr : Nat
  /-- 1-based file index in `.debug_line` -/
  file : Nat := 1
  /-- 1-based source line number -/
  line : Nat
  /-- 1-based source column number, or `0` when omitted -/
  column : Nat := 0
  /-- whether this address begins a statement -/
  isStmt : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- All inputs needed to emit a DWARF v4 `.debug_line` section for one unit. This is data. -/
public structure LineProgram where
  /-- include directory paths (1-based; `0` means `compDir`) -/
  dirs : List String := []
  /-- source file entries (1-based in DWARF) -/
  files : List DebugFile
  /-- address-to-line rows -/
  rows : List LineRow
  /-- exclusive end address of the code sequence -/
  endPc : Nat
  deriving DecidableEq, Repr, Inhabited

/-- An 8-byte code address slot inside a debug section that receives a relocation in `ET_REL`
objects. This is data. -/
public structure AddrSlot where
  /-- byte offset of the 8-byte address field within the debug section -/
  offset : Nat
  /-- the target code offset or address -/
  addr : Nat
  deriving DecidableEq, Repr

/-- The encoded bytes of a debug section together with its 8-byte code address slots. This is
data. -/
public structure EncodedSection where
  /-- the raw bytes of the section -/
  bytes : List UInt8
  /-- 8-byte address slots needing relocations in `ET_REL` -/
  addrSlots : List AddrSlot := []
  deriving DecidableEq, Repr

/-- Compute a single-byte DWARF v4 special opcode when `deltaAddr` and `deltaLine` fit in the
standard opcode table (`defaultLineBase = -5`, `defaultLineRange = 14`, `defaultOpcodeBase = 13`). -/
@[expose] public def specialOpcode? (deltaAddr : Nat) (deltaLine : Int) : Option UInt8 :=
  if defaultLineBase ≤ deltaLine ∧ deltaLine < defaultLineBase + (defaultLineRange : Int) then
    let adjusted : Nat := (deltaLine - defaultLineBase).toNat + defaultLineRange * deltaAddr
    let opcode : Nat := defaultOpcodeBase + adjusted
    if opcode < 256 then some (UInt8.ofNat opcode) else none
  else none

/-- Every special opcode produced by `specialOpcode?` is at least `defaultOpcodeBase` and decodes
back to the exact `(deltaAddr, deltaLine)` increment. -/
public theorem specialOpcode_decodes {deltaAddr : Nat} {deltaLine : Int} {byte : UInt8}
    (someOp : specialOpcode? deltaAddr deltaLine = some byte) :
    defaultOpcodeBase ≤ byte.toNat ∧
      (byte.toNat - defaultOpcodeBase) / defaultLineRange = deltaAddr ∧
      (((byte.toNat - defaultOpcodeBase) % defaultLineRange : Nat) : Int) + defaultLineBase =
        deltaLine := by
  unfold specialOpcode? at someOp
  split at someOp <;> try (cases someOp; done)
  rename_i inRange
  dsimp only at someOp
  split at someOp <;> try (cases someOp; done)
  rename_i fits
  cases someOp
  have valEq :
      (UInt8.ofNat (defaultOpcodeBase + ((deltaLine - defaultLineBase).toNat + defaultLineRange * deltaAddr))).toNat =
        defaultOpcodeBase + ((deltaLine - defaultLineBase).toNat + defaultLineRange * deltaAddr) := by
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have lineOffLt : (deltaLine - defaultLineBase).toNat < defaultLineRange := by
    simp only [defaultLineBase, defaultLineRange] at inRange ⊢; omega
  rw [valEq, Nat.add_sub_cancel_left]
  refine ⟨by omega, ?_, ?_⟩
  · rw [Nat.mul_comm, Nat.add_mul_div_right _ _ (by decide : 0 < defaultLineRange),
      Nat.div_eq_of_lt lineOffLt, Nat.zero_add]
  · rw [Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lineOffLt]
    simp only [defaultLineBase] at inRange ⊢; omega

/-- Encode one file entry of the `.debug_line` header file-names table. -/
@[expose] public def encodeDebugFile (file : DebugFile) : List UInt8 :=
  cString file.name ++ encodeUleb128 file.dirIdx ++ encodeUleb128 file.mtime ++
    encodeUleb128 file.size

/-- The prologue body of a DWARF v4 `.debug_line` header (measured by `header_length`). -/
@[expose] public def debugLinePrologue (prog : LineProgram) : List UInt8 :=
  let fixed : List UInt8 :=
    [1, -- minimum_instruction_length
        1, -- maximum_operations_per_instruction (DWARF v4)
        1, -- default_is_stmt
        defaultLineBaseByte, -- line_base (-5)
        UInt8.ofNat defaultLineRange, UInt8.ofNat defaultOpcodeBase] ++
      stdOpcodeLengths
  let dirs : List UInt8 := (prog.dirs.map cString).flatten ++ [0]
  let files : List UInt8 := (prog.files.map encodeDebugFile).flatten ++ [0]
  fixed ++ dirs ++ files

/-- Encode the 11-byte `DW_LNE_set_address` instruction, recording its 8-byte address slot at
`sectionOffset + 3`. -/
@[expose] public def encodeSetAddress (sectionOffset : Nat) (relocate : Bool) (addr : Nat) : EncodedSection :=
  { bytes := [0, 9, dwLneSetAddress] ++ le 8 (if relocate then 0 else addr),
    addrSlots := [{ offset := sectionOffset + 3, addr }] }

/-- Encode the state-machine opcodes that move `(file, column, isStmt)` from `cur` to `next`. -/
@[expose] public def encodeLineMetaDelta (cur next : LineRow) : List UInt8 :=
  (if next.file ≠ cur.file then [dwLnsSetFile] ++ encodeUleb128 next.file else []) ++
    (if next.column ≠ cur.column then [dwLnsSetColumn] ++ encodeUleb128 next.column else []) ++
    (if next.isStmt ≠ cur.isStmt then [dwLnsNegateStmt] else [])

/-- Encode one line row after an already initialized sequence at `cur`. When `next.addr < cur.addr`,
close the current sequence and start a fresh one with `DW_LNE_set_address`. -/
@[expose] public def encodeNextLineRow (sectionOffset : Nat) (relocate : Bool) (cur next : LineRow) :
    EncodedSection :=
  if cur.addr ≤ next.addr then
    let metaBytes := encodeLineMetaDelta cur next
    let deltaAddr : Nat := next.addr - cur.addr
    let deltaLine : Int := (next.line : Int) - (cur.line : Int)
    let stepBytes : List UInt8 :=
      match specialOpcode? deltaAddr deltaLine with
      | some op => [op]
      | none =>
        (if deltaAddr ≠ 0 then [dwLnsAdvancePc] ++ encodeUleb128 deltaAddr else []) ++
          (if deltaLine ≠ 0 then [dwLnsAdvanceLine] ++ encodeSleb128 deltaLine else []) ++
          [dwLnsCopy]
    { bytes := metaBytes ++ stepBytes }
  else
    let endSeq : List UInt8 := [0, 1, dwLneEndSequence]
    let setAddr := encodeSetAddress (sectionOffset + endSeq.length) relocate next.addr
    let metaBytes := encodeLineMetaDelta { addr := next.addr, line := 1 } next
    let lineBytes : List UInt8 :=
      if next.line = 1 then [] else [dwLnsAdvanceLine] ++ encodeSleb128 ((next.line : Int) - 1)
    { bytes := endSeq ++ setAddr.bytes ++ metaBytes ++ lineBytes ++ [dwLnsCopy],
      addrSlots := setAddr.addrSlots }

/-- Accumulator for encoding a list of `LineRow`s after an active sequence state. This is data. -/
public structure LineEmitState where
  /-- current section offset -/
  offset : Nat
  /-- current DWARF line state machine row -/
  row : LineRow
  /-- emitted program bytes -/
  bytes : List UInt8
  /-- recorded 8-byte address slots -/
  addrSlots : List AddrSlot

/-- Emit subsequent line rows after the initial row. -/
@[expose] public def encodeLineRowsLoop (relocate : Bool) : LineEmitState → List LineRow → LineEmitState
  | st, [] => st
  | st, next :: rest =>
    let step := encodeNextLineRow st.offset relocate st.row next
    encodeLineRowsLoop relocate
      { offset := st.offset + step.bytes.length, row := next, bytes := st.bytes ++ step.bytes,
        addrSlots := st.addrSlots ++ step.addrSlots }
      rest

/-- Encode the line number program statements starting at `progStartOffset` in `.debug_line`. -/
@[expose] public def encodeLineStatements (progStartOffset : Nat) (relocate : Bool) (prog : LineProgram) :
    EncodedSection :=
  match prog.rows with
  | [] =>
    let setAddr := encodeSetAddress progStartOffset relocate prog.endPc
    { bytes := setAddr.bytes ++ [0, 1, dwLneEndSequence], addrSlots := setAddr.addrSlots }
  | first :: rest =>
    let setAddr := encodeSetAddress progStartOffset relocate first.addr
    let initRow : LineRow :=
      { addr := first.addr, file := 1, line := 1, column := 0, isStmt := true }
    let metaBytes := encodeLineMetaDelta initRow first
    let lineBytes : List UInt8 :=
      if first.line = 1 then [] else [dwLnsAdvanceLine] ++ encodeSleb128 ((first.line : Int) - 1)
    let firstBytes := setAddr.bytes ++ metaBytes ++ lineBytes ++ [dwLnsCopy]
    let after :=
      encodeLineRowsLoop relocate
        { offset := progStartOffset + firstBytes.length, row := first, bytes := firstBytes,
          addrSlots := setAddr.addrSlots }
        rest
    let advanceEnd : List UInt8 :=
      if after.row.addr < prog.endPc then
        [dwLnsAdvancePc] ++ encodeUleb128 (prog.endPc - after.row.addr)
      else []
    { bytes := after.bytes ++ advanceEnd ++ [0, 1, dwLneEndSequence], addrSlots := after.addrSlots }

/-- Encode a complete DWARF v4 `.debug_line` section. -/
@[expose] public def encodeDebugLine (prog : LineProgram) (relocate : Bool := false) : EncodedSection :=
  let prologue := debugLinePrologue prog
  let headerBytes : List UInt8 := le 2 dwarfVersion ++ le 4 prologue.length ++ prologue
  let stmtStart : Nat := 4 + headerBytes.length
  let stmts := encodeLineStatements stmtStart relocate prog
  let body := headerBytes ++ stmts.bytes
  { bytes := le 4 body.length ++ body, addrSlots := stmts.addrSlots }

/-- Generate sequential `LineRow` entries from machine code instruction offsets (such as
`Backend.AsmOut.offsets`) relative to `baseAddr`. -/
@[expose] public def lineRowsOfOffsets (baseAddr : Nat) (offsets : List Nat) (file : Nat := 1)
    (startLine : Nat := 1) : List LineRow :=
  offsets.zipIdx.map fun (offset, index) =>
    { addr := baseAddr + offset, file, line := startLine + index }

/-- The `.debug_line` section header reads back its exact `unit_length`, `version = 4`, and
`header_length` when `unit_length` fits in 32 bits. -/
public theorem encodeDebugLine_header_reads (prog : LineProgram) (relocate : Bool)
    (fits : (encodeDebugLine prog relocate).bytes.length - 4 < 2 ^ 32) :
    let bytes := (encodeDebugLine prog relocate).bytes
    readLe bytes 0 4 = bytes.length - 4 ∧
      readLe bytes 4 2 = dwarfVersion ∧ readLe bytes 6 4 = (debugLinePrologue prog).length := by
  dsimp only
  unfold encodeDebugLine at fits ⊢
  simp only [List.length_append, length_le, List.append_assoc] at fits ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [readLe_here_le (by omega)]; omega
  · simp only [readLe_skip_le, Nat.le_refl, Nat.sub_self]
    exact readLe_here_le (by decide)
  · simp only [readLe_skip_le, Nat.reduceLeDiff, Nat.reduceSub, Nat.le_refl, Nat.sub_self]
    exact readLe_here_le (by omega)

/-! ## `.debug_info`, types, and subprograms -/

/-- A field of a DWARF structure type entry. This is data. -/
public structure DebugField where
  /-- the field name -/
  name : String
  /-- 0-based index of the field's type in `DebugUnit.types` -/
  typeIdx : Nat
  /-- byte offset of the field from the start of the structure -/
  offset : Nat
  deriving DecidableEq, Repr, Inhabited

/-- A DWARF type entry belonging to a compilation unit. This is data. -/
public inductive DebugType where
  /-- a primitive scalar type (`DW_TAG_base_type`) -/
  | base (name : String) (encoding : Nat) (byteSize : Nat)
  /-- a pointer or reference type (`DW_TAG_pointer_type`) -/
  | pointer (byteSize : Nat) (target? : Option Nat)
  /-- a structure type (`DW_TAG_structure_type`) with member fields -/
  | struct (name : String) (byteSize : Nat) (fields : List DebugField)
  /-- a fixed-size array type (`DW_TAG_array_type`) with subrange bounds -/
  | array (elemTypeIdx : Nat) (indexTypeIdx : Nat) (length : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A subprogram (function) entry in `.debug_info`. This is data. -/
public structure DebugSubprogram where
  /-- the function's symbol or source name -/
  name : String
  /-- start code address (`DW_AT_low_pc`) -/
  lowPc : Nat
  /-- exclusive end code address; `DW_AT_high_pc` holds `highPc - lowPc` -/
  highPc : Nat
  /-- 1-based declaration file index in `.debug_line` -/
  declFile : Nat := 1
  /-- 1-based declaration line number -/
  declLine : Nat := 1
  /-- optional 0-based return type index in `DebugUnit.types` -/
  returnType? : Option Nat := none
  /-- whether the subprogram has external linkage (`DW_AT_external`) -/
  external : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- All minimal DWARF debug information for one compilation unit. This is data. -/
public structure DebugUnit where
  /-- producer string (`DW_AT_producer`) -/
  producer : String := "Millipede"
  /-- primary source file name (`DW_AT_name`) -/
  sourceFile : String
  /-- compilation directory (`DW_AT_comp_dir`) -/
  compDir : String := "."
  /-- DWARF language code (`DW_AT_language`) -/
  language : Nat := dwLangC99
  /-- compilation unit base code address (`DW_AT_low_pc`) -/
  lowPc : Nat
  /-- compilation unit exclusive end code address (`DW_AT_high_pc` holds `highPc - lowPc`) -/
  highPc : Nat
  /-- type entries in dependency order, referenced by 0-based index -/
  types : List DebugType := []
  /-- subprogram entries -/
  subprograms : List DebugSubprogram := []
  /-- line number program for `.debug_line` -/
  lineProgram : LineProgram
  deriving DecidableEq, Repr, Inhabited

/-- The byte size of a `.debug_info` 32-bit compilation unit header: `unit_length` (4), `version`
(2), `debug_abbrev_offset` (4), `address_size` (1). -/
@[expose] public def debugInfoHeaderSize : Nat :=
  11

/-- Encode the `DW_TAG_compile_unit` DIE starting at CU offset `debugInfoHeaderSize`. -/
@[expose] public def encodeCuDie (unit : DebugUnit) (relocate : Bool) : EncodedSection :=
  let prefixBytes : List UInt8 :=
    encodeUleb128 abbrevCompileUnit ++ cString unit.producer ++ le 2 unit.language ++
      cString unit.sourceFile ++
      cString unit.compDir
  let lowPcOffset : Nat := debugInfoHeaderSize + prefixBytes.length
  let suffixBytes : List UInt8 :=
    le 8 (if relocate then 0 else unit.lowPc) ++ le 8 (unit.highPc - unit.lowPc) ++ le 4 0
  { bytes := prefixBytes ++ suffixBytes,
    addrSlots := [{ offset := lowPcOffset, addr := unit.lowPc }] }

/-- Encode one `DW_TAG_member` DIE for a structure field, resolving type indices with `resolve`. -/
@[expose] public def encodeFieldDie (resolve : Nat → Nat) (field : DebugField) : List UInt8 :=
  encodeUleb128 abbrevMember ++ cString field.name ++ le 4 (resolve field.typeIdx) ++
    le 4 field.offset

/-- Encode one `DebugType` DIE, resolving type indices to CU-relative offsets with `resolve`. -/
@[expose] public def encodeTypeDie (resolve : Nat → Nat) : DebugType → List UInt8
  | .base name encoding byteSize =>
    encodeUleb128 abbrevBaseType ++ cString name ++ le 1 encoding ++ le 1 byteSize
  | .pointer byteSize (some targetIdx) =>
    encodeUleb128 abbrevPointerType ++ le 1 byteSize ++ le 4 (resolve targetIdx)
  | .pointer byteSize none => encodeUleb128 abbrevVoidPointerType ++ le 1 byteSize
  | .struct name byteSize fields =>
    if fields.isEmpty then encodeUleb128 abbrevStructEmpty ++ cString name ++ le 4 byteSize
    else
      encodeUleb128 abbrevStructType ++ cString name ++ le 4 byteSize ++
        (fields.map (encodeFieldDie resolve)).flatten ++
        [0]
  | .array elemIdx indexIdx length =>
    let subrange : List UInt8 :=
      if 0 < length then
        encodeUleb128 abbrevSubrangeUpper ++ le 4 (resolve indexIdx) ++ le 4 (length - 1)
      else encodeUleb128 abbrevSubrangeCount ++ le 4 (resolve indexIdx) ++ le 4 0
    encodeUleb128 abbrevArrayType ++ le 4 (resolve elemIdx) ++ subrange ++ [0]

/-- The byte length of `encodeFieldDie` does not depend on the reference resolver. -/
theorem encodeFieldDie_length_indep (r₁ r₂ : Nat → Nat) (field : DebugField) :
    (encodeFieldDie r₁ field).length = (encodeFieldDie r₂ field).length := by
  simp [encodeFieldDie, length_le]

/-- The byte length of `encodeTypeDie` does not depend on the reference resolver, so Pass-1 DIE
offsets match Pass-2 byte positions identically. -/
theorem encodeTypeDie_length_indep (r₁ r₂ : Nat → Nat) (ty : DebugType) :
    (encodeTypeDie r₁ ty).length = (encodeTypeDie r₂ ty).length := by
  cases ty with
  | base _ _ _ => rfl
  | pointer byteSize target? => cases target? <;> simp [encodeTypeDie, length_le]
  | struct name byteSize
    fields =>
    have hFields :
      (fields.map (encodeFieldDie r₁)).flatten.length =
        (fields.map (encodeFieldDie r₂)).flatten.length := by
      simp only [List.length_flatten, List.map_map, Function.comp_def,
        encodeFieldDie_length_indep r₁ r₂]
    dsimp only [encodeTypeDie]; split <;> simp [hFields]
  | array elemIdx indexIdx length =>
    dsimp only [encodeTypeDie]; split <;> simp [length_le]

/-- The total length of encoded type DIEs does not depend on the reference resolver. -/
theorem encodeTypeDies_length_indep (r₁ r₂ : Nat → Nat) (types : List DebugType) :
    ((types.map (encodeTypeDie r₁)).flatten).length =
      ((types.map (encodeTypeDie r₂)).flatten).length := by
  simp only [List.length_flatten, List.map_map, Function.comp_def, encodeTypeDie_length_indep r₁ r₂]

/-- Compute the CU-relative byte offset of each type DIE starting from `pos`. -/
@[expose] public def typeDieOffsetsAux (pos : Nat) : List DebugType → List Nat
  | [] => []
  | ty :: rest => pos :: typeDieOffsetsAux (pos + (encodeTypeDie (fun _ => 0) ty).length) rest

/-- `typeDieOffsetsAux` preserves the list length. -/
theorem typeDieOffsetsAux_length (pos : Nat) (types : List DebugType) :
    (typeDieOffsetsAux pos types).length = types.length := by
  induction types generalizing pos <;> simp_all [typeDieOffsetsAux]

/-- Every offset produced by `typeDieOffsetsAux pos types` is at least `pos` and strictly below
`pos + encodedLength + 1`. -/
theorem typeDieOffsetsAux_bounds :
    ∀ (types : List DebugType) (pos k : Nat) (hk : k < types.length),
      let off :=
        (typeDieOffsetsAux pos types)[k]'(by
            rw [typeDieOffsetsAux_length]; exact hk)
      pos ≤ off ∧ off < pos + ((types.map (encodeTypeDie (fun _ => 0))).flatten).length + 1
  | [], _, _, hk => by cases hk
  | head :: tail, pos, 0, _ => by
    simp [typeDieOffsetsAux]; omega
  | head :: tail, pos, k + 1, hk => by
    have hSub :=
      typeDieOffsetsAux_bounds tail (pos + (encodeTypeDie (fun _ => 0) head).length) k
        (by
          simp at hk; omega)
    simp only [typeDieOffsetsAux, List.getElem_cons_succ, List.map_cons, List.flatten_cons,
      List.length_append] at hSub ⊢
    omega

/-- The CU-relative byte offsets of all type DIEs in `unit`. -/
@[expose] public def typeDieOffsets (unit : DebugUnit) (relocate : Bool := false) : List Nat :=
  let cuStart : Nat := debugInfoHeaderSize + (encodeCuDie unit relocate).bytes.length
  typeDieOffsetsAux cuStart unit.types

/-- Encode one `DW_TAG_subprogram` DIE starting at `cuOffset`. -/
@[expose] public def encodeSubprogramDie (resolve : Nat → Nat) (cuOffset : Nat) (relocate : Bool)
    (fn : DebugSubprogram) : EncodedSection :=
  let prefixBytes : List UInt8 :=
    match fn.returnType? with
    | none =>
      encodeUleb128 abbrevSubprogramVoid ++ le 1 (if fn.external then 1 else 0) ++
        cString fn.name ++
        le 4 fn.declFile ++
        le 4 fn.declLine
    | some retIdx =>
      encodeUleb128 abbrevSubprogramTyped ++ le 1 (if fn.external then 1 else 0) ++
        cString fn.name ++
        le 4 fn.declFile ++
        le 4 fn.declLine ++
        le 4 (resolve retIdx)
  let lowPcOffset : Nat := cuOffset + prefixBytes.length
  let suffixBytes : List UInt8 :=
    le 8 (if relocate then 0 else fn.lowPc) ++ le 8 (fn.highPc - fn.lowPc)
  { bytes := prefixBytes ++ suffixBytes,
    addrSlots := [{ offset := lowPcOffset, addr := fn.lowPc }] }

/-- Encode all subprogram DIEs starting from `cuOffset`. -/
@[expose] public def encodeSubprograms (resolve : Nat → Nat) (relocate : Bool) (cuOffset : Nat) :
    List DebugSubprogram → EncodedSection
  | [] => { bytes := [] }
  | fn :: rest =>
    let first := encodeSubprogramDie resolve cuOffset relocate fn
    let tail := encodeSubprograms resolve relocate (cuOffset + first.bytes.length) rest
    { bytes := first.bytes ++ tail.bytes, addrSlots := first.addrSlots ++ tail.addrSlots }

/-- Encode the complete DWARF v4 `.debug_info` section for one compilation unit. -/
@[expose] public def encodeDebugInfo (unit : DebugUnit) (relocate : Bool := false) : EncodedSection :=
  let cuDie := encodeCuDie unit relocate
  let typesStart : Nat := debugInfoHeaderSize + cuDie.bytes.length
  let offsets : List Nat := typeDieOffsetsAux typesStart unit.types
  let resolve (idx : Nat) : Nat := offsets.getD idx 0
  let typesBytes : List UInt8 := (unit.types.map (encodeTypeDie resolve)).flatten
  let subsStart : Nat := typesStart + typesBytes.length
  let subs := encodeSubprograms resolve relocate subsStart unit.subprograms
  let cuHeaderTail : List UInt8 := le 2 dwarfVersion ++ le 4 0 ++ le 1 dwarfAddrSize
  let cuBody : List UInt8 := cuHeaderTail ++ cuDie.bytes ++ typesBytes ++ subs.bytes ++ [0]
  { bytes := le 4 cuBody.length ++ cuBody, addrSlots := cuDie.addrSlots ++ subs.addrSlots }

/-- The `.debug_info` 32-bit compilation unit header reads back `unit_length`, `version = 4`,
`debug_abbrev_offset = 0`, and `address_size = 8` when `unit_length` fits in 32 bits. -/
public theorem encodeDebugInfo_header_reads (unit : DebugUnit) (relocate : Bool)
    (fits : (encodeDebugInfo unit relocate).bytes.length - 4 < 2 ^ 32) :
    let bytes := (encodeDebugInfo unit relocate).bytes
    readLe bytes 0 4 = bytes.length - 4 ∧
      readLe bytes 4 2 = dwarfVersion ∧
      readLe bytes 6 4 = 0 ∧ readLe bytes 10 1 = dwarfAddrSize := by
  dsimp only
  unfold encodeDebugInfo at fits ⊢
  simp only [List.length_append, length_le, List.append_assoc] at fits ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [readLe_here_le (by omega)]; omega
  · simp only [readLe_skip_le, Nat.le_refl, Nat.sub_self]
    exact readLe_here_le (by decide)
  · simp only [readLe_skip_le, Nat.reduceLeDiff, Nat.reduceSub, Nat.le_refl, Nat.sub_self]
    exact readLe_here_le (by decide)
  · simp only [readLe_skip_le, Nat.reduceLeDiff, Nat.reduceSub, Nat.le_refl, Nat.sub_self]
    exact readLe_here_le (by decide)

/-- Helper lemma: dropping from `pos` to `offsets[i]` inside `(types.map (encodeTypeDie r)).flatten`
yields `encodeTypeDie r types[i]` followed by the remaining bytes. -/
theorem types_drop_offset (r : Nat → Nat) :
    ∀ (types : List DebugType) (pos i : Nat) (below : i < types.length),
      ∃ tail,
        ((types.map (encodeTypeDie r)).flatten.drop
            ((typeDieOffsetsAux pos types)[i]'(by
                  rw [typeDieOffsetsAux_length]; exact below) -
              pos)) =
          encodeTypeDie r types[i] ++ tail
  | [], _, _, below => by cases below
  | ty :: rest, pos, 0, _ => by simp [typeDieOffsetsAux]
  | ty :: rest, pos, i + 1, below => by
    have stepLen := encodeTypeDie_length_indep r (fun _ => 0) ty
    have below' : i < rest.length := by
      simp at below; omega
    have gePos :=
      (typeDieOffsetsAux_bounds rest (pos + (encodeTypeDie (fun _ => 0) ty).length) i below').1
    obtain ⟨tail, hTail⟩ :=
      types_drop_offset r rest (pos + (encodeTypeDie (fun _ => 0) ty).length) i below'
    refine ⟨tail, ?_⟩
    simp only [typeDieOffsetsAux, List.getElem_cons_succ, List.map_cons, List.flatten_cons]
    let off :=
      (typeDieOffsetsAux (pos + (encodeTypeDie (fun _ => 0) ty).length) rest)[i]'(by
          rw [typeDieOffsetsAux_length]; exact below')
    rw [show
        off - pos =
          (encodeTypeDie r ty).length + (off - (pos + (encodeTypeDie (fun _ => 0) ty).length))
        by omega,
      List.drop_length_add_append]
    exact hTail

/-- Each type offset recorded by `typeDieOffsets` starts at `≥ debugInfoHeaderSize` and lies
strictly before the trailing null terminator of `.debug_info`. -/
theorem typeDieOffsets_in_bounds (unit : DebugUnit) (relocate : Bool) {i : Nat}
    (below : i < unit.types.length) :
    let offsets := typeDieOffsets unit relocate
    let offset :=
      offsets[i]'(by
          dsimp only [offsets, typeDieOffsets]; rw [typeDieOffsetsAux_length]; exact below)
    debugInfoHeaderSize ≤ offset ∧ offset < (encodeDebugInfo unit relocate).bytes.length := by
  dsimp only [typeDieOffsets]
  have hBounds :=
    typeDieOffsetsAux_bounds unit.types
      (debugInfoHeaderSize + (encodeCuDie unit relocate).bytes.length) i below
  have typesLenEq :=
    encodeTypeDies_length_indep
      (fun idx =>
        (typeDieOffsetsAux (debugInfoHeaderSize + (encodeCuDie unit relocate).bytes.length)
              unit.types).getD
          idx 0)
      (fun _ => 0) unit.types
  unfold encodeDebugInfo
  simp only [List.length_append, length_le, List.length_cons, List.length_nil] at hBounds ⊢
  have hHdrLen : 4 + (2 + 4 + 1) = debugInfoHeaderSize := by decide
  omega

/-- Each type DIE in `encodeDebugInfo` starts at the exact CU-relative offset recorded for it in
`typeDieOffsets`, so every `DW_FORM_ref4` points to the exact start of its target DIE. -/
public theorem encodeDebugInfo_drop_typeOffset (unit : DebugUnit) (relocate : Bool) {i : Nat}
    (below : i < unit.types.length) :
    let offsets := typeDieOffsets unit relocate
    let resolve (idx : Nat) : Nat := offsets.getD idx 0
    let offset :=
      offsets[i]'(by
          dsimp only [offsets, typeDieOffsets]; rw [typeDieOffsetsAux_length]; exact below)
    ∃ tail,
      (encodeDebugInfo unit relocate).bytes.drop offset =
        encodeTypeDie resolve unit.types[i] ++ tail := by
  dsimp only [typeDieOffsets]
  let typesStart : Nat := debugInfoHeaderSize + (encodeCuDie unit relocate).bytes.length
  let resolveFn (idx : Nat) : Nat := (typeDieOffsetsAux typesStart unit.types).getD idx 0
  let off :=
    (typeDieOffsetsAux typesStart unit.types)[i]'(by
        rw [typeDieOffsetsAux_length]; exact below)
  have hBounds := typeDieOffsetsAux_bounds unit.types typesStart i below
  have typesLenEq := encodeTypeDies_length_indep resolveFn (fun _ => 0) unit.types
  obtain ⟨innerTail, hDrop⟩ := types_drop_offset resolveFn unit.types typesStart i below
  let subs :=
    encodeSubprograms resolveFn relocate
      (typesStart + ((unit.types.map (encodeTypeDie resolveFn)).flatten).length) unit.subprograms
  let cuHeaderTail : List UInt8 := le 2 dwarfVersion ++ le 4 0 ++ le 1 dwarfAddrSize
  let front : List UInt8 :=
    le 4
        (cuHeaderTail ++ (encodeCuDie unit relocate).bytes ++
            (unit.types.map (encodeTypeDie resolveFn)).flatten ++
            subs.bytes ++
            [0]).length ++
      cuHeaderTail ++
      (encodeCuDie unit relocate).bytes
  have frontLen : front.length = typesStart := by
    simp [front, cuHeaderTail, typesStart, debugInfoHeaderSize, length_le]; omega
  refine ⟨innerTail ++ (subs.bytes ++ [0]), ?_⟩
  change
    (encodeDebugInfo unit relocate).bytes.drop off =
      encodeTypeDie resolveFn unit.types[i] ++ (innerTail ++ (subs.bytes ++ [0]))
  rw [show
      (encodeDebugInfo unit relocate).bytes =
        front ++ ((unit.types.map (encodeTypeDie resolveFn)).flatten ++ (subs.bytes ++ [0]))
      by
      unfold encodeDebugInfo;
      simp only [front, cuHeaderTail, subs, typesStart, resolveFn, List.append_assoc],
    show off = front.length + (off - typesStart) by omega, List.drop_length_add_append,
    List.drop_append_of_le_length (by omega), hDrop, List.append_assoc]

/-! ## Converting `Millipede.Core.Ty` to DWARF type entries -/

/-- An accumulator of deduplicated `DebugType` entries in dependency order. This is data. -/
public structure TypeBuilder where
  /-- accumulated type entries -/
  types : List DebugType := []
  deriving DecidableEq, Repr, Inhabited

/-- The result of adding a type to a `TypeBuilder`. This is data. -/
public structure BuiltType where
  /-- the updated builder -/
  builder : TypeBuilder
  /-- 0-based index of the added (or deduplicated) type entry -/
  index : Nat
  deriving DecidableEq, Repr

/-- The result of adding a list of types to a `TypeBuilder`. This is data. -/
public structure BuiltTypeList where
  /-- the updated builder -/
  builder : TypeBuilder
  /-- 0-based indices of each added type, in list order -/
  indices : List Nat
  deriving DecidableEq, Repr

/-- Look up or append `entry` in `builder`, preserving dependency order without duplicates. -/
@[expose] public def TypeBuilder.add (builder : TypeBuilder) (entry : DebugType) : BuiltType :=
  match builder.types.findIdx? (· == entry) with
  | some index => { builder, index }
  | none => { builder := { types := builder.types ++ [entry] }, index := builder.types.length }

/-- Human-readable DWARF name of a Millipede scalar type. -/
@[expose] public def scalarName : Scalar → String
  | .u64 => "UInt64"
  | .u8 => "UInt8"
  | .bool => "Bool"
  | .usize => "usize"
  | .i64 => "Int64"
  | .u32 => "UInt32"
  | .i32 => "Int32"

/-- DWARF base-type encoding (`DW_ATE_*`) of a Millipede scalar type. -/
@[expose] public def scalarEncoding : Scalar → Nat
  | .u64 | .u32 | .usize => dwAteUnsigned
  | .u8 => dwAteUnsignedChar
  | .bool => dwAteBoolean
  | .i64 | .i32 => dwAteSigned

/-- Add a Millipede scalar type to `builder`. -/
@[expose] public def TypeBuilder.addScalar (width : Width) (builder : TypeBuilder) (scalar : Scalar) : BuiltType :=
  builder.add (.base (scalarName scalar) (scalarEncoding scalar) (scalar.bytes width))

/-- Build numbered `DebugField`s from field type indices and byte offsets. -/
@[expose] public def makeNumberedFields (prefixName : String) : Nat → List Nat → List Nat → List DebugField
  | _, [], _ => []
  | _, _, [] => []
  | idx, typeIdx :: restTypes, offset :: restOffsets =>
    { name := prefixName ++ toString idx, typeIdx, offset } ::
      makeNumberedFields prefixName (idx + 1) restTypes restOffsets

mutual
/-- Add a `Millipede.Core.Ty` and all its sub-types to `builder`, following `Core.Layout`. -/
@[expose] public def TypeBuilder.addCoreTy (width : Width) (builder : TypeBuilder) : Ty → BuiltType
  | .unit => builder.add (.struct "Unit" 0 [])
  | .scalar s => builder.addScalar width s
  | .arr elem len =>
    let elemBuilt := TypeBuilder.addCoreTy width builder elem
    let idxBuilt := elemBuilt.builder.addScalar width .usize
    idxBuilt.builder.add (.array elemBuilt.index idxBuilt.index len)
  | .struct fields _ =>
    let fieldsBuilt := TypeBuilder.addCoreTyList width builder fields
    let offsets := fields.fieldOffsets width
    let byteSize := (Layout.structShape (fields.shapes width)).size
    let debugFields := makeNumberedFields "field_" 0 fieldsBuilt.indices offsets
    fieldsBuilt.builder.add (.struct "Struct" byteSize debugFields)
  | .enum payloads _ =>
    let tagBuilt := builder.addScalar width .usize
    let payloadsBuilt := TypeBuilder.addCoreTyList width tagBuilt.builder payloads
    let payloadOff := Layout.payloadOffset width (payloads.shapes width)
    let byteSize := (Layout.enumShape width (payloads.shapes width)).size
    let variantFields :=
      makeNumberedFields "variant_" 0 payloadsBuilt.indices
        (List.replicate payloadsBuilt.indices.length payloadOff)
    payloadsBuilt.builder.add
      (.struct "Enum" byteSize
        ({ name := "tag", typeIdx := tagBuilt.index, offset := 0 } :: variantFields))
  | .ref _ target =>
    let targetBuilt := TypeBuilder.addCoreTy width builder target
    targetBuilt.builder.add (.pointer width.bytes (some targetBuilt.index))
  | .slice _ elem =>
    let elemBuilt := TypeBuilder.addCoreTy width builder elem
    let ptrBuilt := elemBuilt.builder.add (.pointer width.bytes (some elemBuilt.index))
    let lenBuilt := ptrBuilt.builder.addScalar width .usize
    lenBuilt.builder.add
      (.struct "Slice" (2 * width.bytes)
        [{ name := "ptr", typeIdx := ptrBuilt.index, offset := 0 },
          { name := "len", typeIdx := lenBuilt.index, offset := width.bytes }])
  | .slots elem len =>
    let elemBuilt := TypeBuilder.addCoreTy width builder elem
    let tagBuilt := elemBuilt.builder.addScalar width .usize
    let cellShape := Layout.enumShape width (Layout.slotPayloads (elem.shape width))
    let payloadOff := Layout.payloadOffset width (Layout.slotPayloads (elem.shape width))
    let cellBuilt :=
      tagBuilt.builder.add
        (.struct "SlotCell" cellShape.size
          [{ name := "tag", typeIdx := tagBuilt.index, offset := 0 },
            { name := "val", typeIdx := elemBuilt.index, offset := payloadOff }])
    let idxBuilt := cellBuilt.builder.addScalar width .usize
    idxBuilt.builder.add (.array cellBuilt.index idxBuilt.index len)
/-- Add each type of a `TyList` to `builder` in order. -/
@[expose] public def TypeBuilder.addCoreTyList (width : Width) (builder : TypeBuilder) : TyList → BuiltTypeList
  | .nil => { builder, indices := [] }
  | .cons head tail =>
    let headBuilt := TypeBuilder.addCoreTy width builder head
    let tailBuilt := TypeBuilder.addCoreTyList width headBuilt.builder tail
    { builder := tailBuilt.builder, indices := headBuilt.index :: tailBuilt.indices }
end

/-- Add a named structure type with explicit field names, laying out fields using `Core.Layout`. -/
@[expose] public def TypeBuilder.addNamedStruct (width : Width) (builder : TypeBuilder) (name : String)
    (fields : List (String × Ty)) : BuiltType :=
  let rec go (b : TypeBuilder) : List (String × Ty) → BuiltTypeList
    | [] => { builder := b, indices := [] }
    | (_, ty) :: rest =>
      let headBuilt := b.addCoreTy width ty
      let tailBuilt := go headBuilt.builder rest
      { builder := tailBuilt.builder, indices := headBuilt.index :: tailBuilt.indices }
  let built := go builder fields
  let shapes := fields.map fun (_, ty) => ty.shape width
  let offsets := Layout.fieldOffsets shapes 0
  let byteSize := (Layout.structShape shapes).size
  let debugFields : List DebugField :=
    (fields.zip (built.indices.zip offsets)).map fun ((fieldName, _), (typeIdx, offset)) =>
      { name := fieldName, typeIdx, offset }
  built.builder.add (.struct name byteSize debugFields)

/-- Adding a type entry to a `TypeBuilder` returns an index strictly below the resulting list's
length and never drops existing entries. -/
theorem TypeBuilder.add_bounds (builder : TypeBuilder) (entry : DebugType) :
    let res := builder.add entry
    res.index < res.builder.types.length ∧ builder.types.length ≤ res.builder.types.length := by
  unfold TypeBuilder.add
  cases h : builder.types.findIdx? (· == entry) with
  | none => simp
  | some idx => simp [(List.findIdx?_eq_some_iff_getElem.mp h).1]

/-! ## Opt-in ELF writers with non-`SHF_ALLOC` DWARF sections -/

/-- Build the three non-`SHF_ALLOC` DWARF sections (`.debug_abbrev`, `.debug_info`, `.debug_line`)
plus the encoded address-slot metadata for optional `ET_REL` relocations. This is data. -/
public structure DebugSectionBundle where
  /-- the `.debug_abbrev` section entry -/
  abbrevEntry : Elf.SectionEntry
  /-- the `.debug_info` section entry -/
  infoEntry : Elf.SectionEntry
  /-- the `.debug_line` section entry -/
  lineEntry : Elf.SectionEntry
  /-- 8-byte code address slots in `.debug_info` -/
  infoSlots : List AddrSlot
  /-- 8-byte code address slots in `.debug_line` -/
  lineSlots : List AddrSlot

/-- Construct the three non-`SHF_ALLOC` DWARF section entries (`flags = 0`, `align = 1`). -/
@[expose] public def buildDebugBundle (debug : DebugUnit) (relocate : Bool) : DebugSectionBundle :=
  let abbrevBytes := standardAbbrevBytes
  let info := encodeDebugInfo debug relocate
  let line := encodeDebugLine debug.lineProgram relocate
  {
    abbrevEntry :=
      { name := ".debug_abbrev", type := Elf.shtProgbits, flags := 0, align := 1,
        body := abbrevBytes, size := abbrevBytes.length },
    infoEntry :=
      { name := ".debug_info", type := Elf.shtProgbits, flags := 0, align := 1, body := info.bytes,
        size := info.bytes.length },
    lineEntry :=
      { name := ".debug_line", type := Elf.shtProgbits, flags := 0, align := 1, body := line.bytes,
        size := line.bytes.length },
    infoSlots := info.addrSlots, lineSlots := line.addrSlots }

/-- Return the list of the three non-`SHF_ALLOC` DWARF section entries. -/
@[expose] public def debugSections (debug : DebugUnit) (relocate : Bool := false) : List Elf.SectionEntry :=
  let bundle := buildDebugBundle debug relocate
  [bundle.abbrevEntry, bundle.infoEntry, bundle.lineEntry]

/-- Every DWARF section entry has `flags = 0` and `type = shtProgbits`, so `Elf.isLoaded` is
`false` for every header built from it. -/
theorem debugSections_not_loaded (debug : DebugUnit) (relocate : Bool) :
    ∀ entry ∈ debugSections debug relocate,
      entry.flags = 0 ∧
        entry.type = Elf.shtProgbits ∧
        Elf.isLoaded
            { name := 0, type := entry.type, flags := entry.flags, offset := 0, size := entry.size,
              link := entry.link, info := entry.info, align := max entry.align 1 } =
          false := by
  intro entry mem
  unfold debugSections buildDebugBundle at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> simp [Elf.isLoaded, Elf.shtProgbits]

/-! ### Relocatable ELF objects with DWARF (`ET_REL`) -/

/-- Find the first symbol defined in section `0` (`.text`) to anchor `abs64` debug relocations,
returning `(symbolIndex, sectionOffset)` when one exists. -/
@[expose] public def textAnchor? (obj : Object) : Option (Nat × Nat) :=
  (obj.symbols.zipIdx).findSome? fun (sym, idx) =>
    match sym.def? with
    | some (0, offset) => some (idx, offset)
    | _ => none

/-- Build `.rela` section entries for `.debug_info` and `.debug_line` when an anchor symbol exists
in `.text`. The resulting `.rela` sections have `flags = 0x40` (`SHF_INFO_LINK`, non-`SHF_ALLOC`)
and point to `.symtab` (`symtabElfIdx`) and the respective debug section. -/
@[expose] public def debugRelaSections (obj : Object) (symtabElfIdx infoElfIdx lineElfIdx : Nat)
    (bundle : DebugSectionBundle) : List Elf.SectionEntry :=
  match textAnchor? obj with
  | none => []
  | some (anchorIdx, anchorOff) =>
    let mkRela (name : String) (targetElfIdx : Nat) (slots : List AddrSlot) :
      Option Elf.SectionEntry :=
      if slots.isEmpty then none
      else
        let body : List UInt8 :=
          (slots.map fun slot =>
              (Elf.relocBytes .w64) obj
                { sectionIdx := 0, offset := slot.offset, symbol := anchorIdx, kind := .abs64,
                  addend := (slot.addr : Int) - anchorOff }).flatten
        some
          { name, type := Elf.shtRela, flags := 0x40, link := symtabElfIdx, info := targetElfIdx,
            align := 8, entsize := (Elf.relaEntrySize .w64), body, size := body.length }
    [mkRela ".rela.debug_info" infoElfIdx bundle.infoSlots,
          mkRela ".rela.debug_line" lineElfIdx bundle.lineSlots].filterMap
      id

/-- The non-`.shstrtab` sections of a relocatable ELF object with DWARF debug sections:
the object's sections, its `.rela.*` sections, `.note.GNU-stack`, `.symtab`, `.strtab`,
`.debug_abbrev`, `.debug_info`, `.debug_line`, and optional `.rela.debug_info` / `.rela.debug_line`. -/
@[expose] public def relocatablePrefixSections (obj : Object) (debug : DebugUnit) : List Elf.SectionEntry :=
  let objCount := obj.sections.length
  let relaCount := (Elf.withRelocs obj).length
  let symtabElfIdx : Nat := objCount + relaCount + 2
  let strtabElfIdx : Nat := objCount + relaCount + 3
  let base : List Elf.SectionEntry :=
    obj.sections.map Elf.objectSection ++ (Elf.withRelocs obj).map (Elf.relaEntry .w64 obj) ++
      [{ name := ".note.GNU-stack", type := Elf.shtProgbits, flags := 0, align := 1, body := [],
         size := 0 },
        { name := ".symtab", type := Elf.shtSymtab, flags := 0, link := strtabElfIdx,
          info := 1 + Elf.localCount obj, align := 8, entsize := (Elf.symEntrySize .w64),
          body := (Elf.symbolTable .w64) obj, size := (Elf.symbolTable .w64 obj).length },
        { name := ".strtab", type := Elf.shtStrtab, flags := 0, align := 1,
          body := (Elf.symbolNames obj).bytes, size := (Elf.symbolNames obj).bytes.length }]
  let relocate : Bool := (textAnchor? obj).isSome
  let bundle := buildDebugBundle debug relocate
  let infoElfIdx : Nat := base.length + 2
  let lineElfIdx : Nat := base.length + 3
  let debugRelas := debugRelaSections obj symtabElfIdx infoElfIdx lineElfIdx bundle
  base ++ [bundle.abbrevEntry, bundle.infoEntry, bundle.lineEntry] ++ debugRelas

/-- All ELF section entries of a relocatable object with DWARF debug info after the null section. -/
@[expose] public def relocatableSections (obj : Object) (debug : DebugUnit) : List Elf.SectionEntry :=
  let front := relocatablePrefixSections obj debug
  let shstr := StringTable.build (front.map Elf.SectionEntry.name ++ [".shstrtab"])
  front ++
    [{ name := ".shstrtab", type := Elf.shtStrtab, flags := 0, align := 1, body := shstr.bytes,
       size := shstr.bytes.length }]

/-- The section-names string table of `relocatableSections obj debug`. -/
@[expose] public def relocatableSectionNames (obj : Object) (debug : DebugUnit) : StringTable :=
  StringTable.build
    ((relocatablePrefixSections obj debug).map Elf.SectionEntry.name ++ [".shstrtab"])

/-- The placed sections of a relocatable ELF64 object with DWARF debug info. -/
@[expose] public def placedRelocatable (obj : Object) (debug : DebugUnit) : List Elf.PlacedSection :=
  Elf.placeSections (Elf.fileHeaderSize .w64) (relocatableSections obj debug)

/-- The file offset of the section header table for `relocatableBytes`. -/
@[expose] public def relocatableHeadersOffset (obj : Object) (debug : DebugUnit) : Nat :=
  alignUp (Elf.placedEnd (Elf.fileHeaderSize .w64) (placedRelocatable obj debug)) 8

/-- The section header table bytes for `relocatableBytes`. -/
@[expose] public def relocatableHeaderTable (obj : Object) (debug : DebugUnit) : List UInt8 :=
  let names := relocatableSectionNames obj debug
  let placed := placedRelocatable obj debug
  zeros (Elf.sectionHeaderSize .w64) ++
    ((List.range placed.length).zip placed |>.map fun entry =>
        (Elf.sectionHeaderBytes .w64) (names.offset entry.1) entry.2).flatten

/-- The ELF64 file header for a relocatable object with DWARF debug info. -/
@[expose] public def relocatableHeader (obj : Object) (debug : DebugUnit) : Elf.FileHeader :=
  let placed := placedRelocatable obj debug
  { fileType := 1, machine := obj.machine, entry := 0, phoff := 0, phnum := 0,
    shoff := relocatableHeadersOffset obj debug, shnum := placed.length + 1,
    shstrndx := placed.length }

/-- Emit the bytes of an ELF64 relocatable object (`ET_REL`) containing `obj` plus minimal DWARF
sections (`.debug_abbrev`, `.debug_info`, `.debug_line`, and `.rela.debug_*` when anchored). -/
@[expose] public def relocatableBytes (obj : Object) (debug : DebugUnit) : List UInt8 :=
  let placed := placedRelocatable obj debug
  (relocatableHeader obj debug).bytes .w64 ++
    (Elf.placedBodies (Elf.fileHeaderSize .w64) placed ++
      zeros (relocatableHeadersOffset obj debug - Elf.placedEnd (Elf.fileHeaderSize .w64) placed) ++
      relocatableHeaderTable obj debug)

/-- Emit an ELF64 relocatable object with DWARF debug info as a `ByteArray`. -/
@[expose] public def writeRelocatable (obj : Object) (debug : DebugUnit) : ByteArray :=
  ⟨(relocatableBytes obj debug).toArray⟩

/-! ### Executable ELF files with DWARF (`ET_EXEC` / `ET_DYN`) -/

/-- The default ELF section name for a linked segment kind. -/
@[expose] public def segmentSectionName : SectionKind → String
  | .text => ".text"
  | .rodata => ".rodata"
  | .data => ".data"
  | .bss => ".bss"

/-- A section header entry for an executable with DWARF, carrying `sh_addr` (`0` for debug
sections and `.shstrtab`, `segment.vaddr` for loadable segments). This is data. -/
public structure ExecSectionHeader where
  /-- section name -/
  name : String
  /-- ELF section type -/
  type : Nat
  /-- ELF section flags (`0` for all debug sections) -/
  flags : Nat
  /-- virtual address (`0` for all non-`SHF_ALLOC` sections) -/
  addr : Nat
  /-- file offset -/
  offset : Nat
  /-- section size in bytes -/
  size : Nat
  /-- section alignment -/
  align : Nat

/-- Encode 64 bytes of an executable section header. -/
@[expose] public def encodeExecSectionHeader (nameOffset : Nat) (sec : ExecSectionHeader) : List UInt8 :=
  le 4 nameOffset ++ le 4 sec.type ++ le 8 sec.flags ++ le 8 sec.addr ++ le 8 sec.offset ++
    le 8 sec.size ++
    le 4 0 ++
    le 4 0 ++
    le 8 (max sec.align 1) ++
    le 8 0

/-- Build the section headers for an image's segments, keeping their exact `vaddr` and file
`offset` from `(Elf.placedSegments .w64)`. -/
@[expose] public def segmentSectionHeaders (image : Image) : List ExecSectionHeader :=
  (Elf.placedSegments .w64 image).map fun placed =>
    let kind := placed.segment.kind
    { name := segmentSectionName kind,
      type := if kind = .bss then Elf.shtNobits else Elf.shtProgbits,
      flags := Elf.sectionFlags kind, addr := placed.segment.vaddr, offset := placed.offset,
      size := if kind = .bss then placed.segment.memSize else placed.segment.bytes.length,
      align := Elf.pageSize }

/-- Emit the bytes of an ELF64 executable (`ET_EXEC` or `ET_DYN`) containing `image` with
non-`SHF_ALLOC` DWARF sections (`.debug_abbrev`, `.debug_info`, `.debug_line`), segment section
headers, and `.shstrtab` appended after the `PT_LOAD` segments so `Elf.load` is unchanged. -/
@[expose] public def executableBytes (image : Image) (debug : DebugUnit) : List UInt8 :=
  let baseExec : List UInt8 := Elf.executableBytes image
  let bodyStart : Nat := baseExec.length
  let debugEntries : List Elf.SectionEntry := debugSections debug false
  let segHeaders : List ExecSectionHeader := segmentSectionHeaders image
  let shstr : StringTable :=
    StringTable.build
      (segHeaders.map ExecSectionHeader.name ++ debugEntries.map Elf.SectionEntry.name ++
        [".shstrtab"])
  let allTailEntries : List Elf.SectionEntry :=
    debugEntries ++
      [{ name := ".shstrtab", type := Elf.shtStrtab, flags := 0, align := 1, body := shstr.bytes,
         size := shstr.bytes.length }]
  let placedTail : List Elf.PlacedSection := Elf.placeSections bodyStart allTailEntries
  let tailBodyBytes : List UInt8 := Elf.placedBodies bodyStart placedTail
  let tailEnd : Nat := Elf.placedEnd bodyStart placedTail
  let shoff : Nat := alignUp tailEnd 8
  let tailHeaders : List ExecSectionHeader :=
    placedTail.map fun placed =>
      { name := placed.entry.name, type := placed.entry.type, flags := placed.entry.flags,
        addr := 0, offset := placed.offset, size := placed.entry.size, align := placed.entry.align }
  let allHeaders : List ExecSectionHeader := segHeaders ++ tailHeaders
  let shnum : Nat := allHeaders.length + 1
  let shstrndx : Nat := allHeaders.length
  let header : Elf.FileHeader :=
    { (Elf.executableHeader .w64) image with
      shoff, shnum, shstrndx }
  let phdrsAndBodies : List UInt8 :=
    ((Elf.placedSegments .w64 image).map (Elf.loadHeaderBytes .w64)).flatten ++ (Elf.stackHeaderBytes .w64) ++
      segmentBodies (Elf.segmentsStart .w64 image) (Elf.placedSegments .w64 image)
  let shTable : List UInt8 :=
    zeros (Elf.sectionHeaderSize .w64) ++
      ((List.range allHeaders.length).zip allHeaders |>.map fun entry =>
          encodeExecSectionHeader (shstr.offset entry.1) entry.2).flatten
  header.bytes .w64 ++ phdrsAndBodies ++ (tailBodyBytes ++ zeros (shoff - tailEnd) ++ shTable)

/-- Emit an ELF64 executable with DWARF debug info as a `ByteArray`. -/
@[expose] public def writeExecutable (image : Image) (debug : DebugUnit) : ByteArray :=
  ⟨(executableBytes image debug).toArray⟩

/-! ## `Elf.load` invariance for DWARF executables -/

private theorem executableWithDwarf_shape (image : Image) (debug : DebugUnit)
    (h64 : image.machine.width = .w64) :
    ∃ (shoff shnum shstrndx : Nat) (trailer : List UInt8),
      let header : Elf.FileHeader :=
        { (Elf.executableHeader .w64) image with
          shoff, shnum, shstrndx }
      let body : List UInt8 :=
        ((Elf.placedSegments .w64 image).map (Elf.loadHeaderBytes .w64)).flatten ++ (Elf.stackHeaderBytes .w64) ++
          segmentBodies (Elf.segmentsStart .w64 image) (Elf.placedSegments .w64 image)
      executableBytes image debug = header.bytes .w64 ++ body ++ trailer ∧
        Elf.executableBytes image = (Elf.executableHeader .w64 image).bytes .w64 ++ body := by
  exact ⟨_, _, _, _, rfl, by simp [Elf.executableBytes, h64]⟩

private theorem fileHeader_read_phentsize (header : Elf.FileHeader) (rest : List UInt8) :
    readLe (header.bytes .w64 ++ rest) 54 2 =
      if header.phnum = 0 then 0 else (Elf.programHeaderSize .w64) := by
  have hIdent : (Elf.ident .w64).length = 16 := by decide
  simp only [Elf.FileHeader.bytes, Elf.wordBytes, List.append_assoc, readLe_skip hIdent,
    readLe_skip_le, Nat.reduceLeDiff, Nat.reduceSub]
  exact readLe_here_le (by split <;> simp [Elf.programHeaderSize])

private theorem readProgramHeader64_zero_append_left {pre post : List UInt8} (h : 48 ≤ pre.length) :
    Elf.readProgramHeader .w64 (pre ++ post) 0 = Elf.readProgramHeader .w64 pre 0 := by
  unfold Elf.readProgramHeader
  rw [readLe_append_left (by omega : 0 + 4 ≤ pre.length)]
  simp only [Nat.zero_add, readLe_append_left (by omega : 4 + 4 ≤ pre.length),
    readLe_append_left (by omega : 8 + 8 ≤ pre.length),
    readLe_append_left (by omega : 16 + 8 ≤ pre.length),
    readLe_append_left (by omega : 32 + 8 ≤ pre.length),
    readLe_append_left (by omega : 40 + 8 ≤ pre.length)]

private theorem list_forIn_congr {α β : Type} {xs : List α} {s : β}
    {f g : α → β → Except String (ForInStep β)} (h : ∀ x ∈ xs, ∀ st, f x st = g x st) :
    forIn xs s f = forIn xs s g := by
  induction xs generalizing s with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.forIn_cons, h hd List.mem_cons_self s]
    cases g hd s with
    | error e => rfl
    | ok step =>
      cases step with
      | done b => rfl
      | yield b => exact ih (fun x hx st => h x (List.mem_cons_of_mem _ hx) st)

private theorem elfLoad_eq_of_parts (machine : Machine) (h64 : machine.width = .w64)
    (config : Loader.LoadConfig) (f1 f2 : List UInt8) (hMagic : f1.take 8 = f2.take 8)
    (hFileType : readLe f1 16 2 = readLe f2 16 2) (hMachine : readLe f1 18 2 = readLe f2 18 2)
    (hEntry : readLe f1 24 8 = readLe f2 24 8)
    (hPhnum : readLe f1 (Elf.phnumOffset .w64) 2 = readLe f2 (Elf.phnumOffset .w64) 2)
    (hPhentsize : readLe f1 54 2 = readLe f2 54 2)
    (hPhdr :
      (List.range (readLe f1 (Elf.phnumOffset .w64) 2)).map
          (fun i =>
            Elf.readProgramHeader .w64 f1
              (readLe f1 (Elf.phoffOffset .w64) 8 + i * (Elf.programHeaderSize .w64))) =
        (List.range (readLe f2 (Elf.phnumOffset .w64) 2)).map
          (fun i =>
            Elf.readProgramHeader .w64 f2
              (readLe f2 (Elf.phoffOffset .w64) 8 + i * (Elf.programHeaderSize .w64))))
    (hBounds :
      ∀
        header ∈
          ((List.range (readLe f2 (Elf.phnumOffset .w64) 2)).map
                (fun i =>
                  Elf.readProgramHeader .w64 f2
                    (readLe f2 (Elf.phoffOffset .w64) 8 + i * (Elf.programHeaderSize .w64)))).filter
            (fun header => header.type = Elf.ptLoad),
        header.offset + header.fileSize ≤ f1.length ∧ header.offset + header.fileSize ≤ f2.length)
    (hMaps :
      let loads :=
        ((List.range (readLe f2 (Elf.phnumOffset .w64) 2)).map
              (fun i =>
                Elf.readProgramHeader .w64 f2
                  (readLe f2 (Elf.phoffOffset .w64) 8 + i * (Elf.programHeaderSize .w64)))).filter
          (fun header => header.type = Elf.ptLoad)
      let bias := if readLe f2 16 2 = 3 then config.loadBias else 0
      loads.map (Elf.segmentMapping f1 bias) = loads.map (Elf.segmentMapping f2 bias)) :
    Elf.load machine config f1 = Elf.load machine config f2 := by
  have hIdent : Elf.checkElfIdent .w64 f1 = Elf.checkElfIdent .w64 f2 := by
    simp [Elf.checkElfIdent, hMagic]
  simp only [Elf.load, h64, Elf.phoffOffset, Elf.phnumOffset, Elf.phentsizeOffset,
    Elf.wordBytes, Elf.addrMax]
  simp only [Elf.phoffOffset, Elf.phnumOffset] at hPhnum hPhdr hBounds hMaps
  simp only [bind, Except.bind, pure, Except.pure]
  rw [hIdent, hFileType, hMachine, hPhdr, hPhnum, hPhentsize, hEntry]
  apply congrArg (Except.bind _) (funext fun _ => ?_)
  repeat (apply congrArg (ite _ _))
  exact
    congr
      (congrArg Except.bind
        (list_forIn_congr fun header mem _ => by
          have hb := hBounds header mem
          simp [show ¬f1.length < header.offset + header.fileSize by omega,
            show ¬f2.length < header.offset + header.fileSize by omega]))
      (funext fun _ => by simp only [hMaps])

private theorem executableBytes_load_bounds {image : Image} (h64 : image.machine.width = .w64) :
    ∀ header ∈ (Elf.placedSegments .w64 image).map PlacedSegment.header,
      header.offset + header.fileSize ≤ (Elf.executableBytes image).length ∧
        Elf.fileHeaderSize .w64 ≤ header.offset := by
  intro header mem
  obtain ⟨placed, placedMem, rfl⟩ := List.mem_map.mp mem
  obtain ⟨before, tail, split, _⟩ := Elf.executableBytes_segment (h64 ▸ placedMem)
  have hAux :
    ∀ (pos : Nat) (segs : List Segment) p,
      p ∈ placeSegments Elf.pageSize pos segs → pos ≤ p.offset := by
    intro pos segs
    induction segs generalizing pos with
    | nil => simp [placeSegments]
    | cons hd tl ih =>
      intro p hp; have h0 := congruentOffset_ge (by decide : 0 < Elf.pageSize) pos hd.vaddr
      rcases List.mem_cons.mp hp with rfl | htl
      · exact h0
      · exact Nat.le_trans (by omega) (ih _ _ htl)
  have hPlacedGe := hAux (Elf.segmentsStart .w64 image) image.segments placed placedMem
  have hStartGe : Elf.fileHeaderSize .w64 ≤ (Elf.segmentsStart .w64) image := by simp [Elf.segmentsStart]
  have hLen :
    (Elf.executableBytes image).length =
      before.length + placed.segment.bytes.length + tail.length := by
    rw [split]; simp only [List.length_append]
  simp only [PlacedSegment.header]; omega

/-- `Elf.load` produces the exact same result on `executableBytes image debug` as on
`Elf.executableBytes image` whenever `image` fits `Elf.ImageFits`. -/
theorem load_executableBytes_eq {config : Loader.LoadConfig} {image : Image}
    (h64 : image.machine.width = .w64) (fits : Elf.ImageFits image) (debug : DebugUnit) :
    Elf.load image.machine config (executableBytes image debug) =
      Elf.load image.machine config (Elf.executableBytes image) := by
  obtain ⟨shoff, shnum, shstrndx, trailer, eqDwarf, eqBase⟩ :=
    executableWithDwarf_shape image debug h64
  let headerD : Elf.FileHeader := { (Elf.executableHeader .w64) image with shoff, shnum, shstrndx }
  let body : List UInt8 :=
    ((Elf.placedSegments .w64 image).map (Elf.loadHeaderBytes .w64)).flatten ++ (Elf.stackHeaderBytes .w64) ++
      segmentBodies (Elf.segmentsStart .w64 image) (Elf.placedSegments .w64 image)
  rw [eqDwarf]
  have hBaseEq : (Elf.executableHeader .w64 image).bytes .w64 ++ body = Elf.executableBytes image := eqBase.symm
  have hDwarfDrop : (headerD.bytes .w64 ++ body ++ trailer).drop (Elf.fileHeaderSize .w64) = body ++ trailer := by
    rw [List.append_assoc, ← Elf.FileHeader.bytes_length headerD .w64, List.drop_left]
  have hBaseDrop : ((Elf.executableHeader .w64 image).bytes .w64 ++ body).drop (Elf.fileHeaderSize .w64) = body := by
    rw [← Elf.FileHeader.bytes_length (Elf.executableHeader .w64 image) .w64, List.drop_left]
  have ftFits : (Elf.executableHeader .w64 image).fileType < 2 ^ 16 := by
    simp [Elf.executableHeader]; split <;> decide
  have pFits : (Elf.executableHeader .w64 image).phoff < 2 ^ 64 := by
    simp [Elf.executableHeader, Elf.fileHeaderSize]
  have hPhnum :
      readLe (headerD.bytes .w64 ++ body ++ trailer) (Elf.phnumOffset .w64) 2 =
        readLe ((Elf.executableHeader .w64 image).bytes .w64 ++ body) (Elf.phnumOffset .w64) 2 := by
    rw [List.append_assoc, Elf.FileHeader.read_phnum headerD .w64 (body ++ trailer) fits.count,
      Elf.FileHeader.read_phnum (Elf.executableHeader .w64 image) .w64 body fits.count]
  have hPhoff :
      readLe (headerD.bytes .w64 ++ body ++ trailer) (Elf.phoffOffset .w64) 8 =
        readLe ((Elf.executableHeader .w64 image).bytes .w64 ++ body) (Elf.phoffOffset .w64) 8 := by
    rw [List.append_assoc]
    have h1 := Elf.FileHeader.read_phoff headerD .w64 (body ++ trailer) pFits
    have h2 := Elf.FileHeader.read_phoff (Elf.executableHeader .w64 image) .w64 body pFits
    simp only [Elf.wordBytes] at h1 h2; rw [h1, h2]
  have hBasePhnum : readLe (Elf.executableBytes image) (Elf.phnumOffset .w64) 2 = image.segments.length + 1 := by
    rw [← hBaseEq, Elf.FileHeader.read_phnum (Elf.executableHeader .w64 image) .w64 body fits.count]; rfl
  have hBasePhoff : readLe (Elf.executableBytes image) (Elf.phoffOffset .w64) 8 = Elf.fileHeaderSize .w64 := by
    have h1 := Elf.FileHeader.read_phoff (Elf.executableHeader .w64 image) .w64 body pFits
    simp only [Elf.wordBytes] at h1; rw [← hBaseEq, h1]; rfl
  have hPhdr :
      (List.range (readLe (headerD.bytes .w64 ++ body ++ trailer) (Elf.phnumOffset .w64) 2)).map
          (fun i => Elf.readProgramHeader .w64 (headerD.bytes .w64 ++ body ++ trailer)
            (readLe (headerD.bytes .w64 ++ body ++ trailer) (Elf.phoffOffset .w64) 8 +
              i * (Elf.programHeaderSize .w64))) =
        (List.range (readLe ((Elf.executableHeader .w64 image).bytes .w64 ++ body)
            (Elf.phnumOffset .w64) 2)).map
          (fun i => Elf.readProgramHeader .w64 ((Elf.executableHeader .w64 image).bytes .w64 ++ body)
            (readLe ((Elf.executableHeader .w64 image).bytes .w64 ++ body) (Elf.phoffOffset .w64) 8 +
              i * (Elf.programHeaderSize .w64))) := by
    rw [hPhnum, hPhoff, hBaseEq, hBasePhnum, hBasePhoff]
    apply List.ext_getElem (by simp)
    intro i inRange _
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range] at inRange ⊢
    conv => rhs; rw [← hBaseEq]
    rw [Elf.readProgramHeader_drop .w64 _ (Elf.fileHeaderSize .w64 + i * (Elf.programHeaderSize .w64)),
      Elf.readProgramHeader_drop .w64 _ (Elf.fileHeaderSize .w64 + i * (Elf.programHeaderSize .w64)), ←
      List.drop_drop, ← List.drop_drop, hDwarfDrop, hBaseDrop]
    have hMul := Nat.mul_le_mul_right (Elf.programHeaderSize .w64) (by omega : i + 1 ≤ image.segments.length + 1)
    have pfxLen :
        (((Elf.placedSegments .w64 image).map (Elf.loadHeaderBytes .w64)).flatten ++
          (Elf.stackHeaderBytes .w64)).length =
          (image.segments.length + 1) * (Elf.programHeaderSize .w64) := by
      simp only [List.length_append, length_flatten_records _ (Elf.loadHeaderBytes_length .w64),
        Elf.placedSegments, placeSegments_length, Elf.stackHeaderBytes, length_le, zeros,
        List.length_replicate, Elf.programHeaderSize]
      omega
    have hPreLe :
        (((Elf.placedSegments .w64 image).map (Elf.loadHeaderBytes .w64)).flatten ++
          (Elf.stackHeaderBytes .w64)).length ≤ body.length := by
      simp only [body, List.append_assoc, List.length_append]; omega
    simp only [Nat.succ_mul, Elf.programHeaderSize] at hMul pfxLen hPreLe ⊢
    rw [List.drop_append_of_le_length (by omega)]
    exact readProgramHeader64_zero_append_left (by simp only [List.length_drop]; omega)
  have hLoadsEq :
    (((List.range (readLe ((Elf.executableHeader .w64 image).bytes .w64 ++ body)
            (Elf.phnumOffset .w64) 2)).map
            (fun i =>
              Elf.readProgramHeader .w64 ((Elf.executableHeader .w64 image).bytes .w64 ++ body)
                (readLe ((Elf.executableHeader .w64 image).bytes .w64 ++ body)
                    (Elf.phoffOffset .w64) 8 +
                  i * (Elf.programHeaderSize .w64)))).filter
        fun (header : Elf.ProgramHeader) => header.type = Elf.ptLoad) =
      (Elf.placedSegments .w64 image).map PlacedSegment.header := by
    rw [hBaseEq, hBasePhnum, hBasePhoff]
    have hProg := Elf.programHeaders_executableBytes fits
    simp only [h64] at hProg
    rw [hProg]
    simp [List.filter_append, Elf.stackHeader, Elf.ptLoad, Elf.ptGnuStack, PlacedSegment.header]
  have hEach := executableBytes_load_bounds h64
  rw [← hBaseEq]
  have hEntryFits : image.entry < 2 ^ 64 := by
    have := fits.entry; simp only [Elf.wordBound, h64] at this; exact this
  refine
    elfLoad_eq_of_parts image.machine h64 config (headerD.bytes .w64 ++ body ++ trailer)
      ((Elf.executableHeader .w64 image).bytes .w64 ++ body)
      (by rw [List.append_assoc, Elf.FileHeader.read_magic, Elf.FileHeader.read_magic])
      (by rw [List.append_assoc, Elf.FileHeader.read_fileType headerD .w64 _ ftFits,
          Elf.FileHeader.read_fileType _ .w64 _ ftFits])
      (by rw [List.append_assoc, Elf.FileHeader.read_machine, Elf.FileHeader.read_machine])
      (by
        rw [List.append_assoc]
        have h1 := Elf.FileHeader.read_entry headerD .w64 (body ++ trailer)
          (by simpa [Elf.wordBytes, headerD, Elf.executableHeader] using hEntryFits)
        have h2 := Elf.FileHeader.read_entry (Elf.executableHeader .w64 image) .w64 body
          (by simpa [Elf.wordBytes, Elf.executableHeader] using hEntryFits)
        simp only [Elf.wordBytes] at h1 h2; rw [h1, h2])
      hPhnum (by rw [List.append_assoc, fileHeader_read_phentsize, fileHeader_read_phentsize]) hPhdr
      ?_ ?_
  · intro header mem; rw [hLoadsEq] at mem
    have hBound := (hEach header mem).1; rw [← hBaseEq] at hBound
    have hLenLe : ((Elf.executableHeader .w64 image).bytes .w64 ++ body).length ≤
        (headerD.bytes .w64 ++ body ++ trailer).length := by
      simp only [List.length_append, Elf.FileHeader.bytes_length]; omega
    exact ⟨by omega, hBound⟩
  · dsimp only; rw [hLoadsEq]; apply List.map_congr_left; intro header mem
    obtain ⟨hFit, hGe⟩ := hEach header mem; rw [← hBaseEq] at hFit
    have hHdrLen : ((Elf.executableHeader .w64 image).bytes .w64).length = (Elf.fileHeaderSize .w64) :=
      Elf.FileHeader.bytes_length _ .w64
    rw [Elf.segmentMapping, Elf.segmentMapping,
      show header.offset = (Elf.fileHeaderSize .w64) + (header.offset - (Elf.fileHeaderSize .w64)) by omega, ←
      List.drop_drop, hDwarfDrop, ← List.drop_drop, hBaseDrop,
      List.drop_append_of_le_length (by simp only [List.length_append, hHdrLen] at hFit; omega),
      List.take_append_of_le_length (by simp only [List.length_drop, List.length_append, hHdrLen] at hFit ⊢; omega)]

/-- Loading an ELF64 executable with DWARF debug info produces `Loader.Loaded.ofImage config image`
whenever the image fits `Elf.ImageFits`. -/
public theorem load_executableBytes {config : Loader.LoadConfig} {image : Image}
    (h64 : image.machine.width = .w64) (fits : Elf.ImageFits image) (debug : DebugUnit) :
    ∀ loaded,
      Elf.load image.machine config (executableBytes image debug) = .ok loaded →
        loaded = Loader.Loaded.ofImage config image := by
  intro loaded loads
  rw [load_executableBytes_eq h64 fits debug] at loads
  exact Elf.load_executableBytes fits loaded loads

/-! ## `Elf.readRelocatable` invariance for DWARF objects -/

/-- Bounds ensuring that a relocatable ELF64 object with DWARF sections fits in ELF64 header
fields (16-bit section count, 32-bit file size). This is proof-only evidence. -/
public structure RelocatableFits (obj : Object) (debug : DebugUnit) : Prop where
  /-- the object is for a 64-bit machine -/
  h64 : obj.machine.width = .w64
  /-- the underlying object is ELF-well-formed -/
  wellFormed : Elf.WellFormed obj
  /-- total section headers fit in 16 bits -/
  sectionCount : (placedRelocatable obj debug).length + 1 < 2 ^ 16
  /-- total ELF file length fits in 32 bits -/
  fileSize : (relocatableBytes obj debug).length < 2 ^ 32

private def relocatableDebugTail (obj : Object) (debug : DebugUnit) : List Elf.SectionEntry :=
  let symtabElfIdx := obj.sections.length + (Elf.withRelocs obj).length + 2
  let relocate := (textAnchor? obj).isSome
  let infoElfIdx := obj.sections.length + (Elf.withRelocs obj).length + 5
  let lineElfIdx := obj.sections.length + (Elf.withRelocs obj).length + 6
  debugSections debug relocate ++
    debugRelaSections obj symtabElfIdx infoElfIdx lineElfIdx (buildDebugBundle debug relocate)

private theorem relocatableDebugTail_not_loaded (obj : Object) (debug : DebugUnit)
    (hLen : obj.sections.length + (Elf.withRelocs obj).length + 6 < 2 ^ 32) :
    ∀ entry ∈ relocatableDebugTail obj debug,
      Elf.isLoaded
            { name := 0, type := entry.type, flags := entry.flags, offset := 0, size := entry.size,
              link := entry.link, info := entry.info, align := max entry.align 1 } =
          false ∧
        ¬(entry.type = Elf.shtRela ∧
            ((List.range obj.sections.length).map (· + 1)).contains entry.info) ∧
        entry.type < 2 ^ 32 ∧
        entry.flags < 256 ^ Elf.wordBytes .w64 ∧
        entry.link < 2 ^ 32 ∧
        entry.info < 2 ^ 32 ∧
        max entry.align 1 < 256 ^ Elf.wordBytes .w64 ∧
        entry.size = entry.body.length := by
  intro entry mem
  unfold relocatableDebugTail at mem
  simp only [List.mem_append] at mem
  rcases mem with dDbg | dRela
  · unfold debugSections buildDebugBundle at dDbg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at dDbg
    rcases dDbg with rfl | rfl | rfl <;>
      simp [Elf.isLoaded, Elf.shtProgbits, Elf.shtRela, Elf.wordBytes]
  · simp only [debugRelaSections] at dRela
    split at dRela
    · simp at dRela
    · simp only [List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false, id_eq] at dRela
      obtain ⟨opt, hOpt, hSome⟩ := dRela
      rcases hOpt with rfl | rfl <;>
        · split at hSome <;> cases hSome
          dsimp only
          refine
            ⟨by simp [Elf.isLoaded, Elf.shtRela, Elf.shtProgbits, Elf.shtNobits], ?_, by decide,
              by simp [Elf.wordBytes], by omega, by omega, by simp [Elf.wordBytes], rfl⟩
          intro ⟨_, hCont⟩
          simp only [List.contains_iff_mem, List.mem_map, List.mem_range] at hCont
          omega

/-- Reading back a relocatable ELF64 file with minimal DWARF sections ignores all non-`SHF_ALLOC`
debug sections and `.rela.debug_*` sections, returning `Elf.normalize obj`. -/
public theorem readRelocatable_relocatableBytes {obj : Object} {debug : DebugUnit}
    (fits : RelocatableFits obj debug) :
    Elf.readRelocatable (relocatableBytes obj debug) = .ok (Elf.normalize obj) := by
  have hCount := fits.wellFormed.count; have hRelocs := Elf.withRelocs_length_le obj
  have hBase :
      (obj.sections.map Elf.objectSection ++ (Elf.withRelocs obj).map (Elf.relaEntry .w64 obj) ++
          (Elf.tailSections .w64 obj).take 3).length =
        obj.sections.length + (Elf.withRelocs obj).length + 3 := by
    simp [Elf.tailSections, List.length_append, List.length_map]; omega
  have hPref :
      relocatablePrefixSections obj debug =
        obj.sections.map Elf.objectSection ++ (Elf.withRelocs obj).map (Elf.relaEntry .w64 obj) ++
          (Elf.tailSections .w64 obj).take 3 ++ relocatableDebugTail obj debug := by
    unfold relocatablePrefixSections relocatableDebugTail debugSections Elf.tailSections
    dsimp only; simp only [Elf.wordAlign] at hBase ⊢
    rw [show (Elf.tailSections .w64 obj).take 3 = _ from rfl] at hBase
    unfold Elf.tailSections at hBase
    simp only [List.take_succ_cons, List.take_zero, Elf.wordAlign] at hBase ⊢
    rw [hBase]; simp only [List.append_assoc]
  exact Elf.RelocatableLayout.readRelocatable_eq
    { extra := relocatableDebugTail obj debug, sections := relocatableSections obj debug
      names := relocatableSectionNames obj debug, placed := placedRelocatable obj debug
      headersOffset := relocatableHeadersOffset obj debug, headerTable := relocatableHeaderTable obj debug
      header := relocatableHeader obj debug, bytes := relocatableBytes obj debug
      sections_eq := by
        rw [show relocatableSections obj debug = relocatablePrefixSections obj debug ++
            [{ name := ".shstrtab", type := Elf.shtStrtab, flags := 0, align := 1,
               body := (relocatableSectionNames obj debug).bytes,
               size := (relocatableSectionNames obj debug).bytes.length }] from rfl, hPref]
      names_eq := by unfold relocatableSectionNames relocatableSections; simp [List.map_append]
      placed_eq := rfl, headersOffset_eq := rfl, headerTable_eq := rfl, header_eq := rfl, bytes_eq := rfl }
    { width := fits.h64, wellFormed := fits.wellFormed, sectionCount := fits.sectionCount
      fileSize := fits.fileSize
      extraOk := fun entry mem => relocatableDebugTail_not_loaded obj debug (by omega) entry mem }

end Millipede.Dwarf
