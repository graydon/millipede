module

public import Millipede.Object.Link

@[expose] public section

/-!
# DWARF line tables and type entries

A `DebugUnit` describes one module for a debugger: its source file, a table of types and its
functions, each with the object symbol at which its code starts, its code size, the rows that map
code offsets to source lines and the registers that hold its parameters at entry. `DebugUnit.encode`
writes it as the DWARF 4 sections `.debug_abbrev`, `.debug_info`, `.debug_line` and
`.debug_ranges`, with the relocations that a linker applies to them. The ranges list the functions'
addresses, so that a tool finds the compile unit of an address.

`.debug_info` holds one compile unit, whose language is C99 so that a debugger prints fields as
`p->x`. A type of the table is a base type, a structure laid out as a C compiler lays it out, an
array or a pointer. A field or element refers to a type by its index in the table, and the layout
of a structure reads the sizes of earlier entries, so a structure's fields come before it. Each
function is a `subprogram` entry with one `formal_parameter` per register parameter.

`.debug_line` holds one sequence per function, because each function is its own `.text` section in
a module object and so has its own address once linked. A sequence sets the address to the
function's symbol, emits a row per `(offset, line)` pair and ends after the function's code.

Nothing here is proved, and nothing proved reads it: the sections go into a separate object, so the
code that runs does not depend on them.
-/

namespace Millipede.Debug

/-- A type of a unit's type table. Field and element types are indices into the table. -/
inductive DTy where
  /-- an integer of `size` bytes -/
  | base (name : String) (size : Nat) (signed : Bool)
  /-- a structure with its fields in declaration order, each a name and a type index -/
  | struct (name : String) (fields : List (String × Nat))
  /-- `count` elements of the type `elem` -/
  | array (elem : Nat) (count : Nat)
  /-- a pointer to the type `elem` -/
  | ptr (elem : Nat)
deriving Repr, Inhabited

/-- A parameter that a function receives in a register: its name, its type index and the
register's DWARF number (`rdi` is 5, `rsi` 4, `rdx` 1, `rcx` 2, `r8` 8, `r9` 9). -/
structure DParam where
  /-- the source name -/
  name : String
  /-- the index of its type in the unit's type table -/
  ty : Nat
  /-- the DWARF number of the register that holds it at the function's entry -/
  reg : Nat
deriving Repr, Inhabited

/-- A function as a debugger sees it. -/
structure DFn where
  /-- the source name -/
  name : String
  /-- the object symbol at the function's first instruction -/
  sym : String
  /-- the number of bytes of the function's code -/
  size : Nat
  /-- the line of the function's definition -/
  line : Nat
  /-- the rows of the line table, each a code offset and a line, in increasing offset order -/
  rows : List (Nat × Nat)
  /-- the parameters held in registers at entry -/
  params : List DParam := []
deriving Repr, Inhabited

/-- What a debugger is told about one module. -/
structure DebugUnit where
  /-- the source file, relative to `compDir` -/
  file : String
  /-- the directory that `file` is relative to -/
  compDir : String
  /-- the type table -/
  tys : List DTy
  /-- the functions -/
  fns : List DFn
deriving Repr, Inhabited

/-- What a relocation of a debug section refers to. -/
inductive Target where
  /-- a symbol of the code object -/
  | sym (name : String)
  /-- the start of the debug section of the given index in `DebugUnit.encode` -/
  | sec (index : Nat)
deriving Repr, Inhabited, BEq

/-- A field of `width` bytes, 4 or 8, that the linker sets to the address of `target` plus `addend`. -/
structure Fixup where
  /-- the offset of the field in its section -/
  offset : Nat
  /-- what the field's value is the address of -/
  target : Target
  /-- 4 or 8 -/
  width : Nat
  addend : Nat := 0
deriving Repr, Inhabited

/-- A part of a section being built: bytes, or a field that a relocation fills. -/
inductive Chunk where
  | bytes (bs : List UInt8)
  | fix (target : Target) (width : Nat) (addend : Nat := 0)

/-- A debug section: its bytes and the fields that the linker fills. -/
structure Sec where
  bytes : List UInt8
  fixups : List Fixup
deriving Repr, Inhabited

/-- The section of the chunks `cs`, whose relocated fields are zero bytes. -/
def assemble (cs : List Chunk) : Sec :=
  cs.foldl (fun s c => match c with
    | .bytes bs => { s with bytes := s.bytes ++ bs }
    | .fix t w a =>
      let x : Fixup := { offset := s.bytes.length, target := t, width := w, addend := a }
      { bytes := s.bytes ++ List.replicate w 0, fixups := s.fixups ++ [x] })
    ⟨[], []⟩

/-! ## Encodings -/

/-- `n` as `w` little-endian bytes. -/
def le (w n : Nat) : List UInt8 := (List.range w).map fun i => (n / 256 ^ i % 256).toUInt8

/-- The unsigned LEB128 encoding of `n`, for `n < 2 ^ (7 * fuel)`. -/
def ulebF : Nat → Nat → List UInt8
  | 0, _ => []
  | fuel + 1, n => if n < 128 then [n.toUInt8] else (n % 128 + 128).toUInt8 :: ulebF fuel (n / 128)

/-- The unsigned LEB128 encoding of a number below `2 ^ 70`. -/
def uleb (n : Nat) : List UInt8 := ulebF 10 n

/-- The signed LEB128 encoding of `i`, for `|i| < 2 ^ (7 * fuel - 1)`. -/
def slebF : Nat → Int → List UInt8
  | 0, _ => []
  | fuel + 1, i =>
    let b := (Int.emod i 128).toNat
    let r := Int.ediv i 128
    if (r = 0 ∧ b < 64) ∨ (r = -1 ∧ 64 ≤ b) then [b.toUInt8]
    else (b + 128).toUInt8 :: slebF fuel r

/-- The signed LEB128 encoding of an integer of magnitude below `2 ^ 69`. -/
def sleb (i : Int) : List UInt8 := slebF 10 i

/-- A NUL-terminated UTF-8 string. -/
def cstr (s : String) : List UInt8 := s.toUTF8.data.toList ++ [0]

/-! ## Layout of the type table -/

/-- The size and alignment of each entry of the type table, where `done` holds those of the
entries before. A reference to a later entry counts as a one-byte type. -/
def layout (done : Array (Nat × Nat)) : List DTy → Array (Nat × Nat)
  | [] => done
  | t :: ts =>
    let at_ (i : Nat) : Nat × Nat := done.getD i (1, 1)
    let sa : Nat × Nat := match t with
      | .base _ n _ => (n, n)
      | .struct _ fs =>
        let (end_, al) := fs.foldl (fun (acc : Nat × Nat) (f : String × Nat) =>
          let (sz, a) := at_ f.2
          (Link.alignUp acc.1 a + sz, max acc.2 a)) (0, 1)
        (Link.alignUp end_ al, al)
      | .array e n => ((at_ e).1 * n, (at_ e).2)
      | .ptr _ => (8, 8)
    layout (done.push sa) ts

/-- The offset of each field of a structure, under the sizes and alignments `la`. -/
def fieldOffsets (la : Array (Nat × Nat)) (fs : List (String × Nat)) : List Nat :=
  (fs.foldl (fun (acc : List Nat × Nat) (f : String × Nat) =>
    let (sz, a) := la.getD f.2 (1, 1)
    let off := Link.alignUp acc.2 a
    (acc.1 ++ [off], off + sz)) ([], 0)).1

/-! ## `.debug_abbrev` -/

/-- The abbreviation codes. -/
def abCU : Nat := 1
def abSub : Nat := 2
def abParam : Nat := 3
def abStruct : Nat := 4
def abMember : Nat := 5
def abBase : Nat := 6
def abPtr : Nat := 7
def abArray : Nat := 8
def abRange : Nat := 9

/-- One abbreviation: its code, tag, whether it has children and its `(attribute, form)` pairs. -/
def abbrevEnt (code tag : Nat) (children : Bool) (attrs : List (Nat × Nat)) : List UInt8 :=
  uleb code ++ uleb tag ++ [if children then 1 else 0] ++
    attrs.flatMap (fun (a, f) => uleb a ++ uleb f) ++ [0, 0]

/-- `.debug_abbrev`. The attribute and form numbers are those of DWARF 4, section 7.5. -/
def abbrevSec : List UInt8 :=
  -- name 0x03, byte_size 0x0b, type 0x49; forms string 0x08, data1 0x0b, data2 0x05,
  -- data4 0x06, ref4 0x13, addr 0x01, exprloc 0x18, sec_offset 0x17, flag_present 0x19
  abbrevEnt abCU 0x11 true [(0x25, 0x08), (0x13, 0x05), (0x03, 0x08), (0x1b, 0x08), (0x10, 0x17),
    (0x11, 0x01), (0x55, 0x17)] ++
  abbrevEnt abSub 0x2e true [(0x03, 0x08), (0x3a, 0x0b), (0x3b, 0x06), (0x11, 0x01), (0x12, 0x06),
    (0x3f, 0x19)] ++
  abbrevEnt abParam 0x05 false [(0x03, 0x08), (0x49, 0x13), (0x02, 0x18)] ++
  abbrevEnt abStruct 0x13 true [(0x03, 0x08), (0x0b, 0x06)] ++
  abbrevEnt abMember 0x0d false [(0x03, 0x08), (0x49, 0x13), (0x38, 0x06)] ++
  abbrevEnt abBase 0x24 false [(0x03, 0x08), (0x3e, 0x0b), (0x0b, 0x0b)] ++
  abbrevEnt abPtr 0x0f false [(0x0b, 0x0b), (0x49, 0x13)] ++
  abbrevEnt abArray 0x01 true [(0x49, 0x13)] ++
  abbrevEnt abRange 0x21 false [(0x37, 0x06)] ++ [0]

/-! ## `.debug_info` -/

/-- The compile unit's header and its own entry, before its children. The header after the unit
length is version 4, the abbreviation offset and the address size 8. The entry names the line
program and the unit's address ranges, which are absolute because its base address is 0. -/
def cuHead (u : DebugUnit) : List Chunk :=
  [.bytes (le 2 4), .fix (.sec 0) 4, .bytes [8],
   .bytes (uleb abCU ++ cstr "millipede" ++ le 2 0x0c ++ cstr u.file ++ cstr u.compDir),
   .fix (.sec 2) 4, .bytes (le 8 0), .fix (.sec 3) 4]

/-- The entry of type `t` of `size` bytes, where `la` holds the table's layout and `ref i` the
offset of entry `i` from the start of the unit. -/
def tyDie (la : Array (Nat × Nat)) (ref : Nat → Nat) (size : Nat) : DTy → List UInt8
  | .base n sz signed => uleb abBase ++ cstr n ++ [if signed then 0x05 else 0x07, sz.toUInt8]
  | .struct n fs =>
    uleb abStruct ++ cstr n ++ le 4 size ++
      (List.zipWith (fun (f : String × Nat) off => uleb abMember ++ cstr f.1 ++ le 4 (ref f.2) ++
        le 4 off) fs (fieldOffsets la fs)).flatten ++ [0]
  | .array e n => uleb abArray ++ le 4 (ref e) ++ uleb abRange ++ le 4 n ++ [0]
  | .ptr e => uleb abPtr ++ [8] ++ le 4 (ref e)

/-- The offsets of the entries of the table `tys` whose first entry is at offset `start`. The
length of an entry does not depend on the offsets and sizes it holds, which are fixed-width fields,
so `tyDie` with all of them 0 measures it. -/
def tyOffsets (la : Array (Nat × Nat)) (start : Nat) (tys : List DTy) : List Nat :=
  (tys.foldl (fun (acc : List Nat × Nat) t =>
    (acc.1 ++ [acc.2], acc.2 + (tyDie la (fun _ => 0) 0 t).length)) ([], start)).1

/-- The entry of function `f`, where `ref i` is the offset of type `i`. -/
def fnDie (ref : Nat → Nat) (f : DFn) : List Chunk :=
  [.bytes (uleb abSub ++ cstr f.name ++ [1] ++ le 4 f.line), .fix (.sym f.sym) 8,
   .bytes (le 4 f.size)] ++
  f.params.map (fun p => .bytes (uleb abParam ++ cstr p.name ++ le 4 (ref p.ty) ++
    -- a location of one byte, `DW_OP_reg<n>` for `n < 32`
    uleb 1 ++ [(0x50 + p.reg).toUInt8])) ++
  [.bytes [0]]

/-- `.debug_info`: the unit header, the compile unit's entry, the types, the functions and the
end of the compile unit's children. The unit length counts everything after its own 4 bytes. -/
def infoSec (u : DebugUnit) : Sec :=
  let la := layout #[] u.tys
  let head := assemble (cuHead u)
  -- the types start after the 4-byte unit length and the head
  let offs := tyOffsets la (4 + head.bytes.length) u.tys
  let ref (i : Nat) : Nat := offs.getD i 0
  let body := cuHead u ++ u.tys.zipIdx.map (fun (t, i) => .bytes (tyDie la ref (la.getD i (0, 0)).1 t)) ++
    u.fns.flatMap (fnDie ref) ++ [.bytes [0]]
  let s := assemble body
  { bytes := le 4 s.bytes.length ++ s.bytes,
    fixups := s.fixups.map fun x => { x with offset := x.offset + 4 } }

/-! ## `.debug_line` -/

/-- The line program of one function: set the address to its symbol, then for each row advance
the address and the line and append a row, then advance past the code and end the sequence. The
line register starts at 1 in each sequence. -/
def fnLines (f : DFn) : List Chunk :=
  let step := f.rows.foldl (fun (acc : List UInt8 × Nat × Nat) (r : Nat × Nat) =>
    let (bs, off, line) := acc
    -- DW_LNS_advance_pc 2, DW_LNS_advance_line 3, DW_LNS_copy 1
    (bs ++ [2] ++ uleb (r.1 - off) ++ [3] ++ sleb ((r.2 : Int) - line) ++ [1], r.1, r.2))
    ([], 0, 1)
  -- DW_LNE_set_address: 0, length 9, opcode 2, 8 address bytes
  [.bytes [0, 9, 2], .fix (.sym f.sym) 8,
   .bytes (step.1 ++ [2] ++ uleb (f.size - step.2.1) ++ [0, 1, 1])]

/-- The header of the line program after the header-length field: the parameters of the
special opcodes, the operand counts of the 12 standard opcodes, no include directories and the
one file, in the compile directory. -/
def lineParams (u : DebugUnit) : List UInt8 :=
  -- minimum instruction length 1, one operation per instruction, rows are statements by
  -- default, line base -5 as a signed byte, line range 14, opcode base 13
  [1, 1, 1, 251, 14, 13] ++ [0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1] ++
    [0] ++ cstr u.file ++ uleb 0 ++ uleb 0 ++ uleb 0 ++ [0]

/-- `.debug_line`: the unit length, version 4, the header length, the header and the programs of
the functions. -/
def lineSec (u : DebugUnit) : Sec :=
  let hdr := lineParams u
  let prog := assemble (u.fns.flatMap fnLines)
  let pre := le 2 4 ++ le 4 hdr.length ++ hdr
  { bytes := le 4 (pre.length + prog.bytes.length) ++ pre ++ prog.bytes,
    fixups := prog.fixups.map fun x => { x with offset := x.offset + 4 + pre.length } }

/-! ## `.debug_ranges` -/

/-- `.debug_ranges`: the compile unit's one range list, the start and end address of each
function, ended by a pair of zeros. -/
def rangesSec (u : DebugUnit) : Sec :=
  assemble (u.fns.flatMap (fun f => [.fix (.sym f.sym) 8, .fix (.sym f.sym) 8 f.size]) ++
    [.bytes (le 16 0)])

/-- The debug sections of a unit, in the order that `Target.sec` numbers them. -/
def DebugUnit.encode (u : DebugUnit) : List (String × Sec) :=
  [(".debug_abbrev", ⟨abbrevSec, []⟩), (".debug_info", infoSec u), (".debug_line", lineSec u),
   (".debug_ranges", rangesSec u)]

end Millipede.Debug
