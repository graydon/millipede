module

public import Millipede.Object.DebugDwarf
public import Millipede.Object.ModuleC
public import Millipede.Top.ModFront

@[expose] public section

/-!
# The debug object of a module link

`Mod.objectCDbg` links compiled modules for the system linker as `Mod.objectC` does and also
writes a second relocatable ELF object, the debug object, which holds the DWARF sections of
`DebugUnit.encode` for the functions of the code object. The system linker links both
objects, or `ld -r` merges them into one. The headline theorem `Mod.objectCDbg_code` says that the
code object is exactly the object of `Mod.objectC`, so adding debug information changes no byte
that is loaded or run.

A function's line table has a row for its `mp def` command at its first instruction and a row
for each statement where the statement's code starts. `mp def` records the line of each node of
the function's Core term in pre-order, lowering starts each node's code with a cost tick, in the
same order, and selection compiles a tick to no code, so the offset of the block that the tick of
node `k` is selected to is where node `k`'s code starts. `Mod.buildDbg` repeats the module
compile's steps up to selection to give that offset for each Lin instruction (`FnCode`), and
`rowsOf` pairs the ticks with the node lines, keeping one row per offset.

The debug object's sections are not allocated, so no loader maps them. Its symbol table holds the
null symbol, one section symbol for each debug section, which the references between the debug
sections are relocated against, and an undefined global symbol for each function that the debug
sections name, which the code object defines. Its relocations are `R_X86_64_64` for an address
and `R_X86_64_32` for an offset into another debug section.
-/

namespace Millipede.Debug

open ElfRel

/-- The symbols of the code object that the debug sections `secs` refer to, without repetitions. -/
def symsOf (secs : List (String × Sec)) : List String :=
  dedup (secs.flatMap fun s => s.2.fixups.filterMap fun x => match x.target with
    | .sym n => some n
    | .sec _ => none)

/-- The symbol-table index of a relocation target, when there are `n` debug sections: section
symbols are 1 to `n`, and the undefined symbols `syms` follow. -/
def targetIdx (n : Nat) (syms : List String) : Target → Nat
  | .sec i => i + 1
  | .sym s => n + 1 + syms.idxOf s

/-- The relocation entry of a fixup: `R_X86_64_64` (1) for 8 bytes, `R_X86_64_32` (10) for 4. -/
def relaOf (n : Nat) (syms : List String) (x : Fixup) : List Nat :=
  [x.offset, targetIdx n syms x.target * 2 ^ 32 + (if x.width == 8 then 1 else 10), x.addend]

/-- The ELF sections of the debug object in header order after the null header: the `n` debug
sections `secs` (1 to `n`), a relocation section for each debug section `i` with fixups, at
`n + 1` on, then `.symtab`, `.strtab` and `.shstrtab`, whose contents are `shstr`. -/
def outsOf (secs : List (String × Sec)) (shstr : List UInt8) : List ElfRel.Out :=
  let n := secs.length
  let syms := symsOf secs
  let withFix := (List.range n).filter fun i => !(((secs[i]?).map (·.2.fixups)).getD []).isEmpty
  let symtabIdx := n + withFix.length + 1
  let strs := strtab (syms.map strBytes)
  let offs := strOffs 1 (syms.map strBytes)
  let symEnts : List Sym := Sym.null ::
    ((List.range n).map fun i => ⟨0, STB_LOCAL * 16 + STT_SECTION, 0, i + 1, 0, 0⟩) ++
    offs.map fun o => ⟨o, STB_GLOBAL * 16 + STT_NOTYPE, 0, 0, 0, 0⟩
  let symBytes := Elf.encodeTab symW (symEnts.map Sym.toList)
  let prog (name : String) (bs : List UInt8) : ElfRel.Out :=
    { name, type := SHT_PROGBITS, flags := 0, align := 1, bytes := bs, size := bs.length }
  let rela (i : Nat) : ElfRel.Out :=
    let s := (secs[i]?).getD ("", default)
    let bs := Elf.encodeTab relaW (s.2.fixups.map (relaOf n syms))
    { name := ".rela" ++ s.1, type := SHT_RELA, flags := SHF_INFO_LINK, link := symtabIdx,
      info := i + 1, align := 8, entsize := RELA_SIZE, bytes := bs, size := bs.length }
  secs.map (fun s => prog s.1 s.2.bytes) ++
  withFix.map rela ++
  [{ name := ".symtab", type := SHT_SYMTAB, flags := 0, link := symtabIdx + 1, info := n + 1,
     align := 8, entsize := SYM_SIZE, bytes := symBytes, size := symBytes.length },
   { name := ".strtab", type := SHT_STRTAB, flags := 0, align := 1, bytes := strs,
     size := strs.length },
   { name := ".shstrtab", type := SHT_STRTAB, flags := 0, align := 1, bytes := shstr,
     size := shstr.length }]

/-- The debug object of the unit `u` for x86-64. Its last section is `.shstrtab`. -/
def debugObject (u : DebugUnit) : ByteArray :=
  let secs := u.encode
  let names := (outsOf secs []).map (·.name)
  let shstr := strtab (names.map strBytes)
  let os := outsOf secs shstr
  let shoff := Link.alignUp (layEnd 64 os) 8
  let hdrs := Shdr.null :: mkHdrs 64 (strOffs 1 (names.map strBytes)) os
  let eh : Elf.Ehdr :=
    { type := ET_REL, machine := EM_X86_64, version := Elf.EV_CURRENT, entry := 0, phoff := 0,
      shoff, flags := 0, ehsize := Elf.EHDR_SIZE, phentsize := 0, phnum := 0,
      shentsize := SHDR_SIZE, shnum := os.length + 1, shstrndx := os.length }
  ⟨(Elf.encodeEhdr eh ++ lay 64 os ++ Elf.zeros (shoff - layEnd 64 os) ++
    Elf.encodeTab shdrW (hdrs.map Shdr.toList)).toArray⟩

/-- The structure type `name` laid out as `shape`, whose members `fields` are each the number of a
field of the shape, the field's name and its type's index in the table. A shape that is not a
product, such as an enum's, gives a structure of its size without members. -/
def structOf (name : String) (shape : Shape) (fields : List (Nat × String × Nat)) : DTy :=
  match shape with
  | .prod fs => .struct name shape.size
      (fields.map fun (k, n, ty) => { name := n, ty, offset := Shape.fieldOffset fs k })
  | _ => .struct name shape.size []

/-- The types and the register parameters that `debug_types%` gives a module's functions: data. -/
structure SrcTypes where
  /-- the type table -/
  tys : List DTy
  /-- the register parameters of each function, by its object symbol -/
  params : List (String × List DParam)
deriving Repr, Inhabited

/-- The lines that `mp def` records for one function, as `debug_lines%` gives them: data. -/
structure FnLines where
  /-- the function's full name, which is its Core name and its object symbol -/
  sym : String
  /-- the line of its `mp def` command -/
  line : Nat
  /-- the line of each node of its Core term, in pre-order -/
  nodes : List Nat
deriving Repr, Inhabited

/-- The selected code of one function of a module as its line table reads it: data. -/
structure FnCode where
  /-- the function's table name, which is its object symbol -/
  sym : String
  /-- its Lin code after register allocation, which selection compiles -/
  code : List Lin.Instr
  /-- the code offset of the block that each instruction of `code` is selected to -/
  offs : List Nat
  /-- the size of the function's code in bytes -/
  size : Nat
deriving Repr, Inhabited

/-- The positions of the instructions of `code` that mark the start of a Core node. Lowering
starts the code of each node with one cost tick, in pre-order, and adds the ticks `iter` and
`words`, which mark no node. -/
def nodePcs (code : List Lin.Instr) : List Nat :=
  (code.zipIdx).filterMap fun
    | (.tick (.iter _), _) | (.tick (.words _), _) => none
    | (.tick _, pc) => some pc
    | _ => none

/-- The rows of `rows` with one row per offset, the last one given for it, and without a row
whose line is that of the row before it. -/
def compactRows (rows : List (Nat × Nat)) : List (Nat × Nat) :=
  let lastPer := rows.zipIdx.filterMap fun ((o, l), i) =>
    if (rows.drop (i + 1)).any (·.1 == o) then none else some (o, l)
  lastPer.foldl (fun acc r => if (acc.getLast?.map (·.2)) == some r.2 then acc else acc ++ [r]) []

/-- The line table rows of a function with the lines `fl` and the code `fc`: its command's line
at its first instruction, then each node's line at the code of the node's tick. When `fc` has
another number of node ticks than `fl` has nodes, which happens when a pass before lowering
rewrote the term, the rows are the first one alone. -/
def rowsOf (fl : FnLines) (fc : FnCode) : List (Nat × Nat) :=
  let pcs := nodePcs fc.code
  let nodeRows := if pcs.length == fl.nodes.length then
      (pcs.zip fl.nodes).filterMap fun (pc, l) =>
        if l == 0 then none else (fc.offs[pc]?).map (·, l)
    else []
  compactRows ((0, fl.line) :: nodeRows)

/-- What the compiler is told about a module's source for its debug object: the file, the types,
the lines of each function and the selected code of each function. -/
structure DebugSpec where
  /-- the source file, relative to `compDir` -/
  file : String
  /-- the directory that `file` is relative to -/
  compDir : String
  /-- the type table -/
  tys : List DTy
  /-- the lines of each function -/
  lines : List FnLines
  /-- the selected code of each function, which places its nodes' lines -/
  code : List FnCode := []
  /-- the register parameters of each function, by its object symbol -/
  params : List (String × List DParam) := []

/-- The functions of the code object `obj` that `spec` gives lines, each with the code from its
symbol to the end of its section, which is the whole function because each function is its own
section in a module object. A function whose selected code `spec` has, with the size of its code
in `obj`, has a row per line of its body, and any other has one row, at its first instruction. -/
def DebugSpec.fns (spec : DebugSpec) (obj : Obj) : List DFn :=
  obj.symbols.filterMap fun sy => do
    let fl ← spec.lines.find? (·.sym == sy.name)
    let sec ← obj.sections[sy.sec]?
    guard (sec.kind == .text)
    let size := sec.bytes.length - sy.offset
    let rows := match spec.code.find? (·.sym == sy.name) with
      | some fc => if fc.size == size then rowsOf fl fc else [(0, fl.line)]
      | none => [(0, fl.line)]
    pure { name := sy.name, sym := sy.name, size, line := fl.line, rows,
           params := (spec.params.lookup sy.name).getD [] }

/-- The debug unit of the code object `obj` under `spec`. -/
def DebugSpec.unit (spec : DebugSpec) (obj : Obj) : DebugUnit :=
  { file := spec.file, compDir := spec.compDir, tys := spec.tys, fns := spec.fns obj }

end Millipede.Debug

namespace Millipede.Mod

/-- Links the compiled modules `ms` for the system linker on target `T` as `objectC` does, and
also writes the debug object of the linked functions under `spec`. -/
def objectCDbg (T : Tgt) (ms : List Out) (spec : Debug.DebugSpec) :
    Except String (Compile.SysObject × ByteArray) := do
  let (obj, stack) ← objectCObj T ms
  let bytes ← ElfRel.writeByteArray ElfRel.x64 obj
  pure (⟨bytes, entrySym, stack⟩, Debug.debugObject (spec.unit obj))

/-- The code object that `objectCDbg` writes is the object of `objectC`, byte for byte, and
`objectCDbg` refuses exactly the links that `objectC` refuses. Debug information therefore changes
no byte that the system linker loads. Both functions run `objectCObj` and write its object. -/
theorem objectCDbg_code (T : Tgt) (ms : List Out) (spec : Debug.DebugSpec) :
    (objectCDbg T ms spec).map Prod.fst = objectC T ms := by
  simp only [objectCDbg, objectC]
  cases objectCObj T ms <;> simp only [bind, Except.bind, Except.map]
  next r => cases ElfRel.writeByteArray ElfRel.x64 r.1 <;> rfl

/-- The selected code of the functions of module `s` compiled on target `T` under options `o`
against the imported signatures `sigs`: the steps of `compileCalls` and `emit` up to selection,
with the offset of each Lin instruction's block. Nothing compiled reads it, and
`DebugSpec.fns` uses a function's offsets only when the function's selected size is that of its
code in the object. -/
def codeOf (T : Tgt) (o : Compile.Options) (s : Src) (sigs : String → Option Sig) :
    Except String (List Debug.FnCode) := do
  let imps ← importSigs s sigs
  let base := imps.length
  let impA := imps.toArray
  let ps ← passes T o (impA[·]?) base (argWordsAt s.words base) s.lin
  let V' := view base (stubAt (impA[·]?) (·.frame)) ps.p
  let lvo := some ps.lv
  let D := T.selFast lvo V' (Sel.ticksOf V') V'.funs.toArray V'.frames V'.retLens
  (ps.p.zipIdx base).mapM fun (fn, i) => do
    let (af, _) ← Sel.selFn D V' i fn
    let sizes := af.blocks.map (Asm.seqSize T.arch)
    let start := Asm.seqSize T.arch af.entry
    let offs := (sizes.foldl (fun (acc : List Nat × Nat) n => (acc.1 ++ [acc.2], acc.2 + n))
      ([], start)).1
    pure { sym := fn.name, code := fn.code, offs, size := start + sizes.sum }

/-- Builds module `m` as `build` does, and also gives the selected code of its functions for its
line table, on the target that `build` chooses. -/
def buildDbg (o : Compile.Options) (m : ModSrc) (sigs : String → Option Sig) :
    Except String (Out × List Debug.FnCode) := do
  let out ← build o m sigs
  let s ← front o m
  let T := if m.cImports.isEmpty then x64Tgt o else x64TgtC o
  pure (out, ← codeOf T o s sigs)

end Millipede.Mod
