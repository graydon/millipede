module

public import Millipede.Object.DebugDwarf
public import Millipede.Object.ModuleC

@[expose] public section

/-!
# The debug object of a module link

`Mod.objectCDbg` links compiled modules for the system linker as `Mod.objectC` does and also
writes a second relocatable ELF object, the debug object, which holds the DWARF sections of
`DebugUnit.encode` for the functions of the code object. The system linker links both
objects, or `ld -r` merges them into one. The headline theorem `Mod.objectCDbg_code` says that the
code object is exactly the object of `Mod.objectC`, so adding debug information changes no byte
that is loaded or run.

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

/-- What the compiler is told about a module's source for its debug object: the file, the types,
the line of each function by object symbol, and the register parameters of each function. -/
structure DebugSpec where
  /-- the source file, relative to `compDir` -/
  file : String
  /-- the directory that `file` is relative to -/
  compDir : String
  /-- the type table -/
  tys : List DTy
  /-- the source line of each function, by its object symbol -/
  lines : List (String × Nat)
  /-- the register parameters of each function, by its object symbol -/
  params : List (String × List DParam) := []

/-- The functions of the code object `obj` that `spec` gives a line, each with the code from its
symbol to the end of its section, which is the whole function because each function is its own
section in a module object. Their line tables have one row, at the first instruction. -/
def DebugSpec.fns (spec : DebugSpec) (obj : Obj) : List DFn :=
  obj.symbols.filterMap fun sy => do
    let line ← spec.lines.lookup sy.name
    let sec ← obj.sections[sy.sec]?
    guard (sec.kind == .text)
    pure { name := sy.name, sym := sy.name, size := sec.bytes.length - sy.offset, line,
           rows := [(0, line)], params := (spec.params.lookup sy.name).getD [] }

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

end Millipede.Mod
