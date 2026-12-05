module

public import Millipede.Object.DebugObj

@[expose] public section

/-!
# The debug file of a program linked by Millipede's linker

`Mod.linkDbg` links compiled modules as `Mod.linkImage` does and also writes a debug file, an ELF
file of type `ET_EXEC` with no program headers whose sections are the DWARF sections of
`DebugUnit.encode`, with every address already resolved. A debugger loads it next to the
executable, as gdb's `symbol-file` does, so the executable that `Mod.link` writes is the same with
and without debug information: the image of `linkDbg` is the image of `linkImage` (`linkDbg_image`).

The debug file needs the address of each function, which the linker computes from its
configuration and its objects. `Mod.linkParts` repeats the steps of `linkInOrder` that choose
them, and `linkDbg` refuses unless `Link.link` of those parts gives the image of `linkImage`, so the
addresses are those of the image.
-/

namespace Millipede.Debug

open ElfRel

/-- The bytes of debug section `s` with each relocated field set, where `addr` gives the address
of a symbol. A field that refers to a debug section holds its offset in that section, because the
debug file places no section at an address. -/
def resolveSec (addr : String → Option Nat) (s : Sec) : List UInt8 :=
  s.fixups.foldl (fun bs x =>
    let v := match x.target with
      | .sym n => (addr n).getD 0 + x.addend
      | .sec _ => x.addend
    bs.take x.offset ++ le x.width v ++ bs.drop (x.offset + x.width)) s.bytes

/-- The debug file of the unit `u` for x86-64, where `addr` gives the address of a function's
symbol and the program's code spans `text` from its first address: the null section, a `.text`
section without contents that describes the span of code, the debug sections and `.shstrtab`.
gdb looks up the section of a code address in the debug file, so the debug file describes where
the code is, as a separate debug file of the system's tools does. -/
def debugFile (u : DebugUnit) (addr : String → Option Nat) (text : Nat × Nat) : ByteArray :=
  let prog (name : String) (bs : List UInt8) : ElfRel.Out :=
    { name, type := SHT_PROGBITS, flags := 0, align := 1, bytes := bs, size := bs.length }
  let code : ElfRel.Out :=
    { name := ".text", type := SHT_NOBITS, flags := SHF_ALLOC + SHF_EXECINSTR, align := 1,
      bytes := [], size := text.2 - text.1 }
  let secs := code :: u.encode.map fun (n, s) => prog n (resolveSec addr s)
  let names := secs.map (·.name) ++ [".shstrtab"]
  let shstr := strtab (names.map strBytes)
  let os := secs ++ [{ prog ".shstrtab" shstr with type := SHT_STRTAB }]
  let shoff := Link.alignUp (layEnd 64 os) 8
  let hdrs := Shdr.null :: (mkHdrs 64 (strOffs 1 (names.map strBytes)) os).zipIdx.map fun (h, i) =>
    if i == 0 then { h with addr := text.1 } else h
  let eh : Elf.Ehdr :=
    { type := Elf.ET_EXEC, machine := EM_X86_64, version := Elf.EV_CURRENT, entry := 0, phoff := 0,
      shoff, flags := 0, ehsize := Elf.EHDR_SIZE, phentsize := 0, phnum := 0,
      shentsize := SHDR_SIZE, shnum := os.length + 1, shstrndx := os.length }
  ⟨(Elf.encodeEhdr eh ++ lay 64 os ++ Elf.zeros (shoff - layEnd 64 os) ++
    Elf.encodeTab shdrW (hdrs.map Shdr.toList)).toArray⟩

end Millipede.Debug

namespace Millipede

/-- The object `b` appended to `a`: their sections in order, with the section numbers of `b`'s
symbols and relocations moved past `a`'s sections. -/
def Obj.append (a b : Obj) : Obj :=
  let n := a.sections.length
  { sections := a.sections ++ b.sections
    symbols := a.symbols ++ b.symbols.map fun sy => { sy with sec := sy.sec + n }
    relocs := a.relocs ++ b.relocs.map fun r => { r with sec := r.sec + n } }

/-- The objects `os` concatenated into one relocatable object. -/
def Obj.concat (os : List Obj) : Obj := os.foldl Obj.append ⟨[], [], []⟩

end Millipede

namespace Millipede.Mod

/-- The configuration and the objects that `linkImage` links for the compiled modules `ms` on
target `T`: the modules in an order in which each comes after those it imports from, and the
objects of the functions that the entry function reaches. -/
def linkParts (T : Tgt) (ms : List Out) : Except String (Link.Config × List Obj) := do
  let ms ← if inOrder ms (ownerIn ms) then pure ms else orderOuts ms
  linkChecks T ms
  let fns := fnsOf ms
  let idx := idxOf fns
  let some main := idx[entrySym]? | throw "link: no entry function"
  let fc := fcOf fns
  let kept := keptIn idx (markedAt (reachMarks fc main))
  let stack := stackOf (T.target.frameModel.words T.k T.c) fc (fns.map (·.1.data)) main
  pure (T.linkCfg entrySym stack, keptObjs kept ms)

/-- The debug file under `spec` of the image `img` that `linkImage` links from the compiled
modules `ms` on target `T`, which refuses unless the linker's parts give `img`. -/
def debugOf (T : Tgt) (ms : List Out) (spec : Debug.DebugSpec) (img : Image) :
    Except String ByteArray := do
  let (cfg, objs) ← linkParts T ms
  unless (match Link.link cfg objs with | .ok img' => img' == img | .error _ => false) do
    throw "debug: the linker's parts do not give the linked image"
  let L := Link.layout cfg objs
  pure (Debug.debugFile (spec.unit (Obj.concat objs)) (fun n => (Link.globalAddr L objs n).map (·.toNat))
    (L.textBase, L.textEnd))

/-- Links the compiled modules `ms` on target `T` as `linkImage` does, and also writes the debug
file of the linked functions under `spec`. -/
def linkDbg (T : Tgt) (ms : List Out) (spec : Debug.DebugSpec) : Except String (Image × ByteArray) := do
  let img ← linkImage T ms
  pure (img, ← debugOf T ms spec img)

/-- An image that `linkDbg` links is the image of `linkImage`, so debug information changes no
byte of the executable. -/
theorem linkDbg_image (T : Tgt) (ms : List Out) (spec : Debug.DebugSpec) (img : Image)
    (dbg : ByteArray) (h : linkDbg T ms spec = .ok (img, dbg)) : linkImage T ms = .ok img := by
  simp only [linkDbg, bind, Except.bind] at h
  -- both steps either refuse or pass the image of `linkImage` through
  cases hI : linkImage T ms with
  | error e => simp only [hI] at h; cases h
  | ok img' =>
    simp only [hI] at h
    cases hD : debugOf T ms spec img' <;> simp only [hD, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq, reduceCtorEq] at h
    exact congrArg Except.ok h.1

end Millipede.Mod
