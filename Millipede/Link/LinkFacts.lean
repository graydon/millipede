module

public import Millipede.Link.LinkEntry
public import Millipede.Object.ModuleLink
public import Millipede.Top.Compile

@[expose] public section

/-!
# The linker's facts

`LinkFacts` collects what the linker checks or establishes of a link of compiled modules, and
`LinkFacts.namesNodup` and `LinkFacts.bss` give the forms of two of these facts that
`LinkFacts.soundI` takes.

Theorem map:
- `LinkFacts.namesNodup`: the exported names of the link's modules are distinct.
- `LinkFacts.bss`: the entry module's code reserves no zero-initialised region.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- The facts of a link of compiled modules `ps`, followed by the module `T` that holds the entry
function, that the linker checks or establishes (proof-only). The program `A` assembles into the
objects `objs`, the linker links them into the image `img` with entry symbol `entry` and stack size
`sz`, and the ELF writer writes the bytes `bs`. -/
structure LinkFacts (ps : List Part) (T : Part) (o : Compile.Options)
    (A : Asm.Prog Millipede.X64.arch) (objs : List Obj) (entry : String) (sz : Nat) (img : Image)
    (bs : List UInt8) : Prop where
  /-- Every module was compiled with the options `o`. -/
  options : ∀ P ∈ T :: ps, P.o = o
  /-- Each module's imports resolve to exports of the modules before it. -/
  resolves : Resolves [] ps
  /-- Each import of `T` names an export of the modules before it. -/
  topResolves : ∀ sg ∈ T.out.imports,
    ∃ e ∈ availOf [] ps, e.name = sg.name
  /-- The modules' signatures of a function agree. -/
  sigsAgree : SigsAgree (T :: ps)
  /-- The exported names are distinct. -/
  exportsNodup : (((outsOf (ps ++ [T])).flatMap (·.exports)).map (·.name)).Nodup
  /-- `A` holds every function of a module whose symbol the link defines. A link that leaves out
  the functions that the entry does not reach defines no symbol for them. -/
  funs : ∀ M ∈ modulesOf [] ps ++ [topModule ps T],
      ∀ f ∈ M.asm.funs, ∀ a, linkSyms objs entry sz f.name = some a → f ∈ A.funs
  /-- `A` holds the data of every module. -/
  data : ∀ M ∈ modulesOf [] ps ++ [topModule ps T],
      ∀ d ∈ M.asm.data, d ∈ A.data
  /-- The entry symbol names `T`'s entry function. -/
  entryName : T.name T.s.fns.length = entry
  /-- `A` holds a function named by the entry symbol. -/
  entryFn : ∃ f ∈ A.funs, f.name = entry
  /-- The stack holds the linked program's bound. -/
  stack : (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).stackBytes T.frameModel ≤ sz
  /-- The objects are the assembly of `A`. -/
  objects : Asm.ObjectsOf Millipede.X64.asm A objs
  /-- The linker's run. -/
  link : Link.link (Link.Config.x64Linux entry sz) objs = .ok img
  /-- The ELF writer's run. -/
  write : x64Linux.fmt.write img = .ok bs

/-- The exported names of the link's modules, listed module by module, are distinct. -/
theorem LinkFacts.namesNodup {ps : List Part} {T : Part} {o : Compile.Options}
    {A : Asm.Prog Millipede.X64.arch} {objs : List Obj} {entry : String} {sz : Nat} {img : Image}
    {bs : List UInt8} (F : LinkFacts ps T o A objs entry sz img bs) :
    ((ps ++ [T]).flatMap fun P => P.out.exports.map (·.name)).Nodup := by
  have h := F.exportsNodup
  simpa [outsOf, List.flatMap_map, List.map_flatMap] using h

/-- The code of a module compiled on its own reserves no zero-initialised region, so `A` holds
the entry module's regions. -/
theorem LinkFacts.bss {T : Part} {A : Asm.Prog Millipede.X64.arch} : ∀ b ∈ T.asm.bss, b ∈ A.bss := by
  simp [Part.asm, renP]

end Millipede.Comp.X64
