module

public import Millipede.Link.LinkEntry
public import Millipede.Object.ModuleSplit
public import Millipede.Object.ModuleLink
public import Millipede.Object.PruneSel
public import Millipede.Top.Sound

@[expose] public section

/-!
# The driver's split and the linker's facts

`Mod.driverSplit` (Millipede/Top/Modules.lean) is the front half of `compileModular`: the modules
it splits a program into, after the checks that `compileModular` runs on them. `Mod.driverSplit_spec`
shows that these modules are a split (`SplitOf`) of an optimisation of the source program.
`LinkFacts` collects what the linker checks or establishes of a link of compiled modules, and
`LinkFacts.namesNodup` and `LinkFacts.bss` give the forms of two of these facts that
`link_sound_entry` takes.

Theorem map:
- `Mod.driverSplit_spec`: from `Mod.foldCheck_spec` and the optimiser's simulation.
- `LinkFacts.namesNodup`: the exported names of the link's modules are distinct.
- `LinkFacts.bss`: the entry module's code reserves no zero-initialised region.
- `LinkFacts.sound`: `link_sound_entry` with these two facts.
-/

namespace Millipede

open Millipede.Mod

/-- The modules that `Mod.driverSplit` gives for a safe program `p` are a split of a program that
the optimiser's simulation relates to `p`, namely the optimised program. The proof reads the
driver's checks with `Mod.foldCheck_spec`, and the optimised program is safe by the simulation. -/
theorem Mod.driverSplit_spec {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {t : Target} {srcs : List Src}
    (h : Mod.driverSplit o modOf top extras p t = .ok srcs) (hs : p.Safe) :
    ∃ q : Program, q.Sim t.costModel t.frameModel p ∧ Comp.X64.SplitOf q srcs := by
  have hsim := Mod.optimized_sim o t p (extras.map (·.name))
  unfold Mod.driverSplit at h
  generalize Mod.optimized o t p (extras.map (·.name)) = q at h hsim
  obtain ⟨l, hl, h⟩ := Link.bind_ok h
  unfold Compile.lowerAt at hl
  cases hm : Compile.checks q with
  | false => simp [hm] at hl; cases hl
  | true =>
    simp only [hm, Bool.true_eq_false, ↓reduceIte] at hl
    obtain ⟨fp, hfp, hl⟩ := Link.bind_ok hl
    cases hl
    obtain ⟨-, -, h⟩ := Link.bind_ok h
    obtain ⟨srcs', -, h⟩ := Link.bind_ok h
    -- the two checks of the driver; a failed one throws
    by_cases hck : Mod.foldCheck ⟨Flat.hoist fp, q.mainData⟩ (Mod.combined srcs').1
        (Mod.privatize modOf top o.opt.noInline
          (Mod.withExtras [] extras ⟨Flat.hoist fp, q.mainData⟩)).origOf = true
    · by_cases hlast : srcs'.getLast?.any (·.top.isSome) = true
      · simp only [hck, hlast, ↓reduceIte] at h
        replace h : srcs' = srcs := by
          revert h; (repeat' split) <;> simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
        subst h
        obtain ⟨ρ, cov, hR, hin, hQ⟩ := Mod.foldCheck_spec hck
        exact ⟨q, hsim, ⟨hm, Opt.Sim.safe hsim hs, ⟨fp, ρ, cov, hfp, hR, hin⟩, hQ⟩⟩
      · simp [hck, hlast, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · simp [hck, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

end Millipede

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

/-- Modules compiled one at a time, linked with the facts `LinkFacts`, give a file with the
conclusion of `compile_sound` for `p` when the entry module runs `p` in every link that places it
(`EntryPlacedSound`). This is
`link_sound_entry`,
whose distinct names and regions `LinkFacts.namesNodup` and `LinkFacts.bss` give. -/
theorem LinkFacts.sound {p : Program} {ps : List Part} {T : Part}
    {o : Compile.Options} {A : Asm.Prog Millipede.X64.arch} {objs : List Obj} {entry : String}
    {sz : Nat} {img : Image} {bs : List UInt8} (F : LinkFacts ps T o A objs entry sz img bs)
    (C : ∀ P ∈ T :: ps, P.Compiled)
    (ht : ∀ P ∈ ps, P.s.top = none) (hent : EntryPlacedSound p T (topImps ps T) entry sz) :
    SoundFor x64Linux p bs :=
  link_sound_entry C ht F.options F.resolves F.topResolves F.sigsAgree
    F.namesNodup F.funs F.data LinkFacts.bss F.entryFn F.objects F.link F.write hent

end Millipede.Comp.X64
