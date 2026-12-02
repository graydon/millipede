module

public import Millipede.Link.EntryTrace
public import Millipede.Object.ModuleSound

@[expose] public section

/-!
# The link of a source program's modules

The driver optimises a source program, lowers it and splits it into modules, and the link
theorem `link_sound_compiled` holds for modules that are a split of the optimised program. This
module states the same conclusion for the source program, which is what a reader of `mp` source
modules wants.

`Mod.driverSplit` (Millipede/Top/Modules.lean) is the front half of `compileModular`: the modules it
splits a program into, after the checks that `compileModular` runs on them. `compileModular`
compiles exactly these modules, and `Mod.driverSplit_spec` shows that they are a split (`SplitOf`)
of an optimisation of the source program. `link_sound_source` feeds that split to
`link_sound_compiled` and carries its conclusion back to the source program through the optimiser's
simulation (`SoundFor.of_sim`).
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
  have hsim := Mod.optimized_sim o t p
  unfold Mod.driverSplit at h
  generalize Mod.optimized o t p = q at h hsim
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
    by_cases hck : Mod.foldCheck ⟨Flat.hoist fp, q.memBytes⟩ (Mod.combined srcs').1
        (Mod.privatize modOf top o.opt.noInline
          (Mod.withExtras [] extras ⟨Flat.hoist fp, q.memBytes⟩)).origOf = true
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
`sz`, places the data region's symbol at `D`, and the ELF writer writes the bytes `bs`. -/
structure LinkFacts (ps : List Part) (T : Part) (o : Compile.Options)
    (A : Asm.Prog Millipede.X64.arch) (objs : List Obj) (entry : String) (sz : Nat) (img : Image)
    (bs : List UInt8) (D : UInt64) : Prop where
  /-- Every module was compiled with the options `o`. -/
  options : ∀ P ∈ T :: ps, P.o = o
  /-- Each module's imports resolve to exports of the modules before it. -/
  resolves : Resolves D (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem [] ps
  /-- Each import of `T` names an export of the modules before it. -/
  topResolves : ∀ sg ∈ T.out.imports,
    ∃ e ∈ availOf D (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem [] ps, e.name = sg.name
  /-- The modules' signatures of a function agree. -/
  sigsAgree : SigsAgree (T :: ps)
  /-- The exported names are distinct. -/
  exportsNodup : (((outsOf (ps ++ [T])).flatMap (·.exports)).map (·.name)).Nodup
  /-- `A` holds every function of a module whose symbol the link defines. A link that leaves out
  the functions that the entry does not reach defines no symbol for them. -/
  funs : ∀ M ∈ modulesOf D (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem [] ps ++
      [topModule D (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem ps T],
      ∀ f ∈ M.asm.funs, ∀ a, Link.defAddr (Link.layout (Link.Config.x64Linux entry sz) objs) objs f.name = some a → f ∈ A.funs
  /-- `A` holds the data of every module. -/
  data : ∀ M ∈ modulesOf D (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem [] ps ++
      [topModule D (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem ps T],
      ∀ d ∈ M.asm.data, d ∈ A.data
  /-- `A` reserves a data region of the size the linked program needs. -/
  region : (Sel.memSym, (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem) ∈ A.bss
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
  /-- The linker places the data region's symbol at `D`. -/
  regionAt : Link.defAddr (Link.layout (Link.Config.x64Linux entry sz) objs) objs Sel.memSym = some D

/-- The link theorem from source to executable. Let `p` be a safe source program and let the modules
`ps`, followed by the module `T` that holds the entry function, be the modules that `compileModular`
splits `p` into (`Mod.driverSplit`, which `compileModular` compiles), each compiled on its own. When
they are linked into an x64 Linux ELF file with the facts `LinkFacts`, the file has the conclusion
of `compile_sound` for `p`: it loads, never gets stuck, has `p`'s trace, and keeps its stack and
each reactor step's instructions within `p`'s bounds.

The modules are a split of the optimised program (`Mod.driverSplit_spec`), so
`link_sound_compiled` gives the conclusion for that program, and the optimiser's simulation
carries it back to `p` (`SoundFor.of_sim`). The hypotheses `C`, `ht` and `htop` are those of
`link_sound_compiled`: the compiles of the modules are runs the link reads, not runs a single
`compileModular` call performs. -/
theorem link_sound_source {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {ps : List Part} {T : Part}
    {A : Asm.Prog Millipede.X64.arch} {objs : List Obj} {entry : String} {sz : Nat} {img : Image}
    {bs : List UInt8} {D : UInt64}
    (hsplit : Mod.driverSplit o modOf top extras p x64Linux = .ok (srcsOf (ps ++ [T])))
    (hs : p.Safe)
    (C : ∀ P ∈ T :: ps, P.Compiled) (ht : ∀ P ∈ ps, P.s.top = none) (htop : T.s.top.isSome = true)
    (L : LinkFacts ps T o A objs entry sz img bs D) :
    SoundFor x64Linux p bs := by
  obtain ⟨q, hq, hsp⟩ := Mod.driverSplit_spec hsplit hs
  exact SoundFor.of_sim hq (link_sound_compiled C ht htop hsp L.options L.resolves L.topResolves
    L.sigsAgree L.exportsNodup L.funs L.data L.region L.entryName L.entryFn L.stack L.objects
    L.link L.write L.regionAt)

end Millipede.Comp.X64
