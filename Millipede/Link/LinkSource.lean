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

`Mod.driverSplit` is the front half of `compileModular`: the modules it splits a program into,
after the checks that `compileModular` runs on them. `compileModular_driverSplit` shows that a
successful `compileModular` run compiles exactly these modules, and `Mod.driverSplit_spec` shows
that they are a split (`SplitOf`) of an optimisation of the source program. `link_sound_source`
feeds that split to `link_sound_compiled` and carries its conclusion back to the source program
through the optimiser's simulation (`SoundFor.of_sim`).
-/

namespace Millipede

open Millipede.Mod

/-- The modules that `compileModular` splits program `p` into for target `t`: it optimises `p`,
lowers it, adds the functions `extras`, gives each module private copies of the functions of other
modules that it calls, splits the program with `modOf` and `top`, and refuses the split unless the
linearized program renumbers into the program the modules make together and the last module holds
the entry function. -/
def Mod.driverSplit (o : Compile.Options) (modOf : String → String) (top : String)
    (extras : FnTable) (p : Program) (t : Target) : Except String (List Src) := do
  let q := Mod.optimized o t p
  let l ← Compile.lowerAt q
  let cp := Mod.privatize modOf top o.opt.noInline (Mod.withExtras [] extras l)
  let srcs ← Mod.split (cp.modOf modOf) top "program" ⟨"", "", [], []⟩ q.memForm cp.lowered
  unless Mod.foldCheck l (Mod.combined srcs).1 cp.origOf do
    throw "modules: the modules' functions do not renumber the program's"
  unless srcs.getLast?.any (·.top.isSome) do
    throw "modules: the last module does not hold the entry function"
  pure srcs

/-- A successful `compileModular` run compiles and links the modules that `Mod.driverSplit` gives
for the same arguments. The proof follows the driver's steps one bind at a time. -/
theorem compileModular_driverSplit {o : Compile.Options} {modOf : String → String}
    {top : String} {extras : FnTable} {p : Program} {t : Target} {b : ByteArray}
    (h : compileModular o modOf top extras p t = .ok b) :
    ∃ T srcs outs bs, Tgt.of? t o = some T ∧ Mod.driverSplit o modOf top extras p t = .ok srcs ∧
      Mod.compileAll T o srcs = .ok outs ∧ Mod.link T outs = .ok bs ∧ b = ⟨bs.toArray⟩ := by
  unfold compileModular at h
  cases hT : Tgt.of? t o with
  | none => rw [hT] at h; cases h
  | some T =>
    rw [hT] at h
    simp only at h
    obtain ⟨l, hl, h⟩ := Link.bind_ok h
    obtain ⟨srcs, hs, h⟩ := Link.bind_ok h
    split at h
    · rename_i hck
      split at h
      · rename_i hlast
        obtain ⟨outs, ho, h⟩ := Link.bind_ok h
        obtain ⟨bs, hb, h⟩ := Link.bind_ok h
        cases h
        refine ⟨T, srcs, outs, bs, rfl, ?_, ho, hb, rfl⟩
        simp only [Mod.driverSplit, hl, bind, Except.bind, hs, hck, hlast]
        rfl
      · cases h
    · cases h

/-- The modules that `Mod.driverSplit` gives for a safe program `p` are a split of a program that
the optimiser's simulation relates to `p`, namely the optimised program. The proof reads the
driver's checks with `Mod.foldCheck_spec`, and the optimised program is safe by the simulation. -/
theorem Mod.driverSplit_spec {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {t : Target} {srcs : List Src}
    (h : Mod.driverSplit o modOf top extras p t = .ok srcs) (hs : p.Safe) :
    ∃ q : Program, q.Sim t.κ t.φ p ∧ Comp.X64.SplitOf q srcs := by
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
    obtain ⟨srcs', -, h⟩ := Link.bind_ok h
    -- the two checks of the driver; a failed one throws
    by_cases hck : Mod.foldCheck ⟨Flat.hoist fp, q.memBytes⟩ (Mod.combined srcs').1
        (Mod.privatize modOf top o.opt.noInline
          (Mod.withExtras [] extras ⟨Flat.hoist fp, q.memBytes⟩)).origOf = true
    · by_cases hlast : srcs'.getLast?.any (·.top.isSome) = true
      · simp only [hck, hlast, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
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
  topResolves : ∀ sg ∈ T.out.imports, ∃ e ∈ availOf [] ps, e.name = sg.name
  /-- The modules' signatures of a function agree. -/
  sigsAgree : SigsAgree (T :: ps)
  /-- The exported names are distinct. -/
  exportsNodup : (((outsOf (ps ++ [T])).flatMap (·.exports)).map (·.name)).Nodup
  /-- `A` holds the code of every module. -/
  funs : ∀ M ∈ modulesOf [] ps ++
      [topModule ps T (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem],
      ∀ f ∈ M.asm.funs, f ∈ A.funs
  /-- `A` holds the data of every module. -/
  data : ∀ M ∈ modulesOf [] ps ++
      [topModule ps T (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem],
      ∀ d ∈ M.asm.data, d ∈ A.data
  /-- `A` reserves a data region of the size the linked program needs. -/
  region : (Sel.memSym, (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem) ∈ A.bss
  /-- The entry symbol names `T`'s entry function. -/
  entryName : T.name T.s.fns.length = entry
  /-- `T`'s code holds a function named by the entry symbol. -/
  entryFn : ∃ f ∈ T.asm.funs, f.name = entry
  /-- The stack holds the linked program's bound. -/
  stack : (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).stackBytes T.φ ≤ sz
  /-- The objects are the assembly of `A`. -/
  objects : Asm.ObjectsOf Millipede.X64.asm A objs
  /-- The linker's run. -/
  link : Link.link (Link.Config.x64Linux entry sz) objs = .ok img
  /-- The ELF writer's run. -/
  write : x64Linux.fmt.write img = .ok bs

/-- The link theorem from source to executable. Let `p` be a safe source program and let the
modules `ps`, followed by the module `T` that holds the entry function, be the modules that
`compileModular` splits `p` into (`Mod.driverSplit`, which a successful `compileModular` run
compiles by `compileModular_driverSplit`), each compiled on its own. When they are linked into an
x64 Linux ELF file with the facts `LinkFacts` and every open call of an export returns (`hret`),
the file has the conclusion of `compile_sound` for `p`: it loads, never gets stuck, has `p`'s
trace, and keeps its stack and each reactor step's instructions within `p`'s bounds.

The modules are a split of the optimised program (`Mod.driverSplit_spec`), so
`link_sound_compiled` gives the conclusion for that program, and the optimiser's simulation
carries it back to `p` (`SoundFor.of_sim`). The hypotheses `C`, `ht`, `htop` and `hret` are those
of `link_sound_compiled`: the compiles of the modules are runs the link reads, not runs a single
`compileModular` call performs, and `hret` is an assumption about the modules' code. -/
theorem link_sound_source {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {ps : List Part} {T : Part}
    {A : Asm.Prog Millipede.X64.arch} {objs : List Obj} {entry : String} {sz : Nat} {img : Image}
    {bs : List UInt8}
    (hsplit : Mod.driverSplit o modOf top extras p x64Linux = .ok (srcsOf (ps ++ [T])))
    (hs : p.Safe)
    (C : ∀ P ∈ T :: ps, P.Compiled) (ht : ∀ P ∈ ps, P.s.top = none) (htop : T.s.top.isSome = true)
    (L : LinkFacts ps T o A objs entry sz img bs)
    (hret : ∀ P ∈ ps, ∀ imps, P.Returns imps) :
    SoundFor x64Linux p bs := by
  obtain ⟨q, hq, hsp⟩ := Mod.driverSplit_spec hsplit hs
  exact SoundFor.of_sim hq (link_sound_compiled C ht htop hsp L.options L.resolves L.topResolves
    L.sigsAgree L.exportsNodup L.funs L.data L.region L.entryName L.entryFn L.stack L.objects
    L.link L.write hret)

end Millipede.Comp.X64
