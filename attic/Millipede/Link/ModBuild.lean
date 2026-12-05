module

public import Millipede.Link.LinkImage
public import Millipede.Link.Headline

@[expose] public section

/-!
# The link of modules that `Mod.build` compiled one at a time

Each module of a link is compiled alone by `Mod.build`, from its own functions, the interface
definitions of its imports and, for the last module, the root program. This file states the link
theorem over those compiles, with the root module's own source in place of a program that the
compiler splits.

Theorem map:
- `driverSplit_lastTop`: the last unit of a split holds the entry function, by the split's check.
- `Mod.front_root`: the front of a module with a root program splits that program, with the
  interface definitions as added functions, and returns the unit that holds the entry function.
- `FnTable.get?_append_apart`: a table of own functions and interface definitions finds each
  interface definition by its name when no own function has that name, so the root program calls
  coherently with its interface definitions alone (`Exp.coh_sub`).
- `link_sound_build`: a root module that `Mod.front` compiled, linked after modules whose
  imports resolve (`SrcLink`), gives bytes sound for its root program. It is `linkModulesWith` with
  the root module's split as the split it takes, from `Mod.front_root`.
- `buildParts`: a module that `Mod.compile` accepts is a compiled part, by
  `Part.compiled_of_compile`.
- `Part.Compiled.recordDecls`: a compiled part stays compiled when `Mod.build` records the module's
  declarations in its output.
- `linkInOrder_of_linkImage`: `Mod.linkImage` of modules that import only from modules before them
  is `Mod.linkInOrder`, and `ModulesBuilt.importsBefore` gives that order for modules that
  `Mod.build` compiled.
- `buildLink`: the link of compiled parts has the linker's facts, from `linkInOrder_of_linkImage`
  and `LinkFacts.of_linkInOrder`.
- `PartBuilt.exports`, `PartBuilt.imports`: the front's checks of its unit's names, read off a
  built part.
- `PartBuilt.lib`, `PartBuilt.apart`: a module that exports holds no root program, and no own
  function has an interface definition's name, by the front's checks.
- `buildResolves`: each import of a link of built modules resolves to an earlier module's export
  whose source is the exporter's function that refines the importer's interface definition
  (`ImpLink.Ok`), from the link's map of exported names, `availOf_take`, `LinkSrc.resolves`,
  `LinkWords`, the build's check of each import's block and the lemmas above.
- `buildSrcLink`: the link's checks give every field of `SrcLink`, the resolution of each import by
  `buildResolves`.
- `modules_sound_words`: modules compiled by `Mod.build` whose exports are word-only give bytes
  sound for the root program, from `link_sound_build`, `buildParts`, `buildLink`, `buildSrcLink`
  and the link's check that one module holds the entry function (`hasMain_init`).
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- The last unit of a split that `Mod.driverSplit` gives holds the entry function, which the
driver checks. -/
theorem driverSplit_lastTop {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {t : Target} {srcs : List Mod.Src}
    (h : Mod.driverSplit o modOf top extras p t = .ok srcs) :
    ∃ s, srcs.getLast? = some s ∧ s.top.isSome = true := by
  unfold Mod.driverSplit at h
  obtain ⟨l, -, h⟩ := Link.bind_ok h
  obtain ⟨-, -, h⟩ := Link.bind_ok h
  obtain ⟨srcs', -, h⟩ := Link.bind_ok h
  obtain ⟨-, hb, -, -, rfl⟩ := unless4_ok h
  cases hl : srcs'.getLast? with
  | none => simp [hl] at hb
  | some s => exact ⟨s, rfl, by simpa [hl] using hb⟩

/-- `driverSplit_lastTop` for `Mod.driverSplitRef`. -/
theorem driverSplitRef_lastTop {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {refs : List RefDef} {p : Program} {t : Target} {srcs : List Mod.Src}
    (h : Mod.driverSplitRef o modOf top extras refs p t = .ok srcs) :
    ∃ s, srcs.getLast? = some s ∧ s.top.isSome = true := by
  unfold Mod.driverSplitRef at h
  obtain ⟨l, -, h⟩ := Link.bind_ok h
  obtain ⟨-, -, h⟩ := Link.bind_ok h
  obtain ⟨srcs', -, h⟩ := Link.bind_ok h
  obtain ⟨-, hb, -, -, rfl⟩ := unless4_ok h
  cases hl : srcs'.getLast? with
  | none => simp [hl] at hb
  | some s => exact ⟨s, rfl, by simpa [hl] using hb⟩

/-- The front of a module with root program `p` splits `p`, with the module's interface definitions
as the added functions, and returns the last unit of the split, which holds the entry function. -/
theorem Mod.front_root {o : Compile.Options} {m : ModSrc} {p : Program} {s : Mod.Src}
    (h : Mod.front o m = .ok s) (hr : m.root = some p) (hi : ∀ f ∈ m.imports, m.refOf f.name = none) :
    ∃ srcs, Mod.driverSplit (Mod.frontOptions o m) m.modOf m.name m.imports p x64Linux = .ok srcs ∧ s ∈ srcs ∧
      s.top.isSome = true := by
  have hx : ∀ n ∈ m.exports, m.refOf n = none := by
    simp [Mod.front_root_exports h (by simp [hr])]
  obtain ⟨srcs, hd, hl, -⟩ := Mod.front_ok_words h hx hi fun n hn => by
    simp [Mod.front_root_exports h (by simp [hr])] at hn
  obtain ⟨hs, hl⟩ := hl (by simp [hr])
  simp only [ModSrc.extras, ModSrc.top, ModSrc.program, hr, Option.getD_some] at hd
  obtain ⟨s', hs', ht⟩ := driverSplit_lastTop hd
  rw [hl] at hs'
  cases hs'
  exact ⟨srcs, hd, hs, ht⟩

/-- The front of a module with a root program returns a unit that holds the entry function. -/
theorem Mod.front_root_top {o : Compile.Options} {m : ModSrc} {p : Program} {s : Mod.Src}
    (h : Mod.front o m = .ok s) (hr : m.root = some p) : s.top.isSome = true := by
  obtain ⟨srcs, hd, hl, -⟩ := Mod.front_ok h
  obtain ⟨-, hl⟩ := hl (by simp [hr])
  obtain ⟨s', hs', ht⟩ := driverSplitRef_lastTop hd
  rw [hl] at hs'
  cases hs'
  exact ht

/-- The table `A ++ B` finds each name of `B` in `B`, when no function of `A` has the name of a
function of `B`. -/
theorem FnTable.get?_append_apart {A B : FnTable} (hd : ∀ f ∈ B, A.get? f.name = none) :
    ∀ n g, B.get? n = some g → (A ++ B).get? n = some g := fun n g hg => by
  have h0 : A.get? n = none := FnTable.get?_name hg ▸ hd g (List.mem_of_find?_eq_some hg)
  simp only [FnTable.get?, List.find?_append] at h0 hg ⊢
  simp [h0, hg]

/-- A root module that `Mod.front` compiled into the unit of part `T`, linked after the modules
`ps` with the linker's facts `LinkFacts`, gives bytes sound for its root program `p` when `p` is
safe, calls each interface definition with its body (`Program.Coh`), every module is compiled
(`Part.Compiled`), no module before it holds an entry function, and every import resolves to an
earlier module's export whose module was given, under the export's name, the importer's interface
definition of the import's name (`SrcLink`, with the root module's added functions its interface
definitions). The front split `p` with those interface definitions as added functions, so this is
`linkModulesWith` with that split (`Mod.front_root`). -/
theorem link_sound_build {o : Compile.Options} {m : ModSrc} {p : Program}
    {extrasOf : Nat → FnTable} {ps : List Part} {T : Part}
    {A : Asm.Prog Millipede.X64.arch} {objs : List Obj} {entry : String} {sz : Nat} {img : Image}
    {bs : List UInt8}
    (hf : Mod.front o m = .ok T.s) (hroot : m.root = some p) (hi : ∀ f ∈ m.imports, m.refOf f.name = none)
    (hs : p.Safe) (hcoh : p.Coh m.imports)
    (C : ∀ P ∈ T :: ps, P.Compiled) (ht : ∀ P ∈ ps, P.s.top = none)
    (hsrc : SrcLink (linkMods (ps ++ [T])) extrasOf) (hext : extrasOf ps.length = m.imports)
    (L : LinkFacts ps T o A objs entry sz img bs) :
    SoundFor x64Linux p bs := by
  obtain ⟨srcs, hd, hmem, htop⟩ := Mod.front_root hf hroot hi
  -- the split's units as parts, with `T` as the root module's unit
  have hsrcs : srcsOf (srcs.map fun s => { T with s }) = srcs := by simp [srcsOf, List.map_map, Function.comp_def]
  have hT : T ∈ srcs.map fun s => { T with s } := List.mem_map.2 ⟨T.s, hmem, by cases T; rfl⟩
  rw [← hsrcs, ← hext] at hd
  exact linkModulesWith _ o m.modOf m.name extrasOf p _ ps T A objs entry sz img bs hd hT hs
    (hext ▸ hcoh) C ht htop hsrc L


/-! ## The link of modules that `Mod.build` compiled, from open statements -/

/-- A module that `Mod.compile` accepts is a compiled part (`Part.Compiled`) with the compile's
options, unit and output: the compile's checks give the facts the link theorems take of a
module. -/
def BuildParts.Statement : Prop :=
  ∀ (o : Compile.Options) (s : Mod.Src) (sigs : String → Option Mod.Sig) (out : Mod.Out),
    Mod.compile (Mod.x64Tgt o) o s sigs = .ok out →
    (s.top = none → ∀ sg ∈ out.exports, sg.conv.Words) →
    ∃ P : Part, P.o = o ∧ P.s = s ∧ P.out = out ∧ P.Compiled ∧
      P.ar = fun j => min 6 (s.words.getD j 0 - Flat.FR)

/-- A module that `Mod.compile` accepts is a compiled part: the part that `Part.ofCompile` reads
off the compile, by `Part.compiled_of_compile`. -/
theorem buildParts : BuildParts.Statement := fun o s _ out h hw =>
  ⟨Part.ofCompile o s out, rfl, rfl, rfl, (Part.compiled_of_compile h).toCompiled hw, rfl⟩

/-- Each module of `ms` imports only signatures that a module before it exports. -/
def ImportsBefore (ms : List Mod.Out) : Prop :=
  ∀ (i : Nat) (m : Mod.Out), ms[i]? = some m → ∀ sg ∈ m.imports,
    ∃ (j : Nat) (m' : Mod.Out), j < i ∧ ms[j]? = some m' ∧ sg ∈ m'.exports

/-- `Mod.linkImage` links modules that each import only from modules before them in the order
given, so it returns the image of `Mod.linkInOrder`. Its checks make the exported names distinct,
so the owner of each imported name is the module before that exports it, and the order check
passes. -/
theorem linkInOrder_of_linkImage {Tg : Mod.Tgt} {ms : List Mod.Out} {img : Image}
    (hb : ImportsBefore ms) (h : Mod.linkImage Tg ms = .ok img) : Mod.linkInOrder Tg ms = .ok img := by
  unfold Mod.linkImage at h
  split at h
  · exact h
  rename_i hin
  obtain ⟨u, hc, -⟩ := Link.bind_ok h
  have hn := (Mod.linkChecks_ok hc).2.1
  -- every import's owner is the module before that exports it
  refine absurd ?_ hin
  simp only [Mod.inOrder, List.all_eq_true]
  intro x hx sg hsg
  obtain ⟨j, m', hj, hm', hmem⟩ := hb x.2 x.1 (List.mem_zipIdx_iff_getElem?.1 hx) sg hsg
  simp only [Mod.ownerIn, Mod.mapOfList_get hn (Mod.mem_expList hm' hmem)]
  simpa using hj

/-- The compiled parts `ps` followed by the part `T` that alone holds the entry function, each
importing only from parts before it, linked by `Mod.linkImage` and written as an ELF file, have the
linker's facts (`LinkFacts`): the link's checks give them. -/
def BuildLink.Statement : Prop :=
  ∀ (o : Compile.Options) (ps : List Part) (T : Part) (img : Image) (bs : List UInt8),
    (∀ P ∈ T :: ps, P.o = o ∧ P.Compiled) → T.s.top.isSome = true → (∀ P ∈ ps, P.s.top = none) →
    ImportsBefore (outsOf (ps ++ [T])) →
    Mod.linkImage (Mod.x64Tgt o) (outsOf (ps ++ [T])) = .ok img → x64Linux.fmt.write img = .ok bs →
    ∃ (A : Asm.Prog Millipede.X64.arch) (objs : List Obj) (entry : String) (sz : Nat),
      LinkFacts ps T o A objs entry sz img bs

/-- Compiled parts that import only from parts before them and that `Mod.linkImage` links have the
linker's facts: the link is `Mod.linkInOrder` (`linkInOrder_of_linkImage`), whose checks give the
facts (`LinkFacts.of_linkInOrder`). -/
theorem buildLink : BuildLink.Statement := by
  intro o ps T img bs C htop ht hb hli hw
  obtain ⟨objs, sz, L⟩ := LinkFacts.of_linkInOrder (fun P hP => (C P hP).2.toI) ht htop
    (linkInOrder_of_linkImage hb hli) hw
  exact ⟨_, objs, entrySym, sz, L⟩

/-- Modules that `Mod.build` compiled, each against the signatures of the modules before it, import
only from the modules before them: the compile finds each imported signature among those
signatures (`importSigs_get`), which are exports of the earlier modules. -/
theorem _root_.Millipede.ModulesBuilt.importsBefore {o : Compile.Options} {ms : List ModSrc} {outs : List Mod.Out}
    (hb : ModulesBuilt o ms outs) : ImportsBefore outs := by
  intro i m hm sg hsg
  have hi : i < ms.length := hb.length ▸ (List.getElem?_eq_some_iff.1 hm).1
  obtain ⟨s, out₀, -, hc, rfl⟩ := Mod.build_ok (hb.noC _ (List.getElem_mem hi))
    (hb.built i ms[i] m (by simp) hm)
  obtain ⟨imps, _, hI, -, himp, -⟩ := Mod.compile_ok hc
  obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 hsg
  change out₀.imports[g]? = some sg at hg
  rw [himp] at hg
  obtain ⟨n, -, hn⟩ := Mod.importSigs_get hI hg
  -- the signature is an export of a module before `i`
  obtain ⟨m', hm', hsg'⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some hn)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm'
  simp only [List.length_take] at hj
  exact ⟨j, _, by omega, by simp, hsg'⟩

/-- The functions that the modules export cross a module boundary as words (proof-only evidence):
each exported function has no reference view, takes at most six parameters and returns a result
of a canonical type in words, and keeps every parameter in a frame slot, and no module records a
reference view of one of its interface definitions. -/
structure LinkWords (ms : List ModSrc) : Prop where
  /-- each exported function has no reference view, takes at most six parameters and returns a
  canonical result in words -/
  exports : ∀ m ∈ ms, ∀ g : FnDef, g.name ∈ m.exports → m.own.get? g.name = some g →
    m.refOf g.name = none ∧ g.params.length ≤ 6 ∧ g.body.wordRet = true ∧ Data.Canonical g.ret.carrier
  /-- each exported function keeps every parameter in a frame slot, so its callers pass words -/
  slots : ∀ m ∈ ms, ∀ g : FnDef, g.name ∈ m.exports → m.own.get? g.name = some g →
    ∀ j, j < g.params.length → g.body.wordParam j = true
  /-- no interface definition has a reference view -/
  imports : ∀ m ∈ ms, ∀ f ∈ m.imports, m.refOf f.name = none
  /-- no exported name has a reference view -/
  noRefs : ∀ m ∈ ms, ∀ n ∈ m.exports, m.refOf n = none

/-- Under `LinkWords`, the convention a module records for one of its exports takes only words. -/
theorem LinkWords.convWords {ms : List ModSrc} (hw : LinkWords ms) {m : ModSrc} (hm : m ∈ ms)
    {n : String} {c : SigConv} (hn : n ∈ m.exports) (hc : m.convOf n = some c) : c.Words := by
  simp only [ModSrc.convOf, hw.noRefs m hm n hn] at hc
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 hc
  have hgn : g.name = n := FnTable.get?_name hg
  obtain ⟨-, -, hret, -⟩ := hw.exports m hm g (by rw [hgn]; exact hn) (by rw [hgn]; exact hg)
  exact FnDef.conv_words (hw.slots m hm g (by rw [hgn]; exact hn) (by rw [hgn]; exact hg)) hret

/-- A unit that records the conventions of module `m` records for each name a convention that takes
only words, when every convention `m` records for one of its exports does, because `m` records
conventions only for its exports and the default convention takes only words. -/
theorem ModSrc.convOf_words {m : ModSrc} {s : Mod.Src} (hs : s.convs = m.convs) (n : String)
    (h : ∀ c, n ∈ m.exports → m.convOf n = some c → c.Words) : (s.convOf n).Words := by
  unfold Mod.Src.convOf; rw [hs]
  cases hf : m.convs.find? (·.1 == n) with
  | none => exact SigConv.words_default
  | some p =>
    have hn : p.1 = n := by simpa using List.find?_some hf
    obtain ⟨n', hn', hp⟩ := List.mem_filterMap.1 (List.mem_of_find?_eq_some hf)
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hp
    simp only at hn; subst hn
    simpa using h c hn' hc

/-- Under `LinkWords`, every signature of a library module's compile records a convention that takes
only words: the front records the module's conventions in the unit, and the compile records for each
function the unit's convention of its name (`Mod.expsOf_conv`). -/
theorem LinkWords.compile_words {o : Compile.Options} {ms : List ModSrc} (hw : LinkWords ms)
    {m : ModSrc} (hm : m ∈ ms) (hlib : m.root = none) {s : Mod.Src}
    {sigs : String → Option Mod.Sig} {out : Mod.Out} (hf : Mod.front o m = .ok s)
    (hc : Mod.compile (Mod.x64Tgt o) o s sigs = .ok out) : ∀ sg ∈ out.exports, sg.conv.Words := by
  obtain ⟨_, _, _, _, _, hex, _⟩ := Mod.compile_ok hc
  obtain ⟨_, _, _, hlibs⟩ := Mod.front_ok hf
  obtain ⟨s₀, -, -, rfl⟩ := hlibs hlib
  intro sg hsg
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hsg
  rw [hex] at hj
  rw [Mod.expsOf_conv hj]
  exact ModSrc.convOf_words rfl _ fun c hn hc => hw.convWords hm hn hc

/-- The part `P` is the compile that `Mod.build` made of module `m` under options `o` against the
imported signatures `sigs` (proof-only evidence). Its unit is a unit of the front's split. The
front returns that unit, with the module's conventions recorded in it for a library module, and
the compile of the front's unit gave the part's output with the module's declarations recorded. -/
structure PartBuilt (o : Compile.Options) (m : ModSrc) (sigs : String → Option Mod.Sig) (P : Part) :
    Prop where
  /-- the part was compiled under `o` -/
  opts : P.o = o
  /-- the part is compiled -/
  compiled : P.Compiled
  /-- each function takes its argument words past the fixed ones, at most six -/
  ar : P.ar = fun j => min 6 (P.s.words.getD j 0 - Flat.FR)
  /-- the part's unit is a unit of the front's split -/
  unit : ∃ srcs, Mod.driverSplit (Mod.frontOptions o m) m.modOf m.top m.extras m.program x64Linux =
    .ok srcs ∧ P.s ∈ srcs
  /-- the front returns the part's unit up to its conventions, and the unit itself for the root
  module, and the compile of what it returns gave the part's output -/
  front : ∃ s, Mod.front o m = .ok s ∧ P.s = { s with convs := P.s.convs } ∧
    (m.root.isSome = true → s = P.s) ∧ ∃ out₀, Mod.compile (Mod.x64Tgt o) o s sigs = .ok out₀ ∧
      P.out = out₀.recordDecls m.decls
  /-- the block that a call of each import pushes fits in its signature's stack, which the build
  checks -/
  blocksFit : m.ImportBlocksFit sigs
  /-- each imported signature is the one `sigs` gives under its name -/
  sigs : ∀ sg ∈ P.out.imports, sigs sg.name = some sg

/-- The parts `parts` are the compiles that `Mod.build` made of the modules `ms` under options
`o`, in order, each against the signatures that the parts before it export (proof-only
evidence). -/
structure PartsBuilt (o : Compile.Options) (ms : List ModSrc) (parts : List Part) : Prop where
  /-- one part per module -/
  length : parts.length = ms.length
  /-- part `i` is module `i`'s build -/
  part : ∀ (i : Nat) (m : ModSrc) (P : Part), ms[i]? = some m → parts[i]? = some P →
    PartBuilt o m (Mod.sigsOf ((outsOf parts).take i)) P

/-- The front's unit of a module without a root program holds, among the signatures the module
exports, one of the name of each of its exports, because the front checks that each export is a
function of the unit and a compiled module exports every function of its unit under its name. -/
theorem PartBuilt.exports {o : Compile.Options} {m : ModSrc} {sigs : String → Option Mod.Sig} {P : Part}
    (B : PartBuilt o m sigs P) (hr : m.root = none) {n : String} (hn : n ∈ m.exports) :
    ∃ sg ∈ P.out.exports, sg.name = n := by
  obtain ⟨s, hf, hs, -⟩ := B.front
  obtain ⟨fn, hfn, rfl⟩ := (Mod.front_names hf).2.2.2 hr n hn
  have hmem : fn.name ∈ P.out.exports.map (·.name) := by
    rw [Part.outs_names B.compiled.toI, hs]
    exact List.mem_map.2 ⟨Lin.linFn fn, List.mem_append_left _ (List.mem_map_of_mem hfn), rfl⟩
  simpa using hmem

/-- Each name that the front's unit of a module imports names one of the module's interface
definitions, which the front checks. -/
theorem PartBuilt.imports {o : Compile.Options} {m : ModSrc} {sigs : String → Option Mod.Sig} {P : Part}
    (B : PartBuilt o m sigs P) {sg : Mod.Sig} (hsg : sg ∈ P.out.imports) :
    ∃ f, m.imports.get? sg.name = some f := by
  obtain ⟨s, hf, hs, -⟩ := B.front
  have hn : sg.name ∈ P.s.imports := B.compiled.run.names ▸ List.mem_map_of_mem hsg
  rw [hs] at hn
  exact (Mod.front_names hf).2.2.1 _ hn

/-- A module that `Mod.build` compiled and that exports a function holds no root program, because
the front refuses a module with a root program that exports. -/
theorem PartBuilt.lib {o : Compile.Options} {m : ModSrc} {sigs : String → Option Mod.Sig} {P : Part}
    (B : PartBuilt o m sigs P) {n : String} (hn : n ∈ m.exports) : m.root = none := by
  obtain ⟨s, hf, -⟩ := B.front
  cases hr : m.root with
  | none => rfl
  | some _ => simp [Mod.front_root_exports hf (by simp [hr])] at hn

/-- No own function of a module that `Mod.build` compiled has the name of one of its interface
definitions, which the front checks. -/
theorem PartBuilt.apart {o : Compile.Options} {m : ModSrc} {sigs : String → Option Mod.Sig} {P : Part}
    (B : PartBuilt o m sigs P) : ∀ f ∈ m.imports, m.own.get? f.name = none := by
  obtain ⟨s, hf, -⟩ := B.front
  exact (Mod.front_names hf).2.1

/-- In a link of modules that `Mod.build` compiled, whose sources fit together with word-only
exports, which `Mod.linkInOrder` links and whose imports each name an export of an earlier module,
every import of a module resolves to an earlier module's export with a source (`ImpLink.Ok`), where
module `i` was given the added functions that its front adds (`ModSrc.extras`).

The import's contract is the export that the link's map of exported names gives, of module `i`
(`availOf_take`, `mapOfList_get`). The importer's front checks that the import names an interface
definition `f`, which an own function `g` of an earlier module that exports its name refines
(`LinkSrc.resolves`); that module's front checks that it exports `g` under its name, so the map's
distinct names make it module `i`. Module `i` exports, so it has no root program, and `g` is one of
its added functions; the export's source is `g` under the word convention. The importer's build
checks that the block of a call of `f` fits in the stack the signature records. -/
theorem buildResolves {o : Compile.Options} {ms : List ModSrc} {parts : List Part} {img : Image}
    (B : PartsBuilt o ms parts) (hs : LinkSrc ms) (hw : LinkWords ms)
    (hli : Mod.linkInOrder (Mod.x64Tgt o) (outsOf parts) = .ok img)
    (hav : ∀ (m : Nat) (P : Part), parts[m]? = some P → ∀ sg ∈ P.out.imports,
      ∃ e ∈ availOf [] (parts.take m), e.name = sg.name)
    {m : Nat} {P : Part} {imps : List Export} (hm : (linkMods parts)[m]? = some (P, imps))
    {g : Nat} {e : Export} {sg : Mod.Sig} (hg : imps[g]? = some e) (hsg : P.out.imports[g]? = some sg) :
    ∃ l : ImpLink, l.Ok (linkMods parts) (fun i => ((ms[i]?).map ModSrc.extras).getD []) m P.k sg e := by
  obtain ⟨-, hnd, himp, -⟩ := linkInOrder_run hli
  -- the importing module's part and build
  rw [linkMods_get] at hm
  obtain ⟨P0, hP, hPeq⟩ := Option.map_eq_some_iff.1 hm
  simp only [Prod.mk.injEq] at hPeq
  obtain ⟨rfl, rfl⟩ := hPeq
  have hml : m < ms.length := B.length ▸ (List.getElem?_eq_some_iff.1 hP).1
  have Bm := B.part m ms[m] P0 (by simp) hP
  have hsgm : sg ∈ P0.out.imports := List.mem_of_getElem? hsg
  -- the import resolves to export `j` of module `i`, whose signature the link's map gives
  obtain ⟨hemem, hename⟩ := resolve_mem (hav m P0 hP sg hsgm)
  simp only [List.getElem?_map, hsg, Option.map_some, Option.some.injEq] at hg
  subst hg
  obtain ⟨i, Q, j, fn, hlt, hQ, hfn, -, hexp⟩ := availOf_take m _ hemem
  have hil : i < ms.length := by omega
  have Bi := B.part i ms[i] Q (by simp) hQ
  have CQ := Bi.compiled
  obtain ⟨sg', hsg'⟩ : ∃ sg', Q.out.exports[j]? = some sg' := by
    refine ⟨_, List.getElem?_eq_getElem ?_⟩
    have L := (PassFacts.of CQ.run.passes).lengths
    have := congrArg List.length (Part.outs_names CQ.toI)
    simp only [List.length_map] at this
    have := (List.getElem?_eq_some_iff.1 hfn).1
    omega
  have hname' : sg'.name = sg.name := by rw [← Part.name_eq hsg', ← hename, hexp]; rfl
  have hout : ∀ {k : Nat} {R : Part}, parts[k]? = some R → (outsOf parts)[k]? = some R.out := fun h => by
    simp [outsOf, h]
  obtain ⟨i0, hi0, -, -⟩ := himp P0.out (List.mem_map_of_mem (List.mem_of_getElem? hP)) sg hsgm
  have hmap := Mod.mapOfList_get hnd (Mod.mem_expList (hout hQ) (List.mem_of_getElem? hsg'))
  rw [hname', hi0] at hmap
  simp only [Option.some.injEq, Prod.mk.injEq] at hmap
  obtain ⟨h1, h2⟩ := hmap
  subst i0 sg'
  -- the importer's interface definition `f` of the import's name
  obtain ⟨f, hf⟩ := Bm.imports hsgm
  have hfmem : f ∈ ms[m].imports := List.mem_of_find?_eq_some hf
  have hfname : f.name = sg.name := FnTable.get?_name hf
  -- `f` is refined by an own function `fg` of an exporting module, which has no root program
  obtain ⟨i', mi', fg, -, hmi', hexpo, hown, R⟩ := hs.resolves m ms[m] f (by simp) hfmem
  obtain ⟨Q', hQ'⟩ : ∃ Q', parts[i']? = some Q' :=
    ⟨_, List.getElem?_eq_getElem (by rw [B.length]; exact (List.getElem?_eq_some_iff.1 hmi').1)⟩
  have Bi' := B.part i' mi' Q' hmi' hQ'
  obtain ⟨sgq, hsgq, hsgqn⟩ := Bi'.exports (Bi'.lib hexpo) hexpo
  have hmap' := Mod.mapOfList_get hnd (Mod.mem_expList (hout hQ') hsgq)
  rw [hsgqn, hfname, hi0] at hmap'
  simp only [Option.some.injEq, Prod.mk.injEq] at hmap'
  obtain ⟨h3, -⟩ := hmap'
  subst i'
  have hmi := hmi'
  simp only [List.getElem?_eq_getElem hil, Option.some.injEq] at hmi
  subst hmi
  have hlib : ms[i].root = none := Bi.lib hexpo
  have hgname : fg.name = f.name := R.name
  have hown' : ms[i].own.get? fg.name = some fg := hgname ▸ hown
  have hxget : ms[i].extras.get? fg.name = some fg := by
    simp [ModSrc.extras, hlib, FnTable.get?, List.find?_append,
      show ms[i].own.find? (·.name == fg.name) = some fg from hown']
  have hfext : FnTable.get? (((ms[m]?).map ModSrc.extras).getD []) sg.name = some f := by
    have hm' : ms[m]? = some ms[m] := by simp
    rw [hm']
    simp only [Option.map_some, Option.getD_some, ModSrc.extras]
    split
    · exact hf
    · exact FnTable.get?_append_apart Bm.apart _ _ hf
  -- the exported function is word-only: its words, its result and its slots
  obtain ⟨hnoref, hsix, hret, hcanon⟩ := hw.exports ms[i] (List.getElem_mem hil) fg (hgname ▸ hexpo) hown'
  have hslots : ∀ k, k < fg.params.length → fg.body.wordParam k = true :=
    hw.slots ms[i] (List.getElem_mem hil) fg (hgname ▸ hexpo) hown'
  -- the export's site in module `i`'s split
  obtain ⟨srcs, hsplit, hQs⟩ := Bi.unit
  let src : ExportSrc := { fn := fg, kinds := wordKinds fg.params, requires := fun _ => True }
  -- module `i`'s compile options, split inputs and split, with `Q` for every unit
  let x : ExportSite := ⟨Mod.frontOptions o ms[i], ms[i].modOf, ms[i].top, ms[i].extras, ms[i].program,
    srcs.map fun s => { Q with s }, Q, j, sg⟩
  have ok : x.Ok P0.k src sg.entry :=
    { split := by simpa [x, List.map_map, Function.comp_def] using hsplit
      mem := List.mem_map.2 ⟨Q.s, hQs, by cases Q; rfl⟩
      run := CQ.run
      slot := by show Compile.x64K Q.o = Compile.x64K P0.o; rw [Bi.opts, Bm.opts]
      source := .added hxget
      coh := by
        have := hs.coh ms[i] (List.getElem_mem hil)
        simpa [x, ModSrc.extras, hlib] using this
      exp := hsg'
      name := (hgname.trans hfname).symm
      entry := rfl }
  have hwords := exportWords ok.split ok.mem ok.run ok.code hret ok.exp ok.name
  refine ⟨⟨i, x, Q.out.imports.map (resolve (availOf [] (parts.take i))), fn, .ofWords src⟩, ?_⟩
  exact
    { owner := by rw [linkMods_outs]; simp [linkOwner, hi0]
      get := by rw [linkMods_get]; simp [hQ, x]
      extras := by simp [x, List.getElem?_eq_getElem hil]
      site := ok
      sig := rfl
      words := ⟨rfl, ⟨rfl, hslots, hret⟩, hcanon⟩
      partWords := by
        -- the export's convention is the one its signature records, which the front read off the
        -- module's word-only export
        obtain ⟨s, hfr, -, -, out₀, hc0, hQo⟩ := Bi.front
        have hmem : sg ∈ out₀.exports := by
          have := List.mem_of_getElem? hsg'; rw [hQo] at this; simpa [Mod.Out.recordDecls] using this
        show (Q.conv j).Words
        rw [CQ.conv]; simp only [hsg', Option.map_some, Option.getD_some]
        exact hw.compile_words (List.getElem_mem hil) hlib hfr hc0 sg hmem
      fn := hfn
      ar := by
        show Q.ar j = fg.params.length
        rw [Bi.ar]
        have hw' : Q.s.words.getD j 0 = Flat.FR + fg.params.length := by
          have hw0 : Mod.argWordsAt Q.s.words Q.base (Q.base + j) = Flat.FR + fg.params.length := hwords
          simpa [Mod.argWordsAt, show ¬ Q.base + j < Q.base by omega] using hw0
        simp only [hw', Nat.add_sub_cancel_left]
        omega
      exp := hexp
      named := ⟨f, fg, hfext, resultDef_append_of_get hxget, R⟩
      frame := fun f0 h0 => by
        rw [hfext] at h0
        cases h0
        -- the importer's build checked the block of a call of `f`, which has no reference view
        have hb := Bm.blocksFit f hfmem sg (hfname ▸ Bm.sigs sg hsgm)
        simpa [ModSrc.importBlock, hw.imports ms[m] (List.getElem_mem hml) f hfmem] using hb }

/-- In a link of compiled parts `ps` followed by the part `T` that alone holds the entry function,
which `Mod.build` compiled from sources that fit together and `Mod.linkInOrder` links, every import
can stand for its signature and resolves to an earlier module's export with a source (`SrcLink`).
The link's order check gives the order, its import and options checks give each import's shape
(`linkMods_shape`, from `imports_avail` and `sigsAgree_of_link`), and `buildResolves` gives each
import's resolution. -/
theorem buildSrcLink {o : Compile.Options} {ms : List ModSrc}
    {ps : List Part} {T : Part} {img : Image} (B : PartsBuilt o ms (ps ++ [T])) (hs : LinkSrc ms)
    (hw : LinkWords ms) (C : ∀ P ∈ T :: ps, P.Compiled) (ht : ∀ P ∈ ps, P.s.top = none)
    (hli : Mod.linkInOrder (Mod.x64Tgt o) (outsOf (ps ++ [T])) = .ok img) :
    SrcLink (linkMods (ps ++ [T])) fun i => ((ms[i]?).map ModSrc.extras).getD [] := by
  -- the link's checks: order, distinct exports, imports and options
  have hord := (linkInOrder_run hli).2.2.2.1
  obtain ⟨-, hnd, himp, -⟩ := linkInOrder_run hli
  have C' : ∀ P ∈ ps ++ [T], P.Compiled := fun P hP => C P (mem_snoc.1 hP)
  have ho := opts_of_linkInOrder hli (fun P hP => (C' P hP).toI)
  have hag := sigsAgree_of_link himp hnd
  have hav := imports_avail (fun P hP => (C P hP).toI) ht himp hord
  -- each module of the link is a compiled part with one import per signature
  have hget : ∀ {m : Nat} {P : Part} {imps : List Export}, (linkMods (ps ++ [T]))[m]? = some (P, imps) →
      P ∈ ps ++ [T] ∧ imps = P.out.imports.map (resolve (availOf [] ((ps ++ [T]).take m))) := by
    intro m P imps h
    rw [linkMods_get] at h
    obtain ⟨P', hP', h⟩ := Option.map_eq_some_iff.1 h
    cases h
    exact ⟨List.mem_of_getElem? hP', rfl⟩
  refine ⟨fun m P imps h => C' P (hget h).1, ?_, fun m P imps h => ?_,
    fun m P imps h => linkMods_shape C' ho hag hav (fun k R hR hlt => ht R (by
      rw [List.getElem?_append_left (by simp at hlt; omega)] at hR; exact List.mem_of_getElem? hR)) h, fun m P imps h g e sg hg hsg => buildResolves B hs hw hli hav h hg hsg⟩
  · rw [linkMods_outs]; exact hord
  · rw [(hget h).2]; simp

/-- A compiled part stays compiled when its output records other declarations, since no fact of
`Part.Compiled` reads them. -/
theorem Part.Compiled.recordDecls {P : Part} (C : P.Compiled) (decls : List (String × Mod.Decl)) :
    ({ P with out := P.out.recordDecls decls } : Part).Compiled :=
  ⟨⟨C.run.passes, C.run.exports, C.run.stackLe, C.run.pins, C.run.base, C.run.names, C.run.noEntry, C.run.emit,
    C.run.guard, C.run.hasMain, C.run.noC, C.run.opts⟩, C.sel, C.live, C.ar, C.cg, C.conv, C.words⟩

/-- A compiled part stays compiled when its unit records other conventions, since no fact of
`Part.Compiled` reads them. -/
theorem Part.Compiled.withConvs {P : Part} (C : P.Compiled) (c : List (String × SigConv)) :
    ({ P with s := { P.s with convs := c } } : Part).Compiled :=
  ⟨C.run.withConvs c, C.sel, C.live, C.ar, C.cg, C.conv, fun ht j => C.words ht j⟩

/-- The outputs of modules that `Mod.build` compiled are the outputs of compiled parts, given
`BuildParts.Statement`. -/
theorem partsBuilt_of (hP : BuildParts.Statement) {o : Compile.Options} {ms : List ModSrc}
    {outs : List Mod.Out} (hb : ModulesBuilt o ms outs) (hw : LinkWords ms) :
    ∃ parts, PartsBuilt o ms parts ∧ outsOf parts = outs := by
  -- one compiled part for each module, chosen from its build, with the split's unit as its unit
  have key : ∀ i (hi : i < ms.length), ∃ P : Part, PartBuilt o ms[i] (Mod.sigsOf (outs.take i)) P ∧
      P.out = outs[i]'(hb.length ▸ hi) := fun i hi => by
    have hbuild := hb.built i ms[i] (outs[i]'(hb.length ▸ hi)) (by simp) (by simp)
    have hbf := Mod.build_fits hbuild
    obtain ⟨s, out₀, hf, hc, hout⟩ := Mod.build_ok (hb.noC _ (List.getElem_mem hi)) hbuild
    -- each imported signature is the one the signatures give under its name
    have hsig : ∀ sg ∈ out₀.imports, Mod.sigsOf (outs.take i) sg.name = some sg := by
      obtain ⟨imps, _, hI, -, himp, -⟩ := Mod.compile_ok hc
      rw [himp]; exact fun sg h => Mod.importSigs_name hI h
    -- a library module's functions take only words, and the root module's unit holds the entry
    have hwd : s.top = none → ∀ sg ∈ out₀.exports, sg.conv.Words := fun ht => by
      cases hr : ms[i].root with
      | some p => have htop := Mod.front_root_top hf hr; simp [ht] at htop
      | none => exact hw.compile_words (List.getElem_mem hi) hr hf hc
    obtain ⟨P, ho, hs, hP0, hC, har⟩ := hP o s _ _ hc hwd
    subst hs
    have hsig' : ∀ sg ∈ (P.out.recordDecls ms[i].decls).imports, Mod.sigsOf (outs.take i) sg.name = some sg :=
      fun sg h => hsig sg (by simpa [Mod.Out.recordDecls, hP0] using h)
    obtain ⟨srcs, hd, hroot, hlib⟩ := Mod.front_ok_words hf (hw.noRefs _ (List.getElem_mem hi))
      (hw.imports _ (List.getElem_mem hi)) fun n hn g hg => by
        obtain rfl : g.name = n := FnTable.get?_name hg
        exact (hw.exports _ (List.getElem_mem hi) g hn hg).2.2.1
    cases hr : ms[i].root with
    | some _ =>
      -- the root module's front returns a unit of the split
      exact ⟨{ P with out := P.out.recordDecls ms[i].decls }, ⟨ho, hC.recordDecls _, har,
        ⟨srcs, hd, (hroot (by simp [hr])).1⟩, ⟨P.s, hf, rfl, fun _ => rfl, out₀, hc, by simp [hP0]⟩,
        hbf, hsig'⟩, by simp [hP0, hout]⟩
    | none =>
      -- a library module's front records the module's conventions in a unit of the split
      obtain ⟨s₀, hs₀, -, hs⟩ := hlib hr
      refine ⟨{ P with s := { P.s with convs := s₀.convs }, out := P.out.recordDecls ms[i].decls },
        ⟨ho, (hC.recordDecls _).withConvs _, har, ⟨srcs, hd, ?_⟩, ⟨P.s, hf, rfl, by simp [hr], out₀, hc,
          by simp [hP0]⟩, hbf, hsig'⟩, by simp [hP0, hout]⟩
      rw [hs]; exact hs₀
  let parts := List.ofFn fun i : Fin ms.length => Classical.choose (key i i.2)
  have hout : outsOf parts = outs := by
    apply List.ext_getElem (by simp [parts, outsOf, hb.length])
    intro i h1 h2
    simp only [parts, outsOf, List.getElem_map, List.getElem_ofFn]
    exact (Classical.choose_spec (key i (by simpa [parts, outsOf] using h1))).2
  refine ⟨parts, ⟨by simp [parts], fun i m P hm hP' => ?_⟩, hout⟩
  rw [hout]
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hm
  simp only [parts, List.getElem?_ofFn] at hP'
  have hi' : i < ms.length := hi
  simp only [hi', dite_true, Option.some.injEq] at hP'
  subst hP'
  exact (Classical.choose_spec (key i hi')).1

/-- In a list of modules that ends with one that holds the entry function, and of which exactly
one holds it, no module before the last holds it. -/
theorem hasMain_init {ms : List Mod.Out} {last : Mod.Out} (hl : last.hasMain = true)
    (h : ((ms ++ [last]).filter (·.hasMain)).length = 1) : ∀ out ∈ ms, out.hasMain = false := by
  simp only [List.filter_append, List.length_append, List.filter_cons, hl, ite_true, List.filter_nil,
    List.length_singleton, Nat.add_eq_right, List.length_eq_zero_iff, List.filter_eq_nil_iff] at h
  intro out hout
  simpa using h out hout

/-- Modules compiled one at a time by `Mod.build`, whose sources fit together and whose exported
functions cross module boundaries as words (`LinkWords`), linked by `Mod.linkImage` and written as
an ELF file, give bytes sound for the root program. This is `ModulesSound.Statement` for word-only
exports: the compiles give compiled parts (`buildParts`), the link gives its facts (`buildLink`) and
its imports resolve (`buildSrcLink`). The root module's front splits its root program
(`link_sound_build`), and the link's check that exactly one module holds the entry function keeps
it out of the other modules' units. -/
theorem modules_sound_words {o : Compile.Options} {ms : List ModSrc} {outs : List Mod.Out}
    {p : Program} {img : Image} {bs : List UInt8} (hb : ModulesBuilt o ms outs) (hr : RootOf ms p)
    (hw : LinkWords ms) (hli : Mod.linkImage (Mod.x64Tgt o) outs = .ok img)
    (hwr : x64Linux.fmt.write img = .ok bs) : SoundFor x64Linux p bs := by
  have hbefore := hb.importsBefore
  obtain ⟨parts, B, rfl⟩ := partsBuilt_of buildParts hb hw
  obtain ⟨r, hlast, hroot, hcoh⟩ := hr.last
  -- the modules end with the root module, and the parts with its part
  obtain ⟨ms', rfl⟩ := List.getLast?_eq_some_iff.1 hlast
  rcases List.eq_nil_or_concat parts with h0 | ⟨ps, T, rfl⟩
  · have := B.length; subst h0; simp at this
  rw [List.concat_eq_append] at B hli hbefore
  have hlen : ps.length = ms'.length := by simpa using B.length
  have BT := B.part ms'.length r T (by simp) (by simp [hlen])
  obtain ⟨hoT, hCT⟩ := And.intro BT.opts BT.compiled
  have hfT : Mod.front o r = .ok T.s := by
    obtain ⟨s, hf, -, hs, -⟩ := BT.front
    rw [← hs (by simp [hroot])]; exact hf
  have C : ∀ P ∈ T :: ps, P.o = o ∧ P.Compiled := by
    intro P hP
    rcases List.mem_cons.1 hP with rfl | hP
    · exact ⟨hoT, hCT⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP
      have Bi := B.part i ms'[i] ps[i] (by simp [List.getElem?_append_left (hlen ▸ hi)])
        (by simp [List.getElem?_append_left hi])
      exact ⟨Bi.opts, Bi.compiled⟩
  have htop := Mod.front_root_top hfT hroot
  -- the link holds one module with the entry function, the root module, so no other part holds it
  have hli' := linkInOrder_of_linkImage hbefore hli
  have ht : ∀ P ∈ ps, P.s.top = none := fun P hP => by
    have hm := hasMain_init (ms := outsOf ps) (last := T.out) (by rw [hCT.run.hasMain, htop])
      (by simpa [outsOf] using Mod.linkInOrder_main hli') P.out (List.mem_map_of_mem hP)
    rw [(C P (List.mem_cons_of_mem _ hP)).2.run.hasMain] at hm
    simpa using hm
  obtain ⟨A, objs, entry, sz, L⟩ := buildLink o ps T img bs C htop ht hbefore hli hwr
  -- the root program calls its interface definitions coherently with them alone
  have hsub := FnTable.get?_append_apart BT.apart
  have hA : (r.own ++ r.imports).Coh := hcoh.1
  have hcoh' : p.Coh r.imports :=
    ⟨FnTable.coh_sub hA hsub, Exp.coh_sub hA hsub _ hcoh.2.1, Exp.coh_sub hA hsub _ hcoh.2.2⟩
  have hext : ((ms' ++ [r])[ps.length]?.map ModSrc.extras).getD [] = r.imports := by
    simp [hlen, ModSrc.extras, hroot]
  exact link_sound_build hfT hroot (hw.imports r (by simp)) hr.safe hcoh' (fun P hP => (C P hP).2) ht
    (buildSrcLink B hb.src hw (fun P hP => (C P hP).2) ht hli') hext L

end Millipede.Comp.X64
