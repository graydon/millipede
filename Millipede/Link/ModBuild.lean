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
- `Exp.coh_restrict`: a term that calls coherently with a table of own functions and interface
  definitions does so with the interface definitions alone, when no own function has the name of
  one of them.
- `link_sound_build`: a root module that `Mod.front` compiled, linked after modules whose
  imports resolve (`SrcLink`), gives bytes sound for its root program. It is `linkModulesWith` with
  the root module's split as the split it takes, from `Mod.front_root`.
- `buildParts`: a module that `Mod.compile` accepts is a compiled part, by
  `Part.compiled_of_compile`.
- `linkInOrder_of_linkImage`: `Mod.linkImage` of modules that import only from modules before them
  is `Mod.linkInOrder`, and `ModulesBuilt.importsBefore` gives that order for modules that
  `Mod.build` compiled.
- `buildLink`: the link of compiled parts has the linker's facts, from `linkInOrder_of_linkImage`
  and `LinkFacts.of_linkInOrder`.
- `modules_sound_eq`: modules compiled by `Mod.build`, whose interface definitions are the
  exporters' own functions, give bytes sound for the root program, from `link_sound_build`,
  `buildParts`, `buildLink` and the open statement `BuildSrcLink.Statement`.
-/

namespace Millipede.Mod

/-- A unit of a successful `splitUnits` that holds the entry function is the module `top`. -/
theorem splitUnits_top {modOf : String → String} {top prog : String} {info : Info}
    {l : Compile.Lowered} {T : FnTable} {srcs : List Src} {s : Src}
    (h : splitUnits modOf top prog info l T = .ok srcs) (hs : s ∈ srcs) (ht : s.top.isSome = true) :
    s.name = top := by
  unfold splitUnits at h
  obtain ⟨_, -, h⟩ := Link.bind_ok h
  obtain ⟨ord, -, h⟩ := Link.bind_ok h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hs
    simp only at ht ⊢
    split at ht
    · simp_all
    · simp at ht
  · cases h

/-- The unit that the front gives for a module without a root program does not hold the entry
function: it is the module's own unit, and the entry function is in a module of another name. -/
theorem front_lib {o : Compile.Options} {m : ModSrc} {s : Src} (h : front o m = .ok s)
    (hr : m.root = none) : s.top = none := by
  obtain ⟨srcs, hd, hs, -, hn⟩ := front_ok h
  obtain ⟨l, mo, info, T, hsp⟩ := Comp.X64.driverSplit_split hd
  cases ht : s.top with
  | none => rfl
  | some _ =>
    have := splitUnits_top (split_units hsp.2) hs (by simp [ht])
    rw [hn hr] at this
    simp only [ModSrc.top, hr] at this
    have := congrArg String.length this
    simp [String.length_append] at this

end Millipede.Mod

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

/-- The front of a module with root program `p` splits `p`, with the module's interface definitions
as the added functions, and returns the last unit of the split, which holds the entry function. -/
theorem Mod.front_root {o : Compile.Options} {m : ModSrc} {p : Program} {s : Mod.Src}
    (h : Mod.front o m = .ok s) (hr : m.root = some p) :
    ∃ srcs, Mod.driverSplit (Mod.frontOptions o m) m.modOf m.name m.imports p x64Linux = .ok srcs ∧ s ∈ srcs ∧
      s.top.isSome = true := by
  obtain ⟨srcs, hd, hs, hl, -⟩ := Mod.front_ok h
  simp only [ModSrc.extras, ModSrc.top, ModSrc.program, hr, Option.getD_some] at hd
  obtain ⟨s', hs', ht⟩ := driverSplit_lastTop hd
  rw [hl (by simp [hr])] at hs'
  cases hs'
  exact ⟨srcs, hd, hs, ht⟩

/-- A term that calls coherently with the table `A ++ B` does so with `B` alone, when `A ++ B` is
coherent and no function of `A` has the name of a function of `B`. A call of a function of `A`
carries that function's body, which is coherent with `A ++ B`, so the call is coherent with `B` as
a call that `B` does not name. -/
theorem Exp.coh_restrict {A B : FnTable} (hA : (A ++ B).Coh) (hd : ∀ f ∈ B, A.get? f.name = none) :
    ∀ {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t), e.Coh (A ++ B) → e.Coh B := by
  -- the table `A ++ B` gives a name `B`'s function when `B` names it
  have hget : ∀ n, (A ++ B).get? n = (A.get? n).or (B.get? n) := fun n => by
    simp [FnTable.get?, List.find?_append, Option.or]
  have hB : ∀ n g, B.get? n = some g → (A ++ B).get? n = some g := fun n g hg => by
    rw [hget, show A.get? n = none from FnTable.get?_name hg ▸ hd g (List.mem_of_find?_eq_some hg)]
    simpa using hg
  intro varTypes t e
  induction e with
  | callB name body _ ih =>
    simp only [Exp.Coh]
    intro hc
    cases hg : B.get? name with
    | some g => rw [hB name g hg] at hc; exact hc
    | none =>
      simp only []
      cases hf : (A ++ B).get? name with
      | none => rw [hf] at hc; exact ih hc
      | some f =>
        rw [hf] at hc; subst hc
        exact ih (hA name _ hf)
  | callRefB name _ body _ k ihb ihk =>
    simp only [Exp.Coh]
    intro ⟨hc, hk⟩
    refine ⟨?_, ihk hk⟩
    cases hg : B.get? name with
    | some g => rw [hB name g hg] at hc; exact hc
    | none =>
      simp only []
      cases hf : (A ++ B).get? name with
      | none => rw [hf] at hc; exact ihb hc
      | some f =>
        rw [hf] at hc; subst hc
        exact ihb (hA name _ hf)
  | _ => simp_all [Exp.Coh]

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
    (hf : Mod.front o m = .ok T.s) (hroot : m.root = some p) (hs : p.Safe) (hcoh : p.Coh m.imports)
    (C : ∀ P ∈ T :: ps, P.Compiled) (ht : ∀ P ∈ ps, P.s.top = none)
    (hsrc : SrcLink (linkMods (ps ++ [T])) extrasOf) (hext : extrasOf ps.length = m.imports)
    (L : LinkFacts ps T o A objs entry sz img bs) :
    SoundFor x64Linux p bs := by
  obtain ⟨srcs, hd, hmem, htop⟩ := Mod.front_root hf hroot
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
    ∃ P : Part, P.o = o ∧ P.s = s ∧ P.out = out ∧ P.Compiled

/-- A module that `Mod.compile` accepts is a compiled part: the part that `Part.ofCompile` reads
off the compile, by `Part.compiled_of_compile`. -/
theorem buildParts : BuildParts.Statement := fun o s _ out h =>
  ⟨Part.ofCompile o s out, rfl, rfl, rfl, Part.compiled_of_compile h⟩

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
  obtain ⟨objs, sz, L⟩ := LinkFacts.of_linkInOrder (fun P hP => (C P hP).2) ht htop
    (linkInOrder_of_linkImage hb hli) hw
  exact ⟨_, objs, entrySym, sz, L⟩

/-- Modules that `Mod.build` compiled, each against the signatures of the modules before it, import
only from the modules before them: the compile finds each imported signature among those
signatures (`importSigs_get`), which are exports of the earlier modules. -/
theorem _root_.Millipede.ModulesBuilt.importsBefore {o : Compile.Options} {ms : List ModSrc} {outs : List Mod.Out}
    (hb : ModulesBuilt o ms outs) : ImportsBefore outs := by
  intro i m hm sg hsg
  have hi : i < ms.length := hb.length ▸ (List.getElem?_eq_some_iff.1 hm).1
  obtain ⟨s, -, hc⟩ := Mod.build_ok (hb.built i ms[i] m (by simp) hm)
  obtain ⟨imps, _, hI, -, himp, -⟩ := Mod.compile_ok hc
  obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 hsg
  rw [himp] at hg
  obtain ⟨n, -, hn⟩ := Mod.importSigs_get hI hg
  -- the signature is an export of a module before `i`
  obtain ⟨m', hm', hsg'⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some hn)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm'
  simp only [List.length_take] at hj
  exact ⟨j, _, by omega, by simp, hsg'⟩

/-- The modules' sources fit together in the form the link theorems read today (proof-only
evidence): each interface definition is the exporting module's own function itself, takes at most
six parameters, each a word kept in a frame slot, and returns a canonical result in words. No own
function shares a name with an interface definition, and only the last module holds a root
program. -/
structure LinkSrcEq (ms : List ModSrc) : Prop where
  /-- each interface definition is an earlier module's exported function itself -/
  same : ∀ (i : Nat) (m : ModSrc) (f : FnDef), ms[i]? = some m → f ∈ m.imports →
    ∃ (j : Nat) (m' : ModSrc), j < i ∧ ms[j]? = some m' ∧ f.name ∈ m'.exports ∧
      m'.own.get? f.name = some f
  /-- each imported function takes at most six word parameters in frame slots and returns a
  canonical result in words -/
  words : ∀ m ∈ ms, ∀ f ∈ m.imports, f.params.length ≤ 6 ∧
    (∀ i, i < f.params.length → f.body.wordParam i = true) ∧ f.body.wordRet = true ∧
    Data.Canonical f.ret.carrier
  /-- no own function has the name of an interface definition of its module -/
  apart : ∀ m ∈ ms, ∀ f ∈ m.imports, m.own.get? f.name = none
  /-- only the last module holds a root program -/
  libs : ∀ m ∈ ms.dropLast, m.root = none

/-- The parts `parts` are the compiles that `Mod.build` made of the modules `ms` under options
`o`, in order, each against the signatures that the parts before it export (proof-only
evidence). -/
structure PartsBuilt (o : Compile.Options) (ms : List ModSrc) (parts : List Part) : Prop where
  /-- one part per module -/
  length : parts.length = ms.length
  /-- part `i` is module `i`'s front and compile, and is compiled -/
  part : ∀ (i : Nat) (m : ModSrc) (P : Part), ms[i]? = some m → parts[i]? = some P →
    P.o = o ∧ P.Compiled ∧ Mod.front o m = .ok P.s ∧
      Mod.compile (Mod.x64Tgt o) o P.s (Mod.sigsOf ((outsOf parts).take i)) = .ok P.out

/-- In a link of modules that `Mod.build` compiled, whose sources fit together, every import can
stand for its signature and resolves to an earlier module's export with a source (`SrcLink`),
where module `i` was given the added functions that its front adds (`ModSrc.extras`). -/
def BuildSrcLink.Statement : Prop :=
  ∀ (o : Compile.Options) (ms : List ModSrc) (parts : List Part), PartsBuilt o ms parts →
    LinkSrc ms → LinkSrcEq ms →
    SrcLink (linkMods parts) fun i => ((ms[i]?).map ModSrc.extras).getD []

/-- The outputs of modules that `Mod.build` compiled are the outputs of compiled parts, given
`BuildParts.Statement`. -/
theorem partsBuilt_of (hP : BuildParts.Statement) {o : Compile.Options} {ms : List ModSrc}
    {outs : List Mod.Out} (hb : ModulesBuilt o ms outs) :
    ∃ parts, PartsBuilt o ms parts ∧ outsOf parts = outs := by
  -- one compiled part for each module, chosen from its build
  have key : ∀ i (hi : i < ms.length), ∃ P : Part, P.o = o ∧ P.Compiled ∧ Mod.front o ms[i] = .ok P.s ∧
      Mod.compile (Mod.x64Tgt o) o P.s (Mod.sigsOf (outs.take i)) = .ok P.out ∧
      P.out = outs[i]'(hb.length ▸ hi) := fun i hi => by
    obtain ⟨s, hf, hc⟩ := Mod.build_ok (hb.built i ms[i] (outs[i]'(hb.length ▸ hi)) (by simp) (by simp))
    obtain ⟨P, ho, hs, hout, hC⟩ := hP o s _ _ hc
    subst hs
    exact ⟨P, ho, hC, hf, hout ▸ hc, hout⟩
  let parts := List.ofFn fun i : Fin ms.length => Classical.choose (key i i.2)
  have hout : outsOf parts = outs := by
    apply List.ext_getElem (by simp [parts, outsOf, hb.length])
    intro i h1 h2
    simp only [parts, outsOf, List.getElem_map, List.getElem_ofFn]
    exact (Classical.choose_spec (key i (by simpa [parts, outsOf] using h1))).2.2.2.2
  refine ⟨parts, ⟨by simp [parts], fun i m P hm hP' => ?_⟩, hout⟩
  rw [hout]
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hm
  simp only [parts, List.getElem?_ofFn] at hP'
  have hi' : i < ms.length := hi
  simp only [hi', dite_true, Option.some.injEq] at hP'
  subst hP'
  obtain ⟨h1, h2, h3, h4, -⟩ := Classical.choose_spec (key i hi')
  exact ⟨h1, h2, h3, h4⟩

/-- Modules compiled one at a time by `Mod.build`, whose sources fit together with each interface
definition the exporting module's own function (`LinkSrcEq`), linked by `Mod.linkImage` and
written as an ELF file, give bytes sound for the root program. This is `ModulesSound.Statement`
for interface definitions equal to the exporters' functions, given the open statement that the
sources give `SrcLink` (`BuildSrcLink.Statement`): the compiles give compiled parts (`buildParts`)
and the link gives its facts (`buildLink`). The root
module's front splits its root program (`link_sound_build`), and the other modules' units hold no
entry function (`Mod.front_lib`). -/
theorem modules_sound_eq (hS : BuildSrcLink.Statement) {o : Compile.Options} {ms : List ModSrc} {outs : List Mod.Out}
    {p : Program} {img : Image} {bs : List UInt8} (hb : ModulesBuilt o ms outs) (hr : RootOf ms p)
    (he : LinkSrcEq ms) (hli : Mod.linkImage (Mod.x64Tgt o) outs = .ok img)
    (hw : x64Linux.fmt.write img = .ok bs) : SoundFor x64Linux p bs := by
  have hbefore := hb.importsBefore
  obtain ⟨parts, B, rfl⟩ := partsBuilt_of buildParts hb
  obtain ⟨r, hlast, hroot, hcoh⟩ := hr.last
  -- the modules end with the root module, and the parts with its part
  obtain ⟨ms', rfl⟩ := List.getLast?_eq_some_iff.1 hlast
  rcases List.eq_nil_or_concat parts with h0 | ⟨ps, T, rfl⟩
  · have := B.length; subst h0; simp at this
  rw [List.concat_eq_append] at B hli hbefore
  have hlen : ps.length = ms'.length := by simpa using B.length
  obtain ⟨hoT, hCT, hfT, -⟩ := B.part ms'.length r T (by simp) (by simp [hlen])
  -- each part before the last is a module without a root program, so it holds no entry function
  have hpart : ∀ P ∈ ps, ∃ m, m ∈ ms' ∧ P.o = o ∧ P.Compiled ∧ Mod.front o m = .ok P.s := by
    intro P hP
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP
    have hi' : i < ms'.length := hlen ▸ hi
    obtain ⟨h1, h2, h3, -⟩ := B.part i ms'[i] ps[i] (by simp [List.getElem?_append_left hi'])
      (by simp [List.getElem?_append_left hi])
    exact ⟨ms'[i], List.getElem_mem hi', h1, h2, h3⟩
  have ht : ∀ P ∈ ps, P.s.top = none := fun P hP => by
    obtain ⟨m, hm, -, -, hf⟩ := hpart P hP
    exact Mod.front_lib hf (he.libs m (by simpa using hm))
  have C : ∀ P ∈ T :: ps, P.o = o ∧ P.Compiled := by
    intro P hP
    rcases List.mem_cons.1 hP with rfl | hP
    · exact ⟨hoT, hCT⟩
    · obtain ⟨_, _, h1, h2, _⟩ := hpart P hP; exact ⟨h1, h2⟩
  obtain ⟨-, -, -, htop⟩ := Mod.front_root hfT hroot
  obtain ⟨A, objs, entry, sz, L⟩ := buildLink o ps T img bs C htop ht hbefore hli hw
  -- the root program calls its interface definitions coherently with them alone
  have hapart := he.apart r (by simp)
  have hcoh' : p.Coh r.imports := by
    have hA : (r.own ++ r.imports).Coh := hcoh.1
    refine ⟨fun n g hg => ?_, Exp.coh_restrict hA hapart _ hcoh.2.1,
      Exp.coh_restrict hA hapart _ hcoh.2.2⟩
    refine Exp.coh_restrict hA hapart _ (hA n g ?_)
    have h0 : r.own.get? n = none := FnTable.get?_name hg ▸ hapart g (List.mem_of_find?_eq_some hg)
    simp only [FnTable.get?, List.find?_append] at h0 hg ⊢
    simp [h0, hg]
  have hext : ((ms' ++ [r])[ps.length]?.map ModSrc.extras).getD [] = r.imports := by
    simp [hlen, ModSrc.extras, hroot]
  exact link_sound_build hfT hroot hr.safe hcoh' (fun P hP => (C P hP).2) ht
    (hS o _ _ B hb.src he) hext L

end Millipede.Comp.X64
