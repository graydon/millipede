module

public import Millipede.Link.LinkSource

@[expose] public section

/-!
# The link theorem for the image the linker returns

`link_sound_source` takes the linked program `A` and two facts about it as hypotheses: every
module function whose symbol the link defines is a function of `A`, and `A` holds a function
named by the entry symbol. This module fixes `A` to the modules' functions whose symbol one of the
linked objects defines (`linkedProg`), which gives the first fact by construction, and derives the
second from what `Mod.linkImage` ran (`LinkRun`): the entry function is reached from itself, so the
link keeps its object, which defines the entry symbol.

Theorem map.
- `Part.fobj_symbols`: a compiled module's object of function `j` defines exactly that function's
  name.
- `linkRun_of_linkImage`: a successful `Mod.linkImage` on modules in order ran a `LinkRun`.
- `LinkRun.entry_defined`: the objects of a `LinkRun` define the entry function's name, from
  `Part.fobj_symbols` and `keepFcOk`.
- `link_sound_image`: the corollary of `link_sound_source` for the image `Mod.linkImage` returns.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- What a successful `Mod.linkImage` on the modules `ms`, taken in the given order, ran: the
entry function is function `main` of the modules, the link keeps every function `main` reaches,
it links the objects `objs` of the kept functions, the modules' buffers and the data region with
a stack of `sz` bytes, no two objects define one name, and the linker returns the image `img`. -/
def LinkRun (T : Tgt) (ms : List Mod.Out) (objs : List Obj) (sz : Nat) (img : Image) : Prop :=
  ∃ main region, (idxOf (fnsOf ms))[entrySym]? = some main ∧
    keepFcOk (fcOf (fnsOf ms)) (reachFc (fcOf (fnsOf ms)) main) main = true ∧
    objs = keptObjs (keptName (fnsOf ms) (reachFc (fcOf (fnsOf ms)) main)) ms ++ [region] ∧
    (objs.flatMap fun o => o.symbols.map (·.name)).Nodup ∧
    sz = stackOf (T.target.frameModel.words T.k T.c) (fcOf (fnsOf ms)) main ∧
    Link.link (T.linkCfg entrySym sz) objs = .ok img

/-- A successful `Mod.linkImage` on modules that come in order ran a `LinkRun`. -/
theorem linkRun_of_linkImage {T : Tgt} {ms : List Mod.Out} {img : Image} (h : linkImage T ms = .ok img)
    (hord : inOrder ms (fun n => ((mapOfList (expList ms))[n]?).map (·.1)) = true) :
    ∃ objs sz, LinkRun T ms objs sz img := by
  obtain ⟨-, -, hio⟩ := linkImage_ok h
  obtain ⟨main, hm, hk, -, region, -, -, hn, hl⟩ := hio hord
  exact ⟨_, _, main, region, hm, hk, rfl, hn, rfl, hl⟩

/-- The object of a compiled module's function `j` defines exactly the name of that function of
the module's code. The emit assembles each selected function on its own and renames the object's
names as it renames the code. -/
theorem Part.fobj_symbols {P : Part} (C : P.Compiled) {j : Nat} {f : Asm.Fn Millipede.X64.arch}
    (hf : P.asm.funs[j]? = some f) :
    ∃ ob, P.out.fobjs[j]? = some ob ∧ ob.symbols.map (·.name) = [f.name] := by
  obtain ⟨sel, hsel, hfo, -, -, -⟩ := C.run.emit_inv
  have hsel' : sel = P.sel := by
    have := hsel.symm.trans C.sel; cases this; rfl
  subst hsel'
  simp only [Part.asm, renP, List.map_map, List.getElem?_map, Option.map_eq_some_iff] at hf
  obtain ⟨r, hr, rfl⟩ := hf
  have hl : P.out.fobjs.length = P.sel.length := length_mapM_ok hfo
  obtain ⟨ob, hob⟩ : ∃ ob, P.out.fobjs[j]? = some ob :=
    ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.1 hr).1; omega)⟩
  obtain ⟨r', hr', hro⟩ := mapM_ok_get hfo j ob hob
  cases hr.symm.trans hr'
  obtain ⟨-, hsym⟩ := asmPart_ren x64_renLaws hro
  refine ⟨ob, hob, ?_⟩
  rw [hsym]; simp [Asm.Prog.defNames, renFn]

/-- The linked program of the modules `parts` under the objects `objs`, with a data region of
`mem` bytes (data the theorems read): the modules' functions whose name one of the objects
defines, every module's buffers, and the data region. -/
def linkedProg (parts : List Part) (objs : List Obj) (mem : Nat) : Asm.Prog Millipede.X64.arch :=
  { funs := (parts.flatMap (·.asm.funs)).filter
      (fun f => decide (f.name ∈ objs.flatMap fun o => o.symbols.map (·.name))),
    data := parts.flatMap (·.asm.data), main := 0, bss := [(Sel.memSym, mem)] }

/-- Every module of `modulesOf` has the code of one of the parts. -/
theorem asm_of_mem_modulesOf {D : UInt64} {M : Nat} :
    ∀ {avail : List Export} {ps : List Part} {Mo : Module}, Mo ∈ modulesOf D M avail ps →
      ∃ P ∈ ps, Mo.asm = P.asm
  | _, [], _, h => by simp [modulesOf] at h
  | avail, P :: ps, Mo, h => by
    simp only [modulesOf, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨P, List.mem_cons_self, rfl⟩
    · obtain ⟨P', hP', he⟩ := asm_of_mem_modulesOf h
      exact ⟨P', List.mem_cons_of_mem _ hP', he⟩

/-- The objects of a `LinkRun` of the compiled modules `ps` followed by `T`, whose entry function
`T` holds and names by the entry symbol, define the entry symbol, and `linkedProg` holds a function
of that name. The entry function reaches itself, so the link keeps its object, which defines the
function's name. -/
theorem LinkRun.entry_defined {T : Part} {ps : List Part} {Tg : Tgt} {objs : List Obj} {sz : Nat}
    {img : Image} (hrun : LinkRun Tg (outsOf (ps ++ [T])) objs sz img) (C : T.Compiled)
    (htop : T.s.top.isSome = true) (hname : T.name T.s.fns.length = entrySym) (mem : Nat) :
    ∃ f ∈ (linkedProg (ps ++ [T]) objs mem).funs, f.name = entrySym := by
  obtain ⟨main, region, hm, hk, rfl, -, -, -⟩ := hrun
  -- the entry function is function `T.s.fns.length` of `T`'s code
  have hl : T.s.fns.length < T.passes.p.length := by
    obtain ⟨tp, htp⟩ := Option.isSome_iff_exists.1 htop
    rw [(PassFacts.of C.run.passes).lengths.2.2.1]; simp [Src.lin, htp]
  have hsl : T.sel.length = T.passes.p.length := (length_mapM_ok C.sel).trans List.length_zipIdx
  obtain ⟨r, hr⟩ : ∃ r, T.sel[T.s.fns.length]? = some r := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hf : T.asm.funs[T.s.fns.length]? = some (renFn Millipede.X64.SI.ren (fwdOf T.s T.out) r.1) := by
    simp [Part.asm, renP, hr]
  have hfn : (renFn Millipede.X64.SI.ren (fwdOf T.s T.out) r.1).name = entrySym := by
    rw [← hname]; simp [renFn, Part.name, Part.sel_name C.sel hr]
  obtain ⟨ob, hob, hsym⟩ := Part.fobj_symbols C hf
  rw [hfn] at hsym
  -- the link keeps the entry function's object, because `keepFcOk` keeps `main`
  have hkm : reachFc (fcOf (fnsOf (outsOf (ps ++ [T])))) main main = true := by
    simp only [keepFcOk, Bool.and_eq_true] at hk; exact hk.1.1
  have hmem : ob ∈ keptObjs (keptName (fnsOf (outsOf (ps ++ [T])))
      (reachFc (fcOf (fnsOf (outsOf (ps ++ [T])))) main)) (outsOf (ps ++ [T])) ++ [region] := by
    refine List.mem_append_left _ (List.mem_flatMap.2 ⟨T.out, by simp [outsOf], ?_⟩)
    refine List.mem_append_left _ (List.mem_filter.2 ⟨List.mem_of_getElem? hob, ?_⟩)
    have : entrySym ∈ ob.symbols.map (·.name) := by rw [hsym]; simp
    obtain ⟨sy, hsy, hsn⟩ := List.mem_map.1 this
    exact List.any_eq_true.2 ⟨sy, hsy, by rw [hsn]; unfold keptName; rw [hm]; exact hkm⟩
  refine ⟨_, List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨T, by simp, List.mem_of_getElem? hf⟩, ?_⟩, hfn⟩
  rw [hfn, decide_eq_true_iff]
  exact List.mem_flatMap.2 ⟨ob, hmem, by rw [hsym]; simp⟩

/-- The facts of a link of compiled modules `ps`, followed by the module `T` that holds the entry
function, into the objects `objs` with a stack of `sz` bytes, that `link_sound_image` takes as
hypotheses (proof-only). They are the fields of `LinkFacts` other than those that `linkedProg`
and the linker's run give. -/
structure ImageFacts (ps : List Part) (T : Part) (o : Compile.Options) (objs : List Obj)
    (sz : Nat) (D : UInt64) : Prop where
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
  /-- The entry symbol names `T`'s entry function. -/
  entryName : T.name T.s.fns.length = entrySym
  /-- The stack holds the linked program's bound. -/
  stack : (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).stackBytes T.frameModel ≤ sz
  /-- The objects are the assembly of the linked program. -/
  objects : Asm.ObjectsOf Millipede.X64.asm
    (linkedProg (ps ++ [T]) objs (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem) objs
  /-- The linker places the data region's symbol at `D`. -/
  regionAt : Link.defAddr (Link.layout (Link.Config.x64Linux entrySym sz) objs) objs Sel.memSym = some D

/-- The link theorem from source to the image that `Mod.linkImage` returns. Let `p` be a safe
source program, split by `Mod.driverSplit` into the modules `ps` followed by the module `T` that
holds the entry function, each compiled on its own, and let `Mod.linkImage` link their outputs, in
the order given, into the image `img` that the ELF writer writes as the bytes `bs`. When the
link's objects meet `ImageFacts`, the file has the conclusion of `compile_sound` for `p`.

The proof is `link_sound_source` with `linkedProg` as the linked program: a module function whose
symbol the link defines is in `linkedProg` by its definition, and `LinkRun.entry_defined` gives
the entry function. -/
theorem link_sound_image {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {ps : List Part} {T : Part} {img : Image}
    {bs : List UInt8} {D : UInt64}
    (hsplit : Mod.driverSplit o modOf top extras p x64Linux = .ok (srcsOf (ps ++ [T])))
    (hs : p.Safe)
    (C : ∀ P ∈ T :: ps, P.Compiled) (ht : ∀ P ∈ ps, P.s.top = none) (htop : T.s.top.isSome = true)
    (hli : linkImage (x64Tgt o) (outsOf (ps ++ [T])) = .ok img)
    (hord : inOrder (outsOf (ps ++ [T]))
      (fun n => ((mapOfList (expList (outsOf (ps ++ [T]))))[n]?).map (·.1)) = true)
    (hw : x64Linux.fmt.write img = .ok bs)
    (F : ∀ objs sz, LinkRun (x64Tgt o) (outsOf (ps ++ [T])) objs sz img →
      ImageFacts ps T o objs sz D) :
    SoundFor x64Linux p bs := by
  obtain ⟨objs, sz, hrun⟩ := linkRun_of_linkImage hli hord
  have I := F objs sz hrun
  have hlink : Link.link (Link.Config.x64Linux entrySym sz) objs = .ok img := by
    obtain ⟨-, -, -, -, -, -, -, hl⟩ := hrun; exact hl
  refine link_sound_source hsplit hs C ht htop
    { options := I.options, resolves := I.resolves, topResolves := I.topResolves,
      sigsAgree := I.sigsAgree, exportsNodup := I.exportsNodup, funs := ?_, data := ?_,
      region := by simp [linkedProg], entryName := I.entryName,
      entryFn := hrun.entry_defined (C T (by simp)) htop I.entryName _, stack := I.stack,
      objects := I.objects, link := hlink, write := hw, regionAt := I.regionAt }
  · -- a function whose symbol the link defines is in `linkedProg` by its definition
    intro Mo hMo f hf a ha
    have hP : ∃ P ∈ ps ++ [T], f ∈ P.asm.funs := by
      rcases List.mem_append.1 hMo with h | h
      · obtain ⟨P, hP, he⟩ := asm_of_mem_modulesOf h
        exact ⟨P, by simp [hP], he ▸ hf⟩
      · simp only [List.mem_singleton] at h; subst h
        exact ⟨T, by simp, by simpa [topModule, entryModule] using hf⟩
    obtain ⟨P, hP, hfP⟩ := hP
    simp only [Link.defAddr] at ha
    split at ha
    · rename_i j sy hfs
      obtain ⟨-, ob, hob, hsy, hsn⟩ := Link.findSym_mem hfs
      simp only [beq_iff_eq] at hsn
      refine List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨P, hP, hfP⟩, decide_eq_true ?_⟩
      exact List.mem_flatMap.2 ⟨ob, List.mem_of_getElem? hob, List.mem_map.2 ⟨sy, hsy, hsn⟩⟩
    · cases ha
  · -- every module's buffers are in `linkedProg`
    intro Mo hMo d hd
    rcases List.mem_append.1 hMo with h | h
    · obtain ⟨P, hP, he⟩ := asm_of_mem_modulesOf h
      exact List.mem_flatMap.2 ⟨P, by simp [hP], he ▸ hd⟩
    · simp only [List.mem_singleton] at h; subst h
      exact List.mem_flatMap.2 ⟨T, by simp, by simpa [topModule, entryModule] using hd⟩

end Millipede.Comp.X64
