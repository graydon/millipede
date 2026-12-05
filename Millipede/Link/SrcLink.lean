module

public import Millipede.Link.SrcAnswer
public import Millipede.Link.LinkCalls
public import Millipede.Link.SrcRefine
public import Millipede.Link.SrcConv

@[expose] public section

/-!
# Import contracts from the exporting modules' own compiles

A module compiled on its own relies on a contract for each import (`ImpSrc`): the import's
precondition holds wherever the safety precondition of its Core function does, its outcome is that
function's result, and it costs at most that function's steps. This file proves the three parts of
one compiled export with a source (`ExportSite.Src`) and carries them along a link in link order,
with no closed run of a whole program.

Theorem map:
- `Part.answers_args`: an export's answer moves between two argument lists that agree on the words
  it reads, from `oapart_flex_back` and `oreturns_flex_of`.
- `ArgsDenote.envWords`: C's words of parameters passed by value, placed in their slots, hold the
  environment they denote.
- `ExportSite.Src.answer`: an export with a source answers from C's words of a safe environment,
  within the Core steps and with the Core result, from `srcPreDom_placed`, `exportAnswer` and
  `Part.answers_args`; `ExportSite.Src.chosen` relates it to the answer the contract chooses
  (`Part.answers_agree`).
- `exportPre`, `exportCore`, `exportCost`: the three parts of the contract, from
  `ExportSite.Src.answer` and `ExportSite.Src.chosen`.
- `ImpLink.Ok.refines`: the importer's function of an import is refined by the exporter's, from
  `ExportRefines.Statement`.
- `SrcLink.before`: an import resolves to an earlier module, from `inOrder_lt` and the link's
  order check over its map of exported names (`linkOwner`).
- `SrcLink.imps`: in a link whose every import resolves to an earlier module's export with a source
  (`SrcLink`), every module's imports meet `ImpsFromSrc`, `ImpsBlock` and `ImpsSigStack`, by
  induction over link order from the three parts moved to the importer's function by
  `ImpSrc.of_refine`, `SrcLink.pinned`, `ExportSite.Ok.entryPin`, and from `Part.sig_stack_eq`
  and the importer's checked block (`ImpLink.Ok.frame`); `SrcLink.impsFromSrc` is its first half.
- `SrcLink.impsExtend`: in such a link every module's imports extend the caller's events on their
  preconditions (`ImpsExtend`), by induction over link order from `Part.answers_events`, which
  holds because an import's precondition is the exporting function's domain.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- An answer of an export of a compiled module moves between two argument lists that agree on the
words the export reads, those whose argument registers are live at its entry, when the second list
fits the six argument registers. Each frame that holds the second list agrees with one that holds
the first at the live locations, so every placement's guard moves back (`oapart_flex_back`), where
the first answer ends the run, and the end and the calls move forward (`oreturns_flex_of`,
`callsMeet_flex`). -/
theorem Part.answers_args {P : Part} {imps : List Export} {j : Nat} (C : P.Compiled)
    (hw : (P.conv j).Words) (hne : P.passes.p ≠ []) (hI : imps.length = P.base)
    (hshape : ∀ g e, imps[g]? = some e → ImpShapeW P.k (Compile.x64C P.o) P.out g e)
    {oracle : Oracle} {vs vs' : List UInt64} {h : Flat.Heap} {w : World} {o : Outcome} {clk : Nat}
    (hlen : vs'.length ≤ 6)
    (hread : ∀ i, i < P.ar j → P.k + Compile.x64Args.getD i 0 ∈ RegAlloc.liveAt P.passes.lv (P.base + j) 0 →
      ∃ v, vs[i]? = some v ∧ vs'[i]? = some v)
    (ha : P.answers (imps.map (Export.imp P.k)) j oracle vs h w o clk) :
    P.answers (imps.map (Export.imp P.k)) j oracle vs' h w o clk := by
  obtain ⟨hlv, hIF⟩ := P.viewFlex C.toI hne hI fun g e he => (hshape g e he).toImpShape
  simp only [Part.answers, P.blocksAt_words hw, P.shared_words hw,
    oApartSafeWhile_nil (ImpShapeW.lendsNoneAll hshape)] at ha ⊢
  obtain ⟨f, hf, ⟨so, root, bytes, hsz, hap, o₀, hr₀⟩, hall⟩ := ha
  obtain ⟨f', hf'⟩ := argsAt_exists P.k vs' hlen
  -- the two frames agree at the live argument registers
  have hag : ∀ x ∈ RegAlloc.liveAt P.passes.lv (P.base + j) 0, f x = f' x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := C.live j x hx
    obtain ⟨v, h1, h2⟩ := hread i hi hx
    obtain ⟨hi1, e1⟩ := List.getElem?_eq_some_iff.1 h1
    obtain ⟨hi2, e2⟩ := List.getElem?_eq_some_iff.1 h2
    rw [hf i hi1, hf' i hi2, e1, e2]
  refine ⟨f', hf', ⟨so, root, bytes, hsz, ?_⟩, fun so' root' bytes' hsz' hap' => ?_⟩
  · -- the placement that reaches the clock, from the second frame
    obtain ⟨o₁, c₁, -, hr₁, hc₁, -, -, -⟩ := hall so root bytes hsz hap
    exact ⟨oapart_flex hlv hIF hag hap hc₁ hr₁, o₀, oreturns_flex_of hlv hIF hag hr₀ hc₁⟩
  · -- any placement from the second frame is one from the first
    obtain ⟨o', clk', hle, hr, hc, -, -, ho⟩ :=
      hall so' root' bytes' hsz' (oapart_flex_back hlv hIF hag hap')
    have hr' := hr
    obtain ⟨n, e, hn, -, -, -, hend⟩ := hr'
    refine ⟨o', clk', hle, oreturns_flex_of hlv hIF hag hr hc,
      callsMeet_flex hIF (orel_entry hlv hag _ _ _) hc hn
        (hend.imp id (by rintro ⟨fn, a, b, c, -⟩; exact ⟨fn, a, b, c⟩)),
      callsLend_none (ImpShapeW.lendsNoneAll hshape), SharedApart.nil, by simpa [P.lent_words hw] using ho⟩

/-- The allocation's entry map of an own function of a compiled module is the one its exported
signature records. -/
theorem Part.mapOf_export {P : Part} (hC : P.Compiled) {j : Nat} {sg : Mod.Sig}
    (hsg : P.out.exports[j]? = some sg) : RegAlloc.mapOf P.passes.maps (P.base + j) 0 = sg.entry := by
  rw [hC.run.exports.choose_spec] at hsg
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hent, -⟩ := Mod.expsOf_get hsg
  exact hent.symm

/-- Words that denote an environment of parameters passed by value are one per parameter, and a
frame that holds them in the reverse order from slot `FR` holds the environment's words, because
a Core environment lists its parameters last first. -/
theorem ArgsDenote.envWords {h : Heap} : ∀ {ps : List Ty} (env : Env ps) (ws : List UInt64),
    ArgsDenote h env (wordKinds ps) ws → ws.length = ps.length ∧
      ∀ G : Frame, (∀ i, i < ws.length → G (FR + i) = ws.reverse.getD i 0) → EnvWords G env
  | _, .nil, ws, hd => by
    simp only [wordKinds, List.map_nil, ArgsDenote] at hd
    subst hd
    exact ⟨rfl, fun _ _ => trivial⟩
  | _, .cons (t := t) (varTypes := ts) v env, ws, hd => by
    simp only [wordKinds, List.map_cons, ArgsDenote, ParamKind.words] at hd
    obtain ⟨h1, h2⟩ := hd
    match ws, h1 with
    | a :: rest, h1 =>
      obtain ⟨hl, ih⟩ := ArgsDenote.envWords env rest (by simpa [wordKinds] using h2)
      simp only [List.take_succ_cons, List.take_zero, ParamDenotes] at h1
      refine ⟨by simp [hl], fun G hG => ⟨?_, ih G fun i hi => ?_⟩⟩
      · -- the first parameter's word is the last in the reverse order
        rw [← hl, hG rest.length (by simp)]
        simpa [List.getD_eq_getElem?_getD] using h1.2
      · rw [hG i (by simp; omega)]
        simp only [List.getD_eq_getElem?_getD, List.reverse_cons]
        rw [List.getElem?_append_left (by simpa using hi)]

/-- Where an import of a link resolves: the number `m` of the module that exports it, that
module's compile and export (`site`), its imports `imps`, the export's function `fn` after the
passes and its calling convention `conv`, which holds its Core source. This is data the link's
proof reads. -/
structure ImpLink where
  /-- the exporting module's number in link order -/
  m : Nat
  /-- the exporting module's compile and the export's place in it -/
  site : ExportSite
  /-- the exporting module's imports -/
  imps : List Export
  /-- the export's function after the passes -/
  fn : Lin.Fn
  /-- the export's calling convention, which holds its Core source -/
  conv : ExportConv

/-- The Core source of the export an import resolves to. -/
abbrev ImpLink.src (l : ImpLink) : ExportSrc := l.conv.src

/-- The module that exports the name `n` among the modules `outs` of a link, by the link's map of
exported names. The link check `linkInOrder` builds this map and checks that every module comes
after the modules it imports from under it. This is data. -/
def linkOwner (outs : List Mod.Out) (n : String) : Option Nat :=
  ((Mod.mapOfList (Mod.expList outs))[n]?).map (·.1)

/-- In modules that come after the modules they import from, the module that exports an import's
name comes before the importing module. -/
theorem inOrder_lt {outs : List Mod.Out} {owner : String → Option Nat}
    (h : Mod.inOrder outs owner = true) {m i : Nat} {out : Mod.Out} {s : Mod.Sig}
    (hm : outs[m]? = some out) (hs : s ∈ out.imports) (ho : owner s.name = some i) : i < m := by
  simp only [Mod.inOrder, List.all_eq_true] at h
  have := h (out, m) (List.mem_zipIdx_iff_getElem?.2 (by simpa using hm)) s hs
  simpa [ho] using this

/-- The import `e` of module `m` of the link `ms`, whose signature is `sg` and whose frames start
at slot `k`, is the export at `l` of the module that the link's map of exported names gives,
compiled from its own source with the added functions `extrasOf l.m`, and the source definition of
the export's name in the exporter's program refines the importer's added function of the
signature's name, and the signature's recorded stack holds the block of that function. This is
proof-only evidence. -/
structure ImpLink.Ok (l : ImpLink) (ms : List (Part × List Export))
    (extrasOf : Nat → FnTable) (m k : Nat) (sg : Mod.Sig) (e : Export) : Prop where
  /-- the link's map of exported names gives the exporting module for the signature's name -/
  owner : linkOwner (ms.map (·.1.out)) sg.name = some l.m
  /-- it is module `l.m` of the link, with imports `l.imps` -/
  get : ms[l.m]? = some (l.site.part, l.imps)
  /-- it was compiled with the added functions the link records for it -/
  extras : l.site.extras = extrasOf l.m
  /-- the export is the compiled export of `l.src` with the import signature's entry map -/
  site : l.site.Ok k l.src sg.entry
  /-- the exporting module records the import's signature for the export -/
  sig : l.site.sig = sg
  /-- the export uses the word convention, because the importer calls every import by value -/
  words : l.conv.Words
  /-- the exporter's convention of the export takes only words -/
  partWords : (l.site.part.conv l.site.j).Words
  /-- its function after the passes -/
  fn : l.site.part.passes.p[l.site.j]? = some l.fn
  /-- the export takes one argument word per parameter of its Core function -/
  ar : l.site.part.ar l.site.j = l.src.fn.params.length
  /-- the link's import is that export -/
  exp : e = l.site.part.exp l.imps l.site.j l.fn
  /-- the source definition of the export's name in the exporter's program refines the importer's
  added function of the signature's name -/
  named : ∃ f g, (extrasOf m).get? sg.name = some f ∧
    Mod.resultDef (l.site.extras ++ Mod.coreDefs l.site.p) l.src.fn.name = some g ∧ f.Refines g
  /-- the stack the signature records holds the block that a call of the importer's added function
  pushes, which the importer's compile checks (`ModSrc.ImportBlocksFit`) -/
  frame : ∀ f, (extrasOf m).get? sg.name = some f → (callFrame f.body).data ≤ sg.stack

/-- The importer's added function of an import's name is refined by the export's Core function,
because the source definition of that name in the exporter's program refines it
(`ImpLink.Ok.named`) and
`ExportRefines.Statement` relates that function to the export's. -/
theorem ImpLink.Ok.refines (hR : ExportRefines.Statement) {l : ImpLink}
    {ms : List (Part × List Export)} {extrasOf : Nat → FnTable} {m k : Nat} {sg : Mod.Sig}
    {e : Export} (ok : l.Ok ms extrasOf m k sg e) :
    ∃ f, (extrasOf m).get? sg.name = some f ∧ f.Refines l.src.fn :=
  let ⟨f, g, hf, hx, R⟩ := ok.named
  ⟨f, hf, R.trans (hR l.site k l.src sg.entry g ok.site hx)⟩

/-- A link `ms` of modules in link order, each with its imports, whose module `m` was compiled with the added functions `extrasOf m`: every import
can stand for its signature and resolves to an earlier module's export with a source (`ImpLink`).
This is proof-only evidence. -/
structure SrcLink (ms : List (Part × List Export)) (extrasOf : Nat → FnTable) : Prop where
  /-- each module's compile ran its passes and checks, with the contract's additions, which
  `Part.OfCompile.compiled` gives of a module's successful compile -/
  compiled : ∀ (m : Nat) (P : Part) (imps : List Export), ms[m]? = some (P, imps) → P.Compiled
  /-- each module comes after the modules it imports from under the link's map of exported names,
  which `linkInOrder_run` gives of a successful link check -/
  order : Mod.inOrder (ms.map (·.1.out)) (linkOwner (ms.map (·.1.out))) = true
  /-- each module has one import per imported signature -/
  len : ∀ (m : Nat) (P : Part) (imps : List Export), ms[m]? = some (P, imps) → imps.length = P.base
  /-- each import can stand for its signature and is lent no byte -/
  shape : ∀ (m : Nat) (P : Part) (imps : List Export), ms[m]? = some (P, imps) →
    ∀ g e, imps[g]? = some e → ImpShapeW P.k (Compile.x64C P.o) P.out g e
  /-- each import resolves to an earlier module's export with a source -/
  resolves : ∀ (m : Nat) (P : Part) (imps : List Export), ms[m]? = some (P, imps) →
    ∀ (g : Nat) (e : Export) (sg : Mod.Sig), imps[g]? = some e →
    P.out.imports[g]? = some sg → ∃ l : ImpLink, l.Ok ms extrasOf m P.k sg e

/-- An import resolves to a module earlier in link order, because the link checks the order under
its map of exported names, which gives the exporting module. -/
theorem SrcLink.before {ms : List (Part × List Export)} {extrasOf : Nat → FnTable}
    (L : SrcLink ms extrasOf) {m g : Nat} {P : Part} {imps : List Export} {sg : Mod.Sig} {l : ImpLink}
    {e : Export} (hm : ms[m]? = some (P, imps)) (hsg : P.out.imports[g]? = some sg)
    (ok : l.Ok ms extrasOf m P.k sg e) : l.m < m :=
  inOrder_lt L.order (by simp [hm]) (List.mem_of_getElem? hsg) ok.owner

/-- Every import `g` of a module, with signature `sigs[g]`, declares a stack that holds the frame data
of the added function of `extras` that the signature names. This is proof-only evidence. -/
def ImpsBlock (extras : FnTable) (sigs : List Mod.Sig) (I : List Imp) : Prop :=
  ∀ (g : Nat) (im : Imp) (sg : Mod.Sig) (f : FnDef), I[g]? = some im → sigs[g]? = some sg →
    extras.get? sg.name = some f → (callFrame f.body).data ≤ im.stack

/-- Every import `g` of a module, standing for the signature `sigs[g]`, declares the stack that
signature records. This is proof-only evidence. -/
def ImpsSigStack (sigs : List Mod.Sig) (imps : List Export) : Prop :=
  ∀ (g : Nat) (e : Export) (sg : Mod.Sig), imps[g]? = some e → sigs[g]? = some sg → e.sig.stack = sg.stack

/-- What the contract of one compiled export rests on: the export at site `x` is the compiled
export of `src`, in a module compiled with the contract's additions whose imports `imps` meet their
contracts and stand for its signatures, its function after the passes is `fn`, it takes at most six
words, one per parameter, which its entry map pins to C's argument registers, and its return type
is canonical, so the value it returns fixes its returned words. This is proof-only evidence. -/
structure ExportSite.Src (x : ExportSite) (k : Nat) (src : ExportSrc) (entry : RegAlloc.LocMap)
    (imps : List Export) (fn : Lin.Fn) : Prop where
  /-- the export is the compiled export of `src` -/
  ok : x.Ok k src entry
  /-- the module's compile ran its passes and checks, with the contract's additions -/
  compiled : x.part.Compiled
  /-- the export's parameters are words in frame slots -/
  slot : src.SlotWords
  /-- the export's convention takes only words, so a call lends it no memory -/
  words : (x.part.conv x.j).Words
  /-- the module's imports meet their contracts -/
  impsSrc : ImpsFromSrc x.part.k x.extras x.part.out.imports (imps.map (Export.imp x.part.k))
  /-- each import can stand for its signature -/
  shape : ∀ g e, imps[g]? = some e → ImpShapeW x.part.k (Compile.x64C x.part.o) x.part.out g e
  /-- one import per imported signature -/
  len : imps.length = x.part.base
  /-- the export's function after the passes -/
  get : x.part.passes.p[x.j]? = some fn
  /-- the export's return type is canonical, so its value fixes its returned words -/
  canon : Data.Canonical src.fn.ret.carrier
  /-- the export takes one argument word per parameter -/
  ar : x.part.ar x.j = src.fn.params.length
  /-- the export has at most six parameters -/
  six : src.fn.params.length ≤ 6
  /-- the export's entry map pins each parameter to its C argument register -/
  entryPins : ∀ p ∈ entry, EntryPin k src.fn.params.length p
  /-- each import's entry map pins its parameters, of which it has at most six -/
  pins : ImpsPinned x.part.k x.extras x.part.out.imports
  /-- each import's stack holds the frame data of the added function its signature names -/
  stack : ImpsBlock x.extras x.part.out.imports (imps.map (Export.imp x.part.k))

/-- The facts that `exportRun` takes of an export hold of an export with a source. -/
theorem ExportSite.Src.toOpen {x : ExportSite} {k : Nat} {src : ExportSrc} {entry : RegAlloc.LocMap}
    {imps : List Export} {fn : Lin.Fn} (S : x.Src k src entry imps fn) :
    ExportOpen x.o x.modOf x.top x.extras x.p x.parts x.part src x.j (imps.map (Export.imp x.part.k)) :=
  { split := S.ok.split, mem := S.ok.mem, compiled := S.compiled, code := S.ok.code, refs := S.ok.source.refs,
    coh := S.ok.coh,
    slot := S.slot, words := S.words, exp := ⟨x.sig, S.ok.exp, S.ok.name⟩, imps := S.impsSrc,
    read := impsReadSig_of fun g e he => (S.shape g e he).toImpShape, pins := S.pins, len := by simp [S.len] }

/-- An export with a source answers from C's argument words `ws` of an environment the words
denote and from which its body is safe, passed in the argument registers of the frame `vs`. Its
clock is within the Core body's steps, and from a running world its outcome gives the Core result.

The proof builds a frame `G` holding the words in their slots, where `srcPreDom_placed` gives an
answer from the words in C's order, which `exportAnswer` bounds and relates to the Core result at
one placement, and `Part.answers_args` moves the answer to the argument words the export reads. -/
theorem ExportSite.Src.answer {x : ExportSite} {k : Nat} {src : ExportSrc} {entry : RegAlloc.LocMap}
    {imps : List Export} {fn : Lin.Fn} (S : x.Src k src entry imps fn)
    {oracle : Oracle} {ws : List UInt64} {h : Heap} {w : World} {vs : List UInt64}
    {env : Env src.fn.params} (hA : ArgsAt k (cArgWords src.kinds ws) (Frame.ofList vs))
    (hd : ArgsDenote h env src.kinds (ws.take src.words)) (hsafe : src.fn.body.safe oracle .nil env w) :
    ∃ o clk, x.part.answers (imps.map (Export.imp x.part.k)) x.j oracle
        (argWords k (x.part.exp imps x.j fn).sig vs) h w o clk ∧
      clk ≤ (src.fn.body.exec oracle .nil Millipede.X64.costModel .nil .copy env w).steps ∧
      (w.halted = false →
        CoreOut src (src.fn.body.exec oracle .nil Millipede.X64.costModel .nil .copy env w) o) := by
  have hk := S.ok.slot
  subst hk
  have X := S.toOpen
  -- the words, one per parameter, in C's order
  have hkinds := S.slot.byValue
  have hwords : src.words = src.fn.params.length := S.slot.words
  rw [hkinds, cArgWords_wordKinds] at hA
  rw [hwords, hkinds] at hd
  obtain ⟨hlenW, hEnv⟩ := ArgsDenote.envWords env _ hd
  -- the frame `G` holding them in their slots
  let G : Frame := fun y => (ws.take src.fn.params.length).reverse.getD (y - FR) 0
  have hG : EnvWords G env := hEnv G fun i _ => by simp [G]
  have hL1 : (slotArgs G src.fn.params.length).reverse = (ws.take src.fn.params.length).reverse := by
    rw [slotArgs_reverse]
    apply List.ext_getElem (by simp [hlenW])
    intro i h1 h2
    simp only [G, List.getElem_map, List.getElem_range, Nat.add_sub_cancel_left,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  obtain ⟨f, hf⟩ := argsAt_exists x.part.k (slotArgs G src.fn.params.length).reverse
    (by simp [slotArgs]; exact S.six)
  have hpin : ∀ q ∈ RegAlloc.mapOf x.part.passes.maps (x.part.base + x.j) 0,
      EntryPin x.part.k src.fn.params.length q := by
    rw [Part.mapOf_export S.compiled S.ok.exp, S.ok.entry]; exact S.entryPins
  have := S.canon
  obtain ⟨o, clk, hans⟩ := srcPreDom_placed X S.shape S.stack hpin
    (ExportSrc.retsDet_of_canonical src) hsafe hG hf
  have hb : (calleeTm src.fn.body).hb = .copy := by unfold calleeTm; split <;> rfl
  -- the answer's clock and outcome, at a placement that reaches the clock
  have hans' := hans
  simp only [Part.answers, x.part.blocksAt_words S.words, x.part.shared_words S.words,
    oApartSafeWhile_nil (ImpShapeW.lendsNoneAll S.shape)] at hans'
  obtain ⟨f₁, hf₁, ⟨so, root, bytes, hsz, hap, o₀, hr₀⟩, hall⟩ := hans'
  obtain ⟨out, clk', hO, -, hle, hcore⟩ := exportAnswer X S.stack hpin hsafe hG hf₁ hsz hap
  rw [hb] at hle hcore
  obtain ⟨-, hwo, hclk, hrets⟩ := oreturns_unique hr₀ hO
  obtain ⟨o', c', -, hr', -, -, -, ho⟩ := hall so root bytes hsz hap
  obtain ⟨-, hw', -, hrets'⟩ := oreturns_unique hr₀ hr'
  refine ⟨o, clk, Part.answers_args S.compiled S.words X.passes_ne S.len S.shape ?_ ?_ hans, hclk ▸ hle,
    fun hw => ?_⟩
  · simp [argWords_length, Part.exp, Part.sig, S.ar, S.six]
  · -- the export reads its live argument words, which both lists hold
    intro i hi hlive
    rw [S.ar] at hi
    have hv := hA i (by simpa [hlenW] using hi)
    refine ⟨_, by rw [hL1, List.getElem?_eq_getElem (by simpa [hlenW] using hi)], ?_⟩
    rw [← hv]
    have hl' : x.part.k + Compile.x64Args[i]?.getD 0 ∈ RegAlloc.liveAt x.part.passes.lv (x.part.base + x.j) 0 := by
      simpa [List.getD_eq_getElem?_getD] using hlive
    simp [argWords, Part.exp, Part.sig, S.ar, hi, hl', Frame.ofList]
  · -- the outcome holds the Core result
    have K := hcore hw
    refine ⟨by rw [ho, endOf_world, hw', ← hwo]; exact K.world, fun hrun => ?_⟩
    have hrun' : o₀.world.halted = false := by rw [← hwo, K.world]; exact hrun
    have e1 := hrets hrun'
    have e2 := hrets' hrun'
    have := K.running hrun
    have hrun'' : o'.world.halted = false := by rw [hw']; exact hrun'
    rw [ho]
    simp only [ExportSrc.RetAt] at this ⊢
    rw [endOf_rets_running hrun'', e2, ← e1]; exact this

/-- Every compiled export with a source meets its precondition on every entry of its Core
function's safety precondition: the precondition half of the import contract (`ImpSrc.pre`). The
entry's environment gives an answer (`ExportSite.Src.answer`), which is the domain. -/
theorem exportPre {x : ExportSite} {k : Nat} {src : ExportSrc} {entry : RegAlloc.LocMap}
    {imps : List Export} {fn : Lin.Fn} (S : x.Src k src entry imps fn)
    {oracle : Oracle} {ws : List UInt64} {h : Heap} {w : World} {vs : List UInt64}
    (hpre : SafePre src oracle ws h w) (hA : ArgsAt k (cArgWords src.kinds ws) (Frame.ofList vs)) :
    (Export.imp k (x.part.exp imps x.j fn)).pre oracle vs h w := by
  obtain ⟨env, hd, hsafe⟩ := hpre.entry
  obtain ⟨o, clk, ha, -⟩ := S.answer hA hd hsafe
  have hk := S.ok.slot
  subst hk
  exact ⟨o, clk, ha⟩

/-- The answer that the meaning and cost of a compiled export with a source choose agrees with the
one `ExportSite.Src.answer` gives, on the returned words, the world and the clock, and leaves the
entry's bytes, by `Part.answers_agree`. -/
theorem ExportSite.Src.chosen {x : ExportSite} {k : Nat} {src : ExportSrc} {entry : RegAlloc.LocMap}
    {imps : List Export} {fn : Lin.Fn} (S : x.Src k src entry imps fn)
    {oracle : Oracle} {vs : List UInt64} {h : Heap} {w : World} {o : Outcome} {clk : Nat}
    (ha : x.part.answers (imps.map (Export.imp x.part.k)) x.j oracle
        (argWords k (x.part.exp imps x.j fn).sig vs) h w o clk) :
    let A := answerOf (x.part.answers (imps.map (Export.imp x.part.k)) x.j) oracle
      (argWords k (x.part.exp imps x.j fn).sig vs) h w
    A.1.rets = o.rets ∧ A.1.world = o.world ∧ A.2 = clk ∧ ∀ a, A.1.bytes a = h a := by
  intro A
  have hspec : x.part.answers _ x.j oracle _ h w A.1 A.2 := answerOf_spec ⟨o, clk, ha⟩
  obtain ⟨e1, e2, e3, -⟩ := Part.answers_agree S.compiled.toI S.toOpen.passes_ne S.len
    (fun g e he => (S.shape g e he).toImpShape) (by simp [argWords_length, Part.exp, Part.sig])
    (fun y hy => by simp [Part.LentAt, x.part.lent_words S.words, x.part.shared_words S.words] at hy) hspec ha
  obtain ⟨f, hf, ⟨so, root, bytes, hsz, hap, -⟩, hall⟩ := hspec
  obtain ⟨o', c', -, -, -, -, -, ho⟩ := hall so root bytes hsz hap
  exact ⟨e1, e2, e3, fun a => by rw [ho, x.part.lent_words S.words, endOf_bytes_nil]⟩

/-- Every compiled export with a source gives the outcome its Core function gives: the outcome half
of the import contract (`ImpCore`). The chosen answer agrees with the one of
`ExportSite.Src.answer` (`ExportSite.Src.chosen`), whose outcome holds the Core result. -/
theorem exportCore {x : ExportSite} {k : Nat} {src : ExportSrc} {entry : RegAlloc.LocMap}
    {imps : List Export} {fn : Lin.Fn} (S : x.Src k src entry imps fn) :
    ImpCore k src (Export.imp k (x.part.exp imps x.j fn)) := by
  intro oracle ws h w vs env hA hd hsafe hw
  obtain ⟨o, clk, ha, -, hcore⟩ := S.answer hA hd hsafe
  obtain ⟨e1, e2, -, e4⟩ := S.chosen ha
  have K := hcore hw
  refine ⟨?_, fun hrun => ?_, fun hrun a => e4 a⟩
  · show (answerOf (x.part.answers (imps.map (Export.imp x.part.k)) x.j) oracle
      (argWords k (x.part.exp imps x.j fn).sig vs) h w).1.world = _
    rw [e2, K.world, Exp.exec_world]
  · have hrun' : (src.fn.body.exec oracle .nil Millipede.X64.costModel .nil .copy env w).world.halted
        = false := by
      rw [← K.world, ← e2]; exact hrun
    have := K.running hrun'
    rw [Exp.exec_val] at this
    show src.RetAt _ (answerOf (x.part.answers (imps.map (Export.imp x.part.k)) x.j) oracle
      (argWords k (x.part.exp imps x.j fn).sig vs) h w).1
    unfold ExportSrc.RetAt at this ⊢
    rw [e1]; exact this

/-- Every compiled export with a source costs at most the steps of its Core body: the cost half of
the import contract (`ImpCost`). The chosen answer's clock is the one of
`ExportSite.Src.answer` (`ExportSite.Src.chosen`), and the export's cost is that clock. -/
theorem exportCost {x : ExportSite} {k : Nat} {src : ExportSrc} {entry : RegAlloc.LocMap}
    {imps : List Export} {fn : Lin.Fn} (S : x.Src k src entry imps fn) :
    ImpCost k src (Export.imp k (x.part.exp imps x.j fn)) := by
  intro oracle ws h w vs env hA hd hsafe
  obtain ⟨o, clk, ha, hle, -⟩ := S.answer hA hd hsafe
  obtain ⟨-, -, e3, -⟩ := S.chosen ha
  show (answerOf (x.part.answers (imps.map (Export.imp x.part.k)) x.j) oracle
      (argWords k (x.part.exp imps x.j fn).sig vs) h w).2 + x.part.cg x.j - x.part.cg x.j ≤ _
  omega

/-- An import that a link resolves to an earlier module's export has at most six parameters,
because the importer's import can stand for its signature, which fits C's six argument registers,
and the export takes one word per parameter. -/
theorem ImpLink.Ok.six {ms : List (Part × List Export)} {extrasOf : Nat → FnTable}
    (L : SrcLink ms extrasOf) {m : Nat} {P : Part} {imps : List Export} (hm : ms[m]? = some (P, imps))
    {g : Nat} {e : Export} (he : imps[g]? = some e) {sg : Mod.Sig} {l : ImpLink}
    (ok : l.Ok ms extrasOf m P.k sg e) : l.src.fn.params.length ≤ 6 := by
  have := (L.shape m P imps hm g e he).fits.1
  rw [ok.exp] at this
  simpa [Part.exp, Part.sig, ok.ar] using this

/-- In a link whose imports resolve to earlier modules' exports with sources (`SrcLink`), the added
function that each of a module's imports names takes at most six parameters, because the import
stands for its signature, which fits C's six argument registers (`ImpLink.Ok.six`), and the export's
function, which refines the added function (`ImpLink.Ok.refines`), has the same parameters. -/
theorem SrcLink.six (hR : ExportRefines.Statement) {ms : List (Part × List Export)}
    {extrasOf : Nat → FnTable} (L : SrcLink ms extrasOf) {m : Nat} {P : Part} {imps : List Export}
    (hm : ms[m]? = some (P, imps)) {g : Nat} {sg : Mod.Sig} {src : ExportSrc}
    (hsg : P.out.imports[g]? = some sg) (hx : (extrasOf m).get? sg.name = some src.fn) :
    ∃ (e : Export) (l : ImpLink), imps[g]? = some e ∧ l.Ok ms extrasOf m P.k sg e ∧
      src.fn.Refines l.src.fn ∧ src.fn.params.length ≤ 6 := by
  obtain ⟨e, he⟩ : ∃ e, imps[g]? = some e := ⟨_, List.getElem?_eq_getElem (by
    rw [L.len m P imps hm]; exact (List.getElem?_eq_some_iff.1 hsg).1)⟩
  obtain ⟨l, ok⟩ := L.resolves m P imps hm g e sg he hsg
  obtain ⟨f, hf, R⟩ := ok.refines hR
  rw [hf] at hx; cases hx
  exact ⟨e, l, he, ok, R, by rw [← R.params]; exact ok.six L hm he⟩

/-- In a link whose imports resolve to earlier modules' exports with sources (`SrcLink`), every
module's import pins its parameters, of which it has at most six, because the exporting module's
compile pins them (`ExportSite.Ok.entryPin`) and the importer's link bounds them by six
(`SrcLink.six`). The module need not come from a driver's split. -/
theorem SrcLink.pinned (hR : ExportRefines.Statement) {ms : List (Part × List Export)}
    {extrasOf : Nat → FnTable} (L : SrcLink ms extrasOf) (m : Nat) (P : Part) (imps : List Export)
    (hm : ms[m]? = some (P, imps)) : ImpsPinned P.k (extrasOf m) P.out.imports := by
  intro g sg src hsg hx
  obtain ⟨_, l, _, ok, R, six⟩ := L.six hR hm hsg hx
  rw [← R.params] at six ⊢
  exact ⟨ok.site.entryPin ok.words.slot.wordRet six, six⟩

/-- In a link whose imports resolve to earlier modules' exports with sources (`SrcLink`), every
module's imports meet their contracts `ImpsFromSrc`, declare stacks that hold their functions'
frame data (`ImpsBlock`) and declare the stacks their signatures record (`ImpsSigStack`).

The proof is by induction over link order. An import resolves to an earlier module's export, whose
own imports meet the three facts by the induction, so the export has a source (`ExportSite.Src`),
which gives the three halves of the import's contract (`exportPre`, `exportCore`, `exportCost`).
The exporter's imports declare their recorded stacks, so the export declares the stack its
signature records (`Part.sig_stack_eq`), which holds the importer's block (`ImpLink.Ok.frame`). -/
theorem SrcLink.imps (hR : ExportRefines.Statement) {ms : List (Part × List Export)}
    {extrasOf : Nat → FnTable} (L : SrcLink ms extrasOf) :
    ∀ (m : Nat) (P : Part) (imps : List Export), ms[m]? = some (P, imps) →
      ImpsFromSrc P.k (extrasOf m) P.out.imports (imps.map (Export.imp P.k)) ∧
      ImpsBlock (extrasOf m) P.out.imports (imps.map (Export.imp P.k)) ∧
      ImpsSigStack P.out.imports imps := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m IH =>
  intro P imps hm
  -- each import is an earlier module's export with a source, which declares its recorded stack
  have hsrc : ∀ (g : Nat) (e : Export) (sg : Mod.Sig), imps[g]? = some e → P.out.imports[g]? = some sg →
      ∃ l : ImpLink, l.Ok ms extrasOf m P.k sg e ∧ l.site.Src P.k l.src sg.entry l.imps l.fn ∧
        e.sig.stack = sg.stack := by
    intro g e sg he hsg
    obtain ⟨l, ok⟩ := L.resolves m P imps hm g e sg he hsg
    obtain ⟨hI, hB, hE⟩ := IH l.m (L.before hm hsg ok) l.site.part l.imps ok.get
    have hP := SrcLink.pinned hR L l.m l.site.part l.imps ok.get
    rw [← ok.extras] at hI hB hP
    have six := ok.six L hm he
    have hst : e.sig.stack = sg.stack := by
      rw [ok.exp, ← ok.sig]
      exact Part.sig_stack_eq ok.site.run (L.len l.m _ _ ok.get) hE ok.site.exp
    exact ⟨l, ok, ⟨ok.site, L.compiled l.m _ _ ok.get, ok.words.slot, ok.partWords, hI, L.shape l.m _ _ ok.get, L.len l.m _ _ ok.get,
      ok.fn, ok.words.canon, ok.ar, six, ok.site.entryPin ok.words.slot.wordRet six, hP, hB⟩, hst⟩
  refine ⟨fun g im sg him hsg => ?_, fun g im sg f him hsg hf => ?_, fun g e sg he hsg => by
    obtain ⟨-, -, -, hst⟩ := hsrc g e sg he hsg; exact hst⟩
  all_goals
    simp only [List.getElem?_map, Option.map_eq_some_iff] at him
    obtain ⟨e, he, rfl⟩ := him
    obtain ⟨l, ok, S, hst⟩ := hsrc g e sg he hsg
  · -- the export's contract, moved to the importer's function, which it refines
    rw [ok.exp]
    obtain ⟨f, hf, R⟩ := ok.refines hR
    obtain ⟨src₀, rfl, hI⟩ := ImpSrc.of_refine
      ⟨ok.words.slot, fun _ _ _ _ _ => exportPre S, exportCore S, exportCost S⟩ R
    exact ⟨src₀, hf, hI⟩
  · -- the recorded stack holds the importer's block, and the import's stack is it in whole words
    have hb := ok.frame f hf
    show _ ≤ 8 * ((e.sig.stack - 1) / 8 + 1)
    omega

/-- In a link whose imports resolve to earlier modules' exports with sources (`SrcLink`), every
module's imports meet their contracts `ImpsFromSrc` (`SrcLink.imps`). -/
theorem SrcLink.impsFromSrc (hR : ExportRefines.Statement) {ms : List (Part × List Export)}
    {extrasOf : Nat → FnTable} (L : SrcLink ms extrasOf) (m : Nat) (P : Part) (imps : List Export)
    (hm : ms[m]? = some (P, imps)) :
    ImpsFromSrc P.k (extrasOf m) P.out.imports (imps.map (Export.imp P.k)) :=
  (SrcLink.imps hR L m P imps hm).1

/-- An answer of a module's own function, with imports that extend the caller's events, extends the
entry world's events. The answer's placement gives an open run that returns with the outcome's world
and whose calls of imports meet their preconditions, so its events only grow (`CallsMeet.events`). -/
theorem Part.answers_events {P : Part} {I : List Imp} {j : Nat} {oracle : Oracle}
    {vs : List UInt64} {h : Heap} {w : World} {o : Outcome} {clk : Nat} (hI : ImpsExtend I)
    (ha : P.answers I j oracle vs h w o clk) : w.events <+: o.world.events := by
  obtain ⟨f, -, ⟨so, root, bytes, hsz, hap, -⟩, hall⟩ := ha
  obtain ⟨o', -, -, ⟨n, s, hrun, -, -, hsw, -⟩, hC, -, -, rfl⟩ := hall so root bytes hsz hap
  have := CallsMeet.events hI hC (a := 0) (by rw [Sem.run_zero]) n s (by rw [Nat.zero_add]; exact hrun)
  simpa [Outcome.keep, ← hsw, linEntry] using this

/-- In a link whose imports resolve to earlier modules' exports (`SrcLink`), every module's imports
extend the caller's events when called on their preconditions. The proof is by induction over link
order: an import is an earlier module's export, whose precondition is its domain, so the meaning's
chosen answer is an answer (`answerOf_spec`), which extends the events because the exporting
module's own imports do (`Part.answers_events`). -/
theorem SrcLink.impsExtend {ms : List (Part × List Export)} {extrasOf : Nat → FnTable}
    (L : SrcLink ms extrasOf) :
    ∀ (m : Nat) (P : Part) (imps : List Export), ms[m]? = some (P, imps) →
      ImpsExtend (imps.map (Export.imp P.k) : ImpMap) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m IH =>
  intro P imps hm g im him oracle vs h w _ hpre
  simp only [Imp.ofList_apply, List.getElem?_map, Option.map_eq_some_iff] at him
  obtain ⟨e, he, rfl⟩ := him
  -- the import's signature, which the link resolves to an earlier module's export
  obtain ⟨sg, hsg⟩ : ∃ sg, P.out.imports[g]? = some sg := ⟨_, List.getElem?_eq_getElem (by
    show g < P.base; rw [← L.len m P imps hm]; exact (List.getElem?_eq_some_iff.1 he).1)⟩
  obtain ⟨l, ok⟩ := L.resolves m P imps hm g e sg he hsg
  have hIH := IH l.m (L.before hm hsg ok) l.site.part l.imps ok.get
  rw [ok.exp] at hpre ⊢
  exact Part.answers_events hIH (answerOf_spec hpre)

end Millipede.Comp.X64
