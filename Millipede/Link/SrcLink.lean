module

public import Millipede.Link.SrcOpenLower
public import Millipede.Link.LinkCalls

@[expose] public section

/-!
# Import contracts from the exporting modules' own compiles

A module compiled on its own relies on a contract for each import (`ImpSrc`): the import's
precondition holds wherever the safety precondition of its Core function does, and its outcome is
that function's result. This file discharges the precondition half from the exporting module's own
compile, with no closed run of a whole program, and carries it along a link in link order.

Theorem map:
- `ExportSite.Ok.impPre`: the export of a compiled module, as the link presents it, meets the
  precondition half of `ImpSrc`. Its open call from the importer's frame ends with its calls of
  imports meeting their preconditions (`srcPreRuns`), the frame agrees at the export's live
  locations with one that holds the contract's argument words, from which the call ends as well
  (`oreturns_move`), and `Part.dom_of_ends` gives the domain, which is the precondition.
- `SrcLink.impsFromSrc`: in a link whose every import resolves to an earlier module's export with
  a source (`SrcLink`), every module's imports meet `ImpsFromSrc`, by induction over link order
  with `ExportSite.Ok.impPre`. The outcome half of each import's contract (`ImpCore`) is a
  hypothesis of the link; `ExportCore.Statement` states it for every compiled export.
- `SrcLink.exportDom`: an export of a module of such a link lies in its domain on every entry that
  meets its safety precondition with room for its frame, by `srcPreDom`.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- The export at site `x` of a compiled module, as the link presents it with the imports `imps`
in a program whose data region is the `M` bytes at `D`, meets its precondition wherever its
source's safety precondition holds with a region base that has room for its frame, when the C
argument words and the base sit in the argument registers of the frame `vs`. This is the
precondition half of the import contract `ImpSrc`, from the exporting module's own compile.

The open call from `vs` ends with its calls of imports meeting their preconditions (`srcPreRuns`).
The contract reads the frame through `argWords`, so a frame that holds those words agrees with `vs`
at every location live at the export's entry, the call ends from it as well (`oreturns_move`),
and `Part.dom_of_ends` gives the domain, which is the export's precondition. -/
theorem ExportSite.Ok.impPre {x : ExportSite} {k : Nat} {src : ExportSrc} {entry : RegAlloc.LocMap}
    (hx : x.Ok k src entry) (hslot : src.SlotWords) {D : UInt64} {M : Nat}
    (hD : D.toNat + M < 2 ^ 64) {imps : List Export}
    (hI : ImpsFromSrc x.part.k D M x.extras x.part.out.imports (imps.map (Export.imp x.part.k)))
    (hshape : ∀ g e, imps[g]? = some e → ImpShape D M x.part.k (Compile.x64C x.part.o) x.part.out g e)
    (hlen : imps.length = x.part.base) {fn : Lin.Fn} (hfn : x.part.passes.p[x.j]? = some fn) :
    ∀ oracle (ws : List UInt64) (base : UInt64) h w (vs : List UInt64),
      SafePre src D M oracle ws h w → BaseRoom src D M base →
      ArgsAt k (cArgWords src.kinds ws ++ [base]) (Frame.ofList vs) →
      (Export.imp k (x.part.exp D M imps x.j fn)).pre oracle D vs h w := by
  intro oracle ws base h w vs hpre hroom hA
  obtain rfl := hx.slot
  have hwords : src.words ≤ 5 := by rw [hslot.words]; exact (hx.pins hslot).2
  have C := hx.compiled
  -- the open call from `vs` ends and its calls of imports meet their preconditions
  obtain ⟨n, s, hn, hs, hM⟩ := srcPreRuns x.o x.modOf x.top x.extras x.p x.parts x.part src x.j x.sig
    D M imps hx.split hx.mem C hx.get hx.coh hslot hx.exp hx.name hx.stub hD hI hshape hlen hwords
    oracle ws base h w hpre hroom _ hA
  -- a frame holding the contract's argument words agrees with `vs` at the live locations
  have har := C.ar x.j fn hfn (Part.exported_of C hx.exp hx.stub hfn)
  obtain ⟨f, hArgs⟩ := argsAt_exists x.part.k
    (argWords x.part.k (x.part.exp D M imps x.j fn).sig D vs) (by rw [argWords_length]; exact har.2)
  have hne : x.part.passes.p ≠ [] := by rintro hp; simp [hp] at hfn
  obtain ⟨hlv, hIF⟩ := x.part.viewFlex C hne hlen hshape
  have hag : ∀ y ∈ RegAlloc.liveAt x.part.passes.lv (x.part.base + x.j) 0, Frame.ofList vs y = f y := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := C.live x.j y hy
    rw [hArgs i (by rw [argWords_length]; exact hi), argWords_getElem]
    have hr : (x.part.exp D M imps x.j fn).sig.reads i = true := by
      simpa [Part.exp, Part.sig, List.getD_eq_getElem?_getD] using hy
    simp [hr, Frame.ofList]
  -- the call ends from that frame, which is the domain
  obtain ⟨o, hR⟩ := oreturns_of_final hn hs
  obtain ⟨⟨n', s', hn', -, -, -, hend⟩, hC'⟩ := oreturns_move hlv hIF hag hR hM
  exact Part.dom_of_ends hArgs hn' (hend.imp id fun ⟨fn₁, a, b, c, _⟩ => ⟨fn₁, a, b, c⟩) hC'

/-- Where an import of a link resolves: the number `m` of the module that exports it, that
module's compile and export (`site`), its imports `imps`, the export's function `fn` after the
passes, its Core source `src` and its memory need `need`. This is data the link's proof reads. -/
structure ImpLink where
  /-- the exporting module's number in link order -/
  m : Nat
  /-- the exporting module's compile and the export's place in it -/
  site : ExportSite
  /-- the exporting module's imports -/
  imps : List Export
  /-- the export's function after the passes -/
  fn : Lin.Fn
  /-- the export's Core source -/
  src : ExportSrc
  /-- the export's memory need -/
  need : Nat

/-- The import `e` of module `m` of the link `ms`, whose signature is `sg` and whose frames start
at slot `k`, is the export at `l` of an earlier module, compiled from its own source with the added
functions `extrasOf l.m`, and the importer's added functions hold the same Core function under the
signature's name. Its outcome is that function's result (`ImpCore`), which no lemma proves yet
(`ExportCore.Statement`). This is proof-only evidence. -/
structure ImpLink.Ok (l : ImpLink) (D : UInt64) (M : Nat) (ms : List (Part × List Export))
    (extrasOf : Nat → FnTable) (m k : Nat) (sg : Mod.Sig) (e : Export) : Prop where
  /-- the exporting module comes earlier in link order -/
  before : l.m < m
  /-- it is module `l.m` of the link, with imports `l.imps` -/
  get : ms[l.m]? = some (l.site.part, l.imps)
  /-- it was compiled with the added functions the link records for it -/
  extras : l.site.extras = extrasOf l.m
  /-- the export is the compiled export of `l.src` with the import signature's entry map -/
  site : l.site.Ok k l.src sg.entry
  /-- its parameters are words kept in frame slots -/
  slot : l.src.SlotWords
  /-- its function after the passes -/
  fn : l.site.part.passes.p[l.site.j]? = some l.fn
  /-- the link's import is that export -/
  exp : e = l.site.part.exp D M l.imps l.site.j l.fn
  /-- the importer's added functions hold the export's Core function under the signature's name -/
  named : (extrasOf m).get? sg.name = some l.src.fn
  /-- the export's outcome is its Core function's result -/
  core : ImpCore k D M l.src l.need (Export.imp k e)

/-- A link `ms` of modules in link order, each with its imports, whose data region is the `M`
bytes at `D` and whose module `m` was compiled with the added functions `extrasOf m`: every import
can stand for its signature and resolves to an earlier module's export with a source (`ImpLink`).
This is proof-only evidence. -/
structure SrcLink (D : UInt64) (M : Nat) (ms : List (Part × List Export)) (extrasOf : Nat → FnTable) :
    Prop where
  /-- the data region lies below `2^64` -/
  region : D.toNat + M < 2 ^ 64
  /-- each module has one import per imported signature -/
  len : ∀ (m : Nat) (P : Part) (imps : List Export), ms[m]? = some (P, imps) → imps.length = P.base
  /-- each import can stand for its signature -/
  shape : ∀ (m : Nat) (P : Part) (imps : List Export), ms[m]? = some (P, imps) →
    ∀ g e, imps[g]? = some e → ImpShape D M P.k (Compile.x64C P.o) P.out g e
  /-- each import resolves to an earlier module's export with a source -/
  resolves : ∀ (m : Nat) (P : Part) (imps : List Export), ms[m]? = some (P, imps) →
    ∀ (g : Nat) (e : Export) (sg : Mod.Sig), imps[g]? = some e →
    P.out.imports[g]? = some sg → ∃ l : ImpLink, l.Ok D M ms extrasOf m P.k sg e

/-- Every compiled export with a slot-word source, whose module's imports meet their contracts,
gives the outcome its Core function gives: the outcome half of the import contract (`ImpCore`).
The lowering's simulation of the body relates the open Flat run's end to the Core result, but no
lemma yet carries that relation through linearization and the passes to the export's meaning. -/
def ExportCore.Statement : Prop :=
  ∀ (x : ExportSite) (k : Nat) (src : ExportSrc) (entry : RegAlloc.LocMap) (D : UInt64) (M : Nat)
    (imps : List Export) (fn : Lin.Fn),
    x.Ok k src entry → src.SlotWords → D.toNat + M < 2 ^ 64 →
    ImpsFromSrc x.part.k D M x.extras x.part.out.imports (imps.map (Export.imp x.part.k)) →
    (∀ g e, imps[g]? = some e → ImpShape D M x.part.k (Compile.x64C x.part.o) x.part.out g e) →
    imps.length = x.part.base → x.part.passes.p[x.j]? = some fn →
    ∃ need, ImpCore k D M src need (Export.imp k (x.part.exp D M imps x.j fn))

/-- In a link whose imports resolve to earlier modules' exports with sources (`SrcLink`), every
module's imports meet their contracts `ImpsFromSrc`, with no closed run of a whole program.

The proof is by induction over link order. An import resolves to an earlier module's export, whose
own imports meet their contracts by the induction, so its precondition half follows from its
source's safety precondition (`ExportSite.Ok.impPre`), and its outcome half is the link's. -/
theorem SrcLink.impsFromSrc {D : UInt64} {M : Nat} {ms : List (Part × List Export)}
    {extrasOf : Nat → FnTable} (L : SrcLink D M ms extrasOf) :
    ∀ (m : Nat) (P : Part) (imps : List Export), ms[m]? = some (P, imps) →
      ImpsFromSrc P.k D M (extrasOf m) P.out.imports (imps.map (Export.imp P.k)) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m IH =>
  intro P imps hm g im sg him hsg
  simp only [List.getElem?_map, Option.map_eq_some_iff] at him
  obtain ⟨e, he, rfl⟩ := him
  obtain ⟨l, ok⟩ := L.resolves m P imps hm g e sg he hsg
  -- the exporter's imports meet their contracts, earlier in link order
  have hI := IH l.m ok.before l.site.part l.imps ok.get
  rw [← ok.extras] at hI
  have hpre := ok.site.impPre ok.slot L.region hI (L.shape l.m _ _ ok.get) (L.len l.m _ _ ok.get) ok.fn
  rw [← ok.exp] at hpre
  exact ⟨l.src, l.need, ok.named, ⟨ok.slot, hpre, ok.core⟩, l.site, ok.site⟩

/-- An export of module `m` of a link whose imports resolve to earlier modules' exports with
sources lies in its domain on every entry that meets its safety precondition with room for its
frame. The module's imports meet their contracts (`SrcLink.impsFromSrc`), so `srcPreDom` applies. -/
theorem SrcLink.exportDom {D : UInt64} {M : Nat} {ms : List (Part × List Export)}
    {extrasOf : Nat → FnTable} (L : SrcLink D M ms extrasOf) {m : Nat} {imps : List Export}
    {x : ExportSite} {src : ExportSrc} {entry : RegAlloc.LocMap} (hm : ms[m]? = some (x.part, imps))
    (hext : x.extras = extrasOf m) (hx : x.Ok x.part.k src entry) (hslot : src.SlotWords) :
    ∀ oracle b (ws : List UInt64) (base : UInt64) h w, SafePre src D M oracle ws h w →
      BaseRoom src D M base →
      x.part.Dom D M (imps.map (Export.imp x.part.k)) x.j oracle b (cArgWords src.kinds ws ++ [base]) h w := by
  have hI := L.impsFromSrc m x.part imps hm
  rw [← hext] at hI
  exact srcPreDom x.o x.modOf x.top x.extras x.p x.parts x.part src x.j x.sig D M imps hx.split hx.mem
    hx.compiled hx.get hx.coh hslot hx.exp hx.name hx.stub L.region hI (L.shape m _ _ hm)
    (L.len m _ _ hm) (by rw [hslot.words]; exact (hx.pins hslot).2)

end Millipede.Comp.X64
