module

public import Millipede.Link.SrcOpenLower
public import Millipede.Link.LinkCalls

@[expose] public section

/-!
# Import contracts from the exporting modules' own compiles

A module compiled on its own relies on a contract for each import (`ImpSrc`): the import's
precondition holds wherever the safety precondition of its Core function does, its outcome is that
function's result, and it costs at most that function's steps. This file discharges the three parts from the exporting module's own compile,
with no closed run of a whole program, and carries them along a link in link order.

Theorem map:
- `ExportSite.Ok.impPre`: the export of a compiled module, as the link presents it, meets the
  precondition half of `ImpSrc`. Its open call from the importer's frame ends with its calls of
  imports meeting their preconditions (`srcPreRuns`), the frame agrees at the export's live
  locations with one that holds the contract's argument words (`ExportSite.Ok.agreeArgs`), from
  which the call ends as well (`oreturns_move`), and `Part.dom_of_ends` gives the domain, which is
  the precondition.
- `ExportSite.Ok.answer`: the import's meaning and cost are the answer of the export's open call
  from the importer's frame. The call ends within the Core body's steps with an outcome that gives
  the Core result (`srcPreReturns`), the import's meaning picks an answer of the call from a frame
  that agrees at the live locations, and `oreturns_unique` makes it the same end.
- `exportCore` proves `ExportCore.Statement`, the outcome half `ImpCore`, from `ExportSite.Ok.answer`
  and `ExportSrc.RetAt.congr`; `exportCost` proves `ExportCost.Statement`, the cost half `ImpCost`.
- `SrcLink.impsFromSrc`: in a link whose every import resolves to an earlier module's export with
  a source (`SrcLink`), every module's imports meet `ImpsFromSrc`, by induction over link order
  with `ExportSite.Ok.impPre`, `exportCore` and `exportCost`.
- `SrcLink.exportDom`: an export of a module of such a link lies in its domain on every entry that
  meets its safety precondition with room for its frame, by `srcPreDom`.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- A frame that holds the argument words which the export at site `x` reads from the frame `vs`
agrees with `vs` at every location live at the export's entry, because the export reads exactly
the words at its live argument locations. -/
theorem ExportSite.Ok.agreeArgs {x : ExportSite} {k : Nat} {src : ExportSrc} {entry : RegAlloc.LocMap}
    (hx : x.Ok k src entry) {D : UInt64} {M : Nat} {imps : List Export} {fn : Lin.Fn}
    {vs : List UInt64} {f : Frame}
    (hArgs : ArgsAt x.part.k (argWords x.part.k (x.part.exp D M imps x.j fn).sig D vs) f) :
    ∀ y ∈ RegAlloc.liveAt x.part.passes.lv (x.part.base + x.j) 0, Frame.ofList vs y = f y := by
  intro y hy
  obtain ⟨i, hi, rfl⟩ := hx.compiled.live x.j y hy
  rw [hArgs i (by rw [argWords_length]; exact hi), argWords_getElem]
  have hr : (x.part.exp D M imps x.j fn).sig.reads i = true := by
    simpa [Part.exp, Part.sig, List.getD_eq_getElem?_getD] using hy
  simp [hr, Frame.ofList]

/-- The return convention of an export holds of an outcome with the same returned words and the
same bytes where the result is kept in memory. -/
theorem ExportSrc.RetAt.congr {src : ExportSrc} {bp : Nat} {v : src.fn.ret.carrier} {out out' : Outcome}
    (hr : src.RetAt bp v out) (hrets : out'.rets = out.rets)
    (hb : ∀ i, i < src.fn.ret.size →
      out'.bytes (UInt64.ofNat (bp + (callFrame src.fn.body).paramBytes + i)) =
        out.bytes (UInt64.ofNat (bp + (callFrame src.fn.body).paramBytes + i))) :
    src.RetAt bp v out' := by
  unfold ExportSrc.RetAt at hr ⊢
  rw [hrets, Flat.rd_congr hb]; exact hr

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
  have hag := hx.agreeArgs hArgs
  -- the call ends from that frame, which is the domain
  obtain ⟨o, hR⟩ := oreturns_of_final hn hs
  obtain ⟨⟨n', s', hn', -, -, -, hend⟩, hC'⟩ := oreturns_move hlv hIF hag hR hM
  exact Part.dom_of_ends hArgs hn' (hend.imp id fun ⟨fn₁, a, b, c, _⟩ => ⟨fn₁, a, b, c⟩) hC'

/-- Where an import of a link resolves: the number `m` of the module that exports it, that
module's compile and export (`site`), its imports `imps`, the export's function `fn` after the
passes and its Core source `src`. This is data the link's proof reads. -/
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

/-- The import `e` of module `m` of the link `ms`, whose signature is `sg` and whose frames start
at slot `k`, is the export at `l` of an earlier module, compiled from its own source with the added
functions `extrasOf l.m`, and the importer's added functions hold the same Core function under the
signature's name. This is proof-only evidence. -/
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
gives the outcome its Core function gives: the outcome half of the import contract (`ImpCore`). -/
def ExportCore.Statement : Prop :=
  ∀ (x : ExportSite) (k : Nat) (src : ExportSrc) (entry : RegAlloc.LocMap) (D : UInt64) (M : Nat)
    (imps : List Export) (fn : Lin.Fn),
    x.Ok k src entry → src.SlotWords → D.toNat + M < 2 ^ 64 →
    ImpsFromSrc x.part.k D M x.extras x.part.out.imports (imps.map (Export.imp x.part.k)) →
    (∀ g e, imps[g]? = some e → ImpShape D M x.part.k (Compile.x64C x.part.o) x.part.out g e) →
    imps.length = x.part.base → x.part.passes.p[x.j]? = some fn →
    ∃ need, ImpCore k D M src need (Export.imp k (x.part.exp D M imps x.j fn))

/-- The outcome and the cost that the import standing for the export at site `x` gives on an entry
of its contract are the answer of the export's open call from the importer's frame `vs`: the
outcome is that answer's outcome `o₁`, kept to the data region, whose memory, world and running
words are those of the end `out` of the open call from `vs`; the cost is the call's clock `clk`,
within the Core body's steps; and from a running entry `out` gives the Core result (`CoreOut`).

The open call from `vs` ends with an outcome that gives the Core result (`srcPreReturns`). The
import's meaning and cost are those of the answer that `answerOf` picks among the answers of the
export's open call, which exist (`Part.dom_of_ends`). Each answer comes from a frame that agrees
with `vs` at the export's live locations (`ExportSite.Ok.agreeArgs`), so the call from `vs` ends
there too (`oreturns_move`) and with the same memory, world, clock and words (`oreturns_unique`). -/
theorem ExportSite.Ok.answer {x : ExportSite} {k : Nat} {src : ExportSrc} {entry : RegAlloc.LocMap}
    {D : UInt64} {M : Nat} {imps : List Export} {fn : Lin.Fn} (hx : x.Ok k src entry)
    (hslot : src.SlotWords) (hD : D.toNat + M < 2 ^ 64)
    (hI : ImpsFromSrc x.part.k D M x.extras x.part.out.imports (imps.map (Export.imp x.part.k)))
    (hshape : ∀ g e, imps[g]? = some e → ImpShape D M x.part.k (Compile.x64C x.part.o) x.part.out g e)
    (hlen : imps.length = x.part.base) (hfn : x.part.passes.p[x.j]? = some fn)
    {oracle : Oracle} {ws : List UInt64} {base : UInt64} {h : Heap} {w : World} {vs : List UInt64}
    {env : Env src.fn.params} (hA : ArgsAt k (cArgWords src.kinds ws ++ [base]) (Frame.ofList vs))
    (hroom : BaseRoom src D M base) (hd : ArgsDenote D M h env src.kinds (ws.take src.words))
    (hsafe : src.fn.body.safe oracle .nil env w) :
    ∃ (o₁ out : Outcome) (clk : Nat),
      (Export.imp k (x.part.exp D M imps x.j fn)).mean oracle D vs h w = o₁.keep D M h ∧
      (Export.imp k (x.part.exp D M imps x.j fn)).cost oracle D vs h w = clk ∧
      o₁.bytes = out.bytes ∧ o₁.world = out.world ∧ (out.world.halted = false → o₁.rets = out.rets) ∧
      clk ≤ (src.fn.body.exec oracle .nil Millipede.X64.costModel .nil .copy env w).steps ∧
      (w.halted = false → CoreOut src base.toNat h
        (src.fn.body.exec oracle .nil Millipede.X64.costModel .nil (calleeTm src.fn.body).hb env w) out) := by
  obtain rfl := hx.slot
  have hwords : src.words ≤ 5 := by rw [hslot.words]; exact (hx.pins hslot).2
  have C := hx.compiled
  -- the open call from `vs` ends with an outcome that gives the Core result
  obtain ⟨out, clk, hR, hM, hclk, hcore⟩ := srcPreReturns x.o x.modOf x.top x.extras x.p x.parts x.part
    src x.j x.sig D M imps hx.split hx.mem C hx.get hx.coh hslot hx.exp hx.name hx.stub hD hI hshape hlen
    hwords oracle ws base h w env hd hsafe hroom _ hA
  have hne : x.part.passes.p ≠ [] := by rintro hp; simp [hp] at hfn
  obtain ⟨hlv, hIF⟩ := x.part.viewFlex C hne hlen hshape
  -- the export's open call has an answer on the words that the import reads
  have har := C.ar x.j fn hfn (Part.exported_of C hx.exp hx.stub hfn)
  obtain ⟨f, hArgs⟩ := argsAt_exists x.part.k
    (argWords x.part.k (x.part.exp D M imps x.j fn).sig D vs) (by rw [argWords_length]; exact har.2)
  obtain ⟨⟨n, s, hn, -, -, -, hend⟩, hC'⟩ := oreturns_move hlv hIF (hx.agreeArgs hArgs) hR hM
  have hdom := Part.dom_of_ends
    (b := (x.part.exp D M imps x.j fn).sig.baseOfArgs D (argWords x.part.k (x.part.exp D M imps x.j fn).sig D vs))
    hArgs hn (hend.imp id fun ⟨fn₁, a, b, c, _⟩ => ⟨fn₁, a, b, c⟩) hC'
  -- the answer that the meaning picks is the end of the call from `vs`
  obtain ⟨f₁, o₁, hArgs₁, hR₁, -, -, hchosen⟩ := answerOf_spec hdom
  obtain ⟨hR', -⟩ := oreturns_move hlv hIF (hx.agreeArgs hArgs₁) hR hM
  obtain ⟨hbytes, hworld, hclk₁, hrets⟩ := oreturns_unique hR' hR₁
  have hhb : (calleeTm src.fn.body).hb = .copy := by unfold calleeTm; split <;> rfl
  rw [hhb] at hclk
  refine ⟨o₁, out, clk, hchosen, ?_, hbytes, hworld, hrets, hclk, hcore⟩
  -- the cost is the picked answer's clock: the signature's bound less the part the caller pays
  first
    | (show (answerOf _ oracle _ _ h w).2 + x.part.cg x.j - x.part.cg x.j = clk
       rw [Nat.add_sub_cancel]; exact hclk₁)
    | (simp only [Export.imp, Part.exp, Part.sig, Answers.cost, Nat.add_sub_cancel]; exact hclk₁)

/-- Every compiled export with a slot-word source, whose module's imports meet their contracts,
gives the outcome its Core function gives (`ImpCore`), with the whole data region above the base as
its scratch memory. The import's meaning is the picked answer `o₁` kept to the data region, which
holds the call's bytes there (`ExportSite.Ok.answer`); the call keeps the bytes below the base, and
the return convention carries over to `o₁` (`ExportSrc.RetAt.congr`). -/
theorem exportCore : ExportCore.Statement := by
  intro x k src entry D M imps fn hx hslot hD hI hshape hlen hfn
  refine ⟨M, fun oracle ws base h w vs env hA hroom hd hsafe hw => ?_⟩
  obtain ⟨o₁, out, -, hmean, -, hbytes, hworld, hrets, -, hcore⟩ :=
    hx.answer hslot hD hI hshape hlen hfn hA hroom hd hsafe
  have K := hcore hw
  rw [hmean]
  -- inside the data region the picked outcome holds the call's bytes
  have hin : ∀ y : UInt64, D.toNat ≤ y.toNat → y.toNat < D.toNat + M → (o₁.keep D M h).bytes y = out.bytes y := by
    intro y h1 h2
    have hc : (y - D).toNat < M := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 h1)]; omega
    simp only [Outcome.keep, hc, ↓reduceIte, hbytes]
  have hroom' := hroom
  unfold BaseRoom at hroom'
  have hwd : (src.fn.body.exec oracle .nil Millipede.X64.costModel .nil (calleeTm src.fn.body).hb env w).world =
      (src.fn.body.denote oracle .nil env w).2 := Exp.exec_world _ _ _ _ _
  have hvd : (src.fn.body.exec oracle .nil Millipede.X64.costModel .nil (calleeTm src.fn.body).hb env w).val =
      (src.fn.body.denote oracle .nil env w).1 := Exp.exec_val _ _ _ _ _
  refine ⟨by
      show o₁.world = _
      rw [hworld, K.world, hwd], fun hrun => ?_, fun hrun a ha => ?_⟩
  all_goals
    have hout0 : out.world.halted = false := by rw [← hworld]; exact hrun
    have hr0 := hout0
    rw [K.world] at hr0
    obtain ⟨hret, hkeep⟩ := K.running hr0
  · -- the value by the return convention, read inside the data region
    rw [← hvd]
    refine hret.congr (hrets hout0) fun i hi => hin _ ?_ ?_
    all_goals
      dsimp only
      rw [UInt64.toNat_ofNat_of_lt' (by rw [show UInt64.size = 2 ^ 64 from rfl]; omega)]
      omega
  · -- a byte below the base is the call's, which keeps it, and one above the region is kept
    simp only [Outcome.keep]
    split
    · rename_i hy
      rcases ha with ha | ha
      · rw [hbytes]
        have := hkeep a.toNat ha
        simpa using this
      · have hle : D ≤ a := UInt64.le_iff_toNat_le.2 (by omega)
        rw [UInt64.toNat_sub_of_le _ _ hle] at hy
        omega
    · rfl

/-- Every compiled export with a slot-word source, whose module's imports meet their contracts,
costs at most the steps of its Core body (`ImpCost`), the cost half of the import contract. -/
def ExportCost.Statement : Prop :=
  ∀ (x : ExportSite) (k : Nat) (src : ExportSrc) (entry : RegAlloc.LocMap) (D : UInt64) (M : Nat)
    (imps : List Export) (fn : Lin.Fn),
    x.Ok k src entry → src.SlotWords → D.toNat + M < 2 ^ 64 →
    ImpsFromSrc x.part.k D M x.extras x.part.out.imports (imps.map (Export.imp x.part.k)) →
    (∀ g e, imps[g]? = some e → ImpShape D M x.part.k (Compile.x64C x.part.o) x.part.out g e) →
    imps.length = x.part.base → x.part.passes.p[x.j]? = some fn →
    ImpCost k D M src (Export.imp k (x.part.exp D M imps x.j fn))

/-- A compiled export's cost is the clock of its open call, which the lowering's simulation bounds
by the Core body's steps when each import costs at most its own Core body's steps
(`ExportSite.Ok.answer`). -/
theorem exportCost : ExportCost.Statement := by
  intro x k src entry D M imps fn hx hslot hD hI hshape hlen hfn oracle ws base h w vs env hA hroom hd hsafe
  obtain ⟨-, -, clk, -, hcost, -, -, -, hle, -⟩ := hx.answer hslot hD hI hshape hlen hfn hA hroom hd hsafe
  rw [hcost]; exact hle

/-- In a link whose imports resolve to earlier modules' exports with sources (`SrcLink`), every
module's imports meet their contracts `ImpsFromSrc`, with no closed run of a whole program.

The proof is by induction over link order. An import resolves to an earlier module's export, whose
own imports meet their contracts by the induction, so its precondition half follows from its
source's safety precondition (`ExportSite.Ok.impPre`), its outcome half from `exportCore` and its
cost half from `exportCost`. -/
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
  obtain ⟨need, hcore⟩ := exportCore l.site P.k l.src sg.entry D M l.imps l.fn ok.site ok.slot L.region hI
    (L.shape l.m _ _ ok.get) (L.len l.m _ _ ok.get) ok.fn
  have hcost := exportCost l.site P.k l.src sg.entry D M l.imps l.fn ok.site ok.slot L.region hI
    (L.shape l.m _ _ ok.get) (L.len l.m _ _ ok.get) ok.fn
  rw [← ok.exp] at hpre hcore hcost
  exact ⟨l.src, need, ok.named, ⟨ok.slot, hpre, hcore, hcost⟩, l.site, ok.site⟩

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
