module

public import Millipede.Link.SrcDom
public import Millipede.Link.SrcLin
public import Millipede.Link.SrcOpenProg
public import Millipede.Link.SrcOpen
public import Millipede.Link.LinkShape

@[expose] public section

/-!
# An export's open call and domain from an open Flat run of its body

The open call of an export in a module's view before the passes ends and meets its imports'
preconditions when an open Flat run of the export's body does. The open Flat run (`onextN`) runs a
call of an import in one step by the import's meaning, as the open Lin semantics does. The body is
compiled into `openProg`, the whole program's linearized table, which the view renumbers into
(`openLower_prog`, SrcOpenProg.lean), and the lift `Lin.call_oreturns` and `Lin.call_callsMeet`
carries the Flat run to the Lin call in `openProg` of the function that holds the body.
The Flat run is the lowering's simulation of the body in an open run setting whose hooks run the
imports by the callee map `openCallees`, which keys each import by its function's name in
`openProg`. The guard `OApartWhile` that the export's contract assumes in the allocated view comes
back to the view before the passes through `Part.apartPre` (SrcLock.lean) and on to `openProg`
through the renumbering (`OpenRenum.apart`).

Theorem map:
- `Part.passesFn`: an export of a compiled module has a function after the passes, from
  `Mod.expsOf_get`.
- `Part.exported_of`: an export that passes its stub's check `Mod.cCallable` is exported, from the
  name, potential and result count that `expsOf_name_pot` and `Mod.expsOf_get` read off its
  signature.
- `Exp.hookOk_open`: a body whose calls fit a callee map (`Exp.OpenHooks`: each hooked call runs
  an import with a source contract, and no reference call is hooked) fits the open run setting of
  that map, by `ImpSrc.hookSound`.
- `Exp.openHooks_of`: a coherent body fits a callee map that hooks only callees named by added
  functions with import contracts and no callee of a reference call, by `Exp.Coh`.
- `ExportBody.static`: the facts of `RootEntry` that a slot-word export's body fixes
  (`ExportStatic`), from the borrow checker (`Exp.restr_of_wf`, `Exp.frozen_of_wf`) and its
  certificates.
- `openEndsAt_of` (SrcOpen.lean): the open Flat run of the body from its root block ends
  (`OpenEndsAt`) with the body's Core result (`CoreOut`).
- `openCallees_fit`: the callee map of a module's imports in `openProg` meets the hypotheses of
  `Exp.openHooks_of`, from the driver's check (`Mod.openCheck_import`), the import signatures'
  names, `ImpsFromSrc` and `ImpsPinned`.
- `ExportCode.of_added`: an added function has the facts `ExportCode`, from the driver's checks;
  `ExportSite.Ok.code` gives them for every compiled export, because a function that the driver
  lowers from the optimised program carries them. `ExportLowered.Statement` says that the driver's
  lowering of such a function (`LoweredFn`) gives them.
- `ExportSite.Ok.entryPin`: a compiled export's entry map pins each parameter to its C argument
  register, which gives `ImpsPinned` for `openCallees_fit`, from `Mod.ModRun.entryPin` and
  `exportWords`.
- `OpenRenum.apart`: the guard of a kept state of the view holds of its renamed state in `openProg`.
- `exportRun`: the export's open call before the passes ends from a running entry under the guard,
  meets its imports' preconditions and gives the body's Core result (`CoreOut`) within its Core
  steps, from the hypotheses `ExportOpen`, by `openCallees_fit`, `Exp.openHooks_of`,
  `ExportBody.static`, `openEndsAt_of`, `OpenRenum.apart`, `OpenEndsAt.oreturns` and
  `OpenEndsAt.sepH`, carried to the view by `OpenRenum.oreturns` and `OpenRenum.callsMeet`.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- Every export of a compiled module has a function after the passes at its own number, read from
the signature that the compile records for it (`Mod.expsOf_get`). -/
theorem Part.passesFn {P : Part} (hC : P.Compiled) {j : Nat} {sg : Mod.Sig}
    (hexp : P.out.exports[j]? = some sg) : ∃ fn : Lin.Fn, P.passes.p[j]? = some fn := by
  rw [hC.run.exports.choose_spec] at hexp
  obtain ⟨-, -, fp, -, -, hfp, -⟩ := Mod.expsOf_get hexp
  exact ⟨fp, hfp⟩

/-- The signature that a module compile records for its own function `j` carries the function's
name and the potential that the certificate gives its entry. -/
theorem expsOf_name_pot {base : Nat} {own : List Lin.Fn} {ps : Mod.Passes}
    {N : Sel.Cert} {stk : List Nat} {conv : String → SigConv} {j : Nat} {sg : Mod.Sig} (h : (Mod.expsOf base own ps N stk conv)[j]? = some sg) :
    ∃ fo, own[j]? = some fo ∧ sg.name = fo.name ∧ sg.pot = (N (base + j) 0).map (Mod.sigPot sg.rets) := by
  simp only [Mod.expsOf, List.getElem?_map, List.getElem?_zipIdx, Option.map_map] at h
  cases h1 : own[j]? <;> cases h2 : ps.q[j]? <;> cases h3 : ps.p[j]? <;>
    simp [List.zip, List.getElem?_zipWith, h1, h2, h3] at h
  subst h
  exact ⟨_, rfl, rfl, by rw [Nat.add_comm]⟩

/-- An export of a compiled module that C may call through an entry stub is exported: the stub's
check `Mod.cCallable` asks that its signature names another function than the entry function, has
a potential and records at most two result words, and the compile records the function's own name,
its certificate's potential and its result count in that signature. The entry function, which
comes last in the module that holds it, is named `entrySym`. -/
theorem Part.exported_of {P : Part} (hC : P.Compiled) {j : Nat} {sg : Mod.Sig}
    {fn : Lin.Fn} (hexp : P.out.exports[j]? = some sg) (hstub : Mod.cCallable P.k sg = true)
    (hfn : P.passes.p[j]? = some fn) : P.exported j fn = true := by
  have hsg := hexp
  rw [hC.run.exports.choose_spec] at hsg
  obtain ⟨-, -, fp, -, -, hfp, -, -, -, hrets, -, -⟩ := Mod.expsOf_get hsg
  obtain ⟨fo, hfo, hname, hpot⟩ := expsOf_name_pot hsg
  rw [hfn] at hfp; cases hfp
  simp only [Mod.cCallable, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hstub
  obtain ⟨⟨⟨⟨hne, hcert⟩, hle⟩, -⟩, -⟩ := hstub
  have L := (Mod.PassFacts.of hC.run.passes).lengths
  simp only [Part.exported, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · -- the last function of a module that holds the entry is the entry function
    by_cases htop : P.s.top.isSome = true
    · refine Or.inr fun hj => hne ?_
      obtain ⟨⟨mn, fr, form⟩, ht⟩ := Option.isSome_iff_exists.1 htop
      have hl : P.s.lin.length = P.s.fns.length + 1 := by simp [Mod.Src.lin, ht]
      have hj' : j = P.s.fns.length := by omega
      subst hj'
      rw [hname]
      simp [Mod.Src.lin, ht] at hfo
      first | (rw [← hfo]; rfl) | (subst hfo; rfl) | simp_all [Mod.Src.lin]
    · exact Or.inl (by simpa using htop)
  · rw [hpot] at hcert
    simpa [Sel.Cert] using hcert

/-- Every call of a term whose callee the callee map `imps` hooks runs an import with a source
contract, and every other call's body fits in the same way, in a module whose frames start at slot
`k`. A hooked by-value call `callB name body` runs `im.before E`, where `im` has an `ImpSrc` contract
for the function `name` with that body, reads its argument words at the locations of the entry map
`E`, which pins them, and the function has at most five parameters. A call with reference arguments
calls no hooked callee, because the lowering runs it as code. This is proof-only evidence. -/
def _root_.Millipede.Exp.OpenHooks (k : Nat) (imps : Flat.Callee → Option Imp) :
    {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Prop
  | _, _, .let_ e₁ e₂ => e₁.OpenHooks k imps ∧ e₂.OpenHooks k imps
  | _, _, .ite _ e₁ e₂ => e₁.OpenHooks k imps ∧ e₂.OpenHooks k imps
  | _, _, .match_ _ eE eO => eE.OpenHooks k imps ∧ eO.OpenHooks k imps
  | _, _, .extMut _ _ kont => kont.OpenHooks k imps
  | _, _, .callB (ps := ps) (r := r) name body _ =>
    match imps (calleeOf name body) with
    | some im' => ∃ (src : ExportSrc) (im : Imp) (E : RegAlloc.LocMap) (n : Nat),
        src.fn = ⟨name, ps, r, body⟩ ∧ ImpSrc k src im ∧ im.ReadsAt E n ∧
        (∀ p ∈ E, EntryPin k ps.length p) ∧ ps.length ≤ 6 ∧ im' = im.before E
    | none => body.OpenHooks k imps
  | _, _, .put _ _ _ kont => kont.OpenHooks k imps
  | _, _, .take (dflt := _) _ _ kont => kont.OpenHooks k imps
  | _, _, .borrowShr _ body kont => body.OpenHooks k imps ∧ kont.OpenHooks k imps
  | _, _, .borrowMut _ body kont => body.OpenHooks k imps ∧ kont.OpenHooks k imps
  | _, _, .borrowMut2 _ body kont => body.OpenHooks k imps ∧ kont.OpenHooks k imps
  | _, _, .assign _ _ kont => kont.OpenHooks k imps
  | _, _, .case _ _ eP eQ => eP.OpenHooks k imps ∧ eQ.OpenHooks k imps
  | _, _, .callRefB name _ body _ kont =>
    (∀ c : Flat.Callee, c.name = name → imps c = none) ∧ body.OpenHooks k imps ∧
      kont.OpenHooks k imps
  | _, _, .loop _ _ _ c body kont =>
    c.OpenHooks k imps ∧ body.OpenHooks k imps ∧ kont.OpenHooks k imps
  | _, _, _ => True

/-- A term whose calls fit the callee map `imps` (`Exp.OpenHooks`) fits the open run setting of
that map: `ImpSrc.hookSound` answers each hooked by-value call, and each unhooked callee's body fits
by induction. -/
theorem Exp.hookOk_open {k : Nat} {imps : Flat.Callee → Option Imp}
    {oracle : Oracle} {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t)
    (hr : e.OpenHooks k imps) : e.HookOk (openRun Millipede.X64.costModel oracle imps) := by
  induction e with
  | callB name body args ih =>
    simp only [Exp.HookOk, Exp.OpenHooks, CalleeOk] at hr ⊢
    cases hc : imps (calleeOf name body) with
    | none =>
      simp only [hc] at hr
      simp only [RunSetting.callHook, openRun, Imp.hooks, hc, Option.map_none]
      exact ih hr
    | some im' =>
      simp only [hc] at hr
      simp only [RunSetting.callHook, openRun, Imp.hooks, hc, Option.map_some]
      obtain ⟨⟨fn, kinds, req⟩, im, E, n, hf, hI, hrd, hpin, h6, rfl⟩ := hr
      subst hf
      -- a by-value import returns words, so its hook is the word-return case of `CalleeHook`
      have hw : body.wordRet = true := hI.slot.wordRet
      have H := ImpSrc.hookSound hI hrd hpin h6 (run := openRun Millipede.X64.costModel oracle imps) rfl
      simp only [calleeTm, calleeRetOps, hw, ite_true] at H
      simp only [CalleeHook, hw, ite_true]
      exact H
  | callRefB name _ body _ k ihb ihk =>
    simp only [Exp.HookOk, Exp.OpenHooks] at hr ⊢
    refine ⟨fun c hc => ?_, ihb hr.2.1, ihk hr.2.2⟩
    simp [RunSetting.callHook, openRun, Imp.hooks, hr.1 c hc]
  | callRef m => exact nomatch m
  | _ => simp_all [Exp.HookOk, Exp.OpenHooks]

/-- The callee a by-value call lowers to carries the call's name. -/
theorem calleeOf_name {ps : List Ty} {r : Ty} (name : String) (body : Exp [] ps r) :
    (calleeOf name body).name = name := by
  unfold calleeOf; split <;> rfl

/-- The calls of a coherent term fit a callee map `imps` (`Exp.OpenHooks`) when every callee the
map hooks is named by an added function of `extras` with an import's source contract, and no
callee named by a call with reference arguments, in the term or in an added function's body, is
hooked. A hooked call's function is the added function of its name, by coherence (`Exp.Coh`), so
the contract is for its body; an unhooked call's body is the term's own or an added function's, and
fits by induction. -/
theorem Exp.openHooks_of {k : Nat} {imps : Flat.Callee → Option Imp}
    {extras : FnTable} (hcoh : extras.Coh)
    (hooked : ∀ (c : Flat.Callee) (im' : Imp), imps c = some im' →
      ∃ (src : ExportSrc) (im : Imp) (E : RegAlloc.LocMap) (n : Nat),
        extras.get? c.name = some src.fn ∧ ImpSrc k src im ∧ im.ReadsAt E n ∧
        (∀ p ∈ E, EntryPin k src.fn.params.length p) ∧ src.fn.params.length ≤ 6 ∧ im' = im.before E)
    (refs : ∀ f ∈ extras, ∀ name ∈ f.body.refCallees extras, ∀ c : Flat.Callee, c.name = name →
      imps c = none)
    {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (he : e.Coh extras)
    (hr : ∀ name ∈ e.refCallees extras, ∀ c : Flat.Callee, c.name = name → imps c = none) :
    e.OpenHooks k imps := by
  induction e with
  | callB name body args ih =>
    simp only [Exp.OpenHooks]
    cases hc : imps (calleeOf name body) with
    | some im' =>
      -- a hooked call: its function is the added function of its name
      obtain ⟨src, im, E, n, hget, hI, hrd, hpin, h5, rfl⟩ := hooked _ _ hc
      rw [calleeOf_name] at hget
      simp only [Exp.Coh, hget] at he
      refine ⟨src, im, E, n, he, hI, hrd, ?_, ?_, rfl⟩ <;> rw [he] at hpin h5
      · exact hpin
      · exact h5
    | none =>
      -- an unhooked call: its body is the term's own or an added function's
      simp only
      cases hg : extras.get? name with
      | none =>
        simp only [Exp.Coh, hg] at he
        exact ih he (fun nm hm => hr nm (by simpa [Exp.refCallees, hg] using hm))
      | some f =>
        simp only [Exp.Coh, hg] at he
        subst he
        exact ih (hcoh _ _ hg) (refs _ (List.mem_of_find?_eq_some hg))
  | callRefB name _ body _ kont ihb ihk =>
    simp only [Exp.OpenHooks]
    simp only [Exp.Coh] at he
    simp only [Exp.refCallees, List.mem_cons, List.mem_append] at hr
    refine ⟨fun c hc => hr name (Or.inl rfl) c hc, ?_, ihk he.2 fun nm hm => hr nm (Or.inr (Or.inr hm))⟩
    cases hg : extras.get? name with
    | none =>
      simp only [hg] at he
      exact ihb he.1 fun nm hm => hr nm (Or.inr (Or.inl (by simpa [hg] using hm)))
    | some f =>
      simp only [hg] at he
      obtain ⟨he1, -⟩ := he
      subst he1
      exact ihb (hcoh _ _ hg) (refs _ (List.mem_of_find?_eq_some hg))
  | _ =>
    simp only [Exp.OpenHooks, Exp.Coh, Exp.refCallees, List.mem_append] at he hr ⊢
    all_goals first | trivial | (and_intros <;> apply_assumption <;> first | exact he | exact he.1 | exact he.2 | exact he.2.1 | exact he.2.2 | (intro n hn; apply hr; simp [hn]))

/-- The facts at an export's entry that do not depend on the entry: the fields of `RootEntry` that
the body alone fixes. This is proof-only evidence. -/
structure ExportStatic (src : ExportSrc) : Prop where
  /-- every parameter is passed as a word in a frame slot -/
  words : ∀ j, src.fn.body.wordParam j = true ∨ src.fn.params.length ≤ j
  /-- the result is returned as words -/
  wordRet : src.fn.body.wordRet = true
  /-- the memory lowering accepts the body -/
  memOk : src.fn.body.memOk = true
  /-- the body writes only its parameters -/
  restr : src.fn.body.Restr (allW src.fn.params)
  /-- the body's building blocks are lawful -/
  lawful : src.fn.body.Lawful
  /-- the body obeys the borrow rules -/
  frozen : src.fn.body.Frozen

/-- An export whose parameters are words kept in frame slots and whose body passes the driver's
checks has the static entry facts: the borrow checker gives the write restriction and the borrow
rules, and the certificates make the building blocks lawful. -/
theorem ExportBody.static {src : ExportSrc} (slots : src.SlotWords) (B : ExportBody src)
    (hmem : src.fn.body.memOk = true) : ExportStatic src where
  words j := (Nat.lt_or_ge j src.fn.params.length).imp (slots.inSlots j) id
  wordRet := slots.wordRet
  memOk := hmem
  restr := src.fn.body.restr_of_wf B.wf
  lawful := src.fn.body.lawful_of_certified B.certified
  frozen := src.fn.body.frozen_of_wf B.wf

/-- The callee map of the imports of module `s` in `openProg`: a Flat callee runs the import `I' g`
when the first function of `openProg` with the callee's name is at the new number of import `g`.
This is data. -/
def openCallees (modOf : String → String) (top : String) (o : Compile.Options)
    (extras : FnTable) (l : Compile.Lowered) (s : Mod.Src) (I' : ImpMap) :
    Flat.Callee → Option Imp :=
  openCalleeImps (openFuns extras l) (openImps (openRenOf modOf top o extras l s) s.imports.length I')

/-- The allocation's entry map of an import of a compiled module is its signature's. -/
theorem Part.mapOf_import {P : Part} (hC : P.Compiled) {g : Nat} {sg : Mod.Sig}
    (hsg : P.out.imports[g]? = some sg) : RegAlloc.mapOf P.passes.maps g 0 = sg.entry := by
  have hlt : g < P.base := (List.getElem?_eq_some_iff.1 hsg).1
  obtain ⟨rs, hm, -⟩ := (Mod.PassFacts.of hC.run.passes).maps
  simp [hm, RegAlloc.mapOf, Mod.mapsOf, Array.getElem?_append, hlt]
  rw [List.getElem?_eq_getElem hlt] at hsg; cases hsg; rfl

/-- Every import of a module whose frames start at slot `k`, with signature `sigs[g]` naming the
added function `src.fn`, has at most six parameters, and each pair of its signature's entry map
pins one of them to its C argument register (`EntryPin`). This is proof-only evidence. -/
def ImpsPinned (k : Nat) (extras : FnTable) (sigs : List Mod.Sig) : Prop :=
  ∀ (g : Nat) (sg : Mod.Sig) (src : ExportSrc), sigs[g]? = some sg →
    extras.get? sg.name = some src.fn →
    (∀ p ∈ sg.entry, EntryPin k src.fn.params.length p) ∧ src.fn.params.length ≤ 6

/-- The callee map of a compiled module's imports before allocation, in `openProg`, hooks only
callees named by added functions with an import's source contract, and no callee named by a call
with reference arguments of an added function. A hooked callee's name is that of the function at
an import's new number (`openCalleeImps_some`), which the driver's check `Mod.openCheck` gives the
import's name, which the import's signature carries, and which no call with reference arguments
calls (`Mod.openCheck_import`). The import's source contract is the added function the signature
names (`ImpsFromSrc`), and the import before allocation is the import moved by its signature's
entry map (`Part.mapOf_import`), at whose locations it reads (`ImpsReadSig`) and which pins its
parameters (`ImpsPinned`). -/
theorem openCallees_fit {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {l : Compile.Lowered} {P : Part} {I : List Imp}
    (hck : OpenChecked o modOf top extras l P.s) (hC : P.Compiled)
    (hI : ImpsFromSrc P.k extras P.out.imports I) (hread : ImpsReadSig P.out.imports I)
    (hpins : ImpsPinned P.k extras P.out.imports) :
    (∀ (c : Flat.Callee) (im' : Imp),
      openCallees modOf top o extras l P.s (impsBefore P.passes.maps I) c = some im' →
      ∃ (src : ExportSrc) (im : Imp) (E : RegAlloc.LocMap) (n : Nat),
        extras.get? c.name = some src.fn ∧ ImpSrc P.k src im ∧ im.ReadsAt E n ∧
        (∀ p ∈ E, EntryPin P.k src.fn.params.length p) ∧ src.fn.params.length ≤ 6 ∧
        im' = im.before E) ∧
    (∀ f ∈ extras, ∀ name ∈ f.body.refCallees extras, ∀ c : Flat.Callee, c.name = name →
      openCallees modOf top o extras l P.s (impsBefore P.passes.maps I) c = none) := by
  refine ⟨fun c im' hc => ?_, fun f hf name hn c hcn => ?_⟩
  · -- a hooked callee is import `g`, whose function has the callee's name
    obtain ⟨g, fn, hg, hIg, hfn, hname⟩ := openCalleeImps_some hc
    obtain ⟨fn', hfn', hnm', -⟩ := Mod.openCheck_import hck.check hg
    unfold openRenOf at hfn; rw [hfn] at hfn'; cases hfn'
    -- the import's signature carries that name
    have hb : g < P.out.imports.length := by rw [hC.run.base]; exact hg
    obtain ⟨sg, hsg⟩ : ∃ sg, P.out.imports[g]? = some sg := ⟨_, List.getElem?_eq_getElem hb⟩
    have hsn : sg.name = P.s.imports.getD g "" := by
      rw [← hC.run.names, List.getD_eq_getElem?_getD, List.getElem?_map, hsg]; rfl
    -- the import before allocation, its source contract and its pins
    simp only [Imp.ofList_apply, impsBefore, List.getElem?_mapIdx, Option.map_eq_some_iff] at hIg
    obtain ⟨im, hig, rfl⟩ := hIg
    obtain ⟨src, hx, hsrc⟩ := hI g im sg hig hsg
    obtain ⟨hpin, h6⟩ := hpins g sg src hsg hx
    refine ⟨src, im, sg.entry, sg.rets, by rw [← hname, hnm', ← hsn]; exact hx, hsrc,
      hread g im sg hig hsg, hpin, h6, by rw [Part.mapOf_import hC hsg]⟩
  · -- a callee of a reference call is no import's, by the check
    cases hc : openCallees modOf top o extras l P.s (impsBefore P.passes.maps I) c with
    | none => rfl
    | some im' =>
      exfalso
      obtain ⟨g, fn, hg, -, hfn, hname⟩ := openCalleeImps_some hc
      obtain ⟨fn', hfn', -, hnr⟩ := Mod.openCheck_import hck.check hg
      unfold openRenOf at hfn; rw [hfn] at hfn'; cases hfn'
      exact hnr (by rw [hname, hcn]; exact List.mem_flatMap.2 ⟨f, hf, hn⟩)

/-- The driver's check `Mod.checkExtras` of the added functions accepts them. -/
theorem driverSplit_extras {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {t : Target} {srcs : List Mod.Src}
    (h : Mod.driverSplit o modOf top extras p t = .ok srcs) : Mod.checkExtras extras = .ok () := by
  unfold Mod.driverSplit at h
  obtain ⟨l, -, h⟩ := Link.bind_ok h
  obtain ⟨u, hc, -⟩ := Link.bind_ok h
  exact hc

/-- The driver adds only functions whose body passes `memOk`. -/
theorem driverSplit_memOk {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {t : Target} {srcs : List Mod.Src} {f : FnDef}
    (hsplit : Mod.driverSplit o modOf top extras p t = .ok srcs) (hx : extras.get? f.name = some f) :
    f.body.memOk = true := by
  have hnamed := driverSplit_named hsplit
  simp only [Mod.extrasNamed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hnamed
  exact (hnamed.2 f (List.mem_of_find?_eq_some hx)).1.1.1.1

/-- The body of a function that the driver adds passes the borrow checker and carries its
certificates, because the driver's check `Mod.extrasChecked` accepts every added function. -/
theorem driverSplit_exportBody {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {t : Target} {srcs : List Mod.Src} {f : FnDef}
    (hsplit : Mod.driverSplit o modOf top extras p t = .ok srcs)
    (hx : extras.get? f.name = some f) : f.body.wf = true ∧ f.body.certified = true := by
  have hc := driverSplit_extras hsplit
  unfold Mod.checkExtras at hc
  split at hc
  · split at hc
    · rename_i hc'
      simp only [Mod.extrasChecked, Bool.and_eq_true, List.all_eq_true] at hc'
      have := hc' f (List.mem_of_find?_eq_some hx)
      exact ⟨this.1, this.2⟩
    · cases hc
  · cases hc

/-- An added function of a program that the driver splits has the facts `ExportCode`: the driver's
checks `Mod.extrasNamed` and `Mod.extrasChecked` give its body's checks and its name, the added
functions' coherence gives its calls, and the table lowering adds it (`driverSplit_hoist`). -/
theorem ExportCode.of_added {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {srcs : List Mod.Src} {f : FnDef}
    (hsplit : Mod.driverSplit o modOf top extras p x64Linux = .ok srcs) (hcoh : extras.Coh)
    (hx : extras.get? f.name = some f) : ExportCode o modOf top extras p f := by
  have hnamed := driverSplit_named hsplit
  simp only [Mod.extrasNamed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hnamed
  obtain ⟨⟨⟨⟨-, hne⟩, hent⟩, hhash⟩, hpct⟩ := hnamed.2 f (List.mem_of_find?_eq_some hx)
  obtain ⟨hwf, hcert⟩ := driverSplit_exportBody hsplit hx
  exact { memOk := driverSplit_memOk hsplit hx, wf := hwf, certified := hcert, coh := hcoh _ _ hx,
          nonempty := by simpa using hne, entry := by simpa using hent, hash := by simpa using hhash,
          pct := by simpa using hpct, hoist := fun hwr l _ => driverSplit_hoist hsplit hcoh hx hwr l }

/-- A function `f` that the driver lowers from the optimised program and that a module of its split
exports, with the facts about it that the export's compile records (proof-only evidence). -/
structure LoweredFn (o : Compile.Options) (modOf : String → String) (top : String)
    (extras : FnTable) (p : Program) (srcs : List Mod.Src) (f : FnDef) : Prop where
  /-- the driver splits `p` into the modules `srcs` -/
  split : Mod.driverSplit o modOf top extras p x64Linux = .ok srcs
  /-- the program calls each function with that function's body -/
  coh : p.Coh (extras ++ Mod.coreDefs p)
  /-- no added function has `f`'s name -/
  none : extras.get? f.name = none
  /-- `f` is the optimised program's function of its name -/
  get : (Mod.coreDefs (Mod.optimized o x64Linux p (extras.map (·.name)))).get? f.name = some f
  /-- a module holds a function of `f`'s name -/
  mem : ∃ s ∈ srcs, ∃ fn ∈ s.fns, fn.name = f.name
  /-- the name is not empty -/
  nonempty : f.name ≠ ""
  /-- the name is not the entry function's -/
  entry : f.name ≠ Mod.entrySym
  /-- the name holds no `#` -/
  hash : '#' ∉ f.name.toList
  /-- the name holds no `%` -/
  pct : '%' ∉ f.name.toList

/-- A function that the driver lowers from the optimised program and a module exports has the
facts `ExportCode` that an added function has: its body passes the checks that `Compile.checks`
runs on the optimised program, it calls each added function with that function's body, and the
table lowering holds its hoisted body as the table function of its name. -/
def ExportLowered.Statement : Prop :=
  ∀ (o : Compile.Options) (modOf : String → String) (top : String) (extras : FnTable)
    (p : Program) (srcs : List Mod.Src) (f : FnDef),
    LoweredFn o modOf top extras p srcs f → ExportCode o modOf top extras p f

/-- The function that a compiled export runs has the facts `ExportCode`: an added function by
`ExportCode.of_added`, and a lowered one carries them (`ExportFn.lowered`). -/
theorem ExportSite.Ok.code {x : ExportSite} {k : Nat} {src : ExportSrc} {entry : RegAlloc.LocMap}
    (ok : x.Ok k src entry) : ExportCode x.o x.modOf x.top x.extras x.p src.fn := by
  cases ok.source with
  | added hx => exact ExportCode.of_added ok.split ok.coh hx
  | lowered _ _ code _ _ _ => exact code

/-- The entry map of a compiled export whose function returns words and has at most six
parameters pins each of them to its C argument register. The module compile checks every export's
entry map against its argument words past the fixed ones (`Mod.ModRun.entryPin`), and the export
takes the fixed words and one word per parameter (`exportWords`). -/
theorem ExportSite.Ok.entryPin {x : ExportSite} {k : Nat}
    {src : ExportSrc} {entry : RegAlloc.LocMap}
    (ok : x.Ok k src entry) (hwr : src.fn.body.wordRet = true) (six : src.fn.params.length ≤ 6) :
    ∀ p ∈ entry, EntryPin k src.fn.params.length p := by
  have hw := exportWords ok.split ok.mem ok.run ok.code hwr ok.exp ok.name
  have h := ok.run.entryPin ok.exp x.part.base (by rw [hw]; omega)
  rw [hw, Nat.add_sub_cancel_left, ok.entry] at h
  intro p hp
  obtain ⟨h1, h2, h3⟩ := h p hp
  exact ⟨h1, h2, by rw [h3, ← ok.slot]⟩

/-- The guard `OApartWhile` of the open run of a kept state of `V` holds of the open run of its
renamed state in `Q`. The runs agree state by state up to the renaming (`OpenRenum.run_ren`), which
keeps the frame, memory, world and blocks, and a renamed state calls the import that the state calls
(`OpenRenum.impAt_ren`), so the calls before a state of `Q` meet their preconditions when those of
`V` do, and the guard of `V` there is the guard of `Q`. -/
theorem OpenRenum.apart {V Q : Lin.Prog} {I J : ImpMap} {renumbering : Nat → Nat} {keep : Nat → Bool}
    {costModel : CostModel} {oracle : Oracle} (R : OpenRenum V Q I J renumbering keep)
    {s₀ : Lin.State} (hk : Lin.Kept keep s₀) (hA : OApartWhile costModel V I oracle s₀) :
    OApartWhile costModel Q J oracle (s₀.ren renumbering) := by
  intro n s hs hpre
  obtain ⟨hrun, hkept⟩ := R.run_ren (costModel := costModel) (oracle := oracle) n _ hk
  rw [hs] at hrun
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hrun.symm
  -- the calls of `V` before `t` are renamed calls of `Q`
  have hG := hA n t ht fun m x im args d hm hx hxw hix => by
    obtain ⟨hrun', hkept'⟩ := R.run_ren (costModel := costModel) (oracle := oracle) m _ hk
    rw [hx] at hrun'
    exact hpre m (x.ren renumbering) im args d hm (by rw [hrun']; rfl) hxw
      (by rw [R.impAt_ren (hkept' x hx).1]; exact hix)
  refine ⟨hG.1, fun hw im args d hi => hG.2 hw im args d ?_⟩
  rw [← R.impAt_ren (hkept t ht).1]; exact hi

/-- What `exportRun` takes of a module and its export `j` (proof-only evidence): the module comes
from the driver's split, export `j` is compiled from `src.fn`, which has the facts `ExportCode`
and calls by reference only names that added functions call so, whose parameters are words kept
in frame slots, and every import is the compiled export of the added function its
signature names, which reads its words at its entry map's pins. -/
structure ExportOpen (o : Compile.Options) (modOf : String → String) (top : String)
    (extras : FnTable) (p : Program) (parts : List Part) (P : Part) (src : ExportSrc) (j : Nat)
    (I : List Imp) : Prop where
  /-- the driver splits `p` into the modules `parts` -/
  split : Mod.driverSplit o modOf top extras p x64Linux = .ok (parts.map (·.s))
  /-- the module is one of them -/
  mem : P ∈ parts
  /-- the module's compile ran -/
  compiled : P.Compiled
  /-- the driver's facts about `src.fn` -/
  code : ExportCode o modOf top extras p src.fn
  /-- every name that the reference calls of `src.fn` call is called by reference in an added
  function -/
  refs : ∀ n ∈ src.fn.body.refCallees extras, ∃ g ∈ extras, n ∈ g.body.refCallees extras
  /-- the added functions are coherent -/
  coh : extras.Coh
  /-- the export's parameters are words in frame slots -/
  slot : src.SlotWords
  /-- the export's convention takes only words, so a call lends it no memory -/
  words : (P.conv j).Words
  /-- the module's export `j` is named by `src.fn` -/
  exp : ∃ sg, P.out.exports[j]? = some sg ∧ sg.name = src.fn.name
  /-- each import has a source contract -/
  imps : ImpsFromSrc P.k extras P.out.imports I
  /-- each import reads its words at its signature's entry map -/
  read : ImpsReadSig P.out.imports I
  /-- each import's entry map pins its parameters -/
  pins : ImpsPinned P.k extras P.out.imports
  /-- there is one import per import signature -/
  len : I.length = P.base

/-- An export's open call before the passes ends and meets its imports' preconditions from a running
entry whose frame holds the words of an environment from which the body is safe, with the root block
of `start` as the function's own block, when the call keeps its blocks apart (`OApartWhile`) and
every import's stack in `openProg` holds its function's data block. The outcome gives the body's
Core result within its Core steps.
The callee map of the imports in `openProg` (`openCallees`) matches the calls of imports there
(`openProg_impsMatch`) and fits the export's body (`Exp.openHooks_of`, `openCallees_fit`), so the
open Flat run of the body ends (`openEndsAt_of`). The guard carried to `openProg`
(`OpenRenum.apart`) removes the guard of that run (`OpenEndsAt.sepH`) and lifts it to the open Lin
call in `openProg` (`OpenEndsAt.oreturns`), which the renumbering carries back to the view
(`OpenRenum.oreturns`, `OpenRenum.callsMeet`). -/
theorem exportRun {o : Compile.Options} {modOf : String → String} {top : String} {extras : FnTable}
    {p : Program} {parts : List Part} {P : Part} {src : ExportSrc} {j : Nat} {I : List Imp}
    (X : ExportOpen o modOf top extras p parts P src j I)
    (hdata : ∀ l, Compile.lowerAt (Mod.optimized o x64Linux p (extras.map (·.name))) = .ok l → ∀ n im gf,
      openImps (openRenOf modOf top o extras l P.s) P.s.imports.length
        (Imp.ofList (impsBefore P.passes.maps I)) n = some im →
      (openProg extras l).funs[n]? = some gf → gf.data ≤ im.stack)
    {oracle : Oracle} {start : Millipede.Start} {env : Env src.fn.params} {G : Frame} {w : World}
    (hsafe : src.fn.body.safe oracle .nil env w) (hw : w.halted = false)
    (hsize : start.root.size = (callFrame src.fn.body).data)
    (hwrap : start.root.base.toNat + start.root.size < 2 ^ 64) (hG : EnvWords G env)
    (hA : OApartWhile Millipede.X64.costModel P.viewPre (impsBefore P.passes.maps I) oracle
      (linEntry (P.base + j) G start.heap w (Blocks.start start))) :
    ∃ (out : Outcome) (clk : Nat),
      OReturns Millipede.X64.costModel P.viewPre (impsBefore P.passes.maps I) oracle (P.base + j)
        G start.heap w (Blocks.start start) out clk ∧
      CallsMeet Millipede.X64.costModel P.viewPre (impsBefore P.passes.maps I) oracle
        (linEntry (P.base + j) G start.heap w (Blocks.start start)) ∧
      clk ≤ (src.fn.body.exec oracle .nil Millipede.X64.costModel .nil (calleeTm src.fn.body).hb env w).steps ∧
      CoreOut src (src.fn.body.exec oracle .nil Millipede.X64.costModel .nil (calleeTm src.fn.body).hb env w) out := by
  obtain ⟨sg, hexp, hsrc⟩ := X.exp
  -- the program the body runs in, and the driver's check of the module
  obtain ⟨l, hl, hall⟩ := driverSplit_openChecked X.split
  have hck := hall P.s (List.mem_map_of_mem X.mem)
  have F := openLower_prog X.split X.mem X.compiled.run X.code X.slot.wordRet hexp hsrc hl X.len
  obtain ⟨lfn, E, hret⟩ := F.entry
  obtain ⟨jf, jpc, hJ⟩ := F.selfJump
  -- the callee map of the imports matches `openProg` and fits the body
  have hM := openProg_impsMatch X.split X.mem hl (Imp.ofList (impsBefore P.passes.maps I))
  obtain ⟨hhook, hrefs⟩ := openCallees_fit hck X.compiled X.imps X.read X.pins
  have H := Exp.openHooks_of (k := P.k) X.coh hhook hrefs src.fn.body
    X.code.coh fun n hn => let ⟨g, hg, hn'⟩ := X.refs n hn; hrefs g hg n hn'
  -- the root entry of the body, and its open Flat run
  have S := ExportBody.static X.slot ⟨X.code.wf, X.code.certified⟩ X.code.memOk
  have R : Flat.RootEntry (openRun Millipede.X64.costModel oracle
      (openCallees modOf top o extras l P.s (impsBefore P.passes.maps I))) src.fn.body start env G w :=
    { words := S.words, wordRet := S.wordRet, memOk := S.memOk, hookOk := Exp.hookOk_open _ H,
      restr := S.restr, lawful := S.lawful, frozen := S.frozen, safe := hsafe, notHalted := hw,
      size := hsize, noWrap := hwrap, frame := hG }
  obtain ⟨n, hrun, hpost⟩ := openEndsAt_of R 0 (fun _ => 0)
  rw [← hret] at hrun hpost
  -- the guard in `openProg`, which removes the guard of the Flat run
  have hk0 : Lin.Kept (Mod.openKeep P.s.imports.length P.s.lin)
      (linEntry (P.base + j) G start.heap w (Blocks.start start)) := ⟨F.kept, by simp [linEntry]⟩
  have hA' := F.renum.apart hk0 hA
  obtain ⟨hO, hC⟩ := OpenEndsAt.oreturns hM E hJ hrun (hdata l hl) hA'
  obtain ⟨hclk, hcore⟩ := hpost (OpenEndsAt.sepH hM E hJ hrun (hdata l hl) hA')
  exact ⟨_, _, F.renum.oreturns F.kept hO, F.renum.callsMeet hk0 hC, hclk, hcore⟩

end Millipede.Comp.X64
