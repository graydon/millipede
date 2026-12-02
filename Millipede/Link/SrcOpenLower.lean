module

public import Millipede.Link.SrcDom
public import Millipede.Link.SrcLin
public import Millipede.Link.SrcOpenProg
public import Millipede.Link.SrcOpen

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
`openProg`. The passes then carry the open call to the module's allocated view, which gives the
export's domain from its safety precondition (`srcPreDom`).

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
- `ExportBody.static`: the static facts of a slot-word export's body, from the borrow checker
  (`Exp.restr_of_wf`, `Exp.frozen_of_wf`), its certificates and the callee tail mode `calleeTm`.
- `openEndsAt_of`: the open Flat run of the body ends (`OpenEndsAt`), by `ExportEntry.msim` in
  `openRun` from `SafePre.cEntry`'s entry frame, `Exp.hookOk_open` and `ExportBody.static`, read off
  by `ReachL.onextN` and `memIn_of_accIn`; from a running entry its end gives the body's Core
  result (`CoreOut`), by `ExportSrc.retAt_of_tq` and the simulation's protected bytes.
- `openCallees_fit`: the callee map of a module's imports in `openProg` meets the hypotheses of
  `Exp.openHooks_of`, from the driver's check (`Mod.openCheck_import`), the import signatures'
  names and `ImpsFromSrc`.
- `exportRun`: the export's open call before the passes ends and meets its imports' preconditions,
  with an outcome that gives the Core result (`CoreOut`), by `openProg_impsMatch`, `openCallees_fit`, `Exp.openHooks_of` and `openEndsAt_of`, then
  `Lin.call_oreturns` for the end of the call in `openProg` and `Lin.call_callsMeet` for its calls
  of imports, carried to the view by `OpenRenum.oreturns` and `OpenRenum.callsMeet`.
- `srcPreReturns`: an environment that the words denote and from which the body is safe makes the
  export's open call end with an outcome that gives the Core result, from every frame holding the
  words, by `exportRun`, `Part.impsBefore_moved`, `Part.allocEntry`, `exportWords`,
  `callOps_slotWords` and `SafePre.cArgWords_length` for the pins and `Part.allocCall` for the
  passes. `srcPreRuns` is its form for the safety precondition.
- `srcPreDom`: the safety precondition gives the export's domain, by `srcPreRuns` from a frame
  that `argsAt_exists` gives and `Part.dom_of_ends`.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- The open Flat run from `s₀` reaches, after `n` steps, the end of a call whose pending return
writes the operands `ops` into frame `saved` at slot `d`, with the data region of `mem` bytes at
`D`. This is proof-only evidence. -/
structure OpenEndsAt (costModel : CostModel) (D : UInt64) (mem : Nat) (imps : Flat.Callee → Option Imp)
    (oracle : Oracle) (s₀ : Flat.State) (ops : List Operand) (d : Nat) (saved : Frame) (n : Nat) :
    Prop where
  /-- every state before the end makes its memory access, if any, inside the data region -/
  inData : ∀ m, m < n → Lin.MemIn D mem (onextN costModel D imps oracle m s₀)
  /-- the run has halted, or it has finished the body with only the pending return left -/
  ends : (onextN costModel D imps oracle n s₀).world.halted = true ∨
    ((onextN costModel D imps oracle n s₀).cur = .skip ∧
      (onextN costModel D imps oracle n s₀).kont = [.ret ops d saved])
  /-- every call of an import before the end, in a running world, meets the import's precondition -/
  callsMeet : ∀ i (im : Imp) (args : List Operand) (d' : Nat), i < n →
    (onextN costModel D imps oracle i s₀).world.halted = false →
    impCall imps (onextN costModel D imps oracle i s₀) = some (im, args, d') →
    im.pre oracle D (args.map (Operand.eval (onextN costModel D imps oracle i s₀).frame))
      (onextN costModel D imps oracle i s₀).mem (onextN costModel D imps oracle i s₀).world

/-- Every export of a compiled module has a function after the passes at its own number, read from
the signature that the compile records for it (`Mod.expsOf_get`). -/
theorem Part.passesFn {P : Part} (hC : P.Compiled) {j : Nat} {sg : Mod.Sig}
    (hexp : P.out.exports[j]? = some sg) : ∃ fn : Lin.Fn, P.passes.p[j]? = some fn := by
  rw [hC.run.exports] at hexp
  obtain ⟨-, -, fp, -, -, hfp, -⟩ := Mod.expsOf_get hexp
  exact ⟨fp, hfp⟩

/-- The signature that a module compile records for its own function `j` carries the function's
name and the potential that the certificate gives its entry. -/
theorem expsOf_name_pot {base : Nat} {own : List Lin.Fn} {mems : List Nat} {ps : Mod.Passes}
    {N : Sel.Cert} {j : Nat} {sg : Mod.Sig} (h : (Mod.expsOf base own mems ps N)[j]? = some sg) :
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
theorem Part.exported_of {P : Part} (hC : P.Compiled) {j q : Nat} {wordsOnly : Bool} {sg : Mod.Sig}
    {fn : Lin.Fn} (hexp : P.out.exports[j]? = some sg) (hstub : Mod.cCallable P.k q wordsOnly sg = true)
    (hfn : P.passes.p[j]? = some fn) : P.exported j fn = true := by
  have hsg := hexp
  rw [hC.run.exports] at hsg
  obtain ⟨-, -, fp, -, -, hfp, -, -, hrets, -, -⟩ := Mod.expsOf_get hsg
  obtain ⟨fo, hfo, hname, hpot⟩ := expsOf_name_pot hsg
  rw [hfn] at hfp; cases hfp
  simp only [Mod.cCallable, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hstub
  obtain ⟨⟨⟨⟨⟨⟨hne, hcert⟩, -⟩, hle⟩, -⟩, -⟩, -⟩ := hstub
  have L := hC.facts.lengths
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
def _root_.Millipede.Exp.OpenHooks (k : Nat) (D : UInt64) (M : Nat) (imps : Flat.Callee → Option Imp) :
    {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Prop
  | _, _, .let_ e₁ e₂ => e₁.OpenHooks k D M imps ∧ e₂.OpenHooks k D M imps
  | _, _, .ite _ e₁ e₂ => e₁.OpenHooks k D M imps ∧ e₂.OpenHooks k D M imps
  | _, _, .match_ _ eE eO => eE.OpenHooks k D M imps ∧ eO.OpenHooks k D M imps
  | _, _, .extMut _ _ kont => kont.OpenHooks k D M imps
  | _, _, .callB (ps := ps) (r := r) name body _ =>
    match imps (calleeOf name body) with
    | some im' => ∃ (src : ExportSrc) (need : Nat) (im : Imp) (E : RegAlloc.LocMap) (n : Nat),
        src.fn = ⟨name, ps, r, body⟩ ∧ ImpSrc k D M src need im ∧ im.ReadsAt E n ∧
        (∀ p ∈ E, EntryPin k ps.length p) ∧ ps.length ≤ 5 ∧ im' = im.before E
    | none => body.OpenHooks k D M imps
  | _, _, .put _ _ _ kont => kont.OpenHooks k D M imps
  | _, _, .take (dflt := _) _ _ kont => kont.OpenHooks k D M imps
  | _, _, .borrowShr _ body kont => body.OpenHooks k D M imps ∧ kont.OpenHooks k D M imps
  | _, _, .borrowMut _ body kont => body.OpenHooks k D M imps ∧ kont.OpenHooks k D M imps
  | _, _, .assign _ _ kont => kont.OpenHooks k D M imps
  | _, _, .case _ _ eP eQ => eP.OpenHooks k D M imps ∧ eQ.OpenHooks k D M imps
  | _, _, .callRefB name _ body _ kont =>
    (∀ c : Flat.Callee, c.name = name → imps c = none) ∧ body.OpenHooks k D M imps ∧
      kont.OpenHooks k D M imps
  | _, _, .loop _ _ _ c body kont =>
    c.OpenHooks k D M imps ∧ body.OpenHooks k D M imps ∧ kont.OpenHooks k D M imps
  | _, _, _ => True

/-- A term whose calls fit the callee map `imps` (`Exp.OpenHooks`) fits the open run setting of
that map: `ImpSrc.hookSound` answers each hooked by-value call, and each unhooked callee's body fits
by induction. -/
theorem Exp.hookOk_open {k : Nat} {D : UInt64} {M : Nat} {imps : Flat.Callee → Option Imp}
    {oracle : Oracle} {span : Flat.Span}
    (hD : span.base = D) (hspan : D.toNat ≤ span.lo ∧ span.hi ≤ D.toNat + M) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t)
    (hr : e.OpenHooks k D M imps) : e.HookOk (openRun Millipede.X64.costModel oracle span imps) := by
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
      obtain ⟨⟨fn, kinds, req⟩, need, im, E, n, hf, hI, hrd, hpin, h5, rfl⟩ := hr
      subst hf
      rw [hD]
      exact ImpSrc.hookSound hI hrd hpin h5 hspan rfl
  | callRefB name _ body _ k ihb ihk =>
    simp only [Exp.HookOk, Exp.OpenHooks] at hr ⊢
    refine ⟨fun c hc => ?_, ihb hr.2.1, ihk hr.2.2⟩
    simp [RunSetting.callHook, openRun, Imp.hooks, hr.1 c hc]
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
theorem Exp.openHooks_of {k : Nat} {D : UInt64} {M : Nat} {imps : Flat.Callee → Option Imp}
    {extras : FnTable} (hcoh : extras.Coh)
    (hooked : ∀ (c : Flat.Callee) (im' : Imp), imps c = some im' →
      ∃ (src : ExportSrc) (need : Nat) (im : Imp) (E : RegAlloc.LocMap) (n : Nat),
        extras.get? c.name = some src.fn ∧ ImpSrc k D M src need im ∧ im.ReadsAt E n ∧
        (∀ p ∈ E, EntryPin k src.fn.params.length p) ∧ src.fn.params.length ≤ 5 ∧ im' = im.before E)
    (refs : ∀ f ∈ extras, ∀ name ∈ f.body.refCallees extras, ∀ c : Flat.Callee, c.name = name →
      imps c = none)
    {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (he : e.Coh extras)
    (hr : ∀ name ∈ e.refCallees extras, ∀ c : Flat.Callee, c.name = name → imps c = none) :
    e.OpenHooks k D M imps := by
  induction e with
  | callB name body args ih =>
    simp only [Exp.OpenHooks]
    cases hc : imps (calleeOf name body) with
    | some im' =>
      -- a hooked call: its function is the added function of its name
      obtain ⟨src, need, im, E, n, hget, hI, hrd, hpin, h5, rfl⟩ := hooked _ _ hc
      rw [calleeOf_name] at hget
      simp only [Exp.Coh, hget] at he
      refine ⟨src, need, im, E, n, he, hI, hrd, ?_, ?_, rfl⟩ <;> rw [he] at hpin h5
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

/-- The static facts of an export whose parameters are words kept in frame slots, compiled as the
callee of a by-value call (`calleeTm`), from the checks its body passes. The tail-mode facts are
those of every by-value callee, the block rule and the borrow discipline come from the borrow
checker, and no parameter is a slice. -/
theorem ExportBody.static {src : ExportSrc} (slots : src.SlotWords) (B : ExportBody src)
    (hmem : src.fn.body.memOk = true) :
    ExportStatic src.fn.body src.kinds src.fn.body.wordParam (calleeTm src.fn.body) := by
  have hk := slots.byValue
  refine ⟨calleeTm_conf _, by rw [hk]; exact calleeTm_tmOk _, calleeTm_vars _, calleeTm_dsz _,
    ?_, src.fn.body.lawful_of_certified B.certified, src.fn.body.frozen_of_wf B.wf, hmem, ?_, ?_⟩
  · have := src.fn.body.restr_of_wf B.wf
    rw [hk]; simpa [kindW, wordKinds, allW, Function.comp_def, ParamKind.writable] using this
  · intro i hi
    rw [hk, slotW_wordKinds] at hi
    have hw := paramLocs_slot _ _ 0 0 i hi
    simp only [Nat.zero_add, Exp.wordParam, Bool.and_eq_true] at hw
    exact hw.2
  · intro i m hi
    rw [hk] at hi
    simp [wordKinds, List.getD_eq_getElem?_getD] at hi
    cases h : src.fn.params[i]? <;> simp [h] at hi

/-- The outcome `out` of a call of an export with source `src`, from a running entry with memory
`h` and region base `bp`, gives the Core result `r` of its body: the outcome's world is the
result's, and when that world is running the outcome holds the result's value by the return
convention (`ExportSrc.RetAt`) and keeps every byte below the base. This is proof-only evidence. -/
structure CoreOut (src : ExportSrc) (bp : Nat) (h : Heap) (r : Out src.fn.ret.carrier) (out : Outcome) :
    Prop where
  /-- the outcome's world is the Core result's -/
  world : out.world = r.world
  /-- a running outcome holds the value and keeps the bytes below the base -/
  running : r.world.halted = false →
    src.RetAt bp r.val out ∧ ∀ a, a < bp → out.bytes (UInt64.ofNat a) = h (UInt64.ofNat a)

/-- Every byte of a word parameter's storage lies at or above the callee's region base. -/
theorem inW_kindSI_ge (bp : Nat) : ∀ (ps : List Ty) (ws : List UInt64) (o : Nat) (W : List Bool) (x : Nat),
    InW ps (kindSI bp ps (wordKinds ps) ws o) W x → bp ≤ x
  | [], _, _, _, _ => by simp [InW]
  | _ :: ps, ws, o, W, x => by
    simp only [wordKinds, List.map_cons, kindSI, InW]
    rintro (⟨-, h⟩ | h)
    · have := ((SI.In_none rfl).1 h).1
      simp only [ParamKind.si] at this
      omega
    · exact inW_kindSI_ge bp ps _ _ _ x h

/-- The open Flat run of an export's body, from an environment that its words denote and from which
the body is safe, ends inside the data region with every call of an import meeting the import's
precondition (`OpenEndsAt`), when the export's parameters are words kept in frame slots, its body
passes the borrow checker and carries its certificates, and its calls fit the callee map
(`Exp.OpenHooks`). From a running entry its end gives the body's Core result (`CoreOut`). A halted
entry has ended already. The lowering's simulation `ExportEntry.msim`, in the open run setting `openRun`
over the data region, starts from the entry frame that `SafePre.cEntry` gives the C words, with its
calls fitting the hooks by `Exp.hookOk_open`. Its reach is an open Flat run whose end equals the
simulation's end up to the clock (`ReachL.onextN`), whose accesses lie in the data region
(`memIn_of_accIn`), and the simulation's postcondition is the return convention
(`ExportSrc.retAt_of_tq`) with every byte below the base protected. -/
theorem openEndsAt_of {k : Nat} {src : ExportSrc} {D : UInt64} {M : Nat}
    (slots : src.SlotWords) (B : ExportBody src) (hmem : src.fn.body.memOk = true)
    (hD : D.toNat + M < 2 ^ 64) {imps : Flat.Callee → Option Imp}
    (H : src.fn.body.OpenHooks k D M imps) {oracle : Oracle} {ws : List UInt64} {base : UInt64}
    {h : Heap} {w : World} (env : Env src.fn.params)
    (hd : ArgsDenote D M h env src.kinds (ws.take src.words)) (hsafe : src.fn.body.safe oracle .nil env w)
    (room : BaseRoom src D M base) (d : Nat) (saved : Frame) :
    ∃ n, OpenEndsAt Millipede.X64.costModel D M imps oracle
      (Lin.callState (exportBody src.fn) (calleeRetOps src.fn.body) d saved
        (abiFrame (cArgWords src.kinds ws ++ [base])) h w)
      (calleeRetOps src.fn.body) d saved n ∧
      let s := onextN Millipede.X64.costModel D imps oracle n
        (Lin.callState (exportBody src.fn) (calleeRetOps src.fn.body) d saved
          (abiFrame (cArgWords src.kinds ws ++ [base])) h w)
      s.clock ≤ (src.fn.body.exec oracle .nil Millipede.X64.costModel .nil (calleeTm src.fn.body).hb env w).steps ∧
      (w.halted = false → CoreOut src base.toNat h
        (src.fn.body.exec oracle .nil Millipede.X64.costModel .nil (calleeTm src.fn.body).hb env w)
        ⟨(calleeRetOps src.fn.body).map (·.eval s.frame), s.mem, s.world⟩) := by
  -- a halted entry has already ended
  by_cases hw : w.halted = true
  · exact ⟨0, ⟨fun _ hm => absurd hm (Nat.not_lt_zero _), Or.inl hw,
      fun _ _ _ _ hm => absurd hm (Nat.not_lt_zero _)⟩, Nat.zero_le _, fun h' => absurd hw (by simp [h'])⟩
  have hw' : w.halted = false := by simpa using hw
  -- the open run setting over the data region
  let span : Flat.Span := ⟨D.toNat, D.toNat + M, hD⟩
  have hbase : span.base = D := by simp [span, Span.base]
  let run := openRun Millipede.X64.costModel oracle span imps
  have hbt : UInt64.ofNat base.toNat = base := by simp
  -- the entry frame and the entry facts
  have pre : SafePre src D M oracle ws h w := ⟨⟨env, hd, hsafe⟩⟩
  obtain ⟨hfr, hstub⟩ := SafePre.cEntry pre slots base h
  have E : ExportEntry run src D M ws h w (calleeTm src.fn.body) src.fn.body.wordParam base.toNat :=
    { disjoint := by rw [slots.refRanges_nil]; intro i j _ _ _ _ _ _ hi; simp at hi
      below := by rw [slots.refRanges_nil]; simp
      static := B.static slots hmem
      room := ⟨room.1, by
        have := room.2
        simp only [run, openRun, span, slots.byValue, kindFrame_wordKinds]; omega, Nat.le_refl _, hw'⟩
      stub := hstub }
  have hsim := ExportEntry.msim run E env hd hsafe (Exp.hookOk_open hbase (by simp [span]) _ H)
    [.ret (calleeRetOps src.fn.body) d saved] 0
  have hcode : (exportShape src.fn.params src.fn.ret src.kinds src.fn.body.wordParam
      (ws.take src.words) base.toNat).code (kindFrame src.fn.params src.kinds) = calleePos src.fn := by
    rw [slots.byValue]; exact exportShape_code_callFrame _ _ _
  simp only [hcode, hbt, ← hfr] at hsim
  -- the simulation's reach is an open Flat run
  simp only [Lin.callState, exportBody]
  obtain ⟨s', hreach, hws, hcl, hend⟩ := hsim
  obtain ⟨n, he, hc, hm⟩ := ReachL.onextN hreach
  rw [hbase] at he hc hm
  have hsw := congrArg Flat.State.world he
  have hsc := congrArg Flat.State.cur he
  have hsk := congrArg Flat.State.kont he
  have hsf := congrArg Flat.State.frame he
  have hsm := congrArg Flat.State.mem he
  simp only [Flat.eraseClock] at hsw hsc hsk hsf hsm
  refine ⟨n, ⟨fun m hlt => Lin.memIn_of_accIn (L := span) rfl rfl (hm m hlt).1, ?_,
    fun i im args d' hlt hwi hc => (hm i hlt).2 hwi im args d' hc⟩, Nat.le_trans hc (Nat.le_trans hcl (Nat.le_of_eq (Nat.zero_add _))), fun _ => ⟨by rw [hsw, hws]; rfl, fun hrun => ?_⟩⟩
  · rcases hend with hh | ⟨h1, h2, -⟩
    · exact Or.inl (by rw [hsw, hws]; exact hh)
    · exact Or.inr ⟨by rw [hsc, h1], by rw [hsk, h2]⟩
  · -- a running end holds the value by the return convention and keeps the bytes below the base
    rcases hend with hh | ⟨-, -, -, -, hq, hprot, -⟩
    · exact absurd (hrun.symm.trans hh) Bool.false_ne_true
    refine ⟨?_, fun a ha => ?_⟩
    · have := src.retAt_of_tq (bp := base.toNat) s'.world (by
        first
          | simpa [slots.byValue, kindFrame_wordKinds] using hq
          | (rw [slots.byValue] at hq ⊢; simpa [kindFrame_wordKinds] using hq))
      rw [hsf, hsm, hsw]; exact this
    · rw [hsm]
      refine hprot a ⟨?_, ?_, ?_⟩
      · omega
      · intro hr; simp only [InR] at hr; omega
      · intro hW
        have := inW_kindSI_ge base.toNat src.fn.params _ _ _ a (by
          first | (rw [slots.byValue] at hW; exact hW) | exact hW | simpa [exportShape, slots.byValue] using hW)
        omega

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
  obtain ⟨rs, hm, -⟩ := hC.facts.maps
  simp [hm, RegAlloc.mapOf, Mod.mapsOf, Array.getElem?_append, hlt]
  rw [List.getElem?_eq_getElem hlt] at hsg; cases hsg; rfl

/-- The callee map of a compiled module's imports before allocation, in `openProg`, hooks only
callees named by added functions with an import's source contract, and no callee named by a call
with reference arguments of an added function. A hooked callee's name is that of the function at
an import's new number (`openCalleeImps_some`), which the driver's check `Mod.openCheck` gives the
import's name, which the import's signature carries, and which no call with reference arguments
calls (`Mod.openCheck_import`). The import's source contract is the added function the signature
names (`ImpsFromSrc`), and the import before allocation is the import moved by its signature's
entry map (`Part.mapOf_import`), at whose locations it reads (`ImpsReadSig`). -/
theorem openCallees_fit {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {parts : List Part} {P : Part} {l : Compile.Lowered}
    {D : UInt64} {M : Nat} {I : List Imp}
    (hsplit : Mod.driverSplit o modOf top extras p x64Linux = .ok (srcsOf parts)) (hP : P ∈ parts)
    (hC : P.Compiled) (hl : Compile.lowerAt (Mod.optimized o x64Linux p) = .ok l)
    (hI : ImpsFromSrc P.k D M extras P.out.imports I) (hread : ImpsReadSig P.out.imports I) :
    (∀ (c : Flat.Callee) (im' : Imp),
      openCallees modOf top o extras l P.s (impsBefore P.passes.maps I) c = some im' →
      ∃ (src : ExportSrc) (need : Nat) (im : Imp) (E : RegAlloc.LocMap) (n : Nat),
        extras.get? c.name = some src.fn ∧ ImpSrc P.k D M src need im ∧ im.ReadsAt E n ∧
        (∀ p ∈ E, EntryPin P.k src.fn.params.length p) ∧ src.fn.params.length ≤ 5 ∧
        im' = im.before E) ∧
    (∀ f ∈ extras, ∀ name ∈ f.body.refCallees extras, ∀ c : Flat.Callee, c.name = name →
      openCallees modOf top o extras l P.s (impsBefore P.passes.maps I) c = none) := by
  -- the driver's check of the module
  obtain ⟨l', hl', hall⟩ := driverSplit_open hsplit
  rw [hl] at hl'; cases hl'
  have hck := hall P.s (by simpa [srcsOf] using List.mem_map_of_mem (f := (·.s)) hP)
  refine ⟨fun c im' hc => ?_, fun f hf name hn c hcn => ?_⟩
  · -- a hooked callee is import `g`, whose function has the callee's name
    obtain ⟨g, fn, hg, hIg, hfn, hname⟩ := openCalleeImps_some hc
    obtain ⟨fn', hfn', hnm', -⟩ := Mod.openCheck_import hck hg
    unfold openRenOf at hfn; rw [hfn] at hfn'; cases hfn'
    -- the import's signature carries that name
    have hb : g < P.out.imports.length := by rw [hC.run.base]; exact hg
    obtain ⟨sg, hsg⟩ : ∃ sg, P.out.imports[g]? = some sg := ⟨_, List.getElem?_eq_getElem hb⟩
    have hsn : sg.name = P.s.imports.getD g "" := by
      rw [← hC.run.names, List.getD_eq_getElem?_getD, List.getElem?_map, hsg]; rfl
    -- the import before allocation, and its source contract
    simp only [Imp.ofList_apply, impsBefore, List.getElem?_mapIdx, Option.map_eq_some_iff] at hIg
    obtain ⟨im, hig, rfl⟩ := hIg
    obtain ⟨src, need, hx, hsrc, hpin, h5⟩ := hI.pins hig hsg
    refine ⟨src, need, im, sg.entry, sg.rets, by rw [← hname, hnm', ← hsn]; exact hx, hsrc,
      hread g im sg hig hsg, hpin, h5, by rw [Part.mapOf_import hC hsg]⟩
  · -- a callee of a reference call is no import's, by the check
    cases hc : openCallees modOf top o extras l P.s (impsBefore P.passes.maps I) c with
    | none => rfl
    | some im' =>
      exfalso
      obtain ⟨g, fn, hg, -, hfn, hname⟩ := openCalleeImps_some hc
      obtain ⟨fn', hfn', -, hnr⟩ := Mod.openCheck_import hck hg
      unfold openRenOf at hfn; rw [hfn] at hfn'; cases hfn'
      exact hnr (by rw [hname, hcn]; exact List.mem_flatMap.2 ⟨f, hf, hn⟩)

/-- The driver adds only functions whose body passes `memOk`. -/
theorem driverSplit_memOk {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {t : Target} {srcs : List Mod.Src} {f : FnDef}
    (hsplit : Mod.driverSplit o modOf top extras p t = .ok srcs) (hx : extras.get? f.name = some f) :
    f.body.memOk = true := by
  obtain ⟨hnamed, -⟩ := driverSplit_split hsplit
  simp only [Mod.extrasNamed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hnamed
  exact (hnamed.2 f (List.mem_of_find?_eq_some hx)).1.1.1.1

/-- The body of a function that the driver adds passes the borrow checker and carries its
certificates, because the driver's check `Mod.extrasChecked` accepts every added function. -/
theorem driverSplit_exportBody {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {t : Target} {srcs : List Mod.Src} {src : ExportSrc}
    (hsplit : Mod.driverSplit o modOf top extras p t = .ok srcs)
    (hx : extras.get? src.fn.name = some src.fn) : ExportBody src := by
  have hc := driverSplit_checked hsplit
  simp only [Mod.extrasChecked, Bool.and_eq_true, List.all_eq_true] at hc
  have := hc src.fn (List.mem_of_find?_eq_some hx)
  exact ⟨this.1, this.2⟩

/-- An export's open call before the passes ends and meets its imports' preconditions from every
entry that meets its safety precondition. The module comes from the driver's split, export `j` is
the added function `src.fn` itself, whose parameters are words kept in frame slots, and every
import is the compiled export of the added function its signature names (`ImpsFromSrc`). Then
export `j` is the module's own exported function `fn`, and with the imports `impsBefore` of the
view before the passes, which see the module's imports `I` before allocation, the open call of `fn`
in that view ends from the frame `abiFrame` of its C argument words followed by a region base with
room for the export's frame and memory need (`BaseRoom`), with every call of an import meeting the
import's precondition.
The callee map of the imports in `openProg` (`openCallees`) matches the calls of imports there
(`openProg_impsMatch`) and fits the export's body (`Exp.openHooks_of`, `openCallees_fit`), so the
open Flat run of the body ends (`openEndsAt_of`). That run lifts to the open Lin call in `openProg`
of the function that holds the body (`openLower_prog`), which ends (`Lin.call_oreturns`) and whose
calls of imports meet their preconditions (`Lin.call_callsMeet`), and the renumbering carries both
back to the view (`OpenRenum.oreturns`, `OpenRenum.callsMeet`). The export is exported because its
stub's check holds (`Part.exported_of`). -/
theorem exportRun :
  ∀ (o : Compile.Options) (modOf : String → String) (top : String) (extras : FnTable) (p : Program)
    (parts : List Part) (P : Part) (src : ExportSrc) (j : Nat) (sg : Mod.Sig) (D : UInt64) (M : Nat)
    (I : List Imp),
    Mod.driverSplit o modOf top extras p x64Linux = .ok (srcsOf parts) → P ∈ parts → P.Compiled →
    extras.get? src.fn.name = some src.fn → extras.Coh → src.SlotWords →
    P.out.exports[j]? = some sg → sg.name = src.fn.name →
    Mod.cCallable P.k (Mod.argWordsAt P.s.words P.base (P.base + j) - FR)
      (P.s.wordFns.contains sg.name) sg = true →
    D.toNat + M < 2 ^ 64 → ImpsFromSrc P.k D M extras P.out.imports I → ImpsReadSig P.out.imports I → I.length = P.base →
    src.words ≤ 5 →
    ∀ oracle (ws : List UInt64) (base : UInt64) h w (env : Env src.fn.params),
      ArgsDenote D M h env src.kinds (ws.take src.words) → src.fn.body.safe oracle .nil env w →
      BaseRoom src D M base →
      ∃ fn : Lin.Fn, P.passes.p[j]? = some fn ∧ P.exported j fn = true ∧
      ∃ (out : Outcome) (clk : Nat),
        OReturns Millipede.X64.costModel D (P.viewPre M) (impsBefore P.passes.maps I) oracle (P.base + j)
          (abiFrame (cArgWords src.kinds ws ++ [base])) h w out clk ∧
        CallsMeet Millipede.X64.costModel D (P.viewPre M) (impsBefore P.passes.maps I) oracle
          (linEntry (P.base + j) (abiFrame (cArgWords src.kinds ws ++ [base])) h w) ∧
        clk ≤ (src.fn.body.exec oracle .nil Millipede.X64.costModel .nil (calleeTm src.fn.body).hb env w).steps ∧
        (w.halted = false → CoreOut src base.toNat h
          (src.fn.body.exec oracle .nil Millipede.X64.costModel .nil (calleeTm src.fn.body).hb env w) out) := by
  intro o modOf top extras p parts P src j sg D M I hsplit hP hC hx hcoh hslot hexp hsrc hstub
    hD hI hread hlen hwords oracle ws base h w env hd hsafe hroom
  -- the export's function after the passes, which the recorded signature names
  obtain ⟨fn, hfn⟩ := Part.passesFn hC hexp
  -- the program the body runs in
  obtain ⟨l, hl, -⟩ := driverSplit_open hsplit
  have F := openLower_prog (M := M) (I := I) hsplit hP hC hx hcoh hexp hsrc hl hlen
  obtain ⟨lfn, E, hret⟩ := F.entry
  obtain ⟨jf, jpc, hJ⟩ := F.selfJump
  -- the callee map of the imports matches `openProg` and fits the body
  have hM := openProg_impsMatch (M := M) hsplit hP hl (Imp.ofList (impsBefore P.passes.maps I))
  obtain ⟨hhook, hrefs⟩ := openCallees_fit (M := M) hsplit hP hC hl hI hread
  have H := Exp.openHooks_of (k := P.k) (D := D) (M := M) hcoh hhook hrefs src.fn.body
    (hcoh _ _ hx) (hrefs src.fn (List.mem_of_find?_eq_some hx))
  -- the open Flat run of the body
  obtain ⟨n, hrun, hclk, hcore⟩ := openEndsAt_of hslot (driverSplit_exportBody hsplit hx)
    (driverSplit_memOk hsplit hx) hD H env hd hsafe hroom 0 (fun _ => 0)
  rw [← hret] at hrun hclk hcore
  -- the call in `openProg`, carried back to the view
  have hk0 : Lin.Kept (Mod.openKeep P.s.imports.length P.s.lin)
      (linEntry (P.base + j) (abiFrame (cArgWords src.kinds ws ++ [base])) h w) :=
    ⟨F.kept, by simp [linEntry]⟩
  exact ⟨fn, hfn, Part.exported_of hC hexp hstub hfn, _, _,
    F.renum.oreturns F.kept (Lin.call_oreturns (P := openProg extras l M) hM E hJ 0 _ _ h w n
      hrun.inData hrun.ends),
    F.renum.callsMeet hk0 (Lin.call_callsMeet (P := openProg extras l M) hM E hJ 0 _ _ h w n
      hrun.inData hrun.ends hrun.callsMeet), hclk, hcore⟩

/-- The open call of an export of a compiled module, from any frame that holds its C argument words
and a region base in their pinned locations, ends and meets its imports' preconditions on every
entry whose words denote an environment from which the body is safe, and from a running entry its
outcome gives the body's Core result (`CoreOut`). This is the safety precondition `SafePre`, so a C caller can establish the export's domain
`Part.Dom` from the source `requires` (`SrcPre.safePre`) and an importing module from its own Core
call. The module comes from the driver's split of a program with function table `extras`, whose
functions are coherent (`FnTable.Coh`), and its export `j` is the function of `extras` itself, not
an instance or private copy of it. No check of the compile decides coherence, because a body's call
with reference arguments carries its callee's `requires` as a proposition, which has no decidable
equality. The export's parameters are at most five words kept in frame slots
(`ExportSrc.SlotWords`), because its C entry stub passes the region base in the sixth argument
register and stores no parameter in memory, and the module check `Mod.cCallable` that gives it the
stub holds. The module's imports are the exports `imps` that the link gives it, each of which can
stand for its import's signature (`ImpShape`) and is the compiled export of the added function
that the signature names (`ImpsFromSrc`). The domain reads the C argument words `cArgWords`
followed by a region base with room for the export's frame and memory need (`BaseRoom`).
The open call before the passes ends (`exportRun`) with imports that allocation moves to the
module's (`Part.impsBefore_moved`, `impsReadSig_of`). The stub's check makes every pair of the
allocation's entry map a pin of the C argument words (`Part.allocEntry`, `exportWords`), some frame
holds them in their pinned locations, and the passes carry the open call to that frame
(`Part.allocCall`). -/
theorem srcPreReturns :
  ∀ (o : Compile.Options) (modOf : String → String) (top : String) (extras : FnTable) (p : Program)
    (parts : List Part) (P : Part) (src : ExportSrc) (j : Nat) (sg : Mod.Sig) (D : UInt64) (M : Nat)
    (imps : List Export),
    Mod.driverSplit o modOf top extras p x64Linux = .ok (srcsOf parts) → P ∈ parts → P.Compiled →
    extras.get? src.fn.name = some src.fn → extras.Coh → src.SlotWords →
    P.out.exports[j]? = some sg → sg.name = src.fn.name →
    Mod.cCallable P.k (Mod.argWordsAt P.s.words P.base (P.base + j) - FR)
      (P.s.wordFns.contains sg.name) sg = true →
    D.toNat + M < 2 ^ 64 → ImpsFromSrc P.k D M extras P.out.imports (imps.map (Export.imp P.k)) →
    (∀ g e, imps[g]? = some e → ImpShape D M P.k (Compile.x64C P.o) P.out g e) → imps.length = P.base →
    src.words ≤ 5 →
    ∀ oracle (ws : List UInt64) (base : UInt64) h w (env : Env src.fn.params),
      ArgsDenote D M h env src.kinds (ws.take src.words) → src.fn.body.safe oracle .nil env w →
      BaseRoom src D M base → ∀ f, ArgsAt P.k (cArgWords src.kinds ws ++ [base]) f →
      ∃ (out : Outcome) (clk : Nat),
        OReturns Millipede.X64.costModel D (P.viewM M) (imps.map (Export.imp P.k)) oracle (P.base + j)
          f h w out clk ∧
        CallsMeet Millipede.X64.costModel D (P.viewM M) (imps.map (Export.imp P.k)) oracle
          (linEntry (P.base + j) f h w) ∧
        clk ≤ (src.fn.body.exec oracle .nil Millipede.X64.costModel .nil (calleeTm src.fn.body).hb env w).steps ∧
        (w.halted = false → CoreOut src base.toNat h
          (src.fn.body.exec oracle .nil Millipede.X64.costModel .nil (calleeTm src.fn.body).hb env w) out) := by
  intro o modOf top extras p parts P src j sg D M imps hsplit hP hC hx hcoh hslot hexp hsrc hstub
    hD hI hshape himps hwords oracle ws base h w env hd hsafe hroom f hf
  -- the link's imports read their words where their signatures' entry maps put them
  have hread := impsReadSig_of hshape
  have hlen : (imps.map (Export.imp P.k)).length = P.base := by simp [himps]
  -- the open call before the passes
  have hpre : SafePre src D M oracle ws h w := ⟨⟨env, hd, hsafe⟩⟩
  obtain ⟨fn, hfn, -, out, clk, hO, hM, hclk, hcore⟩ :=
    exportRun o modOf top extras p parts P src j sg D M (imps.map (Export.imp P.k)) hsplit hP hC hx hcoh hslot hexp hsrc hstub hD
      hI hread hlen hwords oracle ws base h w env hd hsafe hroom
  have hlenPre : (impsBefore P.passes.maps (imps.map (Export.imp P.k))).length = P.base := by
    simp only [impsBefore, List.length_mapIdx, hlen]
  have hmoved := Part.impsBefore_moved hC M hlen hread
  -- the passes keep the call from the given frame, which holds the words in their pinned locations
  have hpin := Part.allocEntry hC hexp hstub
  rw [exportWords hsplit hP hC hx hcoh hexp hsrc,
    callOps_slotWords hslot, Nat.add_sub_cancel_left, ← hpre.cArgWords_length hslot] at hpin
  obtain ⟨clk', hle, hR, hM'⟩ :=
    Part.allocCall (I' := imps.map (Export.imp P.k)) hC hfn hlenPre hmoved (by simp)
      (by simpa using hpin) hO hM f hf
  exact ⟨out, clk', hR, hM', Nat.le_trans hle hclk, hcore⟩

/-- The open call of an export of a compiled module, from any frame that holds its C argument words
and a region base in their pinned locations, ends and meets its imports' preconditions on every
entry that meets its safety precondition `SafePre`, by `srcPreReturns`. -/
theorem srcPreRuns :
  ∀ (o : Compile.Options) (modOf : String → String) (top : String) (extras : FnTable) (p : Program)
    (parts : List Part) (P : Part) (src : ExportSrc) (j : Nat) (sg : Mod.Sig) (D : UInt64) (M : Nat)
    (imps : List Export),
    Mod.driverSplit o modOf top extras p x64Linux = .ok (srcsOf parts) → P ∈ parts → P.Compiled →
    extras.get? src.fn.name = some src.fn → extras.Coh → src.SlotWords →
    P.out.exports[j]? = some sg → sg.name = src.fn.name →
    Mod.cCallable P.k (Mod.argWordsAt P.s.words P.base (P.base + j) - FR)
      (P.s.wordFns.contains sg.name) sg = true →
    D.toNat + M < 2 ^ 64 → ImpsFromSrc P.k D M extras P.out.imports (imps.map (Export.imp P.k)) →
    (∀ g e, imps[g]? = some e → ImpShape D M P.k (Compile.x64C P.o) P.out g e) → imps.length = P.base →
    src.words ≤ 5 →
    ∀ oracle (ws : List UInt64) (base : UInt64) h w, SafePre src D M oracle ws h w →
      BaseRoom src D M base → ∀ f, ArgsAt P.k (cArgWords src.kinds ws ++ [base]) f →
      ∃ (n : Nat) (s : Lin.State),
        (osem Millipede.X64.costModel D (P.viewM M) (imps.map (Export.imp P.k))).run oracle
          (linEntry (P.base + j) f h w) n = some s ∧ OFinal (P.viewM M) s ∧
        CallsMeet Millipede.X64.costModel D (P.viewM M) (imps.map (Export.imp P.k)) oracle
          (linEntry (P.base + j) f h w) := by
  intro o modOf top extras p parts P src j sg D M imps hsplit hP hC hx hcoh hslot hexp hsrc hstub
    hD hI hshape himps hwords oracle ws base h w hpre hroom f hf
  obtain ⟨env, hd, hsafe⟩ := hpre.entry
  obtain ⟨out, clk, ⟨n, s, hn, -, -, -, hend⟩, hM', -, -⟩ :=
    srcPreReturns o modOf top extras p parts P src j sg D M imps hsplit hP hC hx hcoh hslot hexp hsrc
      hstub hD hI hshape himps hwords oracle ws base h w env hd hsafe hroom f hf
  refine ⟨n, s, hn, ?_, hM'⟩
  rcases hend with hh | ⟨fn', hst, hf', hi, -⟩
  · exact Or.inl hh
  · exact Or.inr ⟨fn', hst, hf', hi⟩

/-- An export of a compiled module, called from an entry that meets its safety precondition with
room for its frame, lies in its domain. Some frame holds the C argument words in their pinned
locations (`argsAt_exists`, at most six words because the export has at most five parameters), the
open call from it ends with its calls of imports meeting their preconditions (`srcPreRuns`), and
`Part.dom_of_ends` turns that end into the domain. -/
theorem srcPreDom :
  ∀ (o : Compile.Options) (modOf : String → String) (top : String) (extras : FnTable) (p : Program)
    (parts : List Part) (P : Part) (src : ExportSrc) (j : Nat) (sg : Mod.Sig) (D : UInt64) (M : Nat)
    (imps : List Export),
    Mod.driverSplit o modOf top extras p x64Linux = .ok (srcsOf parts) → P ∈ parts → P.Compiled →
    extras.get? src.fn.name = some src.fn → extras.Coh → src.SlotWords →
    P.out.exports[j]? = some sg → sg.name = src.fn.name →
    Mod.cCallable P.k (Mod.argWordsAt P.s.words P.base (P.base + j) - FR)
      (P.s.wordFns.contains sg.name) sg = true →
    D.toNat + M < 2 ^ 64 → ImpsFromSrc P.k D M extras P.out.imports (imps.map (Export.imp P.k)) →
    (∀ g e, imps[g]? = some e → ImpShape D M P.k (Compile.x64C P.o) P.out g e) → imps.length = P.base →
    src.words ≤ 5 →
    ∀ oracle b (ws : List UInt64) (base : UInt64) h w, SafePre src D M oracle ws h w →
      BaseRoom src D M base →
      P.Dom D M (imps.map (Export.imp P.k)) j oracle b (cArgWords src.kinds ws ++ [base]) h w := by
  intro o modOf top extras p parts P src j sg D M imps hsplit hP hC hx hcoh hslot hexp hsrc hstub
    hD hI hshape himps hwords oracle b ws base h w hpre hroom
  have hl : (cArgWords src.kinds ws ++ [base]).length ≤ 6 := by
    have := cArgWords_length_le src.kinds ws
    simp only [List.length_append, List.length_singleton]
    unfold ExportSrc.words at hwords
    omega
  obtain ⟨f, hf⟩ := argsAt_exists P.k _ hl
  obtain ⟨n, s, hn, hs, hM⟩ := srcPreRuns o modOf top extras p parts P src j sg D M imps hsplit hP hC hx
    hcoh hslot hexp hsrc hstub hD hI hshape himps hwords oracle ws base h w hpre hroom f hf
  exact Part.dom_of_ends hf hn hs hM

end Millipede.Comp.X64
