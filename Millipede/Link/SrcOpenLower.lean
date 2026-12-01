module

public import Millipede.Link.SrcDom
public import Millipede.Link.SrcLin
public import Millipede.Link.SrcOpenProg
public import Millipede.Link.SrcOpen

@[expose] public section

/-!
# An export's open call from an open Flat run of its body

The open call of an export in a module's view before the passes ends and meets its imports'
preconditions when an open Flat run of the export's body does. The open Flat run (`onextN`) runs a
call of an import in one step by the import's meaning, as the open Lin semantics does. The body is
compiled into `openProg`, the whole program's linearized table, which the view renumbers into
(`openLower_prog`, SrcOpenProg.lean), and the lift `Lin.call_oreturns` and `Lin.call_callsMeet`
carries the Flat run to the Lin call in `openProg` of the function that holds the body.
The Flat run is the lowering's simulation of the body in an open run setting whose hooks run the
imports, and `OpenLower.Statement` is the open claim that a callee map with import contracts for
its hooked callees matches the calls of imports in `openProg`. `exportRun_of` derives
`ExportRun.Statement` (SrcDom.lean) from it.

Theorem map:
- `Part.passesFn`: an export of a compiled module has a function after the passes, from
  `Mod.expsOf_get`.
- `Part.exported_of`: an export that passes its stub's check `Mod.cCallable` is exported, from the
  name, potential and result count that `expsOf_name_pot` and `Mod.expsOf_get` read off its
  signature.
- `Exp.hookOk_open`: a body whose reference calls are unhooked fits the open run setting of a callee
  map whose hooked callees are imports with source contracts (`ImpHooks`), by `ImpSrc.hookSound`.
- `ExportBody.static`: the static facts of a slot-word export's body, from the borrow checker
  (`Exp.restr_of_wf`, `Exp.frozen_of_wf`), its certificates and the callee tail mode `calleeTm`.
- `openEndsAt_of`: the open Flat run of the body ends (`OpenEndsAt`), by `ExportEntry.msim` in
  `openRun` from `SafePre.cEntry`'s entry frame, `Exp.hookOk_open` and `ExportBody.static`, read off
  by `ReachL.onextN` and `memIn_of_accIn`.
- `exportRun_of`: `OpenLower.Statement` gives `ExportRun.Statement`, by `openEndsAt_of`, then `Lin.call_oreturns` for the
  end of the call in `openProg` and `Lin.call_callsMeet` for its calls of imports, carried to the view by
  `OpenRenum.oreturns` and `OpenRenum.callsMeet`.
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

/-- The calls with reference arguments in a term, and in the bodies of its by-value calls that
`imps` does not hook, call no callee that `imps` hooks. The lowering runs a callee with reference
arguments as code, so the open run must not hook it. This is proof-only evidence. -/
def _root_.Millipede.Exp.RefUnhooked (imps : Flat.Callee → Option Imp) :
    {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Prop
  | _, _, .let_ e₁ e₂ => e₁.RefUnhooked imps ∧ e₂.RefUnhooked imps
  | _, _, .ite _ e₁ e₂ => e₁.RefUnhooked imps ∧ e₂.RefUnhooked imps
  | _, _, .match_ _ eE eO => eE.RefUnhooked imps ∧ eO.RefUnhooked imps
  | _, _, .extMut _ _ k => k.RefUnhooked imps
  | _, _, .callB name body _ => imps (calleeOf name body) = none → body.RefUnhooked imps
  | _, _, .put _ _ _ k => k.RefUnhooked imps
  | _, _, .take (dflt := _) _ _ k => k.RefUnhooked imps
  | _, _, .borrowShr _ body k => body.RefUnhooked imps ∧ k.RefUnhooked imps
  | _, _, .borrowMut _ body k => body.RefUnhooked imps ∧ k.RefUnhooked imps
  | _, _, .assign _ _ k => k.RefUnhooked imps
  | _, _, .case _ _ eP eQ => eP.RefUnhooked imps ∧ eQ.RefUnhooked imps
  | _, _, .callRefB name _ body _ k =>
    (∀ c : Flat.Callee, c.name = name → imps c = none) ∧ body.RefUnhooked imps ∧ k.RefUnhooked imps
  | _, _, .loop _ _ _ c body k => c.RefUnhooked imps ∧ body.RefUnhooked imps ∧ k.RefUnhooked imps
  | _, _, _ => True

/-- Every callee that the callee map `imps` hooks is the by-value callee of a function `f` that is
the source of an import of a module whose frames start at slot `k`: the hook runs `im.before E`,
where `im` has an `ImpSrc` contract for `f`, reads its argument words at the locations of the
entry map `E`, which pins them, and `f` has at most five parameters. This is proof-only evidence. -/
structure ImpHooks (k : Nat) (D : UInt64) (M : Nat) (imps : Flat.Callee → Option Imp) : Prop where
  /-- a hooked by-value callee runs an import whose source is the callee's function -/
  hooked : ∀ (f : FnDef) (im' : Imp), imps (calleeOf f.name f.body) = some im' →
    ∃ (src : ExportSrc) (need : Nat) (im : Imp) (E : RegAlloc.LocMap) (n : Nat),
      src.fn = f ∧ ImpSrc k D M src need im ∧ im.ReadsAt E n ∧
      (∀ p ∈ E, EntryPin k f.params.length p) ∧ f.params.length ≤ 5 ∧ im' = im.before E

/-- A term whose reference calls are unhooked fits the open run setting of a callee map whose
hooked callees are imports with source contracts: `ImpSrc.hookSound` answers each hooked by-value
call, and each unhooked callee's body fits by induction. -/
theorem Exp.hookOk_open {k : Nat} {D : UInt64} {M : Nat} {imps : Flat.Callee → Option Imp}
    (H : ImpHooks k D M imps) {costModel : CostModel} {oracle : Oracle} {span : Flat.Span}
    (hD : span.base = D) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t)
    (hr : e.RefUnhooked imps) : e.HookOk (openRun costModel oracle span imps) := by
  induction e with
  | callB name body args ih =>
    simp only [Exp.HookOk, Exp.RefUnhooked, CalleeOk] at hr ⊢
    cases hc : imps (calleeOf name body) with
    | none =>
      simp only [RunSetting.callHook, openRun, Imp.hooks, hc, Option.map_none]
      exact ih (hr hc)
    | some im' =>
      simp only [RunSetting.callHook, openRun, Imp.hooks, hc, Option.map_some]
      obtain ⟨⟨fn, kinds, req⟩, need, im, E, n, hf, hI, hrd, hpin, h5, rfl⟩ :=
        H.hooked ⟨name, _, _, body⟩ im' hc
      subst hf
      rw [hD]
      exact ImpSrc.hookSound hI hrd hpin h5
  | callRefB name _ body _ k ihb ihk =>
    simp only [Exp.HookOk, Exp.RefUnhooked] at hr ⊢
    refine ⟨fun c hc => ?_, ihb hr.2.1, ihk hr.2.2⟩
    simp [RunSetting.callHook, openRun, Imp.hooks, hr.1 c hc]
  | _ => simp_all [Exp.HookOk, Exp.RefUnhooked]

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

/-- The open Flat run of an export's body ends inside the data region with every call of an import
meeting the import's precondition, from the C entry frame of every entry that meets the safety
precondition `SafePre` with a base that has room (`BaseRoom`), when the export's parameters are words
kept in frame slots, its body passes the borrow checker and carries its certificates, and the
callee map's hooked callees are imports with source contracts (`ImpHooks`) and none is a callee of
a reference call (`Exp.RefUnhooked`).
The lowering's simulation `ExportEntry.msim`, in the open run setting `openRun` over the data
region, starts from the entry frame that `SafePre.cEntry` gives the C words, with its calls fitting
the hooks by `Exp.hookOk_open`. Its reach is an open Flat run up to the clock (`ReachL.onextN`),
whose accesses lie in the span and so in the data region (`memIn_of_accIn`). -/
theorem openEndsAt_of {k : Nat} {src : ExportSrc} {D : UInt64} {M : Nat}
    (slots : src.SlotWords) (B : ExportBody src) (hmem : src.fn.body.memOk = true)
    (hD : D.toNat + M < 2 ^ 64) {imps : Flat.Callee → Option Imp} (H : ImpHooks k D M imps)
    (hr : src.fn.body.RefUnhooked imps) {oracle : Oracle} {ws : List UInt64} {base : UInt64}
    {h : Heap} {w : World} (pre : SafePre src D M oracle ws h w) (room : BaseRoom src D M base)
    (d : Nat) (saved : Frame) :
    ∃ n, OpenEndsAt Millipede.X64.costModel D M imps oracle
      (Lin.callState (exportBody src.fn) (calleeRetOps src.fn.body) d saved
        (abiFrame (cArgWords src.kinds ws ++ [base])) h w)
      (calleeRetOps src.fn.body) d saved n := by
  -- a halted entry has already ended
  by_cases hw : w.halted = true
  · exact ⟨0, fun _ hm => absurd hm (Nat.not_lt_zero _), Or.inl hw,
      fun _ _ _ _ hm => absurd hm (Nat.not_lt_zero _)⟩
  have hw' : w.halted = false := by simpa using hw
  -- the open run setting over the data region
  let span : Flat.Span := ⟨D.toNat, D.toNat + M, hD⟩
  have hbase : span.base = D := by simp [span, Span.base]
  let run := openRun Millipede.X64.costModel oracle span imps
  have hbt : UInt64.ofNat base.toNat = base := by simp
  -- the entry frame and the entry facts
  obtain ⟨hfr, hstub⟩ := SafePre.cEntry pre slots base h
  obtain ⟨env, hd, hsafe⟩ := pre.entry
  have E : ExportEntry run src D M ws h w (calleeTm src.fn.body) src.fn.body.wordParam base.toNat :=
    { disjoint := by rw [slots.refRanges_nil]; intro i j _ _ _ _ _ _ hi; simp at hi
      below := by rw [slots.refRanges_nil]; simp
      static := B.static slots hmem
      room := ⟨room.1, by
        have := room.2
        simp only [run, openRun, span, slots.byValue, kindFrame_wordKinds]; omega, Nat.le_refl _, hw'⟩
      stub := hstub }
  have hsim := ExportEntry.msim run E env hd hsafe (Exp.hookOk_open H hbase _ hr)
    [.ret (calleeRetOps src.fn.body) d saved] 0
  have hcode : (exportShape src.fn.params src.fn.ret src.kinds src.fn.body.wordParam
      (ws.take src.words) base.toNat).code (kindFrame src.fn.params src.kinds) = calleePos src.fn := by
    rw [slots.byValue]; exact exportShape_code_callFrame _ _ _
  simp only [hcode, hbt, ← hfr] at hsim
  -- the simulation's reach is an open Flat run
  simp only [Lin.callState, exportBody]
  obtain ⟨s', hreach, hws, -, hend⟩ := hsim
  obtain ⟨n, he, hm⟩ := ReachL.onextN hreach
  rw [hbase] at he hm
  have hsw := congrArg Flat.State.world he
  have hsc := congrArg Flat.State.cur he
  have hsk := congrArg Flat.State.kont he
  simp only [Flat.eraseClock] at hsw hsc hsk
  refine ⟨n, fun m hlt => Lin.memIn_of_accIn (L := span) rfl rfl (hm m hlt).1, ?_,
    fun i im args d' hlt hwi hc => (hm i hlt).2 hwi im args d' hc⟩
  rcases hend with hh | ⟨h1, h2, -⟩
  · exact Or.inl (by rw [hsw, hws]; exact hh)
  · exact Or.inr ⟨by rw [hsc, h1], by rw [hsk, h2]⟩

/-- The open lowering of an export: under the hypotheses of `ExportRun.Statement`, with `l` the
lowered program that the driver splits, some callee map `imps` matches the calls of imports in
`openProg` (`Lin.ImpsMatch`), where the imports of `openProg` are the view's at their new numbers,
every callee it hooks is the by-value callee of an import's source function with that import's
contract (`ImpHooks`), and no reference call of the export's body calls a hooked callee
(`Exp.RefUnhooked`). `openEndsAt_of` gives the open Flat run from it, and `exportRun_of`
the open call.
The claim is open, and as stated it does not hold in every program, for two reasons. First,
`Lin.ImpsMatch` keys imports by the whole Flat callee, name included, but `Lin.Compiled` matches
functions to the table only up to their names (`Lin.Agrees`), so when `openProg` holds an import's
function and another function with the same frame, code and return operands, a call compiled to
either number counts as a call of either callee, and no callee map gives both numbers their
imports. Second, `ImpsFromSrc` gives each import some source contract without tying that source to
the function the whole program compiles at the import's number, and `ImpHooks` asks the hooked
callee's function to be that source for every function whose callee it is. A provable form keys
the lift by the called number, or asks the driver that each import's function has code no other
function of `openProg` has, and ties each import's `ImpSrc` source to the added function its
signature names, with `ImpHooks` asked only at the call sites of the export's body, whose callees
`FnTable.Coh` fixes. the open call. -/
def OpenLower.Statement : Prop :=
  ∀ (o : Compile.Options) (modOf : String → String) (top : String) (extras : FnTable) (p : Program)
    (parts : List Part) (P : Part) (src : ExportSrc) (j : Nat) (sg : Mod.Sig) (D : UInt64) (M : Nat)
    (I : List Imp) (l : Compile.Lowered),
    Mod.driverSplit o modOf top extras p x64Linux = .ok (srcsOf parts) →
    Compile.lowerAt (Mod.optimized o x64Linux p) = .ok l → P ∈ parts → P.Compiled →
    extras.get? src.fn.name = some src.fn → extras.Coh → src.SlotWords →
    P.out.exports[j]? = some sg → sg.name = src.fn.name →
    Mod.cCallable P.k (Mod.argWordsAt P.s.words P.base (P.base + j) - FR)
      (P.s.wordFns.contains sg.name) sg = true →
    D.toNat + M < 2 ^ 64 → ImpsFromSrc P.k D M I → ImpsReadSig P.out.imports I → I.length = P.base →
    src.words ≤ 5 →
    ∃ imps : Flat.Callee → Option Imp,
      Lin.ImpsMatch (openProg extras l M) imps
        (openImps (openRenOf modOf top o extras l P.s) P.s.imports.length
          (Imp.ofList (impsBefore P.passes.maps I))) ∧
      ImpHooks P.k D M imps ∧ src.fn.body.RefUnhooked imps

/-- The driver adds only functions whose body passes `memOk`. -/
theorem driverSplit_memOk {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {t : Target} {srcs : List Mod.Src} {f : FnDef}
    (hsplit : Mod.driverSplit o modOf top extras p t = .ok srcs) (hx : extras.get? f.name = some f) :
    f.body.memOk = true := by
  obtain ⟨hnamed, -⟩ := driverSplit_split hsplit
  simp only [Mod.extrasNamed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hnamed
  exact (hnamed.2 f (List.mem_of_find?_eq_some hx)).1.1.1.1

/-- The open lowering of an export gives its open call before the passes. The callee map that
`OpenLower.Statement` provides gives the open Flat run of the body (`openEndsAt_of`), which lifts
to the open Lin call in `openProg` of the function that holds the body (`openLower_prog`), which
ends (`Lin.call_oreturns`) and whose calls of imports meet their preconditions
(`Lin.call_callsMeet`), and the renumbering carries both back to the view (`OpenRenum.oreturns`,
`OpenRenum.callsMeet`). The export is exported because its stub's check holds (`Part.exported_of`). -/
theorem exportRun_of (hlow : OpenLower.Statement) : ExportRun.Statement := by
  intro o modOf top extras p parts P src j sg D M I hsplit hP hC hx hcoh hslot hbody hexp hsrc hstub
    hD hI hread hlen hwords oracle ws base h w hpre hroom
  -- the export's function after the passes, which the recorded signature names
  obtain ⟨fn, hfn⟩ := Part.passesFn hC hexp
  -- the program the body runs in, and the open Flat run there
  obtain ⟨l, hl, -⟩ := driverSplit_open hsplit
  have F := openLower_prog (M := M) (I := I) hsplit hP hC hx hcoh hexp hsrc hl hlen
  obtain ⟨lfn, E, hret⟩ := F.entry
  obtain ⟨jf, jpc, hJ⟩ := F.selfJump
  obtain ⟨imps, hM, hH, hr⟩ :=
    hlow o modOf top extras p parts P src j sg D M I l hsplit hl hP hC hx hcoh hslot hexp hsrc
      hstub hD hI hread hlen hwords
  obtain ⟨n, hrun⟩ := openEndsAt_of hslot hbody (driverSplit_memOk hsplit hx) hD hH hr hpre hroom
    0 (fun _ => 0)
  rw [← hret] at hrun
  -- the call in `openProg`, carried back to the view
  have hk0 : Lin.Kept (Mod.openKeep P.s.imports.length P.s.lin)
      (linEntry (P.base + j) (abiFrame (cArgWords src.kinds ws ++ [base])) h w) :=
    ⟨F.kept, by simp [linEntry]⟩
  exact ⟨fn, hfn, Part.exported_of hC hexp hstub hfn, _, _,
    F.renum.oreturns F.kept (Lin.call_oreturns (P := openProg extras l M) hM E hJ 0 _ _ h w n
      hrun.inData hrun.ends),
    F.renum.callsMeet hk0 (Lin.call_callsMeet (P := openProg extras l M) hM E hJ 0 _ _ h w n
      hrun.inData hrun.ends hrun.callsMeet)⟩

end Millipede.Comp.X64
