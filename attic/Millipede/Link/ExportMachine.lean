module

public import Millipede.Link.ExportRealize
public import Millipede.Link.SrcLink
public import Millipede.Link.ModuleReturns
public import Millipede.Link.StackI

@[expose] public section

/-!
# Exports of words realize their interfaces through register allocation

An export's function realizes its member before register allocation when its open call in the
module's Lin program (`linP`) answers every call by signature as the member's meaning does
(`SigFnRealizes`). This file carries that answer through register allocation to the machine
export of the compiled module and so proves that the export meets its interface (`ExportRealizes`),
for an export whose parameters and result are words and whose interface has no `&mut` parameter.

The machine export's precondition is its domain, the entries from which its open call in the
allocated view answers (`Part.Dom`), and its meaning and cost are those of the answer that the
contract chooses (`answerOf`). A running entry gives, at every placement of the export's blocks,
the open call before allocation that `SigFnRealizes` describes, and the passes carry that call to
the allocated view (`Part.allocCall`). Every answer's run is the one from its own placement, so the
chosen answer, whatever it is, has the meaning's result within the declared charge.

## Theorem map

- `SameButFrames` and `ostep_sameButFrames`: two Lin programs whose functions differ only in their
  frame sizes take the same open steps, so `linP` and the view before the passes (`Part.viewPre`),
  whose import stubs differ only in their frames (`linP_sameButFrames`), have the same open runs.
- `Part.answers_halted_clock`: an answer from a halted world has clock zero.
- `exportWord_run`: one placement of a running entry returns in the allocated view with the
  meaning's result within the bound, from `SigFnRealizes`, `Part.apartPre` and `Part.allocCall`.
- `exportWord_dom` and `exportWord_answer`: an entry lies in the export's domain
  (`Part.dom_of_ends`), and every answer from a running entry holds the meaning's result within the
  bound (`oreturns_unique` at the answer's own placement); `Part.answers_args` moves both between
  the export's argument words and the words a C caller passes.
- `exportWord_iface`: the export meets the interface as an import of any module (`ImpIface`).
- `ExportWordSite.impShapeI`: the export can stand for its own signature as an import of a module compiled
  under the same options, from `Part.impShape_exp`.
- `exportRealizes_words`: the headline, `ExportRealizes` for the export that `BuildIFacts` names, with
  its stack from `BuildIStackFacts.export_stack_le` and its shape at the module's own register slots.
-/

namespace Millipede.Comp.X64

open Millipede.Flat Millipede.Mod

/-! ## Programs that differ only in frame sizes -/

/-- A Lin function with its frame size set to zero. -/
def _root_.Millipede.Lin.Fn.noFrame (fn : Lin.Fn) : Lin.Fn := { fn with frame := 0 }

/-- The functions of `P` and `P'` agree in everything but their frame sizes. An open run never
reads a frame size, so the two programs have the same open runs. This is proof-only. -/
def SameButFrames (P P' : Lin.Prog) : Prop :=
  ∀ i : Nat, P.funs[i]?.map Lin.Fn.noFrame = P'.funs[i]?.map Lin.Fn.noFrame

/-- Agreeing but for frame sizes is symmetric. -/
theorem SameButFrames.symm {P P' : Lin.Prog} (h : SameButFrames P P') : SameButFrames P' P :=
  fun i => (h i).symm

/-- Programs that agree but for frame sizes give each function the same block size. -/
theorem SameButFrames.data {P P' : Lin.Prog} (h : SameButFrames P P') (g : Nat) :
    P.funs[g]?.map (·.data) = P'.funs[g]?.map (·.data) := by
  have := congrArg (Option.map (·.data)) (h g)
  simpa [Option.map_map, Function.comp_def, Lin.Fn.noFrame] using this

/-- Functions that agree but for frame sizes have the same code, results and block size. -/
theorem SameButFrames.fn {P P' : Lin.Prog} (h : SameButFrames P P') {g : Nat} {fn : Lin.Fn}
    (hg : P.funs[g]? = some fn) :
    ∃ fn', P'.funs[g]? = some fn' ∧ fn'.code = fn.code ∧ fn'.ret = fn.ret ∧ fn'.data = fn.data := by
  have := h g
  rw [hg] at this
  cases h' : P'.funs[g]? with
  | none => rw [h'] at this; cases this
  | some fn' =>
    rw [h'] at this
    simp only [Option.map_some, Option.some.injEq, Lin.Fn.noFrame, Lin.Fn.mk.injEq] at this
    exact ⟨fn', rfl, this.2.2.1.symm, this.2.2.2.1.symm, this.2.2.2.2.symm⟩

/-- Programs that agree but for frame sizes call the same import at every state. -/
theorem impAt_sameButFrames {P P' : Lin.Prog} (h : SameButFrames P P') (I : ImpMap) (s : Lin.State) :
    impAt P I s = impAt P' I s := by
  unfold impAt
  cases hg : P.funs[s.fn]? with
  | none =>
    cases hg' : P'.funs[s.fn]? with
    | none => rfl
    | some fn' => obtain ⟨_, h1, -⟩ := h.symm.fn hg'; rw [hg] at h1; cases h1
  | some fn =>
    obtain ⟨fn', h1, hc, -⟩ := h.fn hg
    rw [h1]
    simp only [hc]

/-- Programs that agree but for frame sizes take the same Lin step at every state, because a step
reads a function's code, results and block size and never its frame size. -/
theorem linStep_sameButFrames {P P' : Lin.Prog} (h : SameButFrames P P') (costModel : CostModel)
    (oracle : Oracle) (s : Lin.State) : Lin.step costModel P oracle s = Lin.step costModel P' oracle s := by
  unfold Lin.step
  split
  · rfl
  cases hg : P.funs[s.fn]? with
  | none =>
    cases hg' : P'.funs[s.fn]? with
    | none => rfl
    | some fn' => obtain ⟨_, h1, -⟩ := h.symm.fn hg'; rw [hg] at h1; cases h1
  | some fn =>
    obtain ⟨fn', h1, hc, hr, -⟩ := h.fn hg
    rw [h1]
    simp only [hc]
    split
    · rfl
    · split
      · rename_i i _ _
        cases i <;> simp only [Lin.exec, hr, h.data]
      · rfl

/-- Programs that agree but for frame sizes take the same open step at every state. -/
theorem ostep_sameButFrames {P P' : Lin.Prog} (h : SameButFrames P P') (costModel : CostModel)
    (I : ImpMap) : ostep costModel P I = ostep costModel P' I := by
  funext oracle s
  unfold ostep
  rw [impAt_sameButFrames h, linStep_sameButFrames h]

/-- Programs that agree but for frame sizes have the same open runs. -/
theorem orun_sameButFrames {P P' : Lin.Prog} (h : SameButFrames P P') (costModel : CostModel)
    (I : ImpMap) (oracle : Oracle) (s : Lin.State) (n : Nat) :
    (osem costModel P I).run oracle s n = (osem costModel P' I).run oracle s n := by
  have hs := ostep_sameButFrames h costModel I
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Sem.run_succ, Sem.run_succ]
    show (ostep costModel P I oracle s).bind _ = (ostep costModel P' I oracle s).bind _
    rw [hs]
    cases ostep costModel P' I oracle s with
    | none => rfl
    | some t => exact ih t

/-- An open call that returns in one of two programs that agree but for frame sizes returns the same
way in the other. -/
theorem OReturns.sameButFrames {P P' : Lin.Prog} (h : SameButFrames P P') {costModel : CostModel}
    {I : ImpMap} {oracle : Oracle} {g : Nat} {f : Frame} {hp : Heap} {w : World} {b : Blocks}
    {o : Outcome} {clk : Nat} (hr : OReturns costModel P I oracle g f hp w b o clk) :
    OReturns costModel P' I oracle g f hp w b o clk := by
  obtain ⟨n, s, hn, hc, hm, hw, hend⟩ := hr
  refine ⟨n, s, by rw [← orun_sameButFrames h]; exact hn, hc, hm, hw, hend.imp id ?_⟩
  rintro ⟨fn, hst, hfn, hcode, hret⟩
  obtain ⟨fn', h1, h2, h3, -⟩ := h.fn hfn
  exact ⟨fn', hst, h1, h2 ▸ hcode, h3 ▸ hret⟩

/-- Calls of imports that meet their preconditions in one of two programs that agree but for frame
sizes meet them in the other. -/
theorem CallsMeet.sameButFrames {P P' : Lin.Prog} (h : SameButFrames P P') {costModel : CostModel}
    {I : ImpMap} {oracle : Oracle} {s₀ : Lin.State} (hc : CallsMeet costModel P I oracle s₀) :
    CallsMeet costModel P' I oracle s₀ := by
  intro n s im args d hn hw hi
  rw [← orun_sameButFrames h] at hn
  rw [← impAt_sameButFrames h] at hi
  exact hc n s im args d hn hw hi

/-- The guard holds of an open run in one of two programs that agree but for frame sizes when it holds
in the other. -/
theorem OApartWhile.sameButFrames {P P' : Lin.Prog} (h : SameButFrames P P') {costModel : CostModel}
    {I : ImpMap} {oracle : Oracle} {s₀ : Lin.State} (ha : OApartWhile costModel P I oracle s₀) :
    OApartWhile costModel P' I oracle s₀ := by
  intro n s hn hpre
  rw [← orun_sameButFrames h] at hn
  have := ha n s hn fun m x im args d hm hx hw hi => hpre m x im args d hm
    (by rw [← orun_sameButFrames h]; exact hx) hw (by rw [← impAt_sameButFrames h]; exact hi)
  exact ⟨this.1, fun hw im args d hi => this.2 hw im args d (by rw [impAt_sameButFrames h]; exact hi)⟩

/-- The Lin program of a compiled part before register allocation and the view before the passes
differ only in the frames of the imports' stubs. -/
theorem linP_sameButFrames (P : Part) : SameButFrames (linP P) P.viewPre := by
  intro i
  simp only [linP, Part.viewPre, view, List.getElem?_append, List.length_map, List.length_range]
  split
  · simp only [List.getElem?_map, List.getElem?_range ‹_›, Option.map_some, stubAt]
    split <;> rfl
  · rfl

/-! ## Answers of an export -/

/-- An answer of a module's export from a halted world has clock zero, because the open call stops
at its entry. -/
theorem Part.answers_halted_clock {P : Part} {I : List Imp} {j : Nat} {oracle : Oracle}
    {vs : List UInt64} {h : Heap} {w : World} {o : Outcome} {clk : Nat} (hw : w.halted = true)
    (ha : P.answers I j oracle vs h w o clk) : clk = 0 := by
  obtain ⟨f, -, ⟨so, root, bytes, -, -, o₀, hr₀⟩, -⟩ := ha
  have hO : OReturns Millipede.X64.costModel (viewP P.out P.passes) I oracle (P.base + j) f
      (rootFill h root bytes) w (P.blocksAt j vs h so root) ⟨[], rootFill h root bytes, w⟩ 0 :=
    ⟨0, _, rfl, rfl, rfl, rfl, .inl hw⟩
  exact (oreturns_unique hO hr₀).2.2.1

/-- A compiled export is one of the module's exports. -/
theorem Part.exp_mem_exps {P : Part} {imps : List Export} {j : Nat} {fn : Lin.Fn}
    (hfn : P.passes.p[j]? = some fn) (hex : P.exported j fn = true) :
    P.exp imps j fn ∈ (moduleOf P imps).exps := by
  simp only [moduleOf, Part.exps, List.mem_map, List.mem_filter]
  exact ⟨(fn, j), ⟨List.mem_zipIdx_iff_getElem?.2 (by simpa using hfn), hex⟩, rfl⟩

/-- A compiled function has a signature among the module's exports. -/
theorem Part.export_sig {P : Part} (run : ModRun (x64Tgt P.o) P.o P.s P.out P.passes) {j : Nat}
    {fn : Lin.Fn} (hfn : P.passes.p[j]? = some fn) : ∃ sg, P.out.exports[j]? = some sg := by
  have L := (Part.facts run).lengths
  have hj := (List.getElem?_eq_some_iff.1 hfn).1
  have hlen : j < (expsOf P.out.imports.length P.s.lin P.passes P.passes.pot.get
      (stacksOf ((x64Tgt P.o).target.frameModel.words (x64Tgt P.o).k (x64Tgt P.o).c) P.out.imports
        P.passes.p) run.exports.choose).length := by
    simp [expsOf]; omega
  exact ⟨_, by rw [run.exports.choose_spec]; exact List.getElem?_eq_getElem hlen⟩

/-! ## Words of a call -/

/-- Words that denote an environment of word parameters hold it as the arguments of a call by
signature whose parameters from `j` on are words. -/
theorem argsHold_of_argsDenote {h h' : Heap} {wp : Nat → Bool} : ∀ {ps : List Ty} (env : Env ps)
    (ws : List UInt64) (j : Nat), (∀ i, i < ps.length → wp (j + i) = true) →
    ArgsDenote h env (wordKinds ps) ws → ArgsHold wp h' env ws j
  | _, .nil, ws, _, _, hd => by
    simp only [wordKinds, List.map_nil, ArgsDenote] at hd
    subst hd; trivial
  | _, .cons (t := t) (varTypes := ts) v env, ws, j, hwp, hd => by
    simp only [wordKinds, List.map_cons, ArgsDenote, ParamKind.words] at hd
    obtain ⟨h1, h2⟩ := hd
    match ws, h1 with
    | a :: rest, h1 =>
      simp only [List.take_succ_cons, List.take_zero, ParamDenotes] at h1
      have hj := hwp 0 (by simp)
      simp only [Nat.add_zero] at hj
      refine ⟨by simp only [hj, ↓reduceIte]; exact h1.2, ?_⟩
      exact argsHold_of_argsDenote env rest (j + 1)
        (fun i hi => by rw [Nat.add_assoc, Nat.add_comm 1 i]; exact hwp (i + 1) (by simp; omega))
        (by simpa [wordKinds] using h2)

/-- Parameters that are all words lend no copy. -/
theorem copyRanges_words {wp : Nat → Bool} : ∀ (ps : List Ty) (ws : List UInt64) (j : Nat),
    (∀ i, i < ps.length → wp (j + i) = true) → copyRanges wp ps ws j = []
  | [], _, _, _ => by simp [copyRanges]
  | _ :: _, [], _, _ => by simp [copyRanges]
  | _ :: ts, _ :: ws, j, hwp => by
    have hj := hwp 0 (by simp)
    simp only [Nat.add_zero] at hj
    simp only [copyRanges, hj, ↓reduceIte, List.nil_append]
    exact copyRanges_words ts ws (j + 1)
      (fun i hi => by rw [Nat.add_assoc, Nat.add_comm 1 i]; exact hwp (i + 1) (by simp; omega))

/-- The frame of a call by signature without a result address holds parameter word `i` of the
words in C's order in slot `FR + i`, and zero in the fixed slots and past the words. -/
theorem sigWords_frame {c : SigConv} (hc : c.retPtr = false) (ws : List UInt64) (rp : UInt64) (y : Nat) :
    Frame.ofList (sigWords c ws rp) y = if FR ≤ y then ws.reverse.getD (y - FR) 0 else 0 := by
  simp only [Frame.ofList, sigWords, hc, Bool.false_eq_true, ↓reduceIte, List.nil_append]
  split
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
      List.length_replicate, ← List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
    rw [List.getElem?_replicate]
    split <;> rfl

/-- The returned words of a result in words are fixed by the value when its type is canonical. -/
theorem sigRetAt_rets {c : SigConv} {r : Ty} [Data.Canonical r.carrier] (hc : c.retPtr = false)
    {v : r.carrier} {rp : UInt64} {o o' : HookOut} (h : SigRetAt c r v rp o) (h' : SigRetAt c r v rp o') :
    o.rets = o'.rets := by
  simp only [SigRetAt, hc, Bool.false_eq_true, ↓reduceIte] at h h'
  obtain ⟨hl, B, hB, hW⟩ := h
  obtain ⟨hl', B', hB', hW'⟩ := h'
  rw [Data.reprBytes_canon hB] at hW
  rw [Data.reprBytes_canon hB'] at hW'
  apply List.ext_getElem (by rw [hl, hl'])
  intro i hi hi'
  have e := Flat.wordsAt_iff.1 hW i (by omega)
  have e' := Flat.wordsAt_iff.1 hW' i (by omega)
  simp only [Frame.ofList, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hi', Option.getD_some] at e e'
  rw [e, e']

/-! ## The export of a word function -/

/-- What the proof of a word export reads of its compiled module, function `j` with code `fn`, and of
its interface `x`, with imports `imps`. The module ran its passes and checks, its imports can stand
for its signatures, the export's parameters and result are words, one argument word per parameter
pinned to its C argument register, and its interface has no `&mut` parameter and a canonical
result type. This is proof-only evidence. -/
structure ExportWordSite (P : Part) (imps : List Export) (x : IfaceConv) (j : Nat) (fn : Lin.Fn) :
    Prop where
  /-- the module's compile ran its passes and checks -/
  compiled : P.Compiled
  /-- each import can stand for its signature -/
  shape : ∀ g e, imps[g]? = some e → ImpShapeW P.k (Compile.x64C P.o) P.out g e
  /-- one import per imported signature -/
  len : imps.length = P.base
  /-- the export's function after the passes -/
  get : P.passes.p[j]? = some fn
  /-- the function is exported -/
  exported : P.exported j fn = true
  /-- its convention is the interface's -/
  conv : P.conv j = x.decl.conv
  /-- the interface's Core result is its declared result -/
  value : x = IfaceConv.ofValue x.decl
  /-- every parameter is a word -/
  words : ∀ k ∈ x.decl.conv.kinds, k = .word
  /-- the result comes back in words -/
  retWords : x.decl.conv.ret = .words
  /-- the export takes one argument word per parameter -/
  ar : P.ar j = x.params.length
  /-- the export's entry map pins each parameter to its C argument register -/
  pins : ∀ q ∈ RegAlloc.mapOf P.passes.maps (P.base + j) 0, EntryPin P.k x.params.length q
  /-- the function's argument words are the fixed words and one per parameter -/
  argWords : argWordsAt P.s.words P.base (P.base + j) = FR + x.params.length
  /-- the result type is canonical, so its value fixes its returned words -/
  canon : Data.Canonical x.decl.fsig.ret.carrier

namespace ExportWordSite

variable {P : Part} {imps : List Export} {x : IfaceConv} {j : Nat} {fn : Lin.Fn}

/-- Each import can stand for its signature. -/
theorem shapeG (S : ExportWordSite P imps x j fn) :
    ∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e :=
  fun g e he => (S.shape g e he).toImpShape

/-- The export takes only words and returns no result through memory. -/
theorem convWords (S : ExportWordSite P imps x j fn) : (P.conv j).Words :=
  ⟨fun k hk => S.words k (S.conv ▸ hk), by rw [S.conv, S.retWords]; decide⟩

/-- The export's result does not come back through memory. -/
theorem retPtr (S : ExportWordSite P imps x j fn) : x.decl.conv.retPtr = false := by
  simp [SigConv.retPtr, S.retWords]

/-- The export has at most six parameters. -/
theorem six (S : ExportWordSite P imps x j fn) : x.params.length ≤ 6 := by
  rw [← S.ar]; exact S.compiled.ar j fn S.get S.exported

/-- The passes ran on some function. -/
theorem passes_ne (S : ExportWordSite P imps x j fn) : P.passes.p ≠ [] := by
  intro h; have := S.get; rw [h] at this; cases this

/-- Every parameter of the interface is a word parameter of its convention. -/
theorem wordParam (S : ExportWordSite P imps x j fn) {ks : List ParamKind}
    (hk : x.decl.conv.kinds = ks) (hl : ks.length = x.params.length) :
    ∀ i, i < x.params.length → x.decl.conv.wordParam (0 + i) = true := by
  intro i hi
  have hw := S.words
  rw [hk] at hw
  simp only [SigConv.wordParam, hk, Nat.zero_add, List.getElem?_eq_getElem (hl ▸ hi : i < ks.length),
    hw _ (List.getElem_mem _), beq_self_eq_true]

/-- The kinds of the interface's parameters, at an entry whose words denote an environment, are
words, one per parameter. -/
theorem kinds_eq (S : ExportWordSite P imps x j fn) {h : Heap} {env : Env x.params} {ws : List UInt64}
    (hd : ArgsDenote h env x.kinds ws) : x.kinds = wordKinds x.params := by
  have hl := (ArgsDenote.kindsFit env _ _ hd).length_le.1
  rw [wordKinds, List.map_const', List.eq_replicate_iff]
  exact ⟨hl, fun k hk => S.words k hk⟩

end ExportWordSite

/-- An outcome with the world of a Core result, which in a running world returns the result in
words and keeps every byte, holds the result under the convention of an interface whose
parameters are words, whose result comes back in words and which has no `&mut` parameter. -/
theorem ifaceAnswers_value {x : IfaceConv} (hv : x = IfaceConv.ofValue x.decl)
    (hret : x.decl.conv.ret = .words)
    {r : x.decl.fsig.ret.carrier × World} {ws : List UInt64} {rp : UInt64} {h : Heap} {o : Outcome}
    (hw : o.world = r.2)
    (hres : o.world.halted = false → SigRetAt x.decl.conv x.decl.fsig.ret r.1 0 ⟨o.rets, o.bytes, o.world⟩)
    (hb : o.bytes = h) : IfaceAnswers x r ws rp h o := by
  obtain ⟨d, res, outs, split, muts⟩ := x
  simp only [IfaceConv.ofValue, IfaceConv.mk.injEq] at hv
  obtain ⟨-, rfl, rfl, hs, rfl⟩ := hv
  obtain rfl := eq_of_heq hs
  have hret' : d.conv.ret = .words := hret
  have hrp : d.conv.retPtr = false := by simp [SigConv.retPtr, hret']
  refine ⟨hw, fun hrun => ?_, fun _ => ?_, fun _ a _ => by rw [hb]⟩
  · have := hres hrun
    simp only [SigRetAt, hrp, Bool.false_eq_true, ↓reduceIte] at this
    show IfaceConv.RetAt _ _ _ _
    unfold IfaceConv.RetAt IfaceConv.way
    rw [hret']
    exact this
  · show OutsDenote _ (mutParams _ (IfaceConv.maskKinds _ []) _) [] _
    rw [mutParams_readOnly _ _ _ (IfaceConv.maskKinds_nil_isMut _)]
    trivial

variable {P : Part} {imps : List Export} {x : IfaceConv} {j : Nat} {fn : Lin.Fn}

/-- One placement of a running entry of a word export, whose argument words `ws` in C's order denote
an environment that meets the precondition: the open call in the allocated view returns with the
meaning's world within the bound, every call of an import that it makes meets the import's
precondition, and in a running world it returns the meaning's result in words.

The frame of the call by signature before allocation holds the words in the parameters' slots and
agrees with the allocated entry under the export's pinned entry map (`agree_slotArgs`). The guard
goes back to the Lin program before allocation (`Part.apartPre`), where `SigFnRealizes` gives the
call, and the passes carry it to the allocated view (`Part.allocCall`). -/
theorem exportWord_run (S : ExportWordSite P imps x j fn)
    {sem : Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World}
    {bound : Oracle → Env x.params → World → Nat}
    (hR : SigFnRealizes (linP P) (Imp.ofList (impsBefore P.passes.maps (imps.map (Export.imp P.k))))
      (P.base + j) x.decl.conv x.decl.fsig.req sem bound)
    {oracle : Oracle} {env : Env x.params} {ws : List UInt64} {h : Heap} {w : World} {f : Frame}
    (hd : ArgsDenote h env x.kinds ws) (hreq : x.decl.fsig.req env) (hw : w.halted = false)
    (hf : ArgsAt P.k ws.reverse f) {so : StackOracle} {root : Millipede.Block} {bytes : Nat → UInt8}
    (hsz : root.size = (Sel.calleeFn (viewP P.out P.passes) (P.base + j)).data)
    (hA : OApartWhile Millipede.X64.costModel (viewP P.out P.passes) (imps.map (Export.imp P.k)) oracle
      (linEntry (P.base + j) f (rootFill h root bytes) w (Blocks.start (rootStart h so root)))) :
    ∃ o clk, OReturns Millipede.X64.costModel (viewP P.out P.passes) (imps.map (Export.imp P.k)) oracle
        (P.base + j) f (rootFill h root bytes) w (Blocks.start (rootStart h so root)) o clk ∧
      CallsMeet Millipede.X64.costModel (viewP P.out P.passes) (imps.map (Export.imp P.k)) oracle
        (linEntry (P.base + j) f (rootFill h root bytes) w (Blocks.start (rootStart h so root))) ∧
      clk ≤ bound oracle env w ∧ o.world = (sem oracle env w).2 ∧
      (o.world.halted = false →
        SigRetAt x.decl.conv x.decl.fsig.ret (sem oracle env w).1 0 ⟨o.rets, o.bytes, o.world⟩) := by
  have hk := S.kinds_eq hd
  rw [hk] at hd
  have hlenW := (ArgsDenote.envWords env ws hd).1
  -- the frame of the call by signature before allocation
  have hG := sigWords_frame S.retPtr ws 0
  have hslot : (slotArgs (Frame.ofList (sigWords x.decl.conv ws 0)) x.params.length).reverse = ws.reverse := by
    rw [slotArgs_reverse]
    apply List.ext_getElem (by simp [hlenW])
    intro i h1 h2
    simp [hG, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  have hAg : RegAlloc.Agree (RegAlloc.mapOf P.passes.maps (P.base + j) 0)
      (Frame.ofList (sigWords x.decl.conv ws 0)) f :=
    agree_slotArgs S.pins (by rw [hslot]; exact hf)
  have hz : ∀ y ∈ P.zerosAt.getD (P.base + j) [], Frame.ofList (sigWords x.decl.conv ws 0) y = 0 := by
    intro y hy
    have := Part.zerosAt_outside S.compiled.run hy
    rw [S.argWords] at this
    rw [hG]
    split
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
    · rfl
  -- the passes' facts
  have hI : (imps.map (Export.imp P.k)).length = P.base := by simp [S.len]
  have hmoved := Part.impsBefore_moved S.compiled.run hI (impsReadSig_of S.shapeG)
  have hlenPre : (impsBefore P.passes.maps (imps.map (Export.imp P.k))).length = P.base := by
    simp [impsBefore, S.len]
  have hS := fun g im im'
    (a : Imp.ofList (impsBefore P.passes.maps (imps.map (Export.imp P.k))) g = some im)
    (b : Imp.ofList (imps.map (Export.imp P.k)) g = some im') => impsBefore_stack a b
  -- the guard before the passes, in the Lin program before allocation
  have hAlin := (Part.apartPre S.compiled.run S.passes_ne hlenPre hmoved hS hAg hz hA).sameButFrames
    (linP_sameButFrames P).symm
  -- the root block has the function's block size before allocation
  have hsz' : (Blocks.start (rootStart h so root)).cur.size =
      ((linP P).funs[P.base + j]?.map (·.data)).getD 0 := by
    show root.size = _
    rw [hsz, (linP_sameButFrames P).data, ← Part.viewP_data S.compiled.run S.passes_ne]
    unfold Sel.calleeFn
    cases (viewP P.out P.passes).funs[P.base + j]? <;> rfl
  have hwp := S.wordParam hk (by simp [wordKinds])
  obtain ⟨hcalls, o, clk, hret, hclk, hwo, hres⟩ := hR oracle env ws 0 (rootFill h root bytes) w _
    (argsHold_of_argsDenote env ws 0 hwp hd) hreq hw
    (by
      simp only [sigLent, S.retPtr, Bool.false_eq_true, ↓reduceIte, List.nil_append,
        copyRanges_words _ ws 0 hwp]
      exact ⟨List.Pairwise.nil, by simp⟩)
    hsz' hAlin
  -- the passes carry the call to the allocated view
  obtain ⟨clk', hle, hO, hM⟩ := Part.allocCall S.compiled.run S.passes_ne hlenPre hmoved hS hAg hz
    (hret.sameButFrames (linP_sameButFrames P)) (hcalls.sameButFrames (linP_sameButFrames P))
  exact ⟨o, clk', hO, hM, Nat.le_trans hle hclk, hwo, fun hr => (hres hr).1⟩

/-- An entry of a word export whose argument words `ws` in C's order denote an environment that
meets the precondition lies in the export's domain. Some placement meets the guard
(`Part.placement`). In a running world every such placement returns by `exportWord_run` with the
meaning's world within the bound and with words fixed by the canonical result, and in a halted
world every call stops at its entry, so `Part.dom_of_ends` applies. -/
theorem exportWord_dom (S : ExportWordSite P imps x j fn)
    {sem : Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World}
    {bound : Oracle → Env x.params → World → Nat}
    (hR : SigFnRealizes (linP P) (Imp.ofList (impsBefore P.passes.maps (imps.map (Export.imp P.k))))
      (P.base + j) x.decl.conv x.decl.fsig.req sem bound)
    {oracle : Oracle} {env : Env x.params} {ws : List UInt64} {h : Heap} {w : World}
    (hd : ArgsDenote h env x.kinds ws) (hreq : x.decl.fsig.req env) :
    P.Dom (imps.map (Export.imp P.k)) j oracle ws.reverse h w := by
  have hlenW := (ArgsDenote.envWords env ws (S.kinds_eq hd ▸ hd)).1
  obtain ⟨f, hf⟩ := argsAt_exists P.k ws.reverse (by simp [hlenW]; exact S.six)
  obtain ⟨sg, hsg⟩ := Part.export_sig S.compiled.run S.get
  have hwds := S.convWords
  have hplace := Part.placement S.compiled S.len S.shapeG hsg oracle f h w
  cases hw : w.halted
  · -- a running world: every placement returns with the meaning's world and words
    haveI := S.canon
    obtain ⟨so₀, root₀, bytes₀, hsz₀, hA₀⟩ := hplace
    obtain ⟨o₀, -, -, -, -, hwo₀, hr₀⟩ := exportWord_run S hR hd hreq hw hf hsz₀ hA₀
    refine Part.dom_of_ends h (P.shared_words hwds _) (ImpShapeW.lendsNoneAll S.shape) (clk := bound oracle env w)
      (w' := (sem oracle env w).2) (rets := o₀.rets) hf
      ⟨so₀, root₀, bytes₀, hsz₀, by rw [P.blocksAt_words hwds]; exact hA₀⟩ fun so root bytes hsz hA => ?_
    simp only [P.blocksAt_words hwds] at hA ⊢
    obtain ⟨o, clk, ⟨n, s, hn, hclk, -, hwo, hend⟩, hM, hle, hwo', hr⟩ :=
      exportWord_run S hR hd hreq hw hf hsz hA
    refine ⟨n, s, hn, hend.imp id fun ⟨fn, a, b, c, _⟩ => ⟨fn, a, b, c⟩, hclk ▸ hle, hwo.trans hwo',
      fun hs => ?_, hM, fun _ y hy => by simp [P.lent_words hwds] at hy⟩
    obtain ⟨fn', -, hfn, -, hrr⟩ := hend.resolve_left (by rw [hs]; decide)
    have hrun : o.world.halted = false := hwo ▸ hs
    have hrun₀ : o₀.world.halted = false := by rw [hwo₀, ← hwo']; exact hrun
    exact ⟨fn', hfn, hrr.symm.trans (sigRetAt_rets S.retPtr (hr hrun) (hr₀ hrun₀))⟩
  · -- a halted world ends every placement's call at its entry
    refine Part.dom_of_ends h (P.shared_words hwds _) (ImpShapeW.lendsNoneAll S.shape) (clk := 0) (w' := w) (rets := []) hf
      (by simpa only [P.blocksAt_words hwds] using hplace) fun so root bytes hsz hA => ?_
    have hO : OReturns Millipede.X64.costModel (viewP P.out P.passes) (imps.map (Export.imp P.k)) oracle
        (P.base + j) f (rootFill h root bytes) w (P.blocksAt j ws.reverse h so root)
        ⟨[], rootFill h root bytes, w⟩ 0 := ⟨0, _, rfl, rfl, rfl, rfl, .inl hw⟩
    obtain ⟨⟨n, s, hn, hclk, -, hwo, hfin⟩, hM⟩ := oreturns_halted (P' := viewP P.out P.passes)
      (I' := imps.map (Export.imp P.k)) (g' := P.base + j) (f' := f) hw hO
    simp only at hwo
    have hh : s.world.halted = true := by rw [hwo]; exact hw
    refine ⟨n, s, hn, hfin.imp id fun ⟨fn, a, b, c, _⟩ => ⟨fn, a, b, c⟩, by omega, hwo,
      (fun hs => by simp [hh] at hs), hM, (fun hs => by simp [hh] at hs)⟩

/-- Every answer of a word export from a running entry whose argument words `ws` in C's order denote
an environment that meets the precondition is within the bound, has the meaning's world, in a
running world returns the meaning's result in words, and keeps every byte. The answer's clock is
reached at one placement, where `exportWord_run` gives a run within the bound, and the outcome is
the end of the run from that placement (`oreturns_unique`). -/
theorem exportWord_answer (S : ExportWordSite P imps x j fn)
    {sem : Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World}
    {bound : Oracle → Env x.params → World → Nat}
    (hR : SigFnRealizes (linP P) (Imp.ofList (impsBefore P.passes.maps (imps.map (Export.imp P.k))))
      (P.base + j) x.decl.conv x.decl.fsig.req sem bound)
    {oracle : Oracle} {env : Env x.params} {ws : List UInt64} {h : Heap} {w : World} {o : Outcome}
    {clk : Nat} (hd : ArgsDenote h env x.kinds ws) (hreq : x.decl.fsig.req env) (hw : w.halted = false)
    (ha : P.answers (imps.map (Export.imp P.k)) j oracle ws.reverse h w o clk) :
    clk ≤ bound oracle env w ∧ o.world = (sem oracle env w).2 ∧
      (o.world.halted = false →
        SigRetAt x.decl.conv x.decl.fsig.ret (sem oracle env w).1 0 ⟨o.rets, o.bytes, o.world⟩) ∧
      o.bytes = h := by
  have hwds := S.convWords
  simp only [Part.answers, P.blocksAt_words hwds, P.shared_words hwds,
    oApartSafeWhile_nil (ImpShapeW.lendsNoneAll S.shape), P.lent_words hwds] at ha
  obtain ⟨f, hf, ⟨so, root, bytes, hsz, hap, o₀, hr₀⟩, hall⟩ := ha
  -- the run from the placement that reaches the clock
  obtain ⟨o₁, clk₁, hr₁, -, hle, hwo, hres⟩ := exportWord_run S hR hd hreq hw hf hsz hap
  obtain ⟨-, -, hc, -⟩ := oreturns_unique hr₀ hr₁
  -- the outcome is the end of that run
  obtain ⟨o', _, -, hr', -, -, -, ho⟩ := hall so root bytes hsz hap
  obtain ⟨-, hwd, -, hrets⟩ := oreturns_unique hr₁ hr'
  refine ⟨hc ▸ hle, by rw [ho, endOf_world, hwd, hwo], fun hrun => ?_, by rw [ho, endOf_bytes_nil]⟩
  have hrun' : o'.world.halted = false := by rw [ho, endOf_world] at hrun; exact hrun
  have hrun₁ : o₁.world.halted = false := by rw [← hwd]; exact hrun'
  have := hres hrun₁
  simp only [SigRetAt, S.retPtr, Bool.false_eq_true, ↓reduceIte] at this ⊢
  rw [ho, endOf_rets_running hrun', hrets hrun₁]
  exact this

/-- At an entry of the interface, the export's argument words and the words a C caller passes agree
on every argument word that the export reads. -/
theorem exportWord_reads (S : ExportWordSite P imps x j fn) {k : Nat} {ws : List UInt64} {rp : UInt64}
    {h : Heap} {vs : List UInt64} {env : Env x.params} (E : IfaceEntry k x ws rp h vs env) (i : Nat)
    (hi : i < P.ar j)
    (hlive : P.k + Compile.x64Args.getD i 0 ∈ RegAlloc.liveAt P.passes.lv (P.base + j) 0) :
    ∃ v, (ws.take x.words).reverse[i]? = some v ∧
      (argWords k (P.exp imps j fn).sig vs)[i]? = some v := by
  have hk := S.kinds_eq E.denotes
  have hlenW := (ArgsDenote.envWords env _ (hk ▸ E.denotes)).1
  have hc : x.cArgs ws rp = (ws.take x.words).reverse := by
    have hwords : x.words = x.params.length := by
      simp only [IfaceConv.words, hk, wordKinds, List.map_map]
      simp only [Function.comp_def, ParamKind.words]
      generalize x.params = l
      induction l <;> simp_all <;> omega
    simp only [IfaceConv.cArgs, IfaceConv.way, S.retWords, hk, cArgWords_wordKinds, hwords]
  have hA := E.args
  rw [hc] at hA
  rw [S.ar] at hi
  have hi' : i < (ws.take x.words).reverse.length := by simp [hlenW]; exact hi
  refine ⟨_, List.getElem?_eq_getElem hi', ?_⟩
  rw [← hA i hi']
  have hsig : (P.exp imps j fn).sig.args = P.ar j := rfl
  rw [List.getElem?_eq_getElem (by rw [argWords_length, hsig, S.ar]; exact hi), argWords_getElem]
  have hr : (P.exp imps j fn).sig.reads i = true := by
    simp only [Part.exp, Part.sig, Bool.or_eq_true, decide_eq_true_eq]
    exact .inl hlive
  simp [hr, Frame.ofList]

/-- A word export meets its interface as an import of any module whose frames start at slot `k`,
when its function realizes the interface's meaning before allocation within the declared charge
and its stack is within the declared stack. Its precondition is its domain, which every entry of
the interface lies in (`exportWord_dom`), and its meaning and cost are those of an answer, which
holds the meaning's result within the charge (`exportWord_answer`) or, from a halted world, has
clock zero. An answer only appends events when the module's imports do (`Part.answers_events`). `Part.answers_args` moves each answer between the export's argument words and the words
a C caller passes (`exportWord_reads`). -/
theorem exportWord_iface (S : ExportWordSite P imps x j fn)
    {sem : Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World}
    (hR : SigFnRealizes (linP P) (Imp.ofList (impsBefore P.passes.maps (imps.map (Export.imp P.k))))
      (P.base + j) x.decl.conv x.decl.fsig.req sem
      (fun _ env _ => min (x.decl.callCost.atArgs env) x.decl.callCost.ceil))
    (hE : ImpsExtend (imps.map (Export.imp P.k) : ImpMap))
    (hstack : (Export.imp 0 (P.exp imps j fn)).stack ≤ x.decl.stackCeil) (k : Nat) :
    ImpIface k x sem x.decl.callCost x.decl.stackCeil ((P.exp imps j fn).imp k) := by
  have hwds := S.convWords
  -- an answer at the caller's words is one at the words in C's order, and back
  have toC : ∀ {oracle ws rp h w vs env o clk}, IfaceEntry k x ws rp h vs env →
      P.answers (imps.map (Export.imp P.k)) j oracle (argWords k (P.exp imps j fn).sig vs) h w o clk →
      P.answers (imps.map (Export.imp P.k)) j oracle (ws.take x.words).reverse h w o clk :=
    fun E ha => Part.answers_args S.compiled hwds S.passes_ne S.len S.shape
      (by have := (ArgsDenote.envWords _ _ (S.kinds_eq E.denotes ▸ E.denotes)).1
          simp [this]; exact S.six)
      (fun i hi hl => let ⟨v, a, b⟩ := exportWord_reads S E i hi hl; ⟨v, b, a⟩) ha
  have ofC : ∀ {oracle ws rp h w vs env o clk}, IfaceEntry k x ws rp h vs env →
      P.answers (imps.map (Export.imp P.k)) j oracle (ws.take x.words).reverse h w o clk →
      P.answers (imps.map (Export.imp P.k)) j oracle (argWords k (P.exp imps j fn).sig vs) h w o clk :=
    fun E ha => Part.answers_args S.compiled hwds S.passes_ne S.len S.shape
      (by rw [argWords_length]; exact S.compiled.ar j fn S.get S.exported)
      (fun i hi hl => exportWord_reads S E i hi hl) ha
  -- every entry of the interface lies in the domain
  have pre : ∀ oracle ws rp h w vs env, IfaceEntry k x ws rp h vs env →
      ((P.exp imps j fn).imp k).pre oracle vs h w := fun oracle ws rp h w vs env E => by
    obtain ⟨o, clk, ha⟩ := exportWord_dom (w := w) (oracle := oracle) S hR E.denotes E.req
    exact ⟨o, clk, ofC E ha⟩
  -- the chosen answer
  have chosen : ∀ oracle ws rp h w vs env, IfaceEntry k x ws rp h vs env →
      P.answers (imps.map (Export.imp P.k)) j oracle (ws.take x.words).reverse h w
        (((P.exp imps j fn).imp k).mean oracle vs h w)
        (answerOf (P.answers (imps.map (Export.imp P.k)) j) oracle
          (argWords k (P.exp imps j fn).sig vs) h w).2 :=
    fun oracle ws rp h w vs env E => toC E (answerOf_spec (pre oracle ws rp h w vs env E))
  refine ⟨pre, fun oracle ws rp h w vs env E hw => ?_, fun oracle ws rp h w vs env E => ?_, hstack,
    fun oracle vs h w _ hpre => Part.answers_events hE (answerOf_spec hpre)⟩
  · obtain ⟨-, hwo, hres, hb⟩ :=
      exportWord_answer S hR E.denotes E.req hw (chosen oracle ws rp h w vs env E)
    exact ifaceAnswers_value S.value S.retWords hwo hres hb
  · show (answerOf _ oracle _ h w).2 + P.cg j - P.cg j ≤ _
    rw [Nat.add_sub_cancel]
    cases hw : w.halted
    · exact (exportWord_answer S hR E.denotes E.req hw (chosen oracle ws rp h w vs env E)).1
    · rw [Part.answers_halted_clock hw (chosen oracle ws rp h w vs env E)]
      exact Nat.zero_le _

/-- A word export of a compiled module, whose imports can stand for its signatures, can stand for an
import that another module compiled under the same options recorded with the export's own signature
`sg`. The export reads only the bytes lent to it (`Part.expRead_of`), so `Part.impShape_exp` gives its
shape against `sg`, and the ranges it owns and shares are its convention's, which is `sg`'s. -/
theorem ExportWordSite.impShapeI (S : ExportWordSite P imps x j fn) {sg : Mod.Sig}
    (hsg : P.out.exports[j]? = some sg) : ImpShapeI P.k (Compile.x64C P.o) sg (P.exp imps j fn) := by
  have C := S.compiled
  have hw := S.convWords
  have hread := Part.expRead_of (j := j) (fn := fn) C.toI S.passes_ne S.len S.shapeG
  have hg : ({ P.out with imports := [sg] } : Mod.Out).imports[0]? = some sg := rfl
  have I := Part.impShape_exp C S.len S.shapeG S.get S.exported hw hread hg hsg
  obtain ⟨sg', hsg', hn, hr⟩ := I.sig
  cases hsg'
  have hconv : P.conv j = sg.conv := by rw [C.conv]; simp [hsg]
  have hdata : ∀ args, (P.exp imps j fn).sig.data args = sg.conv.lent args := fun args => by
    show (P.conv j).lent args = _; rw [hconv]
  have hshared : ∀ args, (P.exp imps j fn).sig.shared args = sg.conv.shared args := fun args => by
    show (P.conv j).shared args = _; rw [hconv]
  exact ⟨hn, hr, hdata, hshared, I.fits, I.onLent, I.preOnLent, I.keeps, I.retsLen,
    fun i hi hr => .inl (I.reads sg hg i hi hr), I.stack sg hg, I.stackLe sg hg, I.fit sg hg,
    I.entryLive sg hg, I.liveMapped sg hg, I.overLe, I.pot sg hg⟩

/-- An export of a module built by the body-free build, with machine imports `imps` that meet the
imports' interfaces and only append events, realizes its interface at its member's meaning when its function realizes the
meaning before allocation within the declared charge, its member's stack is within the declared
stack, and it is a word export (`ExportWordSite`). The build names the export's function
(`BuildIFacts.exports`), which is one of the module's exports, under the interface's name. The
export's stack is within its member's (`BuildIStackFacts.export_stack_le`), and
`exportWord_iface` gives the interface's contract. The export can stand for its own signature as an
import of a module compiled under the same options (`ExportWordSite.impShapeI`). -/
theorem exportRealizes_words {o : Compile.Options} {m : ModSrcI} {sigs : String → Option Mod.Sig}
    {out : Mod.Out} {L : BuildILayout m.ownSigs} (F : BuildIFacts o m sigs out P L)
    {calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)} {e : ExportI m.ownSigs} (he : e ∈ m.exports)
    (hsite : ∀ j fn, P.passes.p[j]? = some fn → P.exported j fn = true →
      L.linIdx e.mem.idx = P.base + j → ExportWordSite P imps e.conv j fn)
    (Fs : BuildIStackFacts m P) (hidxS : Fs.fnIdx e.mem = L.linIdx e.mem.idx)
    (hnames : imps.map (·.name) = P.out.imports.map (·.name))
    (hI : ImpsIface P.k imps m.imports calleeSems) (hE : ImpsExtend (imps.map (Export.imp P.k) : ImpMap))
    (hstack : m.stacks.get e.mem ≤ e.conv.decl.stackCeil)
    (hR : SigFnRealizes (linP P) (Imp.ofList (impsBefore P.passes.maps (imps.map (Export.imp P.k))))
        (L.linIdx e.mem.idx) e.conv.decl.conv e.conv.decl.fsig.req
        (fun oracle => (m.own.sem oracle (calleeSems oracle)).get e.mem)
        (fun _ env _ => min (e.conv.decl.callCost.atArgs env) e.conv.decl.callCost.ceil)) :
    ∃ ex ∈ (moduleOf P imps).exps, ex.name = e.conv.decl.name ∧
      (∀ k, ImpIface k e.conv (fun oracle => (m.own.sem oracle (calleeSems oracle)).get e.mem)
        e.conv.decl.callCost e.conv.decl.stackCeil (ex.imp k)) ∧
      ∃ sg ∈ P.out.exports, sg.name = e.conv.decl.name ∧ ImpShapeI P.k (Compile.x64C P.o) sg ex := by
  obtain ⟨j, fn, hfn, hex, hname, -, hidx⟩ := F.exports e he
  have S := hsite j fn hfn hex hidx
  rw [hidx] at hR
  have hlen : imps.length = P.base := by simpa using congrArg List.length hnames
  have hst := Fs.export_stack_le F.run hlen hnames hI e.mem (hidxS.trans hidx) hfn 0
  obtain ⟨sg, hsg⟩ := Part.export_sig F.run hfn
  exact ⟨P.exp imps j fn, Part.exp_mem_exps hfn hex, hname,
    exportWord_iface S hR hE (Nat.le_trans hst hstack), sg, List.mem_of_getElem? hsg,
    (Part.name_eq hsg).symm.trans hname, ExportWordSite.impShapeI S hsg⟩

end Millipede.Comp.X64
